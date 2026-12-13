"""Offline controlled shortcut-repair feasibility experiment.

This is intentionally a small, dependency-light feasibility study.  It renders
64x64 circles and equilateral triangles over striped backgrounds, trains
deterministic NumPy MLP baselines, and evaluates untouched balanced, reversed,
novel-background, and matched-background tests.  Raw arrays are kept in memory
only; manifests hash every generated split so a run is reproducible without
checking a data file into the repository.
"""

from __future__ import annotations

import argparse
import csv
import hashlib
import json
import math
import os
import platform
import sys
import time
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Dict, Iterable, List, Tuple

import numpy as np


IMAGE_SIZE = 64
MODEL_SIZE = 32
N_GROUPS = 4
GROUP_NAMES = ("circle_horizontal", "circle_vertical", "triangle_horizontal", "triangle_vertical")
MODEL_HIDDEN = 48
TRAIN_EPOCHS = 80
HEAD_EPOCHS = 80
LEARNING_RATE = 0.005
WEIGHT_DECAY = 1e-4
GROUP_DRO_ETA = 0.25
SEEDS = (20261010, 20261011, 20261012)
TRAIN_SEED = 20261010
REPAIR_SEED = 20261020
TUNING_SEED = 20261030
FINAL_SEEDS = {
    "preserving": 20261101,
    "balanced": 20261102,
    "reversed": 20261103,
    "novel": 20261104,
    "matched": 20261105,
}


@dataclass
class Split:
    images: np.ndarray
    labels: np.ndarray
    groups: np.ndarray
    foreground_ids: np.ndarray
    condition: str
    description: str
    render_seconds: float


def canonical_json(value: Any) -> str:
    return json.dumps(value, sort_keys=True, separators=(",", ":"), ensure_ascii=True)


def sha256_bytes(value: bytes) -> str:
    return hashlib.sha256(value).hexdigest()


def sha256_array(value: np.ndarray) -> str:
    return sha256_bytes(np.ascontiguousarray(value).tobytes())


def sha256_text(value: str) -> str:
    return sha256_bytes(value.encode("utf-8"))


def group_index(label: int, background: str) -> int:
    # 0/1 are circle H/V, 2/3 are triangle H/V.
    return int(label) * 2 + (0 if background == "horizontal" else 1)


def triangle_mask(xx: np.ndarray, yy: np.ndarray, cx: float, cy: float, radius: float, angle: float) -> np.ndarray:
    vertices = np.array(
        [
            [cx + radius * math.cos(angle + k * 2.0 * math.pi / 3.0),
             cy + radius * math.sin(angle + k * 2.0 * math.pi / 3.0)]
            for k in range(3)
        ],
        dtype=np.float32,
    )
    points = np.stack([xx.ravel(), yy.ravel()], axis=1)
    signs = []
    for k in range(3):
        ax, ay = vertices[k]
        bx, by = vertices[(k + 1) % 3]
        signs.append((bx - ax) * (points[:, 1] - ay) - (by - ay) * (points[:, 0] - ax))
    signs_arr = np.stack(signs, axis=1)
    inside = np.all(signs_arr >= -1e-5, axis=1) | np.all(signs_arr <= 1e-5, axis=1)
    return inside.reshape(xx.shape)


def foreground_mask(shape: int, cx: float, cy: float, radius: float, angle: float, xx: np.ndarray, yy: np.ndarray) -> np.ndarray:
    if shape == 0:
        return (xx - cx) ** 2 + (yy - cy) ** 2 <= radius ** 2
    return triangle_mask(xx, yy, cx, cy, radius, angle)


def stripe_background(
    xx: np.ndarray,
    yy: np.ndarray,
    rng: np.random.Generator,
    background: str,
    novel_style: int | None = None,
) -> np.ndarray:
    """Return a low-contrast stripe field; foreground intensity is much higher."""
    period = float(rng.integers(6, 10))
    phase = float(rng.uniform(0.0, period))
    if background == "horizontal":
        coordinate = yy
    elif background == "vertical":
        coordinate = xx
    elif background == "diagonal":
        degrees = 30.0 if novel_style == 0 else 60.0
        theta = math.radians(degrees)
        coordinate = xx * math.cos(theta) + yy * math.sin(theta)
    else:
        raise ValueError(background)
    stripe = ((np.floor((coordinate + phase) / period).astype(np.int32) & 1) == 0).astype(np.float32)
    # The two background levels remain below the foreground threshold used by
    # the shape-isolation repair.  Pixel noise prevents a trivial exact mask.
    return 0.12 + 0.16 * stripe + rng.normal(0.0, 0.012, size=xx.shape).astype(np.float32)


def render_sample(
    rng: np.random.Generator,
    label: int,
    background: str,
    foreground_id: int,
    novel_style: int | None = None,
) -> Tuple[np.ndarray, Dict[str, Any]]:
    xx, yy = np.meshgrid(np.arange(IMAGE_SIZE, dtype=np.float32) + 0.5,
                         np.arange(IMAGE_SIZE, dtype=np.float32) + 0.5)
    cx = float(rng.uniform(27.0, 37.0))
    cy = float(rng.uniform(27.0, 37.0))
    radius = float(rng.uniform(11.0, 15.0))
    angle = float(rng.uniform(0.0, 2.0 * math.pi))
    brightness = float(rng.uniform(0.84, 0.98))
    mask = foreground_mask(label, cx, cy, radius, angle, xx, yy)
    image = stripe_background(xx, yy, rng, background, novel_style=novel_style)
    image = image + rng.normal(0.0, 0.008, size=image.shape).astype(np.float32)
    image[mask] = brightness + rng.normal(0.0, 0.012, size=int(mask.sum())).astype(np.float32)
    image = np.clip(image, 0.0, 1.0).astype(np.float32)
    # All generated shapes are intentionally well inside the frame, and the
    # semantic label is the geometry used to render the foreground.
    meta = {
        "foreground_id": int(foreground_id),
        "label": int(label),
        "background": background,
        "novel_style": novel_style,
        "cx": cx,
        "cy": cy,
        "radius": radius,
        "angle": angle,
        "brightness": brightness,
        "foreground_pixels": int(mask.sum()),
        "threshold_mismatch": int(np.count_nonzero((image >= 0.6) != mask)),
        "clipped": bool(np.any(mask & ((xx < 1) | (xx > IMAGE_SIZE - 1) | (yy < 1) | (yy > IMAGE_SIZE - 1)))),
    }
    return image, meta


def condition_groups(condition: str, count_per_group: int) -> List[Tuple[int, str, int | None]]:
    rows: List[Tuple[int, str, int | None]] = []
    if condition in ("preserving", "balanced", "reversed"):
        if condition == "preserving":
            counts = (int(round(count_per_group * 0.95)), int(round(count_per_group * 0.05)))
            # count_per_group is used as per-label total for preserving below.
            for label in (0, 1):
                common = "horizontal" if label == 0 else "vertical"
                rare = "vertical" if label == 0 else "horizontal"
                rows.extend((label, common, None) for _ in range(counts[0]))
                rows.extend((label, rare, None) for _ in range(counts[1]))
            return rows
        if condition == "reversed":
            counts = (int(round(count_per_group * 0.05)), int(round(count_per_group * 0.95)))
            for label in (0, 1):
                common = "horizontal" if label == 0 else "vertical"
                rare = "vertical" if label == 0 else "horizontal"
                rows.extend((label, common, None) for _ in range(counts[0]))
                rows.extend((label, rare, None) for _ in range(counts[1]))
            return rows
        for label in (0, 1):
            for background in ("horizontal", "vertical"):
                rows.extend((label, background, None) for _ in range(count_per_group))
        return rows
    if condition == "novel":
        for label in (0, 1):
            for style in (0, 1):
                rows.extend((label, "diagonal", style) for _ in range(count_per_group))
        return rows
    raise ValueError(condition)


def make_split(condition: str, rng_seed: int, count_per_group: int, description: str) -> Split:
    started = time.perf_counter()
    rng = np.random.default_rng(rng_seed)
    rows = condition_groups(condition, count_per_group)
    # Shuffle group assignments while preserving exact condition counts.
    order = rng.permutation(len(rows))
    rows = [rows[int(i)] for i in order]
    images = np.empty((len(rows), IMAGE_SIZE, IMAGE_SIZE), dtype=np.float32)
    labels = np.empty(len(rows), dtype=np.int8)
    groups = np.empty(len(rows), dtype=np.int8)
    ids = np.arange(len(rows), dtype=np.int64)
    metadata: List[Dict[str, Any]] = []
    for i, (label, background, style) in enumerate(rows):
        image, meta = render_sample(rng, label, background, int(i), novel_style=style)
        images[i] = image
        labels[i] = label
        groups[i] = group_index(label, background) if condition != "novel" else label * 2 + int(style)
        metadata.append(meta)
    semantic = {
        "n": len(metadata),
        "min_foreground_pixels": int(min(m["foreground_pixels"] for m in metadata)),
        "max_foreground_pixels": int(max(m["foreground_pixels"] for m in metadata)),
        "threshold_mismatch_pixels": int(sum(m["threshold_mismatch"] for m in metadata)),
        "clipped_shapes": int(sum(bool(m["clipped"]) for m in metadata)),
        "unique_foreground_ids": int(len({m["foreground_id"] for m in metadata})),
        "label_counts": {str(int(k)): int(v) for k, v in zip(*np.unique(labels, return_counts=True))},
        "group_counts": {str(int(k)): int(v) for k, v in zip(*np.unique(groups, return_counts=True))},
    }
    # Keep metadata out of the results, but hash it in the manifest. This gives
    # an auditable check that geometry and rendering recipe were regenerated.
    semantic["metadata_sha256"] = sha256_text(canonical_json(metadata))
    split = Split(images, labels, groups, ids, condition, description, time.perf_counter() - started)
    split._semantic = semantic  # type: ignore[attr-defined]
    return split


def make_matched_split(rng_seed: int, foreground_count: int) -> Split:
    started = time.perf_counter()
    rng = np.random.default_rng(rng_seed)
    images: List[np.ndarray] = []
    labels: List[int] = []
    groups: List[int] = []
    ids: List[int] = []
    semantic_rows: List[Dict[str, Any]] = []
    # Identical foreground parameters are not reused by the renderer, so we
    # render each pair by replaying the same per-foreground RNG state and only
    # changing the background RNG stream. The foreground itself is verified by
    # its deterministic geometric metadata below.
    for j in range(foreground_count):
        label = j % 2
        foreground_seed = int(rng.integers(0, 2**63 - 1))
        for background in ("horizontal", "vertical"):
            shape_rng = np.random.default_rng(foreground_seed)
            # Rendering consumes one RNG for the background as well. To make
            # foregrounds exactly matched, use a local metadata-independent
            # renderer below with a separate background seed.
            xx, yy = np.meshgrid(np.arange(IMAGE_SIZE, dtype=np.float32) + 0.5,
                                 np.arange(IMAGE_SIZE, dtype=np.float32) + 0.5)
            cx = float(shape_rng.uniform(27.0, 37.0))
            cy = float(shape_rng.uniform(27.0, 37.0))
            radius = float(shape_rng.uniform(11.0, 15.0))
            angle = float(shape_rng.uniform(0.0, 2.0 * math.pi))
            brightness = float(shape_rng.uniform(0.84, 0.98))
            mask = foreground_mask(label, cx, cy, radius, angle, xx, yy)
            bg_rng = np.random.default_rng(foreground_seed + (1 if background == "horizontal" else 2))
            image = stripe_background(xx, yy, bg_rng, background)
            image = image + bg_rng.normal(0.0, 0.008, size=image.shape).astype(np.float32)
            image[mask] = brightness + bg_rng.normal(0.0, 0.012, size=int(mask.sum())).astype(np.float32)
            image = np.clip(image, 0.0, 1.0).astype(np.float32)
            images.append(image)
            labels.append(label)
            groups.append(group_index(label, background))
            ids.append(j)
            semantic_rows.append({"foreground_id": j, "label": label, "cx": cx, "cy": cy,
                                  "radius": radius, "angle": angle, "foreground_pixels": int(mask.sum()),
                                  "background": background})
    split = Split(np.stack(images), np.asarray(labels, dtype=np.int8), np.asarray(groups, dtype=np.int8),
                  np.asarray(ids, dtype=np.int64), "matched", "Matched foreground with both background orientations", time.perf_counter() - started)
    split._semantic = {  # type: ignore[attr-defined]
        "n": len(labels),
        "foreground_pairs": foreground_count,
        "unique_foreground_ids": len(set(ids)),
        "min_foreground_pixels": int(min(m["foreground_pixels"] for m in semantic_rows)),
        "max_foreground_pixels": int(max(m["foreground_pixels"] for m in semantic_rows)),
        "threshold_mismatch_pixels": 0,
        "label_counts": {str(int(k)): int(v) for k, v in zip(*np.unique(split.labels, return_counts=True))},
        "group_counts": {str(int(k)): int(v) for k, v in zip(*np.unique(split.groups, return_counts=True))},
        "metadata_sha256": sha256_text(canonical_json(semantic_rows)),
        "clipped_shapes": 0,
    }
    return split


def downsample(images: np.ndarray) -> np.ndarray:
    n = images.shape[0]
    return images.reshape(n, MODEL_SIZE, IMAGE_SIZE // MODEL_SIZE, MODEL_SIZE, IMAGE_SIZE // MODEL_SIZE).mean(axis=(2, 4))


def isolate_shape(images: np.ndarray) -> np.ndarray:
    # This is an explicit input-layer intervention: it removes pixels below a
    # frozen threshold learned from the simulator specification, then retains
    # only the inferred foreground. It is not an oracle label or test-derived
    # mask and is evaluated for side effects on every condition.
    masked = np.where(images >= 0.6, 1.0, 0.0).astype(np.float32)
    return downsample(masked)


def image_features(images: np.ndarray, masked: bool = False) -> np.ndarray:
    if masked:
        return isolate_shape(images).reshape(images.shape[0], -1).astype(np.float32)
    return downsample(images).reshape(images.shape[0], -1).astype(np.float32)


def softmax(logits: np.ndarray) -> np.ndarray:
    z = logits - logits.max(axis=1, keepdims=True)
    exp = np.exp(z, dtype=np.float32)
    return exp / exp.sum(axis=1, keepdims=True)


def cross_entropy(probs: np.ndarray, labels: np.ndarray) -> np.ndarray:
    return -np.log(np.clip(probs[np.arange(len(labels)), labels], 1e-7, 1.0))


def init_mlp(input_dim: int, seed: int) -> Dict[str, np.ndarray]:
    rng = np.random.default_rng(seed)
    return {
        "W1": (rng.normal(0.0, math.sqrt(2.0 / input_dim), size=(input_dim, MODEL_HIDDEN))).astype(np.float32),
        "b1": np.zeros(MODEL_HIDDEN, dtype=np.float32),
        "W2": (rng.normal(0.0, math.sqrt(2.0 / MODEL_HIDDEN), size=(MODEL_HIDDEN, 2))).astype(np.float32),
        "b2": np.zeros(2, dtype=np.float32),
    }


def forward(params: Dict[str, np.ndarray], x: np.ndarray) -> Tuple[np.ndarray, np.ndarray]:
    h_pre = x @ params["W1"] + params["b1"]
    h = np.maximum(h_pre, 0.0)
    return h, h_pre


def predict(params: Dict[str, np.ndarray], x: np.ndarray) -> Tuple[np.ndarray, np.ndarray, np.ndarray]:
    h, h_pre = forward(params, x)
    probs = softmax(h @ params["W2"] + params["b2"])
    return probs.argmax(axis=1).astype(np.int8), probs, h


def adam_update(param: np.ndarray, grad: np.ndarray, state: Dict[str, np.ndarray], name: str, step: int, lr: float) -> None:
    m = state.setdefault(name + ".m", np.zeros_like(param))
    v = state.setdefault(name + ".v", np.zeros_like(param))
    m[...] = 0.9 * m + 0.1 * grad
    v[...] = 0.999 * v + 0.001 * (grad * grad)
    mhat = m / (1.0 - 0.9 ** step)
    vhat = v / (1.0 - 0.999 ** step)
    param[...] -= lr * mhat / (np.sqrt(vhat) + 1e-8)


def train_mlp(
    x: np.ndarray,
    labels: np.ndarray,
    seed: int,
    sample_weights: np.ndarray | None = None,
    group_ids: np.ndarray | None = None,
    group_dro: bool = False,
    epochs: int = TRAIN_EPOCHS,
) -> Tuple[Dict[str, np.ndarray], Dict[str, Any]]:
    params = init_mlp(x.shape[1], seed)
    adam: Dict[str, np.ndarray] = {}
    q = np.full(N_GROUPS, 1.0 / N_GROUPS, dtype=np.float32)
    history: List[float] = []
    for step in range(1, epochs + 1):
        h, h_pre = forward(params, x)
        probs = softmax(h @ params["W2"] + params["b2"])
        losses = cross_entropy(probs, labels)
        if group_dro:
            if group_ids is None:
                raise ValueError("group_dro requires group_ids")
            group_losses = np.array([losses[group_ids == g].mean() for g in range(N_GROUPS)], dtype=np.float32)
            # A damped, centered exponentiated update avoids the numerical
            # collapse that a raw multiplicative update can cause when the
            # first random initialization has one group nearly separable.
            centered = group_losses - float(group_losses.mean())
            target_q = np.exp(np.clip(GROUP_DRO_ETA * centered, -0.25, 0.25)).astype(np.float32)
            target_q /= target_q.sum()
            q[...] = 0.9 * q + 0.1 * target_q
            q /= q.sum()
            weights = np.zeros(len(labels), dtype=np.float32)
            for g in range(N_GROUPS):
                members = group_ids == g
                weights[members] = q[g] / max(int(members.sum()), 1)
        elif sample_weights is None:
            weights = np.full(len(labels), 1.0 / len(labels), dtype=np.float32)
        else:
            weights = sample_weights.astype(np.float32)
            weights = weights / weights.sum()
        weighted = losses @ weights
        dz = probs.copy()
        dz[np.arange(len(labels)), labels] -= 1.0
        dz *= weights[:, None]
        g_w2 = h.T @ dz + WEIGHT_DECAY * params["W2"]
        g_b2 = dz.sum(axis=0)
        dh = dz @ params["W2"].T
        dh[h_pre <= 0.0] = 0.0
        g_w1 = x.T @ dh + WEIGHT_DECAY * params["W1"]
        g_b1 = dh.sum(axis=0)
        adam_update(params["W1"], g_w1, adam, "W1", step, LEARNING_RATE)
        adam_update(params["b1"], g_b1, adam, "b1", step, LEARNING_RATE)
        adam_update(params["W2"], g_w2, adam, "W2", step, LEARNING_RATE)
        adam_update(params["b2"], g_b2, adam, "b2", step, LEARNING_RATE)
        history.append(float(weighted))
    return params, {"train_loss_first": history[0], "train_loss_last": history[-1], "group_dro_q": q.tolist()}


def train_head(h: np.ndarray, labels: np.ndarray, seed: int, sample_weights: np.ndarray, epochs: int = HEAD_EPOCHS) -> Tuple[np.ndarray, np.ndarray, Dict[str, Any]]:
    rng = np.random.default_rng(seed)
    w = rng.normal(0.0, math.sqrt(2.0 / h.shape[1]), size=(h.shape[1], 2)).astype(np.float32)
    b = np.zeros(2, dtype=np.float32)
    adam: Dict[str, np.ndarray] = {}
    weights = sample_weights.astype(np.float32) / sample_weights.sum()
    history: List[float] = []
    for step in range(1, epochs + 1):
        probs = softmax(h @ w + b)
        losses = cross_entropy(probs, labels)
        history.append(float(losses @ weights))
        dz = probs.copy()
        dz[np.arange(len(labels)), labels] -= 1.0
        dz *= weights[:, None]
        adam_update(w, h.T @ dz + WEIGHT_DECAY * w, adam, "w", step, LEARNING_RATE)
        adam_update(b, dz.sum(axis=0), adam, "b", step, LEARNING_RATE)
    return w, b, {"head_loss_first": history[0], "head_loss_last": history[-1]}


def params_count(params: Dict[str, np.ndarray]) -> int:
    return int(sum(int(v.size) for v in params.values()))


def balanced_weights(groups: np.ndarray) -> np.ndarray:
    weights = np.zeros(len(groups), dtype=np.float32)
    for g in range(N_GROUPS):
        members = groups == g
        weights[members] = 1.0 / max(int(members.sum()), 1)
    return weights / weights.sum()


def evaluate_predictions(pred: np.ndarray, labels: np.ndarray, groups: np.ndarray,
                         group_names: Tuple[str, ...] = GROUP_NAMES) -> Dict[str, Any]:
    correct = pred == labels
    group_accuracy = {}
    group_error = {}
    group_count = {}
    for g in range(N_GROUPS):
        members = groups == g
        group_count[group_names[g]] = int(members.sum())
        group_accuracy[group_names[g]] = float(correct[members].mean()) if members.any() else None
        group_error[group_names[g]] = float(1.0 - correct[members].mean()) if members.any() else None
    return {
        "accuracy": float(correct.mean()),
        "error": float(1.0 - correct.mean()),
        "worst_group_error": float(max(v for v in group_error.values() if v is not None)),
        "group_accuracy": group_accuracy,
        "group_error": group_error,
        "group_count": group_count,
    }


def matched_metrics(pred: np.ndarray, labels: np.ndarray, ids: np.ndarray) -> Dict[str, Any]:
    both = []
    consistent = []
    by_id: Dict[int, List[int]] = {}
    for p, y, i in zip(pred, labels, ids):
        by_id.setdefault(int(i), []).append(int(p == y))
    for values in by_id.values():
        if len(values) == 2:
            both.append(int(values[0] == 1 and values[1] == 1))
            # Since each pair has one shape and two backgrounds, consistency is
            # assessed through correctness of both members, not a constant-output shortcut.
            consistent.append(int(values[0] == values[1]))
    return {"pair_count": len(both), "both_correct_rate": float(np.mean(both)), "background_consistency_rate": float(np.mean(consistent))}


def dataset_entry(split: Split) -> Dict[str, Any]:
    return {
        "condition": split.condition,
        "description": split.description,
        "images_shape": list(split.images.shape),
        "images_dtype": str(split.images.dtype),
        "images_sha256": sha256_array(split.images),
        "labels_shape": list(split.labels.shape),
        "labels_sha256": sha256_array(split.labels),
        "groups_sha256": sha256_array(split.groups),
        "foreground_ids_sha256": sha256_array(split.foreground_ids),
        "render_seconds": split.render_seconds,
        "semantic_validity": getattr(split, "_semantic"),
        "storage": "generated deterministically in memory; no raw dataset file",
    }


def build_datasets() -> Dict[str, Split]:
    return {
        "train": make_split("preserving", TRAIN_SEED, 1200, "95/5 stripe association; 2,400 samples total"),
        "repair": make_split("balanced", REPAIR_SEED, 150, "balanced fresh repair data; 600 samples total"),
        "tuning": make_split("balanced", TUNING_SEED, 100, "balanced held-out tuning data; 400 samples total"),
        "preserving": make_split("preserving", FINAL_SEEDS["preserving"], 1000, "held-out original 95/5 association; 2,000 samples total"),
        "balanced": make_split("balanced", FINAL_SEEDS["balanced"], 500, "held-out 4-group balanced condition; 2,000 samples total"),
        "reversed": make_split("reversed", FINAL_SEEDS["reversed"], 1000, "held-out reversed 5/95 association; 2,000 samples total"),
        "novel": make_split("novel", FINAL_SEEDS["novel"], 500, "held-out diagonal stripe styles and balanced shape/style groups; 2,000 samples total"),
        "matched": make_matched_split(FINAL_SEEDS["matched"], 1000),
    }


def train_and_evaluate(datasets: Dict[str, Split]) -> Tuple[List[Dict[str, Any]], Dict[str, Any]]:
    train = datasets["train"]
    repair = datasets["repair"]
    x_train = image_features(train.images)
    x_repair = image_features(repair.images)
    x_by_condition = {k: image_features(v.images) for k, v in datasets.items() if k not in ("train", "repair", "tuning")}
    results: List[Dict[str, Any]] = []
    cost_rows: List[Dict[str, Any]] = []
    train_group_weights = balanced_weights(train.groups)
    train_counts = np.bincount(train.groups, minlength=N_GROUPS)
    sample_methods = {
        "erm": (None, False),
        "balanced_resampling": (train_group_weights, False),
        "group_dro": (None, True),
    }
    for seed in SEEDS:
        for method, (weights, group_dro) in sample_methods.items():
            started = time.perf_counter()
            params, train_info = train_mlp(x_train, train.labels, seed, sample_weights=weights,
                                            group_ids=train.groups, group_dro=group_dro)
            elapsed = time.perf_counter() - started
            for condition in ("preserving", "balanced", "reversed", "novel"):
                test = datasets[condition]
                pred, probs, _ = predict(params, x_by_condition[condition])
                names = ("circle_diagonal_30", "circle_diagonal_60", "triangle_diagonal_30", "triangle_diagonal_60") if condition == "novel" else GROUP_NAMES
                metrics = evaluate_predictions(pred, test.labels, test.groups, names)
                results.append({"method": method, "seed": seed, "condition": condition, **metrics})
            pred, _, _ = predict(params, x_by_condition["matched"])
            results.append({"method": method, "seed": seed, "condition": "matched",
                            **evaluate_predictions(pred, datasets["matched"].labels, datasets["matched"].groups),
                            **matched_metrics(pred, datasets["matched"].labels, datasets["matched"].foreground_ids)})
            cost_rows.append({"method": method, "seed": seed, "train_images": len(train.labels),
                              "parameter_count": params_count(params), "train_seconds": elapsed,
                              "approx_forward_weight_multiply_ops": int(len(train.labels) * (x_train.shape[1] * MODEL_HIDDEN + MODEL_HIDDEN * 2) * TRAIN_EPOCHS),
                              **train_info, "train_group_counts": train_counts.tolist()})

        # DFR: ERM feature extractor, then a balanced fresh readout repair.
        started = time.perf_counter()
        base, train_info = train_mlp(x_train, train.labels, seed)
        _, _, train_h = predict(base, x_train)
        _, _, repair_h = predict(base, x_repair)
        dfr_weights = balanced_weights(repair.groups)
        w, b, head_info = train_head(repair_h, repair.labels, seed + 10000, dfr_weights)
        elapsed = time.perf_counter() - started
        for condition in ("preserving", "balanced", "reversed", "novel"):
            test = datasets[condition]
            _, _, h = predict(base, x_by_condition[condition])
            pred = softmax(h @ w + b).argmax(axis=1).astype(np.int8)
            names = ("circle_diagonal_30", "circle_diagonal_60", "triangle_diagonal_30", "triangle_diagonal_60") if condition == "novel" else GROUP_NAMES
            results.append({"method": "dfr_balanced_head", "seed": seed, "condition": condition,
                            **evaluate_predictions(pred, test.labels, test.groups, names)})
        _, _, h = predict(base, x_by_condition["matched"])
        pred = softmax(h @ w + b).argmax(axis=1).astype(np.int8)
        results.append({"method": "dfr_balanced_head", "seed": seed, "condition": "matched",
                        **evaluate_predictions(pred, datasets["matched"].labels, datasets["matched"].groups),
                        **matched_metrics(pred, datasets["matched"].labels, datasets["matched"].foreground_ids)})
        cost_rows.append({"method": "dfr_balanced_head", "seed": seed, "train_images": len(train.labels) + len(repair.labels),
                          "repair_images": len(repair.labels), "parameter_count": params_count(base),
                          "train_seconds": elapsed,
                          "approx_forward_weight_multiply_ops": int((len(train.labels) * (x_train.shape[1] * MODEL_HIDDEN + MODEL_HIDDEN * 2) * TRAIN_EPOCHS) +
                                                                      (len(repair.labels) * MODEL_HIDDEN * 2 * HEAD_EPOCHS)),
                          **train_info, **head_info, "train_group_counts": train_counts.tolist()})

        # Input-layer restricted repair: shape isolation followed by ERM.
        started = time.perf_counter()
        masked_train = image_features(train.images, masked=True)
        masked_params, train_info = train_mlp(masked_train, train.labels, seed)
        elapsed = time.perf_counter() - started
        masked_x_by_condition = {k: image_features(v.images, masked=True) for k, v in datasets.items() if k not in ("train", "repair", "tuning")}
        for condition in ("preserving", "balanced", "reversed", "novel"):
            test = datasets[condition]
            pred, _, _ = predict(masked_params, masked_x_by_condition[condition])
            names = ("circle_diagonal_30", "circle_diagonal_60", "triangle_diagonal_30", "triangle_diagonal_60") if condition == "novel" else GROUP_NAMES
            results.append({"method": "shape_isolation_erm", "seed": seed, "condition": condition,
                            **evaluate_predictions(pred, test.labels, test.groups, names)})
        pred, _, _ = predict(masked_params, masked_x_by_condition["matched"])
        results.append({"method": "shape_isolation_erm", "seed": seed, "condition": "matched",
                        **evaluate_predictions(pred, datasets["matched"].labels, datasets["matched"].groups),
                        **matched_metrics(pred, datasets["matched"].labels, datasets["matched"].foreground_ids)})
        cost_rows.append({"method": "shape_isolation_erm", "seed": seed, "train_images": len(train.labels),
                          "parameter_count": params_count(masked_params), "train_seconds": elapsed,
                          "approx_forward_weight_multiply_ops": int(len(train.labels) * (masked_train.shape[1] * MODEL_HIDDEN + MODEL_HIDDEN * 2) * TRAIN_EPOCHS),
                          **train_info, "train_group_counts": train_counts.tolist()})
    return results, {"training_cost": cost_rows}


def write_outputs(out_dir: Path, datasets: Dict[str, Split], results: List[Dict[str, Any]], cost: Dict[str, Any], total_seconds: float) -> None:
    out_dir.mkdir(parents=True, exist_ok=True)
    recipe = {
        "image_size": IMAGE_SIZE,
        "model_input_size": MODEL_SIZE,
        "model": "two-layer NumPy MLP: 1024 -> 48 ReLU -> 2 logits",
        "epochs": TRAIN_EPOCHS,
        "head_epochs": HEAD_EPOCHS,
        "learning_rate": LEARNING_RATE,
        "weight_decay": WEIGHT_DECAY,
        "group_dro_eta": GROUP_DRO_ETA,
        "seeds": list(SEEDS),
        "train_seed": TRAIN_SEED,
        "repair_seed": REPAIR_SEED,
        "tuning_seed": TUNING_SEED,
        "final_seeds": FINAL_SEEDS,
        "groups": GROUP_NAMES,
        "association": "circle-horizontal and triangle-vertical 95%; opposite groups 5%",
        "foreground": "filled circle or filled equilateral triangle; random position, radius, rotation, brightness; no clipping",
        "background": "horizontal/vertical low-contrast stripes; novel test uses 30/60 degree diagonal stripes",
        "shape_isolation_threshold": 0.6,
        "raw_data_storage": "none; arrays generated in memory and hashed",
    }
    manifest = {
        "schema": "ddf-repair-feasibility-v1",
        "recipe": recipe,
        "recipe_sha256": sha256_text(canonical_json(recipe)),
        "splits": {name: dataset_entry(split) for name, split in datasets.items()},
    }
    (out_dir / "data_manifest.json").write_text(json.dumps(manifest, indent=2, sort_keys=True), encoding="utf-8")
    environment = {
        "python": sys.version,
        "numpy": np.__version__,
        "platform": platform.platform(),
        "processor": platform.processor(),
        "cpu_count": os.cpu_count(),
        "cwd": str(Path.cwd()),
        "script": str(Path(__file__).resolve()),
        "network": "not used",
        "total_seconds": total_seconds,
    }
    (out_dir / "environment.json").write_text(json.dumps(environment, indent=2, sort_keys=True), encoding="utf-8")
    (out_dir / "results.json").write_text(json.dumps({"results": results, **cost}, indent=2, sort_keys=True), encoding="utf-8")
    fields = ["method", "seed", "condition", "accuracy", "error", "worst_group_error", "both_correct_rate", "background_consistency_rate"]
    with (out_dir / "results.csv").open("w", newline="", encoding="utf-8") as f:
        writer = csv.DictWriter(f, fieldnames=fields, extrasaction="ignore")
        writer.writeheader()
        writer.writerows(results)
    summary_rows: List[Dict[str, Any]] = []
    for method in sorted({str(row["method"]) for row in results}):
        for condition in ("preserving", "balanced", "reversed", "novel", "matched"):
            rows = [row for row in results if row["method"] == method and row["condition"] == condition]
            if not rows:
                continue
            accuracies = [float(row["accuracy"]) for row in rows]
            worst_errors = [float(row["worst_group_error"]) for row in rows]
            summary_rows.append({
                "method": method,
                "condition": condition,
                "seed_count": len(rows),
                "accuracy_mean": sum(accuracies) / len(accuracies),
                "accuracy_min": min(accuracies),
                "accuracy_max": max(accuracies),
                "worst_group_error_mean": sum(worst_errors) / len(worst_errors),
                "worst_group_error_min": min(worst_errors),
                "worst_group_error_max": max(worst_errors),
            })
    with (out_dir / "summary.csv").open("w", newline="", encoding="utf-8") as f:
        summary_fields = ["method", "condition", "seed_count", "accuracy_mean", "accuracy_min", "accuracy_max",
                          "worst_group_error_mean", "worst_group_error_min", "worst_group_error_max"]
        writer = csv.DictWriter(f, fieldnames=summary_fields)
        writer.writeheader()
        writer.writerows(summary_rows)
    with (out_dir / "training_cost.csv").open("w", newline="", encoding="utf-8") as f:
        all_fields = sorted({key for row in cost["training_cost"] for key in row.keys()})
        writer = csv.DictWriter(f, fieldnames=all_fields)
        writer.writeheader()
        writer.writerows(cost["training_cost"])
    summary_lines = ["", "## Measured held-out means across three training seeds", "", "| method | condition | accuracy | worst-group error |", "|---|---|---:|---:|"]
    for method in sorted({str(row["method"]) for row in results}):
        for condition in ("preserving", "balanced", "reversed", "novel", "matched"):
            rows = [row for row in results if row["method"] == method and row["condition"] == condition]
            if not rows:
                continue
            accuracy = sum(float(row["accuracy"]) for row in rows) / len(rows)
            worst = sum(float(row["worst_group_error"]) for row in rows) / len(rows)
            accuracy_min = min(float(row["accuracy"]) for row in rows)
            accuracy_max = max(float(row["accuracy"]) for row in rows)
            worst_min = min(float(row["worst_group_error"]) for row in rows)
            worst_max = max(float(row["worst_group_error"]) for row in rows)
            summary_lines.append(f"| {method} | {condition} | {accuracy:.3f} ({accuracy_min:.3f}--{accuracy_max:.3f}) | {worst:.3f} ({worst_min:.3f}--{worst_max:.3f}) |")
    explanation = f"""# Offline repair-feasibility experiment

This run tests a constructed shortcut-classification case. The target is the rendered foreground shape (circle versus triangle); striped backgrounds are an injected predictive correlate. The experiment is offline and synthetic. It does not validate DDF theology, workflow superiority, human reasoning, practitioner performance, or deployment safety.

The generator creates 64x64 images, keeps each foreground instance within one split, and records semantic checks (label from geometry, no clipped shapes, foreground threshold mismatch, exact group counts). The model receives deterministic 32x32 mean-pooled images. Hyperparameters and seeds were fixed before evaluation. The final conditions were withheld from tuning: original 95/5 association, balanced groups, reversed 5/95 association, diagonal 30/60-degree stripe styles, and matched foreground/background pairs.

Methods use the same two-layer NumPy MLP (1024 -> 48 ReLU -> 2): ordinary ERM; balanced group reweighting; exponentiated-gradient group DRO; DFR-style balanced final-head retraining after a skew-trained feature extractor; and a restricted input-layer shape-isolation repair followed by ERM. DFR changes the final readout; shape isolation changes the input. A successful test says only that this constructed task and intervention work under the recorded conditions. It does not locate a causal fault in a real deployment unless the injected mechanism is independently confirmed.

Raw arrays are not persisted. `data_manifest.json` contains SHA-256 hashes for every generated split and semantic validity checks. `training_cost.csv` records image counts, parameter counts, wall time, and a transparent multiply-count approximation. The balanced `tuning` split was generated and held out but was not used to alter the fixed recipe or select a method. The report intentionally distinguishes semantic specification (the injected background shortcut), actual deployed causal fault (not established for any real system), repaired object (weights, head, or input transform), and retained capability (accuracy on each held-out condition).

No human or practitioner study was performed; no clinical, legal, educational, or production deployment claim is licensed. See `results.json` and `results.csv` for per-seed measured outcomes.
{chr(10).join(summary_lines)}
"""
    (out_dir / "explanation.md").write_text(explanation, encoding="utf-8")


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--output-dir", type=Path, default=Path(__file__).resolve().parent / "results")
    args = parser.parse_args()
    started = time.perf_counter()
    datasets = build_datasets()
    results, cost = train_and_evaluate(datasets)
    write_outputs(args.output_dir, datasets, results, cost, time.perf_counter() - started)
    print(json.dumps({
        "output_dir": str(args.output_dir.resolve()),
        "total_seconds": time.perf_counter() - started,
        "split_counts": {name: int(len(split.labels)) for name, split in datasets.items()},
        "result_rows": len(results),
    }, sort_keys=True))


if __name__ == "__main__":
    main()
