"""Optional live execution. The offline analysis never imports this module."""

import json

from qiskit_ibm_runtime import SamplerV2

from ibm_circuits import schedule
from ibm_layout import WORK, LAYOUTS, compile_local, mapped, template


def require_open(service, instance, reserve):
    matches = [
        a
        for a in service.instances()
        if a.get("name") == "open-instance"
        and a.get("plan") == "open"
        and a.get("crn") == instance
    ]
    if (
        len(matches) != 1
        or ":us-east:" not in instance
        or service.active_instance() != instance
    ):
        raise RuntimeError("Requires the selected US East Open Plan instance")
    usage = service.usage()
    remaining = usage["usage_remaining_seconds"]
    print("Open plan seconds remaining", remaining, flush=True)
    if (
        usage.get("usage_limit_reached")
        or usage.get("usage_limit_ru") != 10
        or remaining < reserve
        or usage["usage_remaining_ru"] * 60 < reserve
    ):
        raise RuntimeError("Insufficient free allocation")


def run(service, instance, label):
    """Use an explicit US East account and the physical layouts from the paper."""
    if label not in ("pilot", "replica", "main0", "main1", "main2"):
        raise ValueError(label)
    stage, index, shots, cap = (
        ("pilot", 0, 4096, 40)
        if label in ("pilot", "replica")
        else ("main", int(label[-1]), 8192, 145)
    )
    require_open(service, instance, 0)
    name = "ibm_marrakesh" if label == "replica" else "ibm_fez"
    config = dict(backend=name, **LAYOUTS[name])
    WORK.mkdir(parents=True, exist_ok=True)
    rows = [row for row in schedule(stage) if row[0] == index]
    id_file = WORK / f"{label}.id"
    data_file = WORK / f"{label}.json"
    if data_file.exists():
        raise FileExistsError(data_file.name)
    if id_file.exists():
        job = service.job(id_file.read_text().strip())
    else:
        backend = service.backend(config["backend"], instance=instance)
        if (
            backend.configuration().simulator
            or backend.name != config["backend"]
            or not backend.status().operational
        ):
            raise RuntimeError("Real device unavailable")
        t = template(config["star"], config["seed"])
        tasks = [
            mapped(compile_local(t, tau, r, p), config["wires"], backend)
            for _, tau, r, p in rows
        ]
        sampler = SamplerV2(
            mode=backend,
            options={
                "max_execution_time": cap,
                "execution": {"init_qubits": True, "meas_type": "classified"},
                "twirling": {"enable_gates": False, "enable_measure": False},
                "dynamical_decoupling": {"enable": False},
                "environment": {"job_tags": [f"three-bit-panel-{label}"]},
            },
        )
        require_open(service, instance, cap + 15)
        if (
            backend.service.active_instance() != instance
            or 2 + shots * len(rows) * 0.00035 > cap
        ):
            raise RuntimeError("Instance or timing mismatch")
        print(label, backend.name, len(tasks), "circuits x", shots, flush=True)
        with id_file.open("x") as f:
            job = sampler.run(tasks, shots=shots)
            f.write(job.job_id())
    print(label, job.job_id(), job.status(), flush=True)
    if (
        job.backend().name != config["backend"]
        or job.backend().configuration().simulator
    ):
        raise RuntimeError("Wrong job backend")
    results = job.result(timeout=3600, poll_interval=6)
    samples = []
    for row, pub in zip(rows, results, strict=True):
        bits = pub.data.c
        counts = bits.get_counts()
        if (
            bits.num_bits != 3
            or bits.num_shots != shots
            or sum(counts.values()) != shots
        ):
            raise RuntimeError("Unexpected shots")
        samples.append(
            {"row": row, "counts": [counts.get(f"{w:03b}", 0) for w in range(8)]}
        )
    with (WORK / f"{label}.bits").open("wb") as f:
        for pub in results:
            f.write(pub.data.c.array.tobytes())
    metrics = job.metrics()
    report = dict(
        label=label,
        backend=config["backend"],
        shots=shots,
        results=samples,
        usage=metrics["usage"],
        timestamps=metrics["timestamps"],
    )
    with data_file.open("x") as f:
        json.dump(report, f, indent=2)
    print(
        label,
        job.status(),
        len(samples) * shots,
        "shots",
        report["usage"].get("qpu_charge_time_seconds"),
        "QPU seconds",
        report["timestamps"],
        flush=True,
    )
