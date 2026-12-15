"""Draw the same-input IBM Fez comparison from the count table (matplotlib)."""

from pathlib import Path
import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.lines import Line2D
from ibm_analysis import N, marginal, tv, pool, read_counts


def draw():
    a = pool(read_counts())
    m, n = [a[0.05, r, "Z+"] for r in (1, 2)]
    odds = [sum(h[i] for i in (1, 2, 4, 7)) for h in (m, n)]
    delta = [100 * (y - x) / N for x, y in zip(m, n, strict=True)]
    vals = [tv(marginal(delta, k)) for k in (6, 5, 3)] + [100 * (odds[1] - odds[0]) / N]
    ink, muted, teal, rust = "#132d41", "#415a6b", "#006f6c", "#af4021"
    paper = "#faf9f4"
    fig = plt.figure(figsize=(12, 7.2), dpi=160, facecolor=paper)

    def text(x, y, body, size, col=ink, weight="normal", **kw):
        fig.text(
            x,
            y,
            body,
            color=col,
            fontsize=size,
            weight=weight,
            family="DejaVu Sans",
            **kw,
        )

    def divider(y):
        fig.add_artist(
            Line2D(
                [0.049, 0.955], [y, y], transform=fig.transFigure, color="#ccd5d4", lw=1
            )
        )

    text(0.05, 0.925, "QUANTUM MEASUREMENT     /     IBM FEZ", 11, teal, "bold")
    text(0.95, 0.925, "ELIJAH FAVIEL", 11, ink, "bold", ha="right")
    divider(0.89)
    text(0.048, 0.807, "What did the pairs miss?", 31, ink, "bold")
    text(
        0.05,
        0.738,
        "Change in probability between two measurements on the same input",
        15,
        muted,
    )
    ax = fig.add_axes([0.269, 0.284, 0.667, 0.393], facecolor=paper)
    ax.set_axisbelow(True)
    ax.set_xlim(0, 50)
    ax.set_ylim(-0.55, 3.55)
    ax.set_xticks(range(0, 51, 10))
    ax.grid(axis="x", color="#d8dfdf", lw=1)
    ax.spines[:].set_visible(False)
    ax.set_yticks([])
    ax.tick_params(axis="x", colors=muted, labelsize=12, length=0, pad=9)
    ax.axvline(0, color="#8b9c9e", lw=1)
    for y, val, label, col in zip(
        [3, 2, 1, 0],
        vals,
        ["Bits 1 and 2", "Bits 1 and 3", "Bits 2 and 3", "All three bits"],
        [teal, teal, teal, rust],
        strict=True,
    ):
        ax.barh(y, val, height=0.51, color=col, edgecolor="none", zorder=2)
        ax.text(
            -1.25,
            y,
            label,
            fontsize=14,
            ha="right",
            va="center",
            color=ink,
            weight="bold" if y == 0 else "normal",
        )
        ax.text(
            val + 0.76,
            y,
            f"{val:.2f}",
            fontsize=14,
            ha="left",
            va="center",
            color=col,
            weight="bold",
        )
    text(0.598, 0.179, "Percentage points", 12, muted, ha="center")
    divider(0.145)
    text(
        0.05,
        0.091,
        "Each pair shows its largest change over all events. For three bits, we counted an odd number of ones.",
        11.6,
        ink,
    )
    text(
        0.05,
        0.043,
        f"Input |0⟩    ·    τ = 0.05    ·    {N:,} shots per measurement    ·    Odd parity rose from {100 * odds[0] / N:.2f}% to {100 * odds[1] / N:.2f}%.",
        11.6,
        muted,
    )
    fig.savefig(Path(__file__).with_name("ibm-fez.png"))
    plt.close(fig)


if __name__ == "__main__":
    draw()
