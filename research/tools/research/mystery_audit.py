"""Replay two historical comparisons with published inputs and exact arithmetic.

Run python -B tools/research/mystery_audit.py from the research directory.
The source links and limits of each calculation are in mysteries.md.
"""

from fractions import Fraction

if __package__:
    from .contrasts import Candidate, contrast
else:
    from contrasts import Candidate, contrast


# Hayakawa et al. (2019), Table 1. Order runs from earlier to later in BCE.
# https://doi.org/10.3847/2041-8213/ab42e4
REPORTS = {"Rm211": (679, 655), "K748": (677, 666), "80-7-19,19": (679, 670)}
# The solar event window is from https://doi.org/10.1038/s43247-024-01618-x
PARTICLES = (664, 663)


def possible_reports(extra_years: int = 0) -> dict[str, tuple[int, ...]]:
    """Expand both ends of the report windows only, retaining inclusive dates."""
    if type(extra_years) is not int or extra_years < 0:
        raise ValueError("Choose a nonnegative whole number of years")
    start, end = PARTICLES
    years = range(start, end - 1, -1)
    return {
        tablet: tuple(y for y in years if late - extra_years <= y <= early + extra_years)
        for tablet, (early, late) in REPORTS.items()
    }


def jupiter(day: int) -> tuple[Fraction, Fraction]:
    """Model the first interval of text A in Ossendrijver (2016), figure 2.

    https://doi.org/10.1126/science.aad8085
    The second curve is a constructed rival with the same total displacement.
    """
    if type(day) is not int or not 0 <= day <= 60:
        raise ValueError("Use an integer day from 0 to 60")
    initial = Fraction(12, 60)
    final = Fraction(9, 60) + Fraction(30, 60**2)
    current = initial + (final - initial) * day / 60
    return day * (initial + current) / 2, day * (initial + final) / 2


def same_record(days: tuple[int, ...], error: Fraction = Fraction(0)) -> bool:
    """Allow one unknown additive offset per curve and no discarded readings."""
    varying, steady = zip(*(jupiter(d) for d in days))
    bounds = [error] * len(days)
    result = contrast(Candidate(varying, bounds), Candidate(steady, bounds), days, f=0)
    return result.witness is not None


def main() -> None:
    dates = possible_reports()
    if dates != {"Rm211": (664, 663), "K748": (), "80-7-19,19": ()}:
        raise AssertionError("Unexpected intersections with the solar event")
    for padding in (0, 2, 6):
        possible = [name for name, years in possible_reports(padding).items() if years]
        print(f"Report windows extended by {padding} years at each end: {' | '.join(possible)}")

    end = jupiter(60)
    mid = jupiter(30)
    if end != (Fraction(43, 4),) * 2 or mid != (Fraction(91, 16), Fraction(43, 8)):
        raise AssertionError("Unexpected displacement in degrees")
    print("Jupiter displacement in degrees, varying and steady rates")
    for day in (0, 30, 60):
        first, second = jupiter(day)
        print(f"Day {day:2d}   {first!s:>5}   {second!s:>5}")

    # The fitted offset can split the midpoint discrepancy between two rows.
    # Each of the two candidates then has its own equal error allowance.
    boundary = (mid[0] - mid[1]) / 4
    for days, error, expected in (
        ((0, 60), Fraction(0), True),
        ((0, 30, 60), Fraction(0), False),
        ((0, 30, 60), Fraction(1, 16), False),
        ((0, 30, 60), boundary, True),
    ):
        overlap = same_record(days, error)
        if overlap != expected:
            raise AssertionError((days, error, overlap))
        print(f"Days {days}, error {error} degrees per model, shared record {overlap}")


if __name__ == "__main__":
    main()
