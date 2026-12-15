"""Four-qubit implementation of the symmetric five-row experiment, Section 8.

Run directly for an offline test. No account, cloud jobs or credentials here.
Bit order is (a,d,f), with f the least significant recorded bit. The fourth
qubit g is deliberately unobserved. See ibm-experiment.md for the protocol.
"""

from itertools import product
from math import acos, sqrt
from random import Random

import numpy as np
from qiskit import QuantumCircuit
from qiskit.quantum_info import Statevector

PROBES = ("Z+", "Z-", "X+", "X-", "Y+", "Y-")
SETTINGS = (0.20, 0.10, 0.05)
PAIRS = (3, 5, 6)


def setup(probe: str):
    if probe not in PROBES:
        raise ValueError(probe)
    p = QuantumCircuit(1)
    if probe == "Z-":
        p.x(0)
    if probe[0] in "XY":
        p.h(0)
        if probe[0] == "Y":
            p.s(0)
        if probe[1] == "-":
            p.z(0)
    return p


def measurement(tau: float, r: int):
    """Realize both POVMs with the same gate pattern and two varying angles."""
    if not (0 < tau <= 0.25 and r in (1, 2)):
        raise ValueError((tau, r))
    x, y = 2 * acos(1 / sqrt(r)), 2 * acos(2 * tau * sqrt(r))
    return angle_circuit(x, y)


def angle_circuit(x, y):
    d, f, a, g = range(4)
    qc = QuantumCircuit(4)
    # Success amplitudes for d=0,1 are 1/sqrt(r), 2*tau*sqrt(r).
    qc.ry((x + y) / 2, f)
    qc.cx(d, f)
    qc.ry((x - y) / 2, f)
    qc.cx(d, f)
    # Only the rejected y branch occupies g=1. Its phase cannot interfere.
    qc.rccx(d, f, g)
    qc.x(a)
    qc.x(g)
    qc.ch(g, a)
    qc.cs(a, d)
    qc.ch(g, d)
    # With g=1 before the flip, d=a=1 and the special word is 111.
    # Otherwise the two equal-weight branches interfere in X or -Y.
    qc.cx(a, f)
    qc.cx(d, f)
    return qc


def circuit(tau, r, probe):
    qc = QuantumCircuit(4, 3)
    qc.compose(setup(probe), [0], inplace=True)
    qc.barrier()
    qc.compose(measurement(tau, r), inplace=True)
    qc.measure([1, 0, 2], [0, 1, 2])
    return qc


def truth(tau, r, state):
    """Independent evaluation of the word effects in the manuscript."""
    x, y = state
    p = np.zeros(8)
    for w, b in zip((0, 3, 5, 6), (1, -1, 1j, -1j), strict=True):
        p[w] = abs(x / sqrt(r) + 2 * tau * sqrt(r) * b * y) ** 2 / 4
        p[w ^ 7] = (1 - 1 / r) * abs(x) ** 2 / 4
    p[7] += (1 - 4 * r * tau**2) * abs(y) ** 2
    return p


def schedule(stage):
    """Block, tau, measurement, Pauli probe. Each block has a preset order."""
    if stage not in ("pilot", "main"):
        raise ValueError(stage)
    for block in range(1 if stage == "pilot" else 3):
        settings = (0.1,) if stage == "pilot" else SETTINGS
        rows = list(product(settings, (1, 2), PROBES))
        Random((1701 if stage == "pilot" else 4100) + block).shuffle(rows)
        for tau, r, p in rows:
            yield block, tau, r, p


def test():
    rng = np.random.default_rng(7401)
    states = [Statevector.from_instruction(setup(name)).data for name in PROBES]
    for _ in range(32):
        v = rng.normal(size=2) + 1j * rng.normal(size=2)
        states.append(v / np.linalg.norm(v))
    for tau, r in product(SETTINGS, (1, 2)):
        qc = measurement(tau, r)
        for v in states:
            init = np.zeros(16, complex)
            init[:2] = v
            observed = Statevector(init).evolve(qc).probabilities([1, 0, 2])
            np.testing.assert_allclose(observed, truth(tau, r, v), atol=1e-12, rtol=0)
        for name, v in zip(PROBES, states):
            q = circuit(tau, r, name)
            wires = {
                q.find_bit(t.clbits[0]).index: q.find_bit(t.qubits[0]).index
                for t in q.data
                if t.operation.name == "measure"
            }
            p = Statevector.from_instruction(
                q.remove_final_measurements(inplace=False)
            ).probabilities([wires[i] for i in range(3)])
            np.testing.assert_allclose(p, truth(tau, r, v), atol=1e-12, rtol=0)
    print(
        f"Channel check passed for {len(states)} input states at each of six settings."
    )
    for tau in SETTINGS:
        delta = np.array([truth(tau, 2, v) - truth(tau, 1, v) for v in states[:6]])
        worst = max(
            abs(sum(row[w] for w in range(8) if w & mask == cell))
            for mask, cell, row in product(PAIRS, range(8), delta)
        )
        odd_gap = delta[0, [1, 2, 4, 7]].sum()
        np.testing.assert_allclose((worst, odd_gap), (3 * tau**2, 0.5), atol=1e-14)
        print(
            f"tau={tau:.2f}  largest pair change={worst:.4f}  Z+ odd change={odd_gap:.4f}"
        )


if __name__ == "__main__":
    test()
