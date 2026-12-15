"""Select one native four-wire circuit and keep it fixed for every setting."""

from math import acos, log1p, sqrt
from pathlib import Path

import numpy as np
from qiskit import QuantumCircuit, transpile
from qiskit.circuit import Parameter
from qiskit.quantum_info import Statevector

from ibm_circuits import angle_circuit, schedule, setup, truth

PAPER = Path(__file__).resolve().parent
ROOT = PAPER.parents[1] if PAPER.parent.name == "papers" else PAPER
WORK = ROOT / "build/research/quantum-panel-ibm/reproduction"
LAYOUTS = {
    "ibm_fez": {"wires": (22, 23, 16, 24), "star": True, "seed": 9},
    "ibm_marrakesh": {"wires": (54, 53, 39, 52), "star": True, "seed": 9},
}
BASIS = ["sx", "rz", "x", "cz"]


def template(star, seed):
    edges = [(0, 1), (1, 2), (1 if star else 2, 3)]
    q = QuantumCircuit(4, 3)
    q.compose(angle_circuit(Parameter("x"), Parameter("y")), inplace=True)
    q.measure([1, 0, 2], [0, 1, 2])
    return transpile(
        q,
        coupling_map=[list(edge) for a, b in edges for edge in [(a, b), (b, a)]],
        basis_gates=BASIS,
        optimization_level=3,
        seed_transpiler=seed,
    )


def embeddings(z, star):
    nbr = {}
    for pair in z["cz"]:
        i, j = map(int, pair.split(","))
        if f"{j},{i}" in z["cz"]:
            nbr.setdefault(i, set()).add(j)
    for i in nbr:
        for j in nbr[i]:
            for k in nbr[i] - {j}:
                for last in nbr[i if star else k] - {j, i, k}:
                    yield j, i, k, last


def select(calibration):
    best = None
    for star in (True, False):
        for seed in (9, 3, 71, 11, 15):
            t = template(star, seed)
            ops = [
                (inst.operation.name, tuple(t.find_bit(q).index for q in inst.qubits))
                for inst in t.data
                if inst.operation.name != "rz"
            ]
            for name, cal in calibration.items():
                for layout in embeddings(cal, star):
                    # A ranking heuristic only. Use the SX calibration as a proxy for X.
                    try:
                        cost = sum(
                            -log1p(
                                -cal["sx" if op == "x" else op][
                                    ",".join(str(layout[i]) for i in sites)
                                ]
                            )
                            for op, sites in ops
                        )
                    except (KeyError, ValueError):
                        continue
                    candidate = cost, name, layout, star, seed
                    if best is None or candidate < best:
                        best = candidate
    if best is None:
        raise RuntimeError("No connected, calibrated layout")
    cost, name, layout, star, seed = best
    return dict(backend=name, wires=layout, star=star, seed=seed, score=cost)


def compile_local(t, tau, r, probe):
    prep = transpile(setup(probe), basis_gates=BASIS, optimization_level=1)
    body = t.assign_parameters(
        {"x": 2 * acos(1 / sqrt(r)), "y": 2 * acos(2 * tau * sqrt(r))}
    )
    c = QuantumCircuit(4, 3)
    c.compose(prep, [t.layout.initial_index_layout()[0]], inplace=True)
    c.barrier()
    c.compose(body, inplace=True)
    wires = {
        c.find_bit(m.clbits[0]).index: c.find_bit(m.qubits[0]).index
        for m in c.data
        if m.operation.name == "measure"
    }
    sv = Statevector.from_instruction(c.remove_final_measurements(inplace=False))
    expected = truth(tau, r, Statevector.from_instruction(setup(probe)).data)
    np.testing.assert_allclose(
        sv.probabilities([wires[i] for i in range(3)]), expected, atol=1e-12, rtol=0
    )
    return c


def mapped(c, layout, backend):
    out = QuantumCircuit(backend.num_qubits, 3)
    out.compose(c, list(layout), [0, 1, 2], inplace=True)
    for inst in out.data:
        wires = tuple(out.find_bit(q).index for q in inst.qubits)
        if not set(wires).issubset(layout):
            raise ValueError("Unexpected qubit")
        if (
            inst.operation.name != "barrier"
            and not backend.target.instruction_supported(
                operation_name=inst.operation.name, qargs=wires
            )
        ):
            raise ValueError("Unsupported operation")
    return out


if __name__ == "__main__":
    for name, config in LAYOUTS.items():
        t = template(config["star"], config["seed"])
        for _, tau, r, p in list(schedule("main"))[:36]:
            compile_local(t, tau, r, p)
        print(name, config["wires"], t.count_ops(), "36 native circuits checked")
