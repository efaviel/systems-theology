"""Generate the formal six-block, nine-point FC example from its frozen record."""
import json
from pathlib import Path
from MatrixSource import prepare

HERE=Path(__file__).resolve().parent


def main():
    data=json.loads((HERE/"SymmetricSix.json").read_bytes())
    record=dict(family=data["family"],weights=data["weights"],tree=data["tree"],
                maps=data["anchors13"]+data["anchors14"])
    assert len(record["family"])==6
    assert len(record["maps"])==40
    prepare(9,0,record,-1,3,True,name="SymmetricSix",piece_budget=850)


if __name__=="__main__":
    main()

