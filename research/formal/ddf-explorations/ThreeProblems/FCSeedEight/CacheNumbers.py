"""Pack the nonempty exclusion masks of one increasing-index search into Nat digits."""
from math import isqrt


def pack_cache(width, required):
    if width < 1:
        raise ValueError("The subset pool must have positive width")
    masks = {}
    for subset in required:
        if not 0 < subset < (1 << width):
            raise ValueError("A forbidden subset is empty or outside the pool")
        top = 1 << (subset.bit_length() - 1)
        prefix = subset ^ top
        masks[prefix] = masks.get(prefix, 0) | top
    size = max(2, 3 * len(masks) + 1)
    while any(size % i == 0 for i in range(2, isqrt(size) + 1)):
        size += 1
    keys = [0] * size
    values = [0] * size
    fuel = 1
    digits = max(width, max(((u + 1).bit_length() for u in masks), default=1))
    for u, mask in sorted(masks.items()):
        j = u % size
        steps = 1
        while keys[j]:
            j = (j + 1) % size
            steps += 1
        keys[j], values[j] = u + 1, mask
        fuel = max(fuel, steps)
    def pack(lanes):
        return sum(value << (digits * j) for j, value in enumerate(lanes))
    return digits, size - 1, fuel, pack(keys), pack(values)


def render_cache(width, depth, required, table, name):
    digits, size_pred, fuel, keys, values = pack_cache(width, required)
    cache = f"{table}_cache"
    return f"""private def {cache} : ScanCache := ⟨{digits},{size_pred},{fuel},{hex(keys)},{hex(values)}⟩

private theorem {cache}_ok : {cache}.check {table} := by decide +kernel

private theorem {name} : scanN {width} {table} {depth} 0 [0] :=
  ScanCache.sound {cache}_ok {width} {depth} 0 [0] (by decide +kernel)"""

