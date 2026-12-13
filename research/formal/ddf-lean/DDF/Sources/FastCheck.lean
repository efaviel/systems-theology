import DDF.Sources.Schema

/-!
# Linear-Time Uniqueness Verifier for Large Source Registries

Proves that a strictly increasing list of strings (under `Ord.compare a b == .lt`)
contains no duplicates, enabling O(n) kernel verification over registries
containing hundreds or thousands of primary source records.
-/

namespace DDF.Sources

/-- Linear O(n) check that every adjacent pair in a string list is strictly increasing
under `compare`. -/
def isSortedStrict : List String → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => (compare a b == .lt) && isSortedStrict (b :: rest)

private theorem not_mem_of_compare_lt_sorted {x : String} :
    ∀ {ys : List String}, isSortedStrict (x :: ys) = true → x ∉ ys
  | [], _ => by simp
  | y :: ys, h => by
    simp only [isSortedStrict, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨hxy, hrest⟩
    intro hmem
    cases List.mem_cons.mp hmem with
    | inl heq =>
      subst heq
      have hrefl : compare x x = .eq := Std.ReflCmp.compare_self
      rw [hrefl] at hxy
      exact nomatch hxy
    | inr htail =>
      have htrans : isSortedStrict (x :: ys) = true := by
        cases ys with
        | nil => simp [isSortedStrict]
        | cons z zs =>
          simp only [isSortedStrict, Bool.and_eq_true, beq_iff_eq] at hrest ⊢
          exact ⟨Std.TransCmp.lt_trans hxy hrest.1, hrest.2⟩
      exact not_mem_of_compare_lt_sorted htrans htail

/-- Strict lexicographic ordering implies `List.Nodup` in linear O(n) kernel work. -/
theorem isSortedStrict_nodup : ∀ {xs : List String}, isSortedStrict xs = true → xs.Nodup
  | [], _ => List.nodup_nil
  | [_], _ => List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩
  | a :: b :: rest, h => by
    have hnotmem : a ∉ b :: rest := not_mem_of_compare_lt_sorted h
    simp only [isSortedStrict, Bool.and_eq_true] at h
    exact List.nodup_cons.mpr ⟨hnotmem, isSortedStrict_nodup h.2⟩

/-- Fast O(n) check that all source IDs are non-empty and strictly sorted (hence unique). -/
def sourceIdsSortedValid (sources : List SourceRecord) : Bool :=
  sources.all (fun s => !s.id.isEmpty) &&
    isSortedStrict (sources.map SourceRecord.id)

theorem sourceIdsSortedValid_nodup {sources : List SourceRecord}
    (h : sourceIdsSortedValid sources = true) :
    (sources.map SourceRecord.id).Nodup := by
  simp only [sourceIdsSortedValid, Bool.and_eq_true] at h
  exact isSortedStrict_nodup h.2

end DDF.Sources
