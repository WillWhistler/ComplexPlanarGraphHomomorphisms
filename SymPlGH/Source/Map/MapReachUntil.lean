module

public import SymPlGH.Source.Map.MapComponentReachability

/-!
# Connectivity of a finite map from one closure run

`reachUntil` runs the closure rounds of `reachableFrom` and stops at the first round that adds no dart; it agrees
with the bounded closure (`reachUntil_eq`). A well-formed map in which every dart is reached from dart `0` is
connected (`connected_of_reachUntil`), by the symmetry of component reachability on a well-formed map.
-/

@[expose] public section

namespace SymPlGH.Source.MapCode

/-- Closure rounds from `S`, stopping at the first round that adds no dart. -/
def reachUntil (code : MapCode) : ℕ → Finset (Fin code.dartCount) → Finset (Fin code.dartCount)
  | 0, S => S
  | k + 1, S => if code.reachRound S = S then S else code.reachUntil k (code.reachRound S)

theorem reachRound_iterate_of_fixed (code : MapCode) {S : Finset (Fin code.dartCount)}
    (h : code.reachRound S = S) : ∀ k, code.reachRound^[k] S = S
  | 0 => rfl
  | k + 1 => by rw [Function.iterate_succ_apply, h]; exact code.reachRound_iterate_of_fixed h k

theorem reachUntil_eq (code : MapCode) :
    ∀ (k : ℕ) (S : Finset (Fin code.dartCount)), code.reachUntil k S = code.reachRound^[k] S
  | 0, _ => rfl
  | k + 1, S => by
    unfold reachUntil
    split_ifs with h
    · exact (code.reachRound_iterate_of_fixed h (k + 1)).symm
    · rw [Function.iterate_succ_apply]; exact code.reachUntil_eq k _

/-- A well-formed map in which every dart is reached from dart `0` is connected. -/
theorem connected_of_reachUntil (code : MapCode) (hwellFormed : code.WellFormed)
    (hnonempty : 0 < code.dartCount)
    (hreach : ∀ dart, dart ∈ code.reachUntil code.dartCount {(⟨0, hnonempty⟩ : Fin code.dartCount)}) :
    code.Connected := by
  have hfrom (dart : Fin code.dartCount) :
      Relation.ReflTransGen code.ComponentStep ⟨0, hnonempty⟩ dart := by
    have h := hreach dart
    rw [reachUntil_eq] at h
    exact (code.mem_reachableFrom_iff_reflTransGen _ dart).1 h
  intro start target
  exact (code.mem_reachableFrom_iff_reflTransGen start target).2
    ((code.reflTransGen_componentStep_symm hwellFormed (hfrom start)).trans (hfrom target))

end SymPlGH.Source.MapCode
