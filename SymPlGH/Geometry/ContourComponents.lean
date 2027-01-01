module

public import SymPlGH.Source.Map.MapGeneratedComponents
public import SymPlGH.Source.Permutation.PermutationEulerBound

/-!
# Components of a map whose pairing may fix darts

The identification of the executable component count of a map with the
proof-side component count of its two generating permutations assumes a well-formed map. The
argument uses only that the rotation is a bijection and the pairing an involution; this file
repeats it under these two hypotheses, so that it applies to a map cut along its off-tree
edges, whose pairing fixes the off-tree darts (Section 17).
-/

@[expose] public section

namespace SymPlGH.Geometry

open SymPlGH.Source SymPlGH.Source.MapCode

variable (code : MapCode) (hrot : Function.Bijective code.rotation)
  (hpair : Function.Involutive code.pairing)

include hrot hpair in
/-- One component step can be walked back. -/
theorem reverse_componentStep_reflTransGen' {source target : Fin code.dartCount}
    (hstep : code.ComponentStep source target) :
    Relation.ReflTransGen code.ComponentStep target source := by
  rcases hstep with hrotation | hpairing
  · obtain ⟨period, hpositive, _, hperiod⟩ :=
      Permutation.exists_period (Equiv.ofBijective code.rotation hrot) source
    have htablePeriod : (code.rotation^[period]) source = source := by
      rw [← Permutation.iterate_agree (Equiv.ofBijective code.rotation hrot) code.rotation
        (fun dart => rfl) period source]
      exact hperiod
    have hend : (code.rotation^[period - 1]) target = source := by
      calc (code.rotation^[period - 1]) target
          = (code.rotation^[period - 1]) (code.rotation source) := by rw [hrotation]
        _ = (code.rotation^[period]) source := by
          simpa only [show (period - 1).succ = period by omega] using
            (Function.iterate_succ_apply (f := code.rotation) (period - 1) source).symm
        _ = source := htablePeriod
    have hwalk := code.rotation_iterate_reflTransGen target (period - 1)
    rwa [hend] at hwalk
  · have hreverse : code.pairing target = source := by rw [← hpairing, hpair]
    exact Relation.ReflTransGen.single (Or.inr hreverse)

include hrot hpair in
/-- Component steps are symmetric up to reflexive transitive closure. -/
theorem reflTransGen_componentStep_symm' {source target : Fin code.dartCount}
    (hwalk : Relation.ReflTransGen code.ComponentStep source target) :
    Relation.ReflTransGen code.ComponentStep target source := by
  induction hwalk with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact (reverse_componentStep_reflTransGen' code hrot hpair hstep).trans ih

include hrot hpair in
/-- A dart is reachable exactly when it is in the same component. -/
theorem mem_reachableFrom_iff_eqvGen' (start target : Fin code.dartCount) :
    target ∈ code.reachableFrom start ↔ Relation.EqvGen code.ComponentStep start target := by
  rw [code.mem_reachableFrom_iff_reflTransGen]
  constructor
  · exact fun h => Relation.reflTransGen_le_eqvGen code.ComponentStep start target h
  · intro h
    induction h with
    | rel s t hstep => exact Relation.ReflTransGen.single hstep
    | refl s => exact Relation.ReflTransGen.refl
    | symm s t _ ih => exact reflTransGen_componentStep_symm' code hrot hpair ih
    | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2

include hrot hpair in
/-- **The executable component count** is the number of classes of the generated component
relation. -/
theorem componentCount_eq_natCard' :
    code.componentCount = Nat.card code.ComponentQuotient := by
  classical
  unfold componentCount
  calc ((Finset.univ : Finset (Fin code.dartCount)).filter code.IsComponentMinimum).card
      = ((Finset.univ : Finset (Fin code.dartCount)).filter
          (FiniteSetoid.IsMinimum (Relation.EqvGen.setoid code.ComponentStep))).card := by
        congr 1
        ext dart
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        unfold IsComponentMinimum FiniteSetoid.IsMinimum
        constructor
        · intro hmin target hrel
          exact hmin target ((mem_reachableFrom_iff_eqvGen' code hrot hpair dart target).2 hrel)
        · intro hmin target hreach
          exact hmin target ((mem_reachableFrom_iff_eqvGen' code hrot hpair dart target).1 hreach)
    _ = Nat.card code.ComponentQuotient :=
        FiniteSetoid.card_minima_eq_natCard_quotient (Relation.EqvGen.setoid code.ComponentStep)

include hrot hpair in
/-- The executable component count is the component count of the two generating
permutations. -/
theorem componentCount_eq_system :
    code.componentCount = (eulerComponentSystem (Equiv.ofBijective code.rotation hrot)
      ⟨code.pairing, code.pairing, hpair, hpair⟩).componentCount := by
  rw [componentCount_eq_natCard' code hrot hpair]
  unfold PermutationSystem.componentCount
  exact (Nat.card_congr (Quotient.congr (Equiv.refl _) (fun _ _ => Iff.rfl))).symm

end SymPlGH.Geometry
