module

public import PlanarHom.RadialPottsAssemblyRibbonMiddle
public import SymPlGH.Problem.Directed.DirectedCycleJordan
public import SymPlGH.Problem.ProperDiskArcSides
public import SymPlGH.Problem.ProperArcFamilyIsotopy
public import SymPlGH.Problem.Arc.ArcSweepFrontierTerminals
public import Mathlib.Data.Finset.Sort

/-!
# Common numbered crossings in two completed caps

The same oriented rim orders the old port addresses of the swept
diagram and the straight-leg frame. Numbering those ports by
their order gives one ordered roster for the two subdivided cuts.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Set unitInterval

/-- Number a finite family of distinct unit interval parameters in order. -/
theorem exists_orderedContactNumbers {P : Type*} [Finite P] (time : P ↪ I) :
    ∃ number : P ≃ Fin (Nat.card P), ∀ p q, number p < number q ↔ time p < time q := by
  classical
  let : Fintype P := Fintype.ofFinite P
  let timestamps := Finset.univ.map time
  have count : timestamps.card = Nat.card P := by simp [timestamps, Nat.card_eq_fintype_card]
  let record (p : P) : timestamps :=
    ⟨time p, Finset.mem_map.mpr ⟨p, Finset.mem_univ _, rfl⟩⟩
  have oneToOne : Function.Injective record := fun _ _ eq =>
    time.injective (congrArg Subtype.val eq)
  have allTimes : Function.Surjective record := by
    rintro ⟨t, ht⟩
    obtain ⟨p, _, read⟩ := Finset.mem_map.mp ht
    exact ⟨p, Subtype.ext read⟩
  let order := timestamps.orderIsoOfFin count
  let number := (Equiv.ofBijective record ⟨oneToOne, allTimes⟩).trans order.symm.toEquiv
  refine ⟨number, fun p q => ?_⟩
  change order.symm (record p) < order.symm (record q) ↔ _
  exact order.symm.lt_iff_lt

end PlanarHom.MultiGraph
