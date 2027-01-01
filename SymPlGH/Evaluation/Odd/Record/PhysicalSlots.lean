module

public import SymPlGH.Evaluation.Odd.Record.PhysicalFrame
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotLegs

/-!
# The leg values of the slots of a record datum

Lemma 13.19 (on `F(D_s)` the merges `β_i = m(I ⊗ γ_i)` together identify it unitarily with `n_s` copies of `K`),
Lemma 13.27 (the entire list is read with one variable at each slot).

With the code legs on the slots (`RecordCodeLegs.ofSlots`) a leg of the sort `s` carries the global
number of a slot of `s` (`globalSlot`). The leg values of `s` are these numbers (`slotLegSet`): `n_s` of
them, distinct for distinct sorts. The labelled resolution and readers vanish off the typed leg
values (`slotRes_typed`, `slotRd_typed`). A reduction that identifies legs of distinct sorts reads no
typed leg values (`LegReduction.count_eq_zero_of_not_sorted`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

variable {L : ExactFieldPresentation}

/-- **Identifying legs of distinct sorts reads no typed leg values**: if two physical legs of
distinct sorts read the same leg or summed variable, and leg values of distinct sorts are distinct,
the reduction counts no reading of typed leg values. -/
theorem LegReduction.count_eq_zero_of_not_sorted {P n q : ℕ} {S : Type} {legSet : S → Finset (Fin q)}
    (disj : ∀ s s', s ≠ s' → Disjoint (legSet s) (legSet s')) {τ : Fin P → S} {ρ : LegReduction P n}
    (h : ¬ ρ.Sorted τ) (u : Fin n → Fin q) (x : TypedLegs legSet τ) : ρ.count u x.1 = 0 := by
  unfold LegReduction.Sorted at h
  push Not at h
  obtain ⟨i, i', hread, hsort⟩ := h
  unfold LegReduction.count
  refine Finset.sum_eq_zero fun v _ => ite_eq_right_iff.mpr fun hx => absurd ?_ (one_ne_zero (α := ℂ))
  have hxi : x.1 i = x.1 i' := by
    rw [hx]
    simp only [hread]
  exact (Finset.disjoint_left.mp (disj _ _ hsort) (x.2 i) (hxi ▸ x.2 i')).elim

namespace RecordDatum

variable (R : RecordDatum L) {q : ℕ} (hq : R.slotWidth ≤ q)

/-- **The leg values of the sort `s`**: the global numbers of its slots. -/
def slotLegSet (s : R.sorts) : Finset (Fin q) :=
  Finset.univ.image fun i : Fin (R.slots s) => Fin.castLE hq (R.globalSlot ⟨s, i⟩)

/-- A leg value is in the leg set of the sort `s` exactly when it is the global slot of a slot of
`s`. -/
theorem mem_slotLegSet {s : R.sorts} {x : Fin q} :
    x ∈ R.slotLegSet hq s ↔ ∃ i : Fin (R.slots s), Fin.castLE hq (R.globalSlot ⟨s, i⟩) = x := by
  simp [slotLegSet]

/-- Leg values of distinct sorts are distinct. -/
theorem slotLegSet_disjoint (s s' : R.sorts) (h : s ≠ s') :
    Disjoint (R.slotLegSet hq s) (R.slotLegSet hq s') := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  obtain ⟨i, rfl⟩ := (R.mem_slotLegSet hq).mp hx
  obtain ⟨i', e⟩ := (R.mem_slotLegSet hq).mp hx'
  exact h (Sigma.mk.inj_iff.mp (R.globalSlot_injective (Fin.castLE_injective hq e))).1.symm

/-- The block of a slot permutation is typed: the leg of the slot `(s, i)` carries a slot of `s`. -/
theorem slotBlock_typed (g : R.Perms) (p : Fin R.slotWidth) :
    R.slotBlock hq g p ∈ R.slotLegSet hq (R.slotAt p).1 :=
  (R.mem_slotLegSet hq).mpr ⟨g (R.slotAt p).1 (R.slotAt p).2, rfl⟩

end RecordDatum

variable (R : RecordDatum L) {q : ℕ} (hq : R.slotWidth ≤ q) (laws : R.Laws)

end SymPlGH.Evaluation.Odd.Record
