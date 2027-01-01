module

public import SymPlGH.Paper.Section14RecordPlusEntryValuesTurnValue

/-!
# The values of related reference data (Section 14.10, Lemma 14.47; Lemma 14.37)

Two reference data over two bases of leaves, with leaves equal at their members and at their decorations, the
decorations read at the same addresses, have the same value of their turn slots (`turnValue_eq_of_leaves`, from
`turnValue_inl` on both sides).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} {act : H → RT.Perms → RT.Perms}
  (hact : ∀ t g, τ t * RT.slotSigma g = RT.slotSigma (act t g) * τ t) (hmul : ∀ t u, τ (t * u) = τ t * τ u)
include hact hmul

/-- **Reference data with equal leaves at their members and decorations have the same value** (Lemma
14.47): at the turn slot `m` of the second data and `m₀` of the first, reference data whose decorations are
the same addresses, read at equal leaves of the two programs, and whose members are read at equal leaves, have the
same value over the two bases of leaves. -/
theorem turnValue_eq_of_leaves (Nq Np : ℕ) (leafQ leafP : ℕ → RT.Perms × H) (hq0 : leafQ 0 = (1, 1))
    (hp0 : leafP 0 = (1, 1)) (Pq Pp : DecoProgram) (dataQ dataP : List (SlotDatum RT)) {m m₀ aQ aP : ℕ}
    {tQ tP : DecoLetter} (hmQ : dataQ[m]? = some (.inl (aQ, tQ))) (hmP : dataP[m₀]? = some (.inl (aP, tP)))
    (hdec : tQ.2.2 = tP.2.2) (haQ : aQ ≤ Nq) (haP : aP ≤ Np) (hmem : leafQ aQ = leafP aP)
    (hdeco : ∀ h ∈ tP.2.2, decoOfAddr H Pq h = decoOfAddr H Pp h ∧ decoOfAddr H Pq h ≤ Nq ∧
      decoOfAddr H Pp h ≤ Np ∧ leafQ (decoOfAddr H Pq h) = leafP (decoOfAddr H Pp h)) :
    turnValue H τ (leafBase Nq) Pq dataQ leafQ m = turnValue H τ (leafBase Np) Pp dataP leafP m₀ := by
  rw [turnValue_inl hact hmul Nq leafQ hq0 Pq dataQ hmQ haQ (fun h hh => (hdeco h (hdec ▸ hh)).2.1),
    turnValue_inl hact hmul Np leafP hp0 Pp dataP hmP haP (fun h hh => (hdeco h hh).2.2.1), hmem, hdec]
  congr 2
  simp only [List.map_map]
  refine congrArg List.prod (List.map_congr_left fun h hh => ?_)
  simp only [Function.comp_apply, (hdeco h hh).1]
  rw [← (hdeco h hh).1, (hdeco h hh).2.2.2, (hdeco h hh).1]

end SymPlGH.Paper.Section14Record
