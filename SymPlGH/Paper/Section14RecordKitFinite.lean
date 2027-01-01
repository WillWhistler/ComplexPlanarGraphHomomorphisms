module

public import SymPlGH.Paper.Section14RecordKitRoute

/-!
# The wire types of the kit at the matrix of the datum are finitely many

Every wire type of the kit at the matrix of the datum (`routeBlocks`) is listed: beyond the listed wire types
`0, …, nb - 1` the string of a number is empty (`routeWl_eq_nil`).

Lemma 14.13, proof of Lemma 14.23.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14RecordKit

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.CopyPartition SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.Paper.WireSystemRoute SymPlGH.Decision.Even.Exist SymPlGH.Decision.Even.Open

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q}
  {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
      D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
    {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)]
    [DecidableEq (ClassVariant D DL DR C)]

/-- **Beyond the listed wire types the string is empty.** -/
theorem routeWl_eq_nil {c : ℕ} (hc : (routeBlocks X).nb ≤ c) : (routeBlocks X).wl c = [] := by
  have hc' : 8 * routeBound X + 8 ≤ c := hc
  have hN : (routeEnt X).N ≤ routeBound X := by simp only [routeBound]; omega
  have hF : ∀ s, (routeEnt X).fieldCount s ≤ routeBound X := by
    intro s; cases s <;> simp only [routeBound] <;> omega
  have hV : ∀ s, ((routeTable X (routeTyping X)).vacua s).sum ≤ routeBound X := by
    intro s; cases s <;> simp only [routeBound] <;> omega
  show routeWl X c = []
  unfold routeWl
  split_ifs with h₁ h₂ h₃ h₄ h₅ h₆
  · omega
  · rfl
  · have := hF (sideOf (c / 4)); omega
  · rfl
  · have := le_sum_of_mem h₆; have := hV (sideOf (c / 4)); omega
  · rfl
  · rfl

end Route

end SymPlGH.Paper.Section14RecordKit
