module

public import SymPlGH.Paper.Section14PlusHidTurnMapParts
public import SymPlGH.Paper.Section14PlusHidValue

/-!
# The names of the disc of the root at the turns of its cups, read at the expansion (Lemma 14.47, Lemma 14.36)

At a turn coordinate of a cup of the disc of the root carried by the image of the letter of a labelled leaf `Y` at an
occurrence `x`, the name of the run is the slot that `Φ = a_x ∘ w_Y` takes the code of the start of `Y` to
(`plusHiddenName_leaf_on`); at the turn of the expansion carried by the letter of `Y` at `x` the name is the slot that
the same `Φ` takes the code of the start of `Y` in the expansion to (`plusHiddenName_leaf`). When the two starts have one
sort and one code, the two names agree (`name_val_eq_of_common`), which is the name clause of `PlusTurnMap` at that
coordinate (`plusTurnName_of_common`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.MovingNames

/-- **Two slots with the same image of one start name the same slot**: a map `Φ` of the global slots taking the slot
`v₁` of the sort `s₁` to the slot `n₁` and the slot `v₂` of the sort `s₂` to the slot `n₂`, with `s₁ = s₂` and
`v₁ = v₂`, has `n₁ = n₂`. -/
theorem name_val_eq_of_common {σ : Type} {F : σ → ℕ} (Φ : (Σ s, Fin (F s)) → (Σ s, Fin (F s)))
    {s₁ s₂ s₁' s₂' : σ} {v₁ v₂ n₁ n₂ : ℕ} (hs : s₁ = s₂) (hv : v₁ = v₂) (hn : v₂ < F s₂)
    (h₁ : ∀ hn : v₁ < F s₁, ∃ h' : n₁ < F s₁', Φ ⟨s₁, ⟨v₁, hn⟩⟩ = ⟨s₁', ⟨n₁, h'⟩⟩)
    (h₂ : ∀ hn : v₂ < F s₂, ∃ h' : n₂ < F s₂', Φ ⟨s₂, ⟨v₂, hn⟩⟩ = ⟨s₂', ⟨n₂, h'⟩⟩) : n₁ = n₂ := by
  subst hs hv
  obtain ⟨h₁', e₁⟩ := h₁ hn
  obtain ⟨h₂', e₂⟩ := h₂ hn
  rw [e₁] at e₂
  obtain ⟨⟩ := e₂
  rfl

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {R : RouteTyping} {ex : List PlusKey}

variable {wsT wsD : WordProgram} {cT cD : CExpr (plusRD X R ex).signature}
  {ET ED : Expr (plusRD X R ex).signature [] []} {psT psD : List ℕ}
  {hT : CExpr.expandVars (plusX X R ex) wsT cT = some (⟨[], [], ET⟩, psT)}
  {hD : CExpr.expandVars (plusX X R ex) wsD cD = some (⟨[], [], ED⟩, psD)}

/-- **The name clause of `PlusTurnMap` at a coordinate whose names are one image of one start** (Lemma 14.47): at a
coordinate `j` of `D` with the pair index `2 mT` of the turn index `mT` of `T`, when a map `Φ` of the global slots takes
the start slot `vD` of the sort `sD` to the name of `D` at `j` at the tuple `B.tuple z` and the start slot `vT` of the
sort `sT` to the name of `T` at the turn coordinate of `mT` at `z`, with one sort and one slot at the two starts, the name
of `D` at `j` is the name of `T` at the pair index. -/
theorem plusTurnName_of_common (B : PlusTextBridge hT hD) {z : plusTextTupleOf hT} {j mT : ℕ}
    (hmT : mT < (wordCoords wsT (plusX X R ex) (plusWp X R ex wsT) cT).length)
    (Φ : (Σ s, Fin ((plusTDatum X R ex).slots s)) → (Σ s, Fin ((plusTDatum X R ex).slots s)))
    {sD sT sD' sT' : (plusTDatum X R ex).sorts} {vD vT : ℕ} (hs : sD = sT) (hv : vD = vT)
    (hn : vT < (plusTDatum X R ex).slots sT)
    (hDn : ∀ hn : vD < (plusTDatum X R ex).slots sD, ∃ h' : (plusTextHidOf wsD hD (B.tuple z) j).val <
      (plusTDatum X R ex).slots sD', Φ ⟨sD, ⟨vD, hn⟩⟩ = ⟨sD', ⟨(plusTextHidOf wsD hD (B.tuple z) j).val, h'⟩⟩)
    (hTn : ∀ hn : vT < (plusTDatum X R ex).slots sT, ∃ h' : (plusHiddenName wsT hT (plusDiscTurns wsT hT) z
        (wordCoords wsT (plusX X R ex) (plusWp X R ex wsT) cT)[mT]).val < (plusTDatum X R ex).slots sT',
      Φ ⟨sT, ⟨vT, hn⟩⟩ = ⟨sT', ⟨(plusHiddenName wsT hT (plusDiscTurns wsT hT) z
        (wordCoords wsT (plusX X R ex) (plusWp X R ex wsT) cT)[mT]).val, h'⟩⟩) :
    plusTextHidOf wsD hD (B.tuple z) j = plusPairName wsT hT z (2 * mT) := by
  rw [plusPairName_turn, plusDiscTurns_getD_eq (hE := hT) z hmT]
  exact Fin.ext (name_val_eq_of_common Φ hs hv hn hDn hTn)

end SymPlGH.Paper.Section14Record
