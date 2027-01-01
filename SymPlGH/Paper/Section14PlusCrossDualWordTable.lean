module

public import SymPlGH.Paper.Section14PlusCrossDualDrop

/-! # A table crossing of the forward colour through an arbitrary old word -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.StepsDiscs
open scoped Kronecker

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) (ex : List PlusKey)

/-- The source determines both the colour and the word, including the empty word. -/
theorem plusX_table_crossRead_word (s : Bool) (Y : Word)
    (hY : ∀ x ∈ Y, x.1 ∈ (routeLetters X).oldLetters) (l : ℕ)
    {E₂ : OExpr (plusRD X R ex).signature ((Y ++ [colourAt X R s false]).map (plusLo X R ex))
      ((colourAt X R s false :: Y).map (plusLo X R ex))}
    (hE₂ : (plusX X R ex).table l (Y ++ [colourAt X R s false]) (colourAt X R s false :: Y) = some E₂) :
    ∃ (s' : Bool) (ew : OExpr (plusRD X R ex).signature ((Y ++ [colourAt X R s' false]).map (plusLo X R ex))
        ((colourAt X R s' false :: Y).map (plusLo X R ex))),
      colourAt X R s' false = colourAt X R s false ∧ crossWordR X R ex s' false false Y = some ew ∧
      HEq E₂ (Expr.comp ew (Expr.tensor (boundedRead (plusLo X R ex (colourAt X R s' false)))
        (Expr.id (Y.map (plusLo X R ex))))) := by
  have hold : ∀ x ∈ Y, x.1 ∈ (routeTable X R).oldLetters := hY
  have hT : plusTableT X R ex l (Y ++ [colourAt X R s false]) (colourAt X R s false :: Y) = some E₂ := hE₂
  have hsome : (crossTableS X R ex s (Y ++ [colourAt X R s false]) (colourAt X R s false :: Y)).isSome := by
    unfold crossTableS
    rw [dite_eq_left (by simpa using hold), Option.isSome_map, List.dropLast_concat]
    exact crossReadR_isSome X R ex s Y (fun x hx => routeNames_old X R _ (hY x hx))
  rcases (plusTableT_cases X R ex hT).2 with hct | ⟨hnone, -⟩
  · obtain ⟨s', Y', hu, -, -, e', he', hEq⟩ := crossTable_shape X R ex hct
    have hlen : Y.length = Y'.length := by simpa using congrArg List.length hu
    have hword := List.append_inj_left hu hlen
    subst Y'
    have hc : colourAt X R s false = colourAt X R s' false := by simpa using hu
    unfold crossReadR at he'
    obtain ⟨ew, hew, rfl⟩ := Option.map_eq_some_iff.mp he'
    exact ⟨s', ew, hc.symm, hew, hEq⟩
  · exfalso
    unfold crossTable at hnone
    cases h0 : crossTableS X R ex false (Y ++ [colourAt X R s false]) (colourAt X R s false :: Y) with
    | some e0 =>
      rw [h0] at hnone
      cases hnone
    | none =>
      rw [h0] at hnone
      change crossTableS X R ex true (Y ++ [colourAt X R s false]) (colourAt X R s false :: Y) = none at hnone
      cases s with
      | false => rw [h0] at hsome; exact Bool.false_ne_true hsome
      | true => rw [hnone] at hsome; exact Bool.false_ne_true hsome


end SymPlGH.Paper.Section14Record
