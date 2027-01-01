module

public import SymPlGH.Paper.Section14PlusDiscFamilyOffWeight
public import SymPlGH.Paper.Section14PlusDiscFamilyOffRead
public import SymPlGH.Paper.Section14PlusDiscFamilyOffTable
public import SymPlGH.Paper.Section14PlusExpCoords

/-! The same length weights apply to every word program and every successful plus expansion. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Paper.Section14Record
open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner

open SymPlGH.Record.Direct.CoreProg (wordLens)

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) (ex : List PlusKey)


set_option maxHeartbeats 1500000 in
/-- Crossings and transports use the same weight, including at the empty travelling word. -/
theorem coLW_valid (ws : WordProgram) :
    EcLeafW (coLW (wordLens ws)) (plusX X R ex) ws := by
  refine ⟨?_, ?_, ?_⟩
  · intro l s t E ps he
    rw [CExpr.expandVars, Option.map_eq_some_iff] at he
    obtain ⟨e, h, h'⟩ := he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
    rw [coLW_table_wordLens]
    exact coAr_plus_table X R ex l (portWordAt ws s) (portWordAt ws t) h
  · intro p E ps he
    rw [CExpr.expandVars, Option.map_eq_some_iff] at he
    obtain ⟨e, h, h'⟩ := he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
    rw [coLW_cup_wordLens]
    exact coAr_cup X R ex (portWordAt ws p) h
  · intro p E ps he
    rw [CExpr.expandVars, Option.map_eq_some_iff] at he
    obtain ⟨e, h, h'⟩ := he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
    rw [coLW_cap_wordLens]
    exact coAr_cap X R ex (portWordAt ws p) h

theorem coAr_arityC (ws : WordProgram) (c : CExpr (plusRD X R ex).signature)
    (he : (CExpr.expandVars (plusX X R ex) ws c).isSome) :
    arityC ws (plusX X R ex) c = ecAr (coLW (wordLens ws)) c := by
  obtain ⟨⟨E, ps⟩, hh⟩ := Option.isSome_iff_exists.mp he
  rw [arityC, hh, Option.map_some, Option.getD_some]
  exact arity_eq_ecAr (coLW_valid X R ex ws) c hh

end SymPlGH.Paper.Section14Composite
