module

public import SymPlGH.Paper.Section14PlusDiscRuleShapesC3BendExp
public import SymPlGH.Paper.Section14RingExpansion
public import SymPlGH.Paper.Section14DiscRoot

/-!
# The disc of a bend of `D⁺` as it is expanded (Lemma 14.52, in the proof of Lemma 14.36)

The cup of the leaf ports of a string of letters of `D⁺`, written out and read in the signature with mirrors, is the
nested read cups of the genuine cups and caps of the expansion (`plusLoopCaps`) at the datum letters of the duals of the
letters (`plus_toMirrors_cupPorts_heq`), so the value of the disc of a bend of `D⁺` at a station is given by
`stationRow_readCupChain_rule3`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false


namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.StepsDiscs
open SymPlGH.Paper.Section14Composite

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) (ex : List PlusKey)

set_option quotPrecheck false
set_option hygiene false

/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex)
/-- The readers of the typed letters at the lifts. -/
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X R ex (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) l a
/-- The readers of the untyped letters. -/
local notation "𝐫𝐝" => fun a => (plusRD X R ex).readerCount a
/-- The coupon signature of the expansion with mirrors. -/
local notation "𝐒" => routeSignatureM (plusCore X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)
/-- The coupon matrices of the expansion with mirrors. -/
local notation "𝐦" => routeMatM (plusCore X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)

variable (Cat : PlusCatalogue (plusDataAt X R ex)) (ws : WordProgram)

set_option maxHeartbeats 4000000 in

set_option maxHeartbeats 4000000 in
/-- **The expansion of the cup of the leaf ports of a string of `D⁺`**, read in the signature with mirrors, is the
nested read cups of the genuine cups of the expansion at the datum letters of the duals of its letters, on its word
followed by its dual word. -/
theorem plus_toMirrors_cupPorts_heq : ∀ (Xw : Word), Cat.Listed Xw → Xw ≠ [] →
    ∀ (E : Σ u v, Expr (plusRD X R ex).signature u v) (ps : List ℕ),
      CExpr.expandVars (plusX X R ex) (Cat.plusProgram ws) (Cat.cupPorts ws (Section14Composite.leafPorts Cat ws Xw)) = some (E, ps) →
      E.1 = [] ∧ E.2.1 = (Xw ++ WordNode.dualWord Xw).map (plusLo X R ex) ∧
        HEq ((plusRD X R ex).toMirrors E.2.2)
          (readCupChain (plusLoopCaps X R ex) (Xw.map fun x => plusLo X R ex (dualLetter x))) :=
  toMirrors_cupPorts_heq Cat ws ((plusCore X R ex).lo_dual_datum (f := rangeSection (routeLetters X).K)
    (conj := starRingEnd (routeLetters X).K.K)) (fun _ => rfl) (plusLoopCaps X R ex) (fun _ => rfl) (fun _ => rfl)
    (fun b => EvenDatumCore.dualAt_dualAt b)

end SymPlGH.Paper.Section14Record
