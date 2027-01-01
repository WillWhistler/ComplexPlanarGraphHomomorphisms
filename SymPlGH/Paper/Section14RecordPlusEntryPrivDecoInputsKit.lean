module

public import SymPlGH.Paper.Section14RecordPlusEvalKitPortsBelow
public import SymPlGH.Paper.Section14RecordPlusEntryPrivDecoInputs

/-!
# The private decorated program at the kit keeps the expansion of the evaluation expression (Lemma 14.37)

At the kit, the decorated program of the private expression with the input references (`Record.privP0I`) keeps the
expansion of the evaluation expression over the evaluation program (`expandVars_privP0I_kit`), every port of the
evaluation expression being an address of the evaluation program (`Record.evalWith_portsBelow_kit`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.Section14RecordKit

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (B : KitBlocks X) (V : KitBanks B)

/-- **At the kit the decorated program with the input references keeps the expansion of the evaluation expression**
of a well-typed covered record. -/
theorem expandVars_privP0I_kit (wl : ℕ → Word) (K : RecordKit) (starts : ℕ → ℕ → ℕ → Bool) (varOf : ℕ → ℕ)
    (slL dlL : ℕ → Bool) (r : Record)
    (hflat : (plusCatalogue X B V).flat r.program = flatD wl r.program) (hwt : r.WellTyped K)
    (hcov : r.Covered (plusCatalogue X B V) K)
    (Xe : CompressedExpansion (plusRD X (routeTyping X) (kitExtra X B V)).signature) :
    CExpr.expandVars Xe (eraseDecorated (Record.privP0I (plusCatalogue X B V) (kitEvalData X B V) wl K starts slL dlL varOf r))
        (Record.evalWith (plusCatalogue X B V) (kitEvalData X B V) K starts r).2 =
      CExpr.expandVars Xe (Record.evalProgram (plusCatalogue X B V) (kitEvalData X B V) K r)
        (Record.evalWith (plusCatalogue X B V) (kitEvalData X B V) K starts r).2 :=
  expandVars_privP0I _ _ wl K starts slL dlL varOf r hflat Xe _ (Record.evalWith_portsBelow_kit X B V K starts r hwt hcov)

end SymPlGH.Paper.Section14Record
