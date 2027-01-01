module

public import SymPlGH.Paper.Section14PlusKeyRootInst

/-!
# The keyed pairs of the expansion and of the disc of the root (proof of Lemma 14.36)

At a record, a keyed pair of variables of the closed text of its expansion (keys `Record.textKeys` with `rotTextKeys`)
and of the closed text of the disc of its node `root` in the family with the seams (keys `Record.discKeys'` with
`rotDiscKeysS` and the counters `seamCtrA`, `seamCtrI`) has the same kind index or is a pair of corresponding readers
(`keyedPair_ok`, with `transCurrentsMatch_root'`).

* `keyedPair_root`: **the keyed pairs at the expansion and the disc of the root**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record
  SymPlGH.TwoSorted FieldReaderCycle SymPlGH.Paper.MovingNames SymPlGH.Evaluation.Summation
open SymPlGH.Problem.CaiChen SymPlGH.Paper.Decorations SymPlGH.Paper.Section14RecordKit
  SymPlGH.Paper.WireSystemRoute

attribute [local instance] Classical.propDecidable

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

set_option maxHeartbeats 4000000 in
/-- **The keyed pairs at the expansion and the disc of the root**: at a record, every keyed pair of a variable of the
closed text of the disc of its node `root` in the family with the seams and a variable of the closed text of its
expansion has the same kind index or is a pair of corresponding readers. -/
theorem keyedPair_root (cands : Bool → List Letter) {r : Record} (root : ℕ) (t : PlusClosedText X Cp r)
    (tD : PlusDiscText X Cp r) (hroot : tD.IsRoot' cands root) :
    ∀ v v', keyVarMap (psT := t.ps)
        (Record.textKeys (concreteCat X) (recordKit X Cp.tagPeriod)
          (rotTextKeys (concreteCat X) r.program (r.exprLegs (recordKit X Cp.tagPeriod))) r)
        (Record.discKeys' (concreteCat X) (recordKit X Cp.tagPeriod) cands r
          (rotDiscKeysS (concreteCat X) r.program (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r)
            (recordKit X Cp.tagPeriod) (r.exprLegs (recordKit X Cp.tagPeriod)) seamCtrA seamCtrI) root) v = some v' →
      (Expr.kindIdx tD.E)[tD.ps.get v]? = (Expr.kindIdx t.E)[t.ps.get v']? ∨
        ReaderPairOK t.hE tD.hE
          (Record.textKeys (concreteCat X) (recordKit X Cp.tagPeriod)
            (rotTextKeys (concreteCat X) r.program (r.exprLegs (recordKit X Cp.tagPeriod))) r)
          (Record.discKeys' (concreteCat X) (recordKit X Cp.tagPeriod) cands r
            (rotDiscKeysS (concreteCat X) r.program (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r)
              (recordKit X Cp.tagPeriod) (r.exprLegs (recordKit X Cp.tagPeriod)) seamCtrA seamCtrI) root) v v' := by
  have hbank : ∀ (Y : Word) (M : ℕ), (concreteCat X).bank M → (concreteCat X).bank ((concreteCat X).trW Y M) :=
    fun Y M h => trW_bank X Y h
  have hwl : ∀ c : ℕ, (concreteCat X).bank c → ∃ a', (c, false) ∈ (concreteCat X).wl a' :=
    fun c hc => bank_mem_wl hc
  have hkD := discLeavesKeyed'_root (concreteCat X) (recordKit X Cp.tagPeriod) r cands root tD.Δ hroot
  cases hox : (PlusCatalogue.plusFrom (concreteCat X) r.program
      ((concreteCat X).stdLegS r.program (Record.fwdOut (concreteCat X) (recordKit X Cp.tagPeriod) r)
        (Record.runStarts (concreteCat X) (recordKit X Cp.tagPeriod) r))
      (recordKit X Cp.tagPeriod) (r.exprLegs (recordKit X Cp.tagPeriod)) 0 [] r.exprs).getD r.rootNode none with
  | none =>
      have hc : runText X Cp r = .identity ((concreteCat X).emptyAddr r.program, false) := by
        show ((PlusCatalogue.plusFrom (concreteCat X) r.program _ (recordKit X Cp.tagPeriod)
          (r.exprLegs (recordKit X Cp.tagPeriod)) 0 [] r.exprs).getD r.rootNode none).getD _ = _
        rw [hox]; rfl
      have h0 : t.ps.length = 0 := by
        rw [plusVarCount_expandVars _ _ _ t.hE, hc]; rfl
      intro v v' _
      exact absurd v'.2 (by omega)
  | some x =>
      have hc : runText X Cp r = x := by
        show ((PlusCatalogue.plusFrom (concreteCat X) r.program _ (recordKit X Cp.tagPeriod)
          (r.exprLegs (recordKit X Cp.tagPeriod)) 0 [] r.exprs).getD r.rootNode none).getD _ = _
        rw [hox]; rfl
      have hkT := textLeavesKeyed_rot (concreteCat X) (recordKit X Cp.tagPeriod) r hbank hwl x hox
      have hkT' : Keyed (concreteCat X) (recordKit X Cp.tagPeriod) r
          ((concreteCat X).stdLegS r.program (Record.fwdOut (concreteCat X) (recordKit X Cp.tagPeriod) r)
            (Record.runStarts (concreteCat X) (recordKit X Cp.tagPeriod) r)) (runText X Cp r)
          (Record.textKeys (concreteCat X) (recordKit X Cp.tagPeriod)
            (rotTextKeys (concreteCat X) r.program (r.exprLegs (recordKit X Cp.tagPeriod))) r) := by
        rw [hc]; exact hkT
      exact keyedPair_ok (Cat := concreteCat X) (K := recordKit X Cp.tagPeriod) (r := r) hkT' hkD
        (fun i j u v h o a => runLeg_eq_discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r h o a)
        (discLeg_leaves_subsingleton (concreteCat X) (recordKit X Cp.tagPeriod) r)
        (transCurrentsMatch_root' cands root t tD hroot)

end SymPlGH.Paper.Section14Record
