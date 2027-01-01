module

public import SymPlGH.Paper.Section14PlusDiscVarKappa
public import SymPlGH.Paper.Section14PlusDiscReaderRun
public import SymPlGH.Paper.Section14PlusRotSeamDLeaves
public import SymPlGH.Paper.Section14CompositeRotationDiscSeamCands

/-!
# The variables of the letters of the runs under the letter map of `D⁺`, at a closed record of the run (Lemma 14.47)

At the closed record of an outcome of the run, the letter map `Record.letterMapD'` of `D⁺` to the written-out disc of
the root of the family with the seams takes the reader of every variable of `T` on a run of a labelled leaf to the reader
of a variable of the disc related to it through the bridge read off the keys (`plusKappaRel`): the variables `hvar` of
`totalA_of_simS` and of `plusTurnName_witOn` (`hvar_letterMap_run`), from the invariant of the readers at every node
(`Record.readerKeys_run`) and the keys of `T` listing its variables once each.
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
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

set_option quotPrecheck false
set_option hygiene false

/-- The catalogue of the expansion. -/
local notation "𝐂" => concreteCat X
/-- The kit of the records. -/
local notation "𝐊" => recordKit X Cp.tagPeriod
/-- The legs of the discs. -/
local notation "𝐋" => Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r
/-- The keys of the maps of rotated forms in the expansion. -/
local notation "𝐫𝐓" => rotTextKeys (concreteCat X) r.program (r.exprLegs (recordKit X Cp.tagPeriod))
/-- The keys of the maps of rotated forms in the discs with the seams. -/
local notation "𝐫𝐃" => rotDiscKeysS (concreteCat X) r.program
  (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r) (recordKit X Cp.tagPeriod)
  (r.exprLegs (recordKit X Cp.tagPeriod)) seamCtrA seamCtrI
/-- The text of the record. -/
local notation "𝐜𝐭" => runText X Cp r
/-- The flattened term of the disc of a closed text of a disc. -/
local notation "𝐜𝐃" => flatten (concreteCat X) r.program (tD.Δ.term (plusKinds (concreteCat X) r.program))
/-- The invariant of the readers at the record. -/
local notation "𝐑" => Record.ReaderInv 𝐂 𝐊 r 𝐋 (plusSeamCands X) ext extMap (Record.labRun 𝐂 𝐊 r) tD.Δ
  (Record.textKeys 𝐂 𝐊 (𝐫𝐓) r) (Record.discKeys' 𝐂 𝐊 (plusSeamCands X) r (𝐫𝐃) r.rootNode) (Record.envTR 𝐂 𝐊 r)
  (Record.keyPartsAt 𝐂 𝐊 (plusSeamCands X) r (𝐫𝐃))

set_option maxHeartbeats 4000000 in
/-- **The variables of the letters of the runs go to related variables of the disc under the letter map** (the input
`hvar` of `totalA_of_simS` and of `plusTurnName_witOn`, Lemma 14.47), at the closed record of an outcome of the run, the
closed text of the disc of its root with the seams, and the bridge read off the keys: from the letter map reading root
entries apart, the passage of the seats to the children and the steps of the maps of rotated forms and of the detached
trees of the invariant of the readers. -/
theorem hvar_letterMap_run {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) {x : Input D} {r : Record}
    {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root)) (t : PlusClosedText X Cp r)
    (tD : PlusDiscText X Cp r) (hroot : tD.IsRoot' (plusSeamCands X) root)
    (fill : plusTextTupleOf t.hE → plusTextTupleOf tD.hE) (ok : plusTextTupleOf t.hE → Prop)
    (ext : ExtLetterEs) (extMap : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ))
    {extCov : ℕ → ℕ → List ℕ → ℕ × ℕ → Prop}
    (hext : ∀ base o tag args x y, extMap base o tag args x = some y → extCov o tag args x)
    (hap : (Record.letterEs' 𝐂 𝐊 r 𝐋 (plusSeamCands X) ext r.rootNode 0).1.Pairwise (CoverApart extCov))
    (hseat : SeatStepsRun 𝐂 𝐊 r (plusSeamCands X) ext tD.Δ
      (Record.discKeys' 𝐂 𝐊 (plusSeamCands X) r (𝐫𝐃) r.rootNode) (𝐫𝐃))
    (hrotMap : ∀ i o tR tL j k, r.exprs[i]? = some (.rotMap tR tL j k) → (∀ a, a < i → ∀ o', 𝐑 a o') → 𝐑 i o)
    (hdetached : ∀ i o t w, r.exprs[i]? = some (.detached t w) → (∀ a, a < i → ∀ o', 𝐑 a o') → 𝐑 i o) :
    ∀ x v, Record.labRun 𝐂 𝐊 r x → (x, v) ∈ varLetters (𝐜𝐭) 0 0 →
      ∃ vD, (Record.letterMapD' 𝐂 𝐊 r 𝐋 (plusSeamCands X) ext extMap (𝐜𝐃) x, vD) ∈ varLetters (𝐜𝐃) 0 0 ∧
        plusKappaRel X (plusRunBridge' (plusSeamCands X) (𝐫𝐓) (𝐫𝐃) root t tD fill ok) vD v := by
  have hF := runRecordFacts H h
  have hre : r.rootNode = root := hF.rootEq
  subst hre
  have hrk := Record.readerKeys_run (U := Record.labRun 𝐂 𝐊 r) hext hap (rotDiscKeysS_ok' 𝐂 𝐊 r (plusSeamCands X))
    hseat hrotMap hdetached hroot rfl
  cases hpl : r.plusAt 𝐂 ((concreteCat X).stdLegS r.program (Record.fwdOut 𝐂 𝐊 r) (Record.runStarts 𝐂 𝐊 r)) 𝐊 r.rootNode with
  | none =>
      intro x v _ hv
      have hc : runText X Cp r = .identity ((concreteCat X).emptyAddr r.program, false) := by
        show ((PlusCatalogue.plusFrom (concreteCat X) r.program _ (recordKit X Cp.tagPeriod)
          (r.exprLegs (recordKit X Cp.tagPeriod)) 0 [] r.exprs).getD r.rootNode none).getD _ = _
        exact congrArg (fun o => Option.getD o _) hpl
      rw [hc] at hv
      simp [varLetters] at hv
  | some c =>
      have hlenT : t.ps.length = (Record.textKeys 𝐂 𝐊 (𝐫𝐓) r).length := by
        rw [← Record.envTR_root, Record.envTR_count hpl, ← CExpr.length_varKinds _ _ _ t.hE]
        have hc : runText X Cp r = c := by
          show ((PlusCatalogue.plusFrom (concreteCat X) r.program _ (recordKit X Cp.tagPeriod)
            (r.exprLegs (recordKit X Cp.tagPeriod)) 0 [] r.exprs).getD r.rootNode none).getD _ = _
          rw [show (PlusCatalogue.plusFrom (concreteCat X) r.program _ (recordKit X Cp.tagPeriod)
            (r.exprLegs (recordKit X Cp.tagPeriod)) 0 [] r.exprs).getD r.rootNode none = some c from hpl]
          rfl
        rw [hc]; rfl
      exact hvar_of_readerKeys X (plusSeamCands X) (𝐫𝐓) (𝐫𝐃) r.rootNode t tD fill ok
        (Record.textKeys_nodup 𝐂 𝐊 hF.backward hF.belowNodup) hlenT _ _ hrk

end SymPlGH.Paper.Section14Record
