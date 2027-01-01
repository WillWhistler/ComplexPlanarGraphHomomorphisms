module

public import SymPlGH.Paper.Section14PlusDiscVarRunC1Seat
public import SymPlGH.Paper.Section14PlusDiscReaderRotMap

/-!
# The variables of the letters of the runs under the letter map of `D⁺` (Lemma 14.47)

At the closed record of an outcome of the run, the steps of the maps of rotated forms of the invariant of the readers
hold (`Record.readerStep_rotMap`, from the facts of the record of the run), so the variables of the letters of the runs
go to related variables of the disc under the letter map for the entries `Record.c1Ext` read through `extMapAll`
(`hvar_letterMap_run_final`).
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
/-- The legs of the expansion. -/
local notation "rleg" => (concreteCat X).stdLegS r.program (Record.fwdOut (concreteCat X) (recordKit X Cp.tagPeriod) r)
  (Record.runStarts (concreteCat X) (recordKit X Cp.tagPeriod) r)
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
/-- The entries of the nodes read at their own. -/
local notation "𝐄𝐱" => Record.c1Ext (concreteCat X) (recordKit X Cp.tagPeriod) r
  (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r) (plusSeamCands X)
/-- The map of the entries of the nodes read at their own. -/
local notation "𝐌𝐱" => extMapAll rotateM closeM detachedM
/-- The invariant of the readers at the record. -/
local notation "𝐑" => Record.ReaderInv 𝐂 𝐊 r 𝐋 (plusSeamCands X) 𝐄𝐱 𝐌𝐱 (Record.labRun 𝐂 𝐊 r) tD.Δ
  (Record.textKeys 𝐂 𝐊 (𝐫𝐓) r) (Record.discKeys' 𝐂 𝐊 (plusSeamCands X) r (𝐫𝐃) r.rootNode) (Record.envTR 𝐂 𝐊 r)
  (Record.keyPartsAt 𝐂 𝐊 (plusSeamCands X) r (𝐫𝐃))

set_option maxHeartbeats 4000000 in
/-- **The variables of the letters of the runs go to related variables of the disc under the letter map** (the input
`hvar` of `totalA_of_simS` and of `plusTurnName_witOn`, Lemma 14.47), at the closed record of an outcome of the run, for
the entries `Record.c1Ext` read through `extMapAll`. -/
theorem hvar_letterMap_run_final {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) {x : Input D} {r : Record}
    {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root)) (t : PlusClosedText X Cp r)
    (tD : PlusDiscText X Cp r) (hroot : tD.IsRoot' (plusSeamCands X) root)
    (fill : plusTextTupleOf t.hE → plusTextTupleOf tD.hE) (ok : plusTextTupleOf t.hE → Prop)
    (rotateM closeM detachedM : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ)) :
    ∀ x v, Record.labRun 𝐂 𝐊 r x → (x, v) ∈ varLetters (𝐜𝐭) 0 0 →
      ∃ vD, (Record.letterMapD' 𝐂 𝐊 r 𝐋 (plusSeamCands X) 𝐄𝐱 𝐌𝐱 (𝐜𝐃) x, vD) ∈ varLetters (𝐜𝐃) 0 0 ∧
        plusKappaRel X (plusRunBridge' (plusSeamCands X) (𝐫𝐓) (𝐫𝐃) root t tD fill ok) vD v := by
  cases hpl : r.plusAt 𝐂 (rleg) 𝐊 r.rootNode with
  | none =>
      intro x v _ hv
      have hc : runText X Cp r = .identity ((concreteCat X).emptyAddr r.program, false) := by
        show ((PlusCatalogue.plusFrom (concreteCat X) r.program _ (recordKit X Cp.tagPeriod)
          (r.exprLegs (recordKit X Cp.tagPeriod)) 0 [] r.exprs).getD r.rootNode none).getD _ = _
        exact congrArg (fun o => Option.getD o _) hpl
      rw [hc] at hv
      simp [varLetters] at hv
  | some c =>
      have hF := runRecordFacts H h
      obtain ⟨-, -, -, -, hinv, -⟩ := H.concrete.pieces.outcome_spec h
      have hsh := H.concrete.pieces.outcome_tgtShape h
      have hap := c1_root_apart_run X H h rotateM closeM detachedM (by rw [hpl]; rfl)
      have hg : ∀ b o p u v, 𝐌𝐱 b o rotOneTag [p, u, v] (o, p) = some (b + u, v) := by
        intro b o p u v
        rw [extMapAll_hone]
        exact extMapOne_eq
      exact hvar_letterMap_run_seat X H h t tD hroot fill ok rotateM closeM detachedM
        (Record.readerStep_rotMap hF.value hF.noColour hF.rotLaws hF.seams hinv.exprLinear hsh hinv.wordsNonempty
          (recordKit_rotShape X Cp.tagPeriod) (concreteCat_trF X r.program) (c1_hext _) hap hg)

end SymPlGH.Paper.Section14Record
