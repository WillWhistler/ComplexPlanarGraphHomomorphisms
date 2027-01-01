module

public import SymPlGH.Paper.Section14PlusDiscVarRun
public import SymPlGH.Paper.Section14PlusDiscRotApartAt
public import SymPlGH.Paper.Section14PlusDetachedReaderInv
public import SymPlGH.Paper.Section14PlusDiscFamilyVarPorts
public import SymPlGH.Paper.Section14PlusRotSideHypsAtPlus
public import SymPlGH.Paper.Section14RecordRotSidesPieces
public import SymPlGH.Paper.Section14PlusRootSimFacts

/-!
# The variables of the letters of the runs under the letter map of `D⁺`, for the entries `Record.c1Ext` (Lemma 14.47)

The letter map of `D⁺` reads the entries of the maps of rotated forms, rotations, closings and detached trees as
`Record.c1Ext` lists them, through `extMapAll`. At every detached tree the readers of its expansion go to readers of the
disc of the root with the same keys (`Record.readerInv_detached_c1`): its legs are those of the discs, of one leaf each,
and its entries those of `Record.detachedLetterEs`. At the closed record of an outcome of the run the first items of the
target of the map of every rotated form are nodes, so the entries of the root are pairwise apart
(`c1_root_apart_run`), and the variables of the letters of the runs go to related variables of the disc
(`hvar_letterMap_run_c1`), from the passage of the seats to the children and the steps of the maps of rotated forms.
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

section General

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record} {cands : Bool → List Letter}
  {U : ℕ × ℕ → Prop} {Δr : Disc Letter (Section14Composite.Piece P)} {kT kD : List PlusVarKey}
  {rotD : ℕ → ℕ → ℕ → ℕ → ℕ → List PlusVarKey → List PlusVarKey}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐥" => Record.discLeg Cat K r

/-- **The legs of the discs are single leaves.** -/
theorem Record.discLeg_leafCount (i j o : ℕ) (a : Letter) : leafCount (Record.discLeg Cat K r i j o a) = 1 := by
  unfold Record.discLeg PlusCatalogue.stdLegS PlusCatalogue.stdLeg
  split_ifs <;> rfl

/-- **The readers of a detached tree go to readers of the disc of the root with the same keys**, for the entries
`Record.c1Ext` read through `extMapAll`, the keys of the nodes of the expansion and of the family with the seams. -/
theorem Record.readerInv_detached_c1 (rotateM closeM detachedM : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ))
    (hap : (Record.letterEs' Cat K r 𝐥 cands (Record.c1Ext Cat K r 𝐥 cands) r.rootNode 0).1.Pairwise
      (CoverApart (c1ExtCov (extMapAll rotateM closeM detachedM))))
    {i o : ℕ} {t : RTree} {w : ℕ} (he : r.exprs[i]? = some (.detached t w)) :
    Record.ReaderInv Cat K r 𝐥 cands (Record.c1Ext Cat K r 𝐥 cands) (extMapAll rotateM closeM detachedM) U Δr kT kD
      (Record.envTR Cat K r) (Record.keyPartsAt Cat K cands r rotD) i o := by
  obtain ⟨hi, he'⟩ := List.getElem?_eq_some_iff.mp he
  obtain ⟨env, -, hT⟩ := Record.envTR_node (Cat := Cat) (K := K) (r := r) hi
  rw [he'] at hT
  refine Record.readerInv_detached (c1_hext _) hap (extMapAll_hone rotateM closeM detachedM) he
    (fun j o a => runLeg_eq_discLeg_of_ne he (fun _ _ _ _ h => by cases h) j o a)
    (fun j o a => Record.discLeg_leafCount i j o a) (fun o sub => ?_) _ env _ rotD _ _ hT
    (Record.keyPartsAt_eq he)
  simp only [Record.c1Ext, Record.rotExtLetterEs, he]

end General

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

/-- **The current carried past a list of ports is the current carried past its string**, at the catalogue of the
expansion. -/
theorem concreteCat_trF (ws : WordProgram) : ∀ (Ls : List (ℕ × Bool)) (M : ℕ),
    (concreteCat X).trF ws Ls M = (concreteCat X).trW ((concreteCat X).pws ws Ls) M
  | [], M => rfl
  | a :: Ls, M => by
      rw [PlusCatalogue.trF, concreteCat_trF ws Ls M]
      simp only [PlusCatalogue.pws, List.flatMap_cons]
      rw [plusCatalogue_trW_append]

set_option maxHeartbeats 4000000 in
/-- **The entries `Record.c1Ext` of the root are pairwise apart** (the premise `hap` of the letter map), at the closed
record of an outcome of the run whose root has an expansion. -/
theorem c1_root_apart_run {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) {x : Input D} {r : Record}
    {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root))
    (rotateM closeM detachedM : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ))
    (hs : (r.plusAt 𝐂 (rleg) 𝐊 r.rootNode).isSome) :
    (Record.letterEs' 𝐂 𝐊 r 𝐋 (plusSeamCands X) 𝐄𝐱 r.rootNode 0).1.Pairwise (CoverApart (c1ExtCov 𝐌𝐱)) := by
  have hF := runRecordFacts H h
  obtain ⟨-, -, -, -, hinv, -⟩ := H.concrete.pieces.outcome_spec h
  have hsh := H.concrete.pieces.outcome_tgtShape h
  have hroot : r.rootNode < r.exprs.length := by rw [hF.rootEq]; exact hF.root_lt
  exact c1_root_apart (extMapAll_hone rotateM closeM detachedM)
    (rotMapLetterEs_apart (extMapAll_hone rotateM closeM detachedM)
      (fun i tR tL j k lJ cJ he hJ hcJ => (Record.rotMap_ports_of_run hF.value hinv hsh he hJ hcJ).2.2)
      hF.value.rots hinv.wordsNonempty (recordKit_rotShape X Cp.tagPeriod) (concreteCat_trF X r.program))
    hroot hs

set_option maxHeartbeats 4000000 in
/-- **The variables of the letters of the runs go to related variables of the disc under the letter map** (the input
`hvar` of `totalA_of_simS` and of `plusTurnName_witOn`, Lemma 14.47), at the closed record of an outcome of the run, for
the entries `Record.c1Ext` read through `extMapAll`: from the passage of the seats to the children and the steps of the
maps of rotated forms of the invariant of the readers. -/
theorem hvar_letterMap_run_c1 {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) {x : Input D} {r : Record}
    {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root)) (t : PlusClosedText X Cp r)
    (tD : PlusDiscText X Cp r) (hroot : tD.IsRoot' (plusSeamCands X) root)
    (fill : plusTextTupleOf t.hE → plusTextTupleOf tD.hE) (ok : plusTextTupleOf t.hE → Prop)
    (rotateM closeM detachedM : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ))
    (hseat : SeatStepsRun 𝐂 𝐊 r (plusSeamCands X) 𝐄𝐱 tD.Δ
      (Record.discKeys' 𝐂 𝐊 (plusSeamCands X) r (𝐫𝐃) r.rootNode) (𝐫𝐃))
    (hrotMap : ∀ i o tR tL j k, r.exprs[i]? = some (.rotMap tR tL j k) → (∀ a, a < i → ∀ o', 𝐑 a o') → 𝐑 i o) :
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
      have hap := c1_root_apart_run X H h rotateM closeM detachedM (by rw [hpl]; rfl)
      exact hvar_letterMap_run X H h t tD hroot fill ok 𝐄𝐱 𝐌𝐱 (c1_hext _) hap hseat hrotMap
        (fun i o t w he _ => Record.readerInv_detached_c1 rotateM closeM detachedM hap he)

end SymPlGH.Paper.Section14Record
