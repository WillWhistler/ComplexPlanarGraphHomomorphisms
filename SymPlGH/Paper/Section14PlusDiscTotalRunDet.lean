module

public import SymPlGH.Paper.Section14PlusDetachedSeatKRun

/-!
# The letters of `D⁺` corresponding in the disc of the root, with the steps of the detached trees (Lemma 14.47)

At the closed record of an outcome of the run, for the bridge of the two texts filled with the chosen blocks with the
code of `1`, the steps of the detached trees (`hdetached_run_fill`) give the matching of the steps of the chains of
`D⁺` on the runs at the codes of the tuples of a set inside `Inv` (`letterStepSimOnS_witOn_det`) and the letters of
the disc corresponding to the letters off the colour wires of the occurrences (`totalA_run_inv_det`,
`totalA_run_det`), from the entries of the letters on the runs alone.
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
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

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
/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
/-- The typed datum. -/
local notation "𝐃𝐓" => plusTDatum X (routeTyping X) (concExtra X)
/-- The expansion. -/
local notation "𝐗" => plusX X (routeTyping X) (concExtra X)
/-- The word program of the record. -/
local notation "𝐰" => runWs X Cp r
/-- The action of the lifts. -/
local notation "𝐀𝐜" => plusAct X (routeTyping X) (concExtra X)
/-- The kinds of the pieces. -/
local notation "𝐊𝐝" => plusKinds (concreteCat X) r.program
/-- The keys of the disc of the root. -/
local notation "𝐤𝐃" => Record.discKeys' 𝐂 𝐊 (plusSeamCands X) r (𝐫𝐃) r.rootNode
/-- The seats. -/
local notation "𝐒𝐊" => Record.SeatK 𝐂 𝐊 r (plusSeamCands X) 𝐄𝐱 tD.Δ 𝐤𝐃 (𝐫𝐃)
/-- The invariant of a node. -/
local notation "𝐈𝐧𝐯" => Record.NodeInv 𝐂 𝐊 r 𝐋 (plusSeamCands X) 𝐄𝐱 𝐌𝐱 (𝐓𝐋𝐔) (textLabelCode (𝐃𝐓)) (𝐀𝐜)
  (inPC (𝐓𝐋𝐔) (𝐗) (𝐰)) (outPC (𝐓𝐋𝐔) (𝐗) (𝐰)) (𝐗) (plusPasses (𝐰)) (Record.labRun 𝐂 𝐊 r) yT yD tD.Δ
/-- The invariants of the earlier nodes standing in `D⁺` at their seats. -/
local notation "𝐏𝐫𝐞" i => ∀ a, a < i → ∀ o', WrapNodeAt 𝐂 𝐊 r a o' → 𝐒𝐊 a o' → 𝐈𝐧𝐯 a o'
/-- The bridge of the two texts. -/
local notation "𝐁" => plusRunBridge' (plusSeamCands X) (𝐫𝐓) (𝐫𝐃) root t tD fill ok
/-- The matching of the steps of the chains of `D⁺` on the runs. -/
local notation "𝐒𝐢𝐦" => LetterStepSimOnS (𝐓𝐋𝐔) (textLabelCode (𝐃𝐓)) (𝐀𝐜) (inPC (𝐓𝐋𝐔) (𝐗) (𝐰)) (outPC (𝐓𝐋𝐔) (𝐗) (𝐰))
  (𝐗) (𝐰) (plusPasses (𝐰)) 1
/-- The letter map of `D⁺` into the disc of the root. -/
local notation "𝐥𝐦" => Record.letterMapD' 𝐂 𝐊 r 𝐋 (plusSeamCands X) 𝐄𝐱 𝐌𝐱 (𝐜𝐃)


/-- The fill of the slots of the disc with no key of `T`: the chosen blocks with the code of `1`. -/
local notation "𝐟𝐢𝐥𝐥" => fun _ : plusTextTupleOf t.hE => plusFillTuple tD.hE (fun _ => some (textLabelCode (𝐃𝐓) 1)) s₁
/-- The bridge of the two texts for this fill. -/
local notation "𝐁₁" => plusRunBridge' (plusSeamCands X) (𝐫𝐓) (𝐫𝐃) root t tD 𝐟𝐢𝐥𝐥 ok

set_option maxHeartbeats 4000000 in
/-- **The matching of the steps at the pairs of codes of a set `Z` inside `Inv`, with the steps of the detached
trees** (Lemma 14.47): `letterStepSimOnS_admOn_fill` with `hdetached_run_fill`. -/
theorem letterStepSimOnS_admOn_det {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) {x : Input D}
    {r : Record} {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root)) (t : PlusClosedText X Cp r)
    (tD : PlusDiscText X Cp r) (hroot : tD.IsRoot' (plusSeamCands X) root) (s₁ : Fin (𝐃𝐓).slotWidth)
    (ok : plusTextTupleOf t.hE → Prop) (rotateM closeM detachedM : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ))
    (words : List GroupWordNode)
    (Z : plusTextTupleOf t.hE → Prop) (hZ : ∀ zT, Z zT → plusInv (le_refl _) (𝐗) (𝐰) t.hE words zT)
    (hent : ∀ x a, Record.labRun 𝐂 𝐊 r x → LeafEntry (𝐓𝐋𝐔) (inPC (𝐓𝐋𝐔) (𝐗) (𝐰)) (outPC (𝐓𝐋𝐔) (𝐗) (𝐰)) (𝐗) (𝐰) 1
        (𝐜𝐭) 0 x a →
      ∃ a', LeafEntry (𝐓𝐋𝐔) (inPC (𝐓𝐋𝐔) (𝐗) (𝐰)) (outPC (𝐓𝐋𝐔) (𝐗) (𝐰)) (𝐗) (𝐰) 1 (𝐜𝐃) 0 (𝐥𝐦 x) a' ∧
        (𝐃𝐓).letterSort a' = (𝐃𝐓).letterSort a) :
    ∀ yD yT, plusAdmOn X 𝐁₁ Z yD yT → 𝐒𝐢𝐦 (𝐜𝐭) (𝐜𝐃) yT yD 𝐥𝐦 (Record.labRun 𝐂 𝐊 r) :=
  letterStepSimOnS_admOn_fill X H h t tD hroot s₁ ok rotateM closeM detachedM words Z hZ
    (hdetached_run_fill X H h t tD hroot s₁ ok rotateM closeM detachedM words Z hZ)
    hent

set_option maxHeartbeats 4000000 in
/-- **The matching of the steps at the codes of every tuple of a set `Z` inside `Inv`** (the input `hsim` of
`plusTurnName_witOn`, Lemma 14.47), for the bridge filled with the chosen blocks with the code of `1`, from the entries
of the letters on the runs. -/
theorem letterStepSimOnS_witOn_det {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) {x : Input D}
    {r : Record} {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root)) (t : PlusClosedText X Cp r)
    (tD : PlusDiscText X Cp r) (hroot : tD.IsRoot' (plusSeamCands X) root) (s₁ : Fin (𝐃𝐓).slotWidth)
    (ok : plusTextTupleOf t.hE → Prop) (rotateM closeM detachedM : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ))
    (words : List GroupWordNode)
    (Z : plusTextTupleOf t.hE → Prop) (hZ : ∀ zT, Z zT → plusInv (le_refl _) (𝐗) (𝐰) t.hE words zT)
    (hent : ∀ x a, Record.labRun 𝐂 𝐊 r x → LeafEntry (𝐓𝐋𝐔) (inPC (𝐓𝐋𝐔) (𝐗) (𝐰)) (outPC (𝐓𝐋𝐔) (𝐗) (𝐰)) (𝐗) (𝐰) 1
        (𝐜𝐭) 0 x a →
      ∃ a', LeafEntry (𝐓𝐋𝐔) (inPC (𝐓𝐋𝐔) (𝐗) (𝐰)) (outPC (𝐓𝐋𝐔) (𝐗) (𝐰)) (𝐗) (𝐰) 1 (𝐜𝐃) 0 (𝐥𝐦 x) a' ∧
        (𝐃𝐓).letterSort a' = (𝐃𝐓).letterSort a) :
    ∀ zT, Z zT → 𝐒𝐢𝐦 (𝐜𝐭) (𝐜𝐃) (List.ofFn (plusCodes (𝐰) t.hE zT)) (List.ofFn (plusCodes (𝐰) tD.hE (𝐁₁.tuple zT)))
      𝐥𝐦 (Record.labRun 𝐂 𝐊 r) :=
  fun _ hz => letterStepSimOnS_admOn_det X H h t tD hroot s₁ ok rotateM closeM detachedM words Z hZ hent
    _ _ (plusAdmOn_of_mem X 𝐁₁ hz)

set_option maxHeartbeats 4000000 in
/-- **Every letter off the colour wires of an occurrence has a corresponding letter of the disc of the root at the
admissible pairs on `Inv`** (Lemma 14.47), for the bridge filled with the chosen blocks with the code of `1`, from the
entries of the letters on the runs: `totalA_run_inv_fill` with `hdetached_run_fill`. -/
theorem totalA_run_inv_det {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) {x : Input D} {r : Record}
    {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root)) (t : PlusClosedText X Cp r)
    (tD : PlusDiscText X Cp r) (hroot : tD.IsRoot' (plusSeamCands X) root) (s₁ : Fin (𝐃𝐓).slotWidth)
    (ok : plusTextTupleOf t.hE → Prop) (rotateM closeM detachedM : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ))
    (words : List GroupWordNode)
    (hent : ∀ x a, Record.labRun 𝐂 𝐊 r x → LeafEntry (𝐓𝐋𝐔) (inPC (𝐓𝐋𝐔) (𝐗) (𝐰)) (outPC (𝐓𝐋𝐔) (𝐗) (𝐰)) (𝐗) (𝐰) 1
        (𝐜𝐭) 0 x a →
      ∃ a', LeafEntry (𝐓𝐋𝐔) (inPC (𝐓𝐋𝐔) (𝐗) (𝐰)) (outPC (𝐓𝐋𝐔) (𝐗) (𝐰)) (𝐗) (𝐰) 1 (𝐜𝐃) 0 (𝐥𝐦 x) a' ∧
        (𝐃𝐓).letterSort a' = (𝐃𝐓).letterSort a) :
    Record.TotalA 𝐂 𝐊 r (𝐓𝐋𝐔) (𝐀𝐜) (textLabelCode (𝐃𝐓)) (plusKappaRel X 𝐁₁) (𝐜𝐃) (plusAdmInv X words 𝐁₁) :=
  totalA_run_inv_fill X H h t tD hroot s₁ ok rotateM closeM detachedM words
    (hdetached_run_fill X H h t tD hroot s₁ ok rotateM closeM detachedM words _ (fun _ hz => hz))
    hent

set_option maxHeartbeats 4000000 in
/-- **Every letter off the colour wires of an occurrence has a corresponding letter of the disc of the root at the
admissible pairs of the support** (the input `hTot` of `plusTurnName_cup`, Lemma 14.47), for the bridge filled with the
chosen blocks with the code of `1`, from the entries of the letters on the runs. -/
theorem totalA_run_det {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) {x : Input D} {r : Record}
    {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root)) (t : PlusClosedText X Cp r)
    (tD : PlusDiscText X Cp r) (hroot : tD.IsRoot' (plusSeamCands X) root) (s₁ : Fin (𝐃𝐓).slotWidth)
    (ok : plusTextTupleOf t.hE → Prop) (rotateM closeM detachedM : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ))
    (words : List GroupWordNode)
    (hent : ∀ x a, Record.labRun 𝐂 𝐊 r x → LeafEntry (𝐓𝐋𝐔) (inPC (𝐓𝐋𝐔) (𝐗) (𝐰)) (outPC (𝐓𝐋𝐔) (𝐗) (𝐰)) (𝐗) (𝐰) 1
        (𝐜𝐭) 0 x a →
      ∃ a', LeafEntry (𝐓𝐋𝐔) (inPC (𝐓𝐋𝐔) (𝐗) (𝐰)) (outPC (𝐓𝐋𝐔) (𝐗) (𝐰)) (𝐗) (𝐰) 1 (𝐜𝐃) 0 (𝐥𝐦 x) a' ∧
        (𝐃𝐓).letterSort a' = (𝐃𝐓).letterSort a) :
    Record.TotalA 𝐂 𝐊 r (𝐓𝐋𝐔) (𝐀𝐜) (textLabelCode (𝐃𝐓)) (plusKappaRel X 𝐁₁) (𝐜𝐃) (plusAdm X 𝐁₁) :=
  totalA_plusAdm_of_inv X words 𝐁₁
    (totalA_run_inv_det X H h t tD hroot s₁ ok rotateM closeM detachedM words hent)

end SymPlGH.Paper.Section14Record
