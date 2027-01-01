module

public import SymPlGH.Paper.Section14PlusFoldQueryProgramsKeys
public import SymPlGH.Paper.Section14PlusStringVisible
public import SymPlGH.Paper.Section14RecordPlusDecoProgramLinFold
public import SymPlGH.Paper.Section14RecordPlusEntryValueProgramsLetter

/-!
# The offsets along the nodes of the program as programs (proof of Lemma 14.36)

The offsets of the strings along a node of the program are moved by the permutation of the node (`nodePerm`): a leaf
by the permutation of its letter, a concatenation by its second part and then its first, a dual by the inverse. The
permutations of all nodes are one pass over the nodes, each read off those of its earlier children (`npStep`,
`foldl_npStep_eq`). From the codes of the nodes and the letters of the leaves the table is a program (`nodePermTabP`), and
so are the offsets along a node to the right and to the dual side (`offRP`, `offDP`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Paper.Decorations SymPlGH.Evaluation.Odd.Record
  SymPlGH.Record.Direct
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run inProgram inProgram_run entProgram entProgram_run
  lengthProgram lengthProgram_run mapWithProgram mapWithProgram_run idxsProgram idxsProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run isNatProgram isNatProgram_run ltP ltP_run andBP andBP_run
  appP appP_run singleProgram singleProgram_run)
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The table of the permutations of the nodes -/

section Table

variable {H : Type} [Group H] {n : ℕ} (σv : Fin n → H)

/-- The permutation of the next node, from the table of the earlier nodes, the code of the node and its letter. -/
def npVal (tab : List H) (e : NodeC × Fin n) : H :=
  if e.1.1 = 1 then σv e.2
  else if e.1.1 = 2 then
    (if e.1.2.1 < tab.length ∧ e.1.2.2 < tab.length then tab.getD e.1.2.2 1 * tab.getD e.1.2.1 1
      else if e.1.2.1 < tab.length ∧ e.1.2.2 = tab.length then tab.getD e.1.2.1 1 else 1)
  else if e.1.1 = 3 then (if e.1.2.1 < tab.length then (tab.getD e.1.2.1 1)⁻¹ else 1)
  else 1

/-- One step of the pass over the nodes. -/
def npStep (tab : List H) (e : NodeC × Fin n) : List H := tab ++ [npVal σv tab e]

variable {L : ExactFieldPresentation} {R : RecordDatum L} [Finite H] {T : LiftedLetters R n H} (D : RibbonDiagram)
  (letterOf : ℕ → Fin n)

/-- The entries of the pass: the code of every node with its letter. -/
def npEntries (N : ℕ) : List (NodeC × Fin n) :=
  (List.range N).map fun Y => ((D.nodes.map PNode.code).getD Y (0, 0, 0), letterOf Y)

theorem npNodes_code_getD (Y : ℕ) : (D.nodes.map PNode.code).getD Y (0, 0, 0) = (D.progNode Y).code := by
  simp only [RibbonDiagram.progNode, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases D.nodes[Y]? <;> rfl

/-- **The pass over the nodes gives the permutations of the nodes.** -/
theorem foldl_npStep_eq (hσ : σv = T.σ) : ∀ N : ℕ,
    (npEntries D letterOf N).foldl (npStep σv) [] = (List.range N).map (nodePerm (T := T) D letterOf)
  | 0 => rfl
  | N + 1 => by
      have ih := foldl_npStep_eq hσ N
      unfold npEntries at ih ⊢
      rw [List.range_succ, List.map_append, List.foldl_append, ih, List.map_append]
      simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, npStep]
      congr 2
      have hl : ((List.range N).map (nodePerm (T := T) D letterOf)).length = N := by simp
      have hg : ∀ i, i < N → ((List.range N).map (nodePerm (T := T) D letterOf)).getD i 1 =
          nodePerm (T := T) D letterOf i := fun i hi => by
        rw [List.getD_eq_getElem _ _ (by simpa using hi)]
        simp
      rw [nodePerm_eq, npNodes_code_getD]
      unfold npVal
      rw [hl]
      cases D.progNode N with
      | empty => simp [PNode.code]
      | leaf => simp [PNode.code, hσ]
      | cat a b =>
        simp only [PNode.code]
        by_cases h : a < N ∧ b < N
        · simp [h]
        · by_cases hd : a < N ∧ b = N
          · obtain ⟨hd1, hd2⟩ := hd; subst b
            simp [hd1]
          · simp [h, hd]
      | dual a =>
        simp only [PNode.code]
        by_cases h : a < N
        · simp [h]
        · simp [h]

/-- The permutation of a node is its entry in the table of the nodes of the program, `1` beyond. -/
theorem nodePerm_getD (hσ : σv = T.σ) (Y : ℕ) :
    ((npEntries D letterOf D.nNodes).foldl (npStep σv) []).getD Y 1 = nodePerm (T := T) D letterOf Y := by
  rw [foldl_npStep_eq σv D letterOf hσ]
  by_cases hY : Y < D.nNodes
  · rw [List.getD_eq_getElem _ _ (by simpa using hY)]
    simp
  · rw [List.getD_eq_default _ _ (by simpa using hY), nodePerm_eq]
    have : D.progNode Y = .empty := by
      unfold RibbonDiagram.progNode
      rw [List.getD_eq_default _ _ (by unfold RibbonDiagram.nNodes at hY; omega)]
    rw [this]

end Table

/-! ## As programs -/

section Prog

variable {H : Type} [Group H] [Fintype H] {n : ℕ} (σv : Fin n → H) {I : Type} {eI : BitEncoding I}
  (nodesP : Program I (List NodeC) eI (listBitEncoding NodeB))
  (letterP : Program (I × ℕ) (Fin n) (prodBitEncoding eI NB) (finBitEncoding n))

/-- The encoding of an entry of the pass. -/
abbrev npEB (n : ℕ) : BitEncoding (NodeC × Fin n) := prodBitEncoding NodeB (finBitEncoding n)

/-- **One step of the pass over the nodes**, as a program. -/
def npStepP : Program (List H × (NodeC × Fin n)) (List H) (prodBitEncoding (listBitEncoding (finTypeBits H)) (npEB n))
    (listBitEncoding (finTypeBits H)) :=
  let tab : Program _ (List H) _ (listBitEncoding (finTypeBits H)) := projectFirst _ _
  let c : Program _ NodeC _ NodeB := (projectFirst _ _).comp (projectSecond _ _)
  let t : Program _ ℕ _ NB := (projectFirst _ _).comp c
  let a : Program _ ℕ _ NB := (projectFirst _ _).comp ((projectSecond _ _).comp c)
  let b : Program _ ℕ _ NB := (projectSecond _ _).comp ((projectSecond _ _).comp c)
  let l : Program _ (Fin n) _ (finBitEncoding n) := (projectSecond _ _).comp (projectSecond _ _)
  let Y : Program _ ℕ _ NB := lengthProgram tab
  let mul : Program (H × H) H (prodBitEncoding (finTypeBits H) (finTypeBits H)) (finTypeBits H) :=
    ofFiniteDomain _ _ fun z => z.1 * z.2
  let inv : Program H H (finTypeBits H) (finTypeBits H) := ofFiniteDomain _ _ fun z => z⁻¹
  let v : Program _ H _ (finTypeBits H) :=
    ifProgram (isNatProgram t 1) ((ofFiniteDomain (finBitEncoding n) (finTypeBits H) σv).comp l)
      (ifProgram (isNatProgram t 2)
        (ifProgram (andBP (ltP a Y) (ltP b Y)) (mul.comp ((getDP b tab 1).fanout (getDP a tab 1)))
          (ifProgram (andBP (ltP a Y) (equal.comp (b.fanout Y))) (getDP a tab 1) (constant _ _ 1)))
        (ifProgram (isNatProgram t 3) (ifProgram (ltP a Y) (inv.comp (getDP a tab 1)) (constant _ _ 1))
          (constant _ _ 1)))
  appP tab (singleProgram v)

theorem npStepP_run (tab : List H) (e : NodeC × Fin n) : (npStepP σv).run (tab, e) = npStep σv tab e := by
  simp only [npStepP, appP_run, singleProgram_run, ifProgram_run, isNatProgram_run, andBP_run, ltP_run,
    lengthProgram_run, getDP_run, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    ofFiniteDomain_run, constant_run, npStep, npVal, equal_run]
  congr 2
  split_ifs <;> simp_all

theorem npStepP_size (tab : List H) (e : NodeC × Fin n) :
    (listBitEncoding (finTypeBits H)).size ((npStepP σv).run (tab, e)) ≤
      (listBitEncoding (finTypeBits H)).size tab + 0 * (npEB n).size e +
        (2 * (finBitEncodingUniformBound (Fintype.card H) + 1)) := by
  rw [npStepP_run, npStep, lsize_snoc]
  have := finTypeBits_size_le H (npVal σv tab e)
  omega

/-- **The table of the permutations of the nodes**, as a program on the codes of the nodes and the letters. -/
def nodePermTabP : Program I (List H) eI (listBitEncoding (finTypeBits H)) :=
  (linFold (listBitEncoding (finTypeBits H)) (npEB n) (npStepP σv) 0 _ (npStepP_size σv)).comp
    ((constant _ _ []).fanout (mapWithProgram ((idxsProgram NodeB).comp nodesP)
      ((getDP (entProgram NB) (inProgram nodesP) (0, 0, 0)).fanout
        (letterP.comp ((projectSecond _ _).fanout (entProgram NB))))))

variable {L : ExactFieldPresentation} {R : RecordDatum L} {T : LiftedLetters R n H}

theorem nodePermTabP_getD (hσ : σv = T.σ) (D : RibbonDiagram) (letterOf : ℕ → Fin n) (x : I)
    (hn : nodesP.run x = D.nodes.map PNode.code) (hl : ∀ Y, letterP.run (x, Y) = letterOf Y) (Y : ℕ) :
    ((nodePermTabP σv nodesP letterP).run x).getD Y 1 = nodePerm (T := T) D letterOf Y := by
  rw [← nodePerm_getD σv D letterOf hσ Y]
  simp only [nodePermTabP, Program.comp_run, Program.fanout_run, constant_run, linFold_run, mapWithProgram_run,
    idxsProgram_run, getDP_run, entProgram_run, inProgram_run, projectSecond_run, hn, hl, List.foldl_map]
  simp only [npStepP_run]
  unfold npEntries
  rw [List.foldl_map, List.length_map]
  rfl

/-- **The offset along a node to the right**, as a program: the inverse of the permutation of the node times the
offset. -/
def offRP : Program ((I × ℕ) × H) H (prodBitEncoding (prodBitEncoding eI NB) (finTypeBits H)) (finTypeBits H) :=
  (ofFiniteDomain (prodBitEncoding (finTypeBits H) (finTypeBits H)) (finTypeBits H) fun z => z.1⁻¹ * z.2).comp
    ((getDP ((projectSecond _ _).comp (projectFirst _ _))
      ((nodePermTabP σv nodesP letterP).comp ((projectFirst _ _).comp (projectFirst _ _))) 1).fanout
      (projectSecond _ _))

/-- **The offset along a node to the dual side**, as a program: the permutation of the node times the offset. -/
def offDP : Program ((I × ℕ) × H) H (prodBitEncoding (prodBitEncoding eI NB) (finTypeBits H)) (finTypeBits H) :=
  (ofFiniteDomain (prodBitEncoding (finTypeBits H) (finTypeBits H)) (finTypeBits H) fun z => z.1 * z.2).comp
    ((getDP ((projectSecond _ _).comp (projectFirst _ _))
      ((nodePermTabP σv nodesP letterP).comp ((projectFirst _ _).comp (projectFirst _ _))) 1).fanout
      (projectSecond _ _))

theorem offRP_run (hσ : σv = T.σ) (Dx : I → RibbonDiagram) (letterOf : I → ℕ → Fin n)
    (hn : ∀ x, nodesP.run x = (Dx x).nodes.map PNode.code) (hl : ∀ x Y, letterP.run (x, Y) = letterOf x Y)
    (x : I) (Y : ℕ) (o : H) :
    (offRP σv nodesP letterP).run ((x, Y), o) = (nodePerm (T := T) (Dx x) (letterOf x) Y)⁻¹ * o := by
  simp only [offRP, Program.comp_run, Program.fanout_run, ofFiniteDomain_run, getDP_run, projectFirst_run,
    projectSecond_run]
  rw [nodePermTabP_getD σv nodesP letterP hσ (Dx x) (letterOf x) x (hn x) (hl x)]

theorem offDP_run (hσ : σv = T.σ) (Dx : I → RibbonDiagram) (letterOf : I → ℕ → Fin n)
    (hn : ∀ x, nodesP.run x = (Dx x).nodes.map PNode.code) (hl : ∀ x Y, letterP.run (x, Y) = letterOf x Y)
    (x : I) (Y : ℕ) (o : H) :
    (offDP σv nodesP letterP).run ((x, Y), o) = nodePerm (T := T) (Dx x) (letterOf x) Y * o := by
  simp only [offDP, Program.comp_run, Program.fanout_run, ofFiniteDomain_run, getDP_run, projectFirst_run,
    projectSecond_run]
  rw [nodePermTabP_getD σv nodesP letterP hσ (Dx x) (letterOf x) x (hn x) (hl x)]

end Prog

/-! ## The letters of the leaves at the outcome of the run -/

section Concrete

open SymPlGH.Core SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
  SymPlGH.NativeOwner SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit

/-- The letter of a word node, `(0, false)` at a node that is no letter. -/
def nodeLetter : WordNode ℕ ℕ → Letter
  | .letter c o => (c, o)
  | _ => (0, false)

/-- The letter of a word node from its code. -/
def codeLetter (w : ℕ × ℕ × ℕ) : Letter := if w.1 = 1 ∨ w.1 = 2 then (w.2.1, decide (w.1 = 2)) else (0, false)

theorem codeLetter_code (w : WordNode ℕ ℕ) : codeLetter (Record.Direct.wordNodeCode w) = nodeLetter w := by
  rcases w with _ | ⟨a, _ | _⟩ | ⟨a, b⟩ | a <;> simp [codeLetter, Record.Direct.wordNodeCode, nodeLetter]

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'} (S : Section14Concrete X Cp)

set_option quotPrecheck false
set_option hygiene false

/-- The datum of the expansion. -/
local notation "𝐐" => plusDataKit X (routeBlocks X) (routeBanks X)

/-- **The letter of the node `Y` of the program of `D⁺` of a record**, the letter `(0, false)` at a node that is no
letter. -/
def plusLetterOf (r : Record) (Y : ℕ) : Fin (𝐐).R.letters :=
  (𝐐).X.letterOf (nodeLetter ((Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r).getD Y .empty))

/-- **The letters of the nodes of the program of `D⁺` of the outcome**, as a program on the input and the node. -/
def plusLetterP : Program (Input D × ℕ) (Fin (𝐐).R.letters) (prodBitEncoding (InputBits D) NB)
    (finBitEncoding (𝐐).R.letters) :=
  let w : Program (Input D × ℕ) (ℕ × ℕ × ℕ) _ CompileProg.CodeB :=
    CompileProg.wordNodeCodeProgram.comp (getDP (projectSecond _ _)
      ((projectFirst _ _).comp ((plusCctxP X S).comp (projectFirst _ _))) .empty)
  let t : Program (Input D × ℕ) ℕ _ NB := (projectFirst _ _).comp w
  (xLetterFinP (𝐐).X (datumLetterOfP X)).comp
    (ifProgram (EvenProg.orBP (isNatProgram t 1) (isNatProgram t 2))
      (((projectFirst _ _).comp ((projectSecond _ _).comp w)).fanout (isNatProgram t 2))
      (constant _ _ (0, false)))

theorem plusLetterP_run {x : Input D} {r : Record} {root : ℕ} (h : (S.pieces.run x).outcome = some (r, root))
    (Y : ℕ) : (plusLetterP X S).run (x, Y) = plusLetterOf X (Cp := Cp) r Y := by
  simp only [plusLetterP, Program.comp_run, xLetterFinP_run _ _ (datumLetterOfP_run X), ifProgram_run,
    EvenProg.orBP_run, isNatProgram_run, Program.fanout_run, projectFirst_run, projectSecond_run, getDP_run,
    CompileProg.wordNodeCodeProgram_run, constant_run, plusCctxP_run X S h]
  unfold plusLetterOf
  rw [← codeLetter_code]
  simp only [Record.cctx, cctxOf, codeLetter]
  split_ifs with h1 h2 h2
  · rfl
  · exfalso
    rw [Bool.or_eq_true] at h1
    rcases h1 with h | h
    · exact h2 (Or.inl (of_decide_eq_true h))
    · exact h2 (Or.inr (of_decide_eq_true h))
  · exfalso
    rw [Bool.or_eq_true] at h1
    rcases h2 with h | h
    · exact h1 (Or.inl (decide_eq_true h))
    · exact h1 (Or.inr (decide_eq_true h))
  · rfl

end Concrete

end SymPlGH.Paper.Section14Record
