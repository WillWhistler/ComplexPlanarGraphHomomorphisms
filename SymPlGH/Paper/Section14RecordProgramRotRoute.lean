module

public import SymPlGH.Paper.Section14RecordProgramRotTablesP
public import SymPlGH.Paper.Section14RecordProgramRotFace
public import SymPlGH.Paper.Section14RecordProgramTreeTabs
public import SymPlGH.Paper.Section14RecordKitFormOpsInst

/-!
# The rotations of the route at a node of the program (proof of Lemma 14.23)

At the operations of the kit of the matrix of the datum (`routeFormOps`), the wire carried by a rotation and the
index of its scalar depend on the string only through the table of its transport (`rotWire_eq_rotWireT`,
`rotConst_eq_rotConstT`). The tables of the strings of all nodes of a program, with the tables of their duals, are
computed one node at a time (`TreeEval.tabsProgram`, at the fixed tables of the letters `rotLetters`): a
concatenation composes the tables (`wordTable_append`), a dual exchanges the two (`gTabsFrom_rot`). So the two
operations at a node of a program are computed by machines on every program and node (`routeRotMachines`), without
writing the string.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14RecordKit

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.CopyPartition SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.Paper.WireSystemRoute SymPlGH.Decision.Even.Exist SymPlGH.Decision.Even.Open
  SymPlGH.Paper.Section14Record SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Paper.Section14Record.TreeEval
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run)

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q}
  {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
      D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
    {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)]
    [DecidableEq (ClassVariant D DL DR C)]

/-! ## The tables of the nodes -/

theorem wordTable_nil : wordTable X [] = idTransTable X := rfl

theorem wordTable_lt (Q : Word) : ∀ m ∈ wordTable X Q, m < transBound X := wordTransTable_lt X _

theorem length_wordTable (Q : Word) : (wordTable X Q).length = transBound X := length_wordTransTable X _

/-- **The table of a juxtaposition is the composite of the tables.** -/
theorem wordTable_append (Q R : Word) : wordTable X (Q ++ R) = compT (wordTable X Q) (wordTable X R) := by
  rw [wordTable, expandW_append, wordTransTable_append, compT]
  refine List.map_congr_left fun m hm => ?_
  have hlt : m < (wordTable X Q).length := by rw [length_wordTable]; exact wordTransTable_lt X _ m hm
  simp only [tabAt]
  rw [show wordTransTable X (expandW (routeBlocks X).wl Q) = wordTable X Q from rfl,
    List.getD_eq_getElem _ _ hlt, List.getD_eq_getElem _ _ hlt]

/-- The table of a string and of its dual. -/
def tablePair (w : Word) : Pair := (wordTable X w, wordTable X (WordNode.dualWord w))

/-- **The fixed tables of the letters**: of a letter and of its dual; the identity off the letters. -/
def rotLetters : Letters where
  letterT := (List.range (routeBlocks X).nb).map fun a => (wordTable X [(a, false)], wordTable X [(a, true)])
  letterD := (idTransTable X, idTransTable X)
  idP := (idTransTable X, idTransTable X)

theorem wordTable_single (a : Letter) : wordTable X [a] = letterTable X a := by
  simp [wordTable, expandW, letterTable]

theorem tablePair_nil : tablePair X [] = (idTransTable X, idTransTable X) := rfl

theorem getD_map_tablePair (l : List Word) (i : ℕ) :
    (l.map (tablePair X)).getD i (idTransTable X, idTransTable X) = tablePair X (l.getD i []) := by
  rw [← tablePair_nil, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[i]? <;> rfl

theorem gNodeStep_rot (acc : List Word) (nd : WordNode ℕ ℕ) :
    gNodeStep (rotLetters X) (acc.map (tablePair X)) nd = tablePair X (nd.read fun i => acc.getD i []) := by
  rcases nd with _ | ⟨a, o⟩ | ⟨l, r⟩ | x
  · rfl
  · have hl : (rotLetters X).letterT.getD a (rotLetters X).letterD = (wordTable X [(a, false)], wordTable X [(a, true)]) := by
      simp only [rotLetters]
      by_cases ha : a < (routeBlocks X).nb
      · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range ha]; rfl
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega), wordTable_single, wordTable_single,
          letterTable_of_ge X _ (by simp; omega), letterTable_of_ge X _ (by simp; omega)]
        rfl
    cases o <;> simp only [gNodeStep, hl, WordNode.read, tablePair, WordNode.dualWord] <;> rfl
  · simp only [gNodeStep, rotLetters, getD_map_tablePair, WordNode.read, tablePair, wordTable_append,
      WordNode.dualWord_append]
  · simp only [gNodeStep, rotLetters, getD_map_tablePair, WordNode.read, tablePair, SymPlGH.Record.Direct.dualWord_dualWord]

theorem gTabsFrom_rot : ∀ (ws : WordProgram) (acc : List Word),
    gTabsFrom (rotLetters X) (acc.map (tablePair X)) ws = (WordProgram.readsFrom acc ws).map (tablePair X)
  | [], _ => rfl
  | nd :: ws, acc => by
      rw [gTabsFrom, WordProgram.readsFrom, gNodeStep_rot, ← gTabsFrom_rot ws, List.map_append]
      rfl

/-- **The tables of a node of a program**: of its string and of the dual. -/
theorem gTabsFrom_getD (ws : WordProgram) (p : ℕ) :
    (gTabsFrom (rotLetters X) [] ws).getD p (idTransTable X, idTransTable X) = tablePair X (ws.word p) := by
  have := gTabsFrom_rot X ws []
  simp only [List.map_nil] at this
  rw [this, getD_map_tablePair]
  rfl

theorem rotLetters_small : (rotLetters X).Small (transBound X) (transBound X) := by
  have hT : ∀ Q : Word, (wordTable X Q).length ≤ transBound X ∧ ∀ e ∈ wordTable X Q, e ≤ transBound X :=
    fun Q => ⟨(length_wordTable X Q).le, fun e he => (wordTable_lt X Q e he).le⟩
  refine ⟨fun pr hpr => ?_, ?_, ?_⟩
  · simp only [rotLetters, List.mem_map, List.mem_range] at hpr
    obtain ⟨a, -, rfl⟩ := hpr
    exact ⟨(hT _).1, (hT _).1, (hT _).2, (hT _).2⟩
  · exact ⟨(hT []).1, (hT []).1, (hT []).2, (hT []).2⟩
  · exact ⟨(hT []).1, (hT []).1, (hT []).2, (hT []).2⟩

/-- The cap of the fold of the tables. -/
def rotCap : ℕ := 2 * (6 * (transBound X * (Nat.size (transBound X) + 1) + 2) + 1) + 2

/-- **The table of the string of the node `p` of the program `ws`**, by a machine. -/
def nodeTableP : Program (WordProgram × ℕ) (List ℕ) progNodeBits LNB :=
  (projectFirst LNB LNB).comp (getDP (projectSecond programBits NB)
    ((tabsProgram (rotLetters X) (rotCap X)).comp (projectFirst programBits NB)) (idTransTable X, idTransTable X))

theorem nodeTableP_run (ws : WordProgram) (p : ℕ) : (nodeTableP X).run (ws, p) = wordTable X (ws.word p) := by
  simp only [nodeTableP, Program.comp_run, Function.comp_apply, getDP_run, projectSecond_run, projectFirst_run,
    tabsProgram_run (rotLetters X) (rotLetters_small X) (rotCap X) le_rfl, gTabsFrom_getD]
  rfl

/-! ## The machines of the rotations -/

/-- **The wire carried by a rotation across the string of a node**, by a machine. -/
def rotWireAtP : Program (Bool × (WordProgram × ℕ) × ℕ) ℕ (prodBitEncoding BB (prodBitEncoding progNodeBits NB)) NB :=
  (rotWireTP X).comp ((projectFirst BB _).fanout (((nodeTableP X).comp ((projectFirst progNodeBits NB).comp
    (projectSecond BB _))).fanout ((projectSecond progNodeBits NB).comp (projectSecond BB _))))

theorem rotWireAtP_run (s : Bool) (ws : WordProgram) (p b : ℕ) :
    (rotWireAtP X).run (s, (ws, p), b) = rotWire X s (ws.word p) b := by
  simp only [rotWireAtP, Program.comp_run, Function.comp_apply, Program.fanout_run, projectFirst_run,
    projectSecond_run, nodeTableP_run, rotWireTP_run, rotWire_eq_rotWireT]

/-- **The index of the scalar of a rotation across the string of a node**, by a machine. -/
def rotConstAtP : Program (Option ℕ × Option ℕ × (WordProgram × ℕ)) ℕ
    (prodBitEncoding optNB (prodBitEncoding optNB progNodeBits)) NB :=
  let eI := prodBitEncoding optNB (prodBitEncoding optNB progNodeBits)
  let Tb : Program (Option ℕ × Option ℕ × (WordProgram × ℕ)) (List ℕ) eI LNB :=
    (nodeTableP X).comp ((projectSecond optNB progNodeBits).comp (projectSecond optNB _))
  let optPair (o : Program (Option ℕ × Option ℕ × (WordProgram × ℕ)) (Option ℕ) eI optNB) :
      Program (Option ℕ × Option ℕ × (WordProgram × ℕ)) (Option (ℕ × ℕ)) eI optPairBits :=
    SymPlGH.Evaluation.Odd.Record.EvenProg.optMapProgram o Tb (pairOfP X (projectSecond NB LNB) (projectFirst NB LNB))
      0 (0, 0)
  (fixedFiniteValueTableProgram (prodBitEncoding optPairBits optPairBits) NB (rotConstKeys X)
    (fun k => rotConstT X k.1 k.2) 0).comp
    ((optPair (projectFirst optNB _)).fanout
      (optPair ((projectFirst optNB progNodeBits).comp (projectSecond optNB _))))

theorem rotConstAtP_run (R L : Option ℕ) (ws : WordProgram) (p : ℕ) :
    (rotConstAtP X).run (R, L, (ws, p)) = rotConst X R L (ws.word p) := by
  rw [rotConst_eq_rotConstT]
  simp only [rotConstAtP, Program.comp_run, Function.comp_apply, Program.fanout_run, projectFirst_run,
    projectSecond_run, SymPlGH.Evaluation.Odd.Record.EvenProg.optMapProgram_run, nodeTableP_run, pairOfP_run]
  refine fixedFiniteValueTableProgram_mem _ _ _ _ _ _ ?_
  have hk : ∀ o : Option ℕ, o.map (pairOf X (wordTable X (ws.word p))) ∈
      (none :: ((currentKeys X).flatMap fun M => (currentKeys X).map fun N => some (M, N)) : List (Option (ℕ × ℕ))) := by
    intro o
    cases o with
    | none => exact List.mem_cons_self
    | some b =>
        obtain ⟨h1, h2⟩ := pairOf_mem X b (ws.word p)
        refine List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨_, h1, List.mem_map.2 ⟨_, h2, rfl⟩⟩)
  simp only [rotConstKeys]
  exact List.mem_flatMap.2 ⟨_, hk R, List.mem_map.2 ⟨_, hk L, rfl⟩⟩

/-- **The machines of the rotations of the route**, at a node of a program. -/
def routeRotMachines (r : ℕ) : RotMachines (routeFormOps X r) where
  wireAt := rotWireAtP X
  constAt := rotConstAtP X
  wireAt_run s ws p b := rotWireAtP_run X s ws p b
  constAt_run R L ws p := rotConstAtP_run X R L ws p

end Route

end SymPlGH.Paper.Section14RecordKit
