module

public import SymPlGH.Paper.Section14RecordProgramOpsM2Core
public import SymPlGH.Paper.Section14RecordProgramRotFace
public import SymPlGH.Paper.Section14RecordProgramPushAll
public import SymPlGH.Paper.Section14RecordProgramOpsGuard

/-!
# The rotation stage and the contraction by machines (Lemma 14.8 on records)

The orientation of the crossing with a key in the trees of a record is read off the list of the crossings of the
trees in order (`crossInvRules`, `invOf_eq_lookup`); so the node and the orientation of an item (`Record.wlpItemPair`)
are computed by a machine. With machines for the rotations of the kit (`RotMachines`), the rotation of the content of
the white face around `z` (`m2RotStage`) is computed by a machine on every record and dart (`rotStageP_run`), and the
contraction (`m2Op`), guarded by the shape `opShape`, on every record and dart (`m2OpP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Decision.Even.Open
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run lengthProgram lengthProgram_run flattenProgram flattenProgram_run dropP dropP_run
  idxOfProgram idxOfProgram_run memP memP_run eqP eqP_run mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run revProgram revProgram_run
  lookupDP lookupDP_run wordLensProgram wordLensProgram_run word_length)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run appP appP_run singleProgram singleProgram_run addP addP_run
  isNatProgram isNatProgram_run notP notP_run ltP ltP_run leP leP_run)

/-! ## The orientations of the crossings -/

theorem cross_size_le (k M : ℕ) (b : Bool) (h : k ≤ M) :
    (prodBitEncoding NB BB).size (k, b) ≤ 3 * (Nat.size M + 1) := piece_size_le k M b h

/-- The rules of the crossings of a tree with their orientations, in order. -/
def crossInvRules : ListRules (ℕ × Bool) (prodBitEncoding NB BB) where
  pre := singleProgram (cKey.fanout cInv)
  suf := constant _ _ []
  readout := constant _ _ []
  corner := constant _ _ []
  cX := 3
  pre_len := fun _ => by simp
  suf_len := fun _ => by simp
  readout_len := fun _ => by simp
  corner_len := fun _ => by simp
  pre_size := fun M f h1 _ x hx => by simp at hx; subst hx; exact cross_size_le _ M _ h1
  suf_size := fun M f _ _ x hx => by simp at hx
  readout_size := fun M f _ _ _ _ x hx => by simp at hx
  corner_size := fun M c _ x hx => by simp at hx

theorem crossLookup_append (k : ℕ) : ∀ (l₁ l₂ : List (ℕ × Bool)),
    (l₁ ++ l₂).lookup k = (l₁.lookup k).orElse fun _ => l₂.lookup k
  | [], _ => rfl
  | a :: l₁, l₂ => by
      rw [List.cons_append, List.lookup_cons, List.lookup_cons]
      cases k == a.1
      · exact crossLookup_append k l₁ l₂
      · rfl

mutual
theorem invOf_eq_lookup (k : ℕ) : ∀ t : RTree, RTree.invOf k t = (crossInvRules.ltree t).lookup k
  | .equality cs => by rw [ListRules.ltree, ← invOf_forest_eq_lookup k cs]; rfl
  | .crossing key p inv c => by
      rw [ListRules.ltree, RTree.invOf]
      simp only [crossInvRules, singleProgram_run, Program.fanout_run, cKey, cInv, projectFirst_run, Program.comp_run,
        Function.comp_apply, projectSecond_run, constant_run, List.append_nil, List.singleton_append,
        List.lookup_cons]
      by_cases h : key = k
      · subst h; simp
      · rw [if_neg h, invOf_eq_lookup k c]
        have : (k == key) = false := beq_false_of_ne (Ne.symm h)
        rw [this]
        rfl
  | .readout _ _ _ _ => by simp [ListRules.ltree, RTree.invOf, crossInvRules]
  | .corner _ => by simp [ListRules.ltree, RTree.invOf, crossInvRules]

theorem invOf_forest_eq_lookup (k : ℕ) : ∀ cs : RForest, RForest.invOf k cs = (crossInvRules.lforest cs).lookup k
  | .nil => rfl
  | .cons t rest => by
      rw [RForest.invOf, ListRules.lforest, crossLookup_append, invOf_eq_lookup k t,
        invOf_forest_eq_lookup k rest]
end

theorem invOf_headD_eq_lookup (k : ℕ) : ∀ ts : List RTree,
    (ts.map (RTree.invOf k)).reduceOption.headD false = ((ts.flatMap crossInvRules.ltree).lookup k).getD false
  | [] => rfl
  | t :: ts => by
      rw [List.map_cons, List.flatMap_cons, crossLookup_append, ← invOf_eq_lookup]
      cases h : RTree.invOf k t
      · simp only [List.reduceOption_cons_of_none, Option.orElse_none]
        exact invOf_headD_eq_lookup k ts
      · simp [List.reduceOption_cons_of_some]

section Item

variable {J : Type} {eJ : BitEncoding J}

/-- The crossings of the trees of a record with their orientations. -/
def crossingsP (r : Program J Record eJ recordData) : Program J (List (ℕ × Bool)) eJ piecesBits :=
  flattenProgram ((mapFramedList crossInvRules.ltreeP).comp (rtreesP r))

theorem crossingsP_run (r : Program J Record eJ recordData) (j : J) :
    (crossingsP r).run j = (r.run j).rtrees.flatMap crossInvRules.ltree := by
  simp only [crossingsP, flattenProgram_run, Program.comp_run, Function.comp_apply, mapFramedList_run, rtreesP_run,
    List.flatMap_def]
  rw [show crossInvRules.ltreeP.run = crossInvRules.ltree from funext crossInvRules.ltreeP_run]

/-- **The node of an item and the orientation of its side** (`Record.wlpItemPair`), by a machine. -/
def itemPairP (r : Program J Record eJ recordData) (it : Program J RItem eJ ritemBits) :
    Program J (ℕ × Bool) eJ (prodBitEncoding NB BB) :=
  let f := (injOutP _ RItem.toFields RItem.toFields_injective).comp it
  let k : Program J ℕ eJ NB := (projectFirst NB _).comp f
  let s : Program J (Option Bool) eJ (optionBitEncoding BB) := (projectFirst _ NB).comp ((projectSecond NB _).comp f)
  let n : Program J ℕ eJ NB := (projectSecond _ NB).comp ((projectSecond NB _).comp f)
  let b : Program J Bool eJ BB := lookupDP k (crossingsP r) (constant _ BB false)
  n.fanout (ifProgram ((optionIsSome BB).comp s) (ifProgram ((optionGetD BB false).comp s) b (notP b)) (constant _ BB false))

theorem itemPairP_run (r : Program J Record eJ recordData) (it : Program J RItem eJ ritemBits) (j : J) :
    (itemPairP r it).run j = (r.run j).wlpItemPair (it.run j) := by
  have hit : ∀ x : RItem, it.run j = x → (itemPairP r it).run j = (r.run j).wlpItemPair x := by
    intro x hx
    obtain ⟨k, s, n⟩ := x
    have hf : ((injOutP (prodBitEncoding NB (prodBitEncoding (optionBitEncoding BB) NB)) RItem.toFields
        RItem.toFields_injective).comp it).run j = (k, s, n) := by
      show RItem.toFields (it.run j) = _
      rw [hx]; rfl
    simp only [itemPairP, Program.fanout_run, Program.comp_run, Function.comp_apply, hf, projectFirst_run,
      projectSecond_run, ifProgram_run, optionIsSome_run, optionGetD_run, lookupDP_run, crossingsP_run, constant_run,
      notP_run, Record.wlpItemPair, invOf_headD_eq_lookup]
    rcases s with _ | _ | _ <;> rfl
  exact hit _ rfl

end Item

/-! ## The rotation stage -/

theorem findIdx_eq_idxOf {α : Type} (p : α → Bool) : ∀ l : List α,
    l.findIdx p = (l.map fun a => if p a then 1 else 0).idxOf 1
  | [] => rfl
  | a :: l => by
      rw [List.findIdx_cons, List.map_cons, List.idxOf_cons, findIdx_eq_idxOf p l]
      cases p a <;> simp

namespace M2

/-- **The index of the white face around `z`** (`Record.m2WhiteIdx`). -/
def whiteIdxP : Program M2In ℕ rdBits NB :=
  idxOfProgram (natProgram 1) (mapWithProgram (facesP m2rP) (ifProgram (memP (inProgram m2zSP) ((projectFirst LNB _).comp (entProgram faceBits)))
    (natProgram 1) (natProgram 0)))

theorem whiteIdxP_run (x : M2In) : whiteIdxP.run x = x.1.m2WhiteIdx x.2 := by
  simp only [whiteIdxP, idxOfProgram_run, natProgram_run, mapWithProgram_run, facesP_run, m2rP, projectFirst_run, ifProgram_run, memP_run,
    inProgram_run, m2zSP_run, Program.comp_run, Function.comp_apply, entProgram_run, Record.m2WhiteIdx, findIdx_eq_idxOf]

/-- **The white face around `z`.** -/
def whiteP : Program M2In M2Face rdBits faceBits := getDP whiteIdxP (facesP m2rP) ([], [], 0)

theorem whiteP_run (x : M2In) : whiteP.run x = x.1.m2White x.2 := by
  simp only [whiteP, getDP_run, whiteIdxP_run, facesP_run, m2rP, projectFirst_run, Record.m2White]

/-- **The items read first in the white face around `z`** (`Record.m2RotItems`). -/
def rotItemPairsP : Program M2In (List (ℕ × Bool)) rdBits piecesBits :=
  mapWithProgram (flattenProgram (revProgram (dropP (idxOfProgram rcP ((projectFirst LNB _).comp whiteP))
      ((projectFirst _ NB).comp ((projectSecond LNB _).comp whiteP)))))
    (itemPairP (inProgram m2rP) (entProgram ritemBits))

theorem rotItemPairsP_run (x : M2In) : rotItemPairsP.run x = x.1.m2RotItems x.2 := by
  simp only [rotItemPairsP, mapWithProgram_run, flattenProgram_run, revProgram_run, dropP_run, idxOfProgram_run, rcP_run, Program.comp_run,
    Function.comp_apply, projectFirst_run, projectSecond_run, whiteP_run, itemPairP_run, inProgram_run, entProgram_run, m2rP,
    Record.m2RotItems]

/-- **The rotation happens** (`Record.m2Wrap`). -/
def wrapP : Program M2In Bool rdBits BB :=
  let darts : Program M2In (List ℕ) rdBits LNB := (projectFirst LNB _).comp whiteP
  SymPlGH.Record.Direct.CoreProg.bandProgram (memP LbP darts)
    (SymPlGH.Record.Direct.CoreProg.bandProgram (memP rcP darts)
      (SymPlGH.Record.Direct.CoreProg.bandProgram (ltP (idxOfProgram LbP darts) (idxOfProgram rcP darts))
        (notP (isNatProgram (lengthProgram rotItemPairsP) 0))))

theorem wrapProgram_run (x : M2In) : wrapP.run x = x.1.m2Wrap x.2 := by
  simp only [wrapP, SymPlGH.Record.Direct.CoreProg.bandProgram_run, memP_run, LbP_run, rcP_run, Program.comp_run,
    Function.comp_apply, projectFirst_run, whiteP_run, ltP_run, idxOfProgram_run, notP_run, isNatProgram_run, lengthProgram_run,
    rotItemPairsP_run, Record.m2Wrap, List.length_eq_zero_iff]
  simp only [Bool.decide_and, decide_not]

/-- **The node of the dual of the string of the items read first, and the program with it** (`Record.m2RotDual`). -/
def rotDualP : Program M2In (Option ℕ × WordProgram) rdBits (prodBitEncoding (optionBitEncoding NB) programBits) :=
  pushAllP (programP m2rP) (mapWithProgram (revProgram rotItemPairsP)
    ((projectFirst NB BB).comp (entProgram _) |>.fanout (notP ((projectSecond NB BB).comp (entProgram _)))))

theorem rotDualP_run (x : M2In) :
    rotDualP.run x = pushAll x.1.program ((x.1.m2RotItems x.2).reverse.map fun y => (y.1, !y.2)) := by
  simp only [rotDualP, pushAllP_run, programP_run, m2rP, projectFirst_run, mapWithProgram_run, revProgram_run, rotItemPairsP_run,
    Program.fanout_run, Program.comp_run, Function.comp_apply, entProgram_run, projectSecond_run, notP_run]

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  {ops : KitFormOps K Kt letters bank Gen} (M : RotMachines ops)

/-- **The rotation stage of the contraction** (`m2RotStage`), by a machine. -/
def rotStageP : Program M2In Record rdBits recordData :=
  let ws : Program M2In WordProgram rdBits programBits := (projectSecond _ programBits).comp rotDualP
  let p : Program M2In ℕ rdBits NB := (optionGetD NB 0).comp ((projectFirst _ programBits).comp rotDualP)
  ifProgram wrapP (M.rotFaceP (recordP (graphP m2rP) (vertexTreesP m2rP) (stretchesP m2rP) (facesP m2rP) ws
      (exprsP m2rP) (formsP m2rP) (qP m2rP)) whiteIdxP p (getDP p (wordLensProgram.comp ws) 0))
    m2rP

theorem rotStageP_run (x : M2In) : (rotStageP M).run x = m2RotStage ops x.1 x.2 := by
  unfold m2RotStage
  simp only [rotStageP, ifProgram_run, wrapProgram_run, RotMachines.rotFaceP_run, recordP_run, graphP_run, vertexTreesP_run,
    stretchesP_run, facesP_run, Program.comp_run, Function.comp_apply, projectSecond_run, projectFirst_run,
    rotDualP_run, exprsP_run, formsP_run, qProgram_run, m2rP, whiteIdxP_run, optionGetD_run, getDP_run, wordLensProgram_run,
    ← word_length, Record.m2RotDual]

/-- The rotation keeps the dart code. -/
theorem m2RotStage_graph (r : Record) (d : ℕ) : (m2RotStage ops r d).graph = r.graph := by
  unfold m2RotStage
  split_ifs
  · unfold Record.rotFace
    split
    · rfl
    · simp [Record.setForm, Record.setContent, Record.pushExprs_eq]
  · rfl

/-! ## The contraction -/

/-- **The contraction on a record of the shape** (`m2Op`), by a machine. -/
def m2OpShapedP : Program M2In (Option Record) rdBits (optionBitEncoding recordData) :=
  m2AfterRotP.comp ((rotStageP M).fanout dP)

/-- **The contraction guarded by the shape** (`shapedOp (m2Op ops)`), by a machine. -/
def m2OpP : Program M2In (Option Record) rdBits (optionBitEncoding recordData) :=
  ifProgram (leP (countP gP) (addP (lengthProgram (leftP gP)) (natProgram 1)))
    (m2OpShapedP M) (constant _ _ none)

/-- **The machine computes the guarded contraction** on every record and dart. -/
theorem m2OpP_run (r : Record) (d : ℕ) : (m2OpP M).run (r, d) = shapedOp (m2Op ops) r d := by
  unfold shapedOp opShape
  simp only [m2OpP, ifProgram_run, leP_run,
    countP_run, gP, graphP_run, m2rP, projectFirst_run, addP_run, lengthProgram_run, leftP_run, natProgram_run, constant_run]
  split_ifs with h
  · simp only [m2OpShapedP, Program.comp_run, Function.comp_apply, Program.fanout_run, rotStageP_run, dP,
      projectSecond_run, projectFirst_run]
    have hs : (m2RotStage ops r d, d).1.graph.count ≤ (m2RotStage ops r d, d).1.graph.left.length + 1 := by
      simp only [m2RotStage_graph]; exact of_decide_eq_true h
    rw [m2AfterRotP_run _ hs]
    rfl
  · rfl

end M2

end SymPlGH.Paper.Section14Record
