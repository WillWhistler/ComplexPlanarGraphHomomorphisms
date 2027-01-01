module

public import SymPlGH.Paper.Section14RecordProgramLeafOpParts
public import SymPlGH.Paper.Section14RecordProgramShadedPartsNorm
public import SymPlGH.Paper.Section14RecordNormRec

/-!
# The normal form of the trees of a record by a machine (proof of Lemma 14.23, `Trees`)

The normal forms of the trees of a record are made one after the other, threading the program and the fresh key
(`normList`). The program and the key before the tree `j`, and the steps, are those of the normal form of the
equality tensor of the first `j` trees (`normList_snd_eq`), so each tree is brought to normal form by one call of the
machine of the normal form on its own (`normList_fst_eq`). The trees are put back by positions (`fillVerts_eq`,
`fillStretches_eq`). So `normRecP` computes the normal form of the trees of every record (`normRecP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run lengthProgram lengthProgram_run mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram
  inProgram_run flatMapWithProgram flatMapWithProgram_run takeP takeP_run enumProgram enumProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run appP appP_run addP addP_run ltP ltP_run)

/-! ## The normal forms one after the other -/

theorem forest_norm_ofListS : ∀ (ts : List RTree) (s : WordProgram × ℕ),
    (RForest.norm (RForest.ofListS ts) s).2 = (normList ts s).2
  | [], _ => rfl
  | t :: ts, s => by
    have h := forest_norm_ofListS ts (t.norm s).2.1
    simp only [RForest.ofListS, RForest.norm, normList, h]

/-- **The state and the steps after normal forms one after the other** are those of the equality tensor. -/
theorem normList_snd_eq (ts : List RTree) (s : WordProgram × ℕ) :
    (normList ts s).2 = ((RTree.equality (RForest.ofListS ts)).norm s).2 := by
  simp only [RTree.norm]
  rw [← forest_norm_ofListS]

/-- **Each tree brought to normal form from the state after the earlier ones.** -/
theorem normList_fst_eq : ∀ (ts : List RTree) (s : WordProgram × ℕ),
    (normList ts s).1 = ts.mapIdx fun j t => (t.norm (normList (ts.take j) s).2.1).1
  | [], _ => rfl
  | t :: ts, s => by
    rw [List.mapIdx_cons]
    simp only [normList, normList_fst_eq ts, List.take_zero, List.take_succ_cons]

theorem nr_map_mapIdx_pair {α β : Type} (l : List α) (g : ℕ × α → β) :
    (l.mapIdx fun k a => (k, a)).map g = l.mapIdx fun k a => g (k, a) := by
  apply List.ext_getElem (by simp); intro n h₁ h₂; simp

theorem getD_eq_ite {α : Type} (l : List α) (j : ℕ) (d d' : α) :
    l.getD j d = if j < l.length then l.getD j d' else d := by
  split_ifs with h
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt h)]

theorem getD_drop' {α : Type} (l : List α) (n j : ℕ) (d : α) : (l.drop n).getD j d = l.getD (n + j) d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop]

/-! ## Putting the trees back by positions -/

theorem fillVerts_eq : ∀ (vs : List (ℕ × RTree)) (ts : List RTree),
    fillVerts vs ts = vs.mapIdx fun j v => (v.1, ts.getD j v.2)
  | [], _ => rfl
  | v :: vs, [] => by
    rw [List.mapIdx_cons]
    simp only [fillVerts, List.getD_nil]
    congr 1
    apply List.ext_getElem (by simp); intro i h₁ h₂; simp
  | v :: vs, t :: ts => by
    rw [List.mapIdx_cons]
    simp only [fillVerts, List.getD_cons_zero, fillVerts_eq vs ts, List.getD_cons_succ]

theorem fillHang_eq : ∀ (hs : List (Bool × RTree)) (ts : List RTree),
    fillHang hs ts = hs.mapIdx fun j h => (h.1, ts.getD j h.2)
  | [], _ => rfl
  | h :: hs, [] => by
    rw [List.mapIdx_cons]
    simp only [fillHang, List.getD_nil]
    congr 1
    apply List.ext_getElem (by simp); intro i h₁ h₂; simp
  | h :: hs, t :: ts => by
    rw [List.mapIdx_cons]
    simp only [fillHang, List.getD_cons_zero, fillHang_eq hs ts, List.getD_cons_succ]

/-- The number of hanging trees of the first `k` stretches. -/
def hangBefore (ss : List (ℕ × List (Bool × RTree))) (k : ℕ) : ℕ := ((ss.take k).map fun s => s.2.length).sum

theorem hangBefore_zero (ss : List (ℕ × List (Bool × RTree))) : hangBefore ss 0 = 0 := by simp [hangBefore]

theorem hangBefore_cons_succ (s : ℕ × List (Bool × RTree)) (ss : List (ℕ × List (Bool × RTree))) (k : ℕ) :
    hangBefore (s :: ss) (k + 1) = s.2.length + hangBefore ss k := by simp [hangBefore]

theorem fillStretches_eq : ∀ (ss : List (ℕ × List (Bool × RTree))) (ts : List RTree),
    fillStretches ss ts = ss.mapIdx fun k s => (s.1, fillHang s.2 (ts.drop (hangBefore ss k)))
  | [], _ => rfl
  | s :: ss, ts => by
    rw [List.mapIdx_cons, fillStretches, fillStretches_eq ss, hangBefore_zero, List.drop_zero]
    simp only [hangBefore_cons_succ, List.drop_drop]

/-! ## The machine -/

section Machine

variable {J : Type} {eJ : BitEncoding J}

/-- The equality tensor of a list of trees. -/
def eqOfListP (l : Program J (List RTree) eJ (listBitEncoding rtreeBits)) : Program J RTree eJ rtreeBits :=
  rtreeP (appP (numsP [natProgram 0, lengthProgram l]) (flatMapWithProgram l (rtreeCodeP (entProgram rtreeBits))))
    (fun j => .equality (RForest.ofListS (l.run j))) fun j => by
      simp [RTree.code, RForest.ofListS_length, RForest.ofListS_code, List.flatMap_def]

@[simp] theorem eqOfListP_run (l : Program J (List RTree) eJ (listBitEncoding rtreeBits)) (j : J) :
    (eqOfListP l).run j = .equality (RForest.ofListS (l.run j)) := rfl

/-- **The program and the fresh key after the normal forms of the first `k` trees.** -/
def normAtP (ts : Program J (List RTree) eJ (listBitEncoding rtreeBits)) (s₀ : Program J NormS eJ normSBits)
    (k : Program J ℕ eJ NB) : Program J NormS eJ normSBits :=
  (projectFirst normSBits (listBitEncoding normStepBits)).comp ((projectSecond rtreeBits _).comp
    (normTreeP.comp ((eqOfListP (takeP k ts)).fanout s₀)))

theorem normAtP_run (ts : Program J (List RTree) eJ (listBitEncoding rtreeBits)) (s₀ : Program J NormS eJ normSBits)
    (k : Program J ℕ eJ NB) (j : J) :
    (normAtP ts s₀ k).run j = (normList ((ts.run j).take (k.run j)) (s₀.run j)).2.1 := by
  simp only [normAtP, Program.comp_run, Function.comp_apply, Program.fanout_run, projectFirst_run,
    projectSecond_run, eqOfListP_run, takeP_run, normTreeP_run, normList_snd_eq]

/-- A tree of a list at a position, or the given tree past its end. -/
def nrTreeAtP (l : Program J (List RTree) eJ (listBitEncoding rtreeBits)) (k : Program J ℕ eJ NB)
    (d : Program J RTree eJ rtreeBits) : Program J RTree eJ rtreeBits :=
  ifProgram (ltP k (lengthProgram l)) (getDP k l (.corner 0)) d

@[simp] theorem nrTreeAtP_run (l : Program J (List RTree) eJ (listBitEncoding rtreeBits)) (k : Program J ℕ eJ NB)
    (d : Program J RTree eJ rtreeBits) (j : J) : (nrTreeAtP l k d).run j = (l.run j).getD (k.run j) (d.run j) := by
  rw [getD_eq_ite _ _ _ (.corner 0)]
  simp [nrTreeAtP]

end Machine

section Record

variable {I : Type} {eI : BitEncoding I} (r : Program I Record eI recordData)

theorem Record.normKey_eq_keyBound (x : Record) : x.normKey = x.keyBound := rfl

/-- The program and the fresh key before the normal forms. -/
def normS₀P : Program I NormS eI normSBits := (programP r).fanout (keyBoundP r)

@[simp] theorem normS₀P_run (i : I) : (normS₀P r).run i = ((r.run i).program, (r.run i).normKey) := by
  simp [normS₀P, Record.normKey_eq_keyBound]

/-- **The normal forms of the trees of a record**, each from the state after the earlier ones. -/
def normTreesP : Program I (List RTree) eI (listBitEncoding rtreeBits) :=
  mapWithProgram (enumProgram (rtreesP r)) ((projectFirst rtreeBits (prodBitEncoding normSBits (listBitEncoding normStepBits))).comp
    (normTreeP.comp (((projectSecond NB rtreeBits).comp (entProgram _)).fanout
      (normAtP (inProgram (rtreesP r)) (inProgram (normS₀P r)) ((projectFirst NB rtreeBits).comp (entProgram _))))))

theorem normTreesP_run (i : I) : (normTreesP r).run i = (normRun (r.run i)).1 := by
  rw [normRun, normList_fst_eq]
  simp only [normTreesP, mapWithProgram_run, enumProgram_run, nr_map_mapIdx_pair, Program.comp_run, Function.comp_apply,
    Program.fanout_run, projectFirst_run, projectSecond_run, entProgram_run, normAtP_run, inProgram_run, rtreesP_run,
    normS₀P_run, normTreeP_run, Record.rtrees_eq_trees]

/-- The normal form of the equality tensor of all trees of a record. -/
def normAllP : Program I (RTree × NormS × List NormStep) eI
    (prodBitEncoding rtreeBits (prodBitEncoding normSBits (listBitEncoding normStepBits))) :=
  normTreeP.comp ((eqOfListP (rtreesP r)).fanout (normS₀P r))

/-- The steps of the normal forms of the trees of a record. -/
def normStepsP : Program I (List NormStep) eI (listBitEncoding normStepBits) :=
  (projectSecond normSBits _).comp ((projectSecond rtreeBits _).comp (normAllP r))

/-- The program after the normal forms of the trees of a record. -/
def normProgP : Program I WordProgram eI programBits :=
  (projectFirst programBits NB).comp ((projectFirst normSBits (listBitEncoding normStepBits)).comp
    ((projectSecond rtreeBits _).comp (normAllP r)))

theorem normAllP_snd (i : I) : ((normAllP r).run i).2 = (normRun (r.run i)).2 := by
  simp only [normAllP, Program.comp_run, Function.comp_apply, Program.fanout_run, eqOfListP_run, rtreesP_run,
    normS₀P_run, normTreeP_run, normRun, normList_snd_eq, Record.rtrees_eq_trees]

@[simp] theorem normStepsP_run (i : I) : (normStepsP r).run i = (normRun (r.run i)).2.2 := by
  rw [← normAllP_snd]; simp [normStepsP]

@[simp] theorem normProgP_run (i : I) : (normProgP r).run i = (normRun (r.run i)).2.1.1 := by
  rw [← normAllP_snd]; simp [normProgP]

/-- **The trees of the vertices after the normal forms.** -/
def normVertsP : Program I (List (ℕ × RTree)) eI (listBitEncoding vtreeBits) :=
  mapWithProgram (enumProgram (vertexTreesP r))
    (((projectFirst NB rtreeBits).comp ((projectSecond NB vtreeBits).comp (entProgram _))).fanout
      (nrTreeAtP (inProgram (normTreesP r)) ((projectFirst NB vtreeBits).comp (entProgram _))
        ((projectSecond NB rtreeBits).comp ((projectSecond NB vtreeBits).comp (entProgram _)))))

@[simp] theorem normVertsP_run (i : I) : (normVertsP r).run i = (normRec (r.run i)).vertexTrees := by
  simp only [normRec, fillVerts_eq]
  simp only [normVertsP, mapWithProgram_run, enumProgram_run, nr_map_mapIdx_pair, Program.comp_run, Function.comp_apply,
    Program.fanout_run, projectFirst_run, projectSecond_run, entProgram_run, nrTreeAtP_run, inProgram_run, normTreesP_run,
    vertexTreesP_run]

/-- The number of hanging trees of the stretches before a stretch. -/
def hangBeforeP : Program ((ℕ × (ℕ × List (Bool × RTree))) × I) ℕ (prodBitEncoding (prodBitEncoding NB stretchBits) eI)
    NB :=
  naturalListSum.comp (mapWithProgram (takeP ((projectFirst NB stretchBits).comp (entProgram _)) (inProgram (stretchesP r)))
    (lengthProgram ((projectSecond NB (listBitEncoding hangBits)).comp (entProgram stretchBits))))

@[simp] theorem hangBeforeP_run (k : ℕ) (s : ℕ × List (Bool × RTree)) (i : I) :
    (hangBeforeP r).run ((k, s), i) = hangBefore (r.run i).stretches k := by
  simp [hangBeforeP, hangBefore, Program.comp_run]

/-- The hanging trees of a stretch after the normal forms. -/
def normHangP : Program ((ℕ × (ℕ × List (Bool × RTree))) × I) (List (Bool × RTree))
    (prodBitEncoding (prodBitEncoding NB stretchBits) eI) (listBitEncoding hangBits) :=
  mapWithProgram (enumProgram ((projectSecond NB (listBitEncoding hangBits)).comp ((projectSecond NB stretchBits).comp (entProgram _))))
    (((projectFirst BB rtreeBits).comp ((projectSecond NB hangBits).comp (entProgram _))).fanout
      (nrTreeAtP (inProgram (inProgram (normTreesP r)))
        (addP (inProgram (inProgram (lengthProgram (vertexTreesP r)))) (addP (inProgram (hangBeforeP r))
          ((projectFirst NB hangBits).comp (entProgram _))))
        ((projectSecond BB rtreeBits).comp ((projectSecond NB hangBits).comp (entProgram _)))))

/-- **The stretches after the normal forms.** -/
def normStretchesP : Program I (List (ℕ × List (Bool × RTree))) eI (listBitEncoding stretchBits) :=
  mapWithProgram (enumProgram (stretchesP r))
    (((projectFirst NB (listBitEncoding hangBits)).comp ((projectSecond NB stretchBits).comp (entProgram _))).fanout
      (normHangP r))

@[simp] theorem normStretchesP_run (i : I) : (normStretchesP r).run i = (normRec (r.run i)).stretches := by
  simp only [normRec, fillStretches_eq, fillHang_eq, getD_drop']
  simp only [normStretchesP, normHangP, mapWithProgram_run, enumProgram_run, nr_map_mapIdx_pair, Program.comp_run,
    Function.comp_apply, Program.fanout_run, projectFirst_run, projectSecond_run, entProgram_run, nrTreeAtP_run, inProgram_run,
    normTreesP_run, vertexTreesP_run, stretchesP_run, addP_run, lengthProgram_run, hangBeforeP_run]

/-- **The faces after the normal forms**: every entry follows the steps. -/
def normFacesP : Program I (List (List ℕ × List (List RItem) × ℕ)) eI (listBitEncoding faceBits) :=
  mapWithProgram (facesP r)
    (((projectFirst LNB _).comp (entProgram faceBits)).fanout
      ((mapWithProgram ((projectFirst (listBitEncoding (listBitEncoding ritemBits)) NB).comp
          ((projectSecond LNB _).comp (entProgram faceBits))) (fuseItemsP (inProgram (inProgram (normStepsP r))) (entProgram _))).fanout
        ((projectSecond (listBitEncoding (listBitEncoding ritemBits)) NB).comp
          ((projectSecond LNB _).comp (entProgram faceBits)))))

@[simp] theorem normFacesP_run (i : I) : (normFacesP r).run i = (normRec (r.run i)).faces := by
  simp only [normRec, show NormStep.applyAll (normRun (r.run i)).2.2 = fuseSteps (normRun (r.run i)).2.2 from
    funext (applyAll_eq_fuseSteps' _)]
  simp only [normFacesP, mapWithProgram_run, Program.comp_run, Function.comp_apply, Program.fanout_run, projectFirst_run,
    projectSecond_run, entProgram_run, inProgram_run, fuseItemsP_run, normStepsP_run, facesP_run]

/-- **The normal form of the trees of a record** (`normRec`), by a machine. -/
def normRecP : Program I Record eI recordData :=
  recordP (graphP r) (normVertsP r) (normStretchesP r) (normFacesP r) (normProgP r) (exprsP r) (formsP r) (qP r)

/-- **The machine computes the normal form of the trees**, on every record. -/
@[simp] theorem normRecP_run (i : I) : (normRecP r).run i = normRec (r.run i) := by
  simp only [normRecP, recordP_run, normVertsP_run, normStretchesP_run, normFacesP_run, normProgP_run, graphP_run,
    exprsP_run, formsP_run, qProgram_run]
  rfl

end Record

end SymPlGH.Paper.Section14Record
