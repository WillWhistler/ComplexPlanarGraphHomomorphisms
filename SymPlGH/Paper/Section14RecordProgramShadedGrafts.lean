module

public import SymPlGH.Paper.Section14RecordProgramShadedSubst
public import SymPlGH.Paper.Section14RecordProgramShadedStrings
public import SymPlGH.Paper.Section14RecordProgramOpsM2Parts

/-!
# The grafts of the shaded bigon by machines (proof of Lemma 14.23)

The contour of a tree is the list of its pieces (`contour_eq_pieces`), so it is read by `piecesP`. The graft at `P_x`
(`xgR`) is the equality tensor of the trees of the left side, behind one crossing; the graft at `Q_y` (`ygR`) nests
each tree of the right side and each crossing of the left side into the next, so its tokens are the tokens of the
entries one after the other, each entry of the left side reading the key and the node at the number of earlier
entries of the left side (`ygR_code`). The vertex of a dart is found among the vertex trees by the orbit of the
rotation (`vertexIdxP`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run lengthProgram lengthProgram_run takeP takeP_run dropP dropP_run mapWithProgram
  mapWithProgram_run entProgram entProgram_run inProgram inProgram_run flatMapWithProgram flatMapWithProgram_run eqP eqP_run memP memP_run enumProgram enumProgram_run
  idxOfProgram idxOfProgram_run flattenProgram flattenProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run singleProgram singleProgram_run appP appP_run addP addP_run
  notP notP_run)

/-! ## Contours -/

mutual
theorem contour_eq_pieces : ∀ t : RTree, t.contour = t.pieces
  | .equality cs => by rw [RTree.contour, RTree.pieces, forest_contour_eq_pieces cs]
  | .crossing _ p inv c => by rw [RTree.contour, RTree.pieces, contour_eq_pieces c]
  | .readout _ _ p _ => rfl
  | .corner _ => rfl

theorem forest_contour_eq_pieces : ∀ cs : RForest, cs.contour = cs.pieces
  | .nil => rfl
  | .cons t rest => by rw [RForest.contour, RForest.pieces, contour_eq_pieces t, forest_contour_eq_pieces rest]
end

/-- The encoding of a hanging tree with its side. -/
abbrev hangBits : BitEncoding (Bool × RTree) := prodBitEncoding BB rtreeBits

section Parts

variable {J : Type} {eJ : BitEncoding J}

/-- The side of a hanging tree. -/
def hgSideP (x : Program J (Bool × RTree) eJ hangBits) : Program J Bool eJ BB := (projectFirst BB rtreeBits).comp x
/-- The tree of a hanging tree. -/
def hgTreeP (x : Program J (Bool × RTree) eJ hangBits) : Program J RTree eJ rtreeBits :=
  (projectSecond BB rtreeBits).comp x

@[simp] theorem hgSideP_run (x : Program J (Bool × RTree) eJ hangBits) (j : J) : (hgSideP x).run j = (x.run j).1 :=
  rfl
@[simp] theorem hgTreeP_run (x : Program J (Bool × RTree) eJ hangBits) (j : J) : (hgTreeP x).run j = (x.run j).2 :=
  rfl

/-- **The contour of the hanging trees of a stretch.** -/
def stretchContourP (fs : Program J (List (Bool × RTree)) eJ (listBitEncoding hangBits)) :
    Program J (List (ℕ × Bool)) eJ itemsBits :=
  flatMapWithProgram fs (piecesP.comp (hgTreeP (entProgram hangBits)))

@[simp] theorem stretchContourP_run (fs : Program J (List (Bool × RTree)) eJ (listBitEncoding hangBits)) (j : J) :
    (stretchContourP fs).run j = stretchContour (fs.run j) := by
  simp only [stretchContourP, flatMapWithProgram_run, Program.comp_run, Function.comp_apply, hgTreeP_run, entProgram_run,
    piecesP_run, stretchContour, contour_eq_pieces]

/-- **The contours of the trees of the left side.** -/
def leftContoursP (fs : Program J (List (Bool × RTree)) eJ (listBitEncoding hangBits)) :
    Program J (List (List (ℕ × Bool))) eJ (listBitEncoding itemsBits) :=
  mapWithProgram (filterWithProgram fs (notP (hgSideP (entProgram hangBits)))) (piecesP.comp (hgTreeP (entProgram hangBits)))

@[simp] theorem leftContoursP_run (fs : Program J (List (Bool × RTree)) eJ (listBitEncoding hangBits)) (j : J) :
    (leftContoursP fs).run j = leftContours (fs.run j) := by
  simp only [leftContoursP, mapWithProgram_run, filterWithProgram_run, notP_run, hgSideP_run, entProgram_run, Program.comp_run,
    Function.comp_apply, hgTreeP_run, piecesP_run, leftContours, contour_eq_pieces]

end Parts

/-! ## The graft at `P_x` -/

theorem RForest.ofListS_length : ∀ ts : List RTree, (RForest.ofListS ts).length = ts.length
  | [] => rfl
  | t :: ts => by simp [RForest.ofListS, RForest.length, RForest.ofListS_length ts]

theorem RForest.ofListS_code : ∀ ts : List RTree, (RForest.ofListS ts).code = (ts.map RTree.code).flatten
  | [] => rfl
  | t :: ts => by simp [RForest.ofListS, RForest.code, RForest.ofListS_code ts]

/-- The trees of the left side. -/
def xgLeftTrees (fs : List (Bool × RTree)) : List RTree := (fs.filter fun f => !f.1).map Prod.snd

/-- The tokens of the graft at `P_x`. -/
def xgCode (key : ℕ) (p : Option ℕ) (fs : List (Bool × RTree)) : List ℕ :=
  (match p with
    | some p => [1, key, p, 1]
    | none => []) ++ 0 :: (xgLeftTrees fs).length :: ((xgLeftTrees fs).map RTree.code).flatten

theorem xgR_code (key : ℕ) (p : Option ℕ) (fs : List (Bool × RTree)) : (xgR key p fs).code = xgCode key p fs := by
  rcases p with _ | p <;>
    simp [xgR, xgCode, RTree.code, RForest.ofListS_length, RForest.ofListS_code, xgLeftTrees]

/-! ## The graft at `Q_y` -/

/-- The number of trees of the left side among the first `i` hanging trees. -/
def ygCnt (fs : List (Bool × RTree)) (i : ℕ) : ℕ := ((fs.take i).filter fun f => !f.1).length

/-- The tokens of one entry of the graft at `Q_y`, with the keys and nodes left. -/
def ygPiece (f : Bool × RTree) (keys : List ℕ) (nodes : List (Option ℕ)) : List ℕ :=
  if f.1 then 0 :: 2 :: f.2.code
  else match nodes.headD none with
    | some p => [1, keys.headD 0, p, 1]
    | none => []

/-- **The tokens of the graft at `Q_y`**, entry by entry. -/
def ygCode (fs : List (Bool × RTree)) (keys : List ℕ) (nodes : List (Option ℕ)) : List ℕ :=
  (fs.mapIdx fun i f => ygPiece f (keys.drop (ygCnt fs i)) (nodes.drop (ygCnt fs i))).flatten ++ [0, 0]

theorem ygCnt_succ (f : Bool × RTree) (fs : List (Bool × RTree)) (i : ℕ) :
    ygCnt (f :: fs) (i + 1) = ygCnt fs i + (if f.1 then 0 else 1) := by
  cases h : f.1 <;> simp [ygCnt, List.filter_cons, h] <;> omega

theorem ygR_code : ∀ (fs : List (Bool × RTree)) (keys : List ℕ) (nodes : List (Option ℕ)),
    (ygR fs keys nodes).code = ygCode fs keys nodes
  | [], _, _ => by simp [ygR, ygCode, RTree.code, RForest.code, RForest.length]
  | f :: fs, keys, nodes => by
    have hcnt0 : ygCnt (f :: fs) 0 = 0 := by simp [ygCnt]
    unfold ygCode
    rw [List.mapIdx_cons, List.flatten_cons, hcnt0, List.drop_zero, List.drop_zero]
    by_cases h : f.1
    · have e : ∀ i, ygCnt (f :: fs) (i + 1) = ygCnt fs i := fun i => by rw [ygCnt_succ]; simp [h]
      have hp : ygPiece f keys nodes = 0 :: 2 :: f.2.code := by simp [ygPiece, h]
      simp only [ygR, h, if_true, RTree.code, RForest.code, RForest.length, List.append_nil]
      rw [hp, ygR_code fs keys nodes]
      simp only [ygCode, e, List.append_assoc, List.cons_append]
    · have e : ∀ i, ygCnt (f :: fs) (i + 1) = ygCnt fs i + 1 := fun i => by rw [ygCnt_succ]; simp [h]
      have ek : ∀ i, keys.drop (ygCnt fs i + 1) = keys.tail.drop (ygCnt fs i) := fun i => by
        rw [show ygCnt fs i + 1 = 1 + ygCnt fs i by omega, ← List.drop_drop, List.drop_one]
      have en : ∀ i, nodes.drop (ygCnt fs i + 1) = nodes.tail.drop (ygCnt fs i) := fun i => by
        rw [show ygCnt fs i + 1 = 1 + ygCnt fs i by omega, ← List.drop_drop, List.drop_one]
      have hf : f.1 = false := by simpa using h
      rcases hn : nodes.headD none with _ | p
      · have hp : ygPiece f keys nodes = [] := by unfold ygPiece; rw [if_neg (by simp [hf]), hn]
        simp only [ygR, hf, Bool.false_eq_true, if_false, hn]
        rw [hp, ygR_code fs keys.tail nodes.tail]
        simp only [ygCode, e, ek, en, List.nil_append]
      · have hp : ygPiece f keys nodes = [1, keys.headD 0, p, 1] := by unfold ygPiece; rw [if_neg (by simp [hf]), hn]
        simp only [ygR, hf, Bool.false_eq_true, if_false, hn, RTree.code]
        rw [hp, ygR_code fs keys.tail nodes.tail]
        simp only [ygCode, e, ek, en, List.append_assoc, List.cons_append, List.nil_append]
        rfl

section Graft

variable {J : Type} {eJ : BitEncoding J}

/-- The trees of the left side of hanging trees. -/
def xgLeftTreesP (fs : Program J (List (Bool × RTree)) eJ (listBitEncoding hangBits)) :
    Program J (List RTree) eJ (listBitEncoding rtreeBits) :=
  mapWithProgram (filterWithProgram fs (notP (hgSideP (entProgram hangBits)))) (hgTreeP (entProgram hangBits))

@[simp] theorem xgLeftTreesP_run (fs : Program J (List (Bool × RTree)) eJ (listBitEncoding hangBits)) (j : J) :
    (xgLeftTreesP fs).run j = xgLeftTrees (fs.run j) := by
  simp [xgLeftTreesP, xgLeftTrees]

/-- The tokens of the equality tensor of the trees of the left side. -/
def xgTailP (fs : Program J (List (Bool × RTree)) eJ (listBitEncoding hangBits)) : Program J (List ℕ) eJ LNB :=
  appP (numsP [natProgram 0, lengthProgram (xgLeftTreesP fs)]) (flatMapWithProgram (xgLeftTreesP fs) (rtreeCodeP (entProgram rtreeBits)))

@[simp] theorem xgTailP_run (fs : Program J (List (Bool × RTree)) eJ (listBitEncoding hangBits)) (j : J) :
    (xgTailP fs).run j = 0 :: (xgLeftTrees (fs.run j)).length :: ((xgLeftTrees (fs.run j)).map RTree.code).flatten := by
  simp [xgTailP, List.flatMap_def]

/-- **The tree of the graft at `P_x`.** -/
def xgRP (key : Program J ℕ eJ NB) (p : Program J (Option ℕ) eJ (optionBitEncoding NB))
    (fs : Program J (List (Bool × RTree)) eJ (listBitEncoding hangBits)) : Program J RTree eJ rtreeBits :=
  rtreeP (ifProgram ((optionIsSome NB).comp p)
      (appP (numsP [natProgram 1, key, (optionGetD NB 0).comp p, natProgram 1]) (xgTailP fs)) (xgTailP fs))
    (fun j => xgR (key.run j) (p.run j) (fs.run j)) fun j => by
      rw [xgR_code]
      simp only [ifProgram_run, Program.comp_run, Function.comp_apply, optionIsSome_run, appP_run, numsP_run, natProgram_run,
        xgTailP_run, optionGetD_run, List.map_cons, List.map_nil, xgCode]
      rcases p.run j with _ | q <;> simp

@[simp] theorem xgRP_run (key : Program J ℕ eJ NB) (p : Program J (Option ℕ) eJ (optionBitEncoding NB))
    (fs : Program J (List (Bool × RTree)) eJ (listBitEncoding hangBits)) (j : J) :
    (xgRP key p fs).run j = xgR (key.run j) (p.run j) (fs.run j) := rfl

/-- The input of the body over the entries of the graft at `Q_y`. -/
abbrev YgAt (J : Type) := (ℕ × (Bool × RTree)) × J

/-- The tokens of one entry of the graft at `Q_y`. -/
def ygPieceP (fs : Program J (List (Bool × RTree)) eJ (listBitEncoding hangBits)) (keys : Program J (List ℕ) eJ LNB)
    (nodes : Program J (List (Option ℕ)) eJ (listBitEncoding (optionBitEncoding NB))) :
    Program (YgAt J) (List ℕ) (prodBitEncoding (prodBitEncoding NB hangBits) eJ) LNB :=
  let e := prodBitEncoding (prodBitEncoding NB hangBits) eJ
  let i : Program (YgAt J) ℕ e NB := (projectFirst NB hangBits).comp (entProgram _)
  let f : Program (YgAt J) (Bool × RTree) e hangBits := (projectSecond NB hangBits).comp (entProgram _)
  let cnt : Program (YgAt J) ℕ e NB := lengthProgram (filterWithProgram (takeP i (inProgram fs)) (notP (hgSideP (entProgram hangBits))))
  let k : Program (YgAt J) ℕ e NB := getDP (natProgram 0) (dropP cnt (inProgram keys)) 0
  let nd : Program (YgAt J) (Option ℕ) e (optionBitEncoding NB) := getDP (natProgram 0) (dropP cnt (inProgram nodes)) none
  ifProgram (hgSideP f) (appP (numsP [natProgram 0, natProgram 2]) (rtreeCodeP (hgTreeP f)))
    (ifProgram ((optionIsSome NB).comp nd) (numsP [natProgram 1, k, (optionGetD NB 0).comp nd, natProgram 1]) (constant _ LNB []))

theorem ygOpt_piece (o : Option ℕ) (a : ℕ) :
    (if o.isSome = true then [1, a, o.getD 0, 1] else []) = (match o with
      | some p => [1, a, p, 1]
      | none => []) := by
  cases o <;> rfl

theorem ygPieceP_run (fs : Program J (List (Bool × RTree)) eJ (listBitEncoding hangBits))
    (keys : Program J (List ℕ) eJ LNB)
    (nodes : Program J (List (Option ℕ)) eJ (listBitEncoding (optionBitEncoding NB))) (i : ℕ) (f : Bool × RTree)
    (j : J) : (ygPieceP fs keys nodes).run ((i, f), j) =
      ygPiece f ((keys.run j).drop (ygCnt (fs.run j) i)) ((nodes.run j).drop (ygCnt (fs.run j) i)) := by
  simp only [ygPieceP, ifProgram_run, hgSideP_run, Program.comp_run, Function.comp_apply, projectSecond_run,
    projectFirst_run, entProgram_run, appP_run, numsP_run, natProgram_run, rtreeCodeP_run, hgTreeP_run, optionIsSome_run,
    getDP_run, dropP_run, lengthProgram_run, filterWithProgram_run, takeP_run, inProgram_run, notP_run, optionGetD_run, constant_run,
    List.map_cons, List.map_nil]
  unfold ygPiece ygCnt
  rw [strHeadD_eq_getD, strHeadD_eq_getD]
  cases f.1
  · simp only [Bool.false_eq_true, if_false]
    exact ygOpt_piece _ _
  · rfl

/-- **The tree of the graft at `Q_y`.** -/
def ygRP (fs : Program J (List (Bool × RTree)) eJ (listBitEncoding hangBits)) (keys : Program J (List ℕ) eJ LNB)
    (nodes : Program J (List (Option ℕ)) eJ (listBitEncoding (optionBitEncoding NB))) :
    Program J RTree eJ rtreeBits :=
  rtreeP (appP (flatMapWithProgram (enumProgram fs) (ygPieceP fs keys nodes)) (numsP [natProgram 0, natProgram 0]))
    (fun j => ygR (fs.run j) (keys.run j) (nodes.run j)) fun j => by
      rw [ygR_code]
      simp only [ygCode, appP_run, flatMapWithProgram_run, enumProgram_run, numsP_run, natProgram_run, List.map_cons, List.map_nil]
      rw [mapIdx_eq_map_enum' (fun i f => ygPiece f ((keys.run j).drop (ygCnt (fs.run j) i))
        ((nodes.run j).drop (ygCnt (fs.run j) i))), List.flatMap_def]
      congr 2
      apply List.map_congr_left
      rintro ⟨i, f⟩ _
      exact ygPieceP_run fs keys nodes i f j

@[simp] theorem ygRP_run (fs : Program J (List (Bool × RTree)) eJ (listBitEncoding hangBits))
    (keys : Program J (List ℕ) eJ LNB)
    (nodes : Program J (List (Option ℕ)) eJ (listBitEncoding (optionBitEncoding NB))) (j : J) :
    (ygRP fs keys nodes).run j = ygR (fs.run j) (keys.run j) (nodes.run j) := rfl

end Graft

end SymPlGH.Paper.Section14Record
