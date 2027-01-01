module

public import SymPlGH.Paper.Section14RecordProgramLeafParts

/-!
# The face across the shaded doubled leaf by machines (proof of Lemma 14.23)

Machines for the face `W` across the two edges of the leaf, read on a record (`shadedLeafOp`): the index of the face
holding a dart (`faceOf`), the face listed to end at a dart (`endAt`, a rotation of its darts and entries by the
position of the dart), the items of the stretches, the stored form of a content (`Record.slFormOf`), the forms of
the other contents, and the count of the items of the graft at `Q_y` read before the block ends
(`ygNearCount`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run lengthProgram lengthProgram_run mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram
  inProgram_run flatMapWithProgram flatMapWithProgram_run eqP eqP_run memP memP_run idxOfProgram idxOfProgram_run takeP takeP_run dropP dropP_run
  revProgram revProgram_run flattenProgram flattenProgram_run enumProgram enumProgram_run wordLensProgram wordLensProgram_run wordLens word_length)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run singleProgram singleProgram_run appP appP_run addP addP_run
  subP subP_run notP notP_run ltP ltP_run isNatProgram isNatProgram_run)

/-- The encoding of a face listed to end at a dart. -/
abbrev endBits : BitEncoding (List ℕ × List (List RItem) × ℕ × ℕ) :=
  prodBitEncoding LNB (prodBitEncoding (listBitEncoding (listBitEncoding ritemBits)) (prodBitEncoding NB NB))

section Parts

variable {J : Type} {eJ : BitEncoding J}

/-- The remainder of `n` by `m`. -/
def natModProgram (n m : Program J ℕ eJ NB) : Program J ℕ eJ NB :=
  (projectSecond NB NB).comp (naturalDivMod.comp (n.fanout m))

@[simp] theorem natModProgram_run (n m : Program J ℕ eJ NB) (j : J) : (natModProgram n m).run j = n.run j % m.run j := by
  simp [natModProgram]

/-- **A list rotated** by `n`. -/
def rotateListP {A : Type} {eA : BitEncoding A} (l : Program J (List A) eJ (listBitEncoding eA))
    (n : Program J ℕ eJ NB) : Program J (List A) eJ (listBitEncoding eA) :=
  appP (dropP (natModProgram n (lengthProgram l)) l) (takeP (natModProgram n (lengthProgram l)) l)

@[simp] theorem rotateListP_run {A : Type} {eA : BitEncoding A} (l : Program J (List A) eJ (listBitEncoding eA))
    (n : Program J ℕ eJ NB) (j : J) : (rotateListP l n).run j = (l.run j).rotate (n.run j) := by
  simp [rotateListP, List.rotate_eq_drop_append_take_mod]

/-- **The letters of a list of items**, read by the lengths of the words of a program (`sbItemsLen`). -/
def itemsLenP (ws : Program J WordProgram eJ programBits) (its : Program J (List RItem) eJ (listBitEncoding ritemBits)) :
    Program J ℕ eJ NB :=
  sumP (mapWithProgram its (getDP (itNodeP (entProgram ritemBits)) (inProgram (wordLensProgram.comp ws)) 0))

@[simp] theorem itemsLenP_run (ws : Program J WordProgram eJ programBits)
    (its : Program J (List RItem) eJ (listBitEncoding ritemBits)) (j : J) :
    (itemsLenP ws its).run j = sbItemsLen (ws.run j) (its.run j) := by
  simp [itemsLenP, sbItemsLen, word_length, wordLensProgram_run]

/-- The darts of a face. -/
def faceDartsP (f : Program J (List ℕ × List (List RItem) × ℕ) eJ faceBits) : Program J (List ℕ) eJ LNB :=
  (projectFirst LNB _).comp f
/-- The entries of a face. -/
def faceEntriesP (f : Program J (List ℕ × List (List RItem) × ℕ) eJ faceBits) :
    Program J (List (List RItem)) eJ (listBitEncoding (listBitEncoding ritemBits)) :=
  (projectFirst _ NB).comp ((projectSecond LNB _).comp f)
/-- The content of a face. -/
def faceContentP (f : Program J (List ℕ × List (List RItem) × ℕ) eJ faceBits) : Program J ℕ eJ NB :=
  (projectSecond _ NB).comp ((projectSecond LNB _).comp f)

@[simp] theorem faceDartsP_run (f : Program J (List ℕ × List (List RItem) × ℕ) eJ faceBits) (j : J) :
    (faceDartsP f).run j = (f.run j).1 := rfl
@[simp] theorem faceEntriesP_run (f : Program J (List ℕ × List (List RItem) × ℕ) eJ faceBits) (j : J) :
    (faceEntriesP f).run j = (f.run j).2.1 := rfl
@[simp] theorem faceContentP_run (f : Program J (List ℕ × List (List RItem) × ℕ) eJ faceBits) (j : J) :
    (faceContentP f).run j = (f.run j).2.2 := rfl

/-- **A face listed to end at a dart** (`endAt`). -/
def endAtP (ws : Program J WordProgram eJ programBits) (f : Program J (List ℕ × List (List RItem) × ℕ) eJ faceBits)
    (i : Program J ℕ eJ NB) : Program J (List ℕ × List (List RItem) × ℕ × ℕ) eJ endBits :=
  let n := addP (idxOfProgram i (faceDartsP f)) (natProgram 1)
  (rotateListP (faceDartsP f) n).fanout ((rotateListP (faceEntriesP f) n).fanout ((faceContentP f).fanout
    (itemsLenP ws (flattenProgram (revProgram (dropP n (faceEntriesP f)))))))

@[simp] theorem endAtP_run (ws : Program J WordProgram eJ programBits)
    (f : Program J (List ℕ × List (List RItem) × ℕ) eJ faceBits) (i : Program J ℕ eJ NB) (j : J) :
    (endAtP ws f i).run j = endAt (ws.run j) (f.run j) (i.run j) := by
  simp [endAtP, endAt]

end Parts

/-! ## The face, the stretches and the forms -/

section Leaf

variable {I : Type} {eI : BitEncoding I} (r : Program I Record eI recordData)

/-- **The index of the first face holding a dart** (`faceOf`). -/
def faceOfP (x : Program I ℕ eI NB) : Program I ℕ eI NB :=
  idxOfProgram (natProgram 1) (mapWithProgram (facesP r) (ifProgram (memP (inProgram x) (faceDartsP (entProgram faceBits))) (natProgram 1) (natProgram 0)))

theorem faceOfP_run (x : Program I ℕ eI NB) (i : I) : (faceOfP r x).run i = faceOf (r.run i) (x.run i) := by
  rw [faceOf, findIdx_eq_idxOf_ones]
  simp only [faceOfP, idxOfProgram_run, natProgram_run, mapWithProgram_run, ifProgram_run, memP_run, inProgram_run, faceDartsP_run, entProgram_run,
    facesP_run]
  all_goals first
    | rfl
    | (congr 1; apply List.map_congr_left; intro a _; split_ifs <;> simp_all)

/-- The face of an index. -/
def leafFaceAtP (k : Program I ℕ eI NB) : Program I (List ℕ × List (List RItem) × ℕ) eI faceBits :=
  getDP k (facesP r) ([], [], 0)

@[simp] theorem leafFaceAtP_run (k : Program I ℕ eI NB) (i : I) :
    (leafFaceAtP r k).run i = (r.run i).faces.getD (k.run i) ([], [], 0) := by simp [leafFaceAtP]

/-- **The items of the stretch on the edge of a dart.** -/
def leafStretchItemsP (x : Program I ℕ eI NB) : Program I (List RItem) eI (listBitEncoding ritemBits) :=
  flatMapWithProgram (stretchOfP r x) (ritemsP.comp (hgTreeP (entProgram hangBits)))

@[simp] theorem leafStretchItemsP_run (x : Program I ℕ eI NB) (i : I) :
    (leafStretchItemsP r x).run i = stretchItemsOf (((r.run i).stretches.lookup (x.run i)).getD []) := by
  simp [leafStretchItemsP, stretchItemsOf, Record.stretchOf, ritemsP_run]

/-- **The stored form of a node** (`Record.slFormOf`). -/
def slFormOfP (n : Program I ℕ eI NB) : Program I BVForm eI bvformBits :=
  let hits := flatMapWithProgram (formsP r) (ifProgram (eqP (fNodeP (entProgram bvformBits)) (inProgram n)) (singleProgram (entProgram bvformBits))
    (constant _ (listBitEncoding bvformBits) []))
  ifProgram (isNatProgram (lengthProgram hits) 0) (bvformP n (constant _ optNB none) (constant _ optNB none) n)
    (getDP (natProgram 0) hits ⟨0, none, none, 0⟩)

theorem slFormOfP_run (n : Program I ℕ eI NB) (i : I) : (slFormOfP r n).run i = (r.run i).slFormOf (n.run i) := by
  have hf : (flatMapWithProgram (formsP r) (ifProgram (eqP (fNodeP (entProgram bvformBits)) (inProgram n)) (singleProgram (entProgram bvformBits))
      (constant _ (listBitEncoding bvformBits) []))).run i =
      (r.run i).forms.filter fun h => decide (h.node = n.run i) := by
    simp only [flatMapWithProgram_run, ifProgram_run, eqP_run, fNodeP_run, entProgram_run, inProgram_run, singleProgram_run, constant_run,
      formsP_run]
    exact M2Close.flatMap_ite_eq_filter_gen _ _
  rw [Record.slFormOf, M2Close.find?_eq_filter_head, ← hf]
  simp only [slFormOfP, ifProgram_run, isNatProgram_run, lengthProgram_run, bvformP_run, constant_run, getDP_run, natProgram_run,
    decide_eq_true_eq]
  split_ifs with h
  · rfl
  · rw [List.getD_eq_getElem _ _ (Nat.pos_of_ne_zero h), List.getD_eq_getElem _ _ (Nat.pos_of_ne_zero h)]

/-- **The forms of the contents other than the node `n`.** -/
def formsOtherP (n : Program I ℕ eI NB) : Program I (List BVForm) eI (listBitEncoding bvformBits) :=
  filterWithProgram (formsP r) (notP (eqP (fNodeP (entProgram bvformBits)) (inProgram n)))

@[simp] theorem formsOtherP_run (n : Program I ℕ eI NB) (i : I) :
    (formsOtherP r n).run i = (r.run i).forms.filter fun h => decide (h.node ≠ n.run i) := by
  simp only [formsOtherP, filterWithProgram_run, notP_run, eqP_run, fNodeP_run, entProgram_run, inProgram_run, formsP_run]
  apply List.filter_congr
  intro x _
  by_cases h : x.node = n.run i <;> simp [h]

end Leaf

/-! ## The items of the graft at `Q_y` before the block ends -/

/-- The count of the items of an entry, with the nodes left. -/
def ygNearPiece (f : Bool × RTree) (nodes : List (Option ℕ)) : ℕ :=
  if f.1 then f.2.contour.length else (match nodes.headD none with
    | some _ => 1
    | none => 0)

theorem ygNearCount_eq : ∀ (fs : List (Bool × RTree)) (nodes : List (Option ℕ)),
    ygNearCount fs nodes = (fs.mapIdx fun i f => ygNearPiece f (nodes.drop (ygCnt fs i))).sum
  | [], _ => rfl
  | f :: fs, nodes => by
    rw [ygNearCount, List.mapIdx_cons, List.sum_cons]
    have hcnt0 : ygCnt (f :: fs) 0 = 0 := by simp [ygCnt]
    rw [hcnt0, List.drop_zero]
    by_cases h : f.1
    · have e : ∀ i, ygCnt (f :: fs) (i + 1) = ygCnt fs i := fun i => by rw [ygCnt_succ]; simp [h]
      simp only [h, if_true, ygNearPiece, e]
      rw [ygNearCount_eq fs nodes]
      rfl
    · have e : ∀ i, ygCnt (f :: fs) (i + 1) = ygCnt fs i + 1 := fun i => by rw [ygCnt_succ]; simp [h]
      have en : ∀ i, nodes.drop (ygCnt fs i + 1) = nodes.tail.drop (ygCnt fs i) := fun i => by
        rw [show ygCnt fs i + 1 = 1 + ygCnt fs i by omega, ← List.drop_drop, List.drop_one]
      have hf : f.1 = false := by simpa using h
      simp only [hf, Bool.false_eq_true, if_false, ygNearPiece, e, en]
      rw [ygNearCount_eq fs nodes.tail]
      rfl

section Near

variable {J : Type} {eJ : BitEncoding J}

theorem ygNearOpt (o : Option ℕ) : (if o.isSome = true then 1 else 0) = (match o with
    | some _ => 1
    | none => 0) := by
  cases o <;> rfl

/-- **The count of the items of the graft at `Q_y` read before the block ends.** -/
def ygNearCountP (fs : Program J (List (Bool × RTree)) eJ (listBitEncoding hangBits))
    (nodes : Program J (List (Option ℕ)) eJ (listBitEncoding (optionBitEncoding NB))) : Program J ℕ eJ NB :=
  let e := prodBitEncoding (prodBitEncoding NB hangBits) eJ
  let i : Program (YgAt J) ℕ e NB := (projectFirst NB hangBits).comp (entProgram _)
  let f : Program (YgAt J) (Bool × RTree) e hangBits := (projectSecond NB hangBits).comp (entProgram _)
  let cnt : Program (YgAt J) ℕ e NB := lengthProgram (filterWithProgram (takeP i (inProgram fs)) (notP (hgSideP (entProgram hangBits))))
  let nd : Program (YgAt J) (Option ℕ) e (optionBitEncoding NB) := getDP (natProgram 0) (dropP cnt (inProgram nodes)) none
  sumP (mapWithProgram (enumProgram fs) (ifProgram (hgSideP f) (lengthProgram (piecesP.comp (hgTreeP f)))
    (ifProgram ((optionIsSome NB).comp nd) (natProgram 1) (natProgram 0))))

theorem ygNearCountP_run (fs : Program J (List (Bool × RTree)) eJ (listBitEncoding hangBits))
    (nodes : Program J (List (Option ℕ)) eJ (listBitEncoding (optionBitEncoding NB))) (j : J) :
    (ygNearCountP fs nodes).run j = ygNearCount (fs.run j) (nodes.run j) := by
  rw [ygNearCount_eq, mapIdx_eq_map_enum' (fun i f => ygNearPiece f ((nodes.run j).drop (ygCnt (fs.run j) i)))]
  simp only [ygNearCountP, sumP_run, mapWithProgram_run, enumProgram_run]
  congr 1
  apply List.map_congr_left
  rintro ⟨i, f⟩ _
  simp only [ifProgram_run, hgSideP_run, Program.comp_run, Function.comp_apply, projectSecond_run, projectFirst_run,
    entProgram_run, lengthProgram_run, piecesP_run, hgTreeP_run, optionIsSome_run, getDP_run, dropP_run, filterWithProgram_run,
    takeP_run, inProgram_run, notP_run, natProgram_run, ygNearPiece, ygCnt, ← contour_eq_pieces]
  rw [strHeadD_eq_getD]
  cases f.1
  · simp only [Bool.false_eq_true, if_false]
    exact ygNearOpt _
  · rfl

end Near

end SymPlGH.Paper.Section14Record
