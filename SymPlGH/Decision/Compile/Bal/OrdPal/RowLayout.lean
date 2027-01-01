module

public import SymPlGH.Decision.Compile.Bal.OrdPal.RowTable
public import SymPlGH.Decision.Compile.Bal.ColEval
public import SymPlGH.Decision.Compile.Bal.Graded.BrBase
public import SymPlGH.Decision.Compile.Bal.ColsCert

/-!
# The layout of the ordinary branch in row form

Section 43 (a list of words `T_a` and one arbitrary column `r_a` per entry; the rows on the replica with the
sole self-dual carrier `A`, encoding `A` identically and `X` isometrically in
`A A`) and Theorem 45.2, completeness direction.

The realized layer of a literal table (`OrdRealTable`) at a realization with listed generators `Gs` gives the code of
the carrier `A`, its encoding `j_A`, the decoding `ℓ` of the tested word `A A`, and, among the generators, an image of
the coefficient of every row, of the cup of `A` and of `J J^†`, each intertwining the encodings of its words with its
literal matrix (Rows (I)); `ℓ` is a left inverse of the encoding of `A A` (Rows (T)).

From the slot indices after a skeleton (`OrdIdx`), `ordLayout` is the layout of the certificate. It is typed
(`ordTyped_ordLayout`), and it passes the validity test of the branch when its basis, block and size checks pass and
its rows, encoding identities and identities of the decoding are listed (`rowsValidAt_ordLayout`). The appended slots
(`ordTail`) are the basis columns, `η̂`, `j_A`, the leaves, the coefficients, the decoding group and the groups of the
decoded inputs, at the indices of `OrdIdx` (`slotsAt_ordTail_basis` … `slotsAt_ordTail_col`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OrdPal

variable (pf : PeriodFn)

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Pair
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Compile SymPlGH.Decision.Run SymPlGH.Decision.RealTest
open RowsTok

universe u v

/-! ### Codes of the words of the carrier -/

/-- The encoded codes of a sign list are copies of one code. -/
theorem encCodes_eq_replicate (a : ℕ) : ∀ ss : List Bool,
    encCodes a ss = List.replicate (encCodes 0 ss).length a
  | [] => rfl
  | false :: ss => by
    have ih := encCodes_eq_replicate a ss
    show [a] ++ encCodes a ss = List.replicate ([0] ++ encCodes 0 ss).length a
    rw [ih]
    simp [List.replicate_succ]
  | true :: ss => by
    have ih := encCodes_eq_replicate a ss
    show [a, a] ++ encCodes a ss = List.replicate ([0, 0] ++ encCodes 0 ss).length a
    rw [ih]
    simp [List.replicate_succ]

/-- The codes of the word of a row: its letters are all `A`. -/
abbrev rowCodes (a : ℕ) (len : ℕ → ℕ) (r : ORow) : List ℕ := List.replicate (rowLen len r) a

section Corner

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} (G : BimFunctor d F)
  {κ : Type} [Fintype κ] (R : κ → C) (D : Bool → C) (z : C)

/-- The flat codes of the source word of the listed generator `b`. -/
def gSrc (Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y)) (b : ℕ) : List ℕ :=
  gcodes (bimE G R D z) (Gs.getD b ⟨.empty, .empty, 0⟩).1

/-- The flat codes of the target word of the listed generator `b`. -/
def gTgt (Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y)) (b : ℕ) : List ℕ :=
  gcodes (bimE G R D z) (Gs.getD b ⟨.empty, .empty, 0⟩).2.1

end Corner

section Read

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} (G : BimFunctor d F)
  {κ : Type} [Fintype κ] (R : κ → C) (D : Bool → C) {z : C} (hz : 𝟙 z = 0)

/-- The reading of the listed generator `b`. -/
def gRead (Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y)) (b : ℕ) : FM :=
  bimRead G hz (Gs.getD b ⟨.empty, .empty, 0⟩).2.2

end Read

section Corner

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} (G : BimFunctor d F)
  {κ : Type} [Fintype κ] (R : κ → C) (D : Bool → C)

/-- **The realized layer of an ordinary table** at a realization with the listed generators `Gs` (Section 43):
the code of the carrier `A` and its encoding `j_A`, the decoding `ℓ` of the tested word `A A`, and,
among the generators, an image for the coefficient of every row, for the cup of `A` and for `J J^†`, between the
words of their literal matrices (the empty word written `[]` or `[0]`), each
intertwining the encodings with its literal matrix, and `ℓ` is a left inverse of the encoding of `A A`. -/
structure OrdRealTableAt {z : C} (hz : 𝟙 z = 0) {c : SheetCode} {L : List ℝ} (T : OrdLitTableAt pf c L)
    (Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y)) where
  codeA : ℕ
  jA : FM
  dec : FM
  img : ORow → ℕ
  cupG : ℕ
  pG : ℕ
  codeA_pos : 0 < codeA
  codeA_le : codeA ≤ (bimDims G R D z).length
  jA_boxed : Boxed (fsz G R D hz [codeA]) (qOfAt pf c) jA
  img_lt : ∀ r ∈ oRowsAt pf c T.nl, img r < Gs.length
  img_src : ∀ r ∈ oRowsAt pf c T.nl, olc (gSrc G R D z Gs (img r)) = olc (List.replicate (T.len (T.leaf r)) codeA)
  img_tgt : ∀ r ∈ oRowsAt pf c T.nl, olc (gTgt G R D z Gs (img r)) = olc (rowCodes codeA T.len r)
  cup_lt : cupG < Gs.length
  cup_src : olc (gSrc G R D z Gs cupG) = olc []
  cup_tgt : olc (gTgt G R D z Gs cupG) = olc [codeA, codeA]
  p_lt : pG < Gs.length
  p_src : olc (gSrc G R D z Gs pG) = olc [codeA, codeA]
  p_tgt : olc (gTgt G R D z Gs pG) = olc [codeA, codeA]
  intw : ∀ r ∈ oRowsAt pf c T.nl,
    fmul (fsz G R D hz (olc (rowCodes codeA T.len r))) (fsz G R D hz (olc (List.replicate (T.len (T.leaf r)) codeA)))
        (qOfAt pf c ^ T.len (T.leaf r)) (gRead G R D hz Gs (img r))
        (encV G R D hz (fun _ => jA) (fun _ => qOfAt pf c) (List.replicate (T.len (T.leaf r)) codeA)) =
      fmul (fsz G R D hz (olc (rowCodes codeA T.len r))) (qOfAt pf c ^ rowLen T.len r) (qOfAt pf c ^ T.len (T.leaf r))
        (encV G R D hz (fun _ => jA) (fun _ => qOfAt pf c) (rowCodes codeA T.len r)) (T.coef r)
  intw' : ∀ r ∈ oRowsAt pf c T.nl,
    fmul (fsz G R D hz (olc (List.replicate (T.len (T.leaf r)) codeA))) (fsz G R D hz (olc (rowCodes codeA T.len r)))
        (qOfAt pf c ^ rowLen T.len r)
        (fadj (fsz G R D hz (olc (rowCodes codeA T.len r)))
          (fsz G R D hz (olc (List.replicate (T.len (T.leaf r)) codeA)))
          (gRead G R D hz Gs (img r)))
        (encV G R D hz (fun _ => jA) (fun _ => qOfAt pf c) (rowCodes codeA T.len r)) =
      fmul (fsz G R D hz (olc (List.replicate (T.len (T.leaf r)) codeA))) (qOfAt pf c ^ T.len (T.leaf r))
        (qOfAt pf c ^ rowLen T.len r)
        (encV G R D hz (fun _ => jA) (fun _ => qOfAt pf c) (List.replicate (T.len (T.leaf r)) codeA))
        (fadj (qOfAt pf c ^ rowLen T.len r) (qOfAt pf c ^ T.len (T.leaf r)) (T.coef r))
  cup_intw : fmul (fsz G R D hz [codeA, codeA]) (fsz G R D hz [0]) 1 (gRead G R D hz Gs cupG)
      (encV G R D hz (fun _ => jA) (fun _ => qOfAt pf c) []) =
    fmul (fsz G R D hz [codeA, codeA]) (qOfAt pf c * qOfAt pf c) 1 (encV G R D hz (fun _ => jA) (fun _ => qOfAt pf c) [codeA, codeA])
      (palValAt pf c L 12)
  cup_intw' : fmul (fsz G R D hz [0]) (fsz G R D hz [codeA, codeA]) (qOfAt pf c * qOfAt pf c)
      (fadj (fsz G R D hz [codeA, codeA]) (fsz G R D hz [0]) (gRead G R D hz Gs cupG))
      (encV G R D hz (fun _ => jA) (fun _ => qOfAt pf c) [codeA, codeA]) =
    fmul (fsz G R D hz [0]) 1 (qOfAt pf c * qOfAt pf c) (encV G R D hz (fun _ => jA) (fun _ => qOfAt pf c) [])
      (fadj (qOfAt pf c * qOfAt pf c) 1 (palValAt pf c L 12))
  p_intw : fmul (fsz G R D hz [codeA, codeA]) (fsz G R D hz [codeA, codeA]) (qOfAt pf c * qOfAt pf c) (gRead G R D hz Gs pG)
      (encV G R D hz (fun _ => jA) (fun _ => qOfAt pf c) [codeA, codeA]) =
    fmul (fsz G R D hz [codeA, codeA]) (qOfAt pf c * qOfAt pf c) (qOfAt pf c * qOfAt pf c)
      (encV G R D hz (fun _ => jA) (fun _ => qOfAt pf c) [codeA, codeA])
      (fmul (qOfAt pf c * qOfAt pf c) (qOfAt pf c) (qOfAt pf c * qOfAt pf c) T.J (fadj (qOfAt pf c * qOfAt pf c) (qOfAt pf c) T.J))
  p_intw' : fmul (fsz G R D hz [codeA, codeA]) (fsz G R D hz [codeA, codeA]) (qOfAt pf c * qOfAt pf c)
      (fadj (fsz G R D hz [codeA, codeA]) (fsz G R D hz [codeA, codeA]) (gRead G R D hz Gs pG))
      (encV G R D hz (fun _ => jA) (fun _ => qOfAt pf c) [codeA, codeA]) =
    fmul (fsz G R D hz [codeA, codeA]) (qOfAt pf c * qOfAt pf c) (qOfAt pf c * qOfAt pf c)
      (encV G R D hz (fun _ => jA) (fun _ => qOfAt pf c) [codeA, codeA])
      (fadj (qOfAt pf c * qOfAt pf c) (qOfAt pf c * qOfAt pf c)
        (fmul (qOfAt pf c * qOfAt pf c) (qOfAt pf c) (qOfAt pf c * qOfAt pf c) T.J (fadj (qOfAt pf c * qOfAt pf c) (qOfAt pf c) T.J)))
  dec_inv : fmul (qOfAt pf c * qOfAt pf c) (fsz G R D hz [codeA, codeA]) (qOfAt pf c * qOfAt pf c) dec
    (encV G R D hz (fun _ => jA) (fun _ => qOfAt pf c) [codeA, codeA]) = fid (qOfAt pf c * qOfAt pf c)

/-- `OrdRealTableAt` at the period of the procedure. -/
abbrev OrdRealTable := @OrdRealTableAt codePeriod

end Corner

/-! ### The layout -/

/-- **The slot indices of an ordinary layout** after a skeleton of `N` slots with a reference of dimension `k`:
the basis columns, `η̂`, the encoding `j_A`, the leaves, the coefficients of the rows, the decoding `ℓ` with the
`nbD` blocks of the tested word, and the decoded inputs `r_a` with the `nb a` blocks of the word of each leaf. -/
structure OrdIdx where
  N : ℕ
  k : ℕ
  nl : ℕ
  nr : ℕ
  nbD : ℕ
  nb : ℕ → ℕ

namespace OrdIdx

variable (I : OrdIdx)

/-- The position `N + k` of `η` in the row layout. -/
def eta : ℕ := I.N + I.k
/-- The position `N + k + 1` in the row layout. -/
def jA : ℕ := I.N + I.k + 1
/-- The position of the `a`-th leaf in the row layout. -/
def leaf (a : ℕ) : ℕ := I.N + I.k + 2 + a
/-- The position of the `i`-th coefficient in the row layout. -/
def coef (i : ℕ) : ℕ := I.N + I.k + 2 + I.nl + i
/-- The position after the leaves and coefficients in the row layout. -/
def dec : ℕ := I.N + I.k + 2 + I.nl + I.nr
/-- The start of the decoded input of the leaf `a`: after the decoding group and the groups of the earlier
leaves. -/
def rIn (a : ℕ) : ℕ := I.dec + (1 + I.nbD) + ((List.range a).map fun b => 1 + I.nb b).sum

end OrdIdx

/-- **The layout of an ordinary certificate** from the slot indices, the literal table, the code of `A` and the
slots of the images of the coefficients, of the cup of `A` and of `J J^†`. -/
def ordLayoutAt (c : SheetCode) {L : List ℝ} (I : OrdIdx) (T : OrdLitTableAt pf c L) (a : ℕ) (gImg : ORow → ℕ)
    (gCup gP : ℕ) : RowsLayout :=
  ((I.eta, I.dec, [(12, qOfAt pf c, qOfAt pf c)], ((List.range I.k).map (I.N + ·), [(a, I.jA)])),
    (List.range T.nl).map (fun b => (I.leaf b, I.rIn b, List.replicate (T.len b) a)),
    [a, a],
    (List.range (oRowsAt pf c T.nl).length).map I.coef,
    ((oRowsAt pf c T.nl).zipIdx.map fun p => (gImg p.1, I.coef p.2, List.replicate (T.len (T.leaf p.1)) a,
        rowCodes a T.len p.1)) ++
      [(gCup, 12, [], [a, a]), (gP, pSlotAt pf c, [a, a], [a, a])],
    (oRowsAt pf c T.nl).zipIdx.map fun p => (rowLhsAt pf c I.leaf p.1, [(I.coef p.2, I.leaf (T.leaf p.1))]))

/-- `ordLayoutAt` at the period of the procedure. -/
abbrev ordLayout := @ordLayoutAt codePeriod

namespace OrdIdx

variable (I : OrdIdx)

/-- Different leaves have different slot indices. -/
theorem leaf_inj {a b : ℕ} (h : I.leaf a = I.leaf b) : a = b := by
  unfold leaf at h; omega

end OrdIdx

section Layout

variable {c : SheetCode} {L : List ℝ} (I : OrdIdx) (T : OrdLitTableAt pf c L) (a : ℕ) (gImg : ORow → ℕ)
  (gCup gP : ℕ)

local notation "lay" => ordLayoutAt pf c I T a gImg gCup gP

/-- The carrier code of the ordinary layout is `a`. -/
theorem codeA_ordLayoutAt : codeA lay = a := rfl
/-- The cup of the ordinary layout is palette slot twelve of size `q × q`. -/
theorem cupA_ordLayoutAt : cupA lay = (12, qOfAt pf c, qOfAt pf c) := rfl

/-- The leaf slots of the ordinary layout are the leaf indices. -/
theorem leafSlots_ordLayoutAt : (lay).leafSlots = (List.range T.nl).map I.leaf := by
  simp [RowsLayout.leafSlots, ordLayoutAt, List.map_map, Function.comp_def]

/-- The leaf entry of a leaf index is its index, column slot and carrier word. -/
theorem leafOf_ordLayoutAt {b : ℕ} (hb : b < T.nl) :
    leafOf lay (I.leaf b) = (I.leaf b, I.rIn b, List.replicate (T.len b) a) := by
  unfold leafOf
  have hidx : ((List.range T.nl).map (fun b => (I.leaf b, I.rIn b, List.replicate (T.len b) a))).findIdx
      (fun y => decide (y.1 = I.leaf b)) = b := by
    rw [List.findIdx_eq (by simp [hb])]
    refine ⟨by simp, fun j hj => ?_⟩
    have hj' : j < T.nl := lt_trans hj hb
    simp only [List.getElem_map, List.getElem_range, decide_eq_false_iff_not]
    intro h
    exact absurd (I.leaf_inj h) (Nat.ne_of_lt hj)
  show ((List.range T.nl).map (fun b => (I.leaf b, I.rIn b, List.replicate (T.len b) a))).getD
    (((List.range T.nl).map (fun b => (I.leaf b, I.rIn b, List.replicate (T.len b) a))).findIdx
      (fun y => decide (y.1 = I.leaf b))) (0, 0, []) = _
  rw [hidx, List.getD_eq_getElem _ _ (by simp [hb])]
  simp

/-- The left side of the crossing cap row has thirty tokens. -/
theorem length_rowLhs_capXAt (us : ℕ → ℕ) : (rowLhsAt pf c us ORow.capX).length = 30 := by
  simp [rowLhsAt, capXLhsAt, nestTok]

/-- The left side of every other row does not have thirty tokens. -/
theorem length_rowLhs_ne_capXAt (us : ℕ → ℕ) {r : ORow} (hr : r ≠ ORow.capX) : (rowLhsAt pf c us r).length ≠ 30 := by
  cases r <;> simp [rowLhsAt, joinLhs, bendLhs] at hr ⊢

/-- Different rows have different left sides. -/
theorem rowLhs_injAt {r r' : ORow} (h : rowLhsAt pf c I.leaf r = rowLhsAt pf c I.leaf r') : r = r' := by
  by_cases hX : r = ORow.capX ∨ r' = ORow.capX
  · have hl := congrArg List.length h
    rcases hX with rfl | rfl
    · by_contra hne
      exact length_rowLhs_ne_capXAt pf I.leaf (Ne.symm hne) (hl.symm.trans (length_rowLhs_capXAt pf I.leaf))
    · by_contra hne
      exact length_rowLhs_ne_capXAt pf I.leaf hne (hl.trans (length_rowLhs_capXAt pf I.leaf))
  · obtain ⟨hr, hr'⟩ := not_or.1 hX
    cases r <;> cases r' <;> simp only [rowLhsAt, joinLhs, bendLhs, List.cons.injEq, Prod.mk.injEq,
      and_true, true_and, and_false, false_and, one_ne_zero, zero_ne_one,
      List.cons_ne_nil, List.nil_eq, and_self, not_true_eq_false] at h hr hr' ⊢
    all_goals first
      | rw [I.leaf_inj h.1, I.leaf_inj h.2]
      | rw [I.leaf_inj h]
      | (unfold encSlotAt at h; congr 1; omega)

/-- Every listed row has an index. -/
theorem exists_zipIdx_oRowsAt {r : ORow} (hr : r ∈ oRowsAt pf c T.nl) : ∃ i, (r, i) ∈ (oRowsAt pf c T.nl).zipIdx := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hr
  exact ⟨i, List.mem_zipIdx_iff_getElem?.2 hi⟩

/-- Every indexed row is listed in the ordinary layout with its coefficient and leaf. -/
theorem mem_rows_ordLayoutAt {r : ORow} {i : ℕ} (h : (r, i) ∈ (oRowsAt pf c T.nl).zipIdx) :
    (rowLhsAt pf c I.leaf r, [(I.coef i, I.leaf (T.leaf r))]) ∈ (lay).2.2.2.2.2 :=
  List.mem_map.2 ⟨(r, i), h, rfl⟩

/-- Every indexed row has a listed image in the ordinary layout. -/
theorem mem_imgs_ordLayoutAt {r : ORow} {i : ℕ} (h : (r, i) ∈ (oRowsAt pf c T.nl).zipIdx) :
    (gImg r, I.coef i, List.replicate (T.len (T.leaf r)) a, rowCodes a T.len r) ∈ (lay).2.2.2.2.1 :=
  List.mem_append_left _ (List.mem_map.2 ⟨(r, i), h, rfl⟩)

/-- A row paired with its index in `zipIdx` is a row of the layout. -/
theorem mem_oRows_of_zipIdxAt {r : ORow} {i : ℕ} (h : (r, i) ∈ (oRowsAt pf c T.nl).zipIdx) : r ∈ oRowsAt pf c T.nl :=
  List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 h)

/-- Every listed row is found in the ordinary layout. -/
theorem hasRow_ordLayoutAt {r : ORow} (hr : r ∈ oRowsAt pf c T.nl) : hasRow lay (rowLhsAt pf c I.leaf r) = true := by
  obtain ⟨i, hi⟩ := exists_zipIdx_oRowsAt pf T hr
  simp only [hasRow, List.any_eq_true, decide_eq_true_eq]
  exact ⟨_, mem_rows_ordLayoutAt pf I T a gImg gCup gP hi, rfl⟩

/-- **The rows of an ordinary layout are typed**: the only row with the left side of `r` is `r`, and its term
uses the image of its coefficient from the word of its leaf to the word of `r`. -/
theorem rowsTyped_ordLayoutAt {r : ORow} (hr : r ∈ oRowsAt pf c T.nl) :
    rowsTyped lay (rowLhsAt pf c I.leaf r) (rowCodes a T.len r) = true := by
  simp only [rowsTyped, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
  intro e he
  obtain ⟨⟨r', i'⟩, hri, rfl⟩ := List.mem_map.1 he
  by_cases hl : rowLhsAt pf c I.leaf r' = rowLhsAt pf c I.leaf r
  · right
    obtain rfl := rowLhs_injAt pf I hl
    intro t ht
    simp only [List.mem_singleton] at ht
    subst ht
    have hlt := T.leaf_lt r' hr
    simp only [typedTerm, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨(I.leaf (T.leaf r'), I.rIn (T.leaf r'), List.replicate (T.len (T.leaf r')) a),
      List.mem_map.2 ⟨T.leaf r', List.mem_range.2 hlt, rfl⟩, rfl, _,
      mem_imgs_ordLayoutAt pf I T a gImg gCup gP hri, ⟨rfl, rfl⟩, rfl⟩
  · left
    exact hl

/-- The empty row is listed. -/
theorem empty_mem_oRowsAt (c : SheetCode) (nl : ℕ) : ORow.empty ∈ oRowsAt pf c nl := List.mem_cons_self

/-- The join of every two leaves is listed. -/
theorem join_mem_oRowsAt (c : SheetCode) {nl b d : ℕ} (hb : b < nl) (hd : d < nl) : ORow.join b d ∈ oRowsAt pf c nl :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _
    (List.mem_flatMap.2 ⟨b, List.mem_range.2 hb, List.mem_map.2 ⟨d, List.mem_range.2 hd, rfl⟩⟩))))

/-- The bend of every leaf is listed. -/
theorem bend_mem_oRowsAt (c : SheetCode) {nl d : ℕ} (hd : d < nl) : ORow.bend d ∈ oRowsAt pf c nl :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
    (List.mem_map.2 ⟨d, List.mem_range.2 hd, rfl⟩)))

/-- Every palette row is listed. -/
theorem pal_mem_oRowsAt (c : SheetCode) (nl : ℕ) {k : ℕ} (hk : k < npAt pf c) : ORow.pal k ∈ oRowsAt pf c nl :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩))

/-- **An ordinary layout is typed** (`ordTyped`): the carrier `A` is a letter of the shape, the tested word is
`A A`, the leaves are words of `A` with distinct slots, the images are listed generators between their words, the
cup of `A` is the only cup, with the literal size of a sort, `A`'s cup and `J J^†` have images, and every required
row is listed with typed terms, the row of the self-pairing of `X` on `A A A A`. -/
theorem ordTyped_ordLayoutAt {s : Shape} (ha : 0 < a) (haL : a ≤ s.dims.length)
    (hcat : ∀ g ∈ (lay).2.2.2.2.1, ∃ e ∈ s.catGens, e.2.2 = g.1 ∧ olc e.1 = olc g.2.2.1 ∧
      olc e.2.1 = olc g.2.2.2) :
    ordTypedAt pf c s lay = true := by
  have h4 : (lay).2.1.all (fun y => y.2.2.all (fun d => decide (d = a)) &&
      decide (leafOf lay y.1 = y)) = true := by
    simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    intro y hy
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy
    have hb' := List.mem_range.1 hb
    refine ⟨fun d hd => ?_, leafOf_ordLayoutAt pf I T a gImg gCup gP hb'⟩
    exact List.eq_of_mem_replicate hd
  have h5 : (lay).2.2.2.2.1.all (fun g => s.catGens.any fun e => decide (e.2.2 = g.1) &&
      decide (olc e.1 = olc g.2.2.1) && decide (olc e.2.1 = olc g.2.2.2)) = true := by
    simp only [List.all_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    intro g hg
    obtain ⟨e, he, h1, h2, h3⟩ := hcat g hg
    exact ⟨e, he, ⟨h1, h2⟩, h3⟩
  have himg : ∀ (gg tt : ℕ) (X Y : List ℕ), (gg, tt, X, Y) ∈ (lay).2.2.2.2.1 → hasImg lay tt X Y = true := by
    intro gg tt X Y h
    simp only [hasImg, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨_, h, ⟨rfl, rfl⟩, rfl⟩
  have h8 := himg gCup 12 [] [a, a] (List.mem_append_right _ (by simp))
  have h9 := himg gP (pSlotAt pf c) [a, a] [a, a] (List.mem_append_right _ (by simp))
  have h10 : (hasRow lay (capXLhsAt pf c 12) && rowsTyped lay (capXLhsAt pf c 12) [a, a, a, a]) = true := by
    rw [Bool.and_eq_true]
    exact ⟨hasRow_ordLayoutAt pf I T a gImg gCup gP (capX_mem_oRowsAt pf c T.nl),
      rowsTyped_ordLayoutAt pf I T a gImg gCup gP (capX_mem_oRowsAt pf c T.nl)⟩
  have h11 : rowsTyped lay [(1, 1, 0)] [] = true :=
    rowsTyped_ordLayoutAt pf I T a gImg gCup gP (empty_mem_oRowsAt pf c T.nl)
  have h12 : (List.range (2 * (ordLAt pf c + 8))).all (fun k => hasRow lay [(0, encSlotAt pf c k, 0)] &&
      rowsTyped lay [(0, encSlotAt pf c k, 0)] (palCodes lay k)) = true := by
    simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true]
    intro k hk
    have hm := pal_mem_oRowsAt pf c T.nl (k := k) hk
    refine ⟨hasRow_ordLayoutAt pf I T a gImg gCup gP hm, ?_⟩
    have e : palCodes lay k = rowCodes a T.len (ORow.pal k) := by
      rw [palCodes, codeA_ordLayoutAt, encCodes_eq_replicate]
      rfl
    rw [e]
    exact rowsTyped_ordLayoutAt pf I T a gImg gCup gP hm
  have h13 : (lay).leafSlots.all (fun b => (lay).leafSlots.all fun d =>
      rowsTyped lay (joinLhs b d) ((leafOf lay b).2.2 ++ (leafOf lay d).2.2)) = true := by
    simp only [List.all_eq_true, leafSlots_ordLayoutAt, List.mem_map, List.mem_range]
    rintro _ ⟨b, hb, rfl⟩ _ ⟨d, hd, rfl⟩
    rw [leafOf_ordLayoutAt pf I T a gImg gCup gP hb, leafOf_ordLayoutAt pf I T a gImg gCup gP hd]
    have e : List.replicate (T.len b) a ++ List.replicate (T.len d) a = rowCodes a T.len (ORow.join b d) := by
      rw [rowCodes, rowLen, List.replicate_add]
    rw [e]
    exact rowsTyped_ordLayoutAt pf I T a gImg gCup gP (join_mem_oRowsAt pf c hb hd)
  have h14 : (lay).leafSlots.all (fun d => rowsTyped lay (bendLhs (qOfAt pf c) (qOfAt pf c) 12 d)
      ([a] ++ (leafOf lay d).2.2 ++ [a])) = true := by
    simp only [List.all_eq_true, leafSlots_ordLayoutAt, List.mem_map, List.mem_range]
    rintro _ ⟨d, hd, rfl⟩
    rw [leafOf_ordLayoutAt pf I T a gImg gCup gP hd]
    have e : [a] ++ List.replicate (T.len d) a ++ [a] = rowCodes a T.len (ORow.bend d) := by
      rw [rowCodes, rowLen, show T.len d + 2 = 1 + T.len d + 1 by omega, List.replicate_add, List.replicate_add]
      rfl
    rw [e]
    exact rowsTyped_ordLayoutAt pf I T a gImg gCup gP (bend_mem_oRowsAt pf c hd)
  have h15 : hasRow lay [(1, 1, 0)] = true := hasRow_ordLayoutAt pf I T a gImg gCup gP (empty_mem_oRowsAt pf c T.nl)
  have e4 : ((lay).2.1.all fun y => (y.2.2.all fun d => decide (d = codeA lay)) &&
      decide (leafOf lay y.1 = y)) = true := h4
  have e8 : hasImg lay (cupA lay).1 [] [codeA lay, codeA lay] = true := h8
  have e9 : hasImg lay (pSlotAt pf c) [codeA lay, codeA lay] [codeA lay, codeA lay] = true := h9
  have e10 : (hasRow lay (capXLhsAt pf c (cupA lay).1) &&
      rowsTyped lay (capXLhsAt pf c (cupA lay).1) [codeA lay, codeA lay, codeA lay, codeA lay]) = true := h10
  have e14 : (lay).leafSlots.all (fun d => rowsTyped lay (bendLhs (cupA lay).2.1 (cupA lay).2.2 (cupA lay).1 d)
      ([codeA lay] ++ (leafOf lay d).2.2 ++ [codeA lay])) = true := h14
  rw [ordTypedAt, e4, h5, e8, e9, e10, h11, h12, h13, e14, h15, codeA_ordLayoutAt]
  simp [ha, haL, ordLayoutAt]

/-! ### The row checks -/

/-- A shape storing the palette slots passes the palette check. -/
theorem palOK_of_slotsAtAt {L : List ℝ} {S : Shape} {A : ℕ → FM} (h : S.SlotsAt A 0 (palSlotsAt pf c L)) :
    palOK (ordPalAt pf c) S.view = true := by
  unfold palOK
  rw [decide_eq_true_eq]
  show Encodable.encode (S.mats.take (ordPalAt pf c).length) = _
  congr 1
  have hent : ∀ j (hj : j < (ordPalAt pf c).length), S.mats.getD j (0, 0, none) =
      ((ordPalAt pf c)[j].1, (ordPalAt pf c)[j].2.1, some (ordPalAt pf c)[j].2.2) := fun j hj => by
    have hj' : j < (palSlotsAt pf c L).length := by simpa [palSlotsAt] using hj
    have := (h j hj').1
    rw [Nat.zero_add] at this
    rw [this]
    simp [palSlotsAt, litSlot, DSlot.entry]
  have hlen : (ordPalAt pf c).length ≤ S.mats.length := by
    by_contra hlt
    have := hent S.mats.length (Nat.lt_of_not_le hlt)
    rw [List.getD_eq_default _ _ le_rfl] at this
    simp at this
  apply List.ext_getElem
  · simpa using hlen
  · intro j h1 h2
    have hj : j < (ordPalAt pf c).length := by simpa using h2
    have e := hent j hj
    rw [List.getD_eq_getElem _ _ (lt_of_lt_of_le hj hlen)] at e
    rw [List.getElem_take, e, List.getElem_map]

/-- When every leaf slot holds a literal, the leaf check of the ordinary layout passes. -/
theorem leavesOK_ordLayoutAt {S : Shape}
    (hlit : ∀ b < T.nl, ((S.mats.getD (I.leaf b) (0, 0, none)).2.2).isSome = true) :
    leavesOK S.view lay = true := by
  simp only [leavesOK, leafSlots_ordLayoutAt, List.all_eq_true, List.mem_map, List.mem_range]
  rintro _ ⟨b, hb, rfl⟩
  exact hlit b hb

/-- The ordinary layout passes the row check. -/
theorem rowsOK_ordLayoutAt : rowsOK lay = true := by
  simp only [rowsOK, Bool.and_eq_true, List.all_eq_true, leafSlots_ordLayoutAt, List.mem_map, List.mem_range]
  refine ⟨?_, ?_⟩
  · rintro _ ⟨b, hb, rfl⟩ _ ⟨d, hd, rfl⟩
    exact hasRow_ordLayoutAt pf I T a gImg gCup gP (join_mem_oRowsAt pf c hb hd)
  · rintro y hy _ ⟨d, hd, rfl⟩
    have hy' : y = (12, qOfAt pf c, qOfAt pf c) := by simpa [ordLayoutAt] using hy
    subst hy'
    exact hasRow_ordLayoutAt pf I T a gImg gCup gP (bend_mem_oRowsAt pf c hd)

/-- The ordinary layout passes the term check. -/
theorem termsOK_ordLayoutAt : termsOK lay = true := by
  simp only [termsOK, List.all_eq_true, Bool.and_eq_true]
  intro e he t ht
  obtain ⟨⟨r, i⟩, hri, rfl⟩ := List.mem_map.1 he
  simp only [List.mem_singleton] at ht
  subst ht
  have hr := mem_oRows_of_zipIdxAt pf T hri
  have hi : i < (oRowsAt pf c T.nl).length := (List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 hri)).1
  refine ⟨?_, ?_⟩
  · exact memE_of_mem' (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)
  · rw [leafSlots_ordLayoutAt]
    exact memE_of_mem' (List.mem_map.2 ⟨T.leaf r, List.mem_range.2 (T.leaf_lt r hr), rfl⟩)

/-- When the images and the cup are category generators, the generator check of the ordinary layout
    passes. -/
theorem gensOK_ordLayoutAt {S : Shape}
    (hg : ∀ r ∈ oRowsAt pf c T.nl, gImg r ∈ S.catGens.map fun e => e.2.2) (hgc : gCup ∈ S.catGens.map fun e => e.2.2) :
    gensOK S.view lay = true := by
  simp only [gensOK, Bool.and_eq_true, List.all_eq_true]
  have himg : ∀ (gg tt : ℕ) (X Y : List ℕ), (gg, tt, X, Y) ∈ (lay).2.2.2.2.1 →
      gg ∈ S.catGens.map (fun e => e.2.2) → imageGen S.view lay tt = true := by
    intro gg tt X Y h hgg
    simp only [imageGen, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨_, h, rfl, memE_of_mem' hgg⟩
  refine ⟨fun t ht => ?_, fun y hy => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ht
    have hi' := List.mem_range.1 hi
    have hr : (oRowsAt pf c T.nl)[i] ∈ oRowsAt pf c T.nl := List.getElem_mem hi'
    exact himg _ _ _ _ (mem_imgs_ordLayoutAt pf I T a gImg gCup gP (r := (oRowsAt pf c T.nl)[i]) (i := i)
      (List.mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem hi'))) (hg _ hr)
  · have hy' : y = (12, qOfAt pf c, qOfAt pf c) := by simpa [ordLayoutAt] using hy
    subst hy'
    exact himg gCup 12 [] [a, a] (List.mem_append_right _ (by simp)) hgc

/-- Every row requirement of the ordinary layout is the identity of the left-hand side of some row
    with its coefficient sum. -/
theorem rowReq_ordLayout_memAt {e : List MTok × List MTok} (he : e ∈ rowReq lay) :
    ∃ r ∈ oRowsAt pf c T.nl, ∃ i, (r, i) ∈ (oRowsAt pf c T.nl).zipIdx ∧
      e = (rowLhsAt pf c I.leaf r, sumForm [(I.coef i, I.leaf (T.leaf r))]) := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
  obtain ⟨⟨r, i⟩, hri, rfl⟩ := List.mem_map.1 hx
  exact ⟨r, mem_oRows_of_zipIdxAt pf T hri, i, hri, rfl⟩

end Layout

/-! ### The appended slots -/

section Tail

variable {c : SheetCode} {L : List ℝ} (T : OrdLitTableAt pf c L)

/-- The literal slots of the leaves. -/
def leafLitSlotsAt : List DSlot := (List.range T.nl).map fun b => litSlot L (qOfAt pf c ^ T.len b) 1 (T.lit b)

/-- `leafLitSlotsAt` at the period of the procedure. -/
abbrev leafLitSlots := @leafLitSlotsAt codePeriod

/-- The slots of the coefficients of the rows. -/
def coefSlotsAt : List DSlot :=
  (oRowsAt pf c T.nl).map fun r => (qOfAt pf c ^ rowLen T.len r, qOfAt pf c ^ T.len (T.leaf r), none, T.coef r)

/-- `coefSlotsAt` at the period of the procedure. -/
abbrev coefSlots := @coefSlotsAt codePeriod

/-- **The appended slots of an ordinary certificate**: the basis columns of a reference of dimension `k`, the slot
`η̂` of the numbers `t`, the encoding `j_A`, the leaves, the coefficients, the decoding group and the groups of the
decoded inputs. -/
def ordTailAt (k : ℕ) (t : ℕ → ℂ) (jAs : DSlot) (decG : List DSlot) (colG : ℕ → List DSlot) : List DSlot :=
  basisSlots k ++ [etaSlot k t] ++ [jAs] ++ leafLitSlotsAt pf T ++ coefSlotsAt pf T ++ decG ++
    (List.range T.nl).flatMap colG

/-- `ordTailAt` at the period of the procedure. -/
abbrev ordTail := @ordTailAt codePeriod

/-- There is one leaf literal slot for each leaf. -/
theorem length_leafLitSlotsAt : (leafLitSlotsAt pf T).length = T.nl := by simp [leafLitSlotsAt]

/-- There is one coefficient slot for each row. -/
theorem length_coefSlotsAt : (coefSlotsAt pf T).length = (oRowsAt pf c T.nl).length := by simp [coefSlotsAt]

/-- `length_coefSlotsAt` at the period of the procedure. -/
theorem length_coefSlots {c : SheetCode} {L : List ℝ} (T : OrdLitTable c L) : (coefSlots T).length = (oRows c T.nl).length :=
  length_coefSlotsAt codePeriod (c := c) (L := L) (T := T)

variable {s : Shape} {A₀ : ℕ → FM} {k : ℕ} {t : ℕ → ℂ} {jAs : DSlot} {decG : List DSlot}
  {colG : ℕ → List DSlot} (extra : List (List MTok × List MTok))

local notation "TL" => ordTailAt pf T k t jAs decG colG
local notation "SX" => (s.extend TL extra)
local notation "AX" => s.extendA A₀ TL

/-- The basis slots are stored at the end of the matrices of the skeleton. -/
theorem slotsAt_ordTail_basisAt : (SX).SlotsAt AX s.mats.length (basisSlots k) := by
  have h := Shape.slotsAt_extend s A₀ [] (basisSlots k)
    ([etaSlot k t] ++ [jAs] ++ leafLitSlotsAt pf T ++ coefSlotsAt pf T ++ decG ++ (List.range T.nl).flatMap colG) extra
  simpa [ordTailAt, List.append_assoc] using h

/-- The `η` slot sits after the matrices and the basis. -/
theorem slotsAt_ordTail_etaAt : (SX).SlotsAt AX (s.mats.length + k) [etaSlot k t] := by
  have h := Shape.slotsAt_extend s A₀ (basisSlots k) [etaSlot k t]
    ([jAs] ++ leafLitSlotsAt pf T ++ coefSlotsAt pf T ++ decG ++ (List.range T.nl).flatMap colG) extra
  have hl : (basisSlots k).length = k := by simp [basisSlots]
  rw [hl] at h
  simpa [ordTailAt, List.append_assoc] using h

/-- The slot `jA` sits after the `η` slot. -/
theorem slotsAt_ordTail_jAAt : (SX).SlotsAt AX (s.mats.length + k + 1) [jAs] := by
  have h := Shape.slotsAt_extend s A₀ (basisSlots k ++ [etaSlot k t]) [jAs]
    (leafLitSlotsAt pf T ++ coefSlotsAt pf T ++ decG ++ (List.range T.nl).flatMap colG) extra
  have hl : (basisSlots k ++ [etaSlot k t]).length = k + 1 := by simp [basisSlots]
  rw [hl, ← Nat.add_assoc] at h
  simpa [ordTailAt, List.append_assoc] using h

/-- The leaf literal slots sit after the slot `jA`. -/
theorem slotsAt_ordTail_leavesAt : (SX).SlotsAt AX (s.mats.length + k + 2) (leafLitSlotsAt pf T) := by
  have h := Shape.slotsAt_extend s A₀ (basisSlots k ++ [etaSlot k t] ++ [jAs]) (leafLitSlotsAt pf T)
    (coefSlotsAt pf T ++ decG ++ (List.range T.nl).flatMap colG) extra
  have hl : (basisSlots k ++ [etaSlot k t] ++ [jAs]).length = k + 2 := by simp [basisSlots]
  rw [hl, ← Nat.add_assoc] at h
  simpa [ordTailAt, List.append_assoc] using h

/-- The coefficient slots sit after the leaf literal slots. -/
theorem slotsAt_ordTail_coefsAt : (SX).SlotsAt AX (s.mats.length + k + 2 + T.nl) (coefSlotsAt pf T) := by
  have h := Shape.slotsAt_extend s A₀ (basisSlots k ++ [etaSlot k t] ++ [jAs] ++ leafLitSlotsAt pf T) (coefSlotsAt pf T)
    (decG ++ (List.range T.nl).flatMap colG) extra
  have hl : (basisSlots k ++ [etaSlot k t] ++ [jAs] ++ leafLitSlotsAt pf T).length = k + 2 + T.nl := by
    simp [basisSlots, length_leafLitSlotsAt]; omega
  rw [hl, ← Nat.add_assoc, ← Nat.add_assoc] at h
  simpa [ordTailAt, List.append_assoc] using h

/-- The decomposition slots sit after the coefficient slots. -/
theorem slotsAt_ordTail_decAt :
    (SX).SlotsAt AX (s.mats.length + k + 2 + T.nl + (oRowsAt pf c T.nl).length) decG := by
  have h := Shape.slotsAt_extend s A₀ (basisSlots k ++ [etaSlot k t] ++ [jAs] ++ leafLitSlotsAt pf T ++ coefSlotsAt pf T)
    decG ((List.range T.nl).flatMap colG) extra
  have hl : (basisSlots k ++ [etaSlot k t] ++ [jAs] ++ leafLitSlotsAt pf T ++ coefSlotsAt pf T).length =
      k + 2 + T.nl + (oRowsAt pf c T.nl).length := by
    simp [basisSlots, length_leafLitSlotsAt, length_coefSlotsAt]; omega
  rw [hl] at h
  simpa [ordTailAt, List.append_assoc, Nat.add_assoc] using h

/-- A flat map over `range n` splits at `b < n` into the part before `b`, the image of `b` and the
    rest. -/
theorem flatMap_range_split {α : Type} (f : ℕ → List α) {b n : ℕ} (hb : b < n) :
    (List.range n).flatMap f = (List.range b).flatMap f ++ f b ++ ((List.range n).drop (b + 1)).flatMap f := by
  have e : List.range n = List.range b ++ [b] ++ (List.range n).drop (b + 1) := by
    conv_lhs => rw [← List.take_append_drop (b + 1) (List.range n)]
    rw [List.take_range, Nat.min_eq_left (by omega), List.range_succ]
  conv_lhs => rw [e]
  simp [List.flatMap_append]

/-- The length of a flat map over `range b` is the sum of the lengths of the images. -/
theorem length_flatMap_range {α : Type} (f : ℕ → List α) (b : ℕ) :
    ((List.range b).flatMap f).length = ((List.range b).map fun b' => (f b').length).sum := by
  simp [List.length_flatMap]

/-- The column slots of leaf `b` sit after the decomposition slots and the column slots of the
    earlier leaves. -/
theorem slotsAt_ordTail_colAt {b : ℕ} (hb : b < T.nl) :
    (SX).SlotsAt AX (s.mats.length + k + 2 + T.nl + (oRowsAt pf c T.nl).length + decG.length +
      ((List.range b).map fun b' => (colG b').length).sum) (colG b) := by
  have h := Shape.slotsAt_extend s A₀ (basisSlots k ++ [etaSlot k t] ++ [jAs] ++ leafLitSlotsAt pf T ++ coefSlotsAt pf T ++
    decG ++ (List.range b).flatMap colG) (colG b) (((List.range T.nl).drop (b + 1)).flatMap colG) extra
  have hl : (basisSlots k ++ [etaSlot k t] ++ [jAs] ++ leafLitSlotsAt pf T ++ coefSlotsAt pf T ++ decG ++
      (List.range b).flatMap colG).length = k + 2 + T.nl + (oRowsAt pf c T.nl).length + decG.length +
        ((List.range b).map fun b' => (colG b').length).sum := by
    simp only [List.length_append, length_flatMap_range]
    simp [basisSlots, length_leafLitSlotsAt, length_coefSlotsAt]
  rw [hl] at h
  have e : basisSlots k ++ [etaSlot k t] ++ [jAs] ++ leafLitSlotsAt pf T ++ coefSlotsAt pf T ++ decG ++
      (List.range b).flatMap colG ++ colG b ++ ((List.range T.nl).drop (b + 1)).flatMap colG = TL := by
    simp only [ordTailAt, flatMap_range_split colG hb, List.append_assoc]
  rw [e] at h
  simpa [Nat.add_assoc] using h

/-- Every slot of the ordinary tail is a basis slot, the `η` slot, the slot `jA`, a leaf,
    coefficient or decomposition slot, or a column slot. -/
theorem mem_ordTailAt {h : DSlot} (hh : h ∈ TL) :
    h ∈ basisSlots k ∨ h = etaSlot k t ∨ h = jAs ∨ h ∈ leafLitSlotsAt pf T ∨ h ∈ coefSlotsAt pf T ∨ h ∈ decG ∨
      ∃ b < T.nl, h ∈ colG b := by
  unfold ordTailAt at hh
  rcases List.mem_append.1 hh with hh | hh
  · rcases List.mem_append.1 hh with hh | hh
    · rcases List.mem_append.1 hh with hh | hh
      · rcases List.mem_append.1 hh with hh | hh
        · rcases List.mem_append.1 hh with hh | hh
          · rcases List.mem_append.1 hh with hh | hh
            · exact Or.inl hh
            · exact Or.inr (Or.inl (List.mem_singleton.1 hh))
          · exact Or.inr (Or.inr (Or.inl (List.mem_singleton.1 hh)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl hh)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hh))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hh)))))
  · obtain ⟨b, hb, hh⟩ := List.mem_flatMap.1 hh
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨b, List.mem_range.1 hb, hh⟩)))))

end Tail

/-! ### The validity test -/

section Valid

variable {c : SheetCode} {L : List ℝ} (I : OrdIdx) (T : OrdLitTableAt pf c L) (a : ℕ) (gImg : ORow → ℕ)
  (gCup gP : ℕ)

local notation "lay" => ordLayoutAt pf c I T a gImg gCup gP

/-- **The validity test of the ordinary branch passes at an ordinary layout** whose palette comes first, whose
leaves are literal, whose images are listed generators between their words, whose basis, block and size checks
pass, and whose rows, encoding identities and identities of the decoding are listed. -/
theorem rowsValidAt_ordLayoutAt {more : SheetCode → Shape → RowsLayout → Ids}
    {hmore : Computable fun x : SheetCode × Shape × RowsLayout => more x.1 x.2.1 x.2.2}
    (hm : more = ordMoreAt pf) {S : Shape} {A : ℕ → FM}
    (hpal : S.SlotsAt A 0 (palSlotsAt pf c L))
    (hlit : ∀ b < T.nl, ((S.mats.getD (I.leaf b) (0, 0, none)).2.2).isSome = true)
    (ha : 0 < a) (haL : a ≤ S.dims.length)
    (hgen : ∀ r ∈ oRowsAt pf c T.nl, gImg r ∈ S.catGens.map fun e => e.2.2)
    (hgc : gCup ∈ S.catGens.map fun e => e.2.2)
    (hcat : ∀ g ∈ (lay).2.2.2.2.1, ∃ e ∈ S.catGens, e.2.2 = g.1 ∧ olc e.1 = olc g.2.2.1 ∧
      olc e.2.1 = olc g.2.2.2)
    (hbas : basisOK S.view lay = true) (hblk : blkOK S lay = true)
    (hrow : ∀ e ∈ rowReq lay, e ∈ S.extra) (henc : ∀ e ∈ encReq S.view lay, e ∈ S.extra)
    (hids : ∀ e ∈ ordIdsAt pf c S lay, e ∈ S.extra) :
    rowsValidAt (ordDataAt pf more hmore) c S lay = true := by
  subst hm
  have hcore : rowsCore (ordPalAt pf c) S.view lay = true := by
    unfold rowsCore
    rw [palOK_of_slotsAtAt pf hpal, leavesOK_ordLayoutAt pf I T a gImg gCup gP hlit,
      rowsOK_ordLayoutAt pf I T a gImg gCup gP, termsOK_ordLayoutAt pf I T a gImg gCup gP,
      gensOK_ordLayoutAt pf I T a gImg gCup gP hgen hgc]
    simp only [Bool.true_and, List.all_eq_true]
    exact fun e he => memE_of_mem' (hrow e he)
  have hlay : layoutOK (ordPalAt pf c) S.view lay = true := by
    unfold layoutOK
    rw [hcore, hbas]
    simp only [Bool.true_and, List.all_eq_true]
    exact fun e he => memE_of_mem' (henc e he)
  have hty := ordTyped_ordLayoutAt pf I T a gImg gCup gP ha haL hcat
  have hlay' : layoutOK ((ordDataAt pf (ordMoreAt pf) hmore).pal c) S.view lay = true := hlay
  unfold rowsValidAt
  rw [hlay', hblk]
  simp only [Bool.true_and, List.all_eq_true]
  intro e he
  have he' : e ∈ ordIdsAt pf c S lay := by
    have : (ordDataAt pf (ordMoreAt pf) hmore).more c S lay = ordIdsAt pf c S lay := by
      show ordMoreAt pf c S lay = _
      simp only [ordMoreAt, hty, ↓reduceIte]
    rwa [this] at he
  exact memE_of_mem' (hids e he')

end Valid

/-! ### Slots of an extension and views -/

/-- Slots placed among the matrices of a shape stay placed after extending the shape. -/
theorem _root_.SymPlGH.Decision.Compile.Bal.Shape.SlotsAt.extend {s : Shape} {A : ℕ → FM} {r : ℕ}
    {ds : List DSlot} (h : s.SlotsAt A r ds) (hlen : r + ds.length ≤ s.mats.length) (tl : List DSlot)
    (extra : List (List MTok × List MTok)) : (s.extend tl extra).SlotsAt (s.extendA A tl) r ds := by
  intro j hj
  have hk : r + j < s.mats.length := by omega
  refine ⟨?_, ?_⟩
  · rw [Shape.mats_extend, List.getD_eq_getElem?_getD, List.getElem?_append_left hk, ← List.getD_eq_getElem?_getD]
    exact (h j hj).1
  · rw [Shape.extendA_lt s tl A hk]
    exact (h j hj).2

/-- Completing a shape by its universal diagram lists keeps placed slots. -/
theorem _root_.SymPlGH.Decision.Compile.Bal.Shape.SlotsAt.fillUniv {s : Shape} {A : ℕ → FM} {r : ℕ}
    {ds : List DSlot} (h : s.SlotsAt A r ds) : s.fillUniv.SlotsAt A r ds := h

/-- A slot list whose entries are not the default entry fits in the matrices of a shape holding it. -/
theorem slotsAt_length_le {s : Shape} {A : ℕ → FM} {r : ℕ} {ds : List DSlot} (h : s.SlotsAt A r ds)
    (hds : ds ≠ []) (hne : ∀ x ∈ ds, x.entry ≠ (0, 0, none)) : r + ds.length ≤ s.mats.length := by
  have hpos : 0 < ds.length := List.length_pos_of_ne_nil hds
  by_contra hlt
  have hj : ds.length - 1 < ds.length := by omega
  have := (h _ hj).1
  rw [List.getD_eq_default _ _ (by omega)] at this
  exact hne _ (List.getElem_mem hj) this.symm

/-- The encoding identities read only the matrices, the reference and the actions of the view. -/
theorem encReq_congr {v v' : ShapeView} (h1 : v.1 = v'.1) (h2 : v.2.2.2 = v'.2.2.2) (lay : RowsLayout) :
    encReq v lay = encReq v' lay := by
  obtain ⟨m, e, g, k, aL, aR⟩ := v
  obtain ⟨m', e', g', k', aL', aR'⟩ := v'
  simp only [Prod.mk.injEq] at h1 h2
  obtain ⟨rfl, rfl, rfl⟩ := h2
  subst h1
  rfl

/-- The left unitor identity depends only on the first and frame parts of the shape view. -/
theorem luId_congr {v v' : ShapeView} (h1 : v.1 = v'.1) (h2 : v.2.2.2 = v'.2.2.2) (bas : List ℕ)
    (eta c j : ℕ) : RowsEnc.luId v bas eta c j = RowsEnc.luId v' bas eta c j := by
  obtain ⟨m, e, g, k, aL, aR⟩ := v
  obtain ⟨m', e', g', k', aL', aR'⟩ := v'
  simp only [Prod.mk.injEq] at h1 h2
  obtain ⟨rfl, rfl, rfl⟩ := h2
  subst h1
  rfl

/-- The right unitor identity depends only on the first and frame parts of the shape view. -/
theorem ruId_congr {v v' : ShapeView} (h1 : v.1 = v'.1) (h2 : v.2.2.2 = v'.2.2.2) (bas : List ℕ)
    (eta c j : ℕ) : RowsEnc.ruId v bas eta c j = RowsEnc.ruId v' bas eta c j := by
  obtain ⟨m, e, g, k, aL, aR⟩ := v
  obtain ⟨m', e', g', k', aL', aR'⟩ := v'
  simp only [Prod.mk.injEq] at h1 h2
  obtain ⟨rfl, rfl, rfl⟩ := h2
  subst h1
  rfl

/-- **The identities of the decoding read only the matrices, the letters, the reference and the actions of a
shape.** -/
theorem ordIds_congrAt (c : SheetCode) {s s' : Shape} (hm : s.mats = s'.mats) (hd : s.dims = s'.dims)
    (hk : s.kdim = s'.kdim) (hL : s.actL = s'.actL) (hR : s.actR = s'.actR) (lay : RowsLayout) :
    ordIdsAt pf c s lay = ordIdsAt pf c s' lay := by
  have hv1 : s.view.1 = s'.view.1 := hm
  have hv2 : s.view.2.2.2 = s'.view.2.2.2 := by
    show (s.kdim, s.actL, s.actR) = (s'.kdim, s'.actL, s'.actR)
    rw [hk, hL, hR]
  have hcdim : ∀ x, s.cdim x = s'.cdim x := fun x => by
    simp only [Shape.cdim, Shape.dim, hd, hk]
  have hact : ∀ d, actIds s d = actIds s' d := fun d => by
    simp only [actIds, Shape.actLIdx, Shape.actRIdx, hk, hL, hR, hcdim]
  simp only [ordIdsAt, luId_congr hv1 hv2, ruId_congr hv1 hv2, hcdim, hk, hact]

/-- Completing a shape keeps its matrices. -/
theorem _root_.SymPlGH.Decision.Compile.Bal.Shape.mats_fillUniv (s : Shape) : s.fillUniv.mats = s.mats := rfl
/-- Completing a shape keeps its letter dimensions. -/
theorem _root_.SymPlGH.Decision.Compile.Bal.Shape.dims_fillUniv (s : Shape) : s.fillUniv.dims = s.dims := rfl
/-- Completing a shape keeps its reference dimension. -/
theorem _root_.SymPlGH.Decision.Compile.Bal.Shape.kdim_fillUniv (s : Shape) : s.fillUniv.kdim = s.kdim := rfl
/-- Completing a shape keeps its left action slots. -/
theorem _root_.SymPlGH.Decision.Compile.Bal.Shape.actL_fillUniv (s : Shape) : s.fillUniv.actL = s.actL := rfl
/-- Completing a shape keeps its right action slots. -/
theorem _root_.SymPlGH.Decision.Compile.Bal.Shape.actR_fillUniv (s : Shape) : s.fillUniv.actR = s.actR := rfl
/-- The first component of the view of a shape is its matrix list. -/
theorem _root_.SymPlGH.Decision.Compile.Bal.Shape.view_fst (s : Shape) : s.view.1 = s.mats := rfl
/-- The last component of the view of a shape is its reference dimension and action slots. -/
theorem _root_.SymPlGH.Decision.Compile.Bal.Shape.view_snd3 (s : Shape) : s.view.2.2.2 = (s.kdim, s.actL, s.actR) :=
  rfl

/-- The identities of the decoding do not read the further identities of a shape. -/
theorem ordIds_extend_congrAt (c : SheetCode) (s : Shape) (tl : List DSlot) (e e' : List (List MTok × List MTok))
    (lay : RowsLayout) : ordIdsAt pf c (s.extend tl e).fillUniv lay = ordIdsAt pf c (s.extend tl e').fillUniv lay :=
  ordIds_congrAt pf c (by rw [Shape.mats_fillUniv, Shape.mats_fillUniv, Shape.mats_extend, Shape.mats_extend])
    (by rw [Shape.dims_fillUniv, Shape.dims_fillUniv, Shape.dims_extend, Shape.dims_extend])
    (by rw [Shape.kdim_fillUniv, Shape.kdim_fillUniv, Shape.kdim_extend, Shape.kdim_extend])
    (by rw [Shape.actL_fillUniv, Shape.actL_fillUniv, Shape.actL_extend, Shape.actL_extend])
    (by rw [Shape.actR_fillUniv, Shape.actR_fillUniv, Shape.actR_extend, Shape.actR_extend]) lay

/-- The encoding identities do not read the further identities of a shape. -/
theorem encReq_extend_congr (s : Shape) (tl : List DSlot) (e e' : List (List MTok × List MTok))
    (lay : RowsLayout) : encReq (s.extend tl e).fillUniv.view lay = encReq (s.extend tl e').fillUniv.view lay :=
  encReq_congr (by rw [Shape.view_fst, Shape.view_fst, Shape.mats_fillUniv, Shape.mats_fillUniv, Shape.mats_extend,
      Shape.mats_extend])
    (by rw [Shape.view_snd3, Shape.view_snd3, Shape.kdim_fillUniv, Shape.kdim_fillUniv, Shape.actL_fillUniv,
      Shape.actL_fillUniv, Shape.actR_fillUniv, Shape.actR_fillUniv, Shape.kdim_extend, Shape.kdim_extend,
      Shape.actL_extend, Shape.actL_extend, Shape.actR_extend, Shape.actR_extend]) lay

/-! ### The literal size of an encoding and the codes of right-nested words -/

/-- **The literal size component of the encoding state** is the product of the literal sizes of the letters, and
the state is marked nonempty exactly on nonempty words. -/
theorem encOf_lit (v : ShapeView) (Lc : List (ℕ × ℕ)) (eta : ℕ) : ∀ cs : List ℕ,
    (encOf v Lc eta cs).2.1.2.2 = (cs.map (ncV v Lc)).prod ∧ (encOf v Lc eta cs).2.2.2 = !cs.isEmpty
  | [] => ⟨rfl, rfl⟩
  | c :: l => by
    obtain ⟨h1, h2⟩ := encOf_lit v Lc eta l
    rw [show encOf v Lc eta (c :: l) = encStep v Lc c (encOf v Lc eta l) from rfl]
    rcases l with _ | ⟨d, l⟩
    · simp [encStep, h2, encStepNew]
    · have hne : (encOf v Lc eta (d :: l)).2.2.2 = true := by rw [h2]; rfl
      simp only [encStep, hne, ↓reduceIte, encStepNe, List.map_cons, List.prod_cons, h1]
      simp

/-- For codes within range, the letter list of the canonical general word of `l` is the opened
    letter list of `l`. -/
theorem gl'_canonG_olc {s : Shape} {l : List ℕ} (hl : ∀ c ∈ l, c ≤ s.dims.length) :
    s.gl' (s.canonG l) = olc l := by
  rcases l with _ | ⟨c, l⟩
  · rfl
  · rw [Graded.gl_canonG' _ (by simp) hl, Cols.olc_of_ne (by simp)]

end SymPlGH.Decision.Compile.Bal.OrdPal
