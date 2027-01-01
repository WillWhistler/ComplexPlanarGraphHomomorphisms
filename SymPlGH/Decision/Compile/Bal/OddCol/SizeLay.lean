module

public import SymPlGH.Decision.Compile.Bal.OddCol.ColLay
public import SymPlGH.Decision.Compile.Bal.OddPal.ColsCheck

/-!
# The layout of the column part from codes

Theorem 45.2 (the constants are computed first, with the layout saying which index reads which constant) and
Section 43: the layout of the column part of a column table (`colLay`) is computed from the shape, the slot
numbers, the cyclic datum and the codes of the table alone: the codes of the two carriers, the codes of the words of
the columns, the number of terms of every row and the columns of these terms (`ColData`, `colDataOf`). The layout from
these codes (`colLayC`) is that of the table (`colLay_eq`) and is computable (`colLayC_computable`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OddCol

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Diagram SymPlGH.Decision.Spaces
open SymPlGH.Decision.Compile.Bal.OddPal SymPlGH.Decision.Compile.Bal.Cols SymPlGH.Decision.Compile.Bal.Graded
open SymPlGH.Decision.Branch SymPlGH.Decision.Run

universe u v

/-- **The codes of a column table**: the codes of the two carriers, the codes of the words of the columns, the number of
terms of every row and the columns of the terms of every row. -/
abbrev ColData : Type := ℕ × ℕ × List (List ℕ) × ℕ × List (List ℕ)

/-- The carrier codes of the codes of a column table. -/
def cLOf (cd : ColData) (b : Bool) : ℕ := if b then cd.2.1 else cd.1

/-- **The columns of the layout from the codes of their words.** -/
def layColsCodes (N k : ℕ) (cols : List (List ℕ)) : List (ℕ × List ℕ) := cols.zipIdx.map fun p => (N + k + 6 + p.2, p.1)

/-- **The left side and the codes of a row from the codes of the columns.** -/
def rowLhsC (s : Shape) (N k : ℕ) (cc : CycCode) (cL : Bool → ℕ) (cols : List (List ℕ)) :
    RowD → List MTok × List ℕ
  | .inl _ => (emptyLhsC (N + k), [])
  | .inr (.inl ab) => (joinLhsC s (basIdx N k) ((layColsCodes N k cols).getD ab.1 (0, []))
      ((layColsCodes N k cols).getD ab.2 (0, [])),
      ((layColsCodes N k cols).getD ab.1 (0, [])).2 ++ ((layColsCodes N k cols).getD ab.2 (0, [])).2)
  | .inr (.inr (.inl ya)) => (bendLhsC s (basIdx N k) (litLC cL N k) (cupOf cc ya.1)
      ((layColsCodes N k cols).getD ya.2 (0, [])),
      sortW (litLC cL N k) (cupOf cc ya.1).2.1 ++
        (((layColsCodes N k cols).getD ya.2 (0, [])).2 ++ sortW (litLC cL N k) (cupOf cc ya.1).2.2))
  | .inr (.inr (.inr l)) => (leafLhsC s (litLC cL N k) (N + k) ((oddLeafD cc).getD l ([], [])).1
      ((oddLeafD cc).getD l ([], [])).2, litCodes (litLC cL N k) ((oddLeafD cc).getD l ([], [])).2)

/-- **The rows of the layout from codes**: the left side, the codes and the terms (coefficient slot, column slot). -/
def colRowsC (s : Shape) (N k : ℕ) (cc : CycCode) (cL : Bool → ℕ) (cols : List (List ℕ)) (M : ℕ)
    (tI : List (List ℕ)) : List ColRow :=
  (rowDs cols.length (oddLeafD cc).length).zipIdx.map fun p =>
    ((rowLhsC s N k cc cL cols p.1).1, (rowLhsC s N k cc cL cols p.1).2,
      (List.range M).map fun j => (N + k + 6 + cols.length + p.2 * M + j, N + k + 6 + (tI.getD p.2 []).getD j 0))

/-- **The layout of the column part from codes.** -/
def colLayC (s : Shape) (N k : ℕ) (cc : CycCode) (cd : ColData) : ColsLayout :=
  ((N + k, N + k + 3, cupsC cc, (basIdx N k, litLC (cLOf cd) N k)), layColsCodes N k cd.2.2.1,
    List.replicate (2 * 2 ^ (cc.1 + 1)) 0,
    [(N + k + 4, 1, [], [0, 1]), (N + k + 5, 2 ^ (cc.1 + 1) - 1, [], [1, 0])],
    colRowsC s N k cc (cLOf cd) cd.2.2.1 cd.2.2.2.1 cd.2.2.2.2)

section Eq

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  {d : MonoidalDagger C} {r : FlatCat d} {eta : FM} {cc : CycCode} [NeZero cc.2.2.1] {cL : Bool → ℕ}
  {iota : OddSort (2 ^ (cc.1 + 1)) → FM}

/-- **The codes of a column table.** -/
def colDataOf (T : FlatTab r eta cc cL iota) : ColData :=
  (cL false, cL true, T.cols.map Prod.fst, T.M, T.rows.map fun dd => (List.range T.M).map fun j => (T.rowT dd j).2)

/-- The literal codes of the column data of a table are its literal codes. -/
theorem cLOf_colDataOf (T : FlatTab r eta cc cL iota) : cLOf (colDataOf T) = cL := by
  funext b
  cases b <;> rfl

/-- The column layout depends only on the code lists of the columns. -/
theorem layColsC_eq (N k : ℕ) (cols : List (List ℕ × FM)) :
    layColsC N k cols = layColsCodes N k (cols.map Prod.fst) := by
  unfold layColsC layColsCodes
  rw [List.zipIdx_map, List.map_map]
  rfl

/-- The left side of a row depends only on the code lists of the columns. -/
theorem rowLhs_eq (s : Shape) (N k : ℕ) (cols : List (List ℕ × FM)) (dd : RowD) :
    rowLhs s N k cc cL cols dd = rowLhsC s N k cc cL (cols.map Prod.fst) dd := by
  rcases dd with _ | ab | ya | l
  · rfl
  · simp only [rowLhs, rowLhsC, layColsC_eq]
  · simp only [rowLhs, rowLhsC, layColsC_eq]
  · rfl

/-- **The layout of the column part is computed from the codes of the table.** -/
theorem colLay_eq (T : FlatTab r eta cc cL iota) (s : Shape) (N k : ℕ) :
    colLay T s N k = colLayC s N k cc (colDataOf T) := by
  unfold colLay colLayC
  rw [cLOf_colDataOf, layColsC_eq]
  congr 1
  congr 1
  congr 1
  congr 1
  unfold colRows colRowsC
  have hrows : T.rows = rowDs (T.cols.map Prod.fst).length (oddLeafD cc).length := by
    rw [List.length_map]
  show T.rows.zipIdx.map _ = (rowDs (T.cols.map Prod.fst).length (oddLeafD cc).length).zipIdx.map _
  rw [← hrows]
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  have hi : i < T.rows.length := by simpa using h1
  simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
  rw [rowLhs_eq]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  refine List.ext_getElem (by simp [colDataOf]) fun j hj1 hj2 => ?_
  have hj : j < T.M := by simpa using hj1
  have e1 : ((T.rows.map fun dd => (List.range T.M).map fun j => (T.rowT dd j).2).getD i []) =
      (List.range T.M).map fun j => (T.rowT T.rows[i] j).2 := by
    rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map]
  have e2 : (((List.range T.M).map fun j => (T.rowT T.rows[i] j).2).getD j 0) = (T.rowT T.rows[i] j).2 := by
    rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map, List.getElem_range]
  simp only [List.getElem_map, List.getElem_range, colDataOf, List.length_map, FlatTab.cBase]
  rw [e1, e2]

end Eq

/-! ### Computability -/

section Comp

attribute [local irreducible] oddLeafD

/-- `layColsCodes` is computable as a function of the tuple of its arguments. -/
theorem layColsCodes_computable : Computable fun x : ℕ × ℕ × List (List ℕ) => layColsCodes x.1 x.2.1 x.2.2 := by
  have hz := comp_zipIdx (Computable.snd.comp Computable.snd : Computable fun x : ℕ × ℕ × List (List ℕ) => x.2.2)
  have sx : Computable fun z : (ℕ × ℕ × List (List ℕ)) × (List ℕ × ℕ) => z.1 := Computable.fst
  have sp : Computable fun z : (ℕ × ℕ × List (List ℕ)) × (List ℕ × ℕ) => z.2 := Computable.snd
  have hg := (Computable.pair (Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp
    (Primrec.nat_add.to_comp.comp (Computable.fst.comp sx) (Computable.fst.comp (Computable.snd.comp sx)))
      (Computable.const 6)) (Computable.snd.comp sp)) (Computable.fst.comp sp)).to₂
  exact (comp_map hz hg).of_eq fun _ => rfl

/-- `rowDs` is computable as a function of the tuple of its arguments. -/
theorem rowDs_computable : Computable fun x : ℕ × ℕ => rowDs x.1 x.2 := by
  have hn : Computable fun x : ℕ × ℕ => x.1 := Computable.fst
  have hL : Computable fun x : ℕ × ℕ => x.2 := Computable.snd
  have r1 : Computable fun x : ℕ × ℕ => ([Sum.inl ()] : List RowD) := Computable.const _
  have sa : Computable fun z : (ℕ × ℕ) × ℕ => z.1 := Computable.fst
  have hjoin := comp_flatMap (Primrec.list_range.to_comp.comp hn)
    (comp_map (Primrec.list_range.to_comp.comp (Computable.fst.comp sa))
      ((Computable.sumInr.comp (Computable.sumInl.comp (Computable.pair (Computable.snd.comp Computable.fst)
        Computable.snd))).to₂ : Computable₂ fun (z : (ℕ × ℕ) × ℕ) (b : ℕ) =>
          (Sum.inr (Sum.inl (z.2, b)) : RowD))).to₂
  have hbend := comp_flatMap (Computable.const [false, true] : Computable fun _ : ℕ × ℕ => [false, true])
    (comp_map (Primrec.list_range.to_comp.comp (Computable.fst.comp (Computable.fst : Computable fun z :
      (ℕ × ℕ) × Bool => z.1)))
      ((Computable.sumInr.comp (Computable.sumInr.comp (Computable.sumInl.comp (Computable.pair
        (Computable.snd.comp Computable.fst) Computable.snd)))).to₂ : Computable₂ fun (z : (ℕ × ℕ) × Bool) (a : ℕ) =>
          (Sum.inr (Sum.inr (Sum.inl (z.2, a))) : RowD))).to₂
  have hleaf := comp_map (Primrec.list_range.to_comp.comp hL)
    ((Computable.sumInr.comp (Computable.sumInr.comp (Computable.sumInr.comp Computable.snd))).to₂ :
      Computable₂ fun (_ : ℕ × ℕ) (l : ℕ) => (Sum.inr (Sum.inr (Sum.inr l)) : RowD))
  exact (Computable.list_append.comp (Computable.list_append.comp (Computable.list_append.comp r1 hjoin) hbend)
    hleaf).of_eq fun _ => rfl

/-- The arguments of the layout from codes. -/
abbrev LayArg : Type := Shape × ℕ × ℕ × CycCode × ColData

/-- The literal columns of column data are the two literal codes at the two indices after the base. -/
theorem litLC_cLOf (cd : ColData) (N k : ℕ) : litLC (cLOf cd) N k = [([cd.1], N + k + 1), ([cd.2.1], N + k + 2)] :=
  rfl

/-- `litLC` is computable as a function of the tuple of its arguments. -/
theorem litLC_computable : Computable fun x : LayArg => litLC (cLOf x.2.2.2.2) x.2.1 x.2.2.1 := by
  have hN : Computable fun x : LayArg => x.2.1 := Computable.fst.comp Computable.snd
  have hk : Computable fun x : LayArg => x.2.2.1 := Computable.fst.comp (Computable.snd.comp Computable.snd)
  have hcd : Computable fun x : LayArg => x.2.2.2.2 :=
    Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  have hNk := Primrec.nat_add.to_comp.comp hN hk
  have e1 := Computable.pair (Computable.list_cons.comp (Computable.fst.comp hcd) (Computable.const ([] : List ℕ)))
    (Primrec.nat_add.to_comp.comp hNk (Computable.const 1))
  have e2 := Computable.pair (Computable.list_cons.comp (Computable.fst.comp (Computable.snd.comp hcd))
    (Computable.const ([] : List ℕ))) (Primrec.nat_add.to_comp.comp hNk (Computable.const 2))
  exact (Computable.list_cons.comp e1 (Computable.list_cons.comp e2 (Computable.const []))).of_eq fun x => by
    rw [litLC_cLOf]

/-- `basIdx` is computable as a function of the tuple of its arguments. -/
theorem basIdx_computable : Computable fun x : ℕ × ℕ => basIdx x.1 x.2 := by
  have h := comp_map (Primrec.list_range.to_comp.comp Computable.snd)
    (Primrec.nat_add.to_comp.comp (Computable.fst.comp Computable.fst) Computable.snd).to₂
  exact h.of_eq fun _ => rfl

/-- `cupOf` is computable as a function of the tuple of its arguments. -/
theorem cupOf_computable : Computable fun x : CycCode × Bool => cupOf x.1 x.2 := by
  have ht : Computable fun x : CycCode × Bool => ((2 ^ (x.1.1 + 1) - 1, 1, 0) : ℕ × ℕ × ℕ) :=
    Computable.pair (Primrec.nat_sub.to_comp.comp (SymPlGH.Algorithm.primrec₂_natPow.to_comp.comp (Computable.const 2)
      (Primrec.succ.to_comp.comp (Computable.fst.comp Computable.fst))) (Computable.const 1)) (Computable.const (1, 0))
  exact (Computable.cond Computable.snd ht (Computable.const ((1, 0, 1) : ℕ × ℕ × ℕ))).of_eq fun x => by
    unfold cupOf
    cases x.2 <;> rfl

/-- The left side of the empty row. -/
def rowEmptyC (x : LayArg) : List MTok × List ℕ := (emptyLhsC (x.2.1 + x.2.2.1), [])

/-- The left side and the codes of a join row from codes. -/
def rowJoinC (x : LayArg) (ab : ℕ × ℕ) : List MTok × List ℕ :=
  (joinLhsC x.1 (basIdx x.2.1 x.2.2.1) ((layColsCodes x.2.1 x.2.2.1 x.2.2.2.2.2.2.1).getD ab.1 (0, []))
    ((layColsCodes x.2.1 x.2.2.1 x.2.2.2.2.2.2.1).getD ab.2 (0, [])),
    ((layColsCodes x.2.1 x.2.2.1 x.2.2.2.2.2.2.1).getD ab.1 (0, [])).2 ++
      ((layColsCodes x.2.1 x.2.2.1 x.2.2.2.2.2.2.1).getD ab.2 (0, [])).2)

/-- The left side and the codes of a bend row from codes. -/
def rowBendC (x : LayArg) (ya : Bool × ℕ) : List MTok × List ℕ :=
  (bendLhsC x.1 (basIdx x.2.1 x.2.2.1) (litLC (cLOf x.2.2.2.2) x.2.1 x.2.2.1) (cupOf x.2.2.2.1 ya.1)
    ((layColsCodes x.2.1 x.2.2.1 x.2.2.2.2.2.2.1).getD ya.2 (0, [])),
    sortW (litLC (cLOf x.2.2.2.2) x.2.1 x.2.2.1) (cupOf x.2.2.2.1 ya.1).2.1 ++
      (((layColsCodes x.2.1 x.2.2.1 x.2.2.2.2.2.2.1).getD ya.2 (0, [])).2 ++
        sortW (litLC (cLOf x.2.2.2.2) x.2.1 x.2.2.1) (cupOf x.2.2.2.1 ya.1).2.2))

/-- The left side and the codes of a leaf row from codes. -/
def rowLeafC (x : LayArg) (l : ℕ) : List MTok × List ℕ :=
  (leafLhsC x.1 (litLC (cLOf x.2.2.2.2) x.2.1 x.2.2.1) (x.2.1 + x.2.2.1) ((oddLeafD x.2.2.2.1).getD l ([], [])).1
    ((oddLeafD x.2.2.2.1).getD l ([], [])).2,
    litCodes (litLC (cLOf x.2.2.2.2) x.2.1 x.2.2.1) ((oddLeafD x.2.2.2.1).getD l ([], [])).2)

/-- The left side of a row is chosen by its kind: empty, join, bend or leaf. -/
theorem rowLhsC_elim (x : LayArg) (dd : RowD) :
    rowLhsC x.1 x.2.1 x.2.2.1 x.2.2.2.1 (cLOf x.2.2.2.2) x.2.2.2.2.2.2.1 dd =
      Sum.elim (fun _ => rowEmptyC x) (Sum.elim (rowJoinC x) (Sum.elim (rowBendC x) (rowLeafC x))) dd := by
  rcases dd with _ | ab | ya | l <;> rfl

/-- The function `rowEmptyC` is computable. -/
theorem rowEmptyC_computable : Computable rowEmptyC := by
  have hNk := Primrec.nat_add.to_comp.comp (Computable.fst.comp Computable.snd)
    (Computable.fst.comp (Computable.snd.comp Computable.snd) : Computable fun x : LayArg => x.2.2.1)
  have h := Computable.pair (Computable.list_cons.comp (Computable.pair (Computable.const 0) (Computable.pair hNk
    (Computable.const 0))) (Computable.const ([] : List MTok))) (Computable.const ([] : List ℕ))
  exact h.of_eq fun _ => rfl

/-- The function `rowJoinC` is computable. -/
theorem rowJoinC_computable : Computable₂ rowJoinC := by
  have sa : Computable fun z : LayArg × (ℕ × ℕ) => z.1 := Computable.fst
  have hN := Computable.fst.comp (Computable.snd.comp sa)
  have hk := Computable.fst.comp (Computable.snd.comp (Computable.snd.comp sa))
  have hcols := Computable.fst.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp
    (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp sa))))))
  have hbas := basIdx_computable.comp (Computable.pair hN hk)
  have hlc := layColsCodes_computable.comp (Computable.pair hN (Computable.pair hk hcols))
  have g1a := (Primrec.list_getD (0, ([] : List ℕ))).to_comp.comp hlc (Computable.fst.comp Computable.snd)
  have g1b := (Primrec.list_getD (0, ([] : List ℕ))).to_comp.comp hlc (Computable.snd.comp Computable.snd)
  have hj := joinLhsC_primrec.to_comp.comp (Computable.pair (Computable.pair (Computable.fst.comp sa) hbas)
    (Computable.pair g1a g1b))
  exact (Computable.pair hj (Computable.list_append.comp (Computable.snd.comp g1a)
    (Computable.snd.comp g1b))).of_eq fun _ => rfl

/-- The function `rowBendC` is computable. -/
theorem rowBendC_computable : Computable₂ rowBendC := by
  have sa : Computable fun z : LayArg × (Bool × ℕ) => z.1 := Computable.fst
  have hN := Computable.fst.comp (Computable.snd.comp sa)
  have hk := Computable.fst.comp (Computable.snd.comp (Computable.snd.comp sa))
  have hc := Computable.fst.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp sa)))
  have hcols := Computable.fst.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp
    (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp sa))))))
  have hbas := basIdx_computable.comp (Computable.pair hN hk)
  have hlc := layColsCodes_computable.comp (Computable.pair hN (Computable.pair hk hcols))
  have hL := litLC_computable.comp sa
  have hcu := cupOf_computable.comp (Computable.pair hc (Computable.fst.comp Computable.snd))
  have hy := (Primrec.list_getD (0, ([] : List ℕ))).to_comp.comp hlc (Computable.snd.comp Computable.snd)
  have hb := bendLhsC_primrec.to_comp.comp (Computable.pair (Computable.pair (Computable.fst.comp sa) (Computable.pair
    hbas hL)) (Computable.pair hcu hy))
  have w1 := sortW_primrec.to_comp.comp hL (Computable.fst.comp (Computable.snd.comp hcu))
  have w2 := sortW_primrec.to_comp.comp hL (Computable.snd.comp (Computable.snd.comp hcu))
  exact (Computable.pair hb (Computable.list_append.comp w1 (Computable.list_append.comp (Computable.snd.comp hy)
    w2))).of_eq fun _ => rfl

/-- The function `rowLeafC` is computable. -/
theorem rowLeafC_computable : Computable₂ rowLeafC := by
  have sa : Computable fun z : LayArg × ℕ => z.1 := Computable.fst
  have hN := Computable.fst.comp (Computable.snd.comp sa)
  have hk := Computable.fst.comp (Computable.snd.comp (Computable.snd.comp sa))
  have hc := Computable.fst.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp sa)))
  have hNk := Primrec.nat_add.to_comp.comp hN hk
  have hL := litLC_computable.comp sa
  have hd := (Primrec.list_getD (([], []) : List MTok × List ℕ)).to_comp.comp
    (Prog.oddLeafD_computable.comp hc) Computable.snd
  have he := encLit_primrec.to_comp.comp (Computable.pair (Computable.pair (Computable.fst.comp sa) (Computable.pair hL
    hNk)) (Computable.snd.comp hd))
  have hlf := Computable.list_append.comp (Computable.list_append.comp he (Computable.fst.comp hd))
    (Computable.const ([(2, 0, 0)] : List MTok))
  exact (Computable.pair hlf (litCodes_primrec.to_comp.comp hL (Computable.snd.comp hd))).of_eq fun _ => rfl

/-- **The left side and the codes of a row from codes are computable.** -/
theorem rowLhsC_computable : Computable fun x : LayArg × RowD =>
    rowLhsC x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 (cLOf x.1.2.2.2.2) x.1.2.2.2.2.2.2.1 x.2 := by
  have h3 : Computable fun x : LayArg × RowD =>
      Sum.elim (fun _ => rowEmptyC x.1) (Sum.elim (rowJoinC x.1) (Sum.elim (rowBendC x.1) (rowLeafC x.1))) x.2 := by
    have i1 : Computable fun y : (LayArg × RowD) × ((Bool × ℕ) ⊕ ℕ) =>
        Sum.elim (rowBendC y.1.1) (rowLeafC y.1.1) y.2 :=
      (Computable.sumCasesOn Computable.snd (rowBendC_computable.comp (Computable.fst.comp (Computable.fst.comp
        Computable.fst)) Computable.snd).to₂ (rowLeafC_computable.comp (Computable.fst.comp (Computable.fst.comp
          Computable.fst)) Computable.snd).to₂).of_eq fun y => by rcases y with ⟨_, _ | _⟩ <;> rfl
    have i2 : Computable fun y : (LayArg × RowD) × ((ℕ × ℕ) ⊕ (Bool × ℕ) ⊕ ℕ) =>
        Sum.elim (rowJoinC y.1.1) (Sum.elim (rowBendC y.1.1) (rowLeafC y.1.1)) y.2 :=
      (Computable.sumCasesOn Computable.snd (rowJoinC_computable.comp (Computable.fst.comp (Computable.fst.comp
        Computable.fst)) Computable.snd).to₂ (i1.comp (Computable.pair (Computable.fst.comp Computable.fst)
          Computable.snd)).to₂).of_eq fun y => by rcases y with ⟨_, _ | _⟩ <;> rfl
    exact (Computable.sumCasesOn Computable.snd (rowEmptyC_computable.comp (Computable.fst.comp
      Computable.fst)).to₂ (i2.comp (Computable.pair Computable.fst Computable.snd)).to₂).of_eq fun y => by
        rcases y with ⟨_, _ | _⟩ <;> rfl
  exact h3.of_eq fun x => (rowLhsC_elim x.1 x.2).symm

/-- **The rows of the layout from codes are computable.** -/
theorem colRowsC_computable : Computable fun x : LayArg =>
    colRowsC x.1 x.2.1 x.2.2.1 x.2.2.2.1 (cLOf x.2.2.2.2) x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2 := by
  have hc : Computable fun x : LayArg => x.2.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  have hcd : Computable fun x : LayArg => x.2.2.2.2 :=
    Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  have hcols := Computable.fst.comp (Computable.snd.comp (Computable.snd.comp hcd))
  have hz := comp_zipIdx (rowDs_computable.comp (Computable.pair (Computable.list_length.comp hcols)
    (Computable.list_length.comp (Prog.oddLeafD_computable.comp hc))))
  have sx : Computable fun z : LayArg × (RowD × ℕ) => z.1 := Computable.fst
  have hlhs := rowLhsC_computable.comp (Computable.pair sx (Computable.fst.comp Computable.snd))
  have sw : Computable fun w : (LayArg × (RowD × ℕ)) × ℕ => w.1.1 := Computable.fst.comp Computable.fst
  have hN := Computable.fst.comp (Computable.snd.comp sw)
  have hk := Computable.fst.comp (Computable.snd.comp (Computable.snd.comp sw))
  have hwd := Computable.snd.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp sw)))
  have hwc := Computable.fst.comp (Computable.snd.comp (Computable.snd.comp hwd))
  have hM := Computable.fst.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp hwd)))
  have htI := Computable.snd.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp hwd)))
  have hi : Computable fun w : (LayArg × (RowD × ℕ)) × ℕ => w.1.2.2 := Computable.snd.comp (Computable.snd.comp
    Computable.fst)
  have hbase := Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp hN hk) (Computable.const 6)
  have ha := Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp hbase
    (Computable.list_length.comp hwc)) (Primrec.nat_mul.to_comp.comp hi hM)) Computable.snd
  have hb := Primrec.nat_add.to_comp.comp hbase ((Primrec.list_getD 0).to_comp.comp
    ((Primrec.list_getD ([] : List ℕ)).to_comp.comp htI hi) Computable.snd)
  have hM1 := Computable.fst.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp
    (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp sx)))))))
  have hts := comp_map (Primrec.list_range.to_comp.comp hM1) (Computable.pair ha hb).to₂
  have hrow := Computable.pair (Computable.fst.comp hlhs) (Computable.pair (Computable.snd.comp hlhs) hts)
  exact (comp_map hz hrow.to₂).of_eq fun _ => rfl

/-- `cupsC` is computable as a function of the tuple of its arguments. -/
theorem cupsC_computable : Computable fun cc : CycCode => cupsC cc := by
  have hs := Primrec.nat_sub.to_comp.comp (SymPlGH.Algorithm.primrec₂_natPow.to_comp.comp (Computable.const 2)
    (Primrec.succ.to_comp.comp (Computable.fst : Computable fun cc : CycCode => cc.1))) (Computable.const 1)
  exact (Computable.list_cons.comp (Computable.const ((1, 0, 1) : ℕ × ℕ × ℕ)) (Computable.list_cons.comp
    (Computable.pair hs (Computable.const ((1, 0) : ℕ × ℕ))) (Computable.const []))).of_eq fun _ => rfl

/-- **The layout of the column part from codes is computable.** -/
theorem colLayC_computable : Computable fun x : LayArg => colLayC x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 := by
  have hN : Computable fun x : LayArg => x.2.1 := Computable.fst.comp Computable.snd
  have hk : Computable fun x : LayArg => x.2.2.1 := Computable.fst.comp (Computable.snd.comp Computable.snd)
  have hc : Computable fun x : LayArg => x.2.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  have hcd : Computable fun x : LayArg => x.2.2.2.2 :=
    Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  have hNk := Primrec.nat_add.to_comp.comp hN hk
  have hp := SymPlGH.Algorithm.primrec₂_natPow.to_comp.comp (Computable.const 2)
    (Primrec.succ.to_comp.comp (Computable.fst.comp hc))
  have hhead := Computable.pair hNk (Computable.pair (Primrec.nat_add.to_comp.comp hNk (Computable.const 3))
    (Computable.pair (cupsC_computable.comp hc) (Computable.pair (basIdx_computable.comp (Computable.pair hN hk))
      litLC_computable)))
  have hcols := layColsCodes_computable.comp (Computable.pair hN (Computable.pair hk
    (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp hcd)))))
  have hrep := Primrec.list_replicate.to_comp.comp (Primrec.nat_mul.to_comp.comp (Computable.const 2) hp)
    (Computable.const 0)
  have him1 := Computable.pair (Primrec.nat_add.to_comp.comp hNk (Computable.const 4))
    (Computable.const ((1, [], [0, 1]) : ℕ × List ℕ × List ℕ))
  have him2 := Computable.pair (Primrec.nat_add.to_comp.comp hNk (Computable.const 5))
    (Computable.pair (Primrec.nat_sub.to_comp.comp hp (Computable.const 1))
      (Computable.const (([], [1, 0]) : List ℕ × List ℕ)))
  have him := Computable.list_cons.comp him1 (Computable.list_cons.comp him2 (Computable.const []))
  exact (Computable.pair hhead (Computable.pair hcols (Computable.pair hrep (Computable.pair him
    colRowsC_computable)))).of_eq fun _ => rfl

end Comp

end SymPlGH.Decision.Compile.Bal.OddCol
