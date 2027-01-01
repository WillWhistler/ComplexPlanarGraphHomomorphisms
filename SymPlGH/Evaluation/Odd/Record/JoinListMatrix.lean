module

public import SymPlGH.Statement.FieldKernelProgram
public import SymPlGH.Statement.FieldListDotProductProgram
public import SymPlGH.Evaluation.Odd.Phase.PhaseSolveProgram
public import SymPlGH.Complexity.Structured.FramedListEnumerate
public import SymPlGH.Complexity.Structured.FramedListFilter
public import SymPlGH.Complexity.Structured.FramedListDropLast

@[expose] public section

attribute [local simp] Function.swap

/-!
# Matrices as lists of rows: the programs of the join

Lemma 15.24 and Theorem 15.20 (the linear algebra of the join, by elimination by minors or fraction-free elimination
with pivoting).

Programs on matrices over a presented field given as lists of rows, with their values on matrices printed by
`List.ofFn`:

* `rowsDot`: `A Bᵀ`, the dot products of the rows of `A` with the rows of `B` (`rowsDot_ofFn`);
* `transposeBy`: the columns at a list of indices (`transposeBy_ofFn`);
* `conjRows`: the entrywise conjugate;
* `flagIdx`: the flagged columns, in increasing order (`flagIdx_ofFn`);
* `solveSquare`: the solution `Γ⁻¹ b` of a square invertible system, through the system with one appended
  unknown and the row `(0, …, 0, 1)`, which also covers the empty system (`solveSquare_ofFn`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.JoinProg

open SymPlGH SymPlGH.Statement SymPlGH.Statement.FieldSolve SymPlGH.Complexity SymPlGH.Complexity.Structured
open Matrix
open scoped BigOperators

variable {d : ℕ} (P : Presentation d)

local notation "KB" => P.bitEncoding
local notation "KL" => listBitEncoding P.bitEncoding
local notation "KLL" => listBitEncoding (listBitEncoding P.bitEncoding)
local notation "NB" => natBitEncoding
local notation "NL" => listBitEncoding natBitEncoding
local notation "BB" => boolBitEncoding
local notation "UL" => listBitEncoding unitBitEncoding

/-- The dot product of two lists, as computed by `fieldListDotProductProgram`. -/
def dotL (a b : List P.K) : P.K := (a.mapIdx fun i v => v * b[i]?.getD 0).sum

/-- The list dot product of two vectors given as functions is their dot product. -/
theorem dotL_ofFn {n : ℕ} (x y : Fin n → P.K) : dotL P (List.ofFn x) (List.ofFn y) = ∑ i, x i * y i := by
  simp [dotL, List.mapIdx_eq_ofFn, List.sum_ofFn]

/-! ## Products of rows -/

/-- **`A Bᵀ`**: the dot products of the rows of `A` with the rows of `B`. -/
def rowsDot : Program (List (List P.K) × List (List P.K)) (List (List P.K)) (prodBitEncoding KLL KLL) KLL :=
  let inner : Program (List (List P.K) × List P.K) (List P.K) (prodBitEncoding KLL KL) KL :=
    (mapFramedList (P.fieldListDotProductProgram.comp (swapProduct KL KL))).comp
      (attachRetainedToFramedList KL KL)
  (mapFramedList (inner.comp (swapProduct KL KLL))).comp (attachRetainedToFramedList KL KLL)

/-- Running `rowsDot` gives the matrix of dot products of the rows of `A` with the rows of `B`. -/
theorem rowsDot_run (A B : List (List P.K)) :
    (rowsDot P).run (A, B) = A.map fun a => B.map fun b => dotL P a b := by
  simp [rowsDot, dotL, Function.comp_def]

/-- On matrices given as functions, `rowsDot` computes `A Bᵀ`. -/
theorem rowsDot_ofFn {m k n : ℕ} (A : Fin m → Fin n → P.K) (B : Fin k → Fin n → P.K) :
    (rowsDot P).run (List.ofFn fun i => List.ofFn (A i), List.ofFn fun j => List.ofFn (B j)) =
      List.ofFn fun i => List.ofFn fun j => ∑ l, A i l * B j l := by
  rw [rowsDot_run]
  simp [List.map_ofFn, Function.comp_def, dotL_ofFn]

/-! ## Columns -/

/-- The column at an index. -/
def colAt : Program (ℕ × List (List P.K)) (List P.K) (prodBitEncoding NB KLL) KL :=
  (mapFramedList ((selectFramedListGetD P.bitEncoding 0).comp (swapProduct KL NB))).comp
    ((attachRetainedToFramedList KL NB).comp (swapProduct NB KLL))

/-- Running `colAt j` gives column `j` of a list of rows, with zero for missing entries. -/
theorem colAt_run (j : ℕ) (A : List (List P.K)) :
    (colAt P).run (j, A) = A.map fun row => row[j]?.getD 0 := by
  simp [colAt, Function.comp_def]

/-- **The columns at a list of indices.** -/
def transposeBy : Program (List (List P.K) × List ℕ) (List (List P.K)) (prodBitEncoding KLL NL) KLL :=
  (mapFramedList (colAt P)).comp ((attachRetainedToFramedList NB KLL).comp (swapProduct KLL NL))

/-- Running `transposeBy` gives the columns of `A` at the listed indices. -/
theorem transposeBy_run (A : List (List P.K)) (idx : List ℕ) :
    (transposeBy P).run (A, idx) = idx.map fun j => A.map fun row => row[j]?.getD 0 := by
  simp [transposeBy, colAt_run, Function.comp_def]

/-- On a matrix given as a function, `transposeBy` at all column indices computes its transpose. -/
theorem transposeBy_ofFn {m n : ℕ} (A : Fin m → Fin n → P.K) :
    (transposeBy P).run (List.ofFn fun i => List.ofFn (A i), List.ofFn fun j : Fin n => j.val) =
      List.ofFn fun j => List.ofFn fun i => A i j := by
  rw [transposeBy_run]
  simp [List.map_ofFn, Function.comp_def]

/-! ## Conjugation -/

variable (conj : P.K →+* P.K)

/-- The entrywise conjugate of a list of rows. -/
def conjRows : Program (List (List P.K)) (List (List P.K)) KLL KLL :=
  mapFramedList (mapFramedList (Phase.Solve.conjProgram P conj))

/-- Running `conjRows` applies the conjugation to every entry. -/
theorem conjRows_run (A : List (List P.K)) : (conjRows P conj).run A = A.map fun row => row.map conj := by
  simp [conjRows, Phase.Solve.conjProgram_run]

/-- On a matrix given as a function, `conjRows` gives its entrywise conjugate. -/
theorem conjRows_ofFn {m n : ℕ} (A : Fin m → Fin n → P.K) :
    (conjRows P conj).run (List.ofFn fun i => List.ofFn (A i)) = List.ofFn fun i => List.ofFn fun j => conj (A i j) := by
  simp [conjRows_run, List.map_ofFn, Function.comp_def]

/-! ## Flagged columns -/

/-- **The flagged columns**, in increasing order. -/
def flagIdx : Program (List (List P.K) × List Unit) (List ℕ) (prodBitEncoding KLL UL) NL :=
  (mapFramedList (projectFirst NB BB)).comp ((filterFramedList (projectSecond NB BB)).comp
    ((enumerateFramedList BB).comp (columnFlagsProgram P)))

open scoped Classical in
/-- Running `flagIdx` on a matrix gives the indices of its flagged columns, in increasing order. -/
theorem flagIdx_ofFn {m c : ℕ} (B : Matrix (Fin m) (Fin c) P.K) :
    (flagIdx P).run (List.ofFn fun i => List.ofFn (B i), List.replicate c ()) =
      ((List.finRange c).filter fun k => Flagged B k).map Fin.val := by
  simp only [flagIdx, Program.comp_run, columnFlagsProgram_eq_flagged, enumerateFramedList_run,
    filterFramedList_run, mapFramedList_run]
  rw [List.mapIdx_eq_ofFn]
  simp only [List.length_ofFn]
  rw [List.ofFn_eq_map, List.filter_map, List.map_map]
  simp [Function.comp_def]

/-! ## Square systems -/

/-- The system with one appended unknown: the rows of `Γ` followed by `0`, then the row `(0, …, 0, 1)`; the right
side followed by `0`. -/
def augSystem : Program (List (List P.K) × List P.K) ((List (List P.K) × List P.K) × List Unit)
    (prodBitEncoding KLL KL) (fieldSystemBits P) :=
  let gam := projectFirst KLL KL
  let rhs := projectSecond KLL KL
  let zeros : Program (List (List P.K) × List P.K) (List P.K) (prodBitEncoding KLL KL) KL :=
    (Phase.Solve.constLike (e := KL) P.bitEncoding 0).comp gam
  let rows := (appendFramedList KL).comp
    (((mapFramedList (Phase.Solve.appendConst P 0)).comp gam).fanout
      ((singletonFramedList KL).comp ((Phase.Solve.appendConst P 1).comp zeros)))
  let right := (Phase.Solve.appendConst P 0).comp rhs
  let marks := (appendFramedList unitBitEncoding).comp
    (((Phase.Solve.constLike (e := KL) unitBitEncoding ()).comp gam).fanout
      (constant (prodBitEncoding KLL KL) UL [()]))
  (rows.fanout right).fanout marks

/-- Running `augSystem` gives the system `Γ` bordered by a zero column and a final unit row, with right-hand side `b`
extended by zero. -/
theorem augSystem_run (Γ : List (List P.K)) (b : List P.K) :
    (augSystem P).run (Γ, b) =
      ((Γ.map (· ++ [0]) ++ [(Γ.map fun _ => (0 : P.K)) ++ [1]], b ++ [0]), (Γ.map fun _ => ()) ++ [()]) := by
  simp [augSystem, Phase.Solve.appendConst_run, Phase.Solve.constLike_run, appendFramedList_run,
    singletonFramedList_run]

/-- **The solution of a square system** `Γ x = b` through the system with one appended unknown. -/
def solveSquare : Program (List (List P.K) × List P.K) (List P.K) (prodBitEncoding KLL KL) KL :=
  (dropLastFramedList P.bitEncoding).comp ((fieldSolveProgram P).comp (augSystem P))

/-- For an invertible square matrix `Γ`, the solver returns `Γ⁻¹ b`. -/
theorem solveSquare_ofFn {r : ℕ} (Γ : Matrix (Fin r) (Fin r) P.K) (hΓ : IsUnit Γ.det) (b : Fin r → P.K) :
    (solveSquare P).run (List.ofFn fun i => List.ofFn (Γ i), List.ofFn b) = List.ofFn (Γ⁻¹ *ᵥ b) := by
  let A : Matrix (Fin (r + 1)) (Fin (r + 1)) P.K := fun i j =>
    Fin.lastCases (Fin.lastCases 1 fun _ => 0 : Fin (r + 1) → P.K)
      (fun i' => Fin.lastCases 0 fun j' => Γ i' j') i j
  let b' : Fin (r + 1) → P.K := Fin.snoc b 0
  let z : Fin (r + 1) → P.K := Fin.snoc (Γ⁻¹ *ᵥ b) 0
  have hrows : (List.ofFn fun i => List.ofFn (Γ i)).map (· ++ [0]) ++
      [((List.ofFn fun i => List.ofFn (Γ i)).map fun _ => (0 : P.K)) ++ [1]] = List.ofFn fun i => List.ofFn (A i) := by
    rw [List.ofFn_succ_last, List.map_ofFn]
    congr 1
    · refine congrArg List.ofFn (funext fun i => ?_)
      simp only [Function.comp_apply, List.ofFn_succ_last, A, Fin.lastCases_castSucc, Fin.lastCases_last]
    · simp only [A, Fin.lastCases_last, List.ofFn_succ_last, Fin.lastCases_castSucc, List.map_ofFn,
        Function.comp_def]
  have hb : List.ofFn b ++ [0] = List.ofFn b' := by
    rw [List.ofFn_succ_last]
    simp [b']
  have hmarks : ((List.ofFn fun i => List.ofFn (Γ i)).map fun _ => ()) ++ [()] = List.replicate (r + 1) () := by
    simp [List.replicate_succ', List.map_ofFn, Function.comp_def, List.ofFn_const]
  have hz : A *ᵥ z = b' := by
    funext i
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · simp [A, z, b', Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
    · simp only [A, z, b', Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, Fin.lastCases_castSucc,
        Fin.lastCases_last, Fin.snoc_castSucc, Fin.snoc_last, mul_zero, add_zero]
      change (Γ *ᵥ (Γ⁻¹ *ᵥ b)) i' = b i'
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hΓ, Matrix.one_mulVec]
  have hinj : Function.Injective A.mulVec := by
    intro x y hxy
    have hlast : x (Fin.last r) = y (Fin.last r) := by
      have := congrFun hxy (Fin.last r)
      simpa [A, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc] using this
    have hinit : (fun i : Fin r => x i.castSucc) = fun i => y i.castSucc := by
      have hΓi : Function.Injective Γ.mulVec := Matrix.mulVec_injective_iff_isUnit.mpr
        ((Matrix.isUnit_iff_isUnit_det Γ).mpr hΓ)
      refine hΓi (funext fun i' => ?_)
      have := congrFun hxy i'.castSucc
      simpa [A, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc] using this
    funext i
    refine Fin.lastCases hlast (fun i' => congrFun hinit i') i
  simp only [solveSquare, Program.comp_run, augSystem_run, hrows, hb, hmarks]
  rw [fieldSolveProgram_exact P A b' z hz hinj, dropLastFramedList_run]
  rw [List.ofFn_succ_last]
  simp [z]

end SymPlGH.Evaluation.Odd.Record.JoinProg
