module

public import SymPlGH.Bridge.Rational.RationalGaussianUniqueLastPivotFinite
public import SymPlGH.Statement.CoefficientFieldEmbedding
public import SymPlGH.Statement.FieldInverseProgram
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.FramedListFlatten
public import SymPlGH.Complexity.Structured.FixedProgramList
public import SymPlGH.Complexity.Structured.FixedRationalCircuit

/-!
# A uniquely determined coordinate of a linear system over a presented field

Lemma 15.24: elimination by minors, or fraction-free elimination with pivoting, keeps intermediate
systems within the same polynomial bound; Gram inversion and the choice of independent columns are
linear algebra of polynomial size on numbers of polynomial height, by the determinant bound in the
fixed field; and in the systems for `P_0` and `Q_0` only some coordinates are determined.

For a fixed presented number field `K` of dimension `D` over `ℚ`, a system `A z = b` over `K` with
`n + 1` unknowns is the rational system in the `(n + 1) D` coordinates of the unknowns, whose rows
are the `D` coordinates of the equations (the regular representation). If every solution has the
same last unknown, every rational solution has the same coordinates there; putting one of them in
the last rational column and reading it with the Gaussian readout
(`rationalGaussianLastCoordinateProgram_exact_of_unique`), once per coordinate, gives the last
unknown. The preceding columns may be dependent.

* `fieldLastCoordinateProgram P`: the program, on `((rows of A, b), markers)`.
* `fieldLastCoordinateProgram_exact`: its value is the last unknown whenever the system is solvable
  and its solutions share that unknown.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Statement.FieldSolve

open SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Bridge SymPlGH.Core
open scoped BigOperators

variable {d : ℕ} (P : Presentation d)

/-- The rational encoding of a field system with its unknown markers. -/
abbrev fieldSystemBits : BitEncoding ((List (List P.K) × List P.K) × List Unit) :=
  prodBitEncoding
    (prodBitEncoding (listBitEncoding (listBitEncoding P.bitEncoding)) (listBitEncoding P.bitEncoding))
    (listBitEncoding unitBitEncoding)

/-- The block of one entry `a` in the rational row of coordinate `k'`: the coordinates `k'` of
`a e_{σ l}` for the basis vectors in the order `σ`. -/
def entryBlockProgram (σ : Equiv.Perm (Fin P.dimension)) (k' : Fin P.dimension) :
    Program P.K (List ℚ) P.bitEncoding (listBitEncoding ratBitEncoding) :=
  listFixedPrograms P.bitEncoding ratBitEncoding
    (List.ofFn fun l => rationalLinearCoordinateProgram P P
      (LinearMap.mulRight ℚ (P.basisVector (σ l))) k')

/-- Running `entryBlockProgram` on `a` returns `List.ofFn fun l => P.coordinates (a * P.basisVector
    (σ l)) k'`. -/
theorem entryBlockProgram_run (σ : Equiv.Perm (Fin P.dimension)) (k' : Fin P.dimension) (a : P.K) :
    (entryBlockProgram P σ k').run a =
      List.ofFn fun l => P.coordinates (a * P.basisVector (σ l)) k' := by
  simp [entryBlockProgram, List.map_ofFn, Function.comp_def]

/-- The rational row of coordinate `k'` of one equation. -/
def rowProgram (σ : Equiv.Perm (Fin P.dimension)) (k' : Fin P.dimension) :
    Program (List P.K) (List ℚ) (listBitEncoding P.bitEncoding) (listBitEncoding ratBitEncoding) :=
  (flattenFramedList ratBitEncoding).comp (mapFramedList (entryBlockProgram P σ k'))

/-- The `D` rational rows of one equation. -/
def rowsProgram (σ : Equiv.Perm (Fin P.dimension)) :
    Program (List P.K) (List (List ℚ)) (listBitEncoding P.bitEncoding)
      (listBitEncoding (listBitEncoding ratBitEncoding)) :=
  listFixedPrograms (listBitEncoding P.bitEncoding) (listBitEncoding ratBitEncoding)
    (List.ofFn fun k' => rowProgram P σ k')

/-- The rational coefficient rows of the system. -/
def coefficientProgram (σ : Equiv.Perm (Fin P.dimension)) :
    Program (List (List P.K)) (List (List ℚ)) (listBitEncoding (listBitEncoding P.bitEncoding))
      (listBitEncoding (listBitEncoding ratBitEncoding)) :=
  (flattenFramedList (listBitEncoding ratBitEncoding)).comp (mapFramedList (rowsProgram P σ))

/-- The rational right-hand side: the coordinates of each entry. -/
def rhsProgram :
    Program (List P.K) (List ℚ) (listBitEncoding P.bitEncoding) (listBitEncoding ratBitEncoding) :=
  (flattenFramedList ratBitEncoding).comp
    (mapFramedList (listFixedPrograms P.bitEncoding ratBitEncoding
      (List.ofFn fun k' => P.coordinateReadProgram k')))

/-- `D` rational markers per unknown. -/
def markerProgram :
    Program (List Unit) (List Unit) (listBitEncoding unitBitEncoding)
      (listBitEncoding unitBitEncoding) :=
  (flattenFramedList unitBitEncoding).comp
    (mapFramedList (constant unitBitEncoding (listBitEncoding unitBitEncoding)
      (List.replicate P.dimension ())))

/-- The rational system in the coordinates ordered by `σ`. -/
def rationalSystemProgram (σ : Equiv.Perm (Fin P.dimension)) :
    Program ((List (List P.K) × List P.K) × List Unit) ((List (List ℚ) × List ℚ) × List Unit)
      (fieldSystemBits P)
      (prodBitEncoding
        (prodBitEncoding (listBitEncoding (listBitEncoding ratBitEncoding))
          (listBitEncoding ratBitEncoding))
        (listBitEncoding unitBitEncoding)) :=
  ((coefficientProgram P σ).parallel (rhsProgram P)).parallel (markerProgram P)

/-- The permutation putting the coordinate `k` last. -/
def lastSwap (k : Fin P.dimension) : Equiv.Perm (Fin P.dimension) :=
  Equiv.swap k ⟨P.dimension - 1, by have := k.isLt; omega⟩

/-- The coordinate `k` of the last unknown. -/
def lastCoordinateProgram (k : Fin P.dimension) :
    Program ((List (List P.K) × List P.K) × List Unit) ℚ (fieldSystemBits P) ratBitEncoding :=
  rationalGaussianLastCoordinateProgram.comp (rationalSystemProgram P (lastSwap P k))

/-- **The last unknown of a linear system over the presented field.** -/
def fieldLastCoordinateProgram :
    Program ((List (List P.K) × List P.K) × List Unit) P.K (fieldSystemBits P) P.bitEncoding := by
  let raw := vectorFixedRationalPrograms (fieldSystemBits P) P.dimension (lastCoordinateProgram P)
  exact {
    run := fun input => P.coordinates.symm (raw.run input)
    outputSize := PolynomialOutputSize.transport_encoding
      (id : _ → _) (fun input => P.coordinates.symm (raw.run input))
      (by intro input; rfl)
      (by
        intro input
        change (rationalVectorEncoding P.dimension).encode (raw.run input) =
          (rationalVectorEncoding P.dimension).encode
            (P.coordinates (P.coordinates.symm (raw.run input)))
        rw [LinearEquiv.apply_symm_apply])
      raw.outputSize
    polytime := PolytimeComputable.transport_encoding
      (id : _ → _) (fun input => P.coordinates.symm (raw.run input))
      (by intro input; rfl)
      (by
        intro input
        change (rationalVectorEncoding P.dimension).encode (raw.run input) =
          (rationalVectorEncoding P.dimension).encode
            (P.coordinates (P.coordinates.symm (raw.run input)))
        rw [LinearEquiv.apply_symm_apply])
      raw.polytime }

/-- Running `fieldLastCoordinateProgram` on `input` returns `P.coordinates.symm fun k =>
    (lastCoordinateProgram P k).run input`. -/
theorem fieldLastCoordinateProgram_run (input : (List (List P.K) × List P.K) × List Unit) :
    (fieldLastCoordinateProgram P).run input =
      P.coordinates.symm fun k => (lastCoordinateProgram P k).run input :=
  rfl

/-! ## Correctness -/

section Correct

variable {m n : ℕ}

/-- Basis vectors have unit coordinates. -/
theorem coordinates_basisVector (j : Fin P.dimension) :
    P.coordinates (P.basisVector j) = Pi.single j 1 := by
  simp [Presentation.basisVector, Module.Basis.ofEquivFun]

/-- A vector is the combination of basis vectors with its coordinates. -/
theorem sum_coordinates_smul_basisVector (σ : Equiv.Perm (Fin P.dimension)) (v : P.K) :
    ∑ l, P.coordinates v (σ l) • P.basisVector (σ l) = v := by
  rw [Equiv.sum_comp σ (fun l => P.coordinates v l • P.basisVector l)]
  apply P.coordinates.injective
  ext i
  simp [map_sum, coordinates_basisVector, Pi.single_apply]

/-- The coordinates of a combination of basis vectors are its coefficients. -/
theorem coordinates_sum_smul_basisVector (σ : Equiv.Perm (Fin P.dimension))
    (c : Fin P.dimension → ℚ) (l : Fin P.dimension) :
    P.coordinates (∑ l', c l' • P.basisVector (σ l')) (σ l) = c l := by
  simp [map_sum, coordinates_basisVector, Pi.single_apply, σ.injective.eq_iff]

/-- The index of the pair `(i, j)` in the blocks of `List.ofFn_mul`. -/
theorem finProdFinEquiv_symm_mk {a b : ℕ} (i : Fin a) (j : Fin b) (h : i.val * b + j.val < a * b) :
    finProdFinEquiv.symm (⟨i.val * b + j.val, h⟩ : Fin (a * b)) = (i, j) := by
  rw [Equiv.symm_apply_eq]
  ext
  simp [finProdFinEquiv]
  ring

/-- The rational coefficient matrix in the coordinates ordered by `σ`. -/
def ratMatrix (σ : Equiv.Perm (Fin P.dimension)) (A : Matrix (Fin m) (Fin (n + 1)) P.K) :
    Matrix (Fin (m * P.dimension)) (Fin ((n + 1) * P.dimension)) ℚ :=
  fun r c =>
    P.coordinates (A (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm c).1 *
      P.basisVector (σ (finProdFinEquiv.symm c).2)) (finProdFinEquiv.symm r).2

/-- The rational right-hand side. -/
def ratRhs (b : Fin m → P.K) : Fin (m * P.dimension) → ℚ :=
  fun r => P.coordinates (b (finProdFinEquiv.symm r).1) (finProdFinEquiv.symm r).2

/-- The coefficient program computes the rational coefficient matrix. -/
theorem coefficientProgram_run (σ : Equiv.Perm (Fin P.dimension))
    (A : Matrix (Fin m) (Fin (n + 1)) P.K) :
    (coefficientProgram P σ).run (List.ofFn fun i => List.ofFn (A i)) =
      List.ofFn fun r => List.ofFn (ratMatrix P σ A r) := by
  rw [List.ofFn_mul (m := m) (n := P.dimension)]
  simp only [coefficientProgram, rowsProgram, rowProgram, Program.comp_run, mapFramedList_run,
    flattenFramedList_run, listFixedPrograms_run, List.map_ofFn, Function.comp_def,
    entryBlockProgram_run]
  congr 1
  refine List.ofFn_inj.mpr (funext fun i => List.ofFn_inj.mpr (funext fun k' => ?_))
  rw [List.ofFn_mul (m := n + 1) (n := P.dimension)]
  congr 1
  refine List.ofFn_inj.mpr (funext fun j => List.ofFn_inj.mpr (funext fun l => ?_))
  simp only [ratMatrix, finProdFinEquiv_symm_mk]

/-- The right hand side program computes the rational right hand side. -/
theorem rhsProgram_run (b : Fin m → P.K) :
    (rhsProgram P).run (List.ofFn b) = List.ofFn (ratRhs P b) := by
  rw [List.ofFn_mul (m := m) (n := P.dimension)]
  simp only [rhsProgram, Program.comp_run, mapFramedList_run, flattenFramedList_run,
    listFixedPrograms_run, List.map_ofFn, Function.comp_def, Presentation.coordinateReadProgram_run]
  congr 1
  refine List.ofFn_inj.mpr (funext fun i => List.ofFn_inj.mpr (funext fun k' => ?_))
  simp only [ratRhs, finProdFinEquiv_symm_mk]

/-- The marker program multiplies the marker count by the field dimension. -/
theorem markerProgram_run (n : ℕ) :
    (markerProgram P).run (List.replicate n ()) = List.replicate (n * P.dimension) () := by
  simp only [markerProgram, Program.comp_run, mapFramedList_run, flattenFramedList_run,
    List.map_replicate, constant_run]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, ih, Nat.succ_mul, Nat.add_comm, List.replicate_add]

/-- The unknowns of `K` from a rational vector in the coordinates ordered by `σ`. -/
def fieldOfRat (σ : Equiv.Perm (Fin P.dimension)) (y : Fin ((n + 1) * P.dimension) → ℚ)
    (j : Fin (n + 1)) : P.K :=
  ∑ l, y (finProdFinEquiv (j, l)) • P.basisVector (σ l)

/-- A rational vector solves the rational system of `(A, b)` exactly when its field vector solves
    `A x = b`. -/
theorem rationalSystem_iff (σ : Equiv.Perm (Fin P.dimension))
    (A : Matrix (Fin m) (Fin (n + 1)) P.K) (b : Fin m → P.K)
    (y : Fin ((n + 1) * P.dimension) → ℚ) :
    RationalSystem (ratMatrix P σ A) (ratRhs P b) y ↔ A.mulVec (fieldOfRat P σ y) = b := by
  have key : ∀ r, rationalRowDot (ratMatrix P σ A) y r =
      P.coordinates (A.mulVec (fieldOfRat P σ y) (finProdFinEquiv.symm r).1)
        (finProdFinEquiv.symm r).2 := by
    intro r
    simp only [rationalRowDot, ratMatrix, Matrix.mulVec, dotProduct, fieldOfRat, Finset.mul_sum,
      mul_smul_comm, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    simp only [Equiv.symm_apply_apply]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  constructor
  · intro h
    funext i
    apply P.coordinates.injective
    funext k'
    have := h (finProdFinEquiv (i, k'))
    rw [key, Equiv.symm_apply_apply] at this
    simpa [ratRhs] using this
  · intro h r
    rw [key, h]
    rfl

/-- The rational vector of `K`-unknowns in the coordinates ordered by `σ`. -/
def ratOfField (σ : Equiv.Perm (Fin P.dimension)) (z : Fin (n + 1) → P.K) :
    Fin ((n + 1) * P.dimension) → ℚ :=
  fun c => P.coordinates (z (finProdFinEquiv.symm c).1) (σ (finProdFinEquiv.symm c).2)

/-- Converting a field vector to rational coordinates and back returns it. -/
theorem fieldOfRat_ratOfField (σ : Equiv.Perm (Fin P.dimension)) (z : Fin (n + 1) → P.K) :
    fieldOfRat P σ (ratOfField P σ z) = z := by
  funext j
  simp only [fieldOfRat, ratOfField, Equiv.symm_apply_apply]
  exact sum_coordinates_smul_basisVector P σ (z j)

/-- Each rational coordinate is the corresponding coordinate of the field vector. -/
theorem ratAt_fieldOfRat (σ : Equiv.Perm (Fin P.dimension)) (y : Fin ((n + 1) * P.dimension) → ℚ)
    (j : Fin (n + 1)) (l : Fin P.dimension) :
    y (finProdFinEquiv (j, l)) = P.coordinates (fieldOfRat P σ y j) (σ l) := by
  rw [fieldOfRat, coordinates_sum_smul_basisVector]

/-- The coordinate `k` of the last unknown is read by the Gaussian readout. -/
theorem lastCoordinateProgram_exact (k : Fin P.dimension)
    (A : Matrix (Fin m) (Fin (n + 1)) P.K) (b : Fin m → P.K) (z : Fin (n + 1) → P.K)
    (hz : A.mulVec z = b)
    (hunique : ∀ y : Fin (n + 1) → P.K, A.mulVec y = b → y (Fin.last n) = z (Fin.last n)) :
    (lastCoordinateProgram P k).run
        ((List.ofFn fun i => List.ofFn (A i), List.ofFn b), List.replicate (n + 1) ()) =
      P.coordinates (z (Fin.last n)) k := by
  have hD : 0 < P.dimension := by have := k.isLt; omega
  set σ := lastSwap P k
  obtain ⟨N, hN⟩ : ∃ N, (n + 1) * P.dimension = N + 1 :=
    ⟨(n + 1) * P.dimension - 1, by
      have : 0 < (n + 1) * P.dimension := Nat.mul_pos (by omega) hD
      omega⟩
  let A' : Matrix (Fin (m * P.dimension)) (Fin (N + 1)) ℚ :=
    fun r c => ratMatrix P σ A r (Fin.cast hN.symm c)
  let y0 : Fin (N + 1) → ℚ := fun c => ratOfField P σ z (Fin.cast hN.symm c)
  have hsys : ∀ y : Fin (N + 1) → ℚ, RationalSystem A' (ratRhs P b) y ↔
      RationalSystem (ratMatrix P σ A) (ratRhs P b) (fun c => y (Fin.cast hN c)) := by
    intro y
    simp only [RationalSystem, rationalRowDot, A']
    refine forall_congr' fun r => ?_
    rw [← Equiv.sum_comp (finCongr hN)]
    simp [finCongr]
  have hlast : Fin.cast hN.symm (Fin.last N) =
      finProdFinEquiv (Fin.last n, (⟨P.dimension - 1, by omega⟩ : Fin P.dimension)) := by
    ext
    simp [finProdFinEquiv]
    have h1 : (n + 1) * P.dimension = n * P.dimension + P.dimension := by ring
    have h2 : n * P.dimension = P.dimension * n := by ring
    omega
  have hσ : σ ⟨P.dimension - 1, by omega⟩ = k := by
    simp [σ, lastSwap]
  have hy0 : RationalSystem A' (ratRhs P b) y0 := by
    rw [hsys]
    have : (fun c => y0 (Fin.cast hN c)) = ratOfField P σ z := by
      funext c; simp [y0]
    rw [this, rationalSystem_iff, fieldOfRat_ratOfField, hz]
  have huniq : ∀ y : Fin (N + 1) → ℚ, RationalSystem A' (ratRhs P b) y →
      y (Fin.last N) = y0 (Fin.last N) := by
    intro y hy
    rw [hsys, rationalSystem_iff] at hy
    have e := hunique _ hy
    have h1 : y (Fin.last N) = (fun c => y (Fin.cast hN c))
        (finProdFinEquiv (Fin.last n, (⟨P.dimension - 1, by omega⟩ : Fin P.dimension))) := by
      simp only [← hlast, Fin.cast_cast, Fin.cast_eq_self]
    have h2 := ratAt_fieldOfRat P σ (fun c => y (Fin.cast hN c)) (Fin.last n)
      (⟨P.dimension - 1, by omega⟩ : Fin P.dimension)
    refine h1.trans (h2.trans ?_)
    rw [e]
    simp only [y0, hlast, ratOfField, Equiv.symm_apply_apply]
  have hrun := rationalGaussianLastCoordinateProgram_exact_of_unique A' (ratRhs P b) y0 hy0 huniq
  have hlist : (rationalSystemProgram P σ).run
      ((List.ofFn fun i => List.ofFn (A i), List.ofFn b), List.replicate (n + 1) ()) =
      ((List.ofFn fun r => List.ofFn (A' r), List.ofFn (ratRhs P b)),
        List.replicate (N + 1) ()) := by
    simp only [rationalSystemProgram, Program.parallel_run, coefficientProgram_run, rhsProgram_run,
      markerProgram_run, hN]
    rfl
  show rationalGaussianLastCoordinateProgram.run ((rationalSystemProgram P σ).run _) = _
  rw [hlist, hrun]
  simp only [y0, hlast, ratOfField, Equiv.symm_apply_apply, hσ]

/-- **The last unknown of a solvable system whose solutions share it.** -/
theorem fieldLastCoordinateProgram_exact
    (A : Matrix (Fin m) (Fin (n + 1)) P.K) (b : Fin m → P.K) (z : Fin (n + 1) → P.K)
    (hz : A.mulVec z = b)
    (hunique : ∀ y : Fin (n + 1) → P.K, A.mulVec y = b → y (Fin.last n) = z (Fin.last n)) :
    (fieldLastCoordinateProgram P).run
        ((List.ofFn fun i => List.ofFn (A i), List.ofFn b), List.replicate (n + 1) ()) =
      z (Fin.last n) := by
  rw [fieldLastCoordinateProgram_run]
  have : (fun k => (lastCoordinateProgram P k).run
      ((List.ofFn fun i => List.ofFn (A i), List.ofFn b), List.replicate (n + 1) ())) =
      P.coordinates (z (Fin.last n)) := by
    funext k
    exact lastCoordinateProgram_exact P k A b z hz hunique
  rw [this, LinearEquiv.symm_apply_apply]

end Correct

end SymPlGH.Statement.FieldSolve
