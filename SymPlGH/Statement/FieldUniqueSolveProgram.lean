module

public import SymPlGH.Statement.FieldFeasibleProgram
public import SymPlGH.Bridge.Rational.RationalGaussianIndependentColumnWitnessFinite
public import SymPlGH.Complexity.Structured.FramedFixedWidthGridReshape

/-!
# The solution of a linear system with independent columns over a presented field

See Lemma 15.24: for the join, with `B` independent spanning columns of `V` and `G=B^*B`, elimination by
minors or fraction-free elimination with pivoting keeps intermediate systems within the same polynomial bound; the
orthogonal projection in the child span is computed through its Gram matrix, and Gram inversion and the choice of
independent columns are linear algebra of polynomial size on numbers of polynomial height, by the determinant bound
in the fixed field.

If the columns of `A` over a presented field are independent, so are the columns of its regular
representation over `ℚ`. The rational witness printer then returns the unique rational
solution, and its coordinates, read in groups of `D`, are the solution over the field.

* `fieldSolveProgram P`: the program, on `((rows of A, b), markers)`.
* `fieldSolveProgram_exact`: its value is the solution whenever the columns are independent and the
  system is solvable.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Statement.FieldSolve

open SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Bridge SymPlGH.Core
open scoped BigOperators

variable {d : ℕ} (P : Presentation d)

local notation "QL" => listBitEncoding ratBitEncoding

/-- A field element from the list of its coordinates. -/
def groupToFieldProgram : Program (List ℚ) P.K QL P.bitEncoding := by
  let raw := vectorFixedRationalPrograms QL P.dimension fun l =>
    (selectFramedListGetD ratBitEncoding 0).comp
      ((constant QL natBitEncoding l.val).fanout (Program.identity QL))
  exact {
    run := fun xs => P.coordinates.symm (raw.run xs)
    outputSize := PolynomialOutputSize.transport_encoding
      (id : _ → _) (fun xs => P.coordinates.symm (raw.run xs))
      (by intro xs; rfl)
      (by
        intro xs
        change (rationalVectorEncoding P.dimension).encode (raw.run xs) =
          (rationalVectorEncoding P.dimension).encode
            (P.coordinates (P.coordinates.symm (raw.run xs)))
        rw [LinearEquiv.apply_symm_apply])
      raw.outputSize
    polytime := PolytimeComputable.transport_encoding
      (id : _ → _) (fun xs => P.coordinates.symm (raw.run xs))
      (by intro xs; rfl)
      (by
        intro xs
        change (rationalVectorEncoding P.dimension).encode (raw.run xs) =
          (rationalVectorEncoding P.dimension).encode
            (P.coordinates (P.coordinates.symm (raw.run xs)))
        rw [LinearEquiv.apply_symm_apply])
      raw.polytime }

/-- Reading a coordinate list back gives the field element. -/
theorem groupToFieldProgram_ofFn (v : P.K) :
    (groupToFieldProgram P).run (List.ofFn (P.coordinates v)) = v := by
  change P.coordinates.symm (fun l => (List.ofFn (P.coordinates v))[l.val]?.getD 0) = v
  rw [LinearEquiv.symm_apply_eq]
  funext l
  simp

/-- **The solution of a system with independent columns.** -/
def fieldSolveProgram :
    Program ((List (List P.K) × List P.K) × List Unit) (List P.K) (fieldSystemBits P)
      (listBitEncoding P.bitEncoding) := by
  let rat := rationalGaussianIndependentColumnWitnessProgram.comp (rationalSystemProgram P 1)
  let markers := projectSecond
    (prodBitEncoding (listBitEncoding (listBitEncoding P.bitEncoding)) (listBitEncoding P.bitEncoding))
    (listBitEncoding unitBitEncoding)
  let width := constant (fieldSystemBits P) (listBitEncoding unitBitEncoding)
    (List.replicate P.dimension ())
  let groups := (framedFixedWidthGridReshape unitBitEncoding unitBitEncoding ratBitEncoding).comp
    ((markers.fanout width).fanout rat)
  exact (mapFramedList (groupToFieldProgram P)).comp groups

/-- For an injective system with solution `z`, the solve program returns `z`. -/
theorem fieldSolveProgram_exact {m n : ℕ} (A : Matrix (Fin m) (Fin (n + 1)) P.K) (b : Fin m → P.K)
    (z : Fin (n + 1) → P.K) (hz : A.mulVec z = b) (hinj : Function.Injective A.mulVec) :
    (fieldSolveProgram P).run
        ((List.ofFn fun i => List.ofFn (A i), List.ofFn b), List.replicate (n + 1) ()) =
      List.ofFn z := by
  have hlist : (rationalSystemProgram P 1).run
      ((List.ofFn fun i => List.ofFn (A i), List.ofFn b), List.replicate (n + 1) ()) =
      ((List.ofFn fun r => List.ofFn (ratMatrix P 1 A r), List.ofFn (ratRhs P b)),
        List.replicate ((n + 1) * P.dimension) ()) := by
    simp only [rationalSystemProgram, Program.parallel_run, coefficientProgram_run, rhsProgram_run,
      markerProgram_run]
  have hindep : LinearIndependent ℚ (ratMatrix P 1 A).col := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsys : RationalSystem (ratMatrix P 1 A) (ratRhs P (0 : Fin m → P.K)) g := by
      intro r
      have := congrFun hg r
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply, Pi.zero_apply] at this
      simp only [rationalRowDot, ratRhs, Pi.zero_apply, map_zero]
      rw [← this]
      exact Finset.sum_congr rfl fun c _ => mul_comm _ _
    have h0 := (rationalSystem_iff P 1 A 0 g).mp hsys
    have hf : fieldOfRat P 1 g = 0 := hinj (h0.trans (Matrix.mulVec_zero A).symm)
    intro c
    obtain ⟨⟨j, l⟩, rfl⟩ := finProdFinEquiv.surjective c
    rw [ratAt_fieldOfRat P 1 g j l, hf]
    simp
  have hsol : RationalSystem (ratMatrix P 1 A) (ratRhs P b) (ratOfField P 1 z) := by
    rw [rationalSystem_iff, fieldOfRat_ratOfField, hz]
  have hrat := rationalGaussianIndependentColumnWitnessProgram_finite (ratMatrix P 1 A) (ratRhs P b)
    hindep (ratOfField P 1 z) (by
      funext r
      simpa [Matrix.mulVec, dotProduct, rationalRowDot] using hsol r)
  have hflat : List.ofFn (ratOfField P 1 z) =
      (List.ofFn fun j : Fin (n + 1) => List.ofFn fun l : Fin P.dimension =>
        P.coordinates (z j) l).flatten := by
    rw [List.ofFn_mul]
    congr 1
    refine congrArg List.ofFn (funext fun j => congrArg List.ofFn (funext fun l => ?_))
    simp only [ratOfField]
    rw [finProdFinEquiv_symm_mk]
    rfl
  simp only [fieldSolveProgram, Program.comp_run, Program.fanout_run, mapFramedList_run,
    projectSecond_run, constant_run]
  rw [hlist, hrat, hflat, framedFixedWidthGridReshape_complete]
  · simp only [List.map_ofFn, Function.comp_def]
    refine congrArg List.ofFn (funext fun j => ?_)
    exact groupToFieldProgram_ofFn P (z j)
  · simp
  · intro row hrow
    simp only [List.mem_ofFn] at hrow
    obtain ⟨j, rfl⟩ := hrow
    simp

end SymPlGH.Statement.FieldSolve
