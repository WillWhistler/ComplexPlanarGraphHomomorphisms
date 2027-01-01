module

public import SymPlGH.Problem.Tied.TiedTwoWeightFourier
public import SymPlGH.Problem.Mixed.MixedTiedPositiveChart
public import SymPlGH.Problem.Ordered.OrderedPortWalshPairing

/-!
# The complete tied Walsh component over the original field

The rational points determine the positive log chart. The tied
product equations extend in the affine topology, and every tied
two-weight table is a specialization of an independent positive
grid in the same chart.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.IsingProbes

open SymPlGH SymPlGH.TwoSorted SymPlGH.GHStatement
open PlanarHom.Boolean (Cube)
open scoped Classical Matrix BigOperators

variable {d : ℕ} {G : Type}

private theorem logOf_tiedWeightExp (group : Fin d → G) (c : ℝ) (w : G × Bool → ℝ) :
    tiedTwoWeightMatrix group (Real.exp c : ℂ) (fun p => (Real.exp (w p) : ℂ)) =
      Matrix.of (fun x y => (Real.exp ((cubeDisagreementLog
        (c + ∑ i, w (group i,true))
        (fun i => w (group i,false) - w (group i,true))) x y) : ℂ)) := by
  ext x y
  change (Real.exp c : ℂ) * (∏ i, (Real.exp (w (group i,decide (x i = y i))) : ℂ)) =
    (Real.exp ((c + ∑ i, w (group i,true)) + ∑ i, if x i = y i then 0
      else w (group i,false) - w (group i,true)) : ℂ)
  have sumRead : (∑ i, w (group i,true)) +
      (∑ i, if x i = y i then 0 else w (group i,false) - w (group i,true)) =
      ∑ i, w (group i,decide (x i = y i)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases equal : x i = y i <;> simp [equal]
  rw [add_assoc,sumRead,Real.exp_add,Real.exp_sum,Complex.ofReal_mul,Complex.ofReal_prod]

private theorem full_tiedWeightMatrix_mem_of_positiveChart
    (Z : Set (CubeMatrix d ℂ))
    (closed : @IsClosed _ (matrixFrameTopology (Cube d) ℂ) Z)
    (group : Fin d → G)
    (chart : ∀ A : Matrix (Cube d) (Cube d) ℝ,
      (Matrix.of fun x y => (Real.exp (A x y) : ℂ)) ∈ Z ↔
      ∃ c β, (∀ i j, group i = group j → β i = β j) ∧ A = cubeDisagreementLog c β)
    (c : ℂ) (w : G × Bool → ℂ) :
    tiedTwoWeightMatrix group c w ∈ Z := by
  let : TopologicalSpace (CubeMatrix d ℂ) := matrixFrameTopology (Cube d) ℂ
  let I := Option (G × Bool)
  let : TopologicalSpace (I → ℂ) := affinePolynomialTopology I ℂ
  let : TopologicalSpace (Cube d × Cube d → ℂ) := affinePolynomialTopology _ _
  let values : Set ℂ := Set.range (fun n : ℕ => ((n+1 : ℕ) : ℂ))
  let grid : Set (I → ℂ) := Set.univ.pi (fun _ => values)
  have infinite : values.Infinite :=
    Set.infinite_range_of_injective (fun _ _ equal => Nat.succ_injective (Nat.cast_injective equal))
  have dense : Dense grid := dense_affinePolynomialTopology_of_infinite_grid _ (fun _ => infinite)
  let read (p : I → ℂ) : CubeMatrix d ℂ :=
    tiedTwoWeightMatrix group (p none) (fun a => p (some a))
  have continuous : Continuous read := by
    apply continuous_induced_rng.mpr
    let polynomials (xy : Cube d × Cube d) : MvPolynomial I ℂ :=
      MvPolynomial.X none * ∏ i, MvPolynomial.X (some (group i,decide (xy.1 i = xy.2 i)))
    have exactRead : matrixCoordinates ∘ read = polynomialTupleMap polynomials := by
      funext p xy
      simp only [Function.comp_apply,matrixCoordinates,read,tiedTwoWeightMatrix,Matrix.of_apply,
        tiedBinaryWeight,polynomialTupleMap,polynomials,map_mul,map_prod,MvPolynomial.eval_X]
    rw [exactRead]
    exact polynomialTupleMap_continuous _
  have contained : Set.MapsTo read grid Z := by
    intro p member
    have pos (j : I) : ∃ n : ℕ, ((n+1 : ℕ) : ℂ) = p j := member j (Set.mem_univ _)
    choose n same using pos
    let v (j : I) := Real.log (((n j + 1 : ℕ) : ℝ))
    have readV (j : I) : (Real.exp (v j) : ℂ) = p j := by
      rw [show Real.exp (v j) = ((n j + 1 : ℕ) : ℝ) by exact Real.exp_log (by positivity)]
      simpa only [Complex.ofReal_natCast] using same j
    change tiedTwoWeightMatrix group (p none) (fun a => p (some a)) ∈ Z
    rw [← readV none,← show (fun a => (Real.exp (v (some a)) : ℂ)) = _ from funext (fun a => readV (some a)),
      logOf_tiedWeightExp]
    exact (chart _).mpr ⟨_,_,fun i j tie => by rw [tie],rfl⟩
  let point : I → ℂ := fun v => v.elim c w
  exact contained.closure_left continuous closed (dense point)

variable {K : Type} [Field K] [CharZero K]

/-- Classification in the fielded component, including zero
and singular tables, deduced from a tied chart of positive points. -/
theorem exactComponent_iff_tiedFourier_of_positiveLogChart
    (f : K →+* ℂ) (Y : Set (CubeMatrix d K))
    (closed : @IsClosed _ (matrixFrameTopology (Cube d) K) Y)
    (dense : @closure _ (matrixFrameTopology (Cube d) K)
      {A ∈ Y | IsPositiveRationalMatrix A} = Y)
    (group : Fin d → G)
    (chart : ∀ A : Matrix (Cube d) (Cube d) ℝ,
      (Matrix.of fun x y => (Real.exp (A x y) : ℂ)) ∈ complexMatrixClosure f Y ↔
      ∃ c β, (∀ i j, group i = group j → β i = β j) ∧ A = cubeDisagreementLog c β)
    (A : CubeMatrix d K) : A ∈ Y ↔ IsTiedProductDiagonal group (binaryFourier A) := by
  let : TopologicalSpace (CubeMatrix d ℂ) := matrixFrameTopology (Cube d) ℂ
  constructor
  · intro member
    have embedded := map_mem_complexMatrixClosure f member
    rw [complexMatrixClosure_eq_positiveRationalClosure f Y dense] at embedded
    have source : (fun A : CubeMatrix d K => A.map f) '' {B ∈ Y | IsPositiveRationalMatrix B} ⊆
        {C : CubeMatrix d ℂ | IsTiedProductDiagonal group (binaryFourier C)} := by
      rintro _ ⟨B,⟨hB,rat⟩,rfl⟩
      choose R Rpos Rread using rat
      let L : Matrix (Cube d) (Cube d) ℝ := Matrix.of fun x y => Real.log (R x y : ℝ)
      have eq : (Matrix.of fun x y => (Real.exp (L x y) : ℂ)) = B.map f := by
        ext x y
        change (Real.exp (Real.log (R x y : ℝ)) : ℂ) = f (B x y)
        rw [Real.exp_log (by exact_mod_cast Rpos x y),Complex.ofReal_ratCast,← Rread x y,map_ratCast]
      have inZ : (Matrix.of fun x y => (Real.exp (L x y) : ℂ)) ∈ complexMatrixClosure f Y :=
        eq.symm ▸ map_mem_complexMatrixClosure f hB
      obtain ⟨c,β,tied,form⟩ := (chart L).mp inZ
      obtain ⟨θ,factor⟩ := (Function.factorsThrough_iff β).mp tied
      let w (p : G × Bool) : ℝ := if p.2 then 0 else θ p.1
      have exactB : B.map f = tiedTwoWeightMatrix group (Real.exp c : ℂ)
          (fun p => (Real.exp (w p) : ℂ)) := by
        rw [← eq,logOf_tiedWeightExp,form,factor]
        simp only [w, ↓reduceIte, Bool.false_eq_true, Finset.sum_const_zero,add_zero,sub_zero,
          Function.comp_def]
      change IsTiedProductDiagonal group (binaryFourier (B.map f))
      rw [exactB]
      exact isTiedProductDiagonal_binaryFourier_tiedTwoWeightMatrix _ _ _
    have result : IsTiedProductDiagonal group (binaryFourier (A.map f)) :=
      closure_minimal source (isClosed_isTiedProductDiagonal_fourier group) embedded
    rw [binaryFourier_map] at result
    exact isTiedProductDiagonal_of_map f group _ result
  · intro tied
    obtain ⟨c,w,rfl⟩ := exists_twoWeightMatrix_of_isTiedProductDiagonal_fourier group A tied
    apply mem_of_map_mem_complexMatrixClosure f closed
    have exactA : (tiedTwoWeightMatrix group c w).map f =
        tiedTwoWeightMatrix group (f c) (fun a => f (w a)) := by
      ext x y
      change f (c * tiedBinaryWeight group w x y) =
        f c * tiedBinaryWeight group (fun a => f (w a)) x y
      rw [map_mul]
      exact congrArg (f c * ·) (map_tiedBinaryWeight f.toMonoidHom group w x y)
    rw [exactA]
    exact full_tiedWeightMatrix_mem_of_positiveChart _ isClosed_closure group chart _ _

end SymPlGH.IsingProbes
