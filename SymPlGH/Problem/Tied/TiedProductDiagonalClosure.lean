module

public import SymPlGH.Problem.Tied.TiedFrameDiagonalTest
public import SymPlGH.Problem.Ising.IsingProductDiagonalClosure
public import SymPlGH.Problem.AllOnesComponentGenerators
public import SymPlGH.Core.Finite.FiniteProductFactorProportional

/-!
# Polynomial conditions for tied product diagonals

Product diagonals have one factor at each axis. Invariance
under transposing any two axes of a tie says exactly that their
factors are proportional. The proportionality constants can
be collected into the overall scalar.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.IsingProbes

open SymPlGH SymPlGH.TwoSorted
open PlanarHom.Boolean (Cube)
open scoped Classical Matrix BigOperators

variable {d : ℕ} {G K : Type} [Field K]

/-- The tied condition is ordinary product form and literal
invariance under swaps of equal-group axes. -/
theorem isTiedProductDiagonal_iff_swapInvariant (group : Fin d → G) (A : CubeMatrix d K) :
    IsTiedProductDiagonal group A ↔ IsProductDiagonal A ∧
      ∀ i j, group i = group j → ∀ x : Cube d,
        A x x = A (x ∘ Equiv.swap i j) (x ∘ Equiv.swap i j) := by
  constructor
  · rintro ⟨c,f,rfl⟩
    refine ⟨⟨_,⟨c,fun i => f (group i),fun _ => rfl⟩,rfl⟩,?_⟩
    intro i j related x
    simp only [Matrix.diagonal_apply_eq, Function.comp_apply]
    apply congrArg (c * ·)
    let swap := Equiv.swap i j
    have preserves (a : Fin d) : group (swap a) = group a := by
      by_cases hi : a = i
      · subst a
        simp [swap,related]
      by_cases hj : a = j
      · subst a
        simp [swap,related]
      rw [show swap a = a from Equiv.swap_apply_of_ne_of_ne hi hj]
    calc
      _ = ∏ a, f (group (swap a)) (x (swap a)) := (Equiv.prod_comp swap (fun a => f (group a) (x a))).symm
      _ = _ := Finset.prod_congr rfl (fun a _ => by rw [preserves a])
  · rintro ⟨⟨u,⟨c,f,read⟩,rfl⟩,swapInvariant⟩
    by_cases zero : u = 0
    · exact ⟨0,fun _ _ => 1,by simp only [zero,zero_mul]; rfl⟩
    obtain ⟨base,live⟩ : ∃ x, u x ≠ 0 := Function.ne_iff.mp zero
    have nonzero : c * (∏ i, f i (base i)) ≠ 0 := by rwa [← read]
    have proportional (i j : Fin d) (same : group i = group j) :
        ∃ k : Kˣ, ∀ b, f i b = (k : K) * f j b := by
      let e := Equiv.swap i j
      have equal (x : Cube d) : c * (∏ a, f a (x a)) = c * ∏ a, f (e a) (x a) := by
        have compared := swapInvariant i j same x
        simp only [Matrix.diagonal_apply_eq,read] at compared
        rw [compared]
        apply congrArg (c * ·)
        simpa only [Function.comp_apply,e,Equiv.swap_apply_self] using
          (Equiv.prod_comp e (fun a => f (e a) (x a)))
      have k := Core.exists_proportional_of_scaledProduct_eq f (fun a => f (e a)) c c base equal nonzero i
      simpa only [e,Equiv.swap_apply_left] using k
    let w (g : G) : Bool → K := if h : ∃ i, group i = g then f (Classical.choose h) else fun _ => 1
    have factor (i : Fin d) : ∃ k : Kˣ, ∀ b, f i b = (k : K) * w (group i) b := by
      have h : ∃ j, group j = group i := ⟨i,rfl⟩
      simpa only [w,dite_eq_left h] using proportional i (Classical.choose h) (Classical.choose_spec h).symm
    choose k kRead using factor
    refine ⟨c * ∏ i, (k i : K),w,?_⟩
    apply congrArg Matrix.diagonal
    funext x
    rw [read]
    simp only [kRead,Finset.prod_mul_distrib,mul_assoc]

/-- Equality of two diagonal entries is a closed condition. -/
theorem matrixDiagonal_entryEquality_isClosed (u v : Cube d) :
    @IsClosed _ (matrixFrameTopology (Cube d) K) {A : CubeMatrix d K | A u u = A v v} := by
  let : TopologicalSpace (CubeMatrix d K) := matrixFrameTopology (Cube d) K
  let : TopologicalSpace (Cube d × Cube d → K) := affinePolynomialTopology _ _
  let E := matrixFrameCoordinatesHomeomorph (X := Cube d) (K := K)
  let p : MvPolynomial (Cube d × Cube d) K := MvPolynomial.X (u,u) - MvPolynomial.X (v,v)
  have closed : IsClosed {x : Cube d × Cube d → K | MvPolynomial.eval x p = 0} :=
    (isClosed_affinePolynomialTopology_iff _).mpr (polynomialClosure_zeroLocus p)
  have read (A : CubeMatrix d K) : MvPolynomial.eval (E A) p = 0 ↔ A u u = A v v := by
    simp only [p,map_sub,MvPolynomial.eval_X,sub_eq_zero]
    rfl
  convert closed.preimage E.continuous using 1
  ext A
  exact (read A).symm

/-- Being a tied product diagonal is a closed condition. -/
theorem isClosed_isTiedProductDiagonal (group : Fin d → G) :
    @IsClosed _ (matrixFrameTopology (Cube d) K) {A : CubeMatrix d K | IsTiedProductDiagonal group A} := by
  let : TopologicalSpace (CubeMatrix d K) := matrixFrameTopology (Cube d) K
  let swaps : Set (CubeMatrix d K) :=
    ⋂ i : Fin d, ⋂ j : {j : Fin d // group i = group j}, ⋂ x : Cube d,
      {A | A x x = A (x ∘ Equiv.swap i j.val) (x ∘ Equiv.swap i j.val)}
  have closedSwaps : IsClosed swaps := isClosed_iInter (fun i => isClosed_iInter (fun j =>
    isClosed_iInter (fun x => matrixDiagonal_entryEquality_isClosed x (x ∘ Equiv.swap i j.val))))
  convert isClosed_isProductDiagonal.inter closedSwaps using 1
  ext A
  simp only [Set.mem_ofPred_eq,Set.mem_inter_iff,swaps,Set.mem_iInter]
  rw [isTiedProductDiagonal_iff_swapInvariant]
  exact and_congr_right_iff.mpr (fun _ =>
    ⟨fun h i j => h i j.val j.property,fun h i j related => h i ⟨j,related⟩⟩)

/-- The matrices whose Fourier transform is a tied product diagonal form a closed set. -/
theorem isClosed_isTiedProductDiagonal_fourier (group : Fin d → G) :
    @IsClosed _ (matrixFrameTopology (Cube d) K)
      {A : CubeMatrix d K | IsTiedProductDiagonal group (binaryFourier A)} := by
  let : TopologicalSpace (CubeMatrix d K) := matrixFrameTopology (Cube d) K
  exact (isClosed_isTiedProductDiagonal group).preimage binaryFourier_continuous

/-- All the tied equations descend along an injective field map. -/
theorem isTiedProductDiagonal_of_map {L : Type} [Field L] (f : K →+* L)
    (group : Fin d → G) (A : CubeMatrix d K) (member : IsTiedProductDiagonal group (A.map f)) :
    IsTiedProductDiagonal group A := by
  obtain ⟨⟨u,pure,diagonal⟩,invariant⟩ := (isTiedProductDiagonal_iff_swapInvariant group _).mp member
  have uRead (x : Cube d) : u x = f (A x x) := by
    have atEntry := congrArg (fun B : CubeMatrix d L => B x x) diagonal
    simpa only [Matrix.diagonal_apply_eq,Matrix.map_apply] using atEntry.symm
  apply (isTiedProductDiagonal_iff_swapInvariant group A).mpr
  refine ⟨⟨fun x => A x x,?_ ,?_⟩,fun i j same x => f.injective (invariant i j same x)⟩
  · apply (isKronecker_iff_swapMinors _).mpr
    intro i x y
    apply f.injective
    simp only [map_mul,← uRead]
    exact (isKronecker_iff_swapMinors u).mp pure i x y
  · ext x y
    by_cases same : x = y
    · subst y
      exact (Matrix.diagonal_apply_eq _ _).symm
    apply f.injective
    simp only [Matrix.diagonal_apply_ne _ same,map_zero]
    have atEntry := congrArg (fun B : CubeMatrix d L => B x y) diagonal
    simpa only [Matrix.diagonal_apply_ne _ same,Matrix.map_apply] using atEntry

end SymPlGH.IsingProbes
