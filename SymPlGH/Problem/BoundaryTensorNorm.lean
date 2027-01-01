module

public import SymPlGH.Core.OrdinaryReducedGramContraction
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fin.VecNotation

/-!
# Norm factors of ordered boundary tensors

The join preserves the order of the first boundary and reverses the
second. The adjacent cap reads the equal-colour coordinates of the
retained two-port Gram.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open SymPlGH
open scoped Classical Matrix

variable {X C K : Type} [Field K]

/-- The squared norm `Σ conj(f x) f x` of a tensor. -/
def tensorSquaredNorm [Fintype X] (conjugate : K →+* K) (f : X → K) : K :=
  ∑ x, conjugate (f x) * f x

/-- The squared norm of a tensor is invariant under reindexing. -/
theorem tensorSquaredNorm_reindex {Y : Type} [Fintype X] [Fintype Y] (e : X ≃ Y)
    (conjugate : K →+* K) (f : Y → K) :
    tensorSquaredNorm conjugate (f ∘ e) = tensorSquaredNorm conjugate f :=
  Fintype.sum_equiv e _ _ (fun _ => rfl)

private theorem array_squared_norm {A B : Type} [Fintype A] [Fintype B] [Fintype X]
    (conjugate : K →+* K) (e : A × B ≃ X) (f : X → K) :
    ordinarySquaredNorm conjugate (Matrix.of fun a b => f (e (a,b))) =
      tensorSquaredNorm conjugate f := by
  rw [ordinarySquaredNorm_eq_sum]
  calc
    _ = ∑ p : A × B, conjugate (f (e p)) * f (e p) :=
      (Fintype.sum_prod_type _).symm
    _ = _ := tensorSquaredNorm_reindex e conjugate f

variable [Fintype C] {a b : ℕ}

/-- Put the initial interval in the retained column index. -/
def initialBoundaryArray (f : (Fin (a+b) → C) → K) :
    Matrix (Fin b → C) (Fin a → C) K :=
  Matrix.of fun x p => f (Fin.append p x)

/-- Put the final interval in the retained column index. -/
def finalBoundaryArray (f : (Fin (a+b) → C) → K) :
    Matrix (Fin a → C) (Fin b → C) K :=
  Matrix.of fun x p => f (Fin.append x p)

/-- The initial boundary array of a tensor has the squared norm of the tensor. -/
theorem initialBoundaryArray_squaredNorm (conjugate : K →+* K)
    (f : (Fin (a+b) → C) → K) :
    ordinarySquaredNorm conjugate (initialBoundaryArray f) = tensorSquaredNorm conjugate f :=
  array_squared_norm conjugate ((Equiv.prodComm _ _).trans (Fin.appendEquiv a b)) f

/-- The final boundary array of a tensor has the squared norm of the tensor. -/
theorem finalBoundaryArray_squaredNorm (conjugate : K →+* K)
    (f : (Fin (a+b) → C) → K) :
    ordinarySquaredNorm conjugate (finalBoundaryArray f) = tensorSquaredNorm conjugate f :=
  array_squared_norm conjugate (Fin.appendEquiv a b) f

/-- The tensor obtained by joining the last port of `f` with the first port of `g`. -/
def joinFinalTensor (f : (Fin (a+1) → C) → K) (g : (Fin (b+1) → C) → K)
    (pins : Fin (a+b) → C) : K :=
  ∑ c : C, f (Fin.append (fun i : Fin a => pins (Fin.castAdd b i)) (fun _ : Fin 1 => c)) *
    g (Fin.append (fun i : Fin b => pins (Fin.natAdd a i.rev)) (fun _ : Fin 1 => c))

private def joinAssignments : ((Fin a → C) × (Fin b → C)) ≃ (Fin (a+b) → C) :=
  (Equiv.prodCongr (Equiv.refl _) ((Fin.revPerm (n := b)).arrowCongr (Equiv.refl C))).trans
    (Fin.appendEquiv a b)

omit [Fintype C] in
private theorem joinAssignments_apply (x : Fin a → C) (y : Fin b → C) :
    joinAssignments (x,y) = Fin.append x (y ∘ Fin.rev) := by
  simp [joinAssignments,Equiv.arrowCongr,Fin.revPerm_symm]
  rfl

private theorem joinFinalTensor_at (f : (Fin (a+1) → C) → K) (g : (Fin (b+1) → C) → K)
    (x : Fin a → C) (y : Fin b → C) :
    joinFinalTensor f g (joinAssignments (x,y)) =
      (finalBoundaryArray f * (finalBoundaryArray g)ᵀ) x y := by
  have left : (fun i : Fin a => joinAssignments (x,y) (Fin.castAdd b i)) = x := by
    funext i
    rw [joinAssignments_apply,Fin.append_left]
  have right : (fun i : Fin b => joinAssignments (x,y) (Fin.natAdd a i.rev)) = y := by
    funext i
    rw [joinAssignments_apply,Fin.append_right,Function.comp_apply,Fin.rev_rev]
  simp only [joinFinalTensor,left,right,Matrix.mul_apply,Matrix.transpose_apply,
    finalBoundaryArray,Matrix.of_apply]
  apply Fintype.sum_equiv (Equiv.funUnique (Fin 1) C).symm
  intro c
  rfl

/-- The local norm of a one-port joining depends only on the two
trace-normalized one-port Grams and the original norms. -/
theorem tensorSquaredNorm_joinFinal (embed : K →+* ℂ) (conjugate : K →+* K)
    (conjugates : ∀ x, embed (conjugate x) = star (embed x))
    (f : (Fin (a+1) → C) → K) (g : (Fin (b+1) → C) → K) :
    tensorSquaredNorm conjugate (joinFinalTensor f g) =
      tensorSquaredNorm conjugate f * tensorSquaredNorm conjugate g *
        ((normalizedOrdinaryReducedGram conjugate (finalBoundaryArray f)) *
          (normalizedOrdinaryReducedGram conjugate (finalBoundaryArray g))ᵀ).trace := by
  have norm : tensorSquaredNorm conjugate (joinFinalTensor f g) =
      ordinarySquaredNorm conjugate (finalBoundaryArray f * (finalBoundaryArray g)ᵀ) := by
    let S := finalBoundaryArray f * (finalBoundaryArray g)ᵀ
    rw [ordinarySquaredNorm_eq_sum]
    calc
      _ = ∑ p : (Fin a → C) × (Fin b → C), conjugate (S p.1 p.2) * S p.1 p.2 := by
        apply Fintype.sum_equiv joinAssignments.symm
        intro cs
        have equal := joinFinalTensor_at f g (joinAssignments.symm cs).1 (joinAssignments.symm cs).2
        rw [Prod.mk.eta, Equiv.apply_symm_apply] at equal
        rw [equal]
      _ = _ := Fintype.sum_prod_type _
  rw [norm,← finalBoundaryArray_squaredNorm conjugate f,
    ← finalBoundaryArray_squaredNorm conjugate g]
  by_cases S : ordinarySquaredNorm conjugate (finalBoundaryArray f) = 0
  · rw [(ordinarySquaredNorm_eq_zero_iff embed conjugate conjugates _).mp S, Matrix.zero_mul]
    simp [ordinarySquaredNorm_eq_sum]
  by_cases T : ordinarySquaredNorm conjugate (finalBoundaryArray g) = 0
  · rw [(ordinarySquaredNorm_eq_zero_iff embed conjugate conjugates _).mp T,
      Matrix.transpose_zero,Matrix.mul_zero]
    simp [ordinarySquaredNorm_eq_sum]
  exact ordinarySquaredNorm_join_normalized conjugate _ _ S T

/-- The tensor obtained by capping the first two ports of `f`. -/
def capInitialTensor (f : (Fin (2+b) → C) → K) (pins : Fin b → C) : K :=
  ∑ c : C, f (Fin.append (fun _ : Fin 2 => c) pins)

/-- The ordinary cup at the first two port positions. -/
def initialPairCovector : Matrix Unit (Fin 2 → C) K :=
  Matrix.of fun _ p => if p 0 = p 1 then 1 else 0

omit [Fintype C] in
private theorem initialPairCovector_map (conjugate : K →+* K) :
    (initialPairCovector (C := C)).map conjugate = initialPairCovector := by
  ext x p
  simp only [Matrix.map_apply,initialPairCovector,Matrix.of_apply]
  split <;> simp

private theorem capInitialTensor_at (f : (Fin (2+b) → C) → K) (pins : Fin b → C) :
    capInitialTensor f pins = (initialBoundaryArray f * (initialPairCovector (C := C) (K := K))ᵀ)
      pins () := by
  simp only [Matrix.mul_apply,Matrix.transpose_apply,initialBoundaryArray,initialPairCovector,
    Matrix.of_apply,capInitialTensor]
  symm
  rw [show (∑ p : Fin 2 → C, f (Fin.append p pins) * (if p 0 = p 1 then 1 else 0)) =
      ∑ p : C × C, f (Fin.append ![p.1,p.2] pins) * (if p.1 = p.2 then 1 else 0) from
    Fintype.sum_equiv (finTwoArrowEquiv C) _ _ (fun p => by
      rw [← (finTwoArrowEquiv C).symm_apply_apply p]
      rfl), Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro c _
  rw [Finset.sum_eq_single c]
  · have constant : (![c,c] : Fin 2 → C) = fun _ => c := by
      funext i
      fin_cases i <;> rfl
    simp only [ite_true,mul_one,constant]
  · intro d _ diff
    simp only [ite_eq_right (Ne.symm diff),mul_zero]
  · simp

/-- The norm of the graph obtained by closing an adjacent pair is
the original norm times a fixed linear readout of its normalized Gram. -/
theorem tensorSquaredNorm_capInitial (embed : K →+* ℂ) (conjugate : K →+* K)
    (conjugates : ∀ x, embed (conjugate x) = star (embed x))
    (f : (Fin (2+b) → C) → K) :
    tensorSquaredNorm conjugate (capInitialTensor f) = tensorSquaredNorm conjugate f *
      ((initialPairCovector (C := C) (K := K) *
        normalizedOrdinaryReducedGram conjugate (initialBoundaryArray f) *
        (initialPairCovector (C := C) (K := K))ᵀ : Matrix Unit Unit K) () ()) := by
  have norm : tensorSquaredNorm conjugate (capInitialTensor f) =
      ordinarySquaredNorm conjugate (initialBoundaryArray f *
        (initialPairCovector (C := C) (K := K))ᵀ) := by
    simp only [ordinarySquaredNorm_eq_sum,Fintype.sum_unique,tensorSquaredNorm,capInitialTensor_at]
  rw [norm,← initialBoundaryArray_squaredNorm conjugate f]
  by_cases h : ordinarySquaredNorm conjugate (initialBoundaryArray f) = 0
  · rw [(ordinarySquaredNorm_eq_zero_iff embed conjugate conjugates _).mp h,Matrix.zero_mul]
    simp [ordinarySquaredNorm_eq_sum]
  exact ordinarySquaredNorm_covector_normalized conjugate _ _ (initialPairCovector_map _) h

end SymPlGH
