module

public import SymPlGH.Core.KrausChannelIntertwining
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# The trace-preserving equivalence on the two return algebras

The channel and its adjoint restrict to inverse maps between
the initial and final fixed algebras. On these algebras the
Kraus intertwining identities give multiplicativity.
-/

@[expose] public section

namespace SymPlGH

open ChannelProjection (entries)
open scoped Matrix

variable {I Z : Type*} [Fintype I] [Fintype Z] [DecidableEq I]

/-- The star-commutant of the Kraus pair products. -/
def initialKrausAlgebra (U : Matrix (I × I) Z ℂ) : StarSubalgebra ℂ (Matrix I I ℂ) :=
  StarSubalgebra.centralizer ℂ
    (Set.range fun z : Z × Z => (adjacentKraus U z.1)ᴴ * adjacentKraus U z.2)

/-- The adjoint fixing the identity implies trace preservation of
the original matrix action. -/
theorem applyNormalizedGramChannel_trace (U : Matrix (I × I) Z ℂ) (mass : ℕ)
    (backward : (normalizedGramChannel U mass)ᴴ *ᵥ entries (1 : Matrix I I ℂ) = entries 1)
    (X : Matrix I I ℂ) :
    (applyNormalizedGramChannel U mass X).trace = X.trace := by
  let T := normalizedGramChannel U mass
  let f := entries (1 : Matrix I I ℂ)
  have real : star f = f := by
    funext ⟨i,j⟩
    by_cases h : i = j <;> simp [f,entries,h]
  have adjoint : f ᵥ* T = f := by
    calc
      f ᵥ* T = star (star (f ᵥ* T)) := (star_star _).symm
      _ = star (Tᴴ *ᵥ star f) := congrArg star (Matrix.star_vecMul T f)
      _ = f := by rw [real,show Tᴴ *ᵥ f = f from backward,real]
  have traceRead (Y : Matrix I I ℂ) : f ⬝ᵥ entries Y = Y.trace := by
    simp only [f,entries,dotProduct,Fintype.sum_prod_type,Matrix.one_apply,ite_mul,one_mul,
      zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true,Matrix.trace,Matrix.diag_apply]
  have hent : entries (applyNormalizedGramChannel U mass X) = T *ᵥ entries X := by
    funext ⟨x, y⟩
    rfl
  calc
    _ = f ⬝ᵥ (T *ᵥ entries X) := by rw [← hent]; exact (traceRead _).symm
    _ = (f ᵥ* T) ⬝ᵥ entries X := Matrix.dotProduct_mulVec _ _ _
    _ = _ := by rw [adjoint,traceRead]

variable (U : Matrix (I × I) Z ℂ) {mass : ℕ} (positive : 0 < mass)
  (forward : normalizedGramChannel U mass *ᵥ entries (1 : Matrix I I ℂ) = entries 1)
  (backward : (normalizedGramChannel U mass)ᴴ *ᵥ entries (1 : Matrix I I ℂ) = entries 1)

include forward backward in
theorem adjoint_identity_anchors :
    normalizedGramChannel (adjointAdjacentFactor U) mass *ᵥ entries (1 : Matrix I I ℂ) = entries 1 ∧
    (normalizedGramChannel (adjointAdjacentFactor U) mass)ᴴ *ᵥ entries (1 : Matrix I I ℂ) = entries 1 := by
  rw [← normalizedGramChannel_adjoint U mass,Matrix.conjTranspose_conjTranspose]
  exact ⟨backward,forward⟩

include positive forward backward in
theorem applyChannel_mem_final {X : Matrix I I ℂ} (mem : X ∈ initialKrausAlgebra U) :
    applyNormalizedGramChannel U mass X ∈ initialKrausAlgebra (adjointAdjacentFactor U) := by
  set T := normalizedGramChannel U mass
  have fa : normalizedGramChannel (adjointAdjacentFactor U) mass = Tᴴ := (normalizedGramChannel_adjoint _ _).symm
  have input := (normalizedGramChannel_initialFixed_iff U positive forward backward X).mpr mem
  obtain ⟨adjointForward,adjointBackward⟩ := adjoint_identity_anchors U forward backward
  apply (normalizedGramChannel_initialFixed_iff (adjointAdjacentFactor U)
    positive adjointForward adjointBackward _).mp
  change (Tᴴ*T) *ᵥ entries X = _ at input
  change (((normalizedGramChannel (adjointAdjacentFactor U) mass)ᴴ) * normalizedGramChannel (adjointAdjacentFactor U) mass)
    *ᵥ (T *ᵥ entries X) = T *ᵥ entries X
  rw [fa,Matrix.conjTranspose_conjTranspose,Matrix.mulVec_mulVec,Matrix.mul_assoc,
    ← Matrix.mulVec_mulVec,input]

omit [Fintype I] [Fintype Z] [DecidableEq I] in
private theorem adjointAdjacentFactor_adjoint (U : Matrix (I × I) Z ℂ) :
    adjointAdjacentFactor (adjointAdjacentFactor U) = U := by
  ext ⟨i,j⟩ z
  exact star_star _

include positive forward backward in
theorem applyChannel_mem_initial {Y : Matrix I I ℂ}
    (mem : Y ∈ initialKrausAlgebra (adjointAdjacentFactor U)) :
    applyNormalizedGramChannel (adjointAdjacentFactor U) mass Y ∈ initialKrausAlgebra U := by
  obtain ⟨forwardA,backwardA⟩ := adjoint_identity_anchors U forward backward
  have out := applyChannel_mem_final (adjointAdjacentFactor U) positive forwardA backwardA mem
  rwa [adjointAdjacentFactor_adjoint] at out

include positive forward backward in
/-- On the two fixed algebras the channel and its actual mate
give inverse star-algebra maps. -/
noncomputable def normalizedGramChannelReturnAlgebraEquiv :
    initialKrausAlgebra U ≃⋆ₐ[ℂ] initialKrausAlgebra (adjointAdjacentFactor U) where
  toFun X := ⟨applyNormalizedGramChannel U mass X.1,applyChannel_mem_final U positive forward backward X.2⟩
  invFun Y := ⟨applyNormalizedGramChannel (adjointAdjacentFactor U) mass Y.1,
    applyChannel_mem_initial U positive forward backward Y.2⟩
  left_inv X := by
    apply Subtype.ext
    ext i j
    have h := (normalizedGramChannel_initialFixed_iff U positive forward backward X.1).mpr X.2
    change ((normalizedGramChannel (adjointAdjacentFactor U) mass) *ᵥ (normalizedGramChannel U mass *ᵥ entries X.1)) (i,j) = X.1 i j
    rw [← normalizedGramChannel_adjoint,Matrix.mulVec_mulVec]
    exact congrFun h (i,j)
  right_inv Y := by
    apply Subtype.ext
    ext i j
    obtain ⟨forwardA,backwardA⟩ := adjoint_identity_anchors U forward backward
    have h := (normalizedGramChannel_initialFixed_iff (adjointAdjacentFactor U)
      positive forwardA backwardA Y.1).mpr Y.2
    change ((normalizedGramChannel (adjointAdjacentFactor U) mass)ᴴ * normalizedGramChannel (adjointAdjacentFactor U) mass)
      *ᵥ entries Y.1 = entries Y.1 at h
    rw [← normalizedGramChannel_adjoint,Matrix.conjTranspose_conjTranspose] at h
    change ((normalizedGramChannel U mass) *ᵥ (normalizedGramChannel (adjointAdjacentFactor U) mass *ᵥ entries Y.1)) (i,j) = Y.1 i j
    rw [← normalizedGramChannel_adjoint,Matrix.mulVec_mulVec]
    exact congrFun h (i,j)
  map_mul' X Y := by
    apply Subtype.ext
    exact normalizedGramChannel_initial_mul U positive forward backward X.1 Y.1
      ((normalizedGramChannel_initialFixed_iff U positive forward backward X.1).mpr X.2)
  map_add' X Y := by
    apply Subtype.ext
    ext i j
    change (normalizedGramChannel U mass *ᵥ (entries X.1 + entries Y.1)) (i,j) =
      (normalizedGramChannel U mass *ᵥ entries X.1) (i,j) + (normalizedGramChannel U mass *ᵥ entries Y.1) (i,j)
    rw [Matrix.mulVec_add,Pi.add_apply]
  map_smul' a X := by
    apply Subtype.ext
    ext i j
    change (normalizedGramChannel U mass *ᵥ (a • entries X.1)) (i,j) = a * (normalizedGramChannel U mass *ᵥ entries X.1) (i,j)
    rw [Matrix.mulVec_smul]
    rfl
  map_star' X := by
    apply Subtype.ext
    exact applyNormalizedGramChannel_adjoint U mass X.1

include positive forward backward in
/-- The return algebra equivalence preserves the trace. -/
theorem normalizedGramChannel_returnAlgebraEquiv_trace (X : initialKrausAlgebra U) :
    ((normalizedGramChannelReturnAlgebraEquiv U positive forward backward X).1).trace = X.1.trace :=
  applyNormalizedGramChannel_trace U mass backward X.1

end SymPlGH
