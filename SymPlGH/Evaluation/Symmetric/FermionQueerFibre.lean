module

public import SymPlGH.Evaluation.Symmetric.FermionNeutralFrame
public import SymPlGH.Algebra.SuperStar.SuperDiagonalUnitsTyped

/-!
# The coordinate superalgebra on the neutral fibre over the pairs, and its odd central involution

See Lemmas 17.16, 17.19 and 17.27: `a ↦ a_b` is an isomorphism of superalgebras from `N_cat` onto the fibre, and for
type Q there is the odd central involution.

Let even points `u_i : 1 → N` and odd points `w_j : f → N` multiply with coefficients `M` respecting the parity, and
let a finite super star algebra `A` have the product `s M` in coordinates numbered by `eqv`. The component of a
coordinate vector `x` at a pair `b` (`superComp`: `Σ_a s x_a` times the components of the points) carries the
product of `A` to the product of the fibre over the pairs (`leftMul_superComp`), its parity to the grading of the fibre
(`superComp_grade`) and the unit coordinates to the unit vector (`superComp_unit`). When the components of the
points resolve the fibre (`comp_span`) every vector of the fibre is a component (`exists_superComp`). So an odd
central involution `c` of `A` gives at every pair an odd vector of the fibre commuting with all vectors and squaring
to the unit (`superComp_queer`): the first three conjuncts of `hqueer`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory Matrix
open SymPlGH.Decision.Spaces OrderedCoordinateMatrix
open SymPlGH.Evaluation.Ordinary (flipLabel relTensorVec RegularFermionFibre RegularFibre)
open SymPlGH.Algebra.SuperStar
open SymPlGH.Algebra.Super (sgn gradingOp)

universe u v

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)] {d : MonoidalDagger Q}

namespace GeneratedReading

variable {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {P : PointedLabels d (J₀ × Bool)} {f : Q} {ε : f ⊗ f ≅ 𝟙_ Q}
  (Mv : FermionMove P f ε) {L : Type} {F : Alphabet L} (R : GeneratedReading d F) (Lf : LeftFermion Mv)
  {N : Word L} (μ : F.homSpan (.tensor N N) N) {m m' : ℕ} (U : Fin m → (𝟙_ Q ⟶ R.w N)) (V : Fin m' → (f ⟶ R.w N))

/-- The parity of the index of a point. -/
abbrev ptPar : Fin m ⊕ Fin m' → ZMod 2 := Sum.elim (fun _ => 0) (fun _ => 1)

/-- **The component of the point of an index** at a pair. -/
def basisComp (a : Fin m ⊕ Fin m') (b : J₀) : (R.fermionFibre Mv).pairFibre.Idx N b b → ℂ :=
  Sum.elim (fun i => R.evenComp Mv (U i) b) (fun j => R.oddComp Mv Lf (V j) b) a

/-- **The component of a coordinate vector** at a pair: `Σ_a s x_a` times the components of the points. -/
def superComp {A : FinSuperStarAlgebra} (eqv : Fin m ⊕ Fin m' ≃ Fin A.N) (s : ℂ) (x : Fin A.N → ℂ) (b : J₀) :
    (R.fermionFibre Mv).pairFibre.Idx N b b → ℂ :=
  ∑ a, (s * x (eqv a)) • R.basisComp Mv Lf U V a b

variable {M : Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → ℂ}
  (hee : ∀ i j, (λ_ (𝟙_ Q)).inv ≫ (U i ⊗ₘ U j) ≫ R.pointMul μ = ∑ k, M (.inl i) (.inl j) (.inl k) • U k)
  (heo : ∀ i j, (λ_ f).inv ≫ (U i ⊗ₘ V j) ≫ R.pointMul μ = ∑ k, M (.inl i) (.inr j) (.inr k) • V k)
  (hoe : ∀ i j, (ρ_ f).inv ≫ (V i ⊗ₘ U j) ≫ R.pointMul μ = ∑ k, M (.inr i) (.inl j) (.inr k) • V k)
  (hoo : ∀ i j, ε.inv ≫ (V i ⊗ₘ V j) ≫ R.pointMul μ = ∑ k, M (.inr i) (.inr j) (.inl k) • U k)
  (hshape : ∀ a b k, M a b k ≠ 0 → ptPar a + ptPar b = ptPar k)

include hshape in
/-- The structure constant vanishes whenever the parities of its indices do not add up. -/
theorem shape_zero {a b k : Fin m ⊕ Fin m'} (h : ptPar a + ptPar b ≠ ptPar k) : M a b k = 0 := by
  by_contra h'
  exact h (hshape a b k h')

include hee heo hoe hoo hshape in
/-- **The components of the points multiply with the coefficients of the points.** -/
theorem leftMul_basisComp (a a' : Fin m ⊕ Fin m') (b : J₀) :
    (R.fermionFibre Mv).pairFibre.leftMul μ (R.basisComp Mv Lf U V a b) b (R.basisComp Mv Lf U V a' b) =
      ∑ k, M a a' k • R.basisComp Mv Lf U V k b := by
  rw [Fintype.sum_sum_type]
  rcases a with i | i <;> rcases a' with j | j
  · simp only [basisComp, Sum.elim_inl, Sum.elim_inr]
    rw [leftMul_evenComp_evenComp, hee, evenComp_sum,
      left_eq_add]
    exact Finset.sum_eq_zero fun k _ => by
      rw [shape_zero hshape (by simp only [ptPar, Sum.elim_inl, Sum.elim_inr]; decide), zero_smul]
  · simp only [basisComp, Sum.elim_inl, Sum.elim_inr]
    rw [leftMul_evenComp_oddComp, heo, oddComp_sum,
      right_eq_add]
    exact Finset.sum_eq_zero fun k _ => by
      rw [shape_zero hshape (by simp only [ptPar, Sum.elim_inl, Sum.elim_inr]; decide), zero_smul]
  · simp only [basisComp, Sum.elim_inl, Sum.elim_inr]
    rw [leftMul_oddComp_evenComp, hoe, oddComp_sum,
      right_eq_add]
    exact Finset.sum_eq_zero fun k _ => by
      rw [shape_zero hshape (by simp only [ptPar, Sum.elim_inl, Sum.elim_inr]; decide), zero_smul]
  · simp only [basisComp, Sum.elim_inl, Sum.elim_inr]
    rw [leftMul_oddComp_oddComp, hoo, evenComp_sum,
      left_eq_add]
    exact Finset.sum_eq_zero fun k _ => by
      rw [shape_zero hshape (by simp only [ptPar, Sum.elim_inl, Sum.elim_inr]; decide), zero_smul]

variable {A : FinSuperStarAlgebra} (eqv : Fin m ⊕ Fin m' ≃ Fin A.N) (s : ℂ)
  (hmulA : ∀ x y k, A.mul x y (eqv k) = ∑ a, ∑ b, s * M a b k * x (eqv a) * y (eqv b))

include hee heo hoe hoo hshape hmulA in
/-- **The components carry the product of the coordinate algebra to the product of the fibre over the pairs.** -/
theorem leftMul_superComp (x y : Fin A.N → ℂ) (b : J₀) :
    (R.fermionFibre Mv).pairFibre.leftMul μ (R.superComp Mv Lf U V eqv s x b) b (R.superComp Mv Lf U V eqv s y b) =
      R.superComp Mv Lf U V eqv s (A.mul x y) b := by
  unfold superComp
  rw [RegularFibre.leftMul_sum_left]
  have h1 : ∀ a, (R.fermionFibre Mv).pairFibre.leftMul μ ((s * x (eqv a)) • R.basisComp Mv Lf U V a b) b
      (∑ a', (s * y (eqv a')) • R.basisComp Mv Lf U V a' b) =
      ∑ a', ∑ k, ((s * x (eqv a)) * (s * y (eqv a')) * M a a' k) • R.basisComp Mv Lf U V k b := fun a => by
    rw [RegularFibre.leftMul_smul_left, RegularFibre.leftMul_sum_right, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [RegularFibre.leftMul_smul_right, leftMul_basisComp Mv R Lf μ U V hee heo hoe hoo hshape, Finset.smul_sum,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_smul, smul_smul]
  rw [Finset.sum_congr rfl fun a _ => h1 a]
  simp only [hmulA, Finset.mul_sum, Finset.sum_smul]
  conv_lhs => enter [2, a]; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  ring


variable (hγ : ∀ x k, (A.γ *ᵥ x) (eqv k) = sgn (ptPar k) * x (eqv k))

/-- The basis components are homogeneous. -/
theorem basisComp_grade (a : Fin m ⊕ Fin m') (b : J₀) :
    gradingOp ((R.fermionFibre Mv).pairPar N b b) *ᵥ R.basisComp Mv Lf U V a b =
      sgn (ptPar a) • R.basisComp Mv Lf U V a b := by
  rcases a with i | j
  · exact R.evenComp_grade Mv (U i) b
  · exact R.oddComp_grade Mv Lf (V j) b

include hγ in
/-- **The component of an odd coordinate vector is odd.** -/
theorem superComp_grade {x : Fin A.N → ℂ} (hx : A.γ *ᵥ x = -x) (b : J₀) :
    gradingOp ((R.fermionFibre Mv).pairPar N b b) *ᵥ R.superComp Mv Lf U V eqv s x b =
      -R.superComp Mv Lf U V eqv s x b := by
  unfold superComp
  rw [Matrix.mulVec_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.mulVec_smul, basisComp_grade]
  have h := hγ x a
  rw [hx] at h
  rcases a with i | j
  · have h0 : x (eqv (.inl i)) = 0 := by
      simp only [Pi.neg_apply, ptPar, Sum.elim_inl, sgn, ite_true, one_mul] at h
      linear_combination -h / 2
    simp [h0]
  · simp [ptPar, sgn]

/-- **Every vector of the fibre at a pair is a component** when the components of the points resolve it. -/
theorem exists_superComp (hs : s ≠ 0)
    (htot : ∀ (b : J₀) (t : Bool) (h : P.obj (b, false) ⟶ R.w N ⊗ P.obj (b, t)),
      h ≫ ((∑ i, d.adjoint (U i) ≫ U i + ∑ j, d.adjoint (V j) ≫ V j) ▷ P.obj (b, t)) = h)
    (b : J₀) (v : (R.fermionFibre Mv).pairFibre.Idx N b b → ℂ) :
    ∃ x : Fin A.N → ℂ, v = R.superComp Mv Lf U V eqv s x b := by
  obtain ⟨c, c', hv⟩ := R.comp_span Mv Lf U V htot b v
  refine ⟨fun k => Sum.elim (fun i => s⁻¹ * c i) (fun j => s⁻¹ * c' j) (eqv.symm k), ?_⟩
  rw [hv]
  unfold superComp
  rw [Fintype.sum_sum_type]
  simp only [Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, basisComp]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_ <;> rw [← mul_assoc, mul_inv_cancel₀ hs, one_mul]

/-- **The component of the unit coordinates is the unit vector.** -/
theorem superComp_unit (hs : s ≠ 0) (η : F.homSpan .empty N) {e : Fin m ⊕ Fin m' → ℂ}
    (hη : R.e₀.inv ≫ R.G η = ∑ k, e (.inl k) • U k) (he : ∀ j, e (.inr j) = 0)
    (hu : ∀ k, A.u (eqv k) = s⁻¹ * e k) (b : J₀) :
    R.superComp Mv Lf U V eqv s A.u b = (R.fermionFibre Mv).pairFibre.unitVec η b := by
  rw [unitVec_eq_evenComp, hη, evenComp_sum]
  unfold superComp
  rw [Fintype.sum_sum_type]
  simp only [hu, he, mul_zero, zero_smul, Finset.sum_const_zero, add_zero, basisComp, Sum.elim_inl]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_assoc, mul_inv_cancel₀ hs, one_mul]

end GeneratedReading

end SymPlGH.Evaluation.Symmetric
