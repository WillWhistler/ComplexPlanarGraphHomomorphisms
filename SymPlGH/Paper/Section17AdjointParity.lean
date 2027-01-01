module

public import SymPlGH.Paper.Section17CoordsMatrices
public import SymPlGH.Paper.Section17ClosuresAsTraces
public import SymPlGH.Paper.Section17StepsAdjoint

/-!
# Lemma 17.18(i): the parity of `𝒜₀` is a map of the scalar calculus of grade zero

The parity of `𝒜₀` is the passage `P` of `𝒜₀` through itself with one of the two wires closed by the
cup and its adjoint (`closeRight ω P`), a map of the scalar calculus. In the coordinates read
through orthonormal even and odd points `U`, `V` of `𝒜₀` that resolve it, at every face label `b`:

* the passage sends `ξ ⊗ z` to `(-1)^{|ξ||z|} z ⊗ ξ` for the coordinates `ξ` of a homogeneous element
  of the coordinate superalgebra (CR5′, `CoordsMatrices.passage_superComp`);
* closing the second wire by a standard cup is the partial trace over it
  (`CupStandard.map_closeRight`);

so the closed map sends the coordinates `ξ` of a homogeneous element of parity `|ξ|` to
`(-1)^{|ξ|} ξ`, and since these coordinates span `𝒜₀^b` its coordinates are the parity
(`closeRight_passage_eq_gradingOp`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section17Steps

open CategoryTheory MonoidalCategory Matrix
open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix
open SymPlGH.Evaluation.Ordinary (flipLabel relTensorVec RegularFermionFibre RegularFibre CupStandard)
open SymPlGH.Evaluation.Symmetric SymPlGH.Evaluation.Symmetric.GeneratedReading
open SymPlGH.Algebra.SuperStar
open SymPlGH.Algebra.Super (sgn gradingOp)
open SymPlGH.Paper.Section17 SymPlGH.Paper.CoordsMatrices
open scoped Kronecker

universe u v

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)] {d : MonoidalDagger Q}
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {P : PointedLabels d (J₀ × Bool)} {f : Q} {ε : f ⊗ f ≅ 𝟙_ Q}
  (Mv : FermionMove P f ε) {L : Type} {F : Alphabet L} (R : GeneratedReading d F)
  (B : FermionBraiding d f ε) {N Nb : Word L} (c : F.homSpan (.tensor N N) (.tensor N N))
  {m m' : ℕ} (U : Fin m → (𝟙_ Q ⟶ R.w N)) (V : Fin m' → (f ⟶ R.w N))
  {A : FinSuperStarAlgebra} (eqv : Fin m ⊕ Fin m' ≃ Fin A.N) (s : ℂ)

/-- `(M *ᵥ v) a = ∑_b M(a, b) v(b)`. -/
theorem mulVec_apply_sum {α β : Type} [Fintype β] (M : Matrix α β ℂ) (v : β → ℂ) (a : α) :
    (M *ᵥ v) a = ∑ b, M a b * v b := rfl

/-- Reading one sigma coordinate of `T (relTensorVec b v e_k)`. -/
theorem mulVec_relTensorVec_single {Rf : RegularFibre F J₀} (b e : J₀)
    (T : Matrix (Σ m : J₀, Rf.Idx N b m × Rf.Idx N m e) (Σ m : J₀, Rf.Idx N b m × Rf.Idx N m e) ℂ)
    (v : Rf.Idx N b b → ℂ) (i' : Rf.Idx N b b) (k : Rf.Idx N b e) :
    (T *ᵥ relTensorVec (I₁ := fun m => Rf.Idx N b m) (I₂ := fun m => Rf.Idx N m e) b v
        (Pi.single k 1)) ⟨b, (i', k)⟩ =
      ∑ i, T ⟨b, (i', k)⟩ ⟨b, (i, k)⟩ * v i := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sigma, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single b]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single k]
    · simp [relTensorVec]
    · intro k' _ hk'; simp [relTensorVec, hk']
    · simp
  · intro m' _ hm'
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun k' _ => ?_
    simp [relTensorVec, hm']
  · simp

/-- **Lemma 17.18(i)**: the parity of `𝒜₀` is a map of the scalar calculus. Let `c` be the passage of
`𝒜₀` through itself, passed by the points `U` literally and by `V` with the half-braiding of the
fermion, and let `ω` be a standard cup of `𝒜₀`. Then at every face label `b` the coordinates of the
closed map `closeRight ω c` (the passage with its second wire closed by the cup and its adjoint) are
the parity `gradingOp` of the coordinates of `𝒜₀`. -/
theorem closeRight_passage_eq_gradingOp
    (hU : ∀ i, R.PointPasses (U i) (R.G c))
    (hV : ∀ j, R.OddPointPasses B.toHalfBraiding (V j) (R.G c))
    (hγ : ∀ x k, (A.γ *ᵥ x) (eqv k) = sgn (ptPar (m := m) (m' := m') k) * x (eqv k))
    (hs : s ≠ 0)
    (htot : ∀ (b : J₀) (t : Bool) (h : P.obj (b, false) ⟶ R.w N ⊗ P.obj (b, t)),
      h ≫ ((∑ i, d.adjoint (U i) ≫ U i + ∑ j, d.adjoint (V j) ≫ V j) ▷ P.obj (b, t)) = h)
    (ω : F.homSpan .empty (.tensor N Nb)) (hω : CupStandard (R.fermionFibre Mv).pairFibre ω)
    (b : J₀) :
    (R.fermionFibre Mv).pairFibre.map (closeRight ω c) b b = gradingOp ((R.fermionFibre Mv).pairPar N b b) := by
  -- the passage in the sigma coordinates
  have pass : ∀ (x : Fin A.N → ℂ) (bx : Bool), A.γ *ᵥ x = (if bx then -x else x) →
      ∀ e (z : (R.fermionFibre Mv).pairFibre.Idx N b e → ℂ),
        (((R.fermionFibre Mv).pairFibre.J N N b e)ᴴ * (R.fermionFibre Mv).pairFibre.map c b e * (R.fermionFibre Mv).pairFibre.J N N b e) *ᵥ
            relTensorVec (I₁ := fun m => (R.fermionFibre Mv).pairFibre.Idx N b m) (I₂ := fun m => (R.fermionFibre Mv).pairFibre.Idx N m e) b ((R.superComp Mv (B.leftFermion Mv) U V eqv s) x b) z =
          relTensorVec (I₁ := fun m => (R.fermionFibre Mv).pairFibre.Idx N b m) (I₂ := fun m => (R.fermionFibre Mv).pairFibre.Idx N m e) e
            ((if bx then gradingOp ((R.fermionFibre Mv).pairPar N b e) else 1) *ᵥ z) ((R.superComp Mv (B.leftFermion Mv) U V eqv s) x e) := by
    intro x bx hx e z
    have h := passage_superComp Mv R B c U V eqv s hU hV hγ x bx hx b e z
    have h2 := congrArg (fun w => ((R.fermionFibre Mv).pairFibre.J N N b e)ᴴ *ᵥ w) h
    simp only at h2
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    refine h2.trans ?_
    rw [Matrix.mulVec_mulVec, ((R.fermionFibre Mv).pairFibre.j_unitary N N b e).1, Matrix.one_mulVec]
  -- the closed map on the coordinates of a homogeneous element
  have hom : ∀ (x : Fin A.N → ℂ) (bx : Bool), A.γ *ᵥ x = (if bx then -x else x) →
      (R.fermionFibre Mv).pairFibre.map (closeRight ω c) b b *ᵥ (R.superComp Mv (B.leftFermion Mv) U V eqv s) x b =
        (if bx then gradingOp ((R.fermionFibre Mv).pairPar N b b) else 1) *ᵥ (R.superComp Mv (B.leftFermion Mv) U V eqv s) x b := by
    intro x bx hx
    funext i'
    have entry : ∀ i, (R.fermionFibre Mv).pairFibre.map (closeRight ω c) b b i' i =
        ∑ e, ∑ k : (R.fermionFibre Mv).pairFibre.Idx N b e,
          (((R.fermionFibre Mv).pairFibre.J N N b e)ᴴ * (R.fermionFibre Mv).pairFibre.map c b e * (R.fermionFibre Mv).pairFibre.J N N b e) ⟨b, (i', k)⟩ ⟨b, (i, k)⟩ :=
      fun i => CupStandard.map_closeRight (R.fermionFibre Mv).pairFibre hω c b b i' i
    rw [mulVec_apply_sum, mulVec_apply_sum]
    refine (Finset.sum_congr rfl (fun i _ => congrArg (fun t => t * (R.superComp Mv (B.leftFermion Mv) U V eqv s) x b i) (entry i))).trans ?_
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    have each : ∀ e, ∑ i, ∑ k : (R.fermionFibre Mv).pairFibre.Idx N b e,
        (((R.fermionFibre Mv).pairFibre.J N N b e)ᴴ * (R.fermionFibre Mv).pairFibre.map c b e * (R.fermionFibre Mv).pairFibre.J N N b e) ⟨b, (i', k)⟩ ⟨b, (i, k)⟩ * (R.superComp Mv (B.leftFermion Mv) U V eqv s) x b i =
        ∑ k : (R.fermionFibre Mv).pairFibre.Idx N b e, (relTensorVec (I₁ := fun m => (R.fermionFibre Mv).pairFibre.Idx N b m) (I₂ := fun m => (R.fermionFibre Mv).pairFibre.Idx N m e) e
            ((if bx then gradingOp ((R.fermionFibre Mv).pairPar N b e) else 1) *ᵥ Pi.single k 1)
            ((R.superComp Mv (B.leftFermion Mv) U V eqv s) x e)) ⟨b, (i', k)⟩ := by
      intro e
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← pass x bx hx e, mulVec_relTensorVec_single]
    simp_rw [each]
    rw [Finset.sum_eq_single b]
    · refine Finset.sum_congr rfl fun k _ => ?_
      simp only [relTensorVec]
      rw [mulVec_apply_sum]
      simp [Pi.single_apply]
    · intro e _ he
      refine Finset.sum_eq_zero fun k _ => ?_
      simp only [relTensorVec, dite_eq_right_iff]
      exact fun h => absurd h (Ne.symm he)
    · simp
  -- the coordinates of the homogeneous elements span
  ext i' i
  obtain ⟨x, hx⟩ := R.exists_superComp Mv (B.leftFermion Mv) U V eqv s hs htot b (Pi.single i 1)
  have hγ2 : A.γ *ᵥ (A.γ *ᵥ x) = x := by
    funext j
    obtain ⟨k, rfl⟩ := eqv.surjective j
    rw [hγ, hγ, ← mul_assoc, SymPlGH.Algebra.Super.sgn_mul_self, one_mul]
  set xe : Fin A.N → ℂ := (1 / 2 : ℂ) • (x + A.γ *ᵥ x)
  set xo : Fin A.N → ℂ := (1 / 2 : ℂ) • (x - A.γ *ᵥ x)
  have hxe : A.γ *ᵥ xe = xe := by
    simp only [xe, Matrix.mulVec_smul, Matrix.mulVec_add, hγ2]; rw [add_comm]
  have hxo : A.γ *ᵥ xo = -xo := by
    simp only [xo, Matrix.mulVec_smul, Matrix.mulVec_sub, hγ2]
    rw [← smul_neg, neg_sub]
  have hsplit : x = xe + xo := by
    simp only [xe, xo, ← smul_add]
    rw [add_add_sub_cancel, ← two_smul ℂ x, smul_smul]
    norm_num
  have lin : (R.superComp Mv (B.leftFermion Mv) U V eqv s) x b = (R.superComp Mv (B.leftFermion Mv) U V eqv s) xe b + (R.superComp Mv (B.leftFermion Mv) U V eqv s) xo b := by
    rw [hsplit]
    exact map_add (R.superCompLin Mv (B.leftFermion Mv) U V eqv s b) xe xo
  have he := hom xe false (by simpa using hxe)
  have ho := hom xo true (by simpa using hxo)
  simp only [Bool.false_eq_true, ite_false, ite_true, Matrix.one_mulVec] at he ho
  have hgo : gradingOp ((R.fermionFibre Mv).pairPar N b b) *ᵥ (R.superComp Mv (B.leftFermion Mv) U V eqv s) xe b = (R.superComp Mv (B.leftFermion Mv) U V eqv s) xe b := by
    rw [R.superComp_gradingOp Mv (B.leftFermion Mv) U V eqv s hγ xe b, hxe]
  have full : (R.fermionFibre Mv).pairFibre.map (closeRight ω c) b b *ᵥ Pi.single i 1 =
      gradingOp ((R.fermionFibre Mv).pairPar N b b) *ᵥ Pi.single i 1 := by
    rw [hx, lin, Matrix.mulVec_add, Matrix.mulVec_add, he, ho, hgo]
  have := congrFun full i'
  rw [mulVec_apply_sum, mulVec_apply_sum] at this
  simpa [Pi.single_apply] using this

end SymPlGH.Paper.Section17Steps
