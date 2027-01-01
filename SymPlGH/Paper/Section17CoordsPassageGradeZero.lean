module

public import SymPlGH.Paper.Section17CoordsMatrices
public import SymPlGH.Evaluation.Symmetric.FermionQueerStar
public import SymPlGH.Evaluation.Symmetric.FermionNeutralFibreFix

/-!
# Lemma 17.17 (CR5): the coordinates of a wire of grade zero

A wire `N` of grade zero is the range of the projection `p = Σ_i U_i* U_i + Σ_j V_j* V_j` of orthonormal even points
`U_i` and odd points `V_j` (the adjoined maps of Lemma 13.33); the ordinary coordinates of `N` are the coordinate
vectors `ξ` of the points, with the inner product of the coordinate algebra `A`, and `v_N(ξ) ⊗ 1` is the component
`superComp ξ b` of `ξ` in the fibre over the pairs at the face label `b`.

`coords_gradeZero`: **(CR5)** for scales `s` with `|s| = 1`:

* the coordinate space of `N` between two different face labels is zero;
* for every face label `b`, `ξ ↦ v_N(ξ) ⊗ 1` is a unitary from the coordinates of `N` onto the coordinate space of `N`
  between `b` and `b`: it keeps the inner products, its values lie in that space, and every vector of it is a value;
* it carries the ordinary coordinates of a map of the scalar calculus (an endomorphism acting on the points by the
  matrices `Ce`, `Co`, `superComp_scalarMap`) to its coordinates;
* the coordinates of the passage of `N` through any wire `Y`, passed by the even points literally and by the odd points
  with the half-braiding of the fermion, are the exchange `ξ ⊗ x ↦ x ⊗ ξ` for even `ξ`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.CoordsMatrices

open CategoryTheory MonoidalCategory Matrix
open SymPlGH.Decision.Spaces OrderedCoordinateMatrix Word
open SymPlGH.Evaluation.Ordinary (flipLabel relTensorVec RegularFermionFibre RegularFibre)
open SymPlGH.Evaluation.Symmetric
open SymPlGH.Algebra.SuperStar
open SymPlGH.Algebra.Super (sgn gradingOp)
open scoped Kronecker

universe u v

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)] {d : MonoidalDagger Q}
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {P : PointedLabels d (J₀ × Bool)} {f : Q} {ε : f ⊗ f ≅ 𝟙_ Q}
  (Mv : FermionMove P f ε) {L : Type} {F : Alphabet L} (R : GeneratedReading d F)
  (B : FermionBraiding d f ε) {N : Word L} {m m' : ℕ} (U : Fin m → (𝟙_ Q ⟶ R.w N)) (V : Fin m' → (f ⟶ R.w N))
  {A : FinSuperStarAlgebra} (eqv : Fin m ⊕ Fin m' ≃ Fin A.N) (s : ℂ)

/-- **The block coefficients of a parity-preserving map of the points**: `C_e` on even, `C_o` on odd, `0` across. -/
def scalarBlock {m m' : ℕ} (Ce : Fin m → Fin m → ℂ) (Co : Fin m' → Fin m' → ℂ) :
    Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → ℂ
  | .inl i, .inl k => Ce i k
  | .inr j, .inr k => Co j k
  | _, _ => 0

/-- **The ordinary coordinates of a parity-preserving map of the points**, numbered by `eqv`. -/
def scalarBlockMat {m m' n : ℕ} (eqv : Fin m ⊕ Fin m' ≃ Fin n) (Ce : Fin m → Fin m → ℂ) (Co : Fin m' → Fin m' → ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun r c => scalarBlock Ce Co (eqv.symm c) (eqv.symm r)

theorem scalarBlockMat_mulVec_apply {m m' n : ℕ} (eqv : Fin m ⊕ Fin m' ≃ Fin n) (Ce : Fin m → Fin m → ℂ)
    (Co : Fin m' → Fin m' → ℂ) (x : Fin n → ℂ) (k : Fin m ⊕ Fin m') :
    (scalarBlockMat eqv Ce Co *ᵥ x) (eqv k) = ∑ a, scalarBlock Ce Co a k * x (eqv a) := by
  simp only [scalarBlockMat, Matrix.mulVec, dotProduct, Matrix.of_apply, Equiv.symm_apply_apply]
  exact (Equiv.sum_comp eqv fun c => scalarBlock Ce Co (eqv.symm c) k * x c).symm.trans
    (Finset.sum_congr rfl fun a _ => by rw [Equiv.symm_apply_apply])

/-- **A map of the scalar calculus acts on `v_N(ξ) ⊗ 1` by its ordinary coordinates**: an endomorphism carrying the
even points to `Σ C_e(i, k) U_k` and the odd points to `Σ C_o(j, k) V_k` acts on the component of `ξ` at every face
label as the component of `Ĉ ξ`. -/
theorem superComp_scalarMap (Lf : LeftFermion Mv) (w : R.w N ⟶ R.w N) (Ce : Fin m → Fin m → ℂ)
    (Co : Fin m' → Fin m' → ℂ)
    (hU : ∀ i, U i ≫ w = ∑ k, Ce i k • U k) (hV : ∀ j, V j ≫ w = ∑ k, Co j k • V k) (x : Fin A.N → ℂ) (b : J₀) :
    (R.fermionFibre Mv).liftPair (R.fibreMor P w) b b *ᵥ R.superComp Mv Lf U V eqv s x b =
      R.superComp Mv Lf U V eqv s (scalarBlockMat eqv Ce Co *ᵥ x) b := by
  have hb : ∀ a, (R.fermionFibre Mv).liftPair (R.fibreMor P w) b b *ᵥ R.basisComp Mv Lf U V a b =
      ∑ k, scalarBlock Ce Co a k • R.basisComp Mv Lf U V k b := fun a => by
    rcases a with i | j
    · change (R.fermionFibre Mv).liftPair (R.fibreMor P w) b b *ᵥ R.evenComp Mv (U i) b = _
      rw [GeneratedReading.liftPair_fibreMor_evenComp, hU, GeneratedReading.evenComp_sum, Fintype.sum_sum_type]
      simp only [scalarBlock, zero_smul, Finset.sum_const_zero, add_zero]
      rfl
    · change (R.fermionFibre Mv).liftPair (R.fibreMor P w) b b *ᵥ R.oddComp Mv Lf (V j) b = _
      rw [GeneratedReading.liftPair_fibreMor_oddComp, hV, GeneratedReading.oddComp_sum, Fintype.sum_sum_type]
      simp only [scalarBlock, zero_smul, Finset.sum_const_zero, zero_add]
      rfl
  unfold GeneratedReading.superComp
  rw [Matrix.mulVec_sum]
  simp only [Matrix.mulVec_smul, hb, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [scalarBlockMat_mulVec_apply, Finset.mul_sum, Finset.sum_smul]
  exact Finset.sum_congr rfl fun a _ => by ring_nf

/-- **Lemma 17.17 (CR5): the coordinates of a wire of grade zero.** -/
theorem coords_gradeZero
    (hu : ∀ i i', U i' ≫ d.adjoint (U i) = (if i = i' then (1 : ℂ) else 0) • 𝟙 _)
    (hw : ∀ j j', V j' ≫ d.adjoint (V j) = (if j = j' then (1 : ℂ) else 0) • 𝟙 _)
    (p : R.w N ⟶ R.w N) (hsum : ∑ i, d.adjoint (U i) ≫ U i + ∑ j, d.adjoint (V j) ≫ V j = p)
    (hUp : ∀ i, U i ≫ p = U i) (hVp : ∀ j, V j ≫ p = V j) (hs : star s * s = 1) :
    -- zero between different face labels
    (∀ (a b : J₀), a ≠ b → ∀ x : (R.fermionFibre Mv).pairFibre.Idx N a b → ℂ,
      (R.fermionFibre Mv).liftPair (fun a c => R.fibreMor P p a c) a b *ᵥ x = x → x = 0) ∧
    -- a unitary onto the coordinate space between `b` and `b`
    (∀ (b : J₀) (ξ ζ : Fin A.N → ℂ),
      star (R.superComp Mv (B.leftFermion Mv) U V eqv s ξ b) ⬝ᵥ R.superComp Mv (B.leftFermion Mv) U V eqv s ζ b =
        FinSuperStarAlgebra.inner ξ ζ) ∧
    (∀ (b : J₀) (ξ : Fin A.N → ℂ),
      (R.fermionFibre Mv).liftPair (fun a c => R.fibreMor P p a c) b b *ᵥ
          R.superComp Mv (B.leftFermion Mv) U V eqv s ξ b = R.superComp Mv (B.leftFermion Mv) U V eqv s ξ b) ∧
    (∀ (b : J₀) (v : (R.fermionFibre Mv).pairFibre.Idx N b b → ℂ),
      (R.fermionFibre Mv).liftPair (fun a c => R.fibreMor P p a c) b b *ᵥ v = v →
        ∃ ξ : Fin A.N → ℂ, v = R.superComp Mv (B.leftFermion Mv) U V eqv s ξ b) ∧
    -- the ordinary coordinates of a map of the scalar calculus
    (∀ (w : R.w N ⟶ R.w N) (Ce : Fin m → Fin m → ℂ) (Co : Fin m' → Fin m' → ℂ),
      (∀ i, U i ≫ w = ∑ k, Ce i k • U k) → (∀ j, V j ≫ w = ∑ k, Co j k • V k) →
      ∀ (b : J₀) (ξ : Fin A.N → ℂ),
        (R.fermionFibre Mv).liftPair (R.fibreMor P w) b b *ᵥ R.superComp Mv (B.leftFermion Mv) U V eqv s ξ b =
          R.superComp Mv (B.leftFermion Mv) U V eqv s (scalarBlockMat eqv Ce Co *ᵥ ξ) b) ∧
    -- the passage is the exchange
    (∀ {Y : Word L} (c : F.homSpan (.tensor N Y) (.tensor Y N)),
      (∀ i, R.PointPasses (U i) (R.G c)) → (∀ j, R.OddPointPasses B.toHalfBraiding (V j) (R.G c)) →
      (∀ x k, (A.γ *ᵥ x) (eqv k) = sgn (GeneratedReading.ptPar (m := m) (m' := m') k) * x (eqv k)) →
      ∀ (ξ : Fin A.N → ℂ), A.γ *ᵥ ξ = ξ → ∀ (b e : J₀) (z : (R.fermionFibre Mv).pairFibre.Idx Y b e → ℂ),
        (R.fermionFibre Mv).pairFibre.map c b e *ᵥ ((R.fermionFibre Mv).pairFibre.J N Y b e *ᵥ
            relTensorVec b (R.superComp Mv (B.leftFermion Mv) U V eqv s ξ b) z) =
          (R.fermionFibre Mv).pairFibre.J Y N b e *ᵥ relTensorVec e z
            (R.superComp Mv (B.leftFermion Mv) U V eqv s ξ e)) := by
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp at hs
  refine ⟨fun a b hab x hx => range_off_zero Mv R U V (B.leftFermion Mv) p hsum hab x hx,
    fun b ξ ζ => ?_, fun b ξ => R.superComp_fix Mv (B.leftFermion Mv) U V eqv s p hUp hVp ξ b,
    fun b v hv => R.exists_superComp_range Mv (B.leftFermion Mv) U V eqv s hs0 p
      (fun b' t h hh => by rw [hsum]; exact hh) b v hv,
    fun w Ce Co hU hV b ξ => superComp_scalarMap Mv R U V eqv s (B.leftFermion Mv) w Ce Co hU hV ξ b,
    fun c hU hV hγ ξ hξ b e z => ?_⟩
  · rw [R.dot_superComp Mv (B.leftFermion Mv) hu hw eqv s ξ ζ b, hs, one_mul]
  · have h := passage_superComp Mv R B c U V eqv s hU hV hγ ξ false (by simpa using hξ) b e z
    simpa using h

end SymPlGH.Paper.CoordsMatrices
