module

public import SymPlGH.Evaluation.Frames.Projections
public import SymPlGH.Evaluation.Frames.Point

/-!
# Transport of ranges

Section 13 in the orientation used by Theorem 17.5 and Lemma 17.6: for an actual unitary
`h: A ⊗ X → X ⊗ A` with `h(ω ⊗ x) = x ⊗ ω` and `h(a ⊗ η) = η ⊗ a` for nonzero anchors `ω, η`,
and an orthogonal projection `P` on `A` fixing `ω`, put `Z = h (P ⊗ 1) h†` and let `P'` be the
normalized partial trace of `Z` over the outer leg `X`. If the positive powers of `P'` lie on
finitely many rays, then `Z = 1 ⊗ P`, that is `h (P ⊗ 1) = (1 ⊗ P) h`.

Steps (as in the text): `P'` is a positive contraction fixing `ω`, hence a projection by the
powers rule; `Z (1 ⊗ (1 - P'))` has zero Hilbert–Schmidt norm, so `Z ≤ 1 ⊗ P'`, with equality by
the trace; evaluating `Z` on `η ⊗ a` gives `P' = P`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Structural

open Matrix SymPlGH.Evaluation.Frames
open scoped Kronecker ComplexOrder

variable {X A : Type} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A]

/-- The normalized partial trace over the outer (first) leg. -/
def closeOuter (Z : Matrix (X × A) (X × A) ℂ) : Matrix A A ℂ :=
  fun a b => (Fintype.card X : ℂ)⁻¹ * ∑ x, Z (x, a) (x, b)

/-- The slot embedding `a ↦ e_x ⊗ a`. -/
def slot (x : X) : Matrix (X × A) A ℂ := fun p b => if p.1 = x ∧ p.2 = b then 1 else 0

/-- The slot restriction, the adjoint of the slot embedding. -/
def unslot (x : X) : Matrix A (X × A) ℂ := fun b p => if p.1 = x ∧ p.2 = b then 1 else 0

omit [Fintype X] [Fintype A] in
/-- The adjoint of the slot inclusion at `x` is the slot projection `unslot x`. -/
theorem slot_conjTranspose (x : X) : (slot (A := A) x : Matrix (X × A) A ℂ)ᴴ = unslot x := by
  ext b p
  simp only [slot, unslot, conjTranspose_apply, apply_ite star, star_one, star_zero]

/-- The compression of an operator on `X ⊗ A` to the slot `x`. -/
def compress (x : X) (Z : Matrix (X × A) (X × A) ℂ) : Matrix A A ℂ := unslot (A := A) x * Z * slot (A := A) x

/-- Compressing by a slot inclusion reads a block. -/
theorem slot_compress (Z : Matrix (X × A) (X × A) ℂ) (x : X) (a b : A) :
    compress x Z a b = Z (x, a) (x, b) := by
  simp only [compress, slot, unslot, Matrix.mul_apply, Fintype.sum_prod_type, ite_mul, one_mul, zero_mul,
    mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single x, Finset.sum_eq_single b]
  · simp only [and_self, ite_true]
    rw [Finset.sum_eq_single x, Finset.sum_eq_single a] <;> simp_all
  · intro c _ hc; simp [hc]
  · simp
  · intro y _ hy; simp [hy]
  · simp

/-- Closing the outer factor is the average of the slot compressions. -/
theorem closeOuter_eq_sum (Z : Matrix (X × A) (X × A) ℂ) :
    closeOuter Z = (Fintype.card X : ℂ)⁻¹ • ∑ x, compress x Z := by
  ext a b
  simp only [closeOuter, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl fun x _ => (slot_compress Z x a b).symm

/-- The slot compressions of a Gram matrix are Gram matrices. -/
theorem compress_gram {Z : Matrix (X × A) (X × A) ℂ} (gram : Z = Zᴴ * Z) (x : X) :
    compress x Z = (Z * slot (A := A) x)ᴴ * (Z * slot (A := A) x) := by
  rw [conjTranspose_mul, slot_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc Zᴴ, ← gram,
    compress, Matrix.mul_assoc]

omit [DecidableEq A] in
/-- The trace of `Z * (1 ⊗ₖ Q)` is `card X` times the trace of `closeOuter Z * Q`. -/
theorem trace_mul_one_kron (Z : Matrix (X × A) (X × A) ℂ) (Q : Matrix A A ℂ) [Nonempty X] :
    (Z * ((1 : Matrix X X ℂ) ⊗ₖ Q)).trace = Fintype.card X * (closeOuter Z * Q).trace := by
  have hX : (Fintype.card X : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have lhs : (Z * ((1 : Matrix X X ℂ) ⊗ₖ Q)).trace = ∑ x, ∑ a, ∑ b, Z (x, a) (x, b) * Q b a := by
    simp only [trace, diag, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hy; simp [hy]
    · simp
  have rhs : (closeOuter Z * Q).trace =
      ∑ a, ∑ x, ∑ b, (Fintype.card X : ℂ)⁻¹ * (Z (x, a) (x, b) * Q b a) := by
    simp only [trace, diag, Matrix.mul_apply, closeOuter]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun b _ => mul_assoc _ _ _
  rw [lhs, rhs, Finset.mul_sum]
  simp_rw [Finset.mul_sum, ← mul_assoc, mul_inv_cancel₀ hX, one_mul]
  exact Finset.sum_comm

omit [DecidableEq A] in
/-- The trace of `1 ⊗ₖ Q` is `card X` times the trace of `Q`. -/
theorem trace_one_kron (Q : Matrix A A ℂ) :
    ((1 : Matrix X X ℂ) ⊗ₖ Q).trace = Fintype.card X * Q.trace := by
  rw [trace_kronecker, trace_one]

/-- **Transport of ranges** (for Lemma 17.6), closing the outer leg. -/
theorem transport_of_ranges [Nonempty X] (h : Matrix (X × A) (A × X) ℂ)
    (iso : hᴴ * h = 1)
    {ω : A → ℂ} (hω : ω ≠ 0) (anchorω : ∀ x : X → ℂ, h *ᵥ tensorVec ω x = tensorVec x ω)
    {η : X → ℂ} (hη : η ≠ 0) (anchorη : ∀ a : A → ℂ, h *ᵥ tensorVec a η = tensorVec η a)
    {P : Matrix A A ℂ} (hP : IsOrthProjection P) (fixP : P *ᵥ ω = ω)
    (rays : FinitePowerRays (closeOuter (h * (P ⊗ₖ (1 : Matrix X X ℂ)) * hᴴ))) :
    h * (P ⊗ₖ (1 : Matrix X X ℂ)) = ((1 : Matrix X X ℂ) ⊗ₖ P) * h := by
  set Z := h * (P ⊗ₖ (1 : Matrix X X ℂ)) * hᴴ with hZ
  clear_value Z
  have hX : (Fintype.card X : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have PI : IsOrthProjection (P ⊗ₖ (1 : Matrix X X ℂ)) := hP.kronecker IsOrthProjection.one
  have Zherm : Zᴴ = Z := by
    rw [hZ, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, PI.hermitian,
      Matrix.mul_assoc]
  have Zidem : Z * Z = Z := by
    rw [hZ]
    calc h * (P ⊗ₖ (1 : Matrix X X ℂ)) * hᴴ * (h * (P ⊗ₖ (1 : Matrix X X ℂ)) * hᴴ)
        = h * ((P ⊗ₖ (1 : Matrix X X ℂ)) * (hᴴ * h) * (P ⊗ₖ (1 : Matrix X X ℂ))) * hᴴ := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [iso, Matrix.mul_one, PI.idempotent]
  have Zgram : Z = Zᴴ * Z := by rw [Zherm, Zidem]
  -- `P'` is positive
  set P' := closeOuter Z with hP'
  have psd : P'.PosSemidef := by
    rw [hP', closeOuter_eq_sum]
    refine PosSemidef.smul ?_ ?_
    · refine posSemidef_sum _ fun x _ => ?_
      rw [compress_gram Zgram]; exact posSemidef_conjTranspose_mul_self _
    · have : (0 : ℂ) < (Fintype.card X : ℂ) := by exact_mod_cast Fintype.card_pos
      exact (inv_pos.mpr this).le
  -- `Z` fixes `x ⊗ ω`, so `P'` fixes `ω`
  have hinv : ∀ x : X → ℂ, hᴴ *ᵥ tensorVec x ω = tensorVec ω x := by
    intro x
    rw [← anchorω x, mulVec_mulVec, iso, one_mulVec]
  have Zfix : ∀ x : X → ℂ, Z *ᵥ tensorVec x ω = tensorVec x ω := by
    intro x
    rw [hZ, ← mulVec_mulVec, hinv, ← mulVec_mulVec, kronecker_mulVec_tensorVec, fixP, one_mulVec,
      anchorω]
  have fix' : P' *ᵥ ω = ω := by
    funext a
    have hx : ∀ x : X, ∑ b, Z (x, a) (x, b) * ω b = ω a := by
      intro x
      have := congrFun (Zfix (Pi.single x 1)) (x, a)
      simp only [mulVec, dotProduct, tensorVec, Fintype.sum_prod_type, Pi.single_apply] at this
      simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_zero, ite_true] at this
      simpa using this
    simp only [hP', closeOuter, mulVec, dotProduct]
    simp_rw [mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp_rw [hx, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ hX, one_mul]
  have proj : IsOrthProjection P' := projection_of_fixed psd rays hω fix'
  -- `Z (1 ⊗ (1 - P')) = 0`
  set Q := 1 - P' with hQ
  have Qproj := proj.compl
  set W := Z * ((1 : Matrix X X ℂ) ⊗ₖ Q) with hW
  have IQ : IsOrthProjection ((1 : Matrix X X ℂ) ⊗ₖ Q) := IsOrthProjection.one.kronecker Qproj
  have Wzero : W = 0 := by
    apply trace_conjTranspose_mul_self_eq_zero_iff.mp
    have : Wᴴ * W = ((1 : Matrix X X ℂ) ⊗ₖ Q) * Z * ((1 : Matrix X X ℂ) ⊗ₖ Q) := by
      rw [hW, conjTranspose_mul, IQ.hermitian, Zherm]
      conv_rhs => rw [← Zidem]
      simp only [Matrix.mul_assoc]
    rw [this, trace_mul_cycle, IQ.idempotent, trace_mul_comm, trace_mul_one_kron, ← hP', hQ,
      Matrix.mul_sub, Matrix.mul_one, proj.idempotent, sub_self, trace_zero, mul_zero]
  have Zright : Z * ((1 : Matrix X X ℂ) ⊗ₖ P') = Z := by
    have split : (1 : Matrix X X ℂ) ⊗ₖ Q + (1 : Matrix X X ℂ) ⊗ₖ P' = 1 := by
      rw [← kronecker_add, hQ, sub_add_cancel, one_kronecker_one]
    have e : Z = W + Z * ((1 : Matrix X X ℂ) ⊗ₖ P') := by
      rw [hW, ← Matrix.mul_add, split, Matrix.mul_one]
    rw [Wzero, zero_add] at e
    exact e.symm
  have Zleft : ((1 : Matrix X X ℂ) ⊗ₖ P') * Z = Z := by
    have := congrArg conjTranspose Zright
    rwa [conjTranspose_mul, Zherm, conjTranspose_kronecker, conjTranspose_one,
      proj.hermitian] at this
  have IP : IsOrthProjection ((1 : Matrix X X ℂ) ⊗ₖ P') := IsOrthProjection.one.kronecker proj
  have Zeq : Z = (1 : Matrix X X ℂ) ⊗ₖ P' := by
    set T := ((1 : Matrix X X ℂ) ⊗ₖ P') - Z with hT
    have Tform : T = ((1 - Z) * ((1 : Matrix X X ℂ) ⊗ₖ P'))ᴴ * ((1 - Z) * ((1 : Matrix X X ℂ) ⊗ₖ P')) := by
      have Zc : IsOrthProjection (1 - Z) := (⟨Zidem, Zherm⟩ : IsOrthProjection Z).compl
      rw [conjTranspose_mul, IP.hermitian, Zc.hermitian]
      calc T = ((1 : Matrix X X ℂ) ⊗ₖ P') * ((1 : Matrix X X ℂ) ⊗ₖ P') -
            ((1 : Matrix X X ℂ) ⊗ₖ P') * Z * ((1 : Matrix X X ℂ) ⊗ₖ P') := by
            rw [IP.idempotent, Zleft, Zright]
        _ = ((1 : Matrix X X ℂ) ⊗ₖ P') * ((1 - Z) * (1 - Z)) * ((1 : Matrix X X ℂ) ⊗ₖ P') := by
            rw [Zc.idempotent, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
        _ = _ := by simp only [Matrix.mul_assoc]
    have Tpsd : T.PosSemidef := by rw [Tform]; exact posSemidef_conjTranspose_mul_self _
    have trT : T.trace = 0 := by
      have tZ : Z.trace = Fintype.card X * P'.trace := by
        have := trace_mul_one_kron Z (1 : Matrix A A ℂ)
        rwa [one_kronecker_one, Matrix.mul_one, Matrix.mul_one, ← hP'] at this
      rw [hT, trace_sub, trace_one_kron, tZ, sub_self]
    exact (sub_eq_zero.mp ((Tpsd.trace_eq_zero_iff).mp trT)).symm
  -- `P' = P` from the second anchor
  have hinvη : ∀ a : A → ℂ, hᴴ *ᵥ tensorVec η a = tensorVec a η := by
    intro a
    rw [← anchorη a, mulVec_mulVec, iso, one_mulVec]
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, η x₀ ≠ 0 := by
    by_contra hcon; push Not at hcon; exact hη (funext hcon)
  have PP : P' = P := by
    ext a b
    have e1 : Z *ᵥ tensorVec η (Pi.single b 1) = tensorVec η (P *ᵥ Pi.single b 1) := by
      rw [hZ, ← mulVec_mulVec, hinvη, ← mulVec_mulVec, kronecker_mulVec_tensorVec, one_mulVec,
        anchorη]
    rw [Zeq, kronecker_mulVec_tensorVec, one_mulVec] at e1
    have := congrFun e1 (x₀, a)
    simp only [tensorVec] at this
    have e2 : ∀ M : Matrix A A ℂ, (M *ᵥ Pi.single b 1) a = M a b := fun M => by
      simp [mulVec, dotProduct, Pi.single_apply]
    rw [e2, e2] at this
    exact mul_left_cancel₀ hx₀ this
  rw [PP] at Zeq
  calc h * (P ⊗ₖ (1 : Matrix X X ℂ)) = h * (P ⊗ₖ (1 : Matrix X X ℂ)) * (hᴴ * h) := by
        rw [iso, Matrix.mul_one]
    _ = Z * h := by rw [hZ]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [Zeq]

/-- The mirror reading `h'(x ⊗ a) = k(a ⊗ x)` of an operator `k : X ⊗ A → A ⊗ X`. -/
def mirrorReading (k : Matrix (A × X) (X × A) ℂ) : Matrix (X × A) (A × X) ℂ :=
  k.submatrix (Equiv.prodComm X A) (Equiv.prodComm A X)

omit [Fintype X] [Fintype A] [DecidableEq A] in
/-- Swapping the factors of `1 ⊗ₖ P` gives `P ⊗ₖ 1`. -/
theorem kron_one_submatrix (P : Matrix A A ℂ) :
    ((1 : Matrix X X ℂ) ⊗ₖ P).submatrix (Equiv.prodComm A X) (Equiv.prodComm A X) =
      P ⊗ₖ (1 : Matrix X X ℂ) := by
  ext ⟨a, x⟩ ⟨b, y⟩
  simp [kroneckerMap_apply, mul_comm]

omit [Fintype X] [Fintype A] [DecidableEq A] in
/-- Swapping the factors of `P ⊗ₖ 1` gives `1 ⊗ₖ P`. -/
theorem one_kron_submatrix (P : Matrix A A ℂ) :
    (P ⊗ₖ (1 : Matrix X X ℂ)).submatrix (Equiv.prodComm X A) (Equiv.prodComm X A) =
      (1 : Matrix X X ℂ) ⊗ₖ P := by
  ext ⟨x, a⟩ ⟨y, b⟩
  simp [kroneckerMap_apply, mul_comm]

/-- **Transport of ranges, closing the other outer leg** (Lemma 13.3, closing the first factor of
`h : A ⊗ X → X ⊗ B` instead), in the orientation `k : X ⊗ A → A ⊗ X`. -/
theorem transport_of_ranges_mirror [Nonempty X] (k : Matrix (A × X) (X × A) ℂ)
    (iso : kᴴ * k = 1)
    {ω : A → ℂ} (hω : ω ≠ 0) (anchorω : ∀ x : X → ℂ, k *ᵥ tensorVec x ω = tensorVec ω x)
    {η : X → ℂ} (hη : η ≠ 0) (anchorη : ∀ a : A → ℂ, k *ᵥ tensorVec η a = tensorVec a η)
    {P : Matrix A A ℂ} (hP : IsOrthProjection P) (fixP : P *ᵥ ω = ω)
    (rays : FinitePowerRays (closeOuter (mirrorReading k * (P ⊗ₖ (1 : Matrix X X ℂ)) *
      (mirrorReading k)ᴴ))) :
    k * ((1 : Matrix X X ℂ) ⊗ₖ P) = (P ⊗ₖ (1 : Matrix X X ℂ)) * k := by
  set e₁ := Equiv.prodComm X A
  set e₂ := Equiv.prodComm A X
  have isoM : (mirrorReading k)ᴴ * mirrorReading k = 1 := by
    rw [mirrorReading, conjTranspose_submatrix, submatrix_mul_equiv, iso, submatrix_one_equiv]
  have swapVec : ∀ (u : A → ℂ) (v : X → ℂ), tensorVec u v ∘ e₂.symm = tensorVec v u := by
    intro u v; funext p; simp [e₂, tensorVec, mul_comm]
  have aω : ∀ x : X → ℂ, mirrorReading k *ᵥ tensorVec ω x = tensorVec x ω := by
    intro x
    rw [mirrorReading, submatrix_mulVec_equiv, swapVec, anchorω]
    funext p; simp [tensorVec, mul_comm]
  have aη : ∀ a : A → ℂ, mirrorReading k *ᵥ tensorVec a η = tensorVec η a := by
    intro a
    rw [mirrorReading, submatrix_mulVec_equiv, swapVec, anchorη]
    funext p; simp [tensorVec, mul_comm]
  have main := transport_of_ranges (mirrorReading k) isoM hω aω hη aη hP fixP rays
  have lhs : mirrorReading k * (P ⊗ₖ (1 : Matrix X X ℂ)) =
      (k * ((1 : Matrix X X ℂ) ⊗ₖ P)).submatrix e₁ e₂ := by
    rw [mirrorReading, ← kron_one_submatrix P, submatrix_mul_equiv]
  have rhs : ((1 : Matrix X X ℂ) ⊗ₖ P) * mirrorReading k =
      ((P ⊗ₖ (1 : Matrix X X ℂ)) * k).submatrix e₁ e₂ := by
    rw [mirrorReading, ← one_kron_submatrix P, submatrix_mul_equiv]
  rw [lhs, rhs] at main
  have := congrArg (fun M => M.submatrix e₁.symm e₂.symm) main
  simpa [Matrix.submatrix_submatrix] using this

end SymPlGH.Evaluation.Structural
