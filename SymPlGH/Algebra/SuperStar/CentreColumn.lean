module

public import SymPlGH.Algebra.SuperStar.StarBlocks
public import SymPlGH.Algebra.SuperStar.StarCorner
public import SymPlGH.Algebra.SuperStar.Rescale
public import SymPlGH.Algebra.SuperStar.EvenLoop
public import SymPlGH.Evaluation.Symmetric.SeparabilityFibre
public import SymPlGH.Evaluation.Frames.Projections

/-!
# The centre projection of a special finite `*`-superalgebra (Lemma 15.17)

Section 15 (the graded-simple blocks `B_i` of the vacuum `B = C_0` all have one dimension `d_B`: the centre
projection `Z` and the diagram `G := Z mu (Z (x) Z) mu^* Z` are actual, `G` has the eigenvalue `1 / d` on the unit of a
graded-simple block of dimension `d` and is zero on the other vectors of `Z`, and its serial powers are actual at one
boundary, so it has one nonzero eigenvalue), Lemma 15.21.

For a finite `*`-superalgebra `A` whose product is special, `m mᴴ = 1`:

* the cup closes to the unit, `∑_i e_i e_i^* = 1` (`sum_mul_sstar_single`), so the trace of a left
  multiplication is the counit, `Tr L_x = τ(x)` (`trace_leftMat`), and the separability operator fixes the
  even centre (`sep_mulVec_evenCentral`) and is idempotent (`sep_mul_sep`);
* for the blocks `z_l` of `A` (`EvenBlocks`, from `exists_blocks`, with isometries `V_l` onto `z_l A`), the trace
  of `z_l` is the dimension `k_l` of `z_l A` (`EvenBlocks.τ_z`), and the separability operator is the orthogonal
  projection onto the even centre, `sep x = ∑_l k_l⁻¹ ⟨z_l, x⟩ z_l` (`EvenBlocks.sep_mulVec`);
* the diagram `G = sep m (sep ⊗ sep) mᴴ sep` (`centreG`) is positive with `G z_l = k_l⁻¹ z_l`; when its powers
  lie on finitely many rays, the powers rule gives one nonzero eigenvalue, so all `k_l` are equal
  (`EvenBlocks.k_eq_of_powers`);
* then the column `m (1 ⊗ sep) mᴴ` is `d⁻¹ · 1` for the common dimension `d` (`EvenBlocks.column_eq`): it is
  the right multiplication by `∑_l k_l⁻¹ z_l`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Algebra.SuperStar.FinSuperStarAlgebra

open Matrix SymPlGH.Evaluation.Frames
open scoped BigOperators Kronecker ComplexOrder

/-! ### Pairings of vectors -/

section Pairings

variable {n ι : Type} [Fintype n]

/-- The Hermitian inner product is conjugate linear in its first argument. -/
theorem inner_smul_left' (c : ℂ) (v w : n → ℂ) : inner (c • v) w = star c * inner v w := by
  simp only [inner, star_smul, smul_dotProduct, smul_eq_mul]

/-- The Hermitian inner product is linear in its second argument. -/
theorem inner_smul_right' (c : ℂ) (v w : n → ℂ) : inner v (c • w) = c * inner v w := by
  simp only [inner, dotProduct_smul, smul_eq_mul]

/-- The inner product distributes over finite sums in its first argument. -/
theorem inner_sum_left' (s : Finset ι) (f : ι → n → ℂ) (w : n → ℂ) :
    inner (∑ i ∈ s, f i) w = ∑ i ∈ s, inner (f i) w := by
  simp only [inner, star_sum, sum_dotProduct]

/-- The inner product is additive over finite sums in its right argument. -/
theorem inner_sum_right' (s : Finset ι) (f : ι → n → ℂ) (w : n → ℂ) :
    inner w (∑ i ∈ s, f i) = ∑ i ∈ s, inner w (f i) := by
  simp only [inner, dotProduct_sum]

end Pairings

/-- Moving a matrix across the inner product replaces it by its conjugate transpose. -/
theorem inner_conjTranspose_mulVec' {p q : Type} [Fintype p] [Fintype q] (M : Matrix p q ℂ) (v : q → ℂ)
    (w : p → ℂ) : inner v (Mᴴ *ᵥ w) = inner (M *ᵥ v) w := by
  simp only [inner, dotProduct_mulVec, star_mulVec]

/-- A vector of a tensor square is determined by its pairings with the pure tensors. -/
theorem vec2_ext {n : ℕ} {v v' : Fin n × Fin n → ℂ}
    (h : ∀ a b : Fin n → ℂ, inner (vecTensor a b) v = inner (vecTensor a b) v') : v = v' := by
  funext ij
  obtain ⟨i, j⟩ := ij
  have := h (Pi.single i 1) (Pi.single j 1)
  rw [vecTensor_single_one] at this
  simpa [inner, dotProduct, Pi.single_apply] using this

/-- The inner product of `a ⊗ b` with `(P ⊗ Q) w` equals the inner product of `Pᴴ a ⊗ Qᴴ b` with
    `w`. -/
theorem inner_kron_mulVec {n : ℕ} (P Q : Matrix (Fin n) (Fin n) ℂ) (a b : Fin n → ℂ) (w : Fin n × Fin n → ℂ) :
    inner (vecTensor a b) ((P ⊗ₖ Q) *ᵥ w) = inner (vecTensor (Pᴴ *ᵥ a) (Qᴴ *ᵥ b)) w := by
  rw [← conjTranspose_conjTranspose (P ⊗ₖ Q), inner_conjTranspose_mulVec', conjTranspose_kronecker,
    kron_mulVec_vecTensor]

variable {A : FinSuperStarAlgebra}

/-- The product of two basis vectors is the column of structure constants at that pair. -/
theorem mul_single_single (a b : Fin A.N) :
    A.mul (Pi.single a 1) (Pi.single b 1) = fun k => A.m k (a, b) := by
  funext k
  simp only [mul, mulVec, dotProduct, vecTensor]
  rw [Finset.sum_eq_single (a, b)]
  · simp
  · rintro ⟨a', b'⟩ _ hne
    by_cases ha : a' = a
    · subst ha
      have hb : b' ≠ b := fun hb => hne (by rw [hb])
      simp [hb]
    · simp [Pi.single_apply, ha]
  · simp

/-- **The cup** `m^† u = ∑_i e_i ⊗ e_i^*`. -/
theorem mH_mulVec_u : A.mᴴ *ᵥ A.u = fun ab => A.sstar (Pi.single ab.1 1) ab.2 := by
  funext ab
  obtain ⟨a, b⟩ := ab
  show (A.mᴴ *ᵥ A.u) (a, b) = A.sstar (Pi.single a 1) b
  rw [sstar_single_apply, mul_single_single]
  simp only [mulVec, dotProduct, conjTranspose_apply, τ, star_sum, star_mul', _root_.star_star,
    Pi.star_apply]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

/-- The pairing with the adjoint of the product. -/
theorem inner_vecTensor_mH (a b x : Fin A.N → ℂ) :
    inner (vecTensor a b) (A.mᴴ *ᵥ x) = inner (A.mul a b) x :=
  inner_conjTranspose_mulVec' A.m (vecTensor a b) x

/-- The right multiplication by `z` has adjoint the right multiplication by `z^*`, as a pairing. -/
theorem inner_mul_right' (a z x : Fin A.N → ℂ) : inner (A.mul a z) x = inner a (A.mul x (A.sstar z)) := by
  rw [← inner_conj, inner_mul_right, inner_conj]

/-- The separability operator lands in the even centre. -/
theorem sep_evenCentral (x : Fin A.N → ℂ) : A.EvenCentral (A.sep *ᵥ x) :=
  evenCentral_of_supercentral (sep_supercentral x).1 (sep_supercentral x).2

/-- **The diagram `G` read in the algebra**: `sep m (sep ⊗ sep) mᴴ sep` (Lemma 15.17). -/
def centreG (A : FinSuperStarAlgebra) : Matrix (Fin A.N) (Fin A.N) ℂ :=
  A.sep * A.m * (A.sep ⊗ₖ A.sep) * A.mᴴ * A.sep

section Special

variable (hsp : A.m * A.mᴴ = 1)
include hsp

/-- **The cup of a special algebra closes to the unit**: `∑_i e_i e_i^* = 1`. -/
theorem sum_mul_sstar_single : ∑ i, A.mul (Pi.single i 1) (A.sstar (Pi.single i 1)) = A.u := by
  have hv : (fun ab : Fin A.N × Fin A.N => A.sstar (Pi.single ab.1 1) ab.2) =
      ∑ i, vecTensor (Pi.single i 1) (A.sstar (Pi.single i 1)) := by
    funext ab
    obtain ⟨a, b⟩ := ab
    simp [vecTensor, Finset.sum_apply, Pi.single_apply]
  calc ∑ i, A.mul (Pi.single i 1) (A.sstar (Pi.single i 1))
      = A.m *ᵥ ∑ i, vecTensor (Pi.single i 1) (A.sstar (Pi.single i 1)) := by
        rw [mulVec_sum]; rfl
    _ = A.u := by rw [← hv, ← mH_mulVec_u, mulVec_mulVec, hsp, one_mulVec]

/-- **The trace of a left multiplication is the counit** for a special algebra: `Tr L_x = τ(x)`. -/
theorem trace_leftMat (x : Fin A.N → ℂ) : (A.leftMat x).trace = A.τ x := by
  have hd : ∀ i, A.leftMat x i i = A.τ (A.mul (A.mul x (Pi.single i 1)) (A.sstar (Pi.single i 1))) := by
    intro i
    have h1 : A.leftMat x i i = inner (Pi.single i 1) (A.mul x (Pi.single i 1)) := by
      rw [← leftMat_mulVec]
      simp [inner, dotProduct, mulVec, Pi.single_apply]
    rw [h1, inner_eq_τ, τ_mul_comm]
  have hsum : ∑ i, A.mul (A.mul x (Pi.single i 1)) (A.sstar (Pi.single i 1)) = x := by
    calc _ = A.mul x (∑ i, A.mul (Pi.single i 1) (A.sstar (Pi.single i 1))) := by
          rw [mul_sum]; exact Finset.sum_congr rfl fun i _ => mul_assoc' _ _ _
      _ = x := by rw [sum_mul_sstar_single hsp, mul_one']
  rw [Matrix.trace]
  simp only [diag_apply, hd]
  rw [← τ_sum, hsum]

/-- **The separability operator fixes the even centre** of a special algebra. -/
theorem sep_mulVec_evenCentral {t : Fin A.N → ℂ} (ht : A.EvenCentral t) : A.sep *ᵥ t = t := by
  have he : ∀ y, A.γ *ᵥ y = y → A.mul y t = A.mul t y := fun y _ => ht.2 y
  have ho : ∀ y, A.γ *ᵥ y = -y → A.mul y t = A.mul (A.γ *ᵥ t) y := fun y _ => by
    rw [ht.1]; exact ht.2 y
  rw [sep_mulVec_supercentral he ho, sum_mul_sstar_single hsp, one_mul']

/-- **The separability operator of a special algebra is idempotent.** -/
theorem sep_mul_sep : A.sep * A.sep = A.sep :=
  mat_ext_mulVec fun x => by rw [← mulVec_mulVec, sep_mulVec_evenCentral hsp (sep_evenCentral x)]

end Special

/-! ### The blocks -/

/-- **The graded blocks of a finite `*`-superalgebra** (`exists_blocks`): even central self-adjoint
projections, nonzero, pairwise orthogonal, summing to the unit and spanning the even centre, with isometries
`V_l` onto the ranges `z_l A`. -/
structure EvenBlocks (A : FinSuperStarAlgebra) where
  r : ℕ
  z : Fin r → Fin A.N → ℂ
  central : ∀ l, A.EvenCentral (z l)
  sa : ∀ l, A.sstar (z l) = z l
  orth : ∀ l l', A.mul (z l) (z l') = if l = l' then z l else 0
  ne : ∀ l, z l ≠ 0
  sum : ∑ l, z l = A.u
  span : ∀ t, A.EvenCentral t → ∃ c : Fin r → ℂ, t = ∑ l, c l • z l
  k : Fin r → ℕ
  V : ∀ l, Matrix (Fin A.N) (Fin (k l)) ℂ
  iso : ∀ l, (V l)ᴴ * V l = 1
  range : ∀ l, V l * (V l)ᴴ = A.leftMat (z l)

/-- Every finite `*`-superalgebra has a decomposition into even central blocks. -/
theorem nonempty_evenBlocks (A : FinSuperStarAlgebra) : Nonempty A.EvenBlocks := by
  obtain ⟨r, z, hc, hs, ho, hn, hsum, hspan⟩ := exists_blocks A
  have hproj : ∀ l, ∃ (k : ℕ) (V : Matrix (Fin A.N) (Fin k) ℂ), Vᴴ * V = 1 ∧ V * Vᴴ = A.leftMat (z l) := by
    intro l
    refine exists_projection_isometry _ ?_ ?_
    · rw [← leftMat_star, hs]
    · rw [← leftMat_mul, ho, ite_eq_left rfl]
  choose k V hV1 hV2 using hproj
  exact ⟨⟨r, z, hc, hs, ho, hn, hsum, hspan, k, V, hV1, hV2⟩⟩

namespace EvenBlocks

variable (Z : A.EvenBlocks)

/-- Each central block idempotent is idempotent. -/
theorem idem (l : Fin Z.r) : A.mul (Z.z l) (Z.z l) = Z.z l := by rw [Z.orth, ite_eq_left rfl]

/-- The central block idempotents are orthogonal for the inner product, and the inner square of `z
    l` is its trace. -/
theorem inner_z (l l' : Fin Z.r) : inner (Z.z l) (Z.z l') = if l = l' then A.τ (Z.z l) else 0 := by
  rw [inner_eq_τ, Z.sa, Z.orth]
  split_ifs
  · rfl
  · simp [τ]

/-- The inner product of `z j` with a combination `∑ c l • z l` is `c j` times the trace of `z j`. -/
theorem inner_sum_right (c : Fin Z.r → ℂ) (j : Fin Z.r) :
    inner (Z.z j) (∑ l, c l • Z.z l) = c j * A.τ (Z.z j) := by
  have hz : ∀ l, inner (Z.z j) (c l • Z.z l) = if j = l then c l * A.τ (Z.z j) else 0 := fun l => by
    rw [inner_smul_right', Z.inner_z]
    split_ifs <;> simp
  rw [inner_sum_right']
  simp [hz]

/-- The inner product of a combination `∑ c l • z l` with `z j` is the conjugate of `c j` times the
    conjugate trace of `z j`. -/
theorem inner_sum_left (c : Fin Z.r → ℂ) (j : Fin Z.r) :
    inner (∑ l, c l • Z.z l) (Z.z j) = star (c j) * star (A.τ (Z.z j)) := by
  rw [← inner_conj, inner_sum_right, star_mul']

/-- The product of two combinations of a block family is the combination with pointwise products of
    coefficients. -/
theorem mul_sum_sum (α β : Fin Z.r → ℂ) :
    A.mul (∑ l, α l • Z.z l) (∑ l, β l • Z.z l) = ∑ l, (α l * β l) • Z.z l := by
  rw [sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [smul_mul, mul_sum]
  simp only [mul_smul, Z.orth, smul_ite, smul_zero]
  simp [smul_smul]

section Special

variable (hsp : A.m * A.mᴴ = 1)
include hsp

/-- **The trace of a block unit is the dimension of its block.** -/
theorem τ_z (l : Fin Z.r) : A.τ (Z.z l) = (Z.k l : ℂ) := by
  rw [← trace_leftMat hsp, ← Z.range l, Matrix.trace_mul_comm, Z.iso l, trace_one, Fintype.card_fin]

/-- The multiplicity of each block is nonzero as a complex number. -/
theorem k_ne_zero (l : Fin Z.r) : (Z.k l : ℂ) ≠ 0 := by
  rw [← Z.τ_z hsp]
  intro h0
  have := Z.inner_z l l
  rw [ite_eq_left rfl, h0] at this
  exact Z.ne l (inner_self_eq_zero' this)

/-- The multiplicity of each block is positive. -/
theorem k_pos (l : Fin Z.r) : 0 < Z.k l := by
  rcases Nat.eq_zero_or_pos (Z.k l) with h | h
  · exact absurd (by rw [h, Nat.cast_zero]) (Z.k_ne_zero hsp l)
  · exact h

/-- **The separability operator is the orthogonal projection onto the even centre**:
`sep x = ∑_l k_l⁻¹ ⟨z_l, x⟩ z_l`. -/
theorem sep_mulVec (x : Fin A.N → ℂ) :
    A.sep *ᵥ x = ∑ l, (((Z.k l : ℂ))⁻¹ * inner (Z.z l) x) • Z.z l := by
  obtain ⟨c, hcx⟩ := Z.span _ (sep_evenCentral x)
  have key : ∀ l, inner (Z.z l) (A.sep *ᵥ x) = inner (Z.z l) x := fun l => by
    conv_lhs => rw [← sep_conjTranspose (A := A)]
    rw [inner_conjTranspose_mulVec, sep_mulVec_evenCentral hsp (Z.central l)]
  rw [hcx]
  refine Finset.sum_congr rfl fun l _ => ?_
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  have h1 := key l
  rw [hcx, Z.inner_sum_right, Z.τ_z hsp] at h1
  rw [← h1]
  have hk := Z.k_ne_zero hsp l
  field_simp

/-- The tensor square of the separability operator against the cup of a block unit:
`(sep ⊗ sep) mᴴ z_l = k_l⁻¹ z_l ⊗ z_l`. -/
theorem sep_sep_mH_z (l : Fin Z.r) :
    (A.sep ⊗ₖ A.sep) *ᵥ (A.mᴴ *ᵥ Z.z l) = ((Z.k l : ℂ))⁻¹ • vecTensor (Z.z l) (Z.z l) := by
  refine vec2_ext fun a b => ?_
  rw [inner_kron_mulVec, sep_conjTranspose, inner_vecTensor_mH, Z.sep_mulVec hsp, Z.sep_mulVec hsp,
    Z.mul_sum_sum, Z.inner_sum_left, Z.τ_z hsp, inner_smul_right', inner_vecTensor]
  have hk := Z.k_ne_zero hsp l
  simp only [star_mul', star_inv₀, star_natCast, inner_conj]
  field_simp

/-- **`G` has the eigenvalue `k_l⁻¹` on the unit of the block `l`.** -/
theorem centreG_mulVec_z (l : Fin Z.r) : A.centreG *ᵥ Z.z l = ((Z.k l : ℂ))⁻¹ • Z.z l := by
  rw [centreG]
  simp only [← mulVec_mulVec]
  rw [sep_mulVec_evenCentral hsp (Z.central l), Z.sep_sep_mH_z hsp, mulVec_smul]
  change A.sep *ᵥ (((Z.k l : ℂ))⁻¹ • A.mul (Z.z l) (Z.z l)) = _
  rw [Z.idem, mulVec_smul, sep_mulVec_evenCentral hsp (Z.central l)]

omit Z in
/-- **`G` is positive.** -/
theorem centreG_posSemidef : A.centreG.PosSemidef := by
  have hss : (A.sep ⊗ₖ A.sep) * (A.sep ⊗ₖ A.sep)ᴴ = A.sep ⊗ₖ A.sep := by
    rw [conjTranspose_kronecker, sep_conjTranspose, ← mul_kronecker_mul, sep_mul_sep hsp]
  have e : A.centreG = (A.sep * A.m * (A.sep ⊗ₖ A.sep)) * (A.sep * A.m * (A.sep ⊗ₖ A.sep))ᴴ := by
    rw [centreG, conjTranspose_mul, conjTranspose_mul, sep_conjTranspose]
    calc A.sep * A.m * (A.sep ⊗ₖ A.sep) * A.mᴴ * A.sep
        = A.sep * A.m * ((A.sep ⊗ₖ A.sep) * (A.sep ⊗ₖ A.sep)ᴴ) * A.mᴴ * A.sep := by rw [hss]
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [e]
  exact posSemidef_self_mul_conjTranspose _

/-- **The powers rule makes all blocks of one dimension** (Lemma 15.17): when the powers of `G` lie on
finitely many rays, `G` has one nonzero eigenvalue, and `k_l` is its inverse for every block. -/
theorem k_eq_of_powers (hG : FinitePowerRays A.centreG) (l l' : Fin Z.r) : Z.k l = Z.k l' := by
  rcases powers_rule (centreG_posSemidef hsp) hG with h0 | ⟨c, hc, P, hP, hGP⟩
  · exfalso
    have h := Z.centreG_mulVec_z hsp l
    rw [h0, zero_mulVec] at h
    rcases smul_eq_zero.mp h.symm with h' | h'
    · exact Z.k_ne_zero hsp l (inv_eq_zero.mp h')
    · exact Z.ne l h'
  · have fix : ∀ j : Fin Z.r, (((c : ℂ) * (Z.k j : ℂ)) • P) *ᵥ Z.z j = Z.z j := fun j => by
      have h := Z.centreG_mulVec_z hsp j
      rw [hGP, smul_mulVec] at h
      rw [smul_mulVec, mul_comm, ← smul_smul, h, smul_smul, mul_inv_cancel₀ (Z.k_ne_zero hsp j), one_smul]
    have e : ∀ j : Fin Z.r, (c : ℂ) * (Z.k j : ℂ) = 1 := fun j =>
      smul_eq_self_of_fixed hP.idempotent (Z.ne j) (fix j)
    have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
    have : (Z.k l : ℂ) = (Z.k l' : ℂ) := by
      have h1 := e l
      rw [← e l'] at h1
      exact mul_left_cancel₀ hc' h1
    exact_mod_cast this

/-- The column against the even centre: `(1 ⊗ sep) mᴴ x = ∑_l k_l⁻¹ (x z_l) ⊗ z_l`. -/
theorem one_sep_mH (x : Fin A.N → ℂ) :
    (1 ⊗ₖ A.sep) *ᵥ (A.mᴴ *ᵥ x) = ∑ l, ((Z.k l : ℂ))⁻¹ • vecTensor (A.mul x (Z.z l)) (Z.z l) := by
  refine vec2_ext fun a b => ?_
  rw [inner_kron_mulVec, conjTranspose_one, one_mulVec, sep_conjTranspose, inner_vecTensor_mH,
    Z.sep_mulVec hsp, mul_sum, inner_sum_left', inner_sum_right']
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [mul_smul, inner_smul_left', inner_smul_right', inner_vecTensor, inner_mul_right', Z.sa]
  simp only [star_mul', star_inv₀, star_natCast, inner_conj]
  ring

/-- **The column is `d⁻¹ · 1`** when all blocks have the dimension `d` (Lemma 15.17). -/
theorem column_eq {d : ℕ} (hd : ∀ l, Z.k l = d) :
    A.m * ((1 : Matrix (Fin A.N) (Fin A.N) ℂ) ⊗ₖ A.sep) * A.mᴴ = ((d : ℂ))⁻¹ • 1 := by
  refine mat_ext_mulVec fun x => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, Z.one_sep_mH hsp, mulVec_sum, smul_mulVec, one_mulVec]
  simp only [mulVec_smul, hd]
  rw [← Finset.smul_sum]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
  calc ∑ l, A.m *ᵥ vecTensor (A.mul x (Z.z l)) (Z.z l) = ∑ l, A.mul x (Z.z l) := by
        refine Finset.sum_congr rfl fun l _ => ?_
        change A.mul (A.mul x (Z.z l)) (Z.z l) = _
        rw [mul_assoc', Z.idem]
    _ = x := by rw [← mul_sum, Z.sum, mul_one']

end Special

end EvenBlocks

end SymPlGH.Algebra.SuperStar.FinSuperStarAlgebra
