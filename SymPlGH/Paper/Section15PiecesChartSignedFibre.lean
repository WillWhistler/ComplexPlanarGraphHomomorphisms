module

public import SymPlGH.Algebra.SuperStar.StarMatrixUnits

/-!
# The summand fibres of a special superalgebra are graded-simple of the residual dimension (Lemma 15.72, Step 8)

Let `A` be a finite `*`-superalgebra with a special product, `m mᴴ = 1`, read in signed coordinates (at the cut `e`,
the fibre of the bundle of `𝔄` with the numbering adjoined). In such an algebra the even central self-adjoint
projections are sums of the units `z_l` of its graded-simple summands, the trace `τ(z_l)` being the dimension of the
summand. When all summands have one dimension `d`, an even central idempotent of trace `d` is the unit of one summand,
and its corner is that summand: graded-simple of dimension `d`.

* `evenCentral_idem_eq_sum_indicator`: an even central idempotent is `∑_l c_l z_l` with every `c_l ∈ {0, 1}`;
* `eq_block_of_τ`: **an even central idempotent of trace `d`**, when all summands have the dimension `d`, is the unit
  of one summand;
* `blocks_k_of_column`: the column `m (1 ⊗ sep) mᴴ = d⁻¹ · 1` makes every summand of dimension `d`;
* `summandFibre_gradedSimple`: **the summand fibre**: for such an idempotent `p` and an isometry `V` onto `p A`
  (`V Vᴴ = L_p`), the corner of `p` in the coordinates of `V` is graded-simple, of dimension `d`;
* `exists_summandFibre`: the summand fibre with its embedding: graded-simple of dimension `d`, carried by `V` into `A`
  with its product, unit `p`, parity and star.

Paper: Lemma 15.72 (Step 8, the calculus of the lifts: the bundle of `𝔄` cut by `e` is a sum of graded-simple summands
of dimension `d`, and its part at a numbered summand is one of them); Lemma 15.63 (Step 3); Lemma 15.17.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH.Algebra.SuperStar SymPlGH.Algebra.SuperStar.FinSuperStarAlgebra
open scoped BigOperators Kronecker

variable {A : FinSuperStarAlgebra}

/-- **An even central idempotent is a sum of summand units**: `p = ∑_l c_l z_l` with every `c_l` equal to `0` or `1`. -/
theorem evenCentral_idem_eq_sum_indicator (Z : A.EvenBlocks) {p : Fin A.N → ℂ} (hp : A.EvenCentral p)
    (hpp : A.mul p p = p) :
    ∃ c : Fin Z.r → ℂ, p = ∑ l, c l • Z.z l ∧ ∀ l, c l = 0 ∨ c l = 1 := by
  obtain ⟨c, rfl⟩ := Z.span p hp
  refine ⟨c, rfl, fun l => ?_⟩
  have h := Z.mul_sum_sum c c
  rw [hpp] at h
  have hl : A.mul (∑ j, c j • Z.z j) (Z.z l) = c l • Z.z l := by
    rw [sum_mul]
    simp only [smul_mul, Z.orth]
    rw [Finset.sum_eq_single l (fun j _ hj => by rw [ite_eq_right hj, smul_zero])
      (fun h => absurd (Finset.mem_univ l) h), ite_eq_left rfl]
  have hl' : A.mul (∑ j, (c j * c j) • Z.z j) (Z.z l) = (c l * c l) • Z.z l := by
    rw [sum_mul]
    simp only [smul_mul, Z.orth]
    rw [Finset.sum_eq_single l (fun j _ hj => by rw [ite_eq_right hj, smul_zero])
      (fun h => absurd (Finset.mem_univ l) h), ite_eq_left rfl]
  have e : (c l * c l) • Z.z l = c l • Z.z l := by rw [← hl', ← h, hl]
  have h0 : (c l * c l - c l) • Z.z l = 0 := by rw [sub_smul, e, sub_self]
  have hc : c l * (c l - 1) = 0 := by
    rw [_root_.mul_sub, _root_.mul_one]
    exact (smul_eq_zero.mp h0).resolve_right (Z.ne l)
  rcases mul_eq_zero.mp hc with h1 | h1
  · exact Or.inl h1
  · exact Or.inr (sub_eq_zero.mp h1)

/-- A sum of numbers each `0` or `1` equal to `1` has exactly one term `1`. -/
theorem exists_unique_one_of_sum_eq_one {r : ℕ} (c : Fin r → ℂ) (hc : ∀ l, c l = 0 ∨ c l = 1)
    (hs : ∑ l, c l = 1) : ∃ l, c l = 1 ∧ ∀ l', l' ≠ l → c l' = 0 := by
  classical
  let T := Finset.univ.filter fun l => c l = 1
  have hsum : ∑ l, c l = (T.card : ℂ) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun l => c l = 1)]
    have h2 : ∑ l ∈ Finset.univ.filter (fun l => ¬ c l = 1), c l = 0 :=
      Finset.sum_eq_zero fun l hl => ((hc l).resolve_right (Finset.mem_filter.mp hl).2)
    rw [h2, add_zero, Finset.sum_congr rfl fun l hl => (Finset.mem_filter.mp hl).2]
    simp [T]
  rw [hsum] at hs
  have hT : T.card = 1 := by exact_mod_cast hs
  obtain ⟨l, hl⟩ := Finset.card_eq_one.mp hT
  have hmem : ∀ l', c l' = 1 ↔ l' = l := fun l' => by
    have : l' ∈ T ↔ l' ∈ ({l} : Finset (Fin r)) := by rw [hl]
    simpa [T] using this
  refine ⟨l, (hmem l).mpr rfl, fun l' hl' => (hc l').resolve_right fun h => hl' ((hmem l').mp h)⟩

section Special

variable (hsp : A.m * A.mᴴ = 1)
include hsp

/-- **An even central idempotent of trace `d` is the unit of one summand**, when all summands have the dimension
`d > 0`. -/
theorem eq_block_of_τ (Z : A.EvenBlocks) {d : ℕ} (hd0 : 0 < d) (hd : ∀ l, Z.k l = d) {p : Fin A.N → ℂ}
    (hp : A.EvenCentral p) (hpp : A.mul p p = p) (hτ : A.τ p = d) : ∃ l, p = Z.z l := by
  obtain ⟨c, rfl, hc⟩ := evenCentral_idem_eq_sum_indicator Z hp hpp
  have hs : ∑ l, c l = 1 := by
    rw [τ_sum] at hτ
    simp only [τ_smul, Z.τ_z hsp, hd] at hτ
    rw [← Finset.sum_mul] at hτ
    have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd0.ne'
    exact mul_right_cancel₀ hd' (by rw [hτ, one_mul])
  obtain ⟨l, h1, h0⟩ := exists_unique_one_of_sum_eq_one c hc hs
  refine ⟨l, ?_⟩
  rw [Finset.sum_eq_single l (fun j _ hj => by rw [h0 j hj, zero_smul])
    (fun h => absurd (Finset.mem_univ l) h), h1, one_smul]

/-- **The column fixes the dimensions of the summands**: when `m (1 ⊗ sep) mᴴ = d⁻¹ · 1`, every summand of `A` has the
dimension `d`. -/
theorem blocks_k_of_column {d : ℕ} (hd0 : 0 < d)
    (hcol : A.m * ((1 : Matrix (Fin A.N) (Fin A.N) ℂ) ⊗ₖ A.sep) * A.mᴴ = ((d : ℂ))⁻¹ • 1)
    (Z : A.EvenBlocks) (l : Fin Z.r) : Z.k l = d := by
  have h := congrArg (· *ᵥ Z.z l) hcol
  rw [← mulVec_mulVec, ← mulVec_mulVec, Z.one_sep_mH hsp, mulVec_sum, smul_mulVec, one_mulVec] at h
  have hl : ∀ j, A.m *ᵥ (((Z.k j : ℂ))⁻¹ • vecTensor (A.mul (Z.z l) (Z.z j)) (Z.z j)) =
      if l = j then ((Z.k l : ℂ))⁻¹ • Z.z l else 0 := fun j => by
    rw [mulVec_smul, Z.orth]
    split_ifs with hj
    · subst hj
      change ((Z.k l : ℂ))⁻¹ • A.mul (Z.z l) (Z.z l) = _
      rw [Z.idem]
    · rw [show vecTensor (0 : Fin A.N → ℂ) (Z.z j) = 0 from funext fun _ => by simp [vecTensor], mulVec_zero,
        smul_zero]
  simp only [hl, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h
  have e : (((Z.k l : ℂ))⁻¹ - ((d : ℂ))⁻¹) • Z.z l = 0 := by rw [sub_smul, h, sub_self]
  have e' := (smul_eq_zero.mp e).resolve_right (Z.ne l)
  have hk := Z.k_ne_zero hsp l
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd0.ne'
  have : (Z.k l : ℂ) = d := inv_injective (sub_eq_zero.mp e')
  exact_mod_cast this

variable {p : Fin A.N → ℂ} (hp : A.EvenCentral p) (hpp : A.mul p p = p) (hps : A.sstar p = p) {k : ℕ}
  {V : Matrix (Fin A.N) (Fin k) ℂ} (hV1 : Vᴴ * V = 1) (hV2 : V * Vᴴ = A.leftMat p)

omit hp hpp hps in
include hV1 hV2 in
/-- The dimension of the corner of `p` is the trace of `p`. -/
theorem corner_k_eq_τ : (k : ℂ) = A.τ p := by
  rw [← trace_leftMat hsp, ← hV2, Matrix.trace_mul_comm, hV1, trace_one, Fintype.card_fin]

/-- **The summand fibre is graded-simple of dimension `d`** (Lemma 15.72, Step 8): when all summands of a special `A`
have the dimension `d > 0`, the corner of an even central self-adjoint idempotent `p` of trace `d`, in the coordinates
of an isometry `V` onto `p A`, is graded-simple, and `V` has `d` columns. -/
theorem summandFibre_gradedSimple {d : ℕ} (hd0 : 0 < d) (hd : ∀ (Z : A.EvenBlocks) l, Z.k l = d)
    (hτ : A.τ p = d) : (corner hp hpp hps hV1 hV2).GradedSimple ∧ k = d := by
  obtain ⟨Z⟩ := nonempty_evenBlocks A
  obtain ⟨l, hl⟩ := eq_block_of_τ hsp Z hd0 (hd Z) hp hpp hτ
  refine ⟨corner_gradedSimple hp hpp hps hV1 hV2 fun e he hee hez => ?_, ?_⟩
  · subst hl
    exact Z.z_minimal l he hee hez
  · have := corner_k_eq_τ hsp hV1 hV2
    rw [hτ] at this
    exact_mod_cast this

omit hp hpp hps hV1 hV2 in
/-- **The summand fibre with its embedding** (Lemma 15.72, Step 8): for an even central self-adjoint idempotent `p` of
trace `d` of a special `A` all of whose summands have the dimension `d > 0`, there are a graded-simple algebra `B` of
dimension `d` and an isometry `V` onto `p A`, `V Vᴴ = L_p`, carrying the product, the unit, the parity and the star of
`B` to those of `A`: `V (x y) = (V x)(V y)`, `V 1 = p`, `γ V = V γ_B`, `V x^* = (V x)^*`. -/
theorem exists_summandFibre {d : ℕ} (hd0 : 0 < d) (hd : ∀ (Z : A.EvenBlocks) l, Z.k l = d)
    (hp : A.EvenCentral p) (hpp : A.mul p p = p) (hps : A.sstar p = p) (hτ : A.τ p = d) :
    ∃ (B : FinSuperStarAlgebra) (V : Matrix (Fin A.N) (Fin B.N) ℂ), B.GradedSimple ∧ B.N = d ∧
      Vᴴ * V = 1 ∧ V * Vᴴ = A.leftMat p ∧
      (∀ x y, V *ᵥ B.mul x y = A.mul (V *ᵥ x) (V *ᵥ y)) ∧ V *ᵥ B.u = p ∧
      A.γ * V = V * B.γ ∧ (∀ x, V *ᵥ B.sstar x = A.sstar (V *ᵥ x)) := by
  have hpsa : (A.leftMat p)ᴴ = A.leftMat p := by rw [← leftMat_star, hps]
  have hpid : A.leftMat p * A.leftMat p = A.leftMat p := by rw [← leftMat_mul, hpp]
  obtain ⟨k, V, hV1, hV2⟩ := exists_projection_isometry (A.leftMat p) hpsa hpid
  obtain ⟨hs, hk⟩ := summandFibre_gradedSimple hsp hp hpp hps hV1 hV2 hd0 hd hτ
  refine ⟨corner hp hpp hps hV1 hV2, V, hs, hk, hV1, hV2, corner_mul hp hpp hps hV1 hV2,
    corner_u_eq hp hpp hps hV1 hV2, ?_, fun x => corner_st_eq hp hpp hps hV1 hV2 x⟩
  refine Matrix.toLin'.injective (LinearMap.ext fun x => ?_)
  change (A.γ * V) *ᵥ x = (V * (corner hp hpp hps hV1 hV2).γ) *ᵥ x
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  exact (corner_γ_eq hp hpp hps hV1 hV2 x).symm

end Special

/-! ### The summand fibre and its isometry, as definitions -/

section Defs

variable (A) (p : Fin A.N → ℂ)

/-- The isometry onto `p A` exists for a self-adjoint idempotent `p`. -/
theorem exists_summandIso (hpp : A.mul p p = p) (hps : A.sstar p = p) :
    ∃ (k : ℕ) (V : Matrix (Fin A.N) (Fin k) ℂ), Vᴴ * V = 1 ∧ V * Vᴴ = A.leftMat p :=
  exists_projection_isometry (A.leftMat p) (by rw [← leftMat_star, hps]) (by rw [← leftMat_mul, hpp])

/-- The dimension of the summand fibre `p A`. -/
def summandDim (hpp : A.mul p p = p) (hps : A.sstar p = p) : ℕ := (exists_summandIso A p hpp hps).choose

/-- **The isometry `V_p` onto the summand fibre `p A`**: `V_pᴴ V_p = 1`, `V_p V_pᴴ = L_p`. -/
def summandIso (hpp : A.mul p p = p) (hps : A.sstar p = p) : Matrix (Fin A.N) (Fin (summandDim A p hpp hps)) ℂ :=
  (exists_summandIso A p hpp hps).choose_spec.choose

theorem summandIso_iso (hpp : A.mul p p = p) (hps : A.sstar p = p) :
    (summandIso A p hpp hps)ᴴ * summandIso A p hpp hps = 1 :=
  (exists_summandIso A p hpp hps).choose_spec.choose_spec.1

theorem summandIso_range (hpp : A.mul p p = p) (hps : A.sstar p = p) :
    summandIso A p hpp hps * (summandIso A p hpp hps)ᴴ = A.leftMat p :=
  (exists_summandIso A p hpp hps).choose_spec.choose_spec.2

/-- **The summand fibre `B_p = p A`** of an even central self-adjoint idempotent `p`, in the coordinates of its
isometry `V_p`. -/
abbrev summandAlg (hp : A.EvenCentral p) (hpp : A.mul p p = p) (hps : A.sstar p = p) : FinSuperStarAlgebra :=
  corner hp hpp hps (summandIso_iso A p hpp hps) (summandIso_range A p hpp hps)

variable {A p}

/-- **The summand fibre is graded-simple of dimension `d`** when `A` is special, all its summands have the dimension
`d > 0`, and `τ p = d` (Lemma 15.72, Step 8). -/
theorem summandAlg_gradedSimple (hsp : A.m * A.mᴴ = 1) {d : ℕ} (hd0 : 0 < d) (hd : ∀ (Z : A.EvenBlocks) l, Z.k l = d)
    (hp : A.EvenCentral p) (hpp : A.mul p p = p) (hps : A.sstar p = p) (hτ : A.τ p = d) :
    (summandAlg A p hp hpp hps).GradedSimple ∧ (summandAlg A p hp hpp hps).N = d :=
  summandFibre_gradedSimple hsp hp hpp hps (summandIso_iso A p hpp hps) (summandIso_range A p hpp hps) hd0 hd hτ

/-- `V_p` carries the product of the summand fibre to that of `A`. -/
theorem summandIso_mul (hp : A.EvenCentral p) (hpp : A.mul p p = p) (hps : A.sstar p = p)
    (x y : Fin (summandAlg A p hp hpp hps).N → ℂ) :
    summandIso A p hpp hps *ᵥ (summandAlg A p hp hpp hps).mul x y =
      A.mul (summandIso A p hpp hps *ᵥ x) (summandIso A p hpp hps *ᵥ y) :=
  corner_mul hp hpp hps (summandIso_iso A p hpp hps) (summandIso_range A p hpp hps) x y

/-- `V_p` carries the unit of the summand fibre to `p`. -/
theorem summandIso_u (hp : A.EvenCentral p) (hpp : A.mul p p = p) (hps : A.sstar p = p) :
    summandIso A p hpp hps *ᵥ (summandAlg A p hp hpp hps).u = p :=
  corner_u_eq hp hpp hps (summandIso_iso A p hpp hps) (summandIso_range A p hpp hps)

/-- `V_p` carries the parity of the summand fibre to that of `A`. -/
theorem summandIso_γ (hp : A.EvenCentral p) (hpp : A.mul p p = p) (hps : A.sstar p = p) :
    A.γ * summandIso A p hpp hps = summandIso A p hpp hps * (summandAlg A p hp hpp hps).γ := by
  refine Matrix.toLin'.injective (LinearMap.ext fun x => ?_)
  change (A.γ * _) *ᵥ x = (_ * (summandAlg A p hp hpp hps).γ) *ᵥ x
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  exact (corner_γ_eq hp hpp hps (summandIso_iso A p hpp hps) (summandIso_range A p hpp hps) x).symm

/-- `V_p` carries the star of the summand fibre to that of `A`. -/
theorem summandIso_sstar (hp : A.EvenCentral p) (hpp : A.mul p p = p) (hps : A.sstar p = p)
    (x : Fin (summandAlg A p hp hpp hps).N → ℂ) :
    summandIso A p hpp hps *ᵥ (summandAlg A p hp hpp hps).sstar x = A.sstar (summandIso A p hpp hps *ᵥ x) :=
  corner_st_eq hp hpp hps (summandIso_iso A p hpp hps) (summandIso_range A p hpp hps) x

end Defs

/-! ### A minimal summand lies in one ideal of a decomposition -/

section Ideals

/-- **A minimal even central idempotent lies in exactly one ideal of a decomposition** (Lemma 15.72, Step 8: each
numbered summand, cut by `e`, lies in the lift at one place): for even central idempotents `q_c`, pairwise orthogonal
with the sum `1`, and a nonzero even central idempotent `p` minimal among the even central idempotents, there is one
`c` with `p q_c = p`, and `p q_{c'} = 0` for the others. -/
theorem exists_unique_ideal_of_minimal {ι : Type} [Fintype ι] [DecidableEq ι] (qc : ι → Fin A.N → ℂ)
    (hq : ∀ c, A.EvenCentral (qc c)) (hqq : ∀ c c', A.mul (qc c) (qc c') = if c = c' then qc c else 0)
    (hsum : ∑ c, qc c = A.u) {p : Fin A.N → ℂ} (hp : A.EvenCentral p) (hpp : A.mul p p = p) (hp0 : p ≠ 0)
    (hmin : ∀ e, A.EvenCentral e → A.mul e e = e → A.mul e p = e → e = 0 ∨ e = p) :
    ∃ c, A.mul p (qc c) = p ∧ ∀ c', c' ≠ c → A.mul p (qc c') = 0 := by
  have hidem : ∀ c, A.mul (A.mul p (qc c)) (A.mul p (qc c)) = A.mul p (qc c) := fun c => by
    rw [mul_assoc', ← mul_assoc' (qc c) p (qc c), ← (hq c).2 p, mul_assoc', hqq, ite_eq_left rfl, ← mul_assoc', hpp]
  have hbelow : ∀ c, A.mul (A.mul p (qc c)) p = A.mul p (qc c) := fun c => by
    rw [mul_assoc', ← (hq c).2 p, ← mul_assoc', hpp]
  have hcen : ∀ c, A.EvenCentral (A.mul p (qc c)) := fun c => evenCentral_mul hp (hq c)
  have hcase : ∀ c, A.mul p (qc c) = 0 ∨ A.mul p (qc c) = p := fun c => hmin _ (hcen c) (hidem c) (hbelow c)
  have hs : ∑ c, A.mul p (qc c) = p := by rw [← mul_sum, hsum, mul_one']
  by_contra hno
  push Not at hno
  have hall : ∀ c, A.mul p (qc c) = 0 := by
    intro c
    rcases hcase c with h | h
    · exact h
    · exfalso
      obtain ⟨c', hc', hne⟩ := hno c h
      rcases hcase c' with h' | h'
      · exact hne h'
      · apply hp0
        have : A.mul (A.mul p (qc c)) (A.mul p (qc c')) = p := by rw [h, h', hpp]
        rw [← this, mul_assoc', ← mul_assoc' (qc c) p (qc c'), ← (hq c).2 p, mul_assoc', hqq, ite_eq_right (Ne.symm hc'),
          mul_zero, mul_zero]
  apply hp0
  rw [← hs]
  exact Finset.sum_eq_zero fun c _ => hall c

/-- A summand unit of `A` is minimal and nonzero, so it lies in one ideal of a decomposition. -/
theorem block_exists_unique_ideal (Z : A.EvenBlocks) (l : Fin Z.r) {ι : Type} [Fintype ι] [DecidableEq ι]
    (qc : ι → Fin A.N → ℂ) (hq : ∀ c, A.EvenCentral (qc c))
    (hqq : ∀ c c', A.mul (qc c) (qc c') = if c = c' then qc c else 0) (hsum : ∑ c, qc c = A.u) :
    ∃ c, A.mul (Z.z l) (qc c) = Z.z l ∧ ∀ c', c' ≠ c → A.mul (Z.z l) (qc c') = 0 :=
  exists_unique_ideal_of_minimal qc hq hqq hsum (Z.central l) (Z.idem l) (Z.ne l)
    fun _ he hee hez => Z.z_minimal l he hee hez

end Ideals

end SymPlGH.Paper.Section15Steps
