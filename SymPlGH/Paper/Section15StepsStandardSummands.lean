module

public import SymPlGH.Paper.Section15StepsStandard
public import SymPlGH.Core.AdjointCompatibleSplitRepresentation
public import SymPlGH.Evaluation.Odd.Fine.FrobeniusCompress

/-!
# Lemma 15.37 (7f) in the form of the simple summands

An algebra `ℳ` in standard form (step 15.standard) is, through its left multiplications, an algebra of
matrices closed under adjoints (`leftMulAlgebra`), hence a direct sum of full matrix algebras
(`leftMulAlgebra_chart_exists`, (SA1)). For an idempotent `q = q^† = q²` whose component in every simple
summand of size `n_β` has the trace `n_β / n_q`, the one-leg identity `m (R_q ⊗ 1) m^* = n_q⁻¹ · 1` holds
(`oneLeg_of_summands`), and so do the equations (15.fullrank) (`idempotent_fullRank_summands`).

The proof: `T = m (R_q ⊗ 1) m^*` commutes with the left and the right multiplications, so it is the
multiplication by a central element `z`, scalar `c_β` in every summand; the trace of `L_f T` for the unit
`f` of a summand is `Tr(L_f R_q) = n_β tr(q_β)` by (SA2), and is `c_β n_β²`.

* `trace_leftMul_rightMul`: `Tr(L_a R_b) = ∑_β tr(a_β) tr(b_β)` in a chart.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker

variable {X : Type} [Fintype X] [DecidableEq X] {m : Matrix X (X × X) ℂ} {u : Matrix X Unit ℂ}

local notation "L" => frobeniusLeftAction m
local notation "Rm" => frobeniusRightAction m

theorem stdLeftAction_add (a b : Matrix X Unit ℂ) : L (a + b) = L a + L b := by
  ext i j
  simp only [frobeniusLeftAction_apply, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

theorem stdLeftAction_smul (c : ℂ) (a : Matrix X Unit ℂ) : L (c • a) = c • L a := by
  ext i j
  simp only [frobeniusLeftAction_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem rightAction_add (a b : Matrix X Unit ℂ) : Rm (a + b) = Rm a + Rm b := by
  ext i j
  simp only [frobeniusRightAction_apply, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

namespace IsStandardForm

variable (h : IsStandardForm m u)

include h in
theorem leftAction_unit : L u = 1 := h.leftUnit

/-- **The algebra of the left multiplications** of `ℳ`, a subalgebra of `End(ℳ)`. -/
def leftMulAlgebra : Subalgebra ℂ (Matrix X X ℂ) where
  carrier := Set.range L
  mul_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨L a * b, leftAction_leftAction h.toSdf a b⟩
  add_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, stdLeftAction_add a b⟩
  algebraMap_mem' := fun c => ⟨c • u, by
    rw [stdLeftAction_smul, h.leftAction_unit, Algebra.algebraMap_eq_smul_one]⟩

theorem mem_leftMulAlgebra (a : Matrix X Unit ℂ) : L a ∈ h.leftMulAlgebra := ⟨a, rfl⟩

/-- The element `L_a` of the algebra of left multiplications. -/
abbrev lm (a : Matrix X Unit ℂ) : h.leftMulAlgebra := ⟨L a, h.mem_leftMulAlgebra a⟩

/-- **(SA1)**: the algebra of left multiplications is a direct sum of full matrix algebras, by a chart
carrying adjoints to conjugate transposes in every block. -/
theorem leftMulAlgebra_chart_exists :
    ∃ (r : ℕ) (d : Fin r → ℕ), (∀ i, NeZero (d i)) ∧
      ∃ chart : h.leftMulAlgebra ≃ₐ[ℂ] SplitMatrixProduct d,
        ∀ a b : h.leftMulAlgebra, (b : Matrix X X ℂ) = (a : Matrix X X ℂ)ᴴ → ∀ i, chart b i = (chart a i)ᴴ := by
  refine adjointClosedMatrixRepresentation_compatibleSplit h.leftMulAlgebra.val Subtype.val_injective ?_
  rintro ⟨_, ⟨a, rfl⟩⟩
  obtain ⟨a', ha'⟩ := h.adjoint a
  exact ⟨⟨L a', h.mem_leftMulAlgebra a'⟩, ha'.symm⟩

end IsStandardForm

/-! ### The trace of `L_a R_b` in a chart -/

section Trace

variable {r : ℕ} {d : Fin r → ℕ}

theorem pi_matrix_trace_sandwich (W B : SplitMatrixProduct d) :
    LinearMap.trace ℂ (SplitMatrixProduct d)
        ({ toFun := fun Y => fun i => W i * Y i * B i
           map_add' := fun Y Y' => by funext i; simp [Matrix.mul_add, Matrix.add_mul]
           map_smul' := fun c Y => by funext i; simp } : SplitMatrixProduct d →ₗ[ℂ] SplitMatrixProduct d) =
      ∑ i, (W i).trace * (B i).trace := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basis fun i => Matrix.stdBasis ℂ (Fin (d i)) (Fin (d i)))]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, Pi.basis_apply, Pi.basis_repr,
    Matrix.stdBasis_eq_single, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  simp only [Pi.single_eq_same]
  simp [Matrix.stdBasis, Matrix.mul_apply, Matrix.single_apply, Pi.single_apply, ite_apply, Pi.zero_apply, mul_ite, ite_mul, Finset.sum_ite_eq, Finset.sum_ite_eq']

end Trace

namespace IsStandardForm

variable (h : IsStandardForm m u)

/-- A column as a vector. -/
abbrev stdColOf (v : X → ℂ) : Matrix X Unit ℂ := Matrix.of fun i _ => v i

include h in
theorem mat_ext_cols {A B : Matrix X X ℂ} (hAB : ∀ a : Matrix X Unit ℂ, A * a = B * a) : A = B := by
  ext i j
  have e := congrFun (congrFun (hAB (IsStandardForm.stdBasisCol j)) i) ()
  simpa [Matrix.mul_apply, Matrix.single_apply] using e

variable {r : ℕ} {d : Fin r → ℕ} (chart : h.leftMulAlgebra ≃ₐ[ℂ] SplitMatrixProduct d)

/-- The chart read on `ℳ`: `a ↦ chart(L_a)`, a linear isomorphism. -/
def chartLin : (X → ℂ) ≃ₗ[ℂ] SplitMatrixProduct d :=
  LinearEquiv.ofBijective
    { toFun := fun v => chart (h.lm (stdColOf v))
      map_add' := fun v v' => by
        rw [← map_add]; congr 1; apply Subtype.ext
        change L (stdColOf (v + v')) = L (stdColOf v) + L (stdColOf v')
        rw [← stdLeftAction_add]; rfl
      map_smul' := fun c v => by
        rw [RingHom.id_apply, ← map_smul]; congr 1; apply Subtype.ext
        change L (stdColOf (c • v)) = c • L (stdColOf v)
        rw [← stdLeftAction_smul]; rfl }
    ⟨fun v v' hv => by
      have e := chart.injective hv
      have e2 := leftAction_injective h (congrArg Subtype.val e)
      funext i; exact congrFun (congrFun e2 i) (),
     fun Y => by
      obtain ⟨⟨_, ⟨a, rfl⟩⟩, ha⟩ := chart.surjective Y
      refine ⟨fun i => a i (), ?_⟩
      change chart (h.lm (stdColOf fun i => a i ())) = Y
      rw [← ha]; congr 1⟩

include h in
theorem leftAction_mul_rightAction_col (w b a : Matrix X Unit ℂ) :
    L (L w * Rm b * a) = L w * L a * L b := by
  rw [Matrix.mul_assoc, frobeniusRightAction_mul_eq, leftAction_leftAction h.toSdf,
    leftAction_leftAction h.toSdf, Matrix.mul_assoc]

/-- **The trace of `L_w R_b` in a chart**: `Tr(L_w R_b) = ∑_β tr(w_β) tr(b_β)`. -/
theorem trace_leftMul_rightMul (w b : Matrix X Unit ℂ) :
    (L w * Rm b).trace = ∑ i, (chart (h.lm w) i).trace * (chart (h.lm b) i).trace := by
  rw [← Matrix.trace_toLin'_eq, ← LinearMap.trace_conj' _ (h.chartLin chart), ← pi_matrix_trace_sandwich]
  congr 1
  apply LinearMap.ext
  intro Y
  obtain ⟨v, rfl⟩ := (h.chartLin chart).surjective Y
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
  change chart (h.lm (stdColOf ((L w * Rm b) *ᵥ v))) = fun i => chart (h.lm w) i * chart (h.lm (stdColOf v)) i *
    chart (h.lm b) i
  have hc : stdColOf ((L w * Rm b) *ᵥ v) = L w * Rm b * stdColOf v := by
    ext i j; simp [Matrix.mulVec, dotProduct, Matrix.mul_apply]
  have hl : h.lm (stdColOf ((L w * Rm b) *ᵥ v)) = h.lm w * h.lm (stdColOf v) * h.lm b := by
    apply Subtype.ext
    change L (stdColOf ((L w * Rm b) *ᵥ v)) = L w * L (stdColOf v) * L b
    rw [hc, leftAction_mul_rightAction_col h]
  rw [hl, map_mul, map_mul]
  rfl

/-! ### The one-leg identity from the traces in the summands -/

include h in
theorem pointAdjoint_twice (b : Matrix X Unit ℂ) : frobeniusPointAdjoint m u (frobeniusPointAdjoint m u b) = b := by
  rw [frobeniusPointAdjoint_double b h.toSdf conjTranspose_one (Matrix.one_mul m)
    (by rw [one_kronecker_one, Matrix.mul_one]) (by rw [one_kronecker_one, Matrix.mul_one]), Matrix.one_mul]

include h in
/-- The adjoint of the product commutes with the right multiplications on the second factor:
`(1 ⊗ R_b) m^* = m^* R_b`. -/
theorem rightAction_comul (b : Matrix X Unit ℂ) :
    ((1 : Matrix X X ℂ) ⊗ₖ Rm b) * mᴴ = mᴴ * Rm b := by
  have e := congrArg conjTranspose (mul_one_kron_frobRight h.assoc (frobeniusPointAdjoint m u b))
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one,
    h.rightAction_conjTranspose, h.pointAdjoint_twice] at e
  rw [frobeniusRightAction_eq_frobRight]
  exact e

include h in
theorem rightAction_leftAction_comm (q y : Matrix X Unit ℂ) : Rm q * L y = L y * Rm q := by
  refine h.mat_ext_cols fun a => ?_
  rw [Matrix.mul_assoc, frobeniusRightAction_mul_eq, Matrix.mul_assoc, frobeniusRightAction_mul_eq,
    leftAction_leftAction h.toSdf, Matrix.mul_assoc]

include h in
theorem leftAction_mul_prod (y : Matrix X Unit ℂ) : L y * m = m * (L y ⊗ₖ (1 : Matrix X X ℂ)) := by
  have hint := frobeniusLeftAction_intertwines m y h.assoc
  exact hint

/-- `T = m (R_q ⊗ 1) m^*`. -/
abbrev oneLegMap (q : Matrix X Unit ℂ) : Matrix X X ℂ := m * (Rm q ⊗ₖ (1 : Matrix X X ℂ)) * mᴴ

include h in
theorem oneLegMap_left (q y : Matrix X Unit ℂ) : oneLegMap (m := m) q * L y = L y * oneLegMap (m := m) q := by
  rw [oneLegMap, Matrix.mul_assoc, ← h.leftAction_comul, ← Matrix.mul_assoc, Matrix.mul_assoc m,
    ← mul_kronecker_mul, h.rightAction_leftAction_comm, Matrix.one_mul, ← Matrix.mul_one (1 : Matrix X X ℂ),
    mul_kronecker_mul, ← Matrix.mul_assoc, ← h.leftAction_mul_prod]
  simp only [Matrix.mul_assoc, Matrix.one_mul]

include h in
theorem oneLegMap_right (q b : Matrix X Unit ℂ) : oneLegMap (m := m) q * Rm b = Rm b * oneLegMap (m := m) q := by
  have hR : m * ((1 : Matrix X X ℂ) ⊗ₖ Rm b) = Rm b * m := by
    rw [frobeniusRightAction_eq_frobRight]; exact mul_one_kron_frobRight h.assoc b
  have hk : (Rm q ⊗ₖ (1 : Matrix X X ℂ)) * ((1 : Matrix X X ℂ) ⊗ₖ Rm b) =
      ((1 : Matrix X X ℂ) ⊗ₖ Rm b) * (Rm q ⊗ₖ (1 : Matrix X X ℂ)) := by
    simp only [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  rw [oneLegMap, Matrix.mul_assoc, ← h.rightAction_comul, ← Matrix.mul_assoc, Matrix.mul_assoc m, hk,
    ← Matrix.mul_assoc, hR]
  simp only [Matrix.mul_assoc]

include h in
theorem rightAction_unit_col (a : Matrix X Unit ℂ) : Rm a * u = a := by
  rw [frobeniusRightAction_mul_eq, h.leftAction_unit, Matrix.one_mul]

include h in
/-- `T` is the left multiplication by `z = T 1`, a central element. -/
theorem oneLegMap_eq (q : Matrix X Unit ℂ) :
    oneLegMap (m := m) q = L (oneLegMap (m := m) q * u) ∧
      ∀ a, L a * (oneLegMap (m := m) q * u) = L (oneLegMap (m := m) q * u) * a := by
  have hT : ∀ a : Matrix X Unit ℂ, oneLegMap (m := m) q * a = L (oneLegMap (m := m) q * u) * a := by
    intro a
    calc oneLegMap (m := m) q * a = oneLegMap (m := m) q * (Rm a * u) := by rw [h.rightAction_unit_col]
      _ = Rm a * (oneLegMap (m := m) q * u) := by
        rw [← Matrix.mul_assoc, h.oneLegMap_right, Matrix.mul_assoc]
      _ = L (oneLegMap (m := m) q * u) * a := frobeniusRightAction_mul_eq a _
  refine ⟨h.mat_ext_cols hT, fun a => ?_⟩
  calc L a * (oneLegMap (m := m) q * u) = oneLegMap (m := m) q * L a * u := by
        rw [← Matrix.mul_assoc, ← h.oneLegMap_left]
    _ = oneLegMap (m := m) q * a := by
        rw [Matrix.mul_assoc, SymPlGH.Evaluation.Odd.Fine.leftAction_unit h.toSdf a]
    _ = _ := hT a

variable {r : ℕ} {d : Fin r → ℕ} (chart : h.leftMulAlgebra ≃ₐ[ℂ] SplitMatrixProduct d)

include h in
theorem lm_mul (a b : Matrix X Unit ℂ) : h.lm (L a * b) = h.lm a * h.lm b :=
  Subtype.ext (leftAction_leftAction h.toSdf a b)

include h in
theorem lm_unit : h.lm u = 1 := Subtype.ext h.leftAction_unit

/-- **The one-leg identity from the summands**: if `q` has the trace `n_β / n_q` in every simple summand of a
chart, then `m (R_q ⊗ 1) m^* = n_q⁻¹ · 1`. -/
theorem oneLeg_of_summands (q : Matrix X Unit ℂ) {nq : ℂ} (hn : nq ≠ 0)
    (htr : ∀ i, (chart (h.lm q) i).trace = (d i : ℂ) / nq) :
    m * (Rm q ⊗ₖ (1 : Matrix X X ℂ)) * mᴴ = nq⁻¹ • 1 := by
  obtain ⟨hTz, hcen⟩ := h.oneLegMap_eq q
  set z := oneLegMap (m := m) q * u with hz
  set Z := chart (h.lm z) with hZ
  -- `Z` is central
  have hZc : ∀ Y : SplitMatrixProduct d, Z * Y = Y * Z := by
    intro Y
    obtain ⟨⟨_, ⟨a, rfl⟩⟩, rfl⟩ := chart.surjective Y
    rw [hZ, ← map_mul, ← map_mul]
    congr 1
    change h.lm z * h.lm a = h.lm a * h.lm z
    rw [← h.lm_mul, ← h.lm_mul, ← hcen a]
  -- every block is a scalar
  have hblock : ∀ i, ∃ c : ℂ, Z i = c • (1 : Matrix (Fin (d i)) (Fin (d i)) ℂ) := by
    intro i
    have hcomm : ∀ A : Matrix (Fin (d i)) (Fin (d i)) ℂ, A * Z i = Z i * A := by
      intro A
      have e := congrFun (hZc (Pi.single i A)) i
      simp only [Pi.mul_apply, Pi.single_eq_same] at e
      exact e.symm
    obtain ⟨c, hc⟩ := Matrix.mem_range_scalar_of_commute_single (M := Z i) fun k l _ => hcomm _
    exact ⟨c, by rw [← hc, Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]⟩
  -- the traces against the units of the summands
  have htrZ : ∀ i, (d i : ℂ) * (Z i).trace = (d i : ℂ) * ((d i : ℂ) / nq) := by
    intro i
    obtain ⟨⟨_, ⟨f, rfl⟩⟩, hf⟩ := chart.surjective (Pi.single i 1)
    change chart (h.lm f) = Pi.single i 1 at hf
    have e1 : (L f * oneLegMap (m := m) q).trace = (L f * Rm q).trace := by
      rw [oneLegMap, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h.leftAction_mul_prod, Matrix.mul_assoc m,
        ← mul_kronecker_mul, Matrix.mul_one, h.S2]
    have e2 : (L f * Rm q).trace = (d i : ℂ) * ((d i : ℂ) / nq) := by
      rw [h.trace_leftMul_rightMul chart, hf, Finset.sum_eq_single i]
      · rw [Pi.single_eq_same, Matrix.trace_one, Fintype.card_fin, htr]
      · intro j _ hj; rw [Pi.single_eq_of_ne hj, Matrix.trace_zero, zero_mul]
      · simp
    have hRu : Rm u = 1 := h.rightUnit
    have e3 : (L f * oneLegMap (m := m) q).trace = (Z i).trace * (d i : ℂ) := by
      rw [hTz, ← leftAction_leftAction h.toSdf, ← Matrix.mul_one (L (L f * z)), ← hRu,
        h.trace_leftMul_rightMul chart, h.lm_mul, map_mul, hf, h.lm_unit, map_one, Finset.sum_eq_single i]
      · rw [Pi.mul_apply, Pi.single_eq_same, Matrix.one_mul, Pi.one_apply, Matrix.trace_one, Fintype.card_fin]
      · intro j _ hj; rw [Pi.mul_apply, Pi.single_eq_of_ne hj, Matrix.zero_mul, Matrix.trace_zero, zero_mul]
      · simp
    rw [← e2, ← e1, e3, mul_comm]
  have hZv : Z = nq⁻¹ • (1 : SplitMatrixProduct d) := by
    funext i
    obtain ⟨c, hc⟩ := hblock i
    by_cases hd : d i = 0
    · ext k; exact (Fin.elim0 (hd ▸ k))
    · have hd' : (d i : ℂ) ≠ 0 := by exact_mod_cast hd
      have e := htrZ i
      rw [hc, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul] at e
      have hc' : c = nq⁻¹ := by
        have e' := mul_left_cancel₀ hd' e
        field_simp at e' ⊢
        linear_combination e'
      rw [hc, hc', Pi.smul_apply, Pi.one_apply]
  have hlm : h.lm z = nq⁻¹ • 1 := by
    apply chart.injective
    rw [← hZ, hZv, map_smul, map_one]
  have hL : L z = nq⁻¹ • 1 := congrArg Subtype.val hlm
  change oneLegMap (m := m) q = _
  rw [hTz, hL]

end IsStandardForm

/-! ### Lemma 15.37 in the form of the summands -/

section Printed

variable {Y : Type} [Fintype Y] [DecidableEq Y] (h : IsStandardForm m u) (H : RightModule m u Y)

/-- **Lemma 15.37 (7f), an idempotent of full rank**: let `ℳ` be an algebra in standard form, `q = q^† = q²` an
element with the trace `n_β / n_q` in every simple summand (of size `n_β`, in a chart of `ℳ` as a direct sum of
full matrix algebras), for one number `n_q ≥ 1`, and `K` a right module of `ℳ` with an inner product for which
`⟨h x, h'⟩ = ⟨h, h' x^†⟩`. Then the multiplication `m_K : Kq ⊗ qℳ → K` satisfies (15.fullrank):
`m_K m_K^* = 1/n_q` and `m_K^* m_K = (ρ ⊗ 1)(1 ⊗ λ^*)`; in particular `n_q m_K^* m_K` is an orthogonal
projection. -/
theorem idempotent_fullRank_summands {q : Matrix X Unit ℂ} (hq : frobeniusPointAdjoint m u q = q)
    (hqq : L q * q = q) {nq : ℕ} (hn : 1 ≤ nq) {r : ℕ} {d : Fin r → ℕ}
    (chart : h.leftMulAlgebra ≃ₐ[ℂ] SplitMatrixProduct d)
    (htr : ∀ i, (chart (h.lm q) i).trace = (d i : ℂ) / nq) :
    H.mulCut q * (H.mulCut q)ᴴ = (nq : ℂ)⁻¹ • 1 ∧
      (H.mulCut q)ᴴ * H.mulCut q =
        (H.rhoMat q ⊗ₖ (1 : Matrix X X ℂ)) * reassocMat Y X * ((1 : Matrix Y Y ℂ) ⊗ₖ (lamMat m q)ᴴ) *
          (H.act q ⊗ₖ L q) ∧
      ((nq : ℂ) • ((H.mulCut q)ᴴ * H.mulCut q)) * ((nq : ℂ) • ((H.mulCut q)ᴴ * H.mulCut q)) =
        (nq : ℂ) • ((H.mulCut q)ᴴ * H.mulCut q) ∧
      ((nq : ℂ) • ((H.mulCut q)ᴴ * H.mulCut q))ᴴ = star (nq : ℂ) • ((H.mulCut q)ᴴ * H.mulCut q) := by
  have hn0 : (nq : ℂ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hn)
  exact idempotent_fullRank h H hq hqq hn0 (h.oneLeg_of_summands chart q hn0 htr)

end Printed

end SymPlGH.Paper.Section15Steps
