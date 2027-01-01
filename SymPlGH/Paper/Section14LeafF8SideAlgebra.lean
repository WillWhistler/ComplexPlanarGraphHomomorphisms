module

public import SymPlGH.Paper.Section14LeafF8Gadgets
public import SymPlGH.Problem.Native.NativeIndividualCodeInclusion
public import SymPlGH.Core.SplitExpectationCodeAtoms
public import SymPlGH.Problem.Native.NativeOwnerBankChart
public import SymPlGH.Paper.NativeFlatInput

/-!
# The algebra of the left side of `F₈` contains `span{I, X², X⁴, X⁶}`

Section 14, the paragraph on `F₈`, "The algebras of the sides": for a presentation whose block reads `ζ^{xy}` and a
palette of order dividing `2` on each shore, the expectation of the sides `Y ↦ ¼ ∑_k X^{2k} Y X^{-2k}`
(`sideExpectation`, the twirl over the translations by even numbers, which is `Y ↦ ∑_g E_g Y E_g` for the minimal
projections `E_g`) is a native anchored expectation on the left colour wire: it is placed by the gadget of
`Section14LeafF8Gadgets`, whose table is `2³¹` times it (`sideExpectation_mem`). Its fixed matrices commute with
every `X^{2k}`, so through the atoms of the code every `X^{2k}` lies in the algebra of the left side
(`translations_le_code`).

For a selected shore with its bank data, the root atom `P₀` (the class average of the bank classes) is absorbed by
`E₀ = ¼ ∑_k X^{2k}` and so by every `X^{2k}` (`translation_mul_root`); hence two colours of one parity lie in one bank
class (`classes_of_parity`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.LeafF8

open SymPlGH.TwoSorted SymPlGH SymPlGH.Paper.Examples14
open SymPlGH.TwoSorted.MarkedRectangularOperator (neutralChannelWord)
open scoped Matrix

local notation "entries" => SymPlGH.ChannelProjection.entries

/-! ### The translations by even numbers -/

/-- The translation amount `2k` of `ℤ/8` for `k ∈ ℤ/4`. -/
def tr (k : ZMod 4) : ZMod 8 := 2 * (k.val : ZMod 8)

theorem tr_add : ∀ k m : ZMod 4, tr (k + m) = tr k + tr m := by decide

theorem tr_neg : ∀ k : ZMod 4, tr (-k) = -tr k := by decide

theorem tr_zero : tr 0 = 0 := by decide

theorem sum_zc_ite (a : ZMod 8) (f : Fin 8 → ℂ) : (∑ x : Fin 8, if zc x = a then f x else 0) = f a := by
  rw [Finset.sum_eq_single (show Fin 8 from a)]
  · exact ite_eq_left rfl
  · intro b _ hb
    exact ite_eq_right hb
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **The translation `X^{2k}`** of the colours of `F₈`: `X^{2k}(i, j) = [j = i + 2k]`. -/
def X2 (k : ZMod 4) : Matrix (Fin 8) (Fin 8) ℂ := fun i j => if zc j = zc i + tr k then 1 else 0

theorem X2_mul (k m : ZMod 4) : X2 k * X2 m = X2 (k + m) := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [X2, ite_mul, one_mul, zero_mul]
  rw [sum_zc_ite (zc i + tr k) (fun x => if zc j = zc x + tr m then (1 : ℂ) else 0)]
  change (if zc j = zc i + tr k + tr m then (1 : ℂ) else 0) = _
  rw [tr_add, ← add_assoc]

theorem X2_zero : X2 0 = 1 := by
  ext i j
  simp only [X2, tr_zero, add_zero, Matrix.one_apply]
  exact if_congr ⟨fun h => h.symm, fun h => h.symm⟩ rfl rfl

theorem X2_conjTranspose (k : ZMod 4) : (X2 k)ᴴ = X2 (-k) := by
  ext i j
  rw [Matrix.conjTranspose_apply]
  unfold X2
  rw [tr_neg]
  have : (zc i = zc j + tr k) ↔ (zc j = zc i + -tr k) := by
    constructor <;> intro h <;> rw [h] <;> ring
  by_cases h : zc i = zc j + tr k
  · rw [ite_eq_left h, ite_eq_left (this.mp h), star_one]
  · rw [ite_eq_right h, ite_eq_right (mt this.mpr h), star_zero]

theorem X2_unitary (k : ZMod 4) : (X2 k)ᴴ * X2 k = 1 := by
  rw [X2_conjTranspose, X2_mul, neg_add_cancel, X2_zero]

theorem X2_counitary (k : ZMod 4) : X2 k * (X2 k)ᴴ = 1 := by
  rw [X2_conjTranspose, X2_mul, add_neg_cancel, X2_zero]

theorem X2_mulVec_one (k : ZMod 4) : X2 k *ᵥ (fun _ => 1) = fun _ => 1 := by
  funext i
  simp only [Matrix.mulVec, dotProduct, X2, mul_one]
  exact sum_zc_ite (zc i + tr k) (fun _ => 1)

theorem X2_mulVec_one' (k : ZMod 4) : X2 k *ᵥ (1 : Fin 8 → ℂ) = 1 := X2_mulVec_one k

/-! ### The expectation of the sides -/

/-- The Kraus factor of the twirl: the Kraus matrices `X^{2k}`. -/
def sideKraus : Matrix (Fin 8 × Fin 8) (ZMod 4) ℂ := Matrix.of fun p k => X2 k p.2 p.1

theorem adjacentKraus_sideKraus (k : ZMod 4) : adjacentKraus sideKraus k = X2 k := rfl

/-- **The expectation of the sides** `Y ↦ ¼ ∑_k X^{2k} Y X^{-2k}`. -/
def sideExpectation : Matrix (Fin 8 × Fin 8) (Fin 8 × Fin 8) ℂ := normalizedGramChannel sideKraus 4

/-- The twirl applied to a matrix. -/
def twirl (Y : Matrix (Fin 8) (Fin 8) ℂ) : Matrix (Fin 8) (Fin 8) ℂ :=
  ((4 : ℕ) : ℂ)⁻¹ • ∑ k, X2 k * (Y * (X2 k)ᴴ)

theorem sideExpectation_mulVec (Y : Matrix (Fin 8) (Fin 8) ℂ) :
    sideExpectation *ᵥ entries Y = entries (twirl Y) := by
  unfold sideExpectation
  rw [normalizedGramChannel_kraus]
  rfl

theorem twirl_conj (m : ZMod 4) (Y : Matrix (Fin 8) (Fin 8) ℂ) :
    X2 m * twirl Y * (X2 m)ᴴ = twirl Y := by
  unfold twirl
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
  congr 1
  have each (k : ZMod 4) : X2 m * (X2 k * (Y * (X2 k)ᴴ)) * (X2 m)ᴴ = X2 (m + k) * (Y * (X2 (m + k))ᴴ) := by
    rw [← X2_mul, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  simp only [each]
  exact Fintype.sum_equiv (Equiv.addLeft m) _ _ (fun _ => rfl)

theorem twirl_twirl (Y : Matrix (Fin 8) (Fin 8) ℂ) : twirl (twirl Y) = twirl Y := by
  have h : ∀ k, X2 k * (twirl Y * (X2 k)ᴴ) = twirl Y := fun k => by rw [← Matrix.mul_assoc, twirl_conj]
  show ((4 : ℕ) : ℂ)⁻¹ • ∑ k, X2 k * (twirl Y * (X2 k)ᴴ) = twirl Y
  rw [Finset.sum_congr rfl fun k _ => h k, Finset.sum_const, Finset.card_univ, ZMod.card,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]

/-- Two matrices on the entries agree when they agree on the entries of every matrix. -/
theorem ext_entries {A B : Matrix (Fin 8 × Fin 8) (Fin 8 × Fin 8) ℂ}
    (h : ∀ Y : Matrix (Fin 8) (Fin 8) ℂ, A *ᵥ entries Y = B *ᵥ entries Y) : A = B := by
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro v
  have := h (Matrix.of fun i j => v (i, j))
  have e : entries (Matrix.of fun i j => v (i, j)) = v := rfl
  rw [e] at this
  simpa only [Matrix.toLin'_apply] using this

theorem X2_apply_nat (k : ZMod 4) (i j : Fin 8) :
    X2 k i j = ((if zc j - zc i = tr k then 1 else 0 : ℕ) : ℂ) := by
  simp only [X2, sub_eq_iff_eq_add']
  split_ifs <;> simp

theorem count_tr_nat' : ∀ s t : ZMod 8,
    ∑ k : ZMod 4, (if s = tr k then 1 else 0 : ℕ) * (if t = tr k then 1 else 0 : ℕ) =
      if s = t ∧ 4 * s = 0 then 1 else 0 := by
  decide

theorem count_tr_nat : ∀ s t : ZMod 8,
    ∑ k : ZMod 4, (if t = tr k then (if s = tr k then 1 else 0) else 0 : ℕ) =
      if s = t ∧ 4 * s = 0 then 1 else 0 := by
  decide

theorem count_tr (s t : ZMod 8) :
    ∑ k : ZMod 4, (if t = tr k then (if s = tr k then 1 else 0) else 0 : ℂ) =
      if s = t ∧ 4 * s = 0 then 1 else 0 := by
  have h := congrArg (fun n : ℕ => (n : ℂ)) (count_tr_nat s t)
  simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] at h
  exact h

/-- **The entries of the expectation of the sides**: `¼ [c - a = d - b, c - a even]`. -/
theorem sideExpectation_apply (a b c d : Fin 8) :
    sideExpectation (a, b) (c, d) = 4⁻¹ * sideInd (zc a) (zc b) (zc c) (zc d) := by
  unfold sideExpectation normalizedGramChannel adjacentChoiOperator
  simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, sideKraus,
    smul_eq_mul, X2_apply_nat, star_natCast]
  congr 1
  simp only [← Nat.cast_mul, ← Nat.cast_sum, count_tr_nat']
  unfold sideInd
  split_ifs <;> simp

theorem sideInd_symm (a b c d : ZMod 8) : sideInd c d a b = sideInd a b c d := by
  unfold sideInd
  have key : ∀ s t : ZMod 8, (s = t ∧ 4 * s = 0) ↔ (-s = -t ∧ 4 * -s = 0) := by decide
  have this : (a - c = b - d ∧ 4 * (a - c) = 0) ↔ (c - a = d - b ∧ 4 * (c - a) = 0) := by
    rw [key (c - a), neg_sub, neg_sub]
  exact if_congr this rfl rfl

theorem sideExpectation_hermitian : sideExpectation.IsHermitian := by
  ext ⟨a, b⟩ ⟨c, d⟩
  rw [Matrix.conjTranspose_apply, sideExpectation_apply, sideExpectation_apply, sideInd_symm]
  unfold sideInd
  split_ifs <;> simp

theorem sideExpectation_idempotent : IsIdempotentElem sideExpectation := by
  change sideExpectation * sideExpectation = sideExpectation
  apply ext_entries
  intro Y
  rw [← Matrix.mulVec_mulVec, sideExpectation_mulVec, sideExpectation_mulVec, twirl_twirl]

theorem sideKraus_covariance :
    (∑ k, adjacentKraus sideKraus k * (adjacentKraus sideKraus k)ᴴ) = ((4 : ℕ) : ℂ) • (1 : Matrix (Fin 8) (Fin 8) ℂ) := by
  simp only [adjacentKraus_sideKraus, X2_counitary, Finset.sum_const, Finset.card_univ, ZMod.card]
  rw [Nat.cast_smul_eq_nsmul]

theorem sideKraus_covariance' :
    (∑ k, (adjacentKraus sideKraus k)ᴴ * adjacentKraus sideKraus k) = ((4 : ℕ) : ℂ) • (1 : Matrix (Fin 8) (Fin 8) ℂ) := by
  simp only [adjacentKraus_sideKraus, X2_unitary, Finset.sum_const, Finset.card_univ, ZMod.card]
  rw [Nat.cast_smul_eq_nsmul]

theorem sideExpectation_uniform : sideExpectation *ᵥ (fun _ => 1) = fun _ => 1 := by
  have h := normalizedGramChannel_eigenline sideKraus (by norm_num : 0 < 4) (fun _ => (1 : ℂ)) (fun _ => 1)
    (fun k => by rw [adjacentKraus_sideKraus, X2_mulVec_one, one_smul]) (by simp)
  have e : entries (Matrix.vecMulVec (fun _ : Fin 8 => (1 : ℂ)) (star fun _ => 1)) = fun _ => 1 := by
    funext p
    simp [SymPlGH.ChannelProjection.entries, Matrix.vecMulVec_apply]
  rw [e] at h
  exact h

/-- The left colour wire: the colours of the left shore. -/
def leftColour : Fin 8 ↪ Fin 8 ⊕ Fin 8 := ⟨Sum.inl, Sum.inl_injective⟩

theorem leftColour_complete : ∀ x : Fin 8 ⊕ Fin 8, shoreSide x = false → x ∈ Set.range leftColour := by
  rintro (x | x) h
  · exact ⟨x, rfl⟩
  · exact absurd h (by simp [shoreSide])

variable {P : Presentation 8 8} (R : ResiduePalette P) (hL : R.leftOrder ∣ 2) (hR : R.rightOrder ∣ 2)
  (fourier : ∀ x y : Fin 8, P.field.complexEmbedding (P.block x y) = e (x.val * y.val))

theorem complexEmbedding_two_pow (n : ℕ) : P.field.complexEmbedding ((2 : P.field.K) ^ n) = 2 ^ n := by
  rw [map_pow, map_ofNat]

include hL hR fourier in
/-- **The expectation of the sides is a native anchored expectation** on the left colour wire of `F₈`: it is placed
by the gadget of the expectation of the sides, whose table is `2³¹` times it. -/
theorem sideExpectation_mem :
    sideExpectation ∈ NativeAnchoredChannel.expectationFamily R (neutralChannelWord false)
      (physicalChannelNumbering leftColour) P.field.complexEmbedding := by
  refine ⟨⟨⟨sideOperator R hL hR, (2 : P.field.K) ^ 31, ?_, ?_⟩,
    ⟨ZMod 4, inferInstance, sideKraus, 4, by norm_num, rfl⟩,
    normalizedGramChannel_identity sideKraus (by norm_num) sideKraus_covariance,
    normalizedGramChannel_adjoint_identity sideKraus (by norm_num) sideKraus_covariance',
    sideExpectation_uniform⟩, sideExpectation_hermitian, sideExpectation_idempotent⟩
  · intro h
    have := congrArg P.field.complexEmbedding h
    rw [complexEmbedding_two_pow, map_zero] at this
    norm_num at this
  · ext ⟨a, b⟩ ⟨c, d⟩
    simp only [Matrix.map_apply, Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul, complexEmbedding_two_pow,
      sideExpectation_apply]
    change P.field.complexEmbedding ((sideOperator R hL hR).table ![.inl a, .inl b] ![.inl c, .inl d]) = _
    rw [table_sideOperator R hL hR P.field.complexEmbedding fourier]
    ring

/-- **The fixed matrices of the expectation of the sides commute with every `X^{2k}`.** -/
theorem commute_of_twirl_fixed (Y : Matrix (Fin 8) (Fin 8) ℂ) (fixed : sideExpectation *ᵥ entries Y = entries Y)
    (k : ZMod 4) : Commute Y (X2 k) := by
  rw [sideExpectation_mulVec] at fixed
  have hY : twirl Y = Y := by
    ext i j
    exact congrFun fixed (i, j)
  have h := twirl_conj k Y
  rw [hY] at h
  change Y * X2 k = X2 k * Y
  calc Y * X2 k = X2 k * Y * (X2 k)ᴴ * X2 k := by rw [h]
    _ = X2 k * Y := by rw [Matrix.mul_assoc, X2_unitary, Matrix.mul_one]

/-! ### The translations lie in the algebra of the left side -/

include hL hR fourier in
/-- **Every translation `X^{2k}` lies in the algebra of the left side of `F₈`** (Section 14, "The algebras of the
sides", the inclusion from the gadget): for every native uniform code model of the left colour wire, at a palette
with finitely many rays at the four-leg neutral contour, the span of the atoms of the code contains `X^{2k}`. -/
theorem translation_mem_code
    (finite : (ResidueBoundaryGadget.rays R (operatorContour (neutralChannelWord false)
      (neutralChannelWord false))).Finite)
    (C : NativeUniformCodeModel R false leftColour P.field.complexEmbedding) (k : ZMod 4) :
    X2 k ∈ C.codeAtoms.code := by
  have member := sideExpectation_mem R hL hR fourier
  obtain ⟨D, one, -, -⟩ := NativeAnchoredChannel.exists_uniformSplit leftColour P.field.complexEmbedding
    leftColour_complete ⟨0⟩ finite member
  obtain ⟨owner, read⟩ := NativeUniformCodeModel.exists_individualCodeAtomPartition C D member one
  have atom (a : Fin D.blockCount) : D.codeAtom a ∈ C.codeAtoms.code := by
    rw [read a]
    refine Submodule.sum_mem _ fun g _ => ?_
    split_ifs
    · exact C.codeAtoms.atom_mem g
    · exact Submodule.zero_mem _
  have fixed := D.commutantChannel_fixes_of_commutes (X2 k) (fun Y hY => commute_of_twirl_fixed Y hY k)
  obtain ⟨c, hc⟩ := D.coefficients_of_code_fixed one _ fixed
  rw [hc]
  exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (atom a)

include hL hR fourier in
/-- **The algebra of the left side of `F₈` contains `span{I, X², X⁴, X⁶}`.** -/
theorem translations_le_code
    (finite : (ResidueBoundaryGadget.rays R (operatorContour (neutralChannelWord false)
      (neutralChannelWord false))).Finite)
    (C : NativeUniformCodeModel R false leftColour P.field.complexEmbedding) :
    Submodule.span ℂ (Set.range X2) ≤ C.codeAtoms.code := by
  rw [Submodule.span_le]
  rintro _ ⟨k, rfl⟩
  exact translation_mem_code R hL hR fourier finite C k

/-! ### The root atom and the bank classes -/

/-- `E₀ = ¼ ∑_k X^{2k}`, the average over the translations by even numbers. -/
def averageE : Matrix (Fin 8) (Fin 8) ℂ := (4 : ℂ)⁻¹ • ∑ k, X2 k

theorem X2_mul_averageE (m : ZMod 4) : X2 m * averageE = averageE := by
  unfold averageE
  rw [Matrix.mul_smul, Matrix.mul_sum]
  congr 1
  simp only [X2_mul]
  exact Fintype.sum_equiv (Equiv.addLeft m) _ _ (fun _ => rfl)

theorem averageE_mulVec_one : averageE *ᵥ (1 : Fin 8 → ℂ) = 1 := by
  unfold averageE
  rw [Matrix.smul_mulVec, Matrix.sum_mulVec]
  simp only [X2_mulVec_one']
  funext i
  simp only [Pi.smul_apply, Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul,
    nsmul_eq_mul]
  norm_num

variable {R hL hR fourier}

include hL hR fourier in
/-- **The atom fixing the vector `1` is absorbed by every translation `X^{2k}`**: it lies under `E₀`, so
`X^{2k} P₀ = P₀`. -/
theorem translation_mul_atom
    (finite : (ResidueBoundaryGadget.rays R (operatorContour (neutralChannelWord false)
      (neutralChannelWord false))).Finite)
    (C : NativeUniformCodeModel R false leftColour P.field.complexEmbedding) (root : Fin C.split.blockCount)
    (line : ∀ a, C.split.codeAtom a *ᵥ (1 : Fin 8 → ℂ) = if a = root then 1 else 0)
    (k : ZMod 4) : X2 k * C.split.codeAtom root = C.split.codeAtom root := by
  have mem : averageE ∈ C.codeAtoms.code := by
    unfold averageE
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun k _ =>
      translation_mem_code R hL hR fourier finite C k)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp mem
  have hc' : ∑ a : Fin C.split.blockCount, c a • C.split.codeAtom a = averageE := hc
  have unit : (c root) = 1 := by
    have h := averageE_mulVec_one
    rw [← hc', Matrix.sum_mulVec] at h
    have h1 : ∀ a : Fin C.split.blockCount, (c a • C.split.codeAtom a) *ᵥ (1 : Fin 8 → ℂ) =
        if a = root then c a • (1 : Fin 8 → ℂ) else 0 := by
      intro a
      rw [Matrix.smul_mulVec, line]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl fun a _ => h1 a, Finset.sum_ite_eq' Finset.univ root,
      ite_eq_left (Finset.mem_univ _)] at h
    have := congrFun h 0
    simpa using this
  have absorb : averageE * C.split.codeAtom root = C.split.codeAtom root := by
    rw [← hc', Finset.sum_mul]
    have h1 : ∀ a : Fin C.split.blockCount, c a • C.split.codeAtom a * C.split.codeAtom root =
        if a = root then c a • C.split.codeAtom a else 0 := by
      intro a
      rw [Matrix.smul_mul, C.split.codeAtom_mul]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl fun a _ => h1 a, Finset.sum_ite_eq' Finset.univ root,
      ite_eq_left (Finset.mem_univ _), unit, one_smul]
  rw [← absorb, ← Matrix.mul_assoc, X2_mul_averageE]

include hL hR fourier in
/-- **The root atom is absorbed by every translation `X^{2k}`**: for a selected shore with its bank data, the root
atom `P₀` lies under `E₀`, so `X^{2k} P₀ = P₀`. -/
theorem translation_mul_root
    (C : NativeUniformCodeModel R false leftColour P.field.complexEmbedding) (DL : NativeBankShoreData C)
    (k : ZMod 4) : X2 k * C.split.codeAtom DL.root = C.split.codeAtom DL.root :=
  translation_mul_atom (hL := hL) (hR := hR) (fourier := fourier) DL.finiteHost C DL.root DL.line k

include hL hR fourier in
/-- **Two colours of one parity lie in one bank class**: the colours `i` and `j = i + 2k` are equivalent for the bank
classes of every selected left shore. -/
theorem classes_of_translation
    (C : NativeUniformCodeModel R false leftColour P.field.complexEmbedding) (DL : NativeBankShoreData C)
    (i j : Fin 8) (k : ZMod 4) (hj : zc j = zc i + tr k) : DL.classes.r j i := by
  have h := congrFun (congrFun (translation_mul_root (hL := hL) (hR := hR) (fourier := fourier) C DL k) i) i
  rw [Matrix.mul_apply, DL.average] at h
  simp only [X2, ite_mul, one_mul, zero_mul] at h
  rw [← hj, sum_zc_ite (zc j) (fun x => (Core.matrixClassAverage DL.classes).map Complex.ofReal x i)] at h
  change ((Core.matrixClassAverage DL.classes j i : ℝ) : ℂ) = ((Core.matrixClassAverage DL.classes i i : ℝ) : ℂ) at h
  unfold Core.matrixClassAverage at h
  by_contra hn
  rw [ite_eq_right hn, ite_eq_left (DL.classes.refl' i)] at h
  have pos : (0 : ℝ) < ((Core.matrixAverageClass DL.classes i).card : ℝ)⁻¹ := by
    apply inv_pos.mpr
    exact_mod_cast Finset.card_pos.mpr ⟨i, (Core.mem_matrixAverageClass DL.classes).mpr (DL.classes.refl' i)⟩
  have := Complex.ofReal_injective h
  linarith

include hL hR fourier in
/-- **Two colours of one parity lie in one bank class.** -/
theorem classes_of_parity
    (C : NativeUniformCodeModel R false leftColour P.field.complexEmbedding) (DL : NativeBankShoreData C)
    (i j : Fin 8) (h : 4 * (zc i - zc j) = 0) : DL.classes.r i j := by
  obtain ⟨k, hk⟩ : ∃ k : ZMod 4, zc i = zc j + tr k := by
    revert i j
    decide
  exact classes_of_translation (hL := hL) (hR := hR) (fourier := fourier) C DL j i k hk

end SymPlGH.Paper.LeafF8
