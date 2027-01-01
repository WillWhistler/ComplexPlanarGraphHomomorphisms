module

public import SymPlGH.Paper.Section14C8Gadgets
public import SymPlGH.Paper.Section14LeafF8SideAlgebra

/-!
# The algebra of the left side of `C₈` contains `span{I, X, X², X³}`

Section 14, the worked instance "The matrix `C₈` on two parallel edges", the paragraph on the algebras of the sides:
for a presentation whose block reads `C₈` and a palette of order dividing `2` on each shore, the expectation
`Y ↦ ¼ Σ_k X^k Y X^{-k}` (`sideExpC`, which is `Y ↦ Σ_g E_g Y E_g`) is `Φ^*Φ` for the channel `Φ` of the weight,
and it is a native anchored expectation on the left colour wire: the series of the channel gadget and its adjoint
(`Section14C8Gadgets`) has the table `2^{18}` times it (`sideExpC_mem`). Its fixed matrices commute with every
`X^k`, so through the atoms of the code every `X^k` lies in the algebra of the left side (`powers_le_code`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.ExamplesC8

open SymPlGH.TwoSorted SymPlGH SymPlGH.Paper.Examples14 SymPlGH.Paper.LeafF8
open SymPlGH.TwoSorted.MarkedRectangularOperator (neutralChannelWord)
open scoped Matrix

local notation "entries" => SymPlGH.ChannelProjection.entries

/-! ### The powers of `X` in the Gaussian integers -/

theorem Xk_mul_all : ∀ k m : Fin 4, Xk k * Xk m = Xk (k + m) := by
  decide +kernel

theorem Xk_conjTranspose_all : ∀ k : Fin 4, (Xk k)ᴴ = Xk (-k) := by
  decide +kernel

theorem Xk_zero : Xk 0 = 1 := by
  decide +kernel

theorem Xk_mulVec_one_all : ∀ k : Fin 4, Xk k *ᵥ (fun _ => 1) = fun _ => 1 := by
  decide +kernel

theorem Xk_real : ∀ k : Fin 4, (Xk k).map star = Xk k := by
  decide +kernel

theorem Xk_star_entry (k : Fin 4) (i j : Fin 8) : star (Xk k i j) = Xk k i j := by
  have h := congrFun (congrFun (Xk_real k) i) j
  simpa only [Matrix.map_apply] using h

theorem toComplex_real {z : GaussianInt} (h : star z = z) : star (GaussianInt.toComplex z) = GaussianInt.toComplex z := by
  have e := GaussianInt.toComplex_star z
  rw [h] at e
  exact e.symm

/-- The powers `X^k` as complex matrices. -/
def XC (k : Fin 4) : Matrix (Fin 8) (Fin 8) ℂ := (Xk k).map GaussianInt.toComplex

theorem XC_mul (k m : Fin 4) : XC k * XC m = XC (k + m) := by
  unfold XC
  rw [← Matrix.map_mul, Xk_mul_all]

theorem XC_star_apply (k : Fin 4) (i j : Fin 8) : star (XC k i j) = XC k i j :=
  toComplex_real (Xk_star_entry k i j)

theorem XC_conjTranspose (k : Fin 4) : (XC k)ᴴ = XC (-k) := by
  ext i j
  rw [Matrix.conjTranspose_apply, XC_star_apply]
  have h := congrFun (congrFun (Xk_conjTranspose_all k) i) j
  rw [Matrix.conjTranspose_apply] at h
  exact congrArg GaussianInt.toComplex ((Xk_star_entry k j i).symm.trans h)

theorem XC_zero : XC 0 = 1 := by
  unfold XC
  rw [Xk_zero, Matrix.map_one _ (map_zero _) (map_one _)]

theorem XC_unitary (k : Fin 4) : (XC k)ᴴ * XC k = 1 := by
  rw [XC_conjTranspose, XC_mul, neg_add_cancel, XC_zero]

theorem XC_counitary (k : Fin 4) : XC k * (XC k)ᴴ = 1 := by
  rw [XC_conjTranspose, XC_mul, add_neg_cancel, XC_zero]

theorem XC_mulVec_one (k : Fin 4) : XC k *ᵥ (fun _ => 1) = fun _ => 1 := by
  funext i
  have h := congrFun (Xk_mulVec_one_all k) i
  have h' := congrArg GaussianInt.toComplex h
  simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, map_one] at h'
  simp only [Matrix.mulVec, dotProduct, XC, Matrix.map_apply, mul_one]
  simpa using h'

/-! ### The expectation of the sides -/

/-- The Kraus factor of the twirl over the powers of `X`. -/
def krausC : Matrix (Fin 8 × Fin 8) (Fin 4) ℂ := Matrix.of fun p k => XC k p.2 p.1

theorem adjacentKraus_krausC (k : Fin 4) : adjacentKraus krausC k = XC k := rfl

/-- **The expectation of the sides** `Y ↦ ¼ Σ_k X^k Y X^{-k} = Σ_g E_g Y E_g`. -/
def sideExpC : Matrix (Fin 8 × Fin 8) (Fin 8 × Fin 8) ℂ := normalizedGramChannel krausC 4

/-- The twirl over the powers of `X`. -/
def twirlC (Y : Matrix (Fin 8) (Fin 8) ℂ) : Matrix (Fin 8) (Fin 8) ℂ :=
  ((4 : ℕ) : ℂ)⁻¹ • ∑ k, XC k * (Y * (XC k)ᴴ)

theorem sideExpC_mulVec (Y : Matrix (Fin 8) (Fin 8) ℂ) : sideExpC *ᵥ entries Y = entries (twirlC Y) := by
  unfold sideExpC
  rw [normalizedGramChannel_kraus]
  rfl

theorem twirlC_conj (m : Fin 4) (Y : Matrix (Fin 8) (Fin 8) ℂ) : XC m * twirlC Y * (XC m)ᴴ = twirlC Y := by
  unfold twirlC
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
  congr 1
  have each (k : Fin 4) : XC m * (XC k * (Y * (XC k)ᴴ)) * (XC m)ᴴ = XC (m + k) * (Y * (XC (m + k))ᴴ) := by
    rw [← XC_mul, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  simp only [each]
  exact Fintype.sum_equiv (Equiv.addLeft m) _ _ (fun _ => rfl)

theorem twirlC_twirlC (Y : Matrix (Fin 8) (Fin 8) ℂ) : twirlC (twirlC Y) = twirlC Y := by
  have h : ∀ k, XC k * (twirlC Y * (XC k)ᴴ) = twirlC Y := fun k => by rw [← Matrix.mul_assoc, twirlC_conj]
  show ((4 : ℕ) : ℂ)⁻¹ • ∑ k, XC k * (twirlC Y * (XC k)ᴴ) = twirlC Y
  rw [Finset.sum_congr rfl fun k _ => h k, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]

/-- **The entries of the expectation of the sides**: `¼ Σ_k X^k(a,c) conj X^k(b,d)`. -/
theorem sideExpC_apply (a b c d : Fin 8) :
    sideExpC (a, b) (c, d) = 4⁻¹ * ∑ k : Fin 4, XC k a c * star (XC k b d) := by
  unfold sideExpC normalizedGramChannel adjacentChoiOperator
  simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, krausC,
    smul_eq_mul]
  norm_num

theorem XC_swap (k : Fin 4) (i j : Fin 8) : XC k j i = XC (-k) i j := by
  rw [← XC_conjTranspose, Matrix.conjTranspose_apply, XC_star_apply]

theorem sideExpC_hermitian : sideExpC.IsHermitian := by
  ext ⟨a, b⟩ ⟨c, d⟩
  rw [Matrix.conjTranspose_apply, sideExpC_apply, sideExpC_apply]
  simp only [star_mul', star_sum, star_inv₀, star_ofNat, XC_star_apply]
  congr 1
  refine Fintype.sum_equiv (Equiv.neg (Fin 4)) _ _ fun k => ?_
  simp only [Equiv.neg_apply, XC_swap k]

theorem sideExpC_idempotent : IsIdempotentElem sideExpC := by
  change sideExpC * sideExpC = sideExpC
  apply ext_entries
  intro Y
  rw [← Matrix.mulVec_mulVec, sideExpC_mulVec, sideExpC_mulVec, twirlC_twirlC]

theorem krausC_covariance :
    (∑ k, adjacentKraus krausC k * (adjacentKraus krausC k)ᴴ) = ((4 : ℕ) : ℂ) • (1 : Matrix (Fin 8) (Fin 8) ℂ) := by
  simp only [adjacentKraus_krausC, XC_counitary, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [Nat.cast_smul_eq_nsmul]

theorem krausC_covariance' :
    (∑ k, (adjacentKraus krausC k)ᴴ * adjacentKraus krausC k) = ((4 : ℕ) : ℂ) • (1 : Matrix (Fin 8) (Fin 8) ℂ) := by
  simp only [adjacentKraus_krausC, XC_unitary, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [Nat.cast_smul_eq_nsmul]

theorem sideExpC_uniform : sideExpC *ᵥ (fun _ => 1) = fun _ => 1 := by
  have h := normalizedGramChannel_eigenline krausC (by norm_num : 0 < 4) (fun _ => (1 : ℂ)) (fun _ => 1)
    (fun k => by rw [adjacentKraus_krausC, XC_mulVec_one, one_smul]) (by simp)
  have e : entries (Matrix.vecMulVec (fun _ : Fin 8 => (1 : ℂ)) (star fun _ => 1)) = fun _ => 1 := by
    funext p
    simp [SymPlGH.ChannelProjection.entries, Matrix.vecMulVec_apply]
  rw [e] at h
  exact h

/-! ### The series of the channel and its adjoint -/

theorem sandwich_single_apply (A B : Matrix (Fin 8) (Fin 8) GaussianInt) (a b c d : Fin 8) :
    (A * Matrix.single c d 1 * B : Matrix (Fin 8) (Fin 8) GaussianInt) a b = A a c * B d b := by
  simp [Matrix.mul_apply, Matrix.single_apply, ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq']

/-- `64 V_y^* V_{y'}`. -/
def Uw (y y' : Fin 8) : Matrix (Fin 8) (Fin 8) GaussianInt := (Vw y)ᴴ * Vw y'

theorem twirl_entry (a b c d : Fin 8) :
    ∑ y : Fin 8, ∑ y' : Fin 8, Uw y y' a c * star (Uw y y' b d) =
      65536 * ∑ k : Fin 4, Xk k a c * star (Xk k b d) := by
  have h := congrFun (congrFun (channel_twirl (Matrix.single c d 1)) a) b
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at h
  simp only [sandwich_single_apply, Matrix.conjTranspose_apply] at h
  exact h

theorem Uw_apply (y y' a c : Fin 8) : Uw y y' a c = ∑ u : Fin 8, star (Vw y u a) * Vw y' u c := by
  simp only [Uw, Matrix.mul_apply, Matrix.conjTranspose_apply]

/-- **The entries of `Φ^*Φ`**, in the Gaussian integers: the product of the tables of the adjoint and of the channel
is `2^{16} Σ_k X^k(a,c) conj X^k(b,d)`. -/
theorem series_entry (a b c d : Fin 8) :
    ∑ u : Fin 8, ∑ v : Fin 8, (∑ y : Fin 8, star (Vw y u a) * Vw y v b) * (∑ y' : Fin 8, Vw y' u c * star (Vw y' v d)) =
      65536 * ∑ k : Fin 4, Xk k a c * star (Xk k b d) := by
  refine Eq.trans ?_ (twirl_entry a b c d)
  simp only [Uw_apply, star_sum, star_mul', star_star, Finset.sum_mul, Finset.mul_sum]
  rw [sum_four_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  ring

variable {P : Presentation 8 8} (R : ResiduePalette P) (hL : R.leftOrder ∣ 2) (hR : R.rightOrder ∣ 2)
  (hblock : ∀ x y : Fin 8, P.field.complexEmbedding (P.block x y) = (c8 x y : ℂ))

include hblock in
/-- **`Φ^*Φ` reads `2^{18}` times the expectation of the sides** on the left colour wire. -/
theorem series_read :
    (((chanOperator R hL hR).series (chanStarOperator R hL hR)).table.submatrix
        (physicalChannelNumbering leftColour) (physicalChannelNumbering leftColour)).map
          P.field.complexEmbedding =
      P.field.complexEmbedding ((2 : P.field.K) ^ 18) • sideExpC := by
  rw [MarkedRectangularOperator.table_series_submatrix _ _ _ _ _
    (physicalChannelNumbering_complete leftColour leftColour_complete), Matrix.map_mul]
  ext ⟨a, b⟩ ⟨c, d⟩
  rw [Matrix.mul_apply, Matrix.smul_apply, sideExpC_apply, complexEmbedding_two_pow, smul_eq_mul]
  simp only [Matrix.map_apply, Matrix.submatrix_apply]
  rw [Fintype.sum_prod_type]
  simp only [physicalChannelNumbering, Function.Embedding.coeFn_mk, leftColour]
  change ∑ u : Fin 8, ∑ v : Fin 8, P.field.complexEmbedding ((chanStarOperator R hL hR).table
      ![.inl a, .inl b] ![.inl u, .inl v]) * P.field.complexEmbedding ((chanOperator R hL hR).table
      ![.inl u, .inl v] ![.inl c, .inl d]) = _
  simp only [table_chanStarOperator R hL hR _ hblock, table_chanOperator R hL hR _ hblock]
  have e := congrArg GaussianInt.toComplex (series_entry a b c d)
  simp only [map_sum, map_mul, GaussianInt.toComplex_star] at e
  simp only [map_sum, map_mul, GaussianInt.toComplex_star]
  rw [e]
  simp only [XC, Matrix.map_apply, map_ofNat, Complex.star_def]
  ring

include hL hR hblock in
/-- **The expectation of the sides is a native anchored expectation** on the left colour wire of `C₈`: it is placed
by the series of the channel of the weight and its adjoint, whose table is `2^{18}` times it. -/
theorem sideExpC_mem :
    sideExpC ∈ NativeAnchoredChannel.expectationFamily R (neutralChannelWord false)
      (physicalChannelNumbering leftColour) P.field.complexEmbedding := by
  refine ⟨⟨⟨(chanOperator R hL hR).series (chanStarOperator R hL hR), (2 : P.field.K) ^ 18, ?_,
    series_read R hL hR hblock⟩,
    ⟨Fin 4, inferInstance, krausC, 4, by norm_num, rfl⟩,
    normalizedGramChannel_identity krausC (by norm_num) krausC_covariance,
    normalizedGramChannel_adjoint_identity krausC (by norm_num) krausC_covariance',
    sideExpC_uniform⟩, sideExpC_hermitian, sideExpC_idempotent⟩
  intro h
  have := congrArg P.field.complexEmbedding h
  rw [complexEmbedding_two_pow, map_zero] at this
  norm_num at this

/-- **The fixed matrices of the expectation of the sides commute with every `X^k`.** -/
theorem commute_of_twirlC_fixed (Y : Matrix (Fin 8) (Fin 8) ℂ) (fixed : sideExpC *ᵥ entries Y = entries Y)
    (k : Fin 4) : Commute Y (XC k) := by
  rw [sideExpC_mulVec] at fixed
  have hY : twirlC Y = Y := by
    ext i j
    exact congrFun fixed (i, j)
  have h := twirlC_conj k Y
  rw [hY] at h
  change Y * XC k = XC k * Y
  calc Y * XC k = XC k * Y * (XC k)ᴴ * XC k := by rw [h]
    _ = XC k * Y := by rw [Matrix.mul_assoc, XC_unitary, Matrix.mul_one]

/-! ### The powers of `X` lie in the algebra of the left side -/

include hL hR hblock in
/-- **Every power `X^k` lies in the algebra of the left side of `C₈`** (the inclusion from the gadget): for every
native uniform code model of the left colour wire, at a palette with finitely many rays at the four-leg neutral
contour, the span of the atoms of the code contains `X^k`. -/
theorem power_mem_code
    (finite : (ResidueBoundaryGadget.rays R (operatorContour (neutralChannelWord false)
      (neutralChannelWord false))).Finite)
    (C : NativeUniformCodeModel R false leftColour P.field.complexEmbedding) (k : Fin 4) :
    XC k ∈ C.codeAtoms.code := by
  have member := sideExpC_mem R hL hR hblock
  obtain ⟨D, one, -, -⟩ := NativeAnchoredChannel.exists_uniformSplit leftColour P.field.complexEmbedding
    leftColour_complete ⟨0⟩ finite member
  obtain ⟨owner, read⟩ := NativeUniformCodeModel.exists_individualCodeAtomPartition C D member one
  have atom (a : Fin D.blockCount) : D.codeAtom a ∈ C.codeAtoms.code := by
    rw [read a]
    refine Submodule.sum_mem _ fun g _ => ?_
    split_ifs
    · exact C.codeAtoms.atom_mem g
    · exact Submodule.zero_mem _
  have fixed := D.commutantChannel_fixes_of_commutes (XC k) (fun Y hY => commute_of_twirlC_fixed Y hY k)
  obtain ⟨c, hc⟩ := D.coefficients_of_code_fixed one _ fixed
  rw [hc]
  exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (atom a)

include hL hR hblock in
/-- **The algebra of the left side of `C₈` contains `span{I, X, X², X³}`.** -/
theorem powers_le_code
    (finite : (ResidueBoundaryGadget.rays R (operatorContour (neutralChannelWord false)
      (neutralChannelWord false))).Finite)
    (C : NativeUniformCodeModel R false leftColour P.field.complexEmbedding) :
    Submodule.span ℂ (Set.range XC) ≤ C.codeAtoms.code := by
  rw [Submodule.span_le]
  rintro _ ⟨k, rfl⟩
  exact power_mem_code R hL hR hblock finite C k

end SymPlGH.Paper.ExamplesC8
