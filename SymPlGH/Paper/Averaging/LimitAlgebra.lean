module

public import SymPlGH.Hardness.Sorted.PumpStationaryLimit
public import SymPlGH.Problem.PhysicalOppositeDiamond
public import SymPlGH.Problem.DoubleDiamondSpectrum
public import SymPlGH.Problem.DoubleDiamondAlgebraicKernel
public import SymPlGH.Core.TopSpectralProductCompatibility

@[expose] public section

attribute [local simp] Function.swap

/-!
# The limit of the averaging map on an arbitrary matrix: algebra

The averaging map `Φ` of a Hadamard matrix `H` (`Channel.phi`) and its limit `Π`
(`Channel.piMat`) act on all complex matrices. This file collects the algebra needed to insert
`Π(X)` for an arbitrary matrix `X` with entries in a number field.

* `complexDiamond`: the opposite-shore diamond with an arbitrary complex chord, and
  `oppositeDiamondFieldKernel_embed_complex`: the exact field kernel of the physical diamond
  maps to it.
* `complexDiamond_transpose_complexDiamond`: the two half-steps of the physical annulus send `Z`
  to `q³ Φ(Zᵀ)`; the chord is read in the opposite orientation, so the iterates alternate
  between `X` and `Xᵀ`. `phi_transpose`: `Φ` commutes with the transpose.
* `mulVec_vecC`: on ordered pairs `Φ` is the real pinching matrix `doubleDiamondPinching H`.
* `exists_field_piMat`: if `Φ` is defined over a subfield `K ⊆ ℂ`, then `Π` maps `K`-matrices
  to `K`-matrices. The space splits as the kernel plus the range of `Φ - 1` over `K`; the two
  meet in zero because `Π` fixes the first and kills the second.
* `signedModes_compatible`: exact modes with real readings in `[-1, 1]` select the modes of
  absolute value one by the product interpolation machine.
-/

noncomputable section

namespace SymPlGH.Paper.Averaging

open Matrix Finset SymPlGH.Hardness.Sorted.Channel SymPlGH.TwoSorted
open scoped ComplexConjugate BigOperators Matrix

variable {q : ℕ}

/-- The opposite-shore diamond of the Hadamard matrix `H` with an arbitrary complex chord `S`:
the entry at `(j, l)` is `∑_{a,b} S(a,b) H(a,j) conj H(b,j) conj H(a,l) H(b,l)`. -/
def complexDiamond (H S : Matrix (Fin q) (Fin q) ℂ) : Matrix (Fin q) (Fin q) ℂ :=
  fun j l => ∑ a, ∑ b, S a b * (H a j * conj (H b j) * conj (H a l) * H b l)

/-- At a torsion period the exact field kernel of the physical diamond is the complex diamond
of the embedded chord. -/
theorem oppositeDiamondFieldKernel_embed_complex {K : Type} [CommSemiring K] (φ : K →+* ℂ)
    (period : ℕ) (period_pos : 0 < period) (A S : Matrix (Fin q) (Fin q) K)
    (H : Matrix (Fin q) (Fin q) ℂ) (hadamard : H.IsHadamard)
    (hA : ∀ j a, φ (A j a) = H a j) (torsion : ∀ a j, H a j ^ period = 1) (j l : Fin q) :
    φ (oppositeDiamondFieldKernel period A S j l) = complexDiamond H (S.map φ) j l := by
  have inverseArm (a j : Fin q) : H a j ^ (period - 1) = conj (H a j) := by
    have unit : H a j * conj (H a j) = 1 := (SymPlGH.Hardness.Sorted.IsHadamard.entry_unimodular' (hK := hadamard)) a j
    have hne : H a j ≠ 0 := by
      intro hz
      rw [hz, zero_mul] at unit
      exact zero_ne_one unit
    apply mul_left_cancel₀ hne
    rw [← pow_succ', show period - 1 + 1 = period by omega, torsion, unit]
  simp only [oppositeDiamondFieldKernel, complexDiamond, map_sum, map_mul, map_pow, hA,
    inverseArm, Matrix.map_apply]

/-- The physical annulus: two half-steps send `Z` to `q³ Φ(Zᵀ)`. -/
theorem complexDiamond_transpose_complexDiamond [NeZero q] (H Z : Matrix (Fin q) (Fin q) ℂ) :
    complexDiamond Hᵀ (complexDiamond H Z) = ((q : ℂ) ^ 3) • phi H Zᵀ := by
  ext x y
  rw [Matrix.smul_apply, phi_apply, smul_eq_mul, Fintype.card_fin]
  have hq : ((q : ℂ) ^ 3) * ((q : ℂ)⁻¹ ^ 3) = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ (by exact_mod_cast (NeZero.ne q)), one_pow]
  rw [← mul_assoc, hq, one_mul]
  let f : Fin q → Fin q → Fin q → Fin q → ℂ := fun c d s s' =>
    Z s' s * (H x c * conj (H x d) * conj (H s c) * H s d * H s' c * conj (H s' d) *
      conj (H y c) * H y d)
  calc complexDiamond Hᵀ (complexDiamond H Z) x y = ∑ c, ∑ d, ∑ s', ∑ s, f c d s s' := by
        simp only [complexDiamond, Matrix.transpose_apply, Finset.sum_mul]
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ =>
          Finset.sum_congr rfl fun s' _ => Finset.sum_congr rfl fun s _ => ?_
        simp only [f]
        ring
    _ = ∑ s, ∑ s', ∑ c, ∑ d, f c d s s' := sum4 f
    _ = _ := by
        refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => ?_
        simp only [annulus, w, Matrix.transpose_apply, Finset.sum_mul, map_mul,
          Complex.conj_conj]
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
        simp only [f]
        ring

/-- The annulus kernel is symmetric under exchanging both pairs of indices. -/
theorem annulus_swap [NeZero q] (H : Matrix (Fin q) (Fin q) ℂ) (r r' s s' : Fin q) :
    annulus H r' r s' s = annulus H r r' s s' := by
  rw [annulus_eq, annulus_eq]
  congr 1
  have : (∑ c, H r' c * conj (H s' c) * H s c * conj (H r c)) =
      conj (∑ c, H r c * conj (H s c) * H s' c * conj (H r' c)) := by
    simp only [map_sum, map_mul, Complex.conj_conj]
    exact Finset.sum_congr rfl fun c _ => by ring
  rw [this, Complex.normSq_conj]

/-- `Φ` commutes with the transpose. -/
theorem phi_transpose [NeZero q] (H Z : Matrix (Fin q) (Fin q) ℂ) : phi H Zᵀ = (phi H Z)ᵀ := by
  ext x y
  rw [Matrix.transpose_apply, phi_apply, phi_apply]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => ?_
  rw [Matrix.transpose_apply, annulus_swap]

/-- `Φ` is homogeneous. -/
theorem phi_smul [NeZero q] (H : Matrix (Fin q) (Fin q) ℂ) (c : ℂ) (Z : Matrix (Fin q) (Fin q) ℂ) :
    phi H (c • Z) = c • phi H Z := by
  ext x y
  simp only [phi_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => ?_
  ring

theorem phi_iterate_transpose [NeZero q] (H Z : Matrix (Fin q) (Fin q) ℂ) (n : ℕ) :
    (phi H)^[n] Zᵀ = ((phi H)^[n] Z)ᵀ := by
  induction n generalizing Z with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, phi_transpose, ih]

theorem phi_iterate_smul [NeZero q] (H : Matrix (Fin q) (Fin q) ℂ) (c : ℂ) (Z : Matrix (Fin q) (Fin q) ℂ)
    (n : ℕ) : (phi H)^[n] (c • Z) = c • (phi H)^[n] Z := by
  induction n generalizing Z with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, phi_smul, ih]

/-- A matrix read as a vector on ordered pairs. -/
def vecC {R : Type} (Z : Matrix (Fin q) (Fin q) R) : Fin q × Fin q → R := fun p => Z p.1 p.2

/-- On ordered pairs, `Φ` is the real pinching matrix. -/
theorem mulVec_vecC [NeZero q] (H Z : Matrix (Fin q) (Fin q) ℂ) :
    (SymPlGH.TwoSorted.doubleDiamondPinching H).map ((↑) : ℝ → ℂ) *ᵥ vecC Z =
      vecC (phi H Z) := by
  have pinch (x y : Fin q × Fin q) : SymPlGH.TwoSorted.doubleDiamondPinching H x y =
      ((Fintype.card (Fin q) : ℝ) ^ 3)⁻¹ *
        Complex.normSq (∑ j, H x.1 j * star (H x.2 j) * star (H y.1 j) * H y.2 j) := rfl
  ext ⟨r, r'⟩
  simp only [vecC]
  rw [phi_apply]
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, pinch, Fintype.sum_prod_type,
    Complex.ofReal_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => ?_
  rw [annulus_eq]
  have : (∑ c, H r c * star (H r' c) * star (H s c) * H s' c) =
      ∑ c, H r c * conj (H s c) * H s' c * conj (H r' c) :=
    Finset.sum_congr rfl fun c _ => by simp only [RCLike.star_def]; ring
  rw [this, show vecC Z (s, s') = Z s s' from rfl]
  push_cast
  ring

theorem pow_mulVec_vecC [NeZero q] (H Z : Matrix (Fin q) (Fin q) ℂ) (n : ℕ) :
    ((SymPlGH.TwoSorted.doubleDiamondPinching H).map ((↑) : ℝ → ℂ)) ^ n *ᵥ vecC Z =
      vecC ((phi H)^[n] Z) := by
  induction n generalizing Z with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← Matrix.mulVec_mulVec, mulVec_vecC, ih, Function.iterate_succ_apply]

/-! ### `Π` is defined over the field of `Φ` -/

theorem piMat_add [NeZero q] {H : Matrix (Fin q) (Fin q) ℂ} (hH : H.IsHadamard)
    (A B : Matrix (Fin q) (Fin q) ℂ) : piMat hH (A + B) = piMat hH A + piMat hH B := by
  simp [piMat, map_add]

theorem piMat_sub [NeZero q] {H : Matrix (Fin q) (Fin q) ℂ} (hH : H.IsHadamard)
    (A B : Matrix (Fin q) (Fin q) ℂ) : piMat hH (A - B) = piMat hH A - piMat hH B := by
  simp [piMat, map_sub]

/-- `Π ∘ Φ = Π`. -/
theorem piMat_phi [NeZero q] {H : Matrix (Fin q) (Fin q) ℂ} (hH : H.IsHadamard)
    (U : Matrix (Fin q) (Fin q) ℂ) : piMat hH (phi H U) = piMat hH U := by
  have h2 : Filter.Tendsto (fun j => (phi H)^[j] (phi H U)) Filter.atTop
      (nhds (piMat hH U)) := by
    have := (piMat_tendsto hH U).comp (Filter.tendsto_add_atTop_nat 1)
    simpa only [Function.comp_def, Function.iterate_succ_apply] using this
  exact tendsto_nhds_unique (piMat_tendsto hH (phi H U)) h2

/-- `Π` fixes the fixed points of `Φ`. -/
theorem piMat_of_phi_fixed [NeZero q] {H : Matrix (Fin q) (Fin q) ℂ} (hH : H.IsHadamard)
    {W : Matrix (Fin q) (Fin q) ℂ} (hW : phi H W = W) : piMat hH W = W := by
  have h := piMat_tendsto hH W
  simp only [Function.iterate_fixed hW] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

/-- **`Π` is defined over the field of `Φ`.** If a `K`-linear map `Φ_K` on the matrices over a
field `K ⊆ ℂ` lifts `Φ`, then `Π` sends every matrix over `K` to a matrix over `K`. -/
theorem exists_field_piMat [NeZero q] {K : Type} [Field K] (φ : K →+* ℂ)
    {H : Matrix (Fin q) (Fin q) ℂ} (hH : H.IsHadamard)
    (Φ : Matrix (Fin q) (Fin q) K →ₗ[K] Matrix (Fin q) (Fin q) K)
    (hΦ : ∀ Y, (Φ Y).map φ = phi H (Y.map φ)) (X : Matrix (Fin q) (Fin q) K) :
    ∃ L : Matrix (Fin q) (Fin q) K, L.map φ = piMat hH (X.map φ) := by
  let N := Φ - LinearMap.id
  have mapInj : ∀ Y : Matrix (Fin q) (Fin q) K, Y.map φ = 0 → Y = 0 := fun Y h => by
    ext i j
    have := congrFun (congrFun h i) j
    simpa using this
  have mapSub : ∀ A B : Matrix (Fin q) (Fin q) K, (A - B).map φ = A.map φ - B.map φ :=
    fun A B => by ext; simp
  have mapAdd : ∀ A B : Matrix (Fin q) (Fin q) K, (A + B).map φ = A.map φ + B.map φ :=
    fun A B => by ext; simp
  have rangeRead : ∀ u, piMat hH ((N u).map φ) = 0 := fun u => by
    have e1 : (N u).map φ = phi H (u.map φ) - u.map φ := by
      simp only [N, LinearMap.sub_apply, LinearMap.id_apply, mapSub, hΦ]
    rw [e1, piMat_sub, piMat_phi, sub_self]
  have kerRead : ∀ w, w ∈ LinearMap.ker N → piMat hH (w.map φ) = w.map φ := fun w hw => by
    have hfix : Φ w = w := by
      have := LinearMap.mem_ker.mp hw
      simpa [N, sub_eq_zero] using this
    exact piMat_of_phi_fixed hH (by rw [← hΦ, hfix])
  have disj : Disjoint (LinearMap.ker N) (LinearMap.range N) := by
    rw [Submodule.disjoint_def]
    rintro w hk ⟨u, rfl⟩
    apply mapInj
    rw [← kerRead _ hk, rangeRead]
  have top : LinearMap.ker N ⊔ LinearMap.range N = ⊤ :=
    Submodule.eq_top_of_disjoint _ _
      (by rw [add_comm, LinearMap.finrank_range_add_finrank_ker]) disj
  have hX : X ∈ LinearMap.ker N ⊔ LinearMap.range N := top ▸ Submodule.mem_top
  obtain ⟨w, hw, v, ⟨u, rfl⟩, hsum⟩ := Submodule.mem_sup.mp hX
  refine ⟨w, ?_⟩
  rw [← hsum, mapAdd, piMat_add, rangeRead, add_zero, kerRead w hw]

/-! ### Signed modes -/

private theorem listProduct_abs_eq_one_iff {I : Type*} (rho : I → ℝ)
    (bounded : ∀ i, |rho i| ≤ 1) (xs : List I) :
    (xs.map fun i => |rho i|).prod = 1 ↔ ∀ i ∈ xs, |rho i| = 1 := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    simp only [List.map_cons, List.prod_cons, List.mem_cons, forall_eq_or_imp, ← ih]
    have tailNonnegative : 0 ≤ (xs.map fun i => |rho i|).prod :=
      List.prod_nonneg (fun y hy => by
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hy; exact abs_nonneg _)
    have tailBound : (xs.map fun i => |rho i|).prod ≤ 1 := by
      simpa only [List.map_const', List.prod_replicate, one_pow] using
        List.prod_map_le_prod_map₀ (s := xs) (fun i => |rho i|) (fun _ => (1 : ℝ))
        (fun j _ => abs_nonneg _) (fun j _ => bounded j)
    constructor
    · intro top
      have head := mul_le_of_le_one_right (abs_nonneg (rho i)) tailBound
      have tail := mul_le_of_le_one_left tailNonnegative (bounded i)
      rw [top] at head tail
      exact ⟨(bounded i).antisymm head, tailBound.antisymm tail⟩
    · rintro ⟨one, ones⟩
      rw [one, ones, mul_one]

private theorem abs_listProduct {I : Type*} (rho : I → ℝ) (xs : List I) :
    |(xs.map rho).prod| = (xs.map fun i => |rho i|).prod := by
  induction xs with
  | nil => simp
  | cons i xs ih => simp only [List.map_cons, List.prod_cons, abs_mul, ih]

/-- **Signed modes.** Exact modes whose real readings lie in `[-1, 1]` keep exactly the modes of
absolute value one in the product interpolation machine, with a common nonzero scale on every
occurrence. -/
theorem signedModes_compatible {I K : Type} [Field K] (embed : K →+* ℂ)
    (modes : I → K) (rho : I → ℝ) (read : ∀ i, embed (modes i) = (rho i : ℂ))
    (bounded : ∀ i, |rho i| ≤ 1) (scale : K) (live : scale ≠ 0) :
    let A : I → K := fun i => scale * modes i
    let B : I → K := fun i => if |rho i| = 1 then 1 else 0
    (∀ i, A i = 0 → B i = 0) ∧ PlanarHom.ProductCompatibility.Compatible A B := by
  classical
  intro A B
  have word (xs : List I) :
      (xs.map B).prod = if (xs.map fun i => |rho i|).prod = 1 then 1 else 0 := by
    by_cases keep : ∀ i ∈ xs, |rho i| = 1
    · rw [ite_eq_left ((listProduct_abs_eq_one_iff rho bounded xs).mpr keep)]
      have ones : xs.map B = xs.map (fun _ => (1 : K)) := by
        apply List.map_congr_left
        intro i hi
        simp only [B, ite_eq_left (keep i hi)]
      rw [ones, List.map_const', List.prod_replicate, one_pow]
    · rw [ite_eq_right (keep ∘ (listProduct_abs_eq_one_iff rho bounded xs).mp)]
      push Not at keep
      obtain ⟨i, hi, notOne⟩ := keep
      apply List.prod_eq_zero_iff.mpr
      exact List.mem_map.mpr ⟨i, hi, ite_eq_right notOne⟩
  have normalized (xs : List I) : (xs.map A).prod = scale ^ xs.length * (xs.map modes).prod := by
    simp only [A, List.prod_map_mul, List.map_const', List.prod_replicate]
  refine ⟨fun i zero => ?_, fun xs ys lengthEq _ _ productEq => ?_⟩
  · have z : modes i = 0 := (mul_eq_zero.mp zero).resolve_left live
    have : rho i = 0 := by
      have := read i
      rw [z, map_zero] at this
      exact_mod_cast this.symm
    simp only [B, this, abs_zero, zero_ne_one, ite_false]
  · rw [normalized, normalized, ← lengthEq] at productEq
    have same := congrArg embed (mul_left_cancel₀ (pow_ne_zero xs.length live) productEq)
    have exactProduct (zs : List I) : embed ((zs.map modes).prod) = ((zs.map rho).prod : ℂ) := by
      change embed ((zs.map modes).prod) = Complex.ofRealHom ((zs.map rho).prod)
      simp only [map_list_prod, List.map_map, Function.comp_def, read]
      rfl
    rw [exactProduct, exactProduct, Complex.ofReal_inj] at same
    rw [word, word, ← abs_listProduct, ← abs_listProduct, same]

/-! ### The modes of the alternating iterates -/

open SymPlGH.Bridge SymPlGH.Statement in
/-- **The modes of the alternating physical iterates.** For a Hadamard matrix `A` over `Q̄` and a
vector `v` on ordered pairs, the vectors `T^n (σ^n v)`, where `T` is the algebraic pinching
matrix and `σ` exchanges the two coordinates, are exponential sums `∑_m s_m^n tab_m` with real
readings `ρ_m ∈ [-1, 1]`; the sum of the `tab_m` with `|ρ_m| = 1` is the limit of `T^n v`. -/
theorem exists_alternatingModes [NeZero q] (A : Matrix (Fin q) (Fin q) Qbar)
    (hadamard : (A.map qbarComplexEmbedding).IsHadamard) (v : Fin q × Fin q → Qbar) :
    ∃ (k : ℕ) (s : Fin k → Qbar) (rho : Fin k → ℝ) (tab : Fin k → Fin q × Fin q → Qbar),
      (∀ m, qbarComplexEmbedding (s m) = (rho m : ℂ)) ∧ (∀ m, |rho m| ≤ 1) ∧
      (∀ n, algebraicDoubleDiamondPinching A ^ n *ᵥ
          (if Even n then v else fun p => v p.swap) = ∑ m, s m ^ n • tab m) ∧
      Filter.Tendsto (fun n => fun p => qbarComplexEmbedding
          ((algebraicDoubleDiamondPinching A ^ n *ᵥ v) p)) Filter.atTop
        (nhds fun p => qbarComplexEmbedding
          ((∑ m, (if |rho m| = 1 then (1 : Qbar) else 0) • tab m) p)) := by
  obtain ⟨k, eig, rho, proj, read, nn, le1, powers⟩ :=
    exists_algebraicDoubleDiamondSpectrum A hadamard
  let σv : Fin q × Fin q → Qbar := fun p => v p.swap
  let vp : Fin q × Fin q → Qbar := (2 : Qbar)⁻¹ • (v + σv)
  let vm : Fin q × Fin q → Qbar := (2 : Qbar)⁻¹ • (v - σv)
  have two : (2 : Qbar) ≠ 0 := two_ne_zero
  have parity : ∀ n, (if Even n then v else σv) = vp + (-1 : Qbar) ^ n • vm := fun n => by
    rcases Nat.even_or_odd n with h | h
    · rw [ite_eq_left h, h.neg_one_pow, one_smul]
      ext p; simp only [vp, vm, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      field_simp; ring
    · rw [ite_eq_right (Nat.not_even_iff_odd.mpr h), h.neg_one_pow, neg_one_smul]
      ext p; simp only [vp, vm, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.neg_apply,
        smul_eq_mul]
      field_simp; ring
  let s : Fin (k + k) → Qbar := Fin.addCases (fun i => eig i) (fun i => -eig i)
  let rr : Fin (k + k) → ℝ := Fin.addCases (fun i => rho i) (fun i => -rho i)
  let tab : Fin (k + k) → Fin q × Fin q → Qbar :=
    Fin.addCases (fun i => proj i *ᵥ vp) (fun i => proj i *ᵥ vm)
  have absEq : ∀ i, |rho i| = 1 ↔ rho i = 1 := fun i => by rw [abs_of_nonneg (nn i)]
  refine ⟨k + k, s, rr, tab, ?_, ?_, ?_, ?_⟩
  · intro m
    refine Fin.addCases (fun i => ?_) (fun i => ?_) m
    · simp only [s, rr, Fin.addCases_left, read]
    · simp only [s, rr, Fin.addCases_right, map_neg, read, Complex.ofReal_neg]
  · intro m
    refine Fin.addCases (fun i => ?_) (fun i => ?_) m
    · simp only [rr, Fin.addCases_left, abs_of_nonneg (nn i), le1]
    · simp only [rr, Fin.addCases_right, abs_neg, abs_of_nonneg (nn i), le1]
  · intro n
    change _ *ᵥ (if Even n then v else σv) = _
    rw [parity, powers, Fin.sum_univ_add, Matrix.sum_mulVec, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [s, tab, Fin.addCases_left, Fin.addCases_right]
    have sign : (-eig i) ^ n = (-1 : Qbar) ^ n * eig i ^ n := by ring
    rw [sign, Matrix.smul_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul (proj i) ((-1 : Qbar) ^ n) vm]
    ext p
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · simp only [powers]
    have target : (∑ m, (if |rr m| = 1 then (1 : Qbar) else 0) • tab m) =
        ∑ i, (if rho i = 1 then (1 : Qbar) else 0) • (proj i *ᵥ v) := by
      rw [Fin.sum_univ_add, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [rr, tab, Fin.addCases_left, Fin.addCases_right, abs_neg, absEq]
      rw [← smul_add, ← Matrix.mulVec_add]
      congr 2
      ext p; simp only [vp, vm, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      field_simp; ring
    rw [target]
    simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, map_sum, map_mul, map_pow, read]
    rw [tendsto_pi_nhds]
    intro p
    refine tendsto_finsetSum _ fun i _ => ?_
    by_cases h : rho i = 1
    · simp only [h, Complex.ofReal_one, one_pow, one_mul, ite_true, map_one]
      exact tendsto_const_nhds
    · simp only [h, ite_false, map_zero, zero_mul]
      have hlt : rho i < 1 := lt_of_le_of_ne (le1 i) h
      have hpow : Filter.Tendsto (fun n : ℕ => ((rho i : ℂ)) ^ n) Filter.atTop (nhds 0) := by
        apply tendsto_pow_atTop_nhds_zero_of_norm_lt_one
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (nn i)]
        exact hlt
      simpa using hpow.mul_const (qbarComplexEmbedding ((proj i *ᵥ v) p))

end SymPlGH.Paper.Averaging
