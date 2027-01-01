module

public import SymPlGH.Paper.Averaging.LimitAlgebra
public import SymPlGH.Problem.Paid.PaidDiamondStationaryQuery

@[expose] public section

attribute [local simp] Function.swap

/-!
# The limit of the averaging map is insertable

Let `X` be a table on the quotient colours of one shore of the dephased data `D`, read as the
selected label of a paid language (an insertable list whose member is the pullback of `X`).
`exists_piMat_insertable` shows that the language with the pullback of `Π(X)` appended is again
paid: there is a matrix `L` over the exact field with `L = Π(X)` after the complex embedding, and
a query for the enlarged language.

The queries are the numbered annuli of the paid diamond samples. On the quotient the `n`-th
annulus is `scaleⁿ` times the `n`-th iterate of the exact field annulus applied to `X`
(`labelDiamondSample_value`). After the complex embedding one annulus is `q³ Φ(Zᵀ)`
(`fieldAnnulus_embed`), so the samples are `(q³ scale)ⁿ Φⁿ(X)` for even `n` and
`(q³ scale)ⁿ Φⁿ(Xᵀ)` for odd `n`. Their modes (`exists_labelSampleModes`) come from the spectrum
of the algebraic pinching matrix, split into the symmetric and the antisymmetric part of `X`;
the modes of absolute value one recover `Π(X)`, which lies over the original field
(`exists_field_piMat`).
-/

noncomputable section

namespace SymPlGH.Paper.Averaging

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.TypedPendant SymPlGH.TwoSorted
open SymPlGH.TwoSorted.TwinPhaseCompletionData
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode PlanarHom.EdgeSubstitution
open PlanarHom.PrescribedDomains PlanarHom.TypedGadgetAppend PlanarHom.FiniteLanguageAliases
open PlanarHom.HomogeneousSourceOrientation PlanarHom.MatrixFamilyInterpolationMachines
open PlanarHom.FixedFieldEncodingTransport PlanarHom.ProductCompatibility
open SymPlGH.Reduction.Exact SymPlGH.Complexity.Structured SymPlGH.Bridge
open SymPlGH.Hardness.Sorted.Channel
open Filter
open scoped Classical Matrix BigOperators Topology ComplexConjugate

variable {F : ExactFieldPresentation} {l r q : ℕ}

private abbrev fieldBits (F : ExactFieldPresentation) :=
  (numberFieldEncoding F.planarHomBasis).toFinEncoding

local notation "Dom" => crossDomains l r
local notation "Colour" => Fin (l+r)
local notation "U" K => extendedUnaries (Fin.elim0 : Fin 0 → Colour → K) Dom

/-- The oriented core of the dephased data divided by a scalar. -/
def scaledCore (D : TwinPhaseCompletionData F l r q q) (scalar : F.Kˣ) (s : Fin 2) :
    Matrix (Fin q) (Fin q) F.K :=
  Matrix.of fun i j => D.orientedCore s i j / (scalar : F.K)

/-- One exact field annulus on the quotient of the shore `tag`: the opposite diamond towards the
other shore followed by the diamond back. -/
def fieldAnnulus (D : TwinPhaseCompletionData F l r q q) (scalar : F.Kˣ) (common : ℕ)
    (tag : Fin 2) (Y : Matrix (Fin q) (Fin q) F.K) : Matrix (Fin q) (Fin q) F.K :=
  oppositeDiamondFieldKernel common (scaledCore D scalar tag.rev)ᵀ
    (oppositeDiamondFieldKernel common (scaledCore D scalar tag)ᵀ Y)

/-- The exact field kernel is linear in its chord. -/
def fieldKernelLin {K : Type} [Field K] (period : ℕ) (A : Matrix (Fin q) (Fin q) K) :
    Matrix (Fin q) (Fin q) K →ₗ[K] Matrix (Fin q) (Fin q) K where
  toFun S := oppositeDiamondFieldKernel period A S
  map_add' S S' := by
    ext j l
    simp only [oppositeDiamondFieldKernel, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c S := by
    ext j l
    simp only [oppositeDiamondFieldKernel, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum,
      RingHom.id_apply]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring

/-- The physical annulus: on the shore `tag` the `n`-th numbered paid diamond sample with chord
`A`, read on the quotient, is `scaleⁿ` times the `n`-th exact field annulus of `X`. -/
theorem labelDiamondSample_value (D : TwinPhaseCompletionData F l r q q) {tag : Fin 2}
    (A : Matrix Colour Colour F.K) (X : Matrix (Fin q) (Fin q) F.K)
    (pullback : ∀ a b : Dom tag, A a.val b.val = X (D.quotientClass a.val) (D.quotientClass b.val))
    (width : Fin 2 → ℕ) (positiveWidth : ∀ s, 0 < width s)
    (fibres : ∀ s a, Nat.card {i : Dom s // D.quotientClass i.val = a} = width s)
    (scalar : F.Kˣ) (period : ℕ) (period_pos : 0 < period) :
    ∃ scale : F.Kˣ, ∀ n (i j : Dom tag),
      templateInteraction (paidDiamondSample (D.period * period) tag n) ![D.nativeTable, A]
        (extendedUnaries (Fin.elim0 : Fin 0 → Colour → F.K) Dom) i.val j.val =
      (scale : F.K) ^ n * (fieldAnnulus D scalar (D.period * period) tag)^[n] X
        (D.quotientClass i.val) (D.quotientClass j.val) := by
  let common := D.period * period
  have common_pos : 0 < common := Nat.mul_pos D.period_pos period_pos
  let sideScale (s : Fin 2) := (((scalar : F.K)^common)^2) * (width s : F.K)^2
  let T (s : Fin 2) : Matrix (Fin q) (Fin q) F.K := scaledCore D scalar s
  have rev (s : Fin 2) : Fin.rev s = 1-s := by fin_cases s <;> decide
  have phase (a : Colour) : D.phaseAt a ^ common = 1 := by
    rw [show common = D.period * period from rfl,pow_mul,D.phaseAt_pow,one_pow]
  have crossRead (s : Fin 2) (i : Dom s) (j : Dom s.rev) : D.nativeTable i.val j.val =
      (scalar : F.K) * (D.phaseAt i.val * T s (D.quotientClass i.val) (D.quotientClass j.val) *
        D.phaseAt j.val) := by
    let selected : Dom (1-s) := ⟨j.val,by rw [← rev s]; exact j.property⟩
    have read := D.nativeTable_eq_class_mul_phases s i selected
    change D.nativeTable i.val j.val = D.phaseAt i.val *
      D.orientedCore s (D.quotientClass i.val) (D.quotientClass j.val) * D.phaseAt j.val at read
    rw [read]
    change _ = (scalar : F.K) * (D.phaseAt i.val *
      (D.orientedCore s (D.quotientClass i.val) (D.quotientClass j.val) / (scalar : F.K)) *
        D.phaseAt j.val)
    field_simp [scalar.ne_zero]
  let M : Fin 2 → Matrix Colour Colour F.K := ![D.nativeTable, A]
  let Un := extendedUnaries (Fin.elim0 : Fin 0 → Colour → F.K) Dom
  let W (n : ℕ) := templateInteraction (paidDiamondSample common tag n) M Un
  let C : ℕ → Matrix (Fin q) (Fin q) F.K := fun n => (fieldAnnulus D scalar common tag)^[n] X
  let scale := sideScale tag.rev * sideScale tag
  let _ : CharZero F.K := Algebra.charZero_of_charZero ℚ F.K
  have sideScaleLive (s : Fin 2) : sideScale s ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ scalar.ne_zero))
        (pow_ne_zero _ (Nat.cast_ne_zero.mpr (positiveWidth s).ne'))
  let unit := Units.mk0 scale (mul_ne_zero (sideScaleLive _) (sideScaleLive _))
  have fieldHalf (s : Fin 2) (Y : Matrix Colour Colour F.K) (B : Matrix (Fin q) (Fin q) F.K)
      (c : F.K)
      (placed : ∀ i j : Dom s, Y i.val j.val = c * B (D.quotientClass i.val) (D.quotientClass j.val))
      (i j : Dom s.rev) :
      paidDiamondTable D.nativeTable Y (Dom s) common i.val j.val =
        (sideScale s * c) * oppositeDiamondFieldKernel common (T s)ᵀ B
          (D.quotientClass i.val) (D.quotientClass j.val) := by
    rw [paidDiamondTable_eq_uniformClassDiamond D.nativeTable Y (Dom s) (Dom s.rev)
      (fun a => D.quotientClass a.val) (fun b => D.quotientClass b.val)
      (fun a => D.phaseAt a.val) (fun b => D.phaseAt b.val) (width s) (fibres s) (T s) B
      common common_pos (scalar : F.K) c (fun a => phase a.val) (fun b => phase b.val)
      (crossRead s) placed i j]
    unfold sideScale
    ring
  have next (n : ℕ) : C (n+1) = fieldAnnulus D scalar common tag (C n) :=
    Function.iterate_succ_apply' _ _ _
  have physical (n : ℕ) (i j : Dom tag) :
      W n i.val j.val = scale^n * C n (D.quotientClass i.val) (D.quotientClass j.val) := by
    induction n generalizing i j with
    | zero =>
      change templateInteraction (paidDiamondSample common tag 0) M Un i.val j.val =
        scale^0 * X _ _
      rw [paidDiamondSample_zero_value,pow_zero,one_mul]
      exact pullback i j
    | succ n ih =>
      let Y := paidDiamondTable D.nativeTable (W n) (Dom tag) common
      have inner := fieldHalf tag (W n) (C n) (scale^n) ih
      let i' : Dom tag.rev.rev := ⟨i.val,by rw [Fin.rev_rev]; exact i.property⟩
      let j' : Dom tag.rev.rev := ⟨j.val,by rw [Fin.rev_rev]; exact j.property⟩
      have outer := fieldHalf tag.rev Y (oppositeDiamondFieldKernel common (T tag)ᵀ (C n))
        (sideScale tag * scale^n) inner i' j'
      change paidDiamondTable D.nativeTable Y (Dom tag.rev) common i.val j.val = _ at outer
      change templateInteraction (paidDiamondSample common tag (n+1)) M Un i.val j.val = _
      rw [paidDiamondSample_succ_value, next, pow_succ']
      change paidDiamondTable D.nativeTable Y (Dom tag.rev) common i.val j.val = _
      rw [outer]
      unfold scale fieldAnnulus
      ring
  exact ⟨unit, fun n i j => physical n i j⟩

/-! ### The complex reading of the exact annulus -/

/-- The complex reading of the scaled oriented core. -/
abbrev coreH (D : TwinPhaseCompletionData F l r q q) (scalar : F.Kˣ) (s : Fin 2) :
    Matrix (Fin q) (Fin q) ℂ :=
  F.complexEmbedding.mapMatrix (scaledCore D scalar s)

theorem coreH_hadamard (D : TwinPhaseCompletionData F l r q q) (scalar : F.Kˣ)
    (hadamard : (Matrix.of fun i j => F.complexEmbedding (D.core i j / (scalar : F.K))).IsHadamard)
    (s : Fin 2) : (coreH D scalar s).IsHadamard := by
  fin_cases s
  · exact hadamard
  · exact hadamard.transpose

theorem coreH_rev (D : TwinPhaseCompletionData F l r q q) (scalar : F.Kˣ) (s : Fin 2) :
    coreH D scalar s.rev = (coreH D scalar s)ᵀ := by
  fin_cases s <;> rfl

theorem coreH_torsion (D : TwinPhaseCompletionData F l r q q) (scalar : F.Kˣ) (period : ℕ)
    (torsion : ∀ i j, (D.core i j / (scalar : F.K)) ^ period = 1) (s : Fin 2) (i j : Fin q) :
    coreH D scalar s i j ^ (D.period * period) = 1 := by
  have original : scaledCore D scalar s i j ^ period = 1 := by
    fin_cases s
    · exact torsion i j
    · exact torsion j i
  change (F.complexEmbedding (scaledCore D scalar s i j)) ^ (D.period * period) = 1
  rw [Nat.mul_comm, ← map_pow, pow_mul, original, one_pow, map_one]

/-- After the complex embedding one exact annulus is `q³ Φ(Zᵀ)`. -/
theorem fieldAnnulus_embed [NeZero q] (D : TwinPhaseCompletionData F l r q q) (scalar : F.Kˣ)
    (period : ℕ) (period_pos : 0 < period)
    (hadamard : (Matrix.of fun i j => F.complexEmbedding (D.core i j / (scalar : F.K))).IsHadamard)
    (torsion : ∀ i j, (D.core i j / (scalar : F.K)) ^ period = 1) (tag : Fin 2)
    (Y : Matrix (Fin q) (Fin q) F.K) :
    (fieldAnnulus D scalar (D.period * period) tag Y).map F.complexEmbedding =
      ((q : ℂ) ^ 3) • phi (coreH D scalar tag) (Y.map F.complexEmbedding)ᵀ := by
  have common_pos : 0 < D.period * period := Nat.mul_pos D.period_pos period_pos
  have inner : (oppositeDiamondFieldKernel (D.period * period) (scaledCore D scalar tag)ᵀ Y).map
      F.complexEmbedding = complexDiamond (coreH D scalar tag) (Y.map F.complexEmbedding) := by
    ext j l
    exact oppositeDiamondFieldKernel_embed_complex F.complexEmbedding _ common_pos _ Y _
      (coreH_hadamard D scalar hadamard tag) (fun _ _ => rfl)
      (coreH_torsion D scalar period torsion tag) j l
  have outer : (fieldAnnulus D scalar (D.period * period) tag Y).map F.complexEmbedding =
      complexDiamond (coreH D scalar tag.rev)
        ((oppositeDiamondFieldKernel (D.period * period) (scaledCore D scalar tag)ᵀ Y).map
          F.complexEmbedding) := by
    ext j l
    exact oppositeDiamondFieldKernel_embed_complex F.complexEmbedding _ common_pos _ _ _
      (coreH_hadamard D scalar hadamard tag.rev) (fun _ _ => rfl)
      (coreH_torsion D scalar period torsion tag.rev) j l
  rw [outer, inner, coreH_rev, complexDiamond_transpose_complexDiamond]

/-- The matrix `Z` for even `n` and `Zᵀ` for odd `n`. -/
def parityTranspose {R : Type} (n : ℕ) (Z : Matrix (Fin q) (Fin q) R) : Matrix (Fin q) (Fin q) R :=
  if Even n then Z else Zᵀ

theorem parityTranspose_succ {R : Type} (n : ℕ) (Z : Matrix (Fin q) (Fin q) R) :
    parityTranspose (n + 1) Z = (parityTranspose n Z)ᵀ := by
  unfold parityTranspose
  by_cases h : Even n
  · rw [ite_eq_right (Nat.even_add_one.not.mpr (not_not.mpr h)), ite_eq_left h]
  · rw [ite_eq_left (Nat.even_add_one.mpr h), ite_eq_right h, Matrix.transpose_transpose]

/-- The `n`-th exact annulus is `(q³)ⁿ Φⁿ` of `X` or of `Xᵀ`, according to the parity of `n`. -/
theorem fieldAnnulus_iterate_embed [NeZero q] (D : TwinPhaseCompletionData F l r q q)
    (scalar : F.Kˣ) (period : ℕ) (period_pos : 0 < period)
    (hadamard : (Matrix.of fun i j => F.complexEmbedding (D.core i j / (scalar : F.K))).IsHadamard)
    (torsion : ∀ i j, (D.core i j / (scalar : F.K)) ^ period = 1) (tag : Fin 2)
    (X : Matrix (Fin q) (Fin q) F.K) (n : ℕ) :
    ((fieldAnnulus D scalar (D.period * period) tag)^[n] X).map F.complexEmbedding =
      (((q : ℂ) ^ 3) ^ n) • (phi (coreH D scalar tag))^[n]
        (parityTranspose n (X.map F.complexEmbedding)) := by
  induction n with
  | zero => simp [parityTranspose]
  | succ n ih =>
    rw [Function.iterate_succ_apply', fieldAnnulus_embed D scalar period period_pos hadamard
      torsion, ih, Matrix.transpose_smul, ← phi_iterate_transpose, phi_smul, smul_smul,
      ← parityTranspose_succ, Function.iterate_succ_apply']
    congr 1
    ring

/-- `Φ` over the exact field: `Y ↦ q⁻³` times the exact annulus of `Yᵀ`. -/
def fieldPhi (D : TwinPhaseCompletionData F l r q q) (scalar : F.Kˣ) (common : ℕ) (tag : Fin 2) :
    Matrix (Fin q) (Fin q) F.K →ₗ[F.K] Matrix (Fin q) (Fin q) F.K :=
  ((q : F.K) ^ 3)⁻¹ • ((fieldKernelLin common (scaledCore D scalar tag.rev)ᵀ) ∘ₗ
    (fieldKernelLin common (scaledCore D scalar tag)ᵀ) ∘ₗ
    (Matrix.transposeLinearEquiv (Fin q) (Fin q) F.K F.K).toLinearMap)

theorem fieldPhi_embed [NeZero q] (D : TwinPhaseCompletionData F l r q q) (scalar : F.Kˣ)
    (period : ℕ) (period_pos : 0 < period)
    (hadamard : (Matrix.of fun i j => F.complexEmbedding (D.core i j / (scalar : F.K))).IsHadamard)
    (torsion : ∀ i j, (D.core i j / (scalar : F.K)) ^ period = 1) (tag : Fin 2)
    (Y : Matrix (Fin q) (Fin q) F.K) :
    (fieldPhi D scalar (D.period * period) tag Y).map F.complexEmbedding =
      phi (coreH D scalar tag) (Y.map F.complexEmbedding) := by
  have e : fieldPhi D scalar (D.period * period) tag Y =
      ((q : F.K) ^ 3)⁻¹ • fieldAnnulus D scalar (D.period * period) tag Yᵀ := rfl
  have hq : ((q : ℂ) ^ 3) ≠ 0 := pow_ne_zero _ (by exact_mod_cast (NeZero.ne q))
  rw [e]
  have hmap : (((q : F.K) ^ 3)⁻¹ • fieldAnnulus D scalar (D.period * period) tag Yᵀ).map
      F.complexEmbedding = ((q : ℂ) ^ 3)⁻¹ •
        (fieldAnnulus D scalar (D.period * period) tag Yᵀ).map F.complexEmbedding := by
    ext i j
    simp
  rw [hmap, fieldAnnulus_embed D scalar period period_pos hadamard torsion, smul_smul,
    inv_mul_cancel₀ hq, one_smul, Matrix.transpose_map, Matrix.transpose_transpose]

/-! ### The modes of the numbered samples -/

set_option backward.isDefEq.respectTransparency false in
/-- **The modes of the samples of an arbitrary chord.** There is a matrix `L` over the exact
field with `L = Π(X)` after the complex embedding, and a single finite extension of the field
that holds the modes of every positive numbered sample of the chord `A` together with the
weights that keep the modes of absolute value one; these weights recover `L`. -/
theorem exists_labelSampleModes (D : TwinPhaseCompletionData F l r q q) {tag : Fin 2}
    (A : Matrix Colour Colour F.K) (X : Matrix (Fin q) (Fin q) F.K)
    (pullback : ∀ a b : Dom tag, A a.val b.val = X (D.quotientClass a.val) (D.quotientClass b.val))
    (positive : 0 < q) (width : Fin 2 → ℕ) (positiveWidth : ∀ s, 0 < width s)
    (fibres : ∀ s a, Nat.card {i : Dom s // D.quotientClass i.val = a} = width s)
    (scalar : F.Kˣ) (period : ℕ) (period_pos : 0 < period)
    (hadamard : (Matrix.of fun i j => F.complexEmbedding (D.core i j / (scalar : F.K))).IsHadamard)
    (torsion : ∀ i j, (D.core i j / (scalar : F.K)) ^ period = 1) :
    ∃ (L : Matrix (Fin q) (Fin q) F.K) (E : ExactFieldPresentation) (toField : F.K →+* E.K)
        (k : ℕ) (freq keep : Fin k → E.K) (table : Fin k → Matrix (Fin q) (Fin q) E.K),
      (haveI : NeZero q := ⟨positive.ne'⟩
       L.map F.complexEmbedding =
        piMat (coreH_hadamard D scalar hadamard tag) (X.map F.complexEmbedding)) ∧
      (∀ z, E.intoQbar (toField z) = F.intoQbar z) ∧
      (∀ m, freq m = 0 → keep m = 0) ∧ Compatible freq keep ∧
      (∀ n (i j : Dom tag), (∑ m, freq m ^ n * table m (D.quotientClass i.val)
          (D.quotientClass j.val)) =
        toField (templateInteraction (paidDiamondSample (D.period * period) tag n)
          ![D.nativeTable, A] (extendedUnaries (Fin.elim0 : Fin 0 → Colour → F.K) Dom)
          i.val j.val)) ∧
      (∀ i j, (∑ m, keep m * table m i j) = toField (L i j)) := by
  have : NeZero q := ⟨positive.ne'⟩
  let φ := F.complexEmbedding
  let common := D.period * period
  let H := coreH D scalar tag
  have hH : H.IsHadamard := coreH_hadamard D scalar hadamard tag
  obtain ⟨L, hL⟩ := exists_field_piMat φ hH (fieldPhi D scalar common tag)
    (fieldPhi_embed D scalar period period_pos hadamard torsion tag) X
  obtain ⟨scale, physical⟩ := labelDiamondSample_value D A X pullback width positiveWidth fibres
    scalar period period_pos
  let Aq : Matrix (Fin q) (Fin q) Qbar := (scaledCore D scalar tag).map F.intoQbar
  have cross : Aq.map qbarComplexEmbedding = H := by
    ext i j
    rfl
  let v : Fin q × Fin q → Qbar := vecC (X.map F.intoQbar)
  obtain ⟨k, s, rho, tab, sRead, bounded, sampled, converges⟩ :=
    exists_alternatingModes Aq (cross.symm ▸ hH) v
  have pinchMap : (algebraicDoubleDiamondPinching Aq).map qbarComplexEmbedding =
      (doubleDiamondPinching H).map ((↑) : ℝ → ℂ) := by
    rw [algebraicDoubleDiamondPinching_map, cross]
    rfl
  -- the complex reading of the algebraic iterates
  have readIter (n : ℕ) (w : Fin q × Fin q → Qbar) (Z : Matrix (Fin q) (Fin q) ℂ)
      (hw : (qbarComplexEmbedding : Qbar → ℂ) ∘ w = vecC Z) (p : Fin q × Fin q) :
      qbarComplexEmbedding ((algebraicDoubleDiamondPinching Aq ^ n *ᵥ w) p) =
        (phi H)^[n] Z p.1 p.2 := by
    rw [RingHom.map_mulVec, Matrix.map_pow, pinchMap, hw, pow_mulVec_vecC]
    rfl
  have vRead (n : ℕ) : (qbarComplexEmbedding : Qbar → ℂ) ∘
      (if Even n then v else fun p => v p.swap) =
        vecC (parityTranspose n (X.map φ)) := by
    unfold parityTranspose
    by_cases h : Even n
    · rw [ite_eq_left h, ite_eq_left h]; rfl
    · rw [ite_eq_right h, ite_eq_right h]; rfl
  -- the field iterates read in `Q̄`
  have qbarIter (n : ℕ) (a b : Fin q) :
      F.intoQbar ((fieldAnnulus D scalar common tag)^[n] X a b) =
        ((q : Qbar) ^ 3) ^ n * (∑ m, s m ^ n • tab m) (a, b) := by
    rw [← sampled n]
    apply qbarComplexEmbedding.injective
    have e := congrFun (congrFun
      (fieldAnnulus_iterate_embed D scalar period period_pos hadamard torsion tag X n) a) b
    rw [Matrix.map_apply] at e
    change φ _ = _
    rw [e, map_mul, map_pow, map_pow, map_natCast, readIter n _ _ (vRead n) (a, b)]
    rfl
  -- the stationary weights read `L`
  have keepRead (p : Fin q × Fin q) : qbarComplexEmbedding
      ((∑ m, (if |rho m| = 1 then (1 : Qbar) else 0) • tab m) p) = φ (L p.1 p.2) := by
    have lim : Tendsto (fun n => fun p => qbarComplexEmbedding
        ((algebraicDoubleDiamondPinching Aq ^ n *ᵥ v) p)) atTop
          (𝓝 fun p => φ (L p.1 p.2)) := by
      have e : (fun n => fun p => qbarComplexEmbedding
          ((algebraicDoubleDiamondPinching Aq ^ n *ᵥ v) p)) =
            fun n => vecC ((phi H)^[n] (X.map φ)) := by
        funext n p
        exact readIter n v (X.map φ) rfl p
      rw [e]
      have hv : (fun p : Fin q × Fin q => φ (L p.1 p.2)) = vecC (piMat hH (X.map φ)) := by
        rw [← hL]; rfl
      rw [hv]
      have cont : Continuous (fun Z : Matrix (Fin q) (Fin q) ℂ => vecC Z) := by
        unfold vecC; fun_prop
      exact (cont.tendsto _).comp (piMat_tendsto hH (X.map φ))
    exact congrFun (tendsto_nhds_unique converges lim) p
  -- the extension
  let constants : Finset Qbar := Finset.univ.image s ∪
    Finset.univ.image (fun p : Fin k × Fin q × Fin q => tab p.1 (p.2.1, p.2.2))
  let E := F.extendFiniteQbarConstants constants
  let toField : F.K →+* E.K := (F.intoExtendedQbarField constants).toRingHom
  let liftS (m : Fin k) : E.K :=
    ⟨s m, F.constant_mem_extendedQbarField constants _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_univ m)))⟩
  let table (m : Fin k) (i j : Fin q) : E.K :=
    ⟨tab m (i, j), F.constant_mem_extendedQbarField constants _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem (fun p : Fin k × Fin q × Fin q => tab p.1 (p.2.1, p.2.2))
        (Finset.mem_univ (m, i, j))))⟩
  have liftBase (z : F.K) : E.intoQbar (toField z) = F.intoQbar z := rfl
  have liftSRead (m : Fin k) : E.intoQbar (liftS m) = s m := rfl
  have liftTable (m : Fin k) (i j : Fin q) : E.intoQbar (table m i j) = tab m (i, j) := rfl
  let _ : CharZero E.K := Algebra.charZero_of_charZero ℚ E.K
  let common' : E.K := toField (scale : F.K) * (q : E.K) ^ 3
  have live : common' ≠ 0 :=
    mul_ne_zero (map_ne_zero toField |>.mpr scale.ne_zero)
      (pow_ne_zero _ (Nat.cast_ne_zero.mpr positive.ne'))
  let freq (m : Fin k) := common' * liftS m
  let keep (m : Fin k) : E.K := if |rho m| = 1 then 1 else 0
  have compatibility := signedModes_compatible E.complexEmbedding liftS rho sRead bounded
    common' live
  refine ⟨L, E, toField, k, freq, keep, table, hL, liftBase, compatibility.1, compatibility.2,
    ?_, ?_⟩
  · intro n i j
    let a := D.quotientClass i.val
    let b := D.quotientClass j.val
    have aligned : (∑ m, freq m ^ n * table m a b) =
        toField (scale : F.K) ^ n * ∑ m, (((q : E.K) ^ 3) * liftS m) ^ n * table m a b := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun m _ => by simp only [freq, common', mul_assoc, mul_pow])
    change (∑ m, freq m ^ n * table m a b) = _
    rw [aligned, physical n i j]
    apply E.intoQbar.injective
    simp only [map_mul, map_pow, map_sum, map_natCast, liftBase, liftSRead, liftTable]
    rw [qbarIter n a b]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
  · intro i j
    apply E.intoQbar.injective
    simp only [keep, map_sum, map_mul, apply_ite, map_one, map_zero, liftTable, liftBase]
    apply qbarComplexEmbedding.injective
    have := keepRead (i, j)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    rw [this]
    rfl

/-! ### The sample program -/

private theorem map_placed_value' {b u : ℕ} {E : ExactFieldPresentation} (lift : F.K →+* E.K)
    (M : Fin b → Matrix Colour Colour F.K) (marks : Fin u → Colour → F.K)
    (g : MixedCode) (valid : g.Valid b (u+2)) :
    lift (totalEvaluation M (extendedUnaries marks Dom) (fun _ => 1) g) =
      totalEvaluation (fun i => (M i).map lift)
        (extendedUnaries (fun label c => lift (marks label c)) Dom) (fun _ => 1) g := by
  rw [totalEvaluation_valid _ _ _ _ valid, totalEvaluation_valid _ _ _ _ valid, map_evaluate lift,
    map_extendedUnaries]
  simp only [map_one]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem label_stationary_from_sample_program {b u : ℕ} (D : TwinPhaseCompletionData F l r q q)
    {tag : Fin 2} (Amb : Matrix Colour Colour F.K) (X : Matrix (Fin q) (Fin q) F.K)
    (pullback : ∀ a b : Dom tag, Amb a.val b.val = X (D.quotientClass a.val) (D.quotientClass b.val))
    (positive : 0 < q) (width : Fin 2 → ℕ) (positiveWidth : ∀ s, 0 < width s)
    (fibres : ∀ s a, Nat.card {i : Dom s // D.quotientClass i.val = a} = width s)
    (scalar : F.Kˣ) (period : ℕ) (period_pos : 0 < period)
    (hadamard : (Matrix.of fun i j => F.complexEmbedding (D.core i j / (scalar : F.K))).IsHadamard)
    (torsion : ∀ i j, (D.core i j / (scalar : F.K)) ^ period = 1)
    (A : Fin b → Matrix Colour Colour F.K) (B : Fin b → Fin 2 → Fin 2 → Prop)
    (marks : Fin u → Colour → F.K) (T : Fin u → Fin 2 → Prop)
    (transform : ℕ → MixedCode → MixedCode)
    (writer : FP PlanarHom.GraphInterpolationQueries.inputEncoding encoding (fun p => transform p.1 p.2))
    (targetGood : MixedCode → Prop) (sampleValue : MixedCode → F.K)
    (payment : StructuredFiniteQuery (SymPlGH.BitEncoding.restrict encoding.toFinEncoding targetGood)
      SymPlGH.GHStatement.publicInputBits.toFinEncoding (fieldBits F) (fieldBits F)
      (fun g : {g // targetGood g} => sampleValue g.val) (value D.originalPresentation.symmetricBlockPresentation))
    (admitted : ∀ g, EncodedGraph (appendOne B (fun s t => s = tag ∧ t = tag)) T g →
      ∀ n, 1 ≤ n → targetGood (transform n g))
    (reads : ∀ g, EncodedGraph (appendOne B (fun s t => s = tag ∧ t = tag)) T g →
      ∀ n, 1 ≤ n → sampleValue (transform n g) = totalEvaluation
        (appendOne A (templateInteraction (paidDiamondSample (D.period*period) tag n)
          ![D.nativeTable,Amb] (U F.K))) (extendedUnaries marks Dom) (fun _ => 1) g) :
    ∃ L : Matrix (Fin q) (Fin q) F.K,
      (haveI : NeZero q := ⟨positive.ne'⟩
       L.map F.complexEmbedding =
        piMat (coreH_hadamard D scalar hadamard tag) (X.map F.complexEmbedding)) ∧
      Nonempty (DomainProductQuery F.planarHomBasis
        (appendOne A (fun i j => L (D.quotientClass i) (D.quotientClass j)))
        marks (fun _ => 1) Dom
        (appendOne B (fun s t => s = tag ∧ t = tag)) T
        SymPlGH.GHStatement.publicInputBits.toFinEncoding (fieldBits F)
            (value D.originalPresentation.symmetricBlockPresentation)) := by
  obtain ⟨L,E,f,k,freq,keep,classesTables,hL,_,hzero,compatible,paid,stationary⟩ :=
    exists_labelSampleModes D Amb X pullback positive width positiveWidth fibres scalar period
      period_pos hadamard torsion
  let embed := f.toRatAlgHom
  let transport := Program.ofPolytime (fieldBits F) (fieldBits E) f
    (fp_fieldEmbedding F.planarHomBasis E.planarHomBasis embed)
  obtain ⟨ret,inverse,fpRet⟩ := exists_fp_leftInverse F.planarHomBasis E.planarHomBasis
    embed.toLinearMap embed.injective
  let back := Program.ofPolytime (fieldBits E) (fieldBits F) ret fpRet
  let targets (i j : Colour) := L (D.quotientClass i) (D.quotientClass j)
  let M : Fin (b+1) → Matrix Colour Colour E.K := fun k => (appendOne A targets k).map f
  let tables (m : Fin k) : Matrix Colour Colour E.K := fun i j =>
    classesTables m (D.quotientClass i) (D.quotientClass j)
  let sourcePolicy := appendOne B (fun s t => s = tag ∧ t = tag)
  let sourceGood := EncodedGraph sourcePolicy T
  let liftedMarks (label : Fin u) (c : Colour) := f (marks label c)
  let marked := extendedUnaries liftedMarks Dom
  let answer (g : MixedCode) := f (sampleValue g)
  have valid (g : MixedCode) (legal : sourceGood g) : g.Valid (b+1) (u+2) := (legal.planarValid _ _).1
  have sameOriginal (lifted : Matrix Colour Colour F.K) (w : Fin k → E.K)
      (read : ∀ x y : Dom tag, f (lifted x.val y.val) = ∑ m, w m * tables m x.val y.val)
      (g : MixedCode) (legal : sourceGood g) :
      f (totalEvaluation (appendOne A lifted) (extendedUnaries marks Dom) (fun _ => 1) g) =
        totalEvaluation (spectralLabels M (Fin.last b) tables w) marked (fun _ => 1) g := by
    rw [map_placed_value' f _ marks g (valid g legal)]
    apply totalEvaluation_congr_on_domains E.planarHomBasis _ _ liftedMarks
      (fun _ => 1) Dom sourcePolicy T ?_ g legal
    intro label s t atLabel i hi j hj
    revert atLabel
    refine Fin.lastCases ?_ ?_ label
    · intro atLabel
      have exactShore : s = tag ∧ t = tag := by simpa only [sourcePolicy,appendOne_aux] using atLabel
      have left : i ∈ Dom tag := exactShore.1 ▸ hi
      have right : j ∈ Dom tag := exactShore.2 ▸ hj
      rw [appendOne_aux,Matrix.map_apply,read ⟨i,left⟩ ⟨j,right⟩]
      simp only [spectralLabels,↓reduceIte,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    · intro label _
      have original : label.castSucc = label.castAdd 1 := Fin.ext rfl
      have different : label.castAdd 1 ≠ Fin.last b := by
        intro equality
        exact label.isLt.ne (congrArg (fun i : Fin (b+1) => i.val) equality)
      simp only [spectralLabels,ite_eq_right different,M,original,appendOne_old]
  have samples (g : MixedCode) (legal : sourceGood g) (n : ℕ) (pos : 1 ≤ n) :
      answer (transform n g) = g.evaluate (valid g legal) (spectralLabels M (Fin.last b) tables (fun i => freq i^n))
        marked (fun _ => 1) := by
    change f (sampleValue (transform n g)) = _
    rw [reads g legal n pos,← totalEvaluation_valid _ _ _ _ (valid g legal)]
    exact sameOriginal _ _ (fun x y => (paid n x y).symm) g legal
  let recover := certifiedSpectralSampleFiniteQuery E.planarHomBasis M marked (fun _ => 1) (Fin.last b) tables
    freq keep hzero compatible transform writer sourceGood targetGood answer valid admitted samples
  let query := ((payment.postprocessSource transport).comp recover).postprocessSource back
  refine ⟨L,hL,⟨query.changeSemantics ?_ rfl⟩⟩
  funext g
  change ret (totalEvaluation (spectralLabels M (Fin.last b) tables keep) marked (fun _ => 1) g.val) = _
  have valueRead := sameOriginal targets keep (fun x y => (stationary (D.quotientClass x.val)
    (D.quotientClass y.val)).symm) g.val g.property
  rw [← valueRead]
  have law (z : F.K) : ret (f z) = z := inverse z
  rw [law]


set_option backward.isDefEq.respectTransparency false in
/-- **The limit of the averaging map is insertable** (for every matrix). Let `X` be a table on
the quotient colours of the shore `tag` of the dephased data `D`, and let a paid language have
as its selected label a table `A` whose reading on the shore `tag` is `X`: `X` is a member of an
insertable list. Then there is a matrix `L` over the exact field with `L = Π(X)` after the
complex embedding (`Π` the limit of the averaging map of the Hadamard core), and the language
with the pullback of `L` appended, placed on the shore `tag`, is again paid. -/
theorem exists_piMat_insertable (D : TwinPhaseCompletionData F l r q q) {tag : Fin 2}
    {A : Matrix Colour Colour F.K} (paid : D.PaidNativeSchurBinary tag tag A)
    (X : Matrix (Fin q) (Fin q) F.K)
    (pullback : ∀ a b : Dom tag, A a.val b.val = X (D.quotientClass a.val) (D.quotientClass b.val))
    (positive : 0 < q) (width : Fin 2 → ℕ) (positiveWidth : ∀ s, 0 < width s)
    (fibres : ∀ s a, Nat.card {i : Dom s // D.quotientClass i.val = a} = width s)
    (scalar : F.Kˣ) (period : ℕ) (period_pos : 0 < period)
    (hadamard : (Matrix.of fun i j => F.complexEmbedding (D.core i j / (scalar : F.K))).IsHadamard)
    (torsion : ∀ i j, (D.core i j / (scalar : F.K)) ^ period = 1) :
    ∃ L : Matrix (Fin q) (Fin q) F.K,
      (haveI : NeZero q := ⟨positive.ne'⟩
       L.map F.complexEmbedding =
        piMat (coreH_hadamard D scalar hadamard tag) (X.map F.complexEmbedding)) ∧
      Nonempty (DomainProductQuery F.planarHomBasis
        (appendOne paid.tables (fun i j => L (D.quotientClass i) (D.quotientClass j)))
        (Fin.elim0 : Fin 0 → Colour → F.K) (fun _ => 1) Dom
        (appendOne paid.policy (fun s t => s = tag ∧ t = tag)) emptyPolicies
        SymPlGH.GHStatement.publicInputBits.toFinEncoding
        (numberFieldEncoding F.planarHomBasis).toFinEncoding
        (value D.originalPresentation.symmetricBlockPresentation)) := by
  let common := D.period * period
  have commonPositive : 0 < common := Nat.mul_pos D.period_pos period_pos
  let A2 : Fin 2 → Matrix Colour Colour F.K := ![D.nativeTable, A]
  let M : Fin (2 + paid.count) → Matrix Colour Colour F.K := Fin.addCases A2 paid.tables
  let B : Fin (2 + paid.count) → Fin 2 → Fin 2 → Prop :=
    Fin.addCases (PaidDiamondPolicy tag) paid.policy
  exact label_stationary_from_sample_program D A X pullback positive width positiveWidth fibres scalar
    period period_pos hadamard torsion paid.tables paid.policy (Fin.elim0 : Fin 0 → Colour → F.K)
    emptyPolicies (paidMarkedDiamondCompanionSample paid.count 0 common tag)
    (fp_paidMarkedDiamondCompanionSample paid.count 0 common commonPositive tag)
    (EncodedGraph B emptyPolicies)
    (fun g => totalEvaluation M (extendedUnaries (Fin.elim0 : Fin 0 → Colour → F.K) Dom)
      (fun _ => 1) g)
    (paid.markedDiamondCompanionBaseQuery Fin.elim0 emptyPolicies paid.access)
    (fun g legal n _ => paidMarkedDiamondCompanionSample_encoded paid.policy emptyPolicies common
      commonPositive tag n g legal)
    (fun g legal n _ => by
      rw [paidMarkedDiamondCompanionSample_value paid.policy emptyPolicies common commonPositive
        tag n g legal A2 paid.tables Fin.elim0 Dom, paidMarkedDiamondSample_value_eq])

end SymPlGH.Paper.Averaging
