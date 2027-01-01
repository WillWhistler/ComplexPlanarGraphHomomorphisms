module

public import SymPlGH.Paper.Section15PrintedFamilyPositivity
public import SymPlGH.Paper.Section15PrintedFamilyPartialTrace
public import SymPlGH.Paper.Section15PiecesPrintedFamily
public import SymPlGH.Paper.Section15BundlesPaidCharts
public import SymPlGH.Paper.Section15CutsLongerListCarrier

/-!
# The principle (PF) at the lift of `𝖠₀` at the family of (5c)

The lift `𝖠₀^♮` of `𝖠₀ = 𝔄 ⊗ 𝔄` is the bundle of `𝖠₀` with the numbering `𝒩` of the family adjoined, on the
coordinates `𝒩 ⊗ 𝖠₀`. A map `T` of the lift to itself is realisable when it is zero or `(ι ⊗ 1) T (ι ⊗ 1)^*` is the
restriction `(p ⊗ 1) F` of a map `F` realisable at the frame word of the family beside the normalized chart of the
bundle, commuting with `p ⊗ 1` and with the two actions of the list algebra (Lemma 13.restriction). These maps are
closed under composition and scalar multiples, and a positive semidefinite one is a nonnegative multiple of an
orthogonal projection (Lemma 13.1 at finite type): the powers of `F` are members at an isometric chart, so they lie on
finitely many rays, and so do the powers of `T`, the compression of `F` by the isometry `ι ⊗ 1`.

* `finitePowerRays_compress_iso`: finite power rays pass to a compression by an isometry whose range projection
  commutes with the operator;
* `IsometryRealisable`: the maps whose extension by an isometry is realisable at a chart, up to a nonzero multiple;
  `isometryRealisable_realisableEndos`: they are closed under composition and scalar multiples and satisfy (PF);
* `restrictionRealisable_principle`: (PF) for the restriction of a realisable map commuting with the restriction;
* `bundleWC`: a bundle at its normalized chart, as a wire; `liftWC`: the frame word of the family beside the bundle
  of `𝖠₀`; `liftNumIso`: the isometry `ι ⊗ 1` of `𝒩 ⊗ 𝖠₀` into it;
* `printedFamilyLiftRealisable`: the realisable maps of the lift `𝖠₀^♮` at the family of (5c);
* `printedFamily_liftRealisableEndos`: they are closed under composition and scalar multiples, with (PF).

Paper: Section 15, (PF); Lemma 13.1; Lemmas 15.67, 15.71, 15.72 (Step 8).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Codes
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

/-! ### (PF) through an isometry, at any chart -/

section Generic

variable {X K : Type} [Fintype X] [DecidableEq X] [Fintype K] [DecidableEq K]

/-- **Finite power rays pass to a compression** by an isometry whose range projection commutes with the operator. -/
theorem finitePowerRays_compress_iso {H : Matrix X X ℂ} (hH : FinitePowerRays H) (V : Matrix X K ℂ)
    (iso : Vᴴ * V = 1) (comm : H * (V * Vᴴ) = V * Vᴴ * H) : FinitePowerRays (Vᴴ * H * V) := by
  have hc : ∀ j : ℕ, H ^ j * (V * Vᴴ) = V * Vᴴ * H ^ j := by
    intro j
    induction j with
    | zero => simp
    | succ j ihj => rw [pow_succ, Matrix.mul_assoc, comm, ← Matrix.mul_assoc, ihj, Matrix.mul_assoc]
  have pw : ∀ n : ℕ, (Vᴴ * H * V) ^ (n + 1) = Vᴴ * H ^ (n + 1) * V := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ih, pow_succ]
      calc Vᴴ * H ^ (n + 1) * V * (Vᴴ * H * V)
          = Vᴴ * (H ^ (n + 1) * (V * Vᴴ)) * H * V := by simp only [Matrix.mul_assoc]
        _ = Vᴴ * (V * Vᴴ * H ^ (n + 1)) * H * V := by rw [hc]
        _ = (Vᴴ * V) * Vᴴ * (H ^ (n + 1) * H) * V := by simp only [Matrix.mul_assoc]
        _ = Vᴴ * (H ^ (n + 1) * H) * V := by rw [iso, Matrix.one_mul]
  let Ψ : Matrix X X ℂ →ₗ[ℂ] Matrix K K ℂ :=
    { toFun := fun Y => Vᴴ * Y * V
      map_add' := fun A B => by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c A => by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl }
  unfold FinitePowerRays at *
  refine (hH.image (fun S => S.map Ψ)).subset ?_
  rintro _ ⟨n, rfl⟩
  refine ⟨projectiveRay ℂ (H ^ (n + 1)), ⟨n, rfl⟩, ?_⟩
  dsimp only
  rw [pw]
  simp only [projectiveRay]
  rw [Submodule.map_span, Set.image_singleton]
  rfl

variable {l r : ℕ} {Pr : Presentation l r} {Rp : ResiduePalette Pr}

/-- **A map realisable through an isometry**: zero, or a map `T` whose extension `ι T ι^*` by the isometry `ι` is,
up to a nonzero multiple, realisable at the chart `W`. -/
def IsometryRealisable (W : WordChart Rp X) (ι : Matrix X K ℂ) (T : Matrix K K ℂ) : Prop :=
  T = 0 ∨ ∃ c : ℂ, c ≠ 0 ∧ W.Realisable W (c • (ι * T * ιᴴ))

/-- **(PF) through an isometry** (Lemma 13.1): at finite type at the boundary of the chart, a positive semidefinite
map realisable through an isometry is a nonnegative multiple of an orthogonal projection. -/
theorem isometryRealisable_principle (W : WordChart Rp X)
    (finite : (ResidueBoundaryGadget.rays Rp (operatorContour W.side W.side)).Finite) {ι : Matrix X K ℂ}
    (hι : ιᴴ * ι = 1) {T : Matrix K K ℂ} (hT : IsometryRealisable W ι T) (psd : T.PosSemidef) :
    ∃ (l : ℝ) (E : Matrix K K ℂ), 0 ≤ l ∧ E * E = E ∧ Eᴴ = E ∧ T = (l : ℂ) • E := by
  rcases hT with h0 | ⟨c, hc, hX⟩
  · exact ⟨0, 0, le_rfl, by simp, by simp, by simp [h0]⟩
  have h1 := finitePowerRays_of_mem_bank Rp W.iso finite hX
  have h2 := SymPlGH.Evaluation.Odd.finitePowerRays_smul c⁻¹ h1
  rw [smul_smul, inv_mul_cancel₀ hc, one_smul] at h2
  have comm : ι * T * ιᴴ * (ι * ιᴴ) = ι * ιᴴ * (ι * T * ιᴴ) := by
    calc ι * T * ιᴴ * (ι * ιᴴ) = ι * T * (ιᴴ * ι) * ιᴴ := by simp only [Matrix.mul_assoc]
      _ = ι * (ιᴴ * ι) * T * ιᴴ := by rw [hι, Matrix.mul_one, Matrix.mul_one]
      _ = ι * ιᴴ * (ι * T * ιᴴ) := by simp only [Matrix.mul_assoc]
  have h3 := finitePowerRays_compress_iso h2 ι hι comm
  have e : ιᴴ * (ι * T * ιᴴ) * ι = T := by
    calc ιᴴ * (ι * T * ιᴴ) * ι = (ιᴴ * ι) * T * (ιᴴ * ι) := by simp only [Matrix.mul_assoc]
      _ = T := by rw [hι, Matrix.one_mul, Matrix.mul_one]
  rw [e] at h3
  rcases powers_rule psd h3 with h0 | ⟨l, hl, E, hE, hTE⟩
  · exact ⟨0, 0, le_rfl, by simp, by simp, by simp [h0]⟩
  · exact ⟨l, E, hl.le, hE.idempotent, hE.hermitian, hTE⟩

/-- **The maps realisable through an isometry** are closed under composition and scalar multiples, and satisfy (PF)
at finite type at the boundary of the chart. -/
theorem isometryRealisable_realisableEndos (W : WordChart Rp X)
    (finite : (ResidueBoundaryGadget.rays Rp (operatorContour W.side W.side)).Finite) {ι : Matrix X K ℂ}
    (hι : ιᴴ * ι = 1) : NumberingAlgebra.RealisableEndos (X := K) (IsometryRealisable W ι) where
  mul A B hA hB := by
    rcases hA with hA0 | ⟨c, hc, hX⟩
    · left; rw [hA0, Matrix.zero_mul]
    rcases hB with hB0 | ⟨c', hc', hY⟩
    · left; rw [hB0, Matrix.mul_zero]
    right
    refine ⟨c * c', mul_ne_zero hc hc', ?_⟩
    have h := WordChart.Realisable.comp hY hX
    convert h using 1
    have e : ι * (A * B) * ιᴴ = ι * A * ιᴴ * (ι * B * ιᴴ) := by
      have e1 : ι * A * ιᴴ * (ι * B * ιᴴ) = ι * A * (ιᴴ * ι) * B * ιᴴ := by
        simp only [Matrix.mul_assoc]
      rw [e1, hι, Matrix.mul_one, Matrix.mul_assoc ι A B]
    rw [e]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm]
  smul c A hA := by
    by_cases hc0 : c = 0
    · left; rw [hc0, zero_smul]
    rcases hA with hA0 | ⟨c', hc', hX⟩
    · left; rw [hA0, smul_zero]
    right
    refine ⟨c' * c⁻¹, mul_ne_zero hc' (inv_ne_zero hc0), ?_⟩
    convert hX using 1
    rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_assoc, inv_mul_cancel₀ hc0, mul_one]
  principle T hT psd := isometryRealisable_principle W finite hι hT psd

/-- **(PF) through a restriction** (Lemma 13.1; Lemma 13.restriction): at finite type at the boundary of the chart,
if `ι T ι^*` is the restriction `p F` of a map `F` commuting with `p = ι ι^*`, with a nonzero multiple of `F`
realisable at the chart, then a positive semidefinite `T` is a nonnegative multiple of an orthogonal projection. -/
theorem restrictionRealisable_principle (W : WordChart Rp X)
    (finite : (ResidueBoundaryGadget.rays Rp (operatorContour W.side W.side)).Finite) {ι : Matrix X K ℂ}
    (hι : ιᴴ * ι = 1) {T : Matrix K K ℂ} {F : Matrix X X ℂ} (hFc : F * (ι * ιᴴ) = ι * ιᴴ * F)
    (hF : ι * ιᴴ * F = ι * T * ιᴴ) {c : ℂ} (hc : c ≠ 0) (hX : W.Realisable W (c • F)) (psd : T.PosSemidef) :
    ∃ (l : ℝ) (E : Matrix K K ℂ), 0 ≤ l ∧ E * E = E ∧ Eᴴ = E ∧ T = (l : ℂ) • E := by
  have h1 := finitePowerRays_of_mem_bank Rp W.iso finite hX
  have h2 := SymPlGH.Evaluation.Odd.finitePowerRays_smul c⁻¹ h1
  rw [smul_smul, inv_mul_cancel₀ hc, one_smul] at h2
  have h3 := finitePowerRays_compress_iso h2 ι hι hFc
  have e : ιᴴ * F * ι = T := by
    calc ιᴴ * F * ι = ιᴴ * (ι * ιᴴ * F) * ι := by
          rw [← Matrix.mul_assoc ιᴴ (ι * ιᴴ), ← Matrix.mul_assoc ιᴴ ι, hι, Matrix.one_mul]
      _ = (ιᴴ * ι) * T * (ιᴴ * ι) := by rw [hF]; simp only [Matrix.mul_assoc]
      _ = T := by rw [hι, Matrix.one_mul, Matrix.mul_one]
  rw [e] at h3
  rcases powers_rule psd h3 with h0 | ⟨l, hl, E, hE, hTE⟩
  · exact ⟨0, 0, le_rfl, by simp, by simp, by simp [h0]⟩
  · exact ⟨l, E, hl.le, hE.idempotent, hE.hermitian, hTE⟩

end Generic

/-! ### The bundles at their normalized charts, as wires -/

section Bundle

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  {xfer : FineToLocal D period M.X hl hr}
  {roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n}
  {conj : D.presentation.field.K →+* D.presentation.field.K}
  {keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a)}
  {positive : 0 < q} {d : FineCodeData M.X S.charts.right S.charts.left}
  {pc : (shoreFamily M).Tup bundleSort → ℂ} {hpc : IsPlace M bundleSort pc}
  (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
    (d := d) hpc)

/-- **A bundle at its normalized chart, as a wire** (Lemma 15.67): the ambient string of its realisation, with the
chart `bundleChartA`. -/
def bundleWC : WordChart (FramedCyclicPresentation.localPalette D period) B.L where
  k := len (bundleAmb M (wordLen B.X.word))
  side := shores (bundleAmb M (wordLen B.X.word))
  current := currents (bundleAmb M (wordLen B.X.word))
  chart := bundleChartA M B
  iso := bundleChartA_iso M B

/-- The identity of a bundle is realisable at its normalized chart. -/
theorem bundleWC_wire : (bundleWC M B).Realisable (bundleWC M B) 1 :=
  bundleChartA_wire M B

end Bundle

/-! ### At the family of (5c) -/

section Printed

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  (lxfer : LocalToFine D period M.X hl hr)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc) (hper : 2 < period)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "A0" => zeroAlgPairBundle M xfer roots conj keep positive d hpc

/-- **The chart of the lift `𝖠₀^♮`**: the frame word of the family beside the bundle of `𝖠₀ = 𝔄 ⊗ 𝔄` at its
normalized chart. -/
def liftWC (Cs : (Fp).Coords) :
    WordChart (FramedCyclicPresentation.localPalette D period) (Cs.frameCode.H × (A0).L) :=
  (frameWC M xfer roots conj keep positive d lxfer hpc hper Cs).tensor (bundleWC M (A0))

/-- The identity of the chart of the lift is realisable. -/
theorem liftWC_wire (Cs : (Fp).Coords) :
    (liftWC M xfer roots conj keep positive d lxfer hpc hper Cs).Realisable
      (liftWC M xfer roots conj keep positive d lxfer hpc hper Cs) 1 := by
  have h := (frameWC_wire M xfer roots conj keep positive d lxfer hpc hper Cs).tensor (bundleWC_wire M (A0))
  rw [Matrix.one_kronecker_one] at h
  exact h

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

/-- **The isometry `ι ⊗ 1` of `𝒩 ⊗ 𝖠₀` into the frame word beside the bundle of `𝖠₀`.** -/
def liftNumIso : Matrix (Cs.frameCode.H × (A0).L) (Fin k × (A0).L) ℂ :=
  R.ι ⊗ₖ (1 : Matrix (A0).L (A0).L ℂ)

theorem liftNumIso_iso :
    (liftNumIso M xfer roots conj keep positive d lxfer hpc R)ᴴ * liftNumIso M xfer roots conj keep positive d lxfer hpc R =
      1 := by
  unfold liftNumIso
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, R.iso, Matrix.conjTranspose_one, Matrix.one_mul,
    Matrix.one_kronecker_one]

/-- **The realisable maps of the lift `𝖠₀^♮` at the family of (5c)** (Lemma 15.72, Step 8; Lemma 13.restriction):
zero, or a realisable map of the lift: `(ι ⊗ 1) T (ι ⊗ 1)^*` is the restriction of a map realisable at the frame word
of the family beside the bundle of `𝖠₀`, commuting with the restriction and with the two actions of the list
algebra. -/
def printedFamilyLiftRealisable (T : Matrix (Fin k × (A0).L) (Fin k × (A0).L) ℂ) : Prop :=
  T = 0 ∨ LiftNumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R
    (bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) (A0))
    (bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) (A0)) (bundleWC M (A0))
    (bundleWC M (A0)) T

/-- **(PF) at the lift `𝖠₀^♮` at the family of (5c)**: a positive semidefinite realisable map of the lift to itself
is a nonnegative multiple of an orthogonal projection (Lemma 13.1, at the finite type of the local palette). -/
theorem printedFamily_liftRealisableEndos_principle (T : Matrix (Fin k × (A0).L) (Fin k × (A0).L) ℂ)
    (hT : printedFamilyLiftRealisable M xfer roots conj keep positive d lxfer hpc hper R T) (psd : T.PosSemidef) :
    ∃ (l : ℝ) (E : Matrix (Fin k × (A0).L) (Fin k × (A0).L) ℂ), 0 ≤ l ∧ E * E = E ∧ Eᴴ = E ∧ T = (l : ℂ) • E := by
  rcases hT with h0 | ⟨F, hFc, hF, ⟨c, hc, hX⟩, -, -⟩
  · exact ⟨0, 0, le_rfl, by simp, by simp, by simp [h0]⟩
  have hp : liftNumIso M xfer roots conj keep positive d lxfer hpc R *
      (liftNumIso M xfer roots conj keep positive d lxfer hpc R)ᴴ = (R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix (A0).L (A0).L ℂ) :=
    kronOne_proj R.ι _
  exact restrictionRealisable_principle _ (C.finite_markedRays_of_rawType finite _)
    (liftNumIso_iso M xfer roots conj keep positive d lxfer hpc R) (by rw [hp]; exact hFc) (by rw [hp]; exact hF)
    hc hX psd

/-- **The realisable maps of the lift `𝖠₀^♮` at the family of (5c)** (Lemma 15.72, Step 8): closed under composition
and scalar multiples, with (PF). -/
theorem printedFamily_liftRealisableEndos :
    NumberingAlgebra.RealisableEndos (X := Fin k × (A0).L)
      (printedFamilyLiftRealisable M xfer roots conj keep positive d lxfer hpc hper R) where
  mul A B hA hB := by
    rcases hA with hA0 | hA
    · left; rw [hA0, Matrix.zero_mul]
    rcases hB with hB0 | hB
    · left; rw [hB0, Matrix.mul_zero]
    exact Or.inr (liftNumberingRealisable_mul M xfer roots conj keep positive d lxfer hpc hper R hA hB)
  smul c A hA := by
    by_cases hc0 : c = 0
    · left; rw [hc0, zero_smul]
    rcases hA with hA0 | hA
    · left; rw [hA0, smul_zero]
    exact Or.inr (liftNumberingRealisable_smul M xfer roots conj keep positive d lxfer hpc hper R hA hc0)
  principle := printedFamily_liftRealisableEndos_principle M xfer roots conj keep positive d lxfer hpc hper R

end Printed

end SymPlGH.Paper.Section15Steps
