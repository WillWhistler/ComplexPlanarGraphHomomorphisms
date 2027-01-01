module

public import SymPlGH.Paper.Section15StepsBundlesLemma
public import SymPlGH.Paper.Section15StepsBundlesUnitPass
public import SymPlGH.Paper.Section15StepsBundlesUnitObjectAlgebra
public import SymPlGH.Paper.Section15GradeZeroEmbedding

/-!
# Section 15.11, Lemma 15.58 ((11c) Products): the bundle of the unit object, and the unit through the passages

The unit object of `𝔉₀` is the object of grade zero of the empty string (`unitRange`); its bundle (`unitBundle`) is
`𝒪` read on the range of an isometry. Its realisation `ρ` (into `𝒪`, the string `T` of the object being empty) carries
the lift `u_∅ : 𝒪 → X̲_∅` of its unit vector to a positive multiple of `ν⁻¹ ρ ρ^*` (Lemma 15.46, (15.realunit) with no
realised units), so `u_∅` is a positive multiple of `ρ^*`: it is a map of carriers of the codes
(`unitLift_hom`), and the coarse numbers pass it, `τ (1 ⊗ u_∅) = (u_∅ ⊗ 1) c_{𝒪,𝒪}` (`unitLift_tau`). The unit
`e = u_∅(𝟙)` then passes the coarse numbers (the constant vector of the tuples is passed literally), the strings of legs
((L2)) and so every bundle (`unitBundle_cross_unit`). For a map `u` of `𝔉₀` from the unit object to an object `X` with
its lift `f̲`, the naturality of the passages for the lifted maps (Lemma 15.57) carries this to `u̲ = f̲(e)`:

  `R̲_{X,T} (a(α) ⊗ t) = (1 ⊗ a)(c_T (α ⊗ t))`,   `R̲_{X,Z} (u̲ ⊗ y) = y ⊗ u̲`,   `a = f̲ u_∅`

(`bundleUnit_passes`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Paper.Section15 (tupCarrier)
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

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
  {pc : (shoreFamily M).Tup bundleSort → ℂ}

/-- **The unit object of `𝔉₀`**: the object of grade zero of the empty string. -/
def unitRange (hpc : IsPlace M bundleSort pc) : BundleObject xfer roots conj keep positive d hpc where
  word := []
  Xo := stringWire d []
  incl := 1
  iso := by rw [conjTranspose_one, Matrix.one_mul]
  part := GradeZeroString.ofActual d [] (gradeZeroProj_actual d [])
  admitted := Or.inl (by
    show (1 : Matrix (stringWire d []) (stringWire d []) ℂ) * (1 : Matrix (stringWire d []) (stringWire d []) ℂ)ᴴ =
      gradeZeroProj d []
    rw [gradeZeroProj_nil, conjTranspose_one, Matrix.one_mul]
    rfl)

theorem unitRange_isometry_exists (hpc : IsPlace M bundleSort pc) :
    ∃ (m : ℕ) (i : Matrix ((unitRange M xfer roots conj keep positive d hpc).Xo ×
        (((shoreFamily M).Tup bundleSort × strType q [false]) × ((shoreFamily M).Tup bundleSort × strType q [true])))
        (Fin m) ℂ),
      iᴴ * i = 1 ∧ i * iᴴ = hostPiFull pc ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹)
        ((unitRange M xfer roots conj keep positive d hpc).pass []) := by
  have H := longerHostHyps M xfer roots conj keep positive d bundleSort hpc (unitRange M xfer roots conj keep positive d hpc)
  obtain ⟨m, V, h1, h2, -⟩ := Algebra.Super.exists_isometryK Algebra.Super.GoodField.top (hostPiFull_idem H)
    (hostPiFull_herm H) (fun _ _ => Subfield.mem_top _)
  exact ⟨m, V, h1, h2⟩

/-- **The bundle of the unit object.** -/
def unitBundle (hpc : IsPlace M bundleSort pc) :
    BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive) (d := d)
      hpc where
  X := unitRange M xfer roots conj keep positive d hpc
  hk := GradeZeroRange.longer_keepsAll M xfer roots conj keep positive d bundleSort bundleSort hpc
    (unitRange M xfer roots conj keep positive d hpc)
  L := Fin (unitRange_isometry_exists M xfer roots conj keep positive d hpc).choose
  i := (unitRange_isometry_exists M xfer roots conj keep positive d hpc).choose_spec.choose
  hi := (unitRange_isometry_exists M xfer roots conj keep positive d hpc).choose_spec.choose_spec.1
  hii := (unitRange_isometry_exists M xfer roots conj keep positive d hpc).choose_spec.choose_spec.2

/-- A map carried by a realisation to a multiple of its range projection applied to `U` is a multiple of `ρ^* U`. -/
theorem eq_smul_adj_of_realised {L S G' : Type} [Fintype L] [DecidableEq L] [Fintype S] [Fintype G']
    (ρ : Matrix S L ℂ) (u : Matrix L G' ℂ) (U : Matrix S G' ℂ) {ν c : ℂ} (hν : ν ≠ 0) (hg : ρᴴ * ρ = ν • 1)
    (e : ρ * u = c • ((ν⁻¹ • (ρ * ρᴴ)) * U)) : u = (c * ν⁻¹) • (ρᴴ * U) := by
  have h1 : ν • u = c • (ρᴴ * U) := by
    calc ν • u = ρᴴ * ρ * u := by rw [hg, Matrix.smul_mul, Matrix.one_mul]
      _ = ρᴴ * (ρ * u) := Matrix.mul_assoc _ _ _
      _ = ρᴴ * (c • ((ν⁻¹ • (ρ * ρᴴ)) * U)) := by rw [e]
      _ = c • (ν⁻¹ • ((ρᴴ * ρ) * ρᴴ * U)) := by simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = c • (ρᴴ * U) := by
        rw [hg, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, smul_smul, smul_smul, mul_assoc,
          inv_mul_cancel₀ hν, mul_one]
  calc u = ν⁻¹ • (ν • u) := by rw [smul_smul, inv_mul_cancel₀ hν, one_smul]
    _ = (c * ν⁻¹) • (ρᴴ * U) := by rw [h1, smul_smul, mul_comm]

/-- A realisation followed by a unitary has the same scaled Gram matrix. -/
theorem unitary_mul_gram {S S' L : Type} [Fintype S] [DecidableEq S] [Fintype S'] [DecidableEq S'] [Fintype L]
    [DecidableEq L] (Pm : Matrix S' S ℂ) (b : Matrix S L ℂ) {ν : ℂ} (hP : Pmᴴ * Pm = 1) (hb : bᴴ * b = ν • 1) :
    (Pm * b)ᴴ * (Pm * b) = ν • 1 := by
  rw [conjTranspose_mul, show bᴴ * Pmᴴ * (Pm * b) = bᴴ * (Pmᴴ * Pm) * b by simp only [Matrix.mul_assoc], hP,
    Matrix.mul_one, hb]

/-- A lifted map carries a passage beside a map: from `p₁ (f ⊗ 1) = (1 ⊗ f) p₀` and `p₀ (u ⊗ 1) = (1 ⊗ u) c`,
`p₁ (f u ⊗ 1) = (1 ⊗ f u) c`. -/
theorem lifted_pass_comp {X₀ X₁ T G : Type} [Fintype X₀] [DecidableEq X₀] [Fintype X₁] [DecidableEq X₁] [Fintype T]
    [DecidableEq T] [Fintype G] [DecidableEq G] (p₀ : Matrix (T × X₀) (X₀ × T) ℂ) (p₁ : Matrix (T × X₁) (X₁ × T) ℂ)
    (f : Matrix X₁ X₀ ℂ) (u : Matrix X₀ G ℂ) (c : Matrix (T × G) (G × T) ℂ)
    (h₁ : p₁ * (f ⊗ₖ (1 : Matrix T T ℂ)) = ((1 : Matrix T T ℂ) ⊗ₖ f) * p₀)
    (h₀ : p₀ * (u ⊗ₖ (1 : Matrix T T ℂ)) = ((1 : Matrix T T ℂ) ⊗ₖ u) * c) :
    p₁ * ((f * u) ⊗ₖ (1 : Matrix T T ℂ)) = ((1 : Matrix T T ℂ) ⊗ₖ (f * u)) * c := by
  calc p₁ * ((f * u) ⊗ₖ (1 : Matrix T T ℂ)) = p₁ * (f ⊗ₖ (1 : Matrix T T ℂ)) * (u ⊗ₖ (1 : Matrix T T ℂ)) := by
        rw [Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul]
    _ = ((1 : Matrix T T ℂ) ⊗ₖ f) * (p₀ * (u ⊗ₖ (1 : Matrix T T ℂ))) := by rw [h₁, Matrix.mul_assoc]
    _ = _ := by rw [h₀, ← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul]

/-- A lifted map carries a passed vector: from `C₁ (f ⊗ 1) = (1 ⊗ f) C₀` and `C₀ (e ⊗ y) = y ⊗ e`,
`C₁ (f e ⊗ y) = y ⊗ f e`. -/
theorem lifted_vec_pass {X₀ X₁ Z : Type} [Fintype X₀] [DecidableEq X₀] [Fintype X₁] [DecidableEq X₁] [Fintype Z]
    [DecidableEq Z] (C₀ : Matrix (Z × X₀) (X₀ × Z) ℂ) (C₁ : Matrix (Z × X₁) (X₁ × Z) ℂ) (f : Matrix X₁ X₀ ℂ)
    (e : X₀ → ℂ) (h₁ : C₁ * (f ⊗ₖ (1 : Matrix Z Z ℂ)) = ((1 : Matrix Z Z ℂ) ⊗ₖ f) * C₀)
    (h₀ : ∀ y : Z → ℂ, C₀ *ᵥ (fun q => e q.1 * y q.2) = fun q => y q.1 * e q.2) (y : Z → ℂ) :
    C₁ *ᵥ (fun q => (f *ᵥ e) q.1 * y q.2) = fun q => y q.1 * (f *ᵥ e) q.2 := by
  have e1 : (fun q : X₁ × Z => (f *ᵥ e) q.1 * y q.2) = (f ⊗ₖ (1 : Matrix Z Z ℂ)) *ᵥ fun q => e q.1 * y q.2 := by
    rw [kron_mulVec_prod, Matrix.one_mulVec]
  rw [e1, Matrix.mulVec_mulVec, h₁, ← Matrix.mulVec_mulVec, h₀, kron_mulVec_prod, Matrix.one_mulVec]

/-- A vector passed by a passage through a map of carriers: from `τ (1 ⊗ u) = (u ⊗ 1) c` and `c (o ⊗ 𝟙) = 𝟙 ⊗ o`,
`τ (o ⊗ u(𝟙)) = u(𝟙) ⊗ o`. -/
theorem tau_unit_of_hom {L G' : Type} [Fintype L] [DecidableEq L] [Fintype G'] [DecidableEq G']
    (τ : Matrix (L × G') (G' × L) ℂ) (u : Matrix L G' ℂ) (c : Matrix (G' × G') (G' × G') ℂ)
    (h : τ * ((1 : Matrix G' G' ℂ) ⊗ₖ u) = (u ⊗ₖ (1 : Matrix G' G' ℂ)) * c)
    (hc : ∀ o : G' → ℂ, c *ᵥ (fun p => o p.1 * 1) = fun p => 1 * o p.2) (o : G' → ℂ) :
    τ *ᵥ (fun q => o q.1 * (u *ᵥ fun _ => 1) q.2) = fun q => (u *ᵥ fun _ => 1) q.1 * o q.2 := by
  have e1 : (fun q : G' × L => o q.1 * (u *ᵥ fun _ => 1) q.2) =
      ((1 : Matrix G' G' ℂ) ⊗ₖ u) *ᵥ fun q => o q.1 * 1 := by
    have k := kron_mulVec_prod (1 : Matrix G' G' ℂ) u o (fun _ => (1 : ℂ))
    rw [Matrix.one_mulVec] at k
    exact k.symm
  have e2 : ((u ⊗ₖ (1 : Matrix G' G' ℂ)) *ᵥ fun p : G' × G' => 1 * o p.2) =
      fun q => (u *ᵥ fun _ => 1) q.1 * o q.2 := by
    have k := kron_mulVec_prod u (1 : Matrix G' G' ℂ) (fun _ => (1 : ℂ)) o
    rw [Matrix.one_mulVec] at k
    exact k
  rw [e1, Matrix.mulVec_mulVec, h, ← Matrix.mulVec_mulVec, hc, e2]

theorem rightUnitorMat_adj (Y : Type) [DecidableEq Y] :
    (CodeFamily.Carrier.rightUnitorMat Y)ᴴ = Matrix.of fun (a : Y × Unit) (y : Y) => if a.1 = y then (1 : ℂ) else 0 := by
  ext ⟨a, u⟩ y
  simp only [Matrix.conjTranspose_apply, CodeFamily.Carrier.rightUnitorMat, Matrix.of_apply]
  split_ifs <;> simp

theorem unitBundle_liftedUnit_exists (hpc : IsPlace M bundleSort pc) :
    ∃ u : Matrix (unitBundle M xfer roots conj keep positive d hpc).L ((shoreFamily M).Tup bundleSort) ℂ,
      IsLiftedVector (unitBundle M xfer roots conj keep positive d hpc).base
        ((unitBundle M xfer roots conj keep positive d hpc).X.inclᴴ *ᵥ fun _ => 1) u := by
  have hR := Corner.stringPass_capConcat M (transfer_finitePowerRays M xfer roots conj keep positive 0 0)
  have hC := Corner.colCut_capConcat_place M xfer roots conj keep positive
  exact liftedObject_unit_exists xfer conj keep hpc
    (Corner.finePasses39_bothSides M xfer roots conj keep positive d hR hC bundleSort hpc)
    (unitBundle M xfer roots conj keep positive d hpc).base

/-- **The lift `u_∅ : 𝒪 → X̲_∅` of the unit vector of the unit object.** -/
abbrev unitBundleLift (hpc : IsPlace M bundleSort pc) :
    Matrix (unitBundle M xfer roots conj keep positive d hpc).L ((shoreFamily M).Tup bundleSort) ℂ :=
  (unitBundle_liftedUnit_exists M xfer roots conj keep positive d hpc).choose

/-- **The lift of the unit vector of the unit object is a multiple of the adjoint of its realisation**:
`u_∅ = κ ρ^*` (on `𝒪 ⊗ T = 𝒪`, the string of the object being empty). -/
theorem unitLift_eq (hpc : IsPlace M bundleSort pc) (lxfer : LocalToFine D period M.X hl hr) :
    ∃ κ : ℂ, unitBundleLift M xfer roots conj keep positive d hpc =
      κ • ((bundleReal M xfer roots conj keep positive d hpc (unitBundle M xfer roots conj keep positive d hpc).X
          (unitBundle M xfer roots conj keep positive d hpc).i (unitBundle M xfer roots conj keep positive d hpc).hi
          (unitBundle M xfer roots conj keep positive d hpc).hii)ᴴ *
        realUnitPow M bundleSort pc (wordLen (unitBundle M xfer roots conj keep positive d hpc).X.word)) := by
  set B0 := unitBundle M xfer roots conj keep positive d hpc with hB0
  have hU := ((bundles_lemma M xfer roots conj keep positive d hpc lxfer).1 B0).1.1
  obtain ⟨hreal, hunit⟩ := hU
  obtain ⟨c, -, e⟩ := hunit _ (unitBundle_liftedUnit_exists M xfer roots conj keep positive d hpc).choose_spec
  set b := bundleReal M xfer roots conj keep positive d hpc B0.X B0.i B0.hi B0.hii with hb
  set ν := placeScale pair B0.X.word with hν
  have hν0 : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hreal.1.ne'
  have hg : bᴴ * b = (ν : ℂ) • 1 := hreal.2.1
  refine ⟨(c : ℂ) * (ν : ℂ)⁻¹, ?_⟩
  exact eq_smul_adj_of_realised b _ _ hν0 hg e

/-- **The lift of the unit vector of the unit object is a map of carriers of the codes** (from `𝒪`). -/
theorem unitLift_hom (hpc : IsPlace M bundleSort pc) (lxfer : LocalToFine D period M.X hl hr) :
    CodeFamily.Carrier.Hom (tupCarrier (shoreFamily M) bundleSort)
      (bundleCodeCarrier M xfer roots conj keep positive d (unitBundle M xfer roots conj keep positive d hpc))
      (unitBundleLift M xfer roots conj keep positive d hpc) := by
  set B0 := unitBundle M xfer roots conj keep positive d hpc with hB0
  obtain ⟨κ, hκ⟩ := unitLift_eq M xfer roots conj keep positive d hpc lxfer
  have hb := liftReal_hom M xfer roots conj keep positive d bundleSort hpc B0.X B0.i B0.hi B0.hii
  have e0 : realUnitPow M bundleSort pc 0 =
      (CodeFamily.Carrier.rightUnitorMat ((shoreFamily M).Tup bundleSort))ᴴ := by
    rw [rightUnitorMat_adj]
    rfl
  have hU0 : CodeFamily.Carrier.Hom (tupCarrier (shoreFamily M) bundleSort)
      ((tupCarrier (shoreFamily M) bundleSort).tensor ((shoreKindCharts M).strCarrier (realPow 0)))
      (realUnitPow M bundleSort pc 0) := by
    rw [e0]
    exact (CodeFamily.Carrier.hom_rightUnitor (tupCarrier (shoreFamily M) bundleSort)).adjoint
  have hκ' : unitBundleLift M xfer roots conj keep positive d hpc =
      κ • ((bundleReal M xfer roots conj keep positive d hpc B0.X B0.i B0.hi B0.hii)ᴴ *
        realUnitPow M bundleSort pc (wordLen B0.X.word)) := hκ
  rw [hκ']
  exact (hU0.comp hb.adjoint).smul κ

/-- **The coarse numbers pass the lift of the unit vector of the unit object**: `τ (1 ⊗ u_∅) = (u_∅ ⊗ 1) c_{𝒪,𝒪}`. -/
theorem unitLift_tau (hpc : IsPlace M bundleSort pc) (lxfer : LocalToFine D period M.X hl hr) :
    bundleTauPair M xfer roots conj keep positive d (unitBundle M xfer roots conj keep positive d hpc) *
        ((1 : Matrix ((shoreFamily M).Tup bundleSort) ((shoreFamily M).Tup bundleSort) ℂ) ⊗ₖ
          unitBundleLift M xfer roots conj keep positive d hpc) =
      (unitBundleLift M xfer roots conj keep positive d hpc ⊗ₖ
          (1 : Matrix ((shoreFamily M).Tup bundleSort) ((shoreFamily M).Tup bundleSort) ℂ)) *
        (shoreFamily M).framePassage (tupCarrier (shoreFamily M) bundleSort) bundleSort := by
  have hτ := bundleTau_eq_framePassage M xfer roots conj keep positive d
    (unitBundle M xfer roots conj keep positive d hpc) (Pt := 1) bundleSort
  exact (congrArg (fun Zm => Zm * ((1 : Matrix ((shoreFamily M).Tup bundleSort) ((shoreFamily M).Tup bundleSort) ℂ) ⊗ₖ
      unitBundleLift M xfer roots conj keep positive d hpc)) hτ).trans
    (framePassage_natural_of_hom (unitLift_hom M xfer roots conj keep positive d hpc lxfer) bundleSort).symm

/-- **The unit of the unit object passes the coarse numbers**: `τ (o ⊗ e) = e ⊗ o`, `e = u_∅(𝟙)`. -/
theorem unitBundle_tau_unit (hpc : IsPlace M bundleSort pc) (lxfer : LocalToFine D period M.X hl hr)
    (o : (shoreFamily M).Tup bundleSort → ℂ) :
    bundleTauPair M xfer roots conj keep positive d (unitBundle M xfer roots conj keep positive d hpc) *ᵥ
        (fun q => o q.1 * (unitBundleLift M xfer roots conj keep positive d hpc *ᵥ fun _ => 1) q.2) =
      fun q => (unitBundleLift M xfer roots conj keep positive d hpc *ᵥ fun _ => 1) q.1 * o q.2 := by
  exact tau_unit_of_hom _ _ _ (unitLift_tau M xfer roots conj keep positive d hpc lxfer)
    (framePassage_tupCarrier_ones_vec (shoreFamily M) bundleSort bundleSort) o

/-- **The unit of the unit object passes every bundle**: `R̲_{∅,Z} (e ⊗ y) = y ⊗ e`. -/
theorem unitBundle_cross_unit (hpc : IsPlace M bundleSort pc) (lxfer : LocalToFine D period M.X hl hr)
    (Z : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) hpc) (y : Z.L → ℂ) :
    bundleCross M xfer roots conj keep positive d (unitBundle M xfer roots conj keep positive d hpc) Z *ᵥ
        (fun q => (unitBundleLift M xfer roots conj keep positive d hpc *ᵥ fun _ => 1) q.1 * y q.2) =
      fun q => y q.1 * (unitBundleLift M xfer roots conj keep positive d hpc *ᵥ fun _ => 1) q.2 := by
  set B0 := unitBundle M xfer roots conj keep positive d hpc with hB0
  have hbZ := (longer_baseRealisation M xfer roots conj keep positive d bundleSort hpc Z.X Z.i Z.hi Z.hii).1
  have hτu := longer_tau_unitary M xfer roots conj keep positive d bundleSort bundleSort
    ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹) hpc B0.X B0.hk B0.i B0.hi B0.hii
  have hz := unitary_mul_gram ((shoreFamily M).framePassage ((shoreKindCharts M).strCarrier
      (realPow (wordLen Z.X.word))) bundleSort) (bundleReal M xfer roots conj keep positive d hpc Z.X Z.i Z.hi Z.hii)
    (framePassage_adj_mul _) hbZ.2.1
  have hp := (bundlePass_unit M xfer roots conj keep positive d B0 (unitBundleLift M xfer roots conj keep positive d hpc)
    (unitBundle_liftedUnit_exists M xfer roots conj keep positive d hpc).choose_spec (realPow (wordLen Z.X.word))).2
  exact unit_cross_of_compress _ _ (bundleRealPass M xfer roots conj keep positive d Z)
    (bundlePassB M xfer roots conj keep positive d B0 (realPow (wordLen Z.X.word))) _
    (Complex.ofReal_ne_zero.mpr hbZ.1.ne') hz hτu.2
    (bundleCross_compress_tau M xfer roots conj keep positive d B0 Z lxfer) hp
    (unitBundle_tau_unit M xfer roots conj keep positive d hpc lxfer) y

/-- **Lemma 15.58, the unit of a bundle passes the legs and the bundles.** For a map `u` of `𝔉₀` from the unit object
to an object `X` with the lift `f̲` on the bundles, and `a = f̲ u_∅ : 𝒪 → X̲` (`a(α) = α · u̲`, `u̲ = a(𝟙)`): the passage
of the bundle through a string of legs, applied to `a(α)`, is the passage of the coarse classes applied to `α`,
`R̲_{X,T} (a(α) ⊗ t) = (1 ⊗ a)(c_T (α ⊗ t))`; and `u̲` passes the legs and every bundle,
`R̲_{X,T} (u̲ ⊗ t) = t ⊗ u̲`, `R̲_{X,Z} (u̲ ⊗ y) = y ⊗ u̲`. -/
theorem bundleUnit_passes (hpc : IsPlace M bundleSort pc) (lxfer : LocalToFine D period M.X hl hr)
    (B Z : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) hpc) {f : Matrix B.X.Xo (unitBundle M xfer roots conj keep positive d hpc).X.Xo ℂ}
    (hf : F0Map (unitBundle M xfer roots conj keep positive d hpc).X B.X f)
    (fl : Matrix B.L (unitBundle M xfer roots conj keep positive d hpc).L ℂ)
    (hfl : IsLiftOf (unitBundle M xfer roots conj keep positive d hpc).base B.base f fl) :
    (∀ (T : List Bool) (α : (shoreFamily M).Tup bundleSort → ℂ) (t : strType q T → ℂ),
      bundlePassB M xfer roots conj keep positive d B T *ᵥ
          (fun p => ((fl * unitBundleLift M xfer roots conj keep positive d hpc) *ᵥ α) p.1 * t p.2) =
        ((1 : Matrix (strType q T) (strType q T) ℂ) ⊗ₖ (fl * unitBundleLift M xfer roots conj keep positive d hpc)) *ᵥ
          ((shoreFamily M).framePassage ((shoreKindCharts M).strCarrier T) bundleSort *ᵥ fun p => α p.1 * t p.2)) ∧
    (∀ (T : List Bool) (t : strType q T → ℂ),
      bundlePassB M xfer roots conj keep positive d B T *ᵥ
          (fun p => ((fl * unitBundleLift M xfer roots conj keep positive d hpc) *ᵥ fun _ => 1) p.1 * t p.2) =
        fun p => t p.1 * ((fl * unitBundleLift M xfer roots conj keep positive d hpc) *ᵥ fun _ => 1) p.2) ∧
    ∀ y : Z.L → ℂ,
      bundleCross M xfer roots conj keep positive d B Z *ᵥ
          (fun q => ((fl * unitBundleLift M xfer roots conj keep positive d hpc) *ᵥ fun _ => 1) q.1 * y q.2) =
        fun q => y q.1 * ((fl * unitBundleLift M xfer roots conj keep positive d hpc) *ᵥ fun _ => 1) q.2 := by
  have hu' := (unitBundle_liftedUnit_exists M xfer roots conj keep positive d hpc).choose_spec
  have hBL := bundles_lemma M xfer roots conj keep positive d hpc lxfer
  have hlegs : ∀ T : List Bool, bundlePassB M xfer roots conj keep positive d B T *
      ((fl * unitBundleLift M xfer roots conj keep positive d hpc) ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ)) =
      ((1 : Matrix (strType q T) (strType q T) ℂ) ⊗ₖ (fl * unitBundleLift M xfer roots conj keep positive d hpc)) *
        (shoreFamily M).framePassage ((shoreKindCharts M).strCarrier T) bundleSort := fun T =>
    lifted_pass_comp _ _ fl _ _ ((hBL.1 (unitBundle M xfer roots conj keep positive d hpc)).1.2.2.2.2 B.X B.base f fl
      hf hfl T)
      (bundlePass_liftedVector M xfer roots conj keep positive d (unitBundle M xfer roots conj keep positive d hpc)
        (unitBundleLift M xfer roots conj keep positive d hpc) hu' T)
  refine ⟨fun T α t => unitMap_pass _ _ _ (hlegs T) α t,
    fun T t => unit_pass_of_lift _ _ _ (hlegs T) (framePassage_unitAcross _ _ _) t, fun y => ?_⟩
  have hZ := hBL.2.2.1 (unitBundle M xfer roots conj keep positive d hpc) Z B hf fl hfl
  rw [← Matrix.mulVec_mulVec]
  exact lifted_vec_pass _ _ fl (unitBundleLift M xfer roots conj keep positive d hpc *ᵥ fun _ => 1) hZ
    (unitBundle_cross_unit M xfer roots conj keep positive d hpc lxfer Z) y

end SymPlGH.Paper.Section15Steps
