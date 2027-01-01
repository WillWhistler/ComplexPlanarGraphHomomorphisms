module

public import SymPlGH.Paper.Section15LiftedMapsRealisable
public import SymPlGH.Paper.Section15StepsBundlesLemma
public import SymPlGH.Paper.Section15StepsBundlesProductTau
public import SymPlGH.Paper.Section15StepsBundlesUnitObject
public import SymPlGH.Paper.Section15StepsLiftsRangeRealisationsPlace
public import SymPlGH.Paper.Section15StepsLiftsEncodingUnit
public import SymPlGH.Paper.Section15StepsLiftsLiftedUnitProduct
public import SymPlGH.Paper.Section15StepsLiftsRealUnitPass

/-!
# Section 15.11, Lemma 15.58: the bundled products and units are realisable

For a bundle `X̲` with a product `m : X ⊗ X → X` of `𝔉₀` and its lift `m^♮`, the bundled product is
`m̲ = m^♮ U^*` (Lemma 15.58). Read through the realisations it is realisable: by Lemma 15.58 the realisation of the
juxtaposition is `ρ_{X⊗X} = K U` with `K = ε (ρ_X ⊗ ρ_X)` and `K^* K = ν² U U^*`, so

  `ρ_X m̲ (ρ_X ⊗ ρ_X)^* = (ρ_X m^♮ ρ_{X⊗X}^*) ε (E ⊗ E)`,   `E = ν⁻¹ ρ_X ρ_X^*`,

a composite of the realised lift of a map of `𝔉₀`, the concatenation and the range projections of the realisations.
For a map `u` of `𝔉₀` from the unit object, with lift `f̲`, the map `α ↦ α · u̲`, `a = f̲ u_∅`, is realisable: the
realisation of the unit object has `ν = 1` and carries `u_∅` to the identification `𝗎 : 𝒪 → 𝒪 ⊗ ∅`, so
`u_∅ = ρ_∅^* 𝗎` and `ρ_X a 𝗎^* = ρ_X f̲ ρ_∅^*` is the realised lift (Lemma 15.46, (15.realunit)).

* `realised_product_eq`, `realised_unit_eq`: the algebra.
* `bundleProduct_realisable`: **the bundled product is realisable**.
* `unitBundleReal_mul_lift`: `ρ_∅ u_∅ = 𝗎`.
* `bundleUnit_realisable`, `bundleUnitVec_realisable`: **the map `a` and the bundled unit `u̲` are realisable**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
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
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)


/-- The algebra of the realised product: from `ρ₂ = K U`, `K = ε (ρ ⊗ ρ)`, `K^* K = ν² U U^*` and `U^* U = 1`,
`ρ m U^* (ρ ⊗ ρ)^* = ρ m ρ₂^* ε (E ⊗ E)` with `E = ν⁻¹ ρ ρ^*`. -/
theorem realised_product_eq {A A₂ L L₂ : Type} [Fintype A] [DecidableEq A] [Fintype A₂] [DecidableEq A₂]
    [Fintype L] [DecidableEq L] [Fintype L₂] [DecidableEq L₂]
    {ρ : Matrix A L ℂ} {ρ₂ : Matrix A₂ L₂ ℂ} {K : Matrix A₂ (L × L) ℂ} {U : Matrix (L × L) L₂ ℂ}
    {ε : Matrix A₂ (A × A) ℂ} {ml : Matrix L L₂ ℂ} {ν : ℝ}
    (hjux : ρ₂ = K * U) (hgram : Kᴴ * K = (((ν * ν : ℝ) : ℂ)) • (U * Uᴴ)) (hU : Uᴴ * U = 1)
    (hK : K = ε * (ρ ⊗ₖ ρ)) (hν : (ν : ℂ) ≠ 0) :
    ρ * (ml * Uᴴ) * (ρ ⊗ₖ ρ)ᴴ =
      ρ * ml * ρ₂ᴴ * (ε * ((((ν : ℂ)⁻¹) • (ρ * ρᴴ)) ⊗ₖ (((ν : ℂ)⁻¹) • (ρ * ρᴴ)))) := by
  have e : ρ₂ᴴ * K = (((ν * ν : ℝ) : ℂ)) • Uᴴ := by
    rw [hjux, Matrix.conjTranspose_mul, Matrix.mul_assoc, hgram, Matrix.mul_smul, ← Matrix.mul_assoc, hU,
      Matrix.one_mul]
  have hUa : Uᴴ = (((ν * ν : ℝ) : ℂ)⁻¹) • (ρ₂ᴴ * K) := by
    rw [e, smul_smul, inv_mul_cancel₀ (by push_cast; exact mul_ne_zero hν hν), one_smul]
  rw [hUa, hK, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul, Matrix.mul_kronecker_mul ρ ρᴴ ρ ρᴴ,
    Matrix.conjTranspose_kronecker]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  congr 1
  push_cast
  ring

include xfer roots conj keep positive in
/-- **The bundled product is realisable** (Lemma 15.67): for a product `m` of `𝔉₀` on an object of grade zero, with
its lift `m^♮` and the identification `U` of the lift of `X ⊗ X` with the product of the lifts, the bundled product
`m̲ = m^♮ U^*` read through the realisations, `ρ_X m̲ (ρ_X ⊗ ρ_X)^*`, is realisable. -/
theorem bundleProduct_realisable
    (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) hpc) {U : Matrix (B.L × B.L) (B.juxt B).L ℂ}
    (hU : IsProductLift B.base B.base (B.juxt B).base (1 : Matrix (B.X.Xo × B.X.Xo) (B.X.Xo × B.X.Xo) ℂ) U)
    {m : Matrix B.X.Xo (B.juxt B).X.Xo ℂ} (hm : F0Map (B.juxt B).X B.X m) (ml : Matrix B.L (B.juxt B).L ℂ)
    (hml : IsLiftOf (B.juxt B).base B.base m ml) :
    ((((shoreKindCharts M).listChart bundleSort).tensor ((shoreKindCharts M).legString (realPow (wordLen B.X.word)))).tensor (((shoreKindCharts M).listChart bundleSort).tensor ((shoreKindCharts M).legString (realPow (wordLen B.X.word))))).Realisable
      (((shoreKindCharts M).listChart bundleSort).tensor ((shoreKindCharts M).legString (realPow (wordLen B.X.word))))
      (bundleReal M xfer roots conj keep positive d hpc B.X B.i B.hi B.hii * (ml * Uᴴ) *
        (bundleReal M xfer roots conj keep positive d hpc B.X B.i B.hi B.hii ⊗ₖ
          bundleReal M xfer roots conj keep positive d hpc B.X B.i B.hi B.hii)ᴴ) := by
  have hjux := bundleReal_juxt M xfer roots conj keep positive d B B hU
  have hgram := bundleReal_juxt_gram M xfer roots conj keep positive d B B hU
  have hE := rangeProj_place_realisable M xfer roots conj keep d positive bundleSort hpc B.X B.base
  have hL := liftedMap_realised_realisable M xfer roots conj keep d positive bundleSort hpc (B.juxt B).X B.X
    (B.juxt B).base B.base hm ml hml
  have hε := strConcatTo_realisable M conj keep bundleSort
    (concatsRealisable_kinds M xfer roots conj keep bundleSort positive) _ _ _
    (realPow_juxt_word M xfer roots conj keep positive d B B)
  have tot := ((hE.tensor hE).comp hε).comp hL
  refine tot.of_eq ?_
  have hbX := 
    (longer_baseRealisation M xfer roots conj keep positive d bundleSort hpc B.X B.i B.hi B.hii).1
  have hν0 : ((placeScale pair B.X.word : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hbX.1.ne'
  exact (realised_product_eq hjux hgram hU.1 rfl hν0).symm

theorem unitRange_incl_ones :
    (unitBundle M xfer roots conj keep positive d hpc).X.inclᴴ *ᵥ (fun _ => (1 : ℂ)) = fun _ => 1 := by
  show (1 : Matrix Unit Unit ℂ)ᴴ *ᵥ (fun _ => (1 : ℂ)) = fun _ => 1
  rw [conjTranspose_one, Matrix.one_mulVec]

include xfer roots conj keep positive in
/-- **The realisation of the unit object carries its lifted unit to the realised unit** (Lemma 15.46, (15.realunit) at
the empty string, where `ν = 1`): `ρ_∅ u_∅ = 𝗎`, `𝗎 : 𝒪 → 𝒪 ⊗ ∅` the identification. -/
theorem unitBundleReal_mul_lift (lxfer : LocalToFine D period M.X hl hr) :
    bundleReal M xfer roots conj keep positive d hpc (unitBundle M xfer roots conj keep positive d hpc).X
        (unitBundle M xfer roots conj keep positive d hpc).i (unitBundle M xfer roots conj keep positive d hpc).hi
        (unitBundle M xfer roots conj keep positive d hpc).hii * unitBundleLift M xfer roots conj keep positive d hpc =
      realUnitPow M bundleSort pc 0 := by
  have hB0 := ((bundles_lemma M xfer roots conj keep positive d hpc lxfer).1
    (unitBundle M xfer roots conj keep positive d hpc)).1.1
  obtain ⟨hreal, -⟩ := hB0
  have hu0 : IsLiftedVector (unitBundle M xfer roots conj keep positive d hpc).base
      ((unitBundle M xfer roots conj keep positive d hpc).X.inclᴴ *ᵥ fun _ => 1)
      (unitBundleLift M xfer roots conj keep positive d hpc) :=
    (unitBundle_liftedUnit_exists M xfer roots conj keep positive d hpc).choose_spec
  obtain ⟨hP, -, -, -, -⟩ := isPlace_legs hpc
  obtain ⟨-, -, -, -, hPh, -⟩ := isPlace_letterFacts M bundleSort pc hpc
  refine eq_of_listLeft_ones (M := M) (sort := bundleSort) (adjLeft (shoreFamily M) bundleSort) _ _
    (fun η => ?_) (fun η => realUnitPow_listLeft pc 0 η) ?_
  · have key : ∀ {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] (ρ : Matrix Z Y ℂ) (u : Matrix Y X ℂ)
        (A : Matrix X X ℂ) (l : Matrix Y Y ℂ) (A' : Matrix Z Z ℂ), u * A = l * u → ρ * l = A' * ρ →
        ρ * u * A = A' * (ρ * u) := by
      intro X Y Z _ _ _ ρ u A l A' h1 h2
      rw [Matrix.mul_assoc, h1, ← Matrix.mul_assoc, h2, Matrix.mul_assoc]
    exact key _ _ _ _ _ (hu0.1 η).1 (hreal.2.2.1 η).1
  · have hA := liftEncoding_liftedVector (unitBundle M xfer roots conj keep positive d hpc).base hP hPh _
      (unitBundleLift M xfer roots conj keep positive d hpc) hu0
    rw [unitRange_incl_ones M xfer roots conj keep positive d hpc] at hA
    set A0 : Matrix ((((shoreFamily M).Tup bundleSort × strType q [false])) × (stringWire d [] ×
        ((shoreFamily M).Tup bundleSort × strType q [true]))) (unitBundle M xfer roots conj keep positive d hpc).L ℂ :=
      liftEncoding (unitBundle M xfer roots conj keep positive d hpc).base with hA0
    have hA' : A0 *ᵥ
        (unitBundleLift M xfer roots conj keep positive d hpc *ᵥ (shoreFamily M).frameUnit bundleSort) =
        fun a => 1 * capVec M bundleSort pc (a.1, a.2.2) := hA
    show (placeReadout M d bundleSort pc (Corner.bothSidesFP M xfer roots conj keep positive d bundleSort hpc) [] *
        ((1 : Matrix ((shoreFamily M).Tup bundleSort × strType q [false])
            ((shoreFamily M).Tup bundleSort × strType q [false]) ℂ) ⊗ₖ
          ((1 : Matrix (stringWire d []) (stringWire d []) ℂ) ⊗ₖ
            (1 : Matrix ((shoreFamily M).Tup bundleSort × strType q [true])
              ((shoreFamily M).Tup bundleSort × strType q [true]) ℂ))) *
        A0 *
        unitBundleLift M xfer roots conj keep positive d hpc) *ᵥ (shoreFamily M).frameUnit bundleSort =
      realUnitPow M bundleSort pc 0 *ᵥ (shoreFamily M).frameUnit bundleSort
    rw [Matrix.one_kronecker_one, Matrix.one_kronecker_one, Matrix.mul_one, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, hA']
    simp only [one_mul]
    exact placeReadout_ones hpc positive []

/-- The algebra of the realised unit: from `u = k ρ₁^* R` and `R R^* = 1`, `ρ f ρ₁^* = k⁻¹ ρ (f u) R^*`. -/
theorem realised_unit_eq {A A₁ L L₁ G : Type} [Fintype A] [DecidableEq A] [Fintype A₁] [DecidableEq A₁]
    [Fintype L] [DecidableEq L] [Fintype L₁] [DecidableEq L₁] [Fintype G] [DecidableEq G]
    {ρB : Matrix A L ℂ} {fl : Matrix L L₁ ℂ} {ρ₁ : Matrix A₁ L₁ ℂ} {R₀ : Matrix A₁ G ℂ} {u₀ : Matrix L₁ G ℂ}
    (h1 : R₀ * R₀ᴴ = 1) {k : ℂ} (hk : k ≠ 0) (hu : u₀ = k • (ρ₁ᴴ * R₀)) :
    ρB * fl * ρ₁ᴴ = k⁻¹ • (ρB * (fl * u₀) * R₀ᴴ) := by
  rw [hu]
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc, h1, Matrix.mul_one]
  rw [inv_mul_cancel₀ hk, one_smul]

include xfer roots conj keep positive in
/-- **The bundled unit is realisable** (Lemma 15.58): for a map `u` of `𝔉₀` from the unit object, with its lift `f̲`,
the map `a = f̲ u_∅ : 𝒪 → X̲` read through the realisation, `ρ_X a` on `𝒪 = 𝒪 ⊗ ∅`, is realisable. -/
theorem bundleUnit_realisable (lxfer : LocalToFine D period M.X hl hr)
    (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) hpc)
    {u : Matrix B.X.Xo (unitBundle M xfer roots conj keep positive d hpc).X.Xo ℂ}
    (hu : F0Map (unitBundle M xfer roots conj keep positive d hpc).X B.X u)
    (fl : Matrix B.L (unitBundle M xfer roots conj keep positive d hpc).L ℂ)
    (hfl : IsLiftOf (unitBundle M xfer roots conj keep positive d hpc).base B.base u fl) :
    (shoreKindCharts M).Realisable bundleSort [] (realPow (wordLen B.X.word))
      (bundleReal M xfer roots conj keep positive d hpc B.X B.i B.hi B.hii *
        (fl * unitBundleLift M xfer roots conj keep positive d hpc) * (realUnitPow M bundleSort pc 0)ᴴ) := by
  have hB0 := ((bundles_lemma M xfer roots conj keep positive d hpc lxfer).1
    (unitBundle M xfer roots conj keep positive d hpc)).1.1
  obtain ⟨hreal, -⟩ := hB0
  have hν : placeScale pair (unitBundle M xfer roots conj keep positive d hpc).X.word = 1 := by
    show placeScale pair [] = 1
    simp [placeScale, stringNu]
  have hgram := hreal.2.1
  rw [hν, Complex.ofReal_one, one_smul] at hgram
  set ρ0 := bundleReal M xfer roots conj keep positive d hpc (unitBundle M xfer roots conj keep positive d hpc).X
    (unitBundle M xfer roots conj keep positive d hpc).i (unitBundle M xfer roots conj keep positive d hpc).hi
    (unitBundle M xfer roots conj keep positive d hpc).hii with hρ0
  set R0 := realUnitPow M bundleSort pc (wordLen (unitBundle M xfer roots conj keep positive d hpc).X.word) with hR0
  have hρu : ρ0 * unitBundleLift M xfer roots conj keep positive d hpc = R0 :=
    unitBundleReal_mul_lift M xfer roots conj keep positive d hpc lxfer
  have hg0 : ρ0ᴴ * ρ0 = 1 := hgram
  have hL := liftedMap_realised_realisable M xfer roots conj keep d positive bundleSort hpc
    (unitBundle M xfer roots conj keep positive d hpc).X B.X (unitBundle M xfer roots conj keep positive d hpc).base
    B.base hu fl hfl
  have h1 : R0 * R0ᴴ = 1 := by
    ext ⟨a, ⟨⟩⟩ ⟨b, ⟨⟩⟩
    change ∑ η, (if a = η then (1 : ℂ) else 0) * star (if b = η then (1 : ℂ) else 0) = (1 : Matrix _ _ ℂ) (a, ()) (b, ())
    simp [Matrix.one_apply]
  have hu' : unitBundleLift M xfer roots conj keep positive d hpc = (1 : ℂ) • (ρ0ᴴ * R0) := by
    rw [one_smul, ← hρu, ← Matrix.mul_assoc, hg0, Matrix.one_mul]
  refine hL.of_eq ((realised_unit_eq h1 one_ne_zero hu'
    (ρB := bundleReal M xfer roots conj keep positive d hpc B.X B.i B.hi B.hii) (fl := fl)).trans ?_)
  rw [inv_one, one_smul]
  rfl

include xfer roots conj keep positive in
/-- **The bundled unit `u̲ = a(𝟙)` is a realisable vector** (Lemma 15.58): read through the realisation, `ρ_X u̲` is a
realisable state of `𝒪 ⊗ T_X`. -/
theorem bundleUnitVec_realisable (lxfer : LocalToFine D period M.X hl hr)
    (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) hpc)
    {u : Matrix B.X.Xo (unitBundle M xfer roots conj keep positive d hpc).X.Xo ℂ}
    (hu : F0Map (unitBundle M xfer roots conj keep positive d hpc).X B.X u)
    (fl : Matrix B.L (unitBundle M xfer roots conj keep positive d hpc).L ℂ)
    (hfl : IsLiftOf (unitBundle M xfer roots conj keep positive d hpc).base B.base u fl) :
    (emptyWord (R := FramedCyclicPresentation.localPalette D period)).Realisable
      (((shoreKindCharts M).listChart bundleSort).tensor ((shoreKindCharts M).legString (realPow (wordLen B.X.word))))
      (bundleReal M xfer roots conj keep positive d hpc B.X B.i B.hi B.hii *
        Matrix.of fun x (_ : Unit) => ((fl * unitBundleLift M xfer roots conj keep positive d hpc) *ᵥ
          fun _ => (1 : ℂ)) x) := by
  have h0 := (kindList_unit_realisable M xfer roots bundleSort).comp
    ((listChart_wire (M := M) xfer positive bundleSort).unitRight C conj keep)
  have h := h0.comp (bundleUnit_realisable M xfer roots conj keep positive d hpc lxfer B hu fl hfl)
  refine h.of_eq ?_
  set R : Matrix ((shoreFamily M).Tup bundleSort × Unit) ((shoreFamily M).Tup bundleSort) ℂ :=
    realUnitPow M bundleSort pc 0 with hR
  have hm : Rᴴ * (coordRelabel (Equiv.prodPUnit ((shoreFamily M).Tup bundleSort)) *
      Matrix.of fun z (_ : Unit) => (shoreFamily M).frameUnit bundleSort z) = Matrix.of fun _ (_ : Unit) => (1 : ℂ) := by
    have hRv : ∀ a η, R a η = if a.1 = η then (1 : ℂ) else 0 := fun _ _ => rfl
    ext z ⟨⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hRv, coordRelabel_apply, Matrix.of_apply,
      CodeFamily.frameUnit, Fintype.sum_prod_type, apply_ite star, star_one, star_zero]
    simp only [ite_mul, one_mul, zero_mul, Fintype.sum_unique]
    rw [Finset.sum_eq_single z (fun b _ hb => by simp [hb]) (by simp)]
    simp
  have key : ∀ {Z L G : Type} [Fintype L] [Fintype G] [DecidableEq G] (ρ : Matrix Z L ℂ) (a : Matrix L G ℂ)
      (Rh : Matrix G (G × Unit) ℂ) (c : Matrix (G × Unit) Unit ℂ), Rh * c = (Matrix.of fun _ (_ : Unit) => (1 : ℂ)) →
      ρ * a * Rh * c = ρ * Matrix.of fun x (_ : Unit) => (a *ᵥ fun _ => (1 : ℂ)) x := by
    intro Z L G _ _ _ ρ a Rh c h
    rw [Matrix.mul_assoc, Matrix.mul_assoc, h]
    congr 1
  exact key _ _ _ _ hm

end SymPlGH.Paper.Section15Steps
