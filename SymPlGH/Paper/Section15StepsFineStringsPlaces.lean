module

public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreUnitSeed
public import SymPlGH.Paper.Section15StepsAssemblyWireCross
public import SymPlGH.Paper.Section15StepsBundlesEqual
public import SymPlGH.Paper.Section15StepsFineStringsStatements
public import SymPlGH.Paper.Section15StepsLiftsAnchorBraid
public import SymPlGH.Paper.Section15StepsLiftsAnchorProduct
public import SymPlGH.Paper.Section15StepsLiftsContractionColumnPlace
public import SymPlGH.Paper.Section15StepsLiftsContractionRows
public import SymPlGH.Paper.Section15StepsLiftsCrossSingleReadout
public import SymPlGH.Paper.Section15StepsLiftsCupsPass
public import SymPlGH.Paper.Section15StepsLiftsInverseConcreteAssembly
public import SymPlGH.Paper.Section15StepsLiftsRangeRealisationsConcrete
public import SymPlGH.Paper.Section15StepsLiftsRealUnitPassed
public import SymPlGH.Paper.Section15StepsLiftsRealisableProjectionsProductRealisable
public import SymPlGH.Paper.Section15StepsLiftsRealisationsRealisableStrings
public import SymPlGH.Paper.Section15StepsLiftsYBConcrete
public import SymPlGH.Paper.Section15StepsLiftsYBRange
public import SymPlGH.Paper.Section15StepsSeedTransparent
public import SymPlGH.Paper.Section15StepsShoreChartsBridge
public import SymPlGH.Paper.Section15StepsShoreChartsCable
public import SymPlGH.Paper.Section15StepsWordChartBank

/-!
# Section 15.11, Lemma 15.55 ((10k)) at the passages of Lemma 15.39: (K1)–(K4)

At the passages `bothSidesFP` of Lemma 15.39, with the single wires lifted at places and read through their
realisations of Lemma 15.46 (`wireRealisation`, read out of the string of the wire by the readout at the place):

* `gradeZeroFine_places_statement`: **Lemma 15.55** for these fine strings, (K1)–(K6).
* `anchorRule_adjoint`: the anchor rule passes to the adjoint of a map that commutes with the two actions.
* `anchor_product_full`: the anchor rule for the lifted product read through a realisation and its adjoint
  (Lemma 15.47, proof of (15.umult)).
* `unitSeed_leg_realisable`: the seed at the flat field is a realisable vector of the leg `V`.
* `fineStrings_rules`: (K1) and (K2); `wire_passedUnchanged`, `seed_passedUnchanged`: (K3);
  `wire_cross_anchor`, `wire_legPass_anchor`: (K4); `fineStrings_passed`: (K3) and (K4).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section General

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {N : ℕ} {sort : Fin (N + 1) → Bool}
  {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ} {Xo : Type} [Fintype Xo] [DecidableEq Xo]
  {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo)
    (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}

local notation "G" => CodeFamily.Tup (shoreFamily M) sort

/-- A map that intertwines two families of actions closed under adjoints intertwines them backwards by its
adjoint. -/
theorem conjTranspose_intertwine {A B : Type} [Fintype A] [Fintype B] (f : Matrix B A ℂ)
    (a : (G → ℂ) → Matrix A A ℂ) (b : (G → ℂ) → Matrix B B ℂ) (h : ∀ η, f * a η = b η * f)
    (hs : ∀ η, ∃ η', (a η)ᴴ = a η' ∧ (b η)ᴴ = b η') (η : G → ℂ) : fᴴ * b η = a η * fᴴ := by
  obtain ⟨η', ha, hb⟩ := hs η
  have k := congrArg Matrix.conjTranspose (h η')
  rw [conjTranspose_mul, conjTranspose_mul] at k
  have ha' : a η = (a η')ᴴ := by rw [← ha, conjTranspose_conjTranspose]
  have hb' : b η = (b η')ᴴ := by rw [← hb, conjTranspose_conjTranspose]
  rw [hb', ha', ← k]

/-- The adjoints of the left actions on two strings are left actions at one element. -/
theorem adjLeft_star_pair (T T' : List Bool) (η : G → ℂ) : ∃ η',
    (adjLeft (Y := strType q T) (shoreFamily M) sort η)ᴴ = adjLeft (shoreFamily M) sort η' ∧
      (adjLeft (Y := strType q T') (shoreFamily M) sort η)ᴴ = adjLeft (shoreFamily M) sort η' := by
  obtain ⟨η', h⟩ := listLeft_star (shoreFamily M) sort η
  exact ⟨η', by rw [adjLeft, adjLeft, conjTranspose_kronecker, conjTranspose_one, h],
    by rw [adjLeft, adjLeft, conjTranspose_kronecker, conjTranspose_one, h]⟩

/-- The adjoints of the right actions on two strings are right actions at one element. -/
theorem adjRight_star_pair (T T' : List Bool) (η : G → ℂ) : ∃ η',
    (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T) η)ᴴ =
        adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T) η' ∧
      (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T') η)ᴴ =
        adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T') η' := by
  obtain ⟨η', h⟩ := listRight_star (shoreFamily M) sort η
  refine ⟨η', ?_, ?_⟩ <;>
  · rw [adjRight_eq_conj, adjRight_eq_conj, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      conjTranspose_kronecker, conjTranspose_one, h, Matrix.mul_assoc]

/-- **The anchor rule passes to the adjoint** (15.anchor): if the passages of a lift respect a map `f` between two
strings that commutes with the two actions, they respect `f^*`, the passages being unitaries between the products
over `𝒩`. -/
theorem anchorRule_adjoint (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) {T T' : List Bool}
    {f : Matrix (G × strType q T') (G × strType q T) ℂ} (hf : anchorRule Y T T' f) (hA : ActsCommute M sort T T' f) :
    anchorRule Y T' T fᴴ := by
  unfold anchorRule at hf ⊢
  have hl : ∀ η, fᴴ * adjLeft (Y := strType q T') (shoreFamily M) sort η =
      adjLeft (Y := strType q T) (shoreFamily M) sort η * fᴴ :=
    conjTranspose_intertwine f _ _ (fun η => (hA η).1) (adjLeft_star_pair T T')
  have hr : ∀ η, fᴴ * adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T') η =
      adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T) η * fᴴ :=
    conjTranspose_intertwine f _ _ (fun η => (hA η).2) (adjRight_star_pair T T')
  have hB : ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ fᴴ) *
      balanceWith sort Y.Λ.bim.r (adjLeft (Y := strType q T') (shoreFamily M) sort) =
      balanceWith sort Y.Λ.bim.r (adjLeft (Y := strType q T) (shoreFamily M) sort) *
        ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ fᴴ) :=
    balanceWith_intertwine_right _ _ _ fᴴ fun g => hl _
  have hC : (fᴴ ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) *
      balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T')) Y.Λ.bim.l =
      balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T)) Y.Λ.bim.l *
        (fᴴ ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) :=
    balanceWith_intertwine_left _ _ _ fᴴ fun g => hr _
  have hadj : ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ fᴴ) * (Y.R T')ᴴ = (Y.R T)ᴴ * (fᴴ ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) := by
    have k := congrArg Matrix.conjTranspose hf
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_one] at k
    exact k
  calc Y.R T * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ fᴴ)
      = Y.R T * balanceWith sort Y.Λ.bim.r (adjLeft (Y := strType q T) (shoreFamily M) sort) *
          ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ fᴴ) := by rw [liftR_mul_balance]
    _ = Y.R T * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ fᴴ) * ((Y.R T')ᴴ * Y.R T') := by
        rw [(Y.isPass T').1, Matrix.mul_assoc, ← hB, Matrix.mul_assoc]
    _ = Y.R T * (Y.R T)ᴴ * (fᴴ ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * Y.R T' := by
        rw [← Matrix.mul_assoc, Matrix.mul_assoc (Y.R T), hadj]; simp only [Matrix.mul_assoc]
    _ = (fᴴ ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * Y.R T' := by
        rw [(Y.isPass T).2.1, ← hC, Matrix.mul_assoc, balance_mul_liftR]

end General

section ProductFull


variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {N : ℕ}
  {sort : Fin (N + 1) → Bool} {pc pc' : CodeFamily.Tup (shoreFamily M) sort → ℂ}
  {Yo Xo Xo2 : Type} [Fintype Yo] [DecidableEq Yo] [Fintype Xo] [DecidableEq Xo] [Fintype Xo2] [DecidableEq Xo2]
  {cY : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Yo)
    (Yo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
  {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo)
    (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
  {cX2 : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo2)
    (Xo2 × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}


local notation "G" => CodeFamily.Tup (shoreFamily M) sort


set_option maxHeartbeats 3200000 in
/-- **The anchor rule for the lifted product and its adjoint** (Lemma 15.47, proof of (15.umult)): by (L5) for the lift of `Y`, with
`g = 𝗎_c ⊗_𝒩 𝗎_c`, which the lift passes by (L1), and `f g` a nonzero multiple of the realised unit cut by the
range of `ρ`, which it passes by (L4), `f = ρ μl ρ_{PP}^*` being realisable. -/
theorem anchor_product_full (Y : PlaceLift (M := M) (sort := sort) (pc := pc') Yo cY) (hL1 : rule_L1 Y)
    (hL4 : rule_L4 Y) (hL5 : rule_L5 Y) (hR0 : liftPassage_empty_statement Y) (hpc : IsPlace M sort pc)
    (Pw : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) [Nonempty Xo]
    (P2 : PlaceLift (M := M) (sort := sort) (pc := pc) Xo2 cX2) (j : Matrix (Xo × Xo) Xo2 ℂ)
    (U : Matrix (Pw.Λ.L × Pw.Λ.L) P2.Λ.L ℂ) (f : Matrix Xo Xo2 ℂ) (μl : Matrix Pw.Λ.L P2.Λ.L ℂ)
    (hprod : IsProductLift Pw Pw P2 j U) (hμ : IsLiftOf P2 Pw f μl)
    (hf1 : f *ᵥ (fun _ => (1 : ℂ)) = fun _ => 1) (hj1 : jᴴ *ᵥ (fun _ => (1 : ℂ)) = fun _ => 1)
    (ul : Matrix Pw.Λ.L G ℂ) (hul : IsLiftedVector Pw (fun _ => 1) ul)
    (ρ : Matrix (G × strType q (realPow 1)) Pw.Λ.L ℂ) (ν : ℝ) (hreal : IsUnitRealisation Pw (fun _ => 1) 1 ρ ν)
    (hunit : LiftPassesUnchanged Y (realPow 1) (realUnitPow M sort pc 1))
    (hfr : (shoreKindCharts M).Realisable sort (realPow 1 ++ realPow 1) (realPow 1)
      (ρ * μl * (realProd (Pw := Pw) (P2 := P2) ρ U)ᴴ)) :
    anchorRule Y (realPow 1 ++ realPow 1) (realPow 1) (ρ * μl * (realProd (Pw := Pw) (P2 := P2) ρ U)ᴴ) ∧
      anchorRule Y (realPow 1) (realPow 1 ++ realPow 1) (ρ * μl * (realProd (Pw := Pw) (P2 := P2) ρ U)ᴴ)ᴴ ∧
      ActsCommute M sort (realPow 1 ++ realPow 1) (realPow 1) (ρ * μl * (realProd (Pw := Pw) (P2 := P2) ρ U)ᴴ) := by
  obtain ⟨hreal1, hu⟩ := hreal
  obtain ⟨c, hc, hρu⟩ := hu ul hul
  have hν' : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hreal1.1)
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hc)
  have hcen := (isPlace_letterFacts M sort pc hpc).2.1
  set U₀ := realUnitPow M sort pc 1 with hU₀
  set E := (ν : ℂ)⁻¹ • (ρ * ρᴴ) with hE
  set ρ₁₂ := realProd (Pw := Pw) (P2 := P2) ρ U with hρ₁₂
  have hU₀l : ∀ η, U₀ * listLeft (shoreFamily M) sort η = adjLeft (shoreFamily M) sort η * U₀ :=
    realUnitPow_listLeft pc 1
  have hU₀r : ∀ η, U₀ * listRight (shoreFamily M) sort η =
      adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier (realPow 1)) η * U₀ := by
    intro η
    rw [hU₀, realUnitPow_one]
    exact realUnit_listRight pc hcen η
  -- `ρ^* 𝗎_c = (ν / c) u_P`
  have hρE : ρᴴ * E = ρᴴ := by
    rw [hE, Matrix.mul_smul, ← Matrix.mul_assoc, hreal1.2.1, Matrix.smul_mul, Matrix.one_mul, smul_smul,
      inv_mul_cancel₀ hν', one_smul]
  have hEU : ρᴴ * U₀ = ((ν : ℂ) / c) • ul := by
    have k : ρᴴ * (ρ * ul) = (c : ℂ) • (ρᴴ * U₀) := by
      rw [hρu, Matrix.mul_smul, ← Matrix.mul_assoc, hρE]
    rw [← Matrix.mul_assoc, hreal1.2.1, Matrix.smul_mul, Matrix.one_mul] at k
    rw [show ρᴴ * U₀ = (c : ℂ)⁻¹ • ((c : ℂ) • (ρᴴ * U₀)) by rw [smul_smul, inv_mul_cancel₀ hc', one_smul], ← k,
      smul_smul, div_eq_mul_inv, mul_comm]
  -- the inserted units and their image
  set g := concatMaps U₀ U₀ with hg
  have hgp : LiftPassesUnchanged Y (realPow 1 ++ realPow 1) g := passes_concat Y hL1 hR0 U₀ U₀ hU₀l hU₀r hU₀l hunit hunit
  have hgL : ∀ η, g * listLeft (shoreFamily M) sort η = adjLeft (shoreFamily M) sort η * g :=
    concatMaps_listLeft U₀ U₀ hU₀l
  have hgR : ∀ η, g * listRight (shoreFamily M) sort η =
      adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier (realPow 1 ++ realPow 1)) η * g :=
    concatMaps_listRight U₀ U₀ hU₀r hU₀l hU₀r
  have hk : (ρᴴ ⊗ₖ ρᴴ) * balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier (realPow 1)))
      (adjLeft (Y := strType q (realPow 1)) (shoreFamily M) sort) =
      balanceWith sort Pw.Λ.bim.r Pw.Λ.bim.l * (ρᴴ ⊗ₖ ρᴴ) := by
    simp only [balanceWith, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
      ← Matrix.mul_kronecker_mul, (realisation_comm hreal1 _).2.1, (realisation_comm hreal1 _).2.2.2]
  have hUb : Uᴴ * balanceWith sort Pw.Λ.bim.r Pw.Λ.bim.l = Uᴴ := by
    rw [← hprod.2.1, ← Matrix.mul_assoc, hprod.1, Matrix.one_mul]
  have hcolv : ∀ (A : Matrix Pw.Λ.L (G × strType q (realPow 1)) ℂ) (v : G × strType q (realPow 1) → ℂ),
      A * (Matrix.of fun x (_ : Unit) => v x) = Matrix.of fun x (_ : Unit) => (A *ᵥ v) x := by
    intro A v; ext x u; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have hK : (ρᴴ ⊗ₖ ρᴴ) * ((U₀ ⊗ₖ (Matrix.of fun x (_ : Unit) => (U₀ *ᵥ (shoreFamily M).frameUnit sort) x)) *
      Matrix.of fun (p : G × Unit) (η : G) => if p.1 = η then (1 : ℂ) else 0) =
      (((ν : ℂ) / c) ^ 2) • unitPair ul := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hcolv, Matrix.mulVec_mulVec, hEU, Matrix.smul_mulVec]
    unfold unitPair
    rw [show (Matrix.of fun x (_ : Unit) => (((ν : ℂ) / c) • (ul *ᵥ (shoreFamily M).frameUnit sort)) x) =
        ((ν : ℂ) / c) • (Matrix.of fun x (_ : Unit) => (ul *ᵥ (shoreFamily M).frameUnit sort) x) by
        ext x u; simp,
      Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul, Matrix.smul_mul, sq]
  have hρ₁₂g : ρ₁₂ᴴ * g = Uᴴ * ((((ν : ℂ) / c) ^ 2) • unitPair ul) := by
    rw [hg, concatMaps_eq, hρ₁₂, realProd, conjTranspose_mul, conjTranspose_mul, conjTranspose_kronecker,
      show Uᴴ * (ρᴴ ⊗ₖ ρᴴ) * (strConcat (shoreKindCharts M) sort (realPow 1) (realPow 1))ᴴ *
        (strConcat (shoreKindCharts M) sort (realPow 1) (realPow 1) *
          ((U₀ ⊗ₖ (Matrix.of fun x (_ : Unit) => (U₀ *ᵥ (shoreFamily M).frameUnit sort) x)) *
            Matrix.of fun (p : G × Unit) (η : G) => if p.1 = η then (1 : ℂ) else 0)) =
        Uᴴ * ((ρᴴ ⊗ₖ ρᴴ) * ((strConcat (shoreKindCharts M) sort (realPow 1) (realPow 1))ᴴ *
          strConcat (shoreKindCharts M) sort (realPow 1) (realPow 1))) *
          ((U₀ ⊗ₖ (Matrix.of fun x (_ : Unit) => (U₀ *ᵥ (shoreFamily M).frameUnit sort) x)) *
            Matrix.of fun (p : G × Unit) (η : G) => if p.1 = η then (1 : ℂ) else 0) by
        simp only [Matrix.mul_assoc],
      strConcat_adjoint_mul_succ, hk, ← Matrix.mul_assoc Uᴴ, hUb]
    simp only [Matrix.mul_assoc]
    rw [hK]
  have hfg : ρ * μl * ρ₁₂ᴴ * g = (((ν : ℂ) / c) ^ 2) • ((c : ℂ) • (E * U₀)) := by
    rw [Matrix.mul_assoc, hρ₁₂g, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_assoc ρ μl, ← Matrix.mul_assoc μl Uᴴ,
      liftedProduct_unit hpc Pw P2 j U f μl hprod hμ hf1 hj1 ul hul, hρu]
  have hfgp : LiftPassesUnchanged Y (realPow 1) (ρ * μl * ρ₁₂ᴴ * g) := by
    rw [hfg]
    exact passes_smul Y (passes_smul Y (passes_of_relRule Y (relRule_realisation hL4 hreal1) hunit) _) _
  have hEU0 : E * U₀ ≠ 0 := by
    intro h0
    have hu0 : ρ * ul = 0 := by rw [hρu, h0, smul_zero]
    have k : ρᴴ * (ρ * ul) = (ν : ℂ) • ul := by rw [← Matrix.mul_assoc, hreal1.2.1, Matrix.smul_mul, Matrix.one_mul]
    rw [hu0, Matrix.mul_zero] at k
    exact liftedVector_ne_zero hpc Pw ul hul ((smul_eq_zero.mp k.symm).resolve_left hν')
  have hfg0 : ρ * μl * ρ₁₂ᴴ * g ≠ 0 := by
    rw [hfg]
    exact smul_ne_zero (pow_ne_zero 2 (div_ne_zero hν' hc')) (smul_ne_zero hc' hEU0)
  -- the realised product commutes with the two actions
  have hiso₁₂ : ρ₁₂ᴴ * ρ₁₂ = (((ν ^ 2 : ℝ)) : ℂ) • 1 := by
    rw [hρ₁₂, realProd_gram Pw P2 j U hprod ρ ν hreal1.2.1 hreal1.2.2.1]
    push_cast
    rfl
  have hν2 : (ν ^ 2 : ℝ) ≠ 0 := pow_ne_zero 2 (ne_of_gt hreal1.1)
  have hl₁₂ : ∀ η, ρ₁₂ * P2.Λ.bim.l η = adjLeft (Y := strType q (realPow 1 ++ realPow 1)) (shoreFamily M) sort η * ρ₁₂ := by
    intro η
    rw [hρ₁₂, realProd, Matrix.mul_assoc, Matrix.mul_assoc, hprod.2.2.1, ← Matrix.mul_assoc (ρ ⊗ₖ ρ),
      ← Matrix.mul_kronecker_mul, Matrix.mul_one, (hreal1.2.2.1 η).1,
      show (adjLeft (shoreFamily M) sort η * ρ) ⊗ₖ ρ =
        (adjLeft (Y := strType q (realPow 1)) (shoreFamily M) sort η ⊗ₖ
          (1 : Matrix (G × strType q (realPow 1)) (G × strType q (realPow 1)) ℂ)) * (ρ ⊗ₖ ρ) by
        rw [← Matrix.mul_kronecker_mul, Matrix.one_mul],
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, strConcat_adjLeft]
    simp only [Matrix.mul_assoc]
  have hr₁₂ : ∀ η, ρ₁₂ * P2.Λ.bim.r η =
      adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier (realPow 1 ++ realPow 1)) η * ρ₁₂ := by
    intro η
    rw [hρ₁₂, realProd, Matrix.mul_assoc, Matrix.mul_assoc, hprod.2.2.2.1, ← Matrix.mul_assoc (ρ ⊗ₖ ρ),
      ← Matrix.mul_kronecker_mul, Matrix.mul_one, (hreal1.2.2.1 η).2,
      show ρ ⊗ₖ (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier (realPow 1)) η * ρ) =
        ((1 : Matrix (G × strType q (realPow 1)) (G × strType q (realPow 1)) ℂ) ⊗ₖ
          adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier (realPow 1)) η) * (ρ ⊗ₖ ρ) by
        rw [← Matrix.mul_kronecker_mul, Matrix.one_mul],
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, strConcat_adjRight]
    simp only [Matrix.mul_assoc]
  have hl₁₂' := fun η => (realisation_adjoint_comm ρ₁₂ (ν ^ 2) hν2 hiso₁₂
    (adjLeft (Y := strType q (realPow 1 ++ realPow 1)) (shoreFamily M) sort) P2.Λ.bim.l hl₁₂
    (fun η => (adjLeft_star (shoreFamily M) sort η).imp fun _ h => h.2) η).2
  have hr₁₂' := fun η => (realisation_adjoint_comm ρ₁₂ (ν ^ 2) hν2 hiso₁₂
    (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier (realPow 1 ++ realPow 1))) P2.Λ.bim.r hr₁₂
    (fun η => adjRight_star sort _ η) η).2
  have hAC : ActsCommute M sort (realPow 1 ++ realPow 1) (realPow 1) (ρ * μl * ρ₁₂ᴴ) := by
    intro η
    constructor
    · rw [Matrix.mul_assoc, hl₁₂', ← Matrix.mul_assoc, Matrix.mul_assoc ρ, (hμ.1 η).1, ← Matrix.mul_assoc,
        (hreal1.2.2.1 η).1]
      simp only [Matrix.mul_assoc]
    · rw [Matrix.mul_assoc, hr₁₂', ← Matrix.mul_assoc, Matrix.mul_assoc ρ, (hμ.1 η).2, ← Matrix.mul_assoc,
        (hreal1.2.2.1 η).2]
      simp only [Matrix.mul_assoc]
  exact ⟨(hL5 _ _ _ g hfr hAC hgL hgR hfg0 hgp hfgp).1, (hL5 _ _ _ g hfr hAC hgL hgR hfg0 hgp hfgp).2, hAC⟩

end ProductFull
section SeedBank

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces Word

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}

/-- **The seed at the flat field is realisable** as a vector of the leg `V`, on the strings of legs. -/
theorem unitSeed_leg_realisable (xfer : FineToLocal D period M.X hl hr) (positive : 0 < q)
    (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
      D.presentation.field.complexEmbedding root = balancedCopyScale n) [NeZero period] :
    ((shoreKindCharts M).legString []).Realisable ((shoreKindCharts M).legString [true])
      (Matrix.of fun (t : strType q [true]) (_ : strType q []) => (ShoreMatrices.unitSeed M).w t.1 ()) := by
  have h := unitSeed_w_mem M xfer positive roots
  have e : (shoreKindCharts M).legChart true = wordPinChart (leftWord D period 1) :=
    rfl
  have h2 := (FramedCyclicPresentation.localPalette D period).currentCodeMapBank_recastCuts h rfl rfl
    (u' := ((shoreKindCharts M).legString []).side) (v' := ((shoreKindCharts M).legString [true]).side)
    (p' := ((shoreKindCharts M).legString []).current) (q' := ((shoreKindCharts M).legString [true]).current)
    (funext fun i => i.elim0) (by funext i; fin_cases i; rfl) (funext fun i => i.elim0) (by funext i; fin_cases i; rfl)
    (Equiv.refl _) (Equiv.prodPUnit (Fin q))
    (A' := ((shoreKindCharts M).legString []).chart) (B' := ((shoreKindCharts M).legString [true]).chart)
    (by ext w u; rfl)
    (by
      ext w ⟨x, u⟩
      change (_ : ℂ) = _ * (1 : ℂ)
      rw [mul_one]
      change wordPinChart (leftWord D period 1) _ x = (shoreKindCharts M).legChart true _ x
      rw [e]
      rfl)
  unfold WordChart.Realisable
  convert h2 using 1
  ext ⟨x, u⟩ v
  rfl

end SeedBank

section Concrete

open SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (lxfer : LocalToFine D period M.X hl hr) (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)

namespace Corner

set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

variable {N : ℕ} {sort : Fin (N + 1) → Bool}

local notation "G" => CodeFamily.Tup (shoreFamily M) sort

/-- **The realisation of the lift of a single wire** (Lemma 15.46) at a place `c'`, for the passages of Lemma 15.39:
the map `ρ_P = J_P A_P` read out of the string of the wire by the readout at the place. -/
abbrev wireRealisation {pc' : G → ℂ} (hpc' : IsPlace M sort pc') {b : Bool}
    (Pw : LiftedString (M := M) (d := d) (sort := sort) (pc := pc')
      (FP := fun T => bothSidesFP M xfer roots conj keep positive d sort hpc' (padded T)) [(b, false)]) :
    Matrix (G × strType q (realPow 1)) Pw.Λ.L ℂ :=
  realOfString (placeReadout M d sort pc' (bothSidesFP M xfer roots conj keep positive d sort hpc')) Pw

/-- **The lift of a single wire at a place, as a component of a fine string**: the lift at `c'` for the passages
of Lemma 15.39, with its realisation (Lemma 15.46) and the scale `ν` of its letter. -/
abbrev wireComp {pc' : G → ℂ} (hpc' : IsPlace M sort pc') (b : Bool)
    (Pw : LiftedString (M := M) (d := d) (sort := sort) (pc := pc')
      (FP := fun T => bothSidesFP M xfer roots conj keep positive d sort hpc' (padded T)) [(b, false)]) :
    FineComp M d sort :=
  FineComp.wire b pc' (fun T => bothSidesFP M xfer roots conj keep positive d sort hpc' (padded T)) Pw
    (wireRealisation M xfer roots conj keep positive d hpc' Pw) (placeScale pair [(b, false)])



/-- **Lemma 15.55 ((10k) Single wires and the lifts of grade zero)**, at the passages of Lemma 15.39. Let `Y` be an
object of grade zero, lifted at a place `c`; the single wires are lifted at any places `c'`, each with its
realisation (Lemma 15.46). Its lift passes every fine string, letter by letter, and:
(K1) the projection rule: the passage commutes with every realisable idempotent of the fine string that
commutes with the two actions;
(K2) the anchor rule: the passages commute with every realisable map between fine strings that carries one map
which is passed unchanged to a nonzero map which is passed unchanged;
(K3) the lift passes unchanged the cups and caps of the legs, the realised and the lifted units, the lifted
products of the single wires and their adjoints, the lifted cups and their adjoints, and the seed `𝗐` with the unit
of the numbering (15.seedpass);
(K4) the passages of the lift commute with the passages of the single wires through one another and through the
legs;
(K5) the lifted fusion identity `s (1 ⊗ μ^♮)(Π^♮ ⊗ 1)(1 ⊗ (μ^♮)^*) = 1` on `P ⊗_𝒩 P`, `Π` the projection of
`D ⊗ D` onto its part of grade zero and `s` the number of the grades of the side;
(K6) a fine string `X` of lifts between the legs `V` and `Vᵛ`, cut at a place `c₁`, is `X` beside the doubled
wire at `c₁`, by a unitary that commutes with the two actions and with the passages of the lifts of grade zero
(and the same with `Vᵛ` and `V` exchanged). -/
def gradeZeroFine_places_statement {pc : (shoreFamily M).Tup sort → ℂ} (hpc : IsPlace M sort pc)
    {X : GradeZeroRange M d sort pc (fun T => bothSidesFP M xfer roots conj keep positive d sort hpc (padded T))}
    (Y : Lifted X) : Prop :=
  -- (K1)
  (∀ (F : List (FineComp M d sort)) (E : Matrix (G × strType q (fineLegs F)) (G × strType q (fineLegs F)) ℂ),
    FineLawful F → (shoreKindCharts M).Realisable sort (fineLegs F) (fineLegs F) E → E * E = E →
    ActsCommute M sort (fineLegs F) (fineLegs F) E → E * fineProj F = E → fineProj F * E = E →
    relRule Y (fineLegs F) E) ∧
  -- (K2)
  (∀ (F F' : List (FineComp M d sort)) (f : Matrix (G × strType q (fineLegs F')) (G × strType q (fineLegs F)) ℂ)
      (g : Matrix (G × strType q (fineLegs F)) G ℂ),
    FineLawful F → FineLawful F' → (shoreKindCharts M).Realisable sort (fineLegs F) (fineLegs F') f →
    ActsCommute M sort (fineLegs F) (fineLegs F') f → f * fineProj F = f → fineProj F' * f = f →
    (∀ η, g * listLeft (shoreFamily M) sort η = adjLeft (shoreFamily M) sort η * g) →
    (∀ η, g * listRight (shoreFamily M) sort η =
      adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier (fineLegs F)) η * g) →
    fineProj F * g = g → f * g ≠ 0 → LiftPassesUnchanged Y (fineLegs F) g →
    LiftPassesUnchanged Y (fineLegs F') (f * g) → anchorRule Y (fineLegs F) (fineLegs F') f) ∧
  -- (K3)
  (LiftPassesUnchanged Y [false, true] (cupMap (shoreFamily M) sort) ∧
    LiftPassesUnchanged Y [true, false] (cupMap' (shoreFamily M) sort) ∧
    anchorRule Y [false, true] [] (cap M sort) ∧ anchorRule Y [true, false] [] (cap' M sort) ∧
    (∀ y : G → ℂ, IsPlace M sort y → LiftPassesUnchanged Y realString (realUnit (shoreKindCharts M) sort y)) ∧
    (∀ (b : Bool) (pc' : G → ℂ) (hpc' : IsPlace M sort pc')
        (Pw : LiftedString (M := M) (d := d) (sort := sort) (pc := pc')
          (FP := fun T => bothSidesFP M xfer roots conj keep positive d sort hpc' (padded T)) [(b, false)])
        (P2 : LiftedString (M := M) (d := d) (sort := sort) (pc := pc')
          (FP := fun T => bothSidesFP M xfer roots conj keep positive d sort hpc' (padded T)) [(b, false), (b, false)])
        (U : Matrix (Pw.Λ.L × Pw.Λ.L) P2.Λ.L ℂ) (μl : Matrix Pw.Λ.L P2.Λ.L ℂ) (u : Matrix Pw.Λ.L G ℂ),
      IsProductLift Pw Pw P2 (stringJuxt d [(b, false)] [(b, false)]) U → IsLiftOf P2 Pw (strMul d b) μl →
      IsLiftedVector Pw (fun _ => 1) u →
      let ρ := wireRealisation M xfer roots conj keep positive d hpc' Pw
      LiftPassesUnchanged Y (realPow 1) (ρ * u) ∧
      anchorRule Y (realPow 1 ++ realPow 1) (realPow 1) (realisedProduct ρ U μl) ∧
      anchorRule Y (realPow 1) (realPow 1 ++ realPow 1) (realisedProduct ρ U μl)ᴴ ∧
      LiftPassesUnchanged Y (realPow 1 ++ realPow 1) (realisedPair ρ ρ * U * μlᴴ * u) ∧
      anchorRule Y (realPow 1 ++ realPow 1) []
        (emptyIns (M := M) (sort := sort) (q := q) * (realisedPair ρ ρ * U * μlᴴ * u)ᴴ)) ∧
    LiftPassesUnchanged Y [true] (seedUnitIns M sort)) ∧
  -- (K4)
  (∀ (b b' : Bool) (pc₁ pc₂ : G → ℂ) (hpc₁ : IsPlace M sort pc₁) (hpc₂ : IsPlace M sort pc₂)
      (Pw : LiftedString (M := M) (d := d) (sort := sort) (pc := pc₁)
        (FP := fun T => bothSidesFP M xfer roots conj keep positive d sort hpc₁ (padded T)) [(b, false)])
      (Qw : LiftedString (M := M) (d := d) (sort := sort) (pc := pc₂)
        (FP := fun T => bothSidesFP M xfer roots conj keep positive d sort hpc₂ (padded T)) [(b', false)]),
    anchorRule Y (realPow 1 ++ realPow 1) (realPow 1 ++ realPow 1)
      (realisedWireCross (wireRealisation M xfer roots conj keep positive d hpc₁ Pw)
        (wireRealisation M xfer roots conj keep positive d hpc₂ Qw)
        (liftCross Pw Qw 1 (wireRealisation M xfer roots conj keep positive d hpc₂ Qw) (placeScale pair [(b', false)]))) ∧
    ∀ T : List Bool, anchorRule Y (realPow 1 ++ T) (T ++ realPow 1)
      (realisedLegPass T (wireRealisation M xfer roots conj keep positive d hpc₁ Pw) (Pw.R T))) ∧
  -- (K5)
  (∀ (b : Bool) (Pw : LiftedString (M := M) (d := d) (sort := sort) (pc := pc)
        (FP := fun T => bothSidesFP M xfer roots conj keep positive d sort hpc (padded T)) [(b, false)])
      (P2 : LiftedString (M := M) (d := d) (sort := sort) (pc := pc)
        (FP := fun T => bothSidesFP M xfer roots conj keep positive d sort hpc (padded T)) [(b, false), (b, false)])
      (U : Matrix (Pw.Λ.L × Pw.Λ.L) P2.Λ.L ℂ) (μl : Matrix Pw.Λ.L P2.Λ.L ℂ) (Pil : Matrix P2.Λ.L P2.Λ.L ℂ),
    IsProductLift Pw Pw P2 (stringJuxt d [(b, false)] [(b, false)]) U → IsLiftOf P2 Pw (strMul d b) μl →
    IsLiftOf P2 P2 (gradeZeroProj d [(b, false), (b, false)]) Pil →
    ((fineCount d b : ℕ) : ℂ) •
        (((1 : Matrix Pw.Λ.L Pw.Λ.L ℂ) ⊗ₖ (μl * Uᴴ)) *
          ((U * Pil * Uᴴ) ⊗ₖ (1 : Matrix Pw.Λ.L Pw.Λ.L ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm
            (Equiv.prodAssoc _ _ _).symm *
          ((1 : Matrix Pw.Λ.L Pw.Λ.L ℂ) ⊗ₖ (μl * Uᴴ)ᴴ)) =
      balanceWith sort Pw.Λ.bim.r Pw.Λ.bim.l) ∧
  -- (K6)
  (∀ (F : List (FineComp M d sort)) (y : G → ℂ),
    (∀ c ∈ F, ∃ (b : Bool) (pc' : G → ℂ) (hpc' : IsPlace M sort pc')
      (Pw : LiftedString (M := M) (d := d) (sort := sort) (pc := pc')
        (FP := fun T => bothSidesFP M xfer roots conj keep positive d sort hpc' (padded T)) [(b, false)]),
      c = wireComp M xfer roots conj keep positive d hpc' b Pw) → IsPlace M sort y → ∀ v : Bool,
    ∃ Ψ : Matrix (G × strType q (fineLegs F ++ [v, !v])) (G × strType q (v :: (fineLegs F ++ [!v]))) ℂ,
      let dom := returning (shoreKindCharts M) sort y (v :: (fineLegs F ++ [!v])) *
        (strConcatTo (shoreKindCharts M) sort [v] (fineLegs F ++ [!v]) (v :: (fineLegs F ++ [!v])) rfl *
          ((1 : Matrix (G × strType q [v]) (G × strType q [v]) ℂ) ⊗ₖ
            (strConcat (shoreKindCharts M) sort (fineLegs F) [!v] *
              (fineProj F ⊗ₖ (1 : Matrix (G × strType q [!v]) (G × strType q [!v]) ℂ)) *
              (strConcat (shoreKindCharts M) sort (fineLegs F) [!v])ᴴ)) *
          (strConcatTo (shoreKindCharts M) sort [v] (fineLegs F ++ [!v]) (v :: (fineLegs F ++ [!v])) rfl)ᴴ)
      let cod := strConcat (shoreKindCharts M) sort (fineLegs F) [v, !v] *
        (fineProj F ⊗ₖ returning (shoreKindCharts M) sort y [v, !v]) *
        (strConcat (shoreKindCharts M) sort (fineLegs F) [v, !v])ᴴ
      Ψᴴ * Ψ = dom ∧ Ψ * Ψᴴ = cod ∧
      ActsCommute M sort (v :: (fineLegs F ++ [!v])) (fineLegs F ++ [v, !v]) Ψ ∧
      anchorRule Y (v :: (fineLegs F ++ [!v])) (fineLegs F ++ [v, !v]) Ψ)

/-- The readout realisation of a single wire is a realisation carrying its lifted unit (Lemma 15.46). -/
theorem wireRealisation_unit (hR : CapConcatPasses M (shoreKindCharts M) (listR 1)
      (placeOne (shoreFamily M) (listR 1) 0 S.charts.right.referenceClass) (stringPass M 1 0))
    (hC : CapConcatPasses M (shoreKindCharts M) (listL 1) (p1C M) (colCut M))
    {pc' : G → ℂ} (hpc' : IsPlace M sort pc') {b : Bool}
    (Pw : LiftedString (M := M) (d := d) (sort := sort) (pc := pc')
      (FP := fun T => bothSidesFP M xfer roots conj keep positive d sort hpc' (padded T)) [(b, false)]) :
    IsUnitRealisation Pw (fun _ => 1) 1 (wireRealisation M xfer roots conj keep positive d hpc' Pw)
        (placeScale pair [(b, false)]) ∧
      ∀ u, IsLiftedVector Pw (fun _ => 1) u → ∃ c : ℝ, 0 < c ∧
        wireRealisation M xfer roots conj keep positive d hpc' Pw * u = (c : ℂ) • realUnitPow M sort pc' 1 := by
  have hJ := bothSides_stringReadout M xfer roots conj keep positive d hpc'
    (bothSides_lifts_exist M xfer roots conj keep positive d hR hC hpc').2
  have h := hJ.1.1 [(b, false)] Pw
  exact ⟨isUnitRealisation_of_unit Pw (fun _ => 1) 1 _ _ h.1 h.2, h.2⟩


include lxfer in
/-- **(K1) and (K2) of Lemma 15.55**: the projection rule and the anchor rule for fine strings, at the passages of
Lemma 15.39, the cases of the strings of legs of the realisations of (L4) and (L5). -/
theorem fineStrings_rules {pc : (shoreFamily M).Tup sort → ℂ} (hpc : IsPlace M sort pc)
    {X : GradeZeroRange M d sort pc (fun T => bothSidesFP M xfer roots conj keep positive d sort hpc (padded T))}
    (Y : Lifted X) :
    (∀ (F : List (FineComp M d sort)) (E : Matrix (G × strType q (fineLegs F)) (G × strType q (fineLegs F)) ℂ),
      FineLawful F → (shoreKindCharts M).Realisable sort (fineLegs F) (fineLegs F) E → E * E = E →
      ActsCommute M sort (fineLegs F) (fineLegs F) E → E * fineProj F = E → fineProj F * E = E →
      relRule Y (fineLegs F) E) ∧
    (∀ (F F' : List (FineComp M d sort)) (f : Matrix (G × strType q (fineLegs F')) (G × strType q (fineLegs F)) ℂ)
        (g : Matrix (G × strType q (fineLegs F)) G ℂ),
      FineLawful F → FineLawful F' → (shoreKindCharts M).Realisable sort (fineLegs F) (fineLegs F') f →
      ActsCommute M sort (fineLegs F) (fineLegs F') f → f * fineProj F = f → fineProj F' * f = f →
      (∀ η, g * listLeft (shoreFamily M) sort η = adjLeft (shoreFamily M) sort η * g) →
      (∀ η, g * listRight (shoreFamily M) sort η =
        adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier (fineLegs F)) η * g) →
      fineProj F * g = g → f * g ≠ 0 → LiftPassesUnchanged Y (fineLegs F) g →
      LiftPassesUnchanged Y (fineLegs F') (f * g) → anchorRule Y (fineLegs F) (fineLegs F') f) := by
  have hL4 := rule_L4_shore lxfer xfer roots conj keep positive hpc Y
  have hL5 := bothSides_rule_L5 M lxfer xfer roots conj keep positive d hpc Y
  exact ⟨fun F E _ hE hEE hEA _ _ => hL4 _ E hE hEE hEA,
    fun F F' f g _ _ hf hfA _ _ hgl hgr _ hfg hg hfgp => (hL5 _ _ f g hf hfA hgl hgr hfg hg hfgp).1⟩

/-- A map out of `𝒩` that commutes with the two actions, read on `𝒩 ⊗ ∅`, commutes with the two actions. -/
theorem actsCommute_from_empty {T : List Bool} (g : Matrix (G × strType q T) G ℂ)
    (hgL : ∀ η, g * listLeft (shoreFamily M) sort η = adjLeft (shoreFamily M) sort η * g)
    (hgR : ∀ η, g * listRight (shoreFamily M) sort η =
      adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T) η * g) :
    ActsCommute M sort [] T (g * (emptyIns (M := M) (sort := sort) (q := q))ᴴ) := by
  intro η
  refine ⟨?_, ?_⟩
  · rw [Matrix.mul_assoc, emptyIns_adjoint_adjLeft, ← Matrix.mul_assoc, hgL, Matrix.mul_assoc]
  · rw [Matrix.mul_assoc, emptyIns_adjoint_adjRight, ← Matrix.mul_assoc, hgR, Matrix.mul_assoc]

/-- The lifted product read through the realisations is `ρ μ^♮ ρ_{PP}^*`. -/
theorem realisedProduct_eq_realProd {pc' : G → ℂ} {Xo Xo₂ : Type} [Fintype Xo] [DecidableEq Xo] [Fintype Xo₂]
    [DecidableEq Xo₂]
    {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ}
    {cX₂ : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo₂) (Xo₂ × (G × strType q (padded T))) ℂ}
    {Pw : PlaceLift (M := M) (sort := sort) (pc := pc') Xo cX} {P2 : PlaceLift (M := M) (sort := sort) (pc := pc') Xo₂ cX₂}
    (ρ : Matrix (G × strType q (realPow 1)) Pw.Λ.L ℂ) (U : Matrix (Pw.Λ.L × Pw.Λ.L) P2.Λ.L ℂ)
    (μl : Matrix Pw.Λ.L P2.Λ.L ℂ) :
    realisedProduct ρ U μl = ρ * μl * (realProd (Pw := Pw) (P2 := P2) ρ U)ᴴ := by
  unfold realisedProduct realisedPair realProd
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- The lifted cup read through the realisations is `ν⁻¹ f^* ρ u` for the realised product `f`. -/
theorem realisedCup_eq {pc' : G → ℂ} {Xo Xo₂ : Type} [Fintype Xo] [DecidableEq Xo] [Fintype Xo₂]
    [DecidableEq Xo₂]
    {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ}
    {cX₂ : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo₂) (Xo₂ × (G × strType q (padded T))) ℂ}
    {Pw : PlaceLift (M := M) (sort := sort) (pc := pc') Xo cX} {P2 : PlaceLift (M := M) (sort := sort) (pc := pc') Xo₂ cX₂}
    (ρ : Matrix (G × strType q (realPow 1)) Pw.Λ.L ℂ) (ν : ℝ) (hν : (ν : ℂ) ≠ 0) (hiso : ρᴴ * ρ = (ν : ℂ) • 1)
    (U : Matrix (Pw.Λ.L × Pw.Λ.L) P2.Λ.L ℂ) (μl : Matrix Pw.Λ.L P2.Λ.L ℂ) (u : Matrix Pw.Λ.L G ℂ) :
    realisedPair ρ ρ * U * μlᴴ * u =
      (ν : ℂ)⁻¹ • ((ρ * μl * (realProd (Pw := Pw) (P2 := P2) ρ U)ᴴ)ᴴ * (ρ * u)) := by
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    show realProd (Pw := Pw) (P2 := P2) ρ U * (μlᴴ * ρᴴ) * (ρ * u) =
      realProd (Pw := Pw) (P2 := P2) ρ U * μlᴴ * (ρᴴ * ρ) * u by simp only [Matrix.mul_assoc],
    hiso, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ hν, one_smul]
  unfold realisedPair realProd
  simp only [Matrix.mul_assoc]

include lxfer in
set_option maxHeartbeats 800000 in
/-- **(K3) of Lemma 15.55 for a single wire**: the lift of an object of grade zero at a place passes unchanged the
lifted unit `ρ u_P` of a single wire at any place, read through its realisation, its lifted product and the adjoint
(15.umult), and its lifted cup and the adjoint, at the passages of Lemma 15.39. -/
theorem wire_passedUnchanged {pc : (shoreFamily M).Tup sort → ℂ} (hpc : IsPlace M sort pc)
    {X : GradeZeroRange M d sort pc (fun T => bothSidesFP M xfer roots conj keep positive d sort hpc (padded T))}
    (Y : Lifted X) (b : Bool) (pc' : G → ℂ) (hpc' : IsPlace M sort pc')
    (Pw : LiftedString (M := M) (d := d) (sort := sort) (pc := pc')
      (FP := fun T => bothSidesFP M xfer roots conj keep positive d sort hpc' (padded T)) [(b, false)])
    (P2 : LiftedString (M := M) (d := d) (sort := sort) (pc := pc')
      (FP := fun T => bothSidesFP M xfer roots conj keep positive d sort hpc' (padded T)) [(b, false), (b, false)])
    (U : Matrix (Pw.Λ.L × Pw.Λ.L) P2.Λ.L ℂ) (μl : Matrix Pw.Λ.L P2.Λ.L ℂ) (u : Matrix Pw.Λ.L G ℂ)
    (hprod : IsProductLift Pw Pw P2 (stringJuxt d [(b, false)] [(b, false)]) U) (hμ : IsLiftOf P2 Pw (strMul d b) μl)
    (hu : IsLiftedVector Pw (fun _ => 1) u) :
    LiftPassesUnchanged Y (realPow 1) (wireRealisation M xfer roots conj keep positive d hpc' Pw * u) ∧
      anchorRule Y (realPow 1 ++ realPow 1) (realPow 1)
        (realisedProduct (wireRealisation M xfer roots conj keep positive d hpc' Pw) U μl) ∧
      anchorRule Y (realPow 1) (realPow 1 ++ realPow 1)
        (realisedProduct (wireRealisation M xfer roots conj keep positive d hpc' Pw) U μl)ᴴ ∧
      LiftPassesUnchanged Y (realPow 1 ++ realPow 1)
        (realisedPair (wireRealisation M xfer roots conj keep positive d hpc' Pw)
          (wireRealisation M xfer roots conj keep positive d hpc' Pw) * U * μlᴴ * u) ∧
      anchorRule Y (realPow 1 ++ realPow 1) []
        (emptyIns (M := M) (sort := sort) (q := q) *
          (realisedPair (wireRealisation M xfer roots conj keep positive d hpc' Pw)
            (wireRealisation M xfer roots conj keep positive d hpc' Pw) * U * μlᴴ * u)ᴴ) := by
  have hR := stringPass_capConcat M (transfer_finitePowerRays M xfer roots conj keep positive 0 0)
  have hC := colCut_capConcat_place M xfer roots conj keep positive
  set ρ := wireRealisation M xfer roots conj keep positive d hpc' Pw with hρ
  set ν := placeScale pair [(b, false)] with hνdef
  obtain ⟨hUR, hρu⟩ := wireRealisation_unit M xfer roots conj keep positive d hR hC hpc' Pw
  have hL1 := bothSides_rule_L1 M xfer roots conj keep positive d hR hC hpc Y
  have hL4 := rule_L4_shore lxfer xfer roots conj keep positive hpc Y
  have hL5 := bothSides_rule_L5 M lxfer xfer roots conj keep positive d hpc Y
  have hR0 := liftPassage_empty_of_place hpc Y
  have hunit := realUnitPow_passed_holds M xfer roots conj keep positive d lxfer hR hC hpc' hpc Y 1
  obtain ⟨c, hc, hρu'⟩ := hρu u hu
  have h1 : LiftPassesUnchanged Y (realPow 1) (ρ * u) := by
    rw [hρu']; exact passes_smul Y hunit _
  have hfr : (shoreKindCharts M).Realisable sort (realPow 1 ++ realPow 1) (realPow 1)
      (ρ * μl * (realProd (Pw := Pw) (P2 := P2) ρ U)ᴴ) :=
    realisedProduct_readout_realisable M xfer roots conj keep d sort positive hpc'
      ((((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹ : ℝ)) : ℂ) b Pw P2 U μl hprod hμ
  haveI : Nonempty (stringWire d [(b, false)]) := ⟨((FineCodeData.nonempty d b).some, ())⟩
  obtain ⟨h2, h3, hAC⟩ := anchor_product_full Y hL1 hL4 hL5 hR0 hpc' Pw P2 _ U (strMul d b) μl hprod hμ
    (strMul_mulVec_ones b) (stringJuxt_adjoint_mulVec_ones _ _) u hu ρ ν hUR hunit hfr
  have hν : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hUR.1.1)
  have hcup := realisedCup_eq M ρ ν hν hUR.1.2.1 U μl u
  have h4 : LiftPassesUnchanged Y (realPow 1 ++ realPow 1) (realisedPair ρ ρ * U * μlᴴ * u) := by
    rw [hcup]; exact passes_smul Y (passes_of_anchor Y h3 h1) _
  set f := ρ * μl * (realProd (Pw := Pw) (P2 := P2) ρ U)ᴴ with hf
  have hfl : ∀ η, fᴴ * adjLeft (Y := strType q (realPow 1)) (shoreFamily M) sort η =
      adjLeft (Y := strType q (realPow 1 ++ realPow 1)) (shoreFamily M) sort η * fᴴ :=
    conjTranspose_intertwine f _ _ (fun η => (hAC η).1) (adjLeft_star_pair _ _)
  have hfr' : ∀ η, fᴴ * adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier (realPow 1)) η =
      adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier (realPow 1 ++ realPow 1)) η * fᴴ :=
    conjTranspose_intertwine f _ _ (fun η => (hAC η).2) (adjRight_star_pair _ _)
  have hgL : ∀ η, realisedPair ρ ρ * U * μlᴴ * u * listLeft (shoreFamily M) sort η =
      adjLeft (shoreFamily M) sort η * (realisedPair ρ ρ * U * μlᴴ * u) := by
    intro η
    calc realisedPair ρ ρ * U * μlᴴ * u * listLeft (shoreFamily M) sort η
        = (ν : ℂ)⁻¹ • (fᴴ * (ρ * (u * listLeft (shoreFamily M) sort η))) := by
          rw [hcup]; simp only [Matrix.smul_mul, Matrix.mul_assoc]
      _ = (ν : ℂ)⁻¹ • ((fᴴ * adjLeft (Y := strType q (realPow 1)) (shoreFamily M) sort η) * (ρ * u)) := by
          rw [(hu.1 η).1, ← Matrix.mul_assoc ρ, (hUR.1.2.2.1 η).1]; simp only [Matrix.mul_assoc]; rfl
      _ = _ := by rw [hfl, hcup, Matrix.mul_smul]; simp only [Matrix.mul_assoc]
  have hgR : ∀ η, realisedPair ρ ρ * U * μlᴴ * u * listRight (shoreFamily M) sort η =
      adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier (realPow 1 ++ realPow 1)) η *
        (realisedPair ρ ρ * U * μlᴴ * u) := by
    intro η
    calc realisedPair ρ ρ * U * μlᴴ * u * listRight (shoreFamily M) sort η
        = (ν : ℂ)⁻¹ • (fᴴ * (ρ * (u * listRight (shoreFamily M) sort η))) := by
          rw [hcup]; simp only [Matrix.smul_mul, Matrix.mul_assoc]
      _ = (ν : ℂ)⁻¹ • ((fᴴ * adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier (realPow 1)) η) *
            (ρ * u)) := by
          rw [(hu.1 η).2, ← Matrix.mul_assoc ρ, (hUR.1.2.2.1 η).2]; simp only [Matrix.mul_assoc]; rfl
      _ = _ := by rw [hfr', hcup, Matrix.mul_smul]; simp only [Matrix.mul_assoc]
  have h5 := anchorRule_adjoint Y (anchor_of_passes Y hR0 _ hgL h4) (actsCommute_from_empty M _ hgL hgR)
  rw [conjTranspose_mul, conjTranspose_conjTranspose] at h5
  refine ⟨h1, ?_, ?_, h4, h5⟩
  · rw [realisedProduct_eq_realProd]; exact h2
  · rw [realisedProduct_eq_realProd]; exact h3

/-- The passage of a lift through a string of legs between the realisations is the scale times the passage read
through the realisation. -/
theorem realisedLegPass_eq {pc' : G → ℂ} {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ}
    (Pw : PlaceLift (M := M) (sort := sort) (pc := pc') Xo cX) (ρ : Matrix (G × strType q (realPow 1)) Pw.Λ.L ℂ)
    (ν : ℝ) (hν : (ν : ℂ) ≠ 0) (T : List Bool) :
    realisedLegPass T ρ (Pw.R T) = (ν : ℂ) • realisedPassage Pw ρ ν T := by
  unfold realisedLegPass realisedPassage
  rw [smul_smul, mul_inv_cancel₀ hν, one_smul, conjTranspose_kronecker, conjTranspose_one]
  simp only [Matrix.mul_assoc]

include lxfer in
/-- **(K4) of Lemma 15.55, the passages through the legs**: the passages of the lift of an object of grade zero at a
place commute with the passage `R_{P,T}` of the lift of a single wire at any place through every string of legs,
read between the realisations (15.wirelegyb), at the passages of Lemma 15.39. -/
theorem wire_legPass_anchor {pc : (shoreFamily M).Tup sort → ℂ} (hpc : IsPlace M sort pc)
    {X : GradeZeroRange M d sort pc (fun T => bothSidesFP M xfer roots conj keep positive d sort hpc (padded T))}
    (Y : Lifted X) (b : Bool) (pc₁ : G → ℂ) (hpc₁ : IsPlace M sort pc₁)
    (Pw : LiftedString (M := M) (d := d) (sort := sort) (pc := pc₁)
      (FP := fun T => bothSidesFP M xfer roots conj keep positive d sort hpc₁ (padded T)) [(b, false)])
    (T : List Bool) :
    anchorRule Y (realPow 1 ++ T) (T ++ realPow 1)
      (realisedPassage Pw (wireRealisation M xfer roots conj keep positive d hpc₁ Pw) (placeScale pair [(b, false)]) T) ∧
    anchorRule Y (realPow 1 ++ T) (T ++ realPow 1)
      (realisedLegPass T (wireRealisation M xfer roots conj keep positive d hpc₁ Pw) (Pw.R T)) := by
  have hR := stringPass_capConcat M (transfer_finitePowerRays M xfer roots conj keep positive 0 0)
  have hC := colCut_capConcat_place M xfer roots conj keep positive
  obtain ⟨hUR, -⟩ := wireRealisation_unit M xfer roots conj keep positive d hR hC hpc₁ Pw
  obtain ⟨u, hu⟩ := bothSides_liftedString_unit M xfer roots conj keep positive d hpc₁ hR hC Pw
  have hvec : ∀ T, LiftedVectorPasses Pw u T := fun T =>
    liftedVectorPasses_of_transparent hpc₁ Pw T _ u hu fun s => by
      have h := bothSides_cutStringThrough_ones M xfer roots conj keep positive d hR hC hpc₁ [(b, false)] T s
      simp only [one_mul, mul_one]
      exact h
  have hL1 := bothSides_rule_L1 M xfer roots conj keep positive d hR hC hpc Y
  have hL3 := bothSides_rule_L3 M lxfer xfer roots conj keep positive d hpc Y
  have hL4 := rule_L4_shore lxfer xfer roots conj keep positive hpc Y
  have hL5 := bothSides_rule_L5 M lxfer xfer roots conj keep positive d hpc Y
  have hR0 := liftPassage_empty_of_place hpc Y
  have hcp := realisableCentralProjection_place M xfer roots conj keep positive hpc
  have hcp₁ := realisableCentralProjection_place M xfer roots conj keep positive hpc₁
  have hunit := realUnitPow_passed_holds M xfer roots conj keep positive d lxfer hR hC hpc₁ hpc Y 1
  have hfr := string_passagesRealised M xfer roots conj keep d sort positive hpc₁ [(b, false)] Pw
  haveI : Nonempty (stringWire d [(b, false)]) := ⟨((FineCodeData.nonempty d b).some, ())⟩
  have hB := anchor_braid_places Y (bothSidesFP M xfer roots conj keep positive d sort hpc) hL1 hL3 hL4 hL5 hR0 hcp
    (bothSidesFP_seedHost M xfer roots conj keep positive d sort hpc).1 hpc₁ Pw 1 _ _ (fun _ => 1)
    ((FineCodeData.nonempty d b).some, ()) one_ne_zero hUR u hu hvec hcp₁.1 hunit hfr T
  refine ⟨hB, ?_⟩
  have hν : ((placeScale pair [(b, false)] : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hUR.1.1)
  rw [realisedLegPass_eq M Pw _ _ hν T]
  exact anchorRule_smul Y hB _

include lxfer in
set_option maxHeartbeats 1600000 in
/-- **(K4) of Lemma 15.55, the passages of the single wires through one another**: the passages of the lift of an
object of grade zero at a place commute with the passage `c_{P,Q}` of the lifts of two single wires at any places,
read between the realisations (15.wireyb), at the passages of Lemma 15.39. -/
theorem wire_cross_anchor {pc : (shoreFamily M).Tup sort → ℂ} (hpc : IsPlace M sort pc)
    {X : GradeZeroRange M d sort pc (fun T => bothSidesFP M xfer roots conj keep positive d sort hpc (padded T))}
    (Y : Lifted X) (b b' : Bool) (pc₁ pc₂ : G → ℂ) (hpc₁ : IsPlace M sort pc₁) (hpc₂ : IsPlace M sort pc₂)
    (Pw : LiftedString (M := M) (d := d) (sort := sort) (pc := pc₁)
      (FP := fun T => bothSidesFP M xfer roots conj keep positive d sort hpc₁ (padded T)) [(b, false)])
    (Qw : LiftedString (M := M) (d := d) (sort := sort) (pc := pc₂)
      (FP := fun T => bothSidesFP M xfer roots conj keep positive d sort hpc₂ (padded T)) [(b', false)]) :
    anchorRule Y (realPow 1 ++ realPow 1) (realPow 1 ++ realPow 1)
      (realisedWireCross (wireRealisation M xfer roots conj keep positive d hpc₁ Pw)
        (wireRealisation M xfer roots conj keep positive d hpc₂ Qw)
        (liftCross Pw Qw 1 (wireRealisation M xfer roots conj keep positive d hpc₂ Qw) (placeScale pair [(b', false)]))) := by
  have hR := stringPass_capConcat M (transfer_finitePowerRays M xfer roots conj keep positive 0 0)
  have hC := colCut_capConcat_place M xfer roots conj keep positive
  set ρP := wireRealisation M xfer roots conj keep positive d hpc₁ Pw with hρP
  set ρQ := wireRealisation M xfer roots conj keep positive d hpc₂ Qw with hρQ
  set νP := placeScale pair [(b, false)] with hνP
  set νQ := placeScale pair [(b', false)] with hνQ
  obtain ⟨hP, -⟩ := wireRealisation_unit M xfer roots conj keep positive d hR hC hpc₁ Pw
  obtain ⟨hQ, -⟩ := wireRealisation_unit M xfer roots conj keep positive d hR hC hpc₂ Qw
  have hL1 := bothSides_rule_L1 M xfer roots conj keep positive d hR hC hpc Y
  have hL4 := rule_L4_shore lxfer xfer roots conj keep positive hpc Y
  have hνP0 : (νP : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hP.1.1)
  have hνQ0 : (νQ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hQ.1.1)
  have heq : realisedWireCross ρP ρQ (liftCross Pw Qw 1 ρQ νQ) =
      ((νQ * νP : ℝ) : ℂ) • liftCrossRealised Pw Qw 1 ρQ νQ 1 ρP νP := by
    unfold liftCrossRealised realisedWireCross realisedPair
    rw [smul_smul, mul_inv_cancel₀ (by push_cast; exact mul_ne_zero hνQ0 hνP0), one_smul, conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [heq, liftCrossRealised_eq Pw Qw 1 ρQ νQ 1 ρP νP hQ.1 hP.1]
  set E := ((νQ : ℂ)⁻¹) • (ρQ * ρQᴴ) with hE
  have hEa : anchorRule Y (realPow 1) (realPow 1) E := relRule_realisation hL4 hQ.1
  have hEL := anchor_concat Y hL1 E (1 : Matrix (G × strType q (realPow 1)) (G × strType q (realPow 1)) ℂ) hEa
    (anchorRule_one Y _) (fun g => (realisation_comm hQ.1 _).2.2.1) (fun g => by rw [Matrix.one_mul, Matrix.mul_one])
  have hER := anchor_concat Y hL1 (1 : Matrix (G × strType q (realPow 1)) (G × strType q (realPow 1)) ℂ) E
    (anchorRule_one Y _) hEa (fun g => by rw [Matrix.one_mul, Matrix.mul_one]) (fun g => (realisation_comm hQ.1 _).1)
  have hB := (wire_legPass_anchor M lxfer xfer roots conj keep positive d hpc Y b pc₁ hpc₁ Pw (realPow 1)).1
  unfold realisedPassage at hB
  rw [Matrix.mul_assoc]
  exact anchorRule_smul Y (anchorRule_comp Y (anchorRule_comp Y hER hB) hEL) _

/-- A map that commutes with the two actions has an adjoint that commutes with them. -/
theorem actsCommute_conjTranspose {T T' : List Bool} {f : Matrix (G × strType q T') (G × strType q T) ℂ}
    (hf : ActsCommute M sort T T' f) : ActsCommute M sort T' T fᴴ := fun η =>
  ⟨conjTranspose_intertwine f _ _ (fun η => (hf η).1) (adjLeft_star_pair T T') η,
    conjTranspose_intertwine f _ _ (fun η => (hf η).2) (adjRight_star_pair T T') η⟩

include lxfer in
set_option maxHeartbeats 800000 in
/-- **(K3) of Lemma 15.55, the seed with the unit of the numbering** (15.seedpass): the lift of an object of grade zero
at a place passes unchanged the map `𝗐 : η ↦ η ⊗ w̃` from `𝒩` to `𝒩 ⊗ V`, `w̃` the seed normalised to a unit vector,
without any cut: by the anchor rule for the adjoint of the insertion of the seed at the flat field, a realisable
map, which carries the insertion of the seed cut by `p_c` to a nonzero multiple of the multiplication by `p_c`. -/
theorem seed_passedUnchanged {pc : (shoreFamily M).Tup sort → ℂ} (hpc : IsPlace M sort pc)
    {X : GradeZeroRange M d sort pc (fun T => bothSidesFP M xfer roots conj keep positive d sort hpc (padded T))}
    (Y : Lifted X) : LiftPassesUnchanged Y [true] (seedUnitIns M sort) := by
  have hR := stringPass_capConcat M (transfer_finitePowerRays M xfer roots conj keep positive 0 0)
  have hC := colCut_capConcat_place M xfer roots conj keep positive
  have hL3 := bothSides_rule_L3 M lxfer xfer roots conj keep positive d hpc Y
  have hL5 := bothSides_rule_L5 M lxfer xfer roots conj keep positive d hpc Y
  have hR0 := liftPassage_empty_of_place hpc Y
  have hcp := realisableCentralProjection_place M xfer roots conj keep positive hpc
  have hseed := (bothSidesFP_seedHost M xfer roots conj keep positive d sort hpc).1
  set FPc := bothSidesFP M xfer roots conj keep positive d sort hpc with hFPc
  -- the seed of the leg, cut by the place, is passed unchanged (L3)
  set w := Corner.strSeed M [true] with hw
  have hco : ∀ a, adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]) (Pi.single a 1) *ᵥ
      (fun z => pc z.1 * w z.2) = fun z => (shoreFamily M).frameProd sort pc (Pi.single a 1) z.1 * w z.2 :=
    fun a => seedCoarse M sort [true] pc (Pi.single a 1)
  have hg : LiftPassesUnchanged Y [true] (seedIns M sort pc w) := lift_passes_seed Y FPc hL3 hcp [true] w (hseed [true]) hco
  have hne : Corner.stringSeedAt M sort pc [false, true] ≠ 0 := by rw [← hseed [false, true]]; exact (FPc _).seed_ne
  obtain ⟨hls, hp⟩ := legSeed_ne_of_seed pc false true hne
  -- the seed at the flat field
  obtain ⟨a, ha, hwa⟩ := w_eq_legSeed M
  set β : ℂ := (((‖star M.κ‖⁻¹ : ℝ) : ℂ) * star M.κ) * a with hβ
  have hβ0 : β ≠ 0 := mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr
    (star_ne_zero.mpr M.κ_ne)))) (star_ne_zero.mpr M.κ_ne)) ha
  have hu : ∀ y, (ShoreMatrices.unitSeed M).w y () = β * Corner.legSeed M y := by
    intro y
    rw [unitSeed_w, unitSeed_w_eq_phase, Matrix.smul_apply, hwa, smul_eq_mul, hβ]; ring
  -- the uncut insertion of the seed, `η ↦ η ⊗ w̃`
  have hcen1 : ListCentral M sort ((shoreFamily M).frameUnit sort) := fun η =>
    (frameProd_unit_left_any sort η).trans (frameProd_unit_right_any sort η).symm
  set g₁ := seedIns M sort ((shoreFamily M).frameUnit sort) w with hg₁
  have hg₁L : ∀ η, g₁ * listLeft (shoreFamily M) sort η = adjLeft (shoreFamily M) sort η * g₁ :=
    fun η => seedIns_adjLeft _ w η
  have hg₁R : ∀ η, g₁ * listRight (shoreFamily M) sort η =
      adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]) η * g₁ :=
    fun η => seedIns_adjRight _ hcen1 [true] η
  have hg₁e : ∀ (z : G × strType q [true]) (η : G), g₁ z η = (if z.1 = η then 1 else 0) * Corner.legSeed M z.2.1 := by
    intro z η
    simp only [hg₁, seedIns, listRight_unit, Matrix.of_apply, Matrix.one_apply, hw, Corner.strSeed, if_true, mul_one]
  -- `f = 1 ⊗ u^*` is realisable and is `β̄ ι g₁^*`
  have hW := unitSeed_leg_realisable (M := M) xfer positive roots
  set f : Matrix (G × strType q []) (G × strType q [true]) ℂ :=
    (1 : Matrix G G ℂ) ⊗ₖ (Matrix.of fun (t : strType q [true]) (_ : strType q []) => (ShoreMatrices.unitSeed M).w t.1 ())ᴴ
    with hf
  have hfR : (shoreKindCharts M).Realisable sort [true] [] f :=
    (listChart_wire xfer positive sort).tensor (hW.adjoint C conj keep)
  have hfe : f = star β • (emptyIns (M := M) (sort := sort) (q := q) * g₁ᴴ) := by
    ext ⟨η', u⟩ ⟨η, t⟩
    simp only [hf, Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.smul_apply,
      Matrix.mul_apply, emptyIns, hg₁e, Matrix.one_apply, Fintype.sum_prod_type, smul_eq_mul, hu, star_mul']
    rw [Finset.sum_eq_single η' (fun b _ hb => by rw [if_neg (Ne.symm hb), zero_mul]) (by simp)]
    by_cases h : η' = η
    · subst h; simp
    · simp [h, Ne.symm h]
  have hfA : ActsCommute M sort [true] [] f := by
    have h := actsCommute_conjTranspose M (actsCommute_from_empty M g₁ hg₁L hg₁R)
    rw [conjTranspose_mul, conjTranspose_conjTranspose] at h
    rw [hfe]
    intro η
    refine ⟨?_, ?_⟩
    · rw [Matrix.smul_mul, Matrix.mul_smul, (h η).1]
    · rw [Matrix.smul_mul, Matrix.mul_smul, (h η).2]
  -- `f g = β̄ ‖w‖² ι p_c`
  have hgg : g₁ᴴ * seedIns M sort pc w = (∑ t, star (w t) * w t) • listRight (shoreFamily M) sort pc := by
    ext η' η
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hg₁e, Matrix.smul_apply, seedIns, Matrix.of_apply,
      Fintype.sum_prod_type, smul_eq_mul, star_mul', apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [Finset.sum_eq_single η' (fun b _ hb => by simp [hb]) (by simp), Finset.sum_mul]
    simp only [if_true]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [hw, Corner.strSeed, if_true, mul_one]
    ring
  have hfg : f * seedIns M sort pc w = (star β * ∑ t, star (w t) * w t) •
      (emptyIns (M := M) (sort := sort) (q := q) * listRight (shoreFamily M) sort pc) := by
    rw [hfe, Matrix.smul_mul, Matrix.mul_assoc, hgg, Matrix.mul_smul, smul_smul]
  have hw0 : w ≠ 0 := by
    intro h0; apply hls; funext y
    have := congrFun h0 (y, ())
    simp only [hw, Corner.strSeed, if_true, mul_one] at this
    exact this
  have hc0 : star β * ∑ t, star (w t) * w t ≠ 0 :=
    mul_ne_zero (star_ne_zero.mpr hβ0) (normSq_sum_ne_zero w hw0).1
  obtain ⟨-, hpass⟩ := lift_anchor_cut Y hL5 hR0 hL3.2.2.1 hcp.1 f (seedIns M sort pc w) hfR hfA
    (seedIns_adjLeft pc w) (seedIns_adjRight pc hcp.1 [true]) _ hc0 hfg (emptyIns_listRight_ne pc hp) hg
  have hfi : fᴴ * emptyIns (M := M) (sort := sort) (q := q) = β • g₁ := by
    rw [hfe, conjTranspose_smul, conjTranspose_mul, conjTranspose_conjTranspose, star_star, Matrix.smul_mul,
      Matrix.mul_assoc, emptyIns_iso, Matrix.mul_one]
  have hsu : seedUnitIns M sort =
      ((((∑ x, Complex.normSq (Corner.legSeed M x)) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) * β⁻¹) •
        (fᴴ * emptyIns (M := M) (sort := sort) (q := q)) := by
    rw [hfi, smul_smul, mul_assoc, inv_mul_cancel₀ hβ0, mul_one]
    ext z η
    simp only [seedUnitIns, insertVec, Matrix.of_apply, Matrix.smul_apply, hg₁e, smul_eq_mul]
    by_cases h : z.1 = η <;> simp [h]
  rw [hsu]
  exact passes_smul Y hpass _

include lxfer in
/-- **(K3) and (K4) of Lemma 15.55** at the passages of Lemma 15.39. -/
theorem fineStrings_passed {pc : (shoreFamily M).Tup sort → ℂ} (hpc : IsPlace M sort pc)
    {X : GradeZeroRange M d sort pc (fun T => bothSidesFP M xfer roots conj keep positive d sort hpc (padded T))}
    (Y : Lifted X) :
    (LiftPassesUnchanged Y [false, true] (cupMap (shoreFamily M) sort) ∧
      LiftPassesUnchanged Y [true, false] (cupMap' (shoreFamily M) sort) ∧
      anchorRule Y [false, true] [] (cap M sort) ∧ anchorRule Y [true, false] [] (cap' M sort) ∧
      (∀ y : G → ℂ, IsPlace M sort y → LiftPassesUnchanged Y realString (realUnit (shoreKindCharts M) sort y)) ∧
      (∀ (b : Bool) (pc' : G → ℂ) (hpc' : IsPlace M sort pc')
          (Pw : LiftedString (M := M) (d := d) (sort := sort) (pc := pc')
            (FP := fun T => bothSidesFP M xfer roots conj keep positive d sort hpc' (padded T)) [(b, false)])
          (P2 : LiftedString (M := M) (d := d) (sort := sort) (pc := pc')
            (FP := fun T => bothSidesFP M xfer roots conj keep positive d sort hpc' (padded T)) [(b, false), (b, false)])
          (U : Matrix (Pw.Λ.L × Pw.Λ.L) P2.Λ.L ℂ) (μl : Matrix Pw.Λ.L P2.Λ.L ℂ) (u : Matrix Pw.Λ.L G ℂ),
        IsProductLift Pw Pw P2 (stringJuxt d [(b, false)] [(b, false)]) U → IsLiftOf P2 Pw (strMul d b) μl →
        IsLiftedVector Pw (fun _ => 1) u →
        let ρ := wireRealisation M xfer roots conj keep positive d hpc' Pw
        LiftPassesUnchanged Y (realPow 1) (ρ * u) ∧
        anchorRule Y (realPow 1 ++ realPow 1) (realPow 1) (realisedProduct ρ U μl) ∧
        anchorRule Y (realPow 1) (realPow 1 ++ realPow 1) (realisedProduct ρ U μl)ᴴ ∧
        LiftPassesUnchanged Y (realPow 1 ++ realPow 1) (realisedPair ρ ρ * U * μlᴴ * u) ∧
        anchorRule Y (realPow 1 ++ realPow 1) []
          (emptyIns (M := M) (sort := sort) (q := q) * (realisedPair ρ ρ * U * μlᴴ * u)ᴴ)) ∧
      LiftPassesUnchanged Y [true] (seedUnitIns M sort)) ∧
    (∀ (b b' : Bool) (pc₁ pc₂ : G → ℂ) (hpc₁ : IsPlace M sort pc₁) (hpc₂ : IsPlace M sort pc₂)
        (Pw : LiftedString (M := M) (d := d) (sort := sort) (pc := pc₁)
          (FP := fun T => bothSidesFP M xfer roots conj keep positive d sort hpc₁ (padded T)) [(b, false)])
        (Qw : LiftedString (M := M) (d := d) (sort := sort) (pc := pc₂)
          (FP := fun T => bothSidesFP M xfer roots conj keep positive d sort hpc₂ (padded T)) [(b', false)]),
      anchorRule Y (realPow 1 ++ realPow 1) (realPow 1 ++ realPow 1)
        (realisedWireCross (wireRealisation M xfer roots conj keep positive d hpc₁ Pw)
          (wireRealisation M xfer roots conj keep positive d hpc₂ Qw)
          (liftCross Pw Qw 1 (wireRealisation M xfer roots conj keep positive d hpc₂ Qw) (placeScale pair [(b', false)]))) ∧
      ∀ T : List Bool, anchorRule Y (realPow 1 ++ T) (T ++ realPow 1)
        (realisedLegPass T (wireRealisation M xfer roots conj keep positive d hpc₁ Pw) (Pw.R T))) := by
  have hR := stringPass_capConcat M (transfer_finitePowerRays M xfer roots conj keep positive 0 0)
  have hC := colCut_capConcat_place M xfer roots conj keep positive
  have hL1 := bothSides_rule_L1 M xfer roots conj keep positive d hR hC hpc Y
  have hL3 := bothSides_rule_L3 M lxfer xfer roots conj keep positive d hpc Y
  have hL4 := rule_L4_shore lxfer xfer roots conj keep positive hpc Y
  have hL5 := bothSides_rule_L5 M lxfer xfer roots conj keep positive d hpc Y
  obtain ⟨-, -, c1, c2, c3, c4⟩ := places_cups Y (bothSidesFP M xfer roots conj keep positive d sort hpc) hL1 hL3 hL4 hL5
    (liftPassage_empty_of_place hpc Y) (realisableCentralProjection_place M xfer roots conj keep positive hpc)
    (bothSidesFP_seedHost M xfer roots conj keep positive d sort hpc).1 xfer positive
    (Nat.pos_of_ne_zero (NeZero.ne period)) conj keep
  refine ⟨⟨c1, c2, c3, c4, fun y hy => realUnit_passed_holds M xfer roots conj keep positive d lxfer hR hC sort y hy pc hpc X Y,
    fun b pc' hpc' Pw P2 U μl u hprod hμ hu =>
      wire_passedUnchanged M lxfer xfer roots conj keep positive d hpc Y b pc' hpc' Pw P2 U μl u hprod hμ hu,
    seed_passedUnchanged M lxfer xfer roots conj keep positive d hpc Y⟩, fun b b' pc₁ pc₂ hpc₁ hpc₂ Pw Qw =>
    ⟨wire_cross_anchor M lxfer xfer roots conj keep positive d hpc Y b b' pc₁ pc₂ hpc₁ hpc₂ Pw Qw,
      fun T => (wire_legPass_anchor M lxfer xfer roots conj keep positive d hpc Y b pc₁ hpc₁ Pw T).2⟩⟩

end Corner

end Concrete

end SymPlGH.Paper.Section15Steps
