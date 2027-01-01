module

public import SymPlGH.Paper.Section15StepsLiftsCrossSingle
public import SymPlGH.Paper.Section15StepsLiftsRealUnitPass
public import SymPlGH.Paper.Section15StepsLiftsLiftedUnitProduct

/-!
# Section 15.11, Lemma 15.47, proof of (15.umult): the anchor rule for the lifted product

For the lift `P` of a single wire with a realisation `ρ` that carries its lifted unit to a positive multiple of
the realised unit, the lifted product read through the realisations, `f = ρ μl ρ_{PP}^*`, carries the
insertion `g = 𝗎_c ⊗_𝒩 𝗎_c` of two realised units to a positive multiple of the realised unit cut by the range of
`ρ`, because `μ^♮(u_P ⊗_𝒩 u_P) = u_P`. A lift of grade zero passes both, so the anchor rule (L5) applies.

* `concatMaps_listRight`: the product over `𝒩` of two maps of bimodules commutes with the right action.
* `realProd_comm`: `ρ_{PP}^*` carries the two actions.
* `realisedProduct_mul_units`: `f g = (ν² / c) ν⁻¹ ρ ρ^* 𝗎_c`.
* `anchor_product_of_L5`: the anchor rule for `f`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Shores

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

/-- **The product over `𝒩` of two maps of bimodules out of `𝒩` commutes with the right action.** -/
theorem concatMaps_listRight {T₁ T₂ : List Bool} (g₁ : Matrix (G × strType q T₁) G ℂ)
    (g₂ : Matrix (G × strType q T₂) G ℂ)
    (hr₁ : ∀ η, g₁ * listRight (shoreFamily M) sort η =
      adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T₁) η * g₁)
    (hl₂ : ∀ η, g₂ * listLeft (shoreFamily M) sort η = adjLeft (shoreFamily M) sort η * g₂)
    (hr₂ : ∀ η, g₂ * listRight (shoreFamily M) sort η =
      adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T₂) η * g₂) (η : G → ℂ) :
    concatMaps g₁ g₂ * listRight (shoreFamily M) sort η =
      adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier (T₁ ++ T₂)) η * concatMaps g₁ g₂ := by
  rw [concatMaps_eq]
  set w := g₂ *ᵥ (shoreFamily M).frameUnit sort with hw
  have hones : ∀ θ : G → ℂ, listLeft (shoreFamily M) sort θ *ᵥ (shoreFamily M).frameUnit sort = θ ∧
      listRight (shoreFamily M) sort θ *ᵥ (shoreFamily M).frameUnit sort = θ := by
    intro θ
    refine ⟨funext fun z => ?_, funext fun z => ?_⟩
    · simp only [Matrix.mulVec, dotProduct, CodeFamily.frameUnit, mul_one]; exact listLeft_rowSum sort θ z
    · simp only [Matrix.mulVec, dotProduct, CodeFamily.frameUnit, mul_one]; exact listRight_rowSum sort θ z
  have hw' : adjLeft (shoreFamily M) sort η *ᵥ w = adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T₂) η *ᵥ w := by
    rw [hw, Matrix.mulVec_mulVec, ← hl₂, Matrix.mulVec_mulVec, ← hr₂, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      (hones η).1, (hones η).2]
  have hcol : ∀ A : Matrix (G × strType q T₂) (G × strType q T₂) ℂ,
      A * (Matrix.of fun c (_ : Unit) => w c) = Matrix.of fun c (_ : Unit) => (A *ᵥ w) c := by
    intro A; ext c u; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have hι : (Matrix.of fun (p : G × Unit) (θ : G) => if p.1 = θ then (1 : ℂ) else 0) * listRight (shoreFamily M) sort η =
      (listRight (shoreFamily M) sort η ⊗ₖ (1 : Matrix Unit Unit ℂ)) *
        Matrix.of fun (p : G × Unit) (θ : G) => if p.1 = θ then (1 : ℂ) else 0 := by
    ext ⟨g, u⟩ g'
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply]
  rw [Matrix.mul_assoc, Matrix.mul_assoc, hι,
    ← Matrix.mul_assoc (g₁ ⊗ₖ (Matrix.of fun c (_ : Unit) => w c)), ← Matrix.mul_kronecker_mul, Matrix.mul_one, hr₁,
    show (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T₁) η * g₁) ⊗ₖ
        (Matrix.of fun c (_ : Unit) => w c) =
      (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T₁) η ⊗ₖ
        (1 : Matrix (G × strType q T₂) (G × strType q T₂) ℂ)) * (g₁ ⊗ₖ (Matrix.of fun c (_ : Unit) => w c)) by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul],
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← strConcat_balance]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc ((1 : Matrix (G × strType q T₁) (G × strType q T₁) ℂ) ⊗ₖ adjLeft (shoreFamily M) sort η),
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, hcol, hw', ← hcol,
    show g₁ ⊗ₖ (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T₂) η *
        Matrix.of fun c (_ : Unit) => w c) =
      ((1 : Matrix (G × strType q T₁) (G × strType q T₁) ℂ) ⊗ₖ
        adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T₂) η) *
        (g₁ ⊗ₖ (Matrix.of fun c (_ : Unit) => w c)) by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]]
  simp only [← Matrix.mul_assoc]
  rw [strConcat_adjRight]

/-- At a place, the list algebra has a basis point. -/
theorem nonempty_tup_of_place (hpc : IsPlace M sort pc) : Nonempty G := by
  obtain ⟨lnum, rnum, hl, hr, a, b, -, -, -⟩ := hpc
  have hX : ∀ s : Bool, Nonempty ((shoreFamily M).X s) := by
    intro s
    cases s
    · exact ⟨hl ▸ a⟩
    · exact ⟨hr ▸ b⟩
  exact ⟨fun i => Classical.choice (hX (sort i))⟩

/-- **A lifted unit is not zero**, at a place: its padding is the insertion of `𝟙` into the leg `M ≠ 0`. -/
theorem liftedVector_ne_zero (hpc : IsPlace M sort pc) (Pw : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX)
    [Nonempty Xo] (ul : Matrix Pw.Λ.L G ℂ) (hul : IsLiftedVector Pw (fun _ => 1) ul) : ul ≠ 0 := by
  intro h0
  obtain ⟨e⟩ := nonempty_tup_of_place hpc
  obtain ⟨-, -, htr, -, -⟩ := isPlace_legs hpc
  have hφ := hul.2.1
  rw [h0, Matrix.kronecker_zero, Matrix.zero_mul, Matrix.zero_mul] at hφ
  have k := congrArg (fun A => (Pw.Λ.φ)ᴴ * A) hφ
  simp only [Matrix.mul_zero, ← Matrix.mul_assoc] at k
  rw [Pw.Λ.φ_source, Matrix.zero_mul] at k
  have hP : legMs (q := q) sort pc = 0 := by
    ext m m'
    obtain ⟨x⟩ := ‹Nonempty Xo›
    have := congrFun (congrFun k (x, m)) m'
    erw [WordOpening.one_kronecker_mul_apply] at this
    simp only [Matrix.of_apply, mul_ite, mul_one, mul_zero, Fintype.sum_ite_eq', Matrix.zero_apply] at this
    exact this
  have := htr e
  rw [hP, Matrix.zero_mul, Matrix.trace_zero] at this
  exact shore_size_ne_zero M this.symm

set_option maxHeartbeats 3200000 in
/-- **The anchor rule for the lifted product** (Lemma 15.47, proof of (15.umult)): by (L5) for the lift of `Y`, with
`g = 𝗎_c ⊗_𝒩 𝗎_c`, which the lift passes by (L1), and `f g` a nonzero multiple of the realised unit cut by the
range of `ρ`, which it passes by (L4), `f = ρ μl ρ_{PP}^*` being realisable. -/
theorem anchor_product_of_L5 (Y : PlaceLift (M := M) (sort := sort) (pc := pc') Yo cY) (hL1 : rule_L1 Y)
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
    anchorRule Y (realPow 1 ++ realPow 1) (realPow 1) (ρ * μl * (realProd (Pw := Pw) (P2 := P2) ρ U)ᴴ) := by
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
    (fun η => (adjLeft_star (shoreFamily M) sort η).imp fun _ h => by exact h.2) η).2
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
  exact (hL5 _ _ _ g hfr hAC hgL hgR hfg0 hgp hfgp).1

end Shores

section Statements

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {d : FineCodeData M.X charts.right charts.left} {N : ℕ}
  {sort : Fin N → Bool} {pc pc' : CodeFamily.Tup (shoreFamily M) sort → ℂ}
  {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)}
  {FP' : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc' (padded T)}

local notation "G" => CodeFamily.Tup (shoreFamily M) sort

theorem strMul_mulVec_ones (b : Bool) : strMul d b *ᵥ (fun _ => (1 : ℂ)) = fun _ => 1 := by
  funext x
  obtain ⟨x₁, u⟩ := x
  simp only [strMul, stringWireCons, Equiv.refl_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, mul_one]
  change ∑ y : fineWire d b × (fineWire d b × Unit), (if x₁ = y.1 ∧ x₁ = y.2.1 then (1 : ℂ) else 0) = 1
  rw [Fintype.sum_prod_type, Finset.sum_eq_single x₁ (fun y _ hy => by
    refine Finset.sum_eq_zero fun z _ => ?_
    rw [if_neg (fun h => hy h.1.symm)]) (by simp)]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single x₁ (fun y _ hy => by
    refine Finset.sum_eq_zero fun z _ => ?_
    rw [if_neg (fun h => hy h.2.symm)]) (by simp)]
  simp

theorem stringJuxt_adjoint_mulVec_ones (L L' : List FineLetter) :
    (stringJuxt d L L')ᴴ *ᵥ (fun _ => (1 : ℂ)) = fun _ => 1 := by
  funext y
  simp [stringJuxt, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, apply_ite star]

/-- **Lemma 15.47, second part, from the rules of the lift of `Y`**: (L1), (L4), the anchor rule (L5), the passage
through the empty string, the realised unit `𝗎_c` passed unchanged, the lifted unit of `Y` passing the string, and
the realisability of the lifted product read through the realisations. -/
theorem liftCross_single_of_L5 {X' : GradeZeroRange M d sort pc' FP'} (Y : Lifted X') (b : Bool)
    (Pw : LiftedString (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) [(b, false)])
    (P2 : LiftedString (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) [(b, false), (b, false)])
    (U : Matrix (Pw.Λ.L × Pw.Λ.L) P2.Λ.L ℂ) (μl : Matrix Pw.Λ.L P2.Λ.L ℂ) (ul : Matrix Pw.Λ.L G ℂ)
    (ρ : Matrix (G × strType q (realPow 1)) Pw.Λ.L ℂ) (ν : ℝ) (hpc : IsPlace M sort pc)
    (hL1 : rule_L1 Y) (hL4 : rule_L4 Y) (hL5 : rule_L5 Y) (hR0 : liftPassage_empty_statement Y)
    (hunit : LiftPassesUnchanged Y (realPow 1) (realUnitPow M sort pc 1))
    (hvec : ∀ uY, IsLiftedVector Y (X'.inclᴴ *ᵥ fun _ => 1) uY → LiftedVectorPasses Y uY (realPow 1))
    (hfr : (shoreKindCharts M).Realisable sort (realPow 1 ++ realPow 1) (realPow 1)
      (ρ * μl * (realProd (Pw := Pw) (P2 := P2) ρ U)ᴴ)) :
    liftCross_single_statement Y b Pw P2 U μl ul ρ ν := by
  intro hreal hprod hμ hul
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := by
    obtain ⟨lnum, -⟩ := hpc
    exact ⟨N - 1, by have := lnum.isLt; omega⟩
  haveI : Nonempty (stringWire d [(b, false)]) := ⟨((FineCodeData.nonempty d b).some, ())⟩
  have hanc := anchor_product_of_L5 Y hL1 hL4 hL5 hR0 hpc Pw P2 _ U (strMul d b) μl hprod hμ
    (strMul_mulVec_ones b) (stringJuxt_adjoint_mulVec_ones _ _) ul hul ρ ν hreal hunit hfr
  exact liftCross_single_of_rules Y b Pw P2 U μl ul ρ ν hpc hL1 hL4 hunit hvec hanc hreal hprod hμ hul

end Statements

end SymPlGH.Paper.Section15Steps
