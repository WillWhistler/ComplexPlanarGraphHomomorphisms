module

public import SymPlGH.Paper.Section15StepsLiftsCrossLaws
public import SymPlGH.Paper.Section15StepsLiftsPassingGen

/-!
# Section 15.11, group D8: the algebra of the passage of one lift through another (Lemma 15.47)

The passage `c_{X,Y} = ν⁻¹ (ρ^* ⊗ 1) R (1 ⊗ ρ)` of a lift through another is the passage `R` of the first
lift through the string of the second, compressed by the realisation `ρ` of the second. This file proves
its laws from those of `R` and `ρ`:

* `realisation_adjoint_comm`: an isometry up to `ν` that intertwines two families of maps, the first
  closed under adjoints, has its range projection commuting with the first family, and its adjoint
  intertwines them too.
* `balanceWith_compress_right`, `balanceWith_compress_left`, `balanceWith_intertwine_right`: products
  over the list algebra compressed or carried by such a map.
* `mul_balance_of_gram`: a map `R` with `R^* R = B`, `B` idempotent, satisfies `R B = R`.
* `cross_laws`: `c^* c` and `c c^*` are the two balancing projections, `c` commutes with the two
  actions, and `R (1 ⊗ ρ) B = (ρ ⊗ 1) c` (Lemma 15.47, first part, the algebra).
* `liftCross_lawsGen`: the same for the lifts of the shores, from (L4) and a realisation.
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

section Shores

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {K : KindCharts (FramedCyclicPresentation.localPalette D period) (shoreFamily M) q} {N : ℕ} {sort : Fin N → Bool}

/-- **A realisation commutes with the two actions in both directions**: its range projection
`ν⁻¹ ρ ρ^*` commutes with the two actions of `𝒩` on `𝒩 ⊗ T`, and `ρ^*` intertwines them with the actions
on the lift. -/
theorem realisation_commGen {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ} {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo)
      (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
    {Y : PlaceLiftGen (K := K) (pc := pc) Xo cX} {n : ℕ}
    {ρ : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q (realPow n)) Y.Λ.L ℂ} {ν : ℝ}
    (h : IsRealisationGen (K := K) Y n ρ ν) (η : CodeFamily.Tup (shoreFamily M) sort → ℂ) :
    ((ν : ℂ)⁻¹ • (ρ * ρᴴ)) * adjLeft (shoreFamily M) sort η =
        adjLeft (shoreFamily M) sort η * ((ν : ℂ)⁻¹ • (ρ * ρᴴ)) ∧
      ρᴴ * adjLeft (shoreFamily M) sort η = Y.Λ.bim.l η * ρᴴ ∧
      ((ν : ℂ)⁻¹ • (ρ * ρᴴ)) * adjRight (shoreFamily M) sort (K.strCarrier (realPow n)) η =
        adjRight (shoreFamily M) sort (K.strCarrier (realPow n)) η * ((ν : ℂ)⁻¹ • (ρ * ρᴴ)) ∧
      ρᴴ * adjRight (shoreFamily M) sort (K.strCarrier (realPow n)) η = Y.Λ.bim.r η * ρᴴ := by
  obtain ⟨hν, hiso, hact, -⟩ := h
  have hν0 : ν ≠ 0 := ne_of_gt hν
  have hl := realisation_adjoint_comm ρ ν hν0 hiso (adjLeft (Y := strType q (realPow n)) (shoreFamily M) sort)
    Y.Λ.bim.l (fun η => (hact η).1) (fun η => (adjLeft_star (shoreFamily M) sort η).imp fun _ h => by exact h.2) η
  have hr := realisation_adjoint_comm ρ ν hν0 hiso
    (adjRight (shoreFamily M) sort (K.strCarrier (realPow n))) Y.Λ.bim.r
    (fun η => (hact η).2) (fun η => adjRight_star sort _ η) η
  exact ⟨hl.1, hl.2, hr.1, hr.2⟩

/-- **The passage of a lift commutes with the range projection of a realisation** (by (L4)). -/
theorem relRule_realisationGen {pc pc' : CodeFamily.Tup (shoreFamily M) sort → ℂ} {Xo Yo : Type} [Fintype Xo]
    [DecidableEq Xo] [Fintype Yo] [DecidableEq Yo]
    {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo)
      (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
    {cY : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Yo)
      (Yo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
    {Y₁ : PlaceLiftGen (K := K) (pc := pc) Xo cX} {Y₂ : PlaceLiftGen (K := K) (pc := pc') Yo cY} (hL4 : rule_L4Gen (K := K) Y₁) {n : ℕ}
    {ρ : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q (realPow n)) Y₂.Λ.L ℂ} {ν : ℝ}
    (h : IsRealisationGen (K := K) Y₂ n ρ ν) : relRuleGen (K := K) Y₁ (realPow n) ((ν : ℂ)⁻¹ • (ρ * ρᴴ)) :=
  hL4 _ _ h.2.2.2 (realisation_idem ρ ν (ne_of_gt h.1) h.2.1)
    (fun η => ⟨(realisation_commGen (K := K) h η).1, (realisation_commGen (K := K) h η).2.2.1⟩)

/-- **Lemma 15.47, first part, the laws of `c_{X,Y}`**: for a lift `Y₁` with (L4) and a realisation `ρ`
of a second lift `Y₂`, the passage `c_{X,Y}` is a partial isometry from `X^♮ ⊗_𝒩 Y^♮` onto
`Y^♮ ⊗_𝒩 X^♮` that commutes with the two actions, with `R_{X,T_Y} (1 ⊗ ρ_Y) = (ρ_Y ⊗ 1) c_{X,Y}` on
`X^♮ ⊗_𝒩 Y^♮`. -/
theorem liftCross_lawsGen {pc pc' : CodeFamily.Tup (shoreFamily M) sort → ℂ} {Xo Yo : Type} [Fintype Xo]
    [DecidableEq Xo] [Fintype Yo] [DecidableEq Yo]
    {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo)
      (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
    {cY : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Yo)
      (Yo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
    (Y₁ : PlaceLiftGen (K := K) (pc := pc) Xo cX) (Y₂ : PlaceLiftGen (K := K) (pc := pc') Yo cY) (hL4 : rule_L4Gen (K := K) Y₁) (n : ℕ)
    (ρ : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q (realPow n)) Y₂.Λ.L ℂ) (ν : ℝ)
    (h : IsRealisationGen (K := K) Y₂ n ρ ν) :
    let c := liftCrossGen (K := K) Y₁ Y₂ n ρ ν
    cᴴ * c = balanceWith sort Y₁.Λ.bim.r Y₂.Λ.bim.l ∧ c * cᴴ = balanceWith sort Y₂.Λ.bim.r Y₁.Λ.bim.l ∧
    (∀ η, c * (Y₁.Λ.bim.l η ⊗ₖ (1 : Matrix Y₂.Λ.L Y₂.Λ.L ℂ)) = (Y₂.Λ.bim.l η ⊗ₖ (1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ)) * c ∧
      c * ((1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ) ⊗ₖ Y₂.Λ.bim.r η) = ((1 : Matrix Y₂.Λ.L Y₂.Λ.L ℂ) ⊗ₖ Y₁.Λ.bim.r η) * c) ∧
    Y₁.R (realPow n) * ((1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ) ⊗ₖ ρ) * balanceWith sort Y₁.Λ.bim.r Y₂.Λ.bim.l =
      (ρ ⊗ₖ (1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ)) * c := by
  obtain ⟨hRR, hRR', hRl, hRr, -⟩ := Y₁.isPass (realPow n)
  exact cross_laws Y₁.Λ.bim.l Y₁.Λ.bim.r Y₂.Λ.bim.l Y₂.Λ.bim.r (adjLeft (shoreFamily M) sort)
    (adjRight (shoreFamily M) sort (K.strCarrier (realPow n))) Y₁.Λ.bim.isRightActionOf
    isLeftActionOf_adjLeft (Y₁.R (realPow n)) ρ ν (ne_of_gt h.1) hRR hRR' hRl hRr (relRule_realisationGen (K := K) hL4 h)
    h.2.1 (fun η => (h.2.2.1 η).1) (fun η => (h.2.2.1 η).2) (fun η => (realisation_commGen (K := K) h η).2.1)
    (fun η => (realisation_commGen (K := K) h η).2.2.2)

/-- **Lemma 15.49, naturality in the first argument, the algebra**: a map `f^♮ : X^♮ → X₁^♮` that commutes
with the passages through every string commutes with the passages through a second lift,
`c_{X₁,Y} (f^♮ ⊗ 1) = (1 ⊗ f^♮) c_{X,Y}`. -/
theorem liftCross_natural_leftGen {pc pc' : CodeFamily.Tup (shoreFamily M) sort → ℂ} {Xo Xo₁ Yo : Type} [Fintype Xo]
    [DecidableEq Xo] [Fintype Xo₁] [DecidableEq Xo₁] [Fintype Yo] [DecidableEq Yo]
    {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo)
      (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
    {cX₁ : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo₁)
      (Xo₁ × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
    {cY : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Yo)
      (Yo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
    (Y : PlaceLiftGen (K := K) (pc := pc) Xo cX) (Y₁ : PlaceLiftGen (K := K) (pc := pc) Xo₁ cX₁) (Y₂ : PlaceLiftGen (K := K) (pc := pc') Yo cY)
    (fl : Matrix Y₁.Λ.L Y.Λ.L ℂ)
    (hcomm : ∀ T, Y₁.R T * (fl ⊗ₖ (1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q T)
      (CodeFamily.Tup (shoreFamily M) sort × strType q T) ℂ)) =
      ((1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q T)
        (CodeFamily.Tup (shoreFamily M) sort × strType q T) ℂ) ⊗ₖ fl) * Y.R T)
    (n : ℕ) (ρ : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q (realPow n)) Y₂.Λ.L ℂ) (ν : ℝ) :
    liftCrossGen (K := K) Y₁ Y₂ n ρ ν * (fl ⊗ₖ (1 : Matrix Y₂.Λ.L Y₂.Λ.L ℂ)) =
      ((1 : Matrix Y₂.Λ.L Y₂.Λ.L ℂ) ⊗ₖ fl) * liftCrossGen (K := K) Y Y₂ n ρ ν := by
  simp only [liftCrossGen, Matrix.smul_mul, Matrix.mul_smul]
  congr 1
  rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    show fl ⊗ₖ ρ = (fl ⊗ₖ (1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q (realPow n))
      (CodeFamily.Tup (shoreFamily M) sort × strType q (realPow n)) ℂ)) * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ ρ) by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul],
    ← Matrix.mul_assoc, Matrix.mul_assoc _ (Y₁.R (realPow n)), hcomm, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one,
    show ρᴴ ⊗ₖ fl = ((1 : Matrix Y₂.Λ.L Y₂.Λ.L ℂ) ⊗ₖ fl) * (ρᴴ ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]]
  simp only [Matrix.mul_assoc]

/-- **Lemma 15.49, naturality in the first argument**, for maps of `𝔉₀` and (L2). -/
theorem liftCross_natural_left_of_L2Gen {d : FineCodeData M.X charts.right charts.left}
    {pc pc' : CodeFamily.Tup (shoreFamily M) sort → ℂ}
    {FP : ∀ T : List Bool, FinePasses K sort (shoreFineWires M d) pc (padded T)}
    {FP' : ∀ T : List Bool, FinePasses K sort (shoreFineWires M d) pc' (padded T)}
    {X X₁ : GradeZeroRangeGen M K d sort pc FP} {X' : GradeZeroRangeGen M K d sort pc' FP'}
    (Y : LiftedGen (K := K) X) (Y₁ : LiftedGen (K := K) X₁) (Y₂ : LiftedGen (K := K) X') (hL2 : rule_L2Gen (K := K) Y Y₁) (f : Matrix X₁.Xo X.Xo ℂ)
    (fl : Matrix Y₁.Λ.L Y.Λ.L ℂ) (hf : F0MapGen (K := K) X X₁ f) (hfl : IsLiftOfGen (K := K) Y Y₁ f fl) (n : ℕ)
    (ρ : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q (realPow n)) Y₂.Λ.L ℂ) (ν : ℝ) :
    liftCrossGen (K := K) Y₁ Y₂ n ρ ν * (fl ⊗ₖ (1 : Matrix Y₂.Λ.L Y₂.Λ.L ℂ)) =
      ((1 : Matrix Y₂.Λ.L Y₂.Λ.L ℂ) ⊗ₖ fl) * liftCrossGen (K := K) Y Y₂ n ρ ν :=
  liftCross_natural_leftGen (K := K) Y Y₁ Y₂ fl (hL2.2.2 f fl hf hfl) n ρ ν

end Shores

end SymPlGH.Paper.Section15Steps
