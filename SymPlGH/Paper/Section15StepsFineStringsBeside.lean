module

public import SymPlGH.Paper.Section15StepsLiftsAnchorBraid
public import SymPlGH.Paper.Section15StepsLiftsLetterActions
public import SymPlGH.Paper.Section15StepsLiftsStringReadoutAssoc

/-!
# Section 15.11, Lemma 15.55 ((10k)), (K6), proof: maps of strings side by side

* `besideTo`: two maps of strings side by side, `f ⊠ g = ε (f ⊗ g) ε^*`; its adjoint, unit, composition,
  associativity and actions.
* `realisedPassage_grams`: the passage of a lift through a string read through a realisation is a partial isometry
  from `E ⊠ 1` onto `1 ⊠ E`, `E` the range of the realisation.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Juxtaposed

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  (M : pair.ShoreMatrices C finite charts) {N : ℕ} {sort : Fin (N + 1) → Bool}

local notation "G" => CodeFamily.Tup (shoreFamily M) sort
local notation "K" => shoreKindCharts M

/-- **Two maps of strings side by side**, `f ⊠ g = ε (f ⊗ g) ε^*`, between the concatenations onto `U` and `V`. -/
def besideTo (S S' U : List Bool) (h : S ++ S' = U) (T T' V : List Bool) (h' : T ++ T' = V)
    (f : Matrix (G × strType q T) (G × strType q S) ℂ) (g : Matrix (G × strType q T') (G × strType q S') ℂ) :
    Matrix (G × strType q V) (G × strType q U) ℂ :=
  strConcatTo K sort T T' V h' * (f ⊗ₖ g) * (strConcatTo K sort S S' U h)ᴴ

variable {M}

theorem besideTo_adjoint (S S' U : List Bool) (h : S ++ S' = U) (T T' V : List Bool) (h' : T ++ T' = V)
    (f : Matrix (G × strType q T) (G × strType q S) ℂ) (g : Matrix (G × strType q T') (G × strType q S') ℂ) :
    (besideTo M S S' U h T T' V h' f g)ᴴ = besideTo M T T' V h' S S' U h fᴴ gᴴ := by
  unfold besideTo
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_kronecker,
    Matrix.mul_assoc]

theorem besideTo_one (S S' U : List Bool) (h : S ++ S' = U) :
    besideTo M S S' U h S S' U h (1 : Matrix (G × strType q S) (G × strType q S) ℂ)
      (1 : Matrix (G × strType q S') (G × strType q S') ℂ) = 1 := by
  unfold besideTo
  rw [Matrix.one_kronecker_one, Matrix.mul_one, strConcatTo_coisometry]

/-- The adjoint of a concatenation onto `U`, times it, is the product over `𝒩`. -/
theorem concatTo_gram_beside (S S' U : List Bool) (h : S ++ S' = U) :
    (strConcatTo K sort S S' U h)ᴴ * strConcatTo K sort S S' U h =
      balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier S)) (adjLeft (Y := strType q S') (shoreFamily M) sort) := by
  subst h
  exact strConcat_adjoint_mul_succ K sort S S'

/-- **Maps side by side compose factorwise**, when the second pair commutes with the actions at the junction. -/
theorem besideTo_mul (S S' U : List Bool) (h : S ++ S' = U) (T T' V : List Bool) (h' : T ++ T' = V)
    (W W' X : List Bool) (h'' : W ++ W' = X)
    (f : Matrix (G × strType q W) (G × strType q T) ℂ) (g : Matrix (G × strType q W') (G × strType q T') ℂ)
    (f' : Matrix (G × strType q T) (G × strType q S) ℂ) (g' : Matrix (G × strType q T') (G × strType q S') ℂ)
    (hf' : ∀ e, f' * adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier S) (Pi.single e 1) =
      adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T) (Pi.single e 1) * f')
    (hg' : ∀ e, g' * adjLeft (Y := strType q S') (shoreFamily M) sort (Pi.single e 1) =
      adjLeft (Y := strType q T') (shoreFamily M) sort (Pi.single e 1) * g') :
    besideTo M T T' V h' W W' X h'' f g * besideTo M S S' U h T T' V h' f' g' =
      besideTo M S S' U h W W' X h'' (f * f') (g * g') := by
  unfold besideTo
  have hB : balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T)) (adjLeft (Y := strType q T') (shoreFamily M) sort) *
      (f' ⊗ₖ g') = (f' ⊗ₖ g') *
      balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier S)) (adjLeft (Y := strType q S') (shoreFamily M) sort) := by
    have e1 := balanceWith_intertwine_left (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier S))
      (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T)) (adjLeft (Y := strType q S') (shoreFamily M) sort) f' hf'
    have e2 := balanceWith_intertwine_right (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T))
      (adjLeft (Y := strType q T') (shoreFamily M) sort) (adjLeft (Y := strType q S') (shoreFamily M) sort) g' hg'
    have hs : f' ⊗ₖ g' = ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ g') *
        (f' ⊗ₖ (1 : Matrix (G × strType q S') (G × strType q S') ℂ)) := by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    rw [hs, ← Matrix.mul_assoc, ← e2, Matrix.mul_assoc, ← e1, Matrix.mul_assoc]
  calc strConcatTo K sort W W' X h'' * (f ⊗ₖ g) * (strConcatTo K sort T T' V h')ᴴ *
        (strConcatTo K sort T T' V h' * (f' ⊗ₖ g') * (strConcatTo K sort S S' U h)ᴴ)
      = strConcatTo K sort W W' X h'' * (f ⊗ₖ g) *
          (((strConcatTo K sort T T' V h')ᴴ * strConcatTo K sort T T' V h') * (f' ⊗ₖ g')) *
          (strConcatTo K sort S S' U h)ᴴ := by simp only [Matrix.mul_assoc]
    _ = strConcatTo K sort W W' X h'' * ((f ⊗ₖ g) * (f' ⊗ₖ g')) *
          ((strConcatTo K sort S S' U h)ᴴ * strConcatTo K sort S S' U h * (strConcatTo K sort S S' U h)ᴴ) := by
        rw [concatTo_gram_beside, hB, ← concatTo_gram_beside S S' U h]; simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [Matrix.mul_assoc _ (strConcatTo K sort S S' U h), strConcatTo_coisometry, Matrix.mul_one,
          ← Matrix.mul_kronecker_mul]

/-- **Maps side by side commute with the two actions** when the two maps do. -/
theorem besideTo_acts (S S' : List Bool) (T T' : List Bool)
    (f : Matrix (G × strType q T) (G × strType q S) ℂ) (g : Matrix (G × strType q T') (G × strType q S') ℂ)
    (hf : ActsCommute M sort S T f) (hg : ActsCommute M sort S' T' g) :
    ActsCommute M sort (S ++ S') (T ++ T') (besideTo M S S' (S ++ S') rfl T T' (T ++ T') rfl f g) := by
  intro η
  unfold besideTo
  refine ⟨?_, ?_⟩
  · rw [Matrix.mul_assoc, strConcat_adjoint_adjLeft, ← Matrix.mul_assoc, Matrix.mul_assoc _ (f ⊗ₖ g),
      ← Matrix.mul_kronecker_mul, Matrix.mul_one, (hf η).1, ← Matrix.one_mul g, Matrix.mul_kronecker_mul,
      ← Matrix.mul_assoc, Matrix.one_mul, strConcat_adjLeft]
    simp only [Matrix.mul_assoc]
  · rw [Matrix.mul_assoc, strConcat_adjoint_adjRight, ← Matrix.mul_assoc, Matrix.mul_assoc _ (f ⊗ₖ g),
      ← Matrix.mul_kronecker_mul, Matrix.mul_one, (hg η).2, ← Matrix.one_mul f, Matrix.mul_kronecker_mul,
      ← Matrix.mul_assoc, Matrix.one_mul, strConcat_adjRight]
    simp only [Matrix.mul_assoc]


/-- **Maps side by side are associative.** -/
theorem besideTo_assoc (S₁ S₂ S₃ U₁₂ U₂₃ U : List Bool) (hU₂₃ : S₂ ++ S₃ = U₂₃) (hU₁ : S₁ ++ U₂₃ = U)
    (hU₁₂ : S₁ ++ S₂ = U₁₂) (hU₃ : U₁₂ ++ S₃ = U)
    (T₁ T₂ T₃ V₁₂ V₂₃ V : List Bool) (hV₂₃ : T₂ ++ T₃ = V₂₃) (hV₁ : T₁ ++ V₂₃ = V)
    (hV₁₂ : T₁ ++ T₂ = V₁₂) (hV₃ : V₁₂ ++ T₃ = V)
    (f : Matrix (G × strType q T₁) (G × strType q S₁) ℂ) (g : Matrix (G × strType q T₂) (G × strType q S₂) ℂ)
    (k : Matrix (G × strType q T₃) (G × strType q S₃) ℂ) :
    besideTo M S₁ U₂₃ U hU₁ T₁ V₂₃ V hV₁ f (besideTo M S₂ S₃ U₂₃ hU₂₃ T₂ T₃ V₂₃ hV₂₃ g k) =
      besideTo M U₁₂ S₃ U hU₃ V₁₂ T₃ V hV₃ (besideTo M S₁ S₂ U₁₂ hU₁₂ T₁ T₂ V₁₂ hV₁₂ f g) k := by
  unfold besideTo
  have hA := strConcatTo_assoc' (M := M) (sort := sort) T₁ T₂ T₃ V₂₃ V₁₂ V hV₂₃ hV₁ hV₁₂ hV₃
  have hA' := strConcatTo_assoc' (M := M) (sort := sort) S₁ S₂ S₃ U₂₃ U₁₂ U hU₂₃ hU₁ hU₁₂ hU₃
  have l1 : f ⊗ₖ (strConcatTo (shoreKindCharts M) sort T₂ T₃ V₂₃ hV₂₃ * (g ⊗ₖ k) *
      (strConcatTo (shoreKindCharts M) sort S₂ S₃ U₂₃ hU₂₃)ᴴ) =
      ((1 : Matrix (G × strType q T₁) (G × strType q T₁) ℂ) ⊗ₖ strConcatTo (shoreKindCharts M) sort T₂ T₃ V₂₃ hV₂₃) *
        (f ⊗ₖ (g ⊗ₖ k)) *
        ((1 : Matrix (G × strType q S₁) (G × strType q S₁) ℂ) ⊗ₖ strConcatTo (shoreKindCharts M) sort S₂ S₃ U₂₃ hU₂₃)ᴴ := by
    rw [conjTranspose_kronecker, conjTranspose_one, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_one]
  have l2 : (strConcatTo (shoreKindCharts M) sort T₁ T₂ V₁₂ hV₁₂ * (f ⊗ₖ g) *
      (strConcatTo (shoreKindCharts M) sort S₁ S₂ U₁₂ hU₁₂)ᴴ) ⊗ₖ k =
      (strConcatTo (shoreKindCharts M) sort T₁ T₂ V₁₂ hV₁₂ ⊗ₖ (1 : Matrix (G × strType q T₃) (G × strType q T₃) ℂ)) *
        ((f ⊗ₖ g) ⊗ₖ k) *
        (strConcatTo (shoreKindCharts M) sort S₁ S₂ U₁₂ hU₁₂ ⊗ₖ (1 : Matrix (G × strType q S₃) (G × strType q S₃) ℂ))ᴴ := by
    rw [conjTranspose_kronecker, conjTranspose_one, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_one]
  rw [l1, l2]
  calc strConcatTo (shoreKindCharts M) sort T₁ V₂₃ V hV₁ *
        (((1 : Matrix (G × strType q T₁) (G × strType q T₁) ℂ) ⊗ₖ strConcatTo (shoreKindCharts M) sort T₂ T₃ V₂₃ hV₂₃) *
          (f ⊗ₖ (g ⊗ₖ k)) *
          ((1 : Matrix (G × strType q S₁) (G × strType q S₁) ℂ) ⊗ₖ strConcatTo (shoreKindCharts M) sort S₂ S₃ U₂₃ hU₂₃)ᴴ) *
        (strConcatTo (shoreKindCharts M) sort S₁ U₂₃ U hU₁)ᴴ
      = (strConcatTo (shoreKindCharts M) sort T₁ V₂₃ V hV₁ *
          ((1 : Matrix (G × strType q T₁) (G × strType q T₁) ℂ) ⊗ₖ strConcatTo (shoreKindCharts M) sort T₂ T₃ V₂₃ hV₂₃)) *
          (f ⊗ₖ (g ⊗ₖ k)) *
          (strConcatTo (shoreKindCharts M) sort S₁ U₂₃ U hU₁ *
            ((1 : Matrix (G × strType q S₁) (G × strType q S₁) ℂ) ⊗ₖ
              strConcatTo (shoreKindCharts M) sort S₂ S₃ U₂₃ hU₂₃))ᴴ := by
        rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [hA, hA', kron_kron_assoc', conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
          Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id, conjTranspose_mul]
        simp only [Matrix.mul_assoc]



/-- Maps side by side commute with the two actions, on concatenations onto any strings. -/
theorem besideTo_acts' (S S' U : List Bool) (h : S ++ S' = U) (T T' V : List Bool) (h' : T ++ T' = V)
    (f : Matrix (G × strType q T) (G × strType q S) ℂ) (g : Matrix (G × strType q T') (G × strType q S') ℂ)
    (hf : ActsCommute M sort S T f) (hg : ActsCommute M sort S' T' g) :
    ActsCommute M sort U V (besideTo M S S' U h T T' V h' f g) := by
  subst h h'
  exact besideTo_acts S S' T T' f g hf hg

/-- **The passages of a lift respect maps side by side** that they respect, on concatenations onto any strings. -/
theorem besideTo_anchor {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ} {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo)
      (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
    (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) (hL1 : rule_L1 Y)
    (S S' U : List Bool) (h : S ++ S' = U) (T T' V : List Bool) (h' : T ++ T' = V)
    (f : Matrix (G × strType q T) (G × strType q S) ℂ) (g : Matrix (G × strType q T') (G × strType q S') ℂ)
    (hf : anchorRule Y S T f) (hg : anchorRule Y S' T' g)
    (hr : ∀ e, f * adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier S) (Pi.single e 1) =
      adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T) (Pi.single e 1) * f)
    (hl : ∀ e, g * adjLeft (Y := strType q S') (shoreFamily M) sort (Pi.single e 1) =
      adjLeft (Y := strType q T') (shoreFamily M) sort (Pi.single e 1) * g) :
    anchorRule Y U V (besideTo M S S' U h T T' V h' f g) := by
  subst h h'
  exact anchor_concat Y hL1 f g hf hg hr hl

section Grams

variable {pc' : CodeFamily.Tup (shoreFamily M) sort → ℂ} {Yo : Type} [Fintype Yo] [DecidableEq Yo]
  {cY : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Yo)
    (Yo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}

set_option maxHeartbeats 1600000 in
/-- **The Grams of the passage of a lift through a string, read through a realisation**: for `B = ν⁻¹ ε (1 ⊗ ρ) R (ρ^* ⊗ 1) ε^*`,
`B^* B = E ⊠ 1` and `B B^* = 1 ⊠ E`, `E = ν⁻¹ ρ ρ^*` the range of the realisation. -/
theorem realisedPassage_grams (Y : PlaceLift (M := M) (sort := sort) (pc := pc') Yo cY) {n : ℕ}
    {ρ : Matrix (G × strType q (realPow n)) Y.Λ.L ℂ} {ν : ℝ} (hρ : IsRealisation Y n ρ ν) (T : List Bool) :
    (realisedPassage Y ρ ν T)ᴴ * realisedPassage Y ρ ν T =
        besideTo M (realPow n) T (realPow n ++ T) rfl (realPow n) T (realPow n ++ T) rfl
          ((ν : ℂ)⁻¹ • (ρ * ρᴴ)) 1 ∧
      realisedPassage Y ρ ν T * (realisedPassage Y ρ ν T)ᴴ =
        besideTo M T (realPow n) (T ++ realPow n) rfl T (realPow n) (T ++ realPow n) rfl
          1 ((ν : ℂ)⁻¹ • (ρ * ρᴴ)) := by
  have hν : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hρ.1)
  have hiso := hρ.2.1
  have hc := realisation_comm hρ
  set ε := strConcat (shoreKindCharts M) sort T (realPow n) with hε
  set ε' := strConcat (shoreKindCharts M) sort (realPow n) T with hε'
  set R := Y.R T with hR
  have hgl : ∀ g, ρᴴ * adjLeft (Y := strType q (realPow n)) (shoreFamily M) sort (Pi.single g 1) * ρ =
      (ν : ℂ) • Y.Λ.bim.l (Pi.single g 1) := fun g => by
    rw [(hc _).2.1, Matrix.mul_assoc, hiso, Matrix.mul_smul, Matrix.mul_one]
  have hgr : ∀ g, ρᴴ * adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier (realPow n)) (Pi.single g 1) * ρ =
      (ν : ℂ) • Y.Λ.bim.r (Pi.single g 1) := fun g => by
    rw [(hc _).2.2.2, Matrix.mul_assoc, hiso, Matrix.mul_smul, Matrix.mul_one]
  have hBR : balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T)) Y.Λ.bim.l * R = R :=
    balance_mul_liftR Y T
  have hRB : R * balanceWith sort Y.Λ.bim.r (adjLeft (Y := strType q T) (shoreFamily M) sort) = R :=
    liftR_mul_balance Y T
  refine ⟨?_, ?_⟩
  · -- `B^* B`
    have hmid : ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ ρᴴ) * (εᴴ * ε) *
        ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ ρ) =
        (ν : ℂ) • balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T)) Y.Λ.bim.l := by
      rw [hε, strConcat_adjoint_mul_succ]
      exact balanceWith_compress_right _ _ _ ρ _ hgl
    have hout : (ρ ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)) *
        balanceWith sort Y.Λ.bim.r (adjLeft (Y := strType q T) (shoreFamily M) sort) =
        balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier (realPow n)))
          (adjLeft (Y := strType q T) (shoreFamily M) sort) * (ρ ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)) :=
      balanceWith_intertwine_left _ _ _ ρ fun g => (hρ.2.2.1 _).2
    have hXh : (((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ ρ) * R *
        (ρᴴ ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)))ᴴ =
        (ρ ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)) * Rᴴ *
          ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ ρᴴ) := by
      rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_kronecker,
        conjTranspose_conjTranspose, conjTranspose_one, Matrix.mul_assoc]
    have hs : star ((ν : ℂ)⁻¹) = (ν : ℂ)⁻¹ := by rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
    have hBdef : realisedPassage Y ρ ν T = (ν : ℂ)⁻¹ • (ε * (((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ ρ) *
        R * (ρᴴ ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ))) * ε'ᴴ) := rfl
    rw [hBdef, conjTranspose_smul, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hXh, hs]
    unfold besideTo
    calc _
        = ((ν : ℂ)⁻¹ * (ν : ℂ)⁻¹) • (ε' * (ρ ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)) *
            (Rᴴ * (((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ ρᴴ) * (εᴴ * ε) *
              ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ ρ)) * R) *
            (ρᴴ ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)) * ε'ᴴ) := by
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; simp only [Matrix.mul_assoc]
      _ = ((ν : ℂ)⁻¹ * (ν : ℂ)⁻¹ * ν) • (ε' * ((ρ ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)) *
            balanceWith sort Y.Λ.bim.r (adjLeft (Y := strType q T) (shoreFamily M) sort)) *
            (ρᴴ ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)) * ε'ᴴ) := by
          rw [hmid, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc Rᴴ, hBR, (Y.isPass T).1, Matrix.mul_smul,
            Matrix.smul_mul, Matrix.smul_mul, smul_smul]
          simp only [Matrix.mul_assoc]
      _ = ((ν : ℂ)⁻¹ * (ν : ℂ)⁻¹ * ν) • (ε' * ((ρ * ρᴴ) ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)) * ε'ᴴ) := by
          rw [hout, ← Matrix.mul_assoc ε', hε', strConcat_mul_balance', Matrix.mul_assoc _ _ (ρᴴ ⊗ₖ _),
            ← Matrix.mul_kronecker_mul, Matrix.one_mul]
      _ = _ := by
          rw [Matrix.smul_kronecker, Matrix.mul_smul, Matrix.smul_mul]
          congr 1
          field_simp
  · -- `B B^*`
    have hmid : (ρᴴ ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)) * (ε'ᴴ * ε') *
        (ρ ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)) =
        (ν : ℂ) • balanceWith sort Y.Λ.bim.r (adjLeft (Y := strType q T) (shoreFamily M) sort) := by
      rw [hε', strConcat_adjoint_mul_succ]
      exact balanceWith_compress_left _ _ _ ρ _ hgr
    have hout : ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ ρ) *
        balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T)) Y.Λ.bim.l =
        balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T))
          (adjLeft (Y := strType q (realPow n)) (shoreFamily M) sort) *
          ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ ρ) :=
      balanceWith_intertwine_right _ _ _ ρ fun g => (hρ.2.2.1 _).1
    have hXh : (((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ ρ) * R *
        (ρᴴ ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)))ᴴ =
        (ρ ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)) * Rᴴ *
          ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ ρᴴ) := by
      rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_kronecker,
        conjTranspose_conjTranspose, conjTranspose_one, Matrix.mul_assoc]
    have hs : star ((ν : ℂ)⁻¹) = (ν : ℂ)⁻¹ := by rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
    have hBdef : realisedPassage Y ρ ν T = (ν : ℂ)⁻¹ • (ε * (((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ ρ) *
        R * (ρᴴ ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ))) * ε'ᴴ) := rfl
    rw [hBdef, conjTranspose_smul, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hXh, hs]
    unfold besideTo
    calc _
        = ((ν : ℂ)⁻¹ * (ν : ℂ)⁻¹) • (ε * ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ ρ) *
            (R * ((ρᴴ ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)) * (ε'ᴴ * ε') *
              (ρ ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ))) * Rᴴ) *
            ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ ρᴴ) * εᴴ) := by
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; simp only [Matrix.mul_assoc]
      _ = ((ν : ℂ)⁻¹ * (ν : ℂ)⁻¹ * ν) • (ε * (((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ ρ) *
            balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T)) Y.Λ.bim.l) *
            ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ ρᴴ) * εᴴ) := by
          rw [hmid, Matrix.mul_smul, Matrix.smul_mul, hRB, (Y.isPass T).2.1, Matrix.mul_smul,
            Matrix.smul_mul, Matrix.smul_mul, smul_smul]
          simp only [Matrix.mul_assoc]
      _ = ((ν : ℂ)⁻¹ * (ν : ℂ)⁻¹ * ν) • (ε * ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ (ρ * ρᴴ)) * εᴴ) := by
          rw [hout, ← Matrix.mul_assoc ε, hε, strConcat_mul_balance', Matrix.mul_assoc _ _ (_ ⊗ₖ ρᴴ),
            ← Matrix.mul_kronecker_mul, Matrix.one_mul]
      _ = _ := by
          rw [Matrix.kronecker_smul, Matrix.mul_smul, Matrix.smul_mul]
          congr 1
          field_simp

end Grams

end Juxtaposed

end SymPlGH.Paper.Section15Steps
