module

public import SymPlGH.Paper.Section15CentreInPairsPrimeCopy

@[expose] public section

/-!
# Lemma 15.66 for `J′`: the labels over the pairs of summands in a COPY reading

At a cut with the strands `F_R`, `F_L` and the passage `τ : F_L F_R → F_R F_L`, the exchange of the two letters of
each factor of the pairs of host letters is `σ = τ^* ⊗ τ^*` (`hostPairExch`), an isometry. At the cut of a fine cut
refined by the numbered centre, the object `J′` with the two letters in the other order is `J` read through `σ`:
the range `σ^* J σ`, the product `(σ^* ⊗ σ^*) m_J σ`, the unit `u_J σ` and the pairs `u_ij σ` of copies of the
centre. In every COPY reading of `J′` the labels are the summands of `J′`, each over exactly one pair `(i, j)`, and
`|Γ_a|` of them over each pair (`lemma_15_66_labels_of_copyReading_prime`), as for `J`
(`refined_copyLabels`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section15

open CategoryTheory MonoidalCategory SymPlGH SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Symmetric

section Exch

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C} {R : PositiveRead D} (Ks : CutStrands R)

/-- **The exchange of the two letters of each factor of the pairs of host letters**, `τ^* ⊗ τ^*`, from
`(F_R F_L)(F_R F_L)` to `(F_L F_R)(F_L F_R)`. -/
def hostPairExch : Ks.hostObj ⊗ Ks.hostObj ⟶ (Ks.KL.A.obj ⊗ Ks.KR.A.obj) ⊗ (Ks.KL.A.obj ⊗ Ks.KR.A.obj) :=
  D.adjoint Ks.τ ⊗ₘ D.adjoint Ks.τ

/-- The exchange of the letters is an isometry: `σ σ^* = 1`. -/
theorem hostPairExch_iso : hostPairExch Ks ≫ D.adjoint (hostPairExch Ks) = 𝟙 _ := by
  have e : D.adjoint (D.adjoint Ks.τ ⊗ₘ D.adjoint Ks.τ) = Ks.τ ⊗ₘ Ks.τ := by
    rw [MonoidalCategory.tensorHom_def, D.adjoint_comp, D.adjoint_whiskerLeft, D.adjoint_whiskerRight, D.adjoint_adjoint]
    exact (MonoidalCategory.tensorHom_def' Ks.τ Ks.τ).symm
  rw [hostPairExch, e, tensorHom_comp_tensorHom, Ks.τ_unitary, tensorHom_id, id_whiskerRight]

end Exch

end SymPlGH.Paper.Section15

namespace SymPlGH.Paper.Section15Steps

open CategoryTheory MonoidalCategory Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Fine SymPlGH.Paper.Section15 SymPlGH.Evaluation.Symmetric
open SymPlGH.Evaluation.Odd.Selection SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Decision.Spaces.Pair
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
attribute [local instance] StrandComponent.positionGroup

section RefinedCut

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} {d : FineCodeData X CR CL}
  (c : FineCut d)

set_option quotPrecheck false

set_option hygiene false in
local notation "AC" => (FineCut.centreCornerAt c).centreRefinedCut
  ((FineCut.centreCornerAt c).realizable (FineCut.readersRealizable _)) (FineCut.summandBalanced c)

set_option hygiene false in
local notation "RD" => balPositiveRead (openedLetters (AC).Dl) (AC).hk

set_option hygiene false in
local notation "GL" => gradesWithLoopFull (centreCutBlocks_mem_loop (FineCut.centreCutCopiesAt c))
  (centreCut_fullLoops (FineCut.centreCutCopiesAt c))

/-- **The labels of `J` over the pairs of summands at the refined cut, in every COPY reading** (Lemma 15.66):
`refined_copyPairs_labels` with the count `|Γ_a|`. -/
theorem refined_copyLabels {ρ : ℝ} (hρ : 0 < ρ)
    (h : pairsMulCut d true * (pairsMulCut d true)ᴴ = (ρ : ℂ) • pairLoopsProj d true)
    (Xl : Type) [Fintype Xl] [DecidableEq Xl]
    (Φ : (𝟙_ (BalObj (openedLetters (AC).Dl)) ⟶ (AC).Ks.hostObj ⊗ (AC).Ks.hostObj) →ₗ[ℂ] (Xl → ℂ))
    (hΦ : IsCopyReading RD (AC).W.jUncutRange ((((Real.sqrt ρ : ℝ) : ℂ))⁻¹ • rawPairMul (AC).W)
      (((Real.sqrt ρ : ℝ) : ℂ) • ptensor (hostUnitState (Ks := (AC).Ks)) hostUnitState) Xl Φ) :
    CopyLabels (AC).W.jUncutRange ((((Real.sqrt ρ : ℝ) : ℂ))⁻¹ • rawPairMul (AC).W)
      (((Real.sqrt ρ : ℝ) : ℂ) • ptensor (hostUnitState (Ks := (AC).Ks)) hostUnitState) (copyPair ρ (AC).copy)
      (fun a => (Nat.card (GL a) : ℂ)) Xl Φ := by
  classical
  obtain ⟨h1, h2, h3, h4⟩ := hΦ
  obtain ⟨e, F, k1, k2, k3, k4, k5, k6⟩ := refined_copyPairs_labels c hρ h Xl Φ h1 h2 h3 h4
  refine ⟨e, F, k1, k2, k3, k4, k5, fun i j a => (k6 i j a).trans ?_⟩
  dsimp only
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  norm_cast
  congr 1
  ext g
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact Iff.rfl

end RefinedCut

section Prime

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Codes

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : SymPlGH.Evaluation.Odd.Record.FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  {pc : (shoreFamily M).Tup bundleSort → ℂ}

set_option quotPrecheck false

set_option hygiene false in
local notation "AC" => (FineCut.centreCornerAt c).centreRefinedCut
  ((FineCut.centreCornerAt c).realizable (FineCut.readersRealizable _)) (FineCut.summandBalanced c)

set_option hygiene false in
local notation "DG" => BalObj.monoidalDagger (openedLetters (AC).Dl)

set_option hygiene false in
local notation "RD" => balPositiveRead (openedLetters (AC).Dl) (AC).hk

set_option hygiene false in
local notation "σJ" => hostPairExch (AC).Ks

set_option hygiene false in
local notation "ρJ'" => pairLoopsScale M xfer roots conj keep positive d hpc false

set_option hygiene false in
local notation "GL" => gradesWithLoopFull (centreCutBlocks_mem_loop (FineCut.centreCutCopiesAt c))
  (centreCut_fullLoops (FineCut.centreCutCopiesAt c))

/-- **Lemma 15.66 for `J′`, the labels over the pairs of summands in a COPY reading**: at every fine cut `c`, refined
by the numbered centre, `J′` is `J` read through the exchange `σ = τ^* ⊗ τ^*` of the two letters of each factor:
the range `σ^* J σ`, the product `(σ^* ⊗ σ^*) m_{J′} σ` with `m_{J′} = ρ_{J′}^{-1/2}(2)`, the unit
`√ρ_{J′} (η ⊗ η) σ` and the pairs `u_ij σ`, `u_ij = √ρ_{J′} (c_i ⊗ c_j)`, `ρ_{J′}` the scale of `J′`. In every COPY
reading of `J′` the states read as the labels are the summands of `J′`: nonzero orthogonal idempotents summing to the
unit, each under exactly one `u_ij σ`, `u_ij σ` the sum of those under it, and `|Γ_a|` of them over each pair, for
every summand `a`. -/
theorem lemma_15_66_labels_of_copyReading_prime_core (hpc : IsPlace M bundleSort pc) (c : FineCut d)
    (Xl : Type) [Fintype Xl] [DecidableEq Xl]
    (Φ : (𝟙_ (BalObj (openedLetters (AC).Dl)) ⟶ ((AC).Ks.KL.A.obj ⊗ (AC).Ks.KR.A.obj) ⊗
      ((AC).Ks.KL.A.obj ⊗ (AC).Ks.KR.A.obj)) →ₗ[ℂ] (Xl → ℂ))
    (hΦ : IsCopyReading RD (conjRange (D := DG) σJ (AC).W.jUncutRange)
      (conjMul (D := DG) σJ ((((Real.sqrt ρJ' : ℝ) : ℂ))⁻¹ • rawPairMul (AC).W))
      ((((Real.sqrt ρJ' : ℝ) : ℂ) • ptensor (hostUnitState (Ks := (AC).Ks)) hostUnitState) ≫ σJ) Xl Φ) :
    CopyLabels (conjRange (D := DG) σJ (AC).W.jUncutRange)
      (conjMul (D := DG) σJ ((((Real.sqrt ρJ' : ℝ) : ℂ))⁻¹ • rawPairMul (AC).W))
      ((((Real.sqrt ρJ' : ℝ) : ℂ) • ptensor (hostUnitState (Ks := (AC).Ks)) hostUnitState) ≫ σJ)
      (fun i j => copyPair ρJ' (AC).copy i j ≫ σJ) (fun a => (Nat.card (GL a) : ℂ)) Xl Φ := by
  have e := pairLoopsScale_false M xfer roots conj keep positive d hpc
  have hρ := pairLoopsScale_pos M xfer roots conj keep positive d hpc true
  have hG := pairLoopsScale_gram M xfer roots conj keep positive d hpc true
  rw [e] at hΦ ⊢
  exact copyLabels_of_conj (hostPairExch_iso (AC).Ks) (refined_copyLabels c hρ hG) Xl Φ hΦ

end Prime

end SymPlGH.Paper.Section15Steps
