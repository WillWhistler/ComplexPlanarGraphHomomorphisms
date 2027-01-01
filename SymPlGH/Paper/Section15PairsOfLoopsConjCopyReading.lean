module

public import SymPlGH.Paper.Section15PairsOfLoopsConjRefined
public import SymPlGH.Paper.Section15CentreInPairsConjCount
public import SymPlGH.Paper.Section15CentreInPairsPrimeCopyReading

/-!
# Lemma 15.66 for the conjugate `J′`: the labels over the pairs of summands in a COPY reading

The conjugate `J′ = J̄` has the object `J` and the conjugate product. At the cut of a fine cut refined by the numbered
centre, its raw product is the realization of a map `mC` of the fine cut that opens to the carrier map with the
conjugate matrix of the raw product of pairs: `m_{J′} = ρ^{-1/2} (J ⊗ J) mC J`. It agrees with the product of `J` on
`u_ij ⊗ t` for every `t` in `J` (`Refinement.map_conjPairMul_copies`: the products of `J′` and of `J` agree on the
pairs of grade zero, and the copies of the centre lie in the vacuum). So in every COPY reading of `J′` the labels lie
over the pairs of summands of the grade-zero algebra, `|Γ_a|` of them over each pair
(`lemma_15_66_labels_of_copyReading_conj`), as for `J` (`refined_copyLabels`).

Paper: Lemma 15.66.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section15Steps

open CategoryTheory MonoidalCategory Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Fine SymPlGH.Paper.Section15 SymPlGH.Evaluation.Symmetric
open SymPlGH.Evaluation.Odd.Selection SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Decision.Spaces.Pair
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
attribute [local instance] StrandComponent.positionGroup

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} {d : FineCodeData X CR CL}
  (c : FineCut d)

set_option quotPrecheck false

set_option hygiene false in
local notation "RI" => (FineCut.centreCornerAt c).refinement
  ((FineCut.centreCornerAt c).realizable (FineCut.readersRealizable _))

set_option hygiene false in
local notation "AC" => (FineCut.centreCornerAt c).centreRefinedCut
  ((FineCut.centreCornerAt c).realizable (FineCut.readersRealizable _)) (FineCut.summandBalanced c)

set_option hygiene false in
local notation "RD" => balPositiveRead (openedLetters (AC).Dl) (AC).hk

set_option hygiene false in
local notation "GL" => gradesWithLoopFull (centreCutBlocks_mem_loop (FineCut.centreCutCopiesAt c))
  (centreCut_fullLoops (FineCut.centreCutCopiesAt c))

theorem ptensor_smul_left {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞] [Preadditive 𝒞] [Linear ℂ 𝒞]
    [MonoidalPreadditive 𝒞] [MonoidalLinear ℂ 𝒞] {A B : 𝒞} (a : ℂ) (p : 𝟙_ 𝒞 ⟶ A) (q : 𝟙_ 𝒞 ⟶ B) :
    ptensor (a • p) q = a • ptensor p q := by
  have h := ptensor_smul_smul a 1 p q
  rwa [one_smul, mul_one] at h

/-- **Lemma 15.66 for the conjugate `J′`, the labels over the pairs of summands in a COPY reading**: at every fine
cut `c`, refined by the numbered centre, for a map `mC` of the fine cut opening to the carrier map with the conjugate
matrix of the raw product of pairs and realizable at the refinement, in every COPY reading of `J′` (the object `J` at
the refined cut with the product `ρ^{-1/2} (J ⊗ J) mC J` and the unit `√ρ (η ⊗ η)`), the labels are nonzero orthogonal
idempotents summing to the unit, each under exactly one pair `u_ij` of copies of the centre, `u_ij` the sum of those
under it, and `|Γ_a|` of them over each pair. -/
theorem lemma_15_66_labels_of_copyReading_conj {ρ : ℝ} (hρ : 0 < ρ)
    (h : pairsMulCut d true * (pairsMulCut d true)ᴴ = (ρ : ℂ) • pairLoopsProj d true)
    (mC : (c.strands.hostObj ⊗ c.strands.hostObj) ⊗ (c.strands.hostObj ⊗ c.strands.hostObj) ⟶
      c.strands.hostObj ⊗ c.strands.hostObj)
    (gC : (c.cHost ⊗ c.cHost) ⊗ (c.cHost ⊗ c.cHost) ⟶ c.cHost ⊗ c.cHost)
    (hgC : PassedCarrier.mat gC = entryConj (PassedCarrier.mat c.cPairMulRaw)) (hopen : c.Op mC gC)
    (hnat : (RI).B.Nat mC)
    (Xl : Type) [Fintype Xl] [DecidableEq Xl]
    (Φ : (𝟙_ (BalObj (openedLetters (AC).Dl)) ⟶ (AC).Ks.hostObj ⊗ (AC).Ks.hostObj) →ₗ[ℂ] (Xl → ℂ))
    (hΦ : IsCopyReading RD (AC).W.jUncutRange
      ((((Real.sqrt ρ : ℝ) : ℂ))⁻¹ • (((AC).W.jUncutRange ⊗ₘ (AC).W.jUncutRange) ≫ (RI).B.map mC hnat ≫
        (AC).W.jUncutRange))
      (((Real.sqrt ρ : ℝ) : ℂ) • ptensor (hostUnitState (Ks := (AC).Ks)) hostUnitState) Xl Φ) :
    CopyLabels (AC).W.jUncutRange
      ((((Real.sqrt ρ : ℝ) : ℂ))⁻¹ • (((AC).W.jUncutRange ⊗ₘ (AC).W.jUncutRange) ≫ (RI).B.map mC hnat ≫
        (AC).W.jUncutRange))
      (((Real.sqrt ρ : ℝ) : ℂ) • ptensor (hostUnitState (Ks := (AC).Ks)) hostUnitState) (copyPair ρ (AC).copy)
      (fun a => (Nat.card (GL a) : ℂ)) Xl Φ := by
  classical
  set W := (AC).W with hW
  set J := W.jUncutRange with hJ
  have hvac := (FineCut.centreCutCopiesAt c).hvac
  have hloop := (FineCut.centreCutCopiesAt c).hloop
  have hcJ := copies_pair_range W hvac hloop
  have hc : ∀ i, (AC).copy i ≫ W.V.e = (AC).copy i := fun i => by
    apply hostStateVec_injective (AC).Ks.host
    rw [hostStateVec_comp' (Ks := (AC).Ks)]
    exact hvac i
  have hJJ : J ≫ J = J := W.jUncutRange_idem
  have hm'J : ∀ s t, s ≫ J = s → t ≫ J = t →
      (ptensor s t ≫ ((((Real.sqrt ρ : ℝ) : ℂ))⁻¹ • ((J ⊗ₘ J) ≫ (RI).B.map mC hnat ≫ J))) ≫ J =
        ptensor s t ≫ ((((Real.sqrt ρ : ℝ) : ℂ))⁻¹ • ((J ⊗ₘ J) ≫ (RI).B.map mC hnat ≫ J)) := by
    intro s t _ _
    rw [Category.assoc, Linear.smul_comp, Category.assoc, Category.assoc, hJJ]
  have hagree : ∀ i j (t : 𝟙_ (BalObj (openedLetters (AC).Dl)) ⟶ (AC).Ks.hostObj ⊗ (AC).Ks.hostObj), t ≫ J = t →
      ptensor (copyPair ρ (AC).copy i j) t ≫ ((((Real.sqrt ρ : ℝ) : ℂ))⁻¹ • ((J ⊗ₘ J) ≫ (RI).B.map mC hnat ≫ J)) =
        ptensor (copyPair ρ (AC).copy i j) t ≫ ((((Real.sqrt ρ : ℝ) : ℂ))⁻¹ • rawPairMul W) := by
    intro i j t ht
    have hpt : ptensor (ptensor ((AC).copy i) ((AC).copy j)) t ≫ (J ⊗ₘ J) =
        ptensor (ptensor ((AC).copy i) ((AC).copy j)) t := by
      rw [ptensor_comp, hcJ i j, ht]
    have key := Refinement.map_conjPairMul_copies (RI) (AC).copy mC gC hgC hopen hnat hc hcJ i j t ht
    simp only [copyPair, ptensor_smul_left, Linear.comp_smul, Linear.smul_comp, rawPairMul]
    rw [← Category.assoc (ptensor _ t) (J ⊗ₘ J), hpt, ← Category.assoc (ptensor _ t) (J ⊗ₘ J), hpt,
      ← Category.assoc, key, Category.assoc]
    rfl
  obtain ⟨e, F, k1, k2, k3, k4, k5, k6⟩ := copyPairs_labels_of_agree (AC).W (AC).hostLaws (AC).hostStd
    (FineCut.centreCutCopiesAt c).hnat hvac hloop (FineCut.centreCutCopiesAt c).hvv
    (FineCut.centreCutCopiesAt c).hv1
    (centreCut_closedScalar (FineCut.centreCornerAt c)
      ((FineCut.centreCornerAt c).realizable (FineCut.readersRealizable _)) (FineCut.summandBalanced c))
    (FineCut.centreCutCopiesAt c).hlines (FineCut.centreCutCopiesAt c).hpass (AC).hk
    ((FineCut.centreCornerAt c).summand_traceCount (FineCut.readersRealizable _) (FineCut.summandBalanced c))
    (centreCutAt_copy_ne c)
    (FineCut.carriedCrossings_pairsPass ((FineCut.centreCornerAt c).realizable (FineCut.readersRealizable _))
      (FineCut.centreCornerAt c).hmin) hρ (refined_jGram_of' c h)
    ((((Real.sqrt ρ : ℝ) : ℂ))⁻¹ • ((J ⊗ₘ J) ≫ (RI).B.map mC hnat ≫ J)) hm'J hagree Xl Φ hΦ
  refine ⟨e, F, k1, k2, k3, k4, k5, fun i j a => (k6 i j a).trans ?_⟩
  dsimp only
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  norm_cast
  congr 1
  ext g
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact Iff.rfl

end SymPlGH.Paper.Section15Steps
