module

public import SymPlGH.Paper.Section15StepsLiftsContractionColumnPhiPasses
public import SymPlGH.Paper.Section15StepsLiftsContractionColumnReduce

/-!
# Section 15.11, Lemma 15.42 (8a) for the passages through the mirror strings

For nonempty mirror strings `S = S₀ b` and `S' = b' S₁`, the passages through `S Vᵛ` and `V S'` are glued from
`S`, the transfer wire and `Vᵛ`, and from `V`, the transfer wire and `S'` (Lemma 15.39, 7g (iii)). By the
contraction identity (15.contraction) `ε_{S,S'} (Θ_{S,Vᵛ} ⊗ Θ_{V,S'}) = Θ_{S,S'} (1 ⊗ Φ ⊗ 1) R`, the gluing map
`Θ_{S,S'}` commuting with the passages and the middle map `Φ` passed by them, the contraction `ε_{S,S'}` is passed by
the passages.

* `midMap_commutes`: the middle map `(1 ⊗ Φ ⊗ 1) R` is passed by the passages;
* `stringPass_capConcatColumn`: **(8a) for the passages through the mirror strings**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps.Corner

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Codes SymPlGH.TwoSorted
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite charts) (k : ℕ) (r : Fin k)

/-- **The middle map of the contraction identity is passed by the passages**: `R` regroups the factors and `Φ`
commutes with the passages. -/
theorem midMap_commutes (hfin : FinitePowerRays (transportedProjection (transferAmbPassC M k) (transferRangeProjC M k r)))
    (hk : 0 < k) (S₀ : List Bool) (b b' : Bool) (S₁ : List Bool) :
    CommutesPass (successiveCarrierPassage
        (successiveCarrierPassage (successiveCarrierPassage (stringPassColumn M k r (S₀ ++ [b])) (transferPassC M k r))
          (stringPassColumn M k r [false]))
        (successiveCarrierPassage (successiveCarrierPassage (stringPassColumn M k r [true]) (transferPassC M k r))
          (stringPassColumn M k r (b' :: S₁))))
      (successiveCarrierPassage (successiveCarrierPassage (stringPassColumn M k r (S₀ ++ [b])) (transferPassC M k r))
        (stringPassColumn M k r (b' :: S₁))) (midMap M k r S₀ b b' S₁) := by
  rw [midMap, midRegroup_eq_chain]
  exact (regroupChain_commutes _ _ _ _ _).passComp
    (((CommutesPass.passOne).passKron (middleMap_commutes M k r hfin hk)).passKron CommutesPass.passOne)

/-- **(8a) for the passages through the mirror strings** (Lemma 15.42): for nonempty mirror strings `S`, `S'`, the
contraction `ε_{S,S'}` at the place commutes with the passages, `c_{S S'} (1 ⊗ ε) = (ε ⊗ 1) c_{S Vᵛ, V S'}`. -/
theorem stringPass_capConcatColumn
    (hfinC : FinitePowerRays (transportedProjection (transferAmbPassC M k) (transferRangeProjC M k r)))
    (hk : 0 < k) :
    CapConcatPasses M (mirrorKindCharts M) (listL k) (placeC M k r) (stringPassColumn M k r) := by
  intro S S' U h hS hS'
  subst h
  obtain ⟨S₀, b, hS₀⟩ := (List.eq_nil_or_concat S).resolve_left hS
  rw [List.concat_eq_append] at hS₀
  subst hS₀
  cases S' with
  | nil => exact absurd rfl hS'
  | cons b' S₁ =>
    have hκ : lamRColumn pair ^ 2 ≠ 0 := pow_ne_zero 2 (lamR_ne_zeroColumn (pair := pair))
    have e₁ := stringPass_gluedColumn M k r S₀ b false []
    have e₂ : stringPassColumn M k r (true :: b' :: S₁) =
        thetaPass (lamRColumn pair ^ 2) (gluingFront M k r b' S₁)
          (successiveCarrierPassage (successiveCarrierPassage (stringPassColumn M k r [true]) (transferPassC M k r))
            (stringPassColumn M k r (b' :: S₁))) :=
      stringPass_gluedColumn M k r [] true b' S₁
    have h₁ := gluing_coGramColumn M k r S₀ b false []
    have h₂ : gluingFront M k r b' S₁ * (gluingFront M k r b' S₁)ᴴ =
        lamRColumn pair ^ 2 • returning (mirrorKindCharts M) (listL k) (placeC M k r) (true :: b' :: S₁) :=
      gluing_coGramColumn M k r [] true b' S₁
    have hΘ : CommutesPass
        (successiveCarrierPassage (successiveCarrierPassage (stringPassColumn M k r (S₀ ++ [b])) (transferPassC M k r))
          (stringPassColumn M k r (b' :: S₁)))
        (stringPassColumn M k r ((S₀ ++ [b]) ++ (b' :: S₁))) (gluingC M k r S₀ b b' S₁) :=
      stringPass_gluingColumn M k r hfinC hk S₀ b b' S₁
    have hεQ : capConcatTo M (mirrorKindCharts M) (listL k) (placeC M k r) (S₀ ++ [b]) (b' :: S₁)
          ((S₀ ++ [b]) ++ (b' :: S₁)) rfl *
        (returning (mirrorKindCharts M) (listL k) (placeC M k r) ((S₀ ++ [b]) ++ [false]) ⊗ₖ
          returning (mirrorKindCharts M) (listL k) (placeC M k r) (true :: b' :: S₁)) =
        capConcatTo M (mirrorKindCharts M) (listL k) (placeC M k r) (S₀ ++ [b]) (b' :: S₁)
          ((S₀ ++ [b]) ++ (b' :: S₁)) rfl := by
      rw [capConcatTo, Matrix.mul_assoc, ← mul_kronecker_mul, returning_idem _ _ _ _ (pR_idemColumn M k r),
        returning_idem _ _ _ _ (pR_idemColumn M k r)]
    rw [e₁, e₂]
    exact passesHostMap_of_contraction hκ hκ h₁ h₂ hΘ hεQ (capConcat_gluing M k r S₀ b b' S₁)
      (midMap_commutes M k r hfinC hk S₀ b b' S₁)

end SymPlGH.Paper.Section15Steps.Corner
