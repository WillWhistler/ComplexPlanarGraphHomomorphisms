module

public import SymPlGH.Paper.Section15CentreInPairsCopyIdempotents

/-!
# Lemma 15.66: the labels of a second product on `J` over the pairs of summands

At a cut refined by the numbered centre, the pairs `u_ij = √ρ (c_i ⊗ c_j)` of copies of the centre are orthogonal
idempotents of the product `m_J` of `J` summing to its unit, with the Gram `ρ (d_B k²)² = |Γ_a|`
(`copyPairs_laws`). A second product `m′` on `J` that keeps `J` and agrees with `m_J` on `u_ij ⊗ t` for every `t` in
`J` has the same pairs as orthogonal idempotents; so in every COPY reading of `J` with `m′` the labels lie over the
pairs of summands, `|Γ_a|` of them over each (`copyPairs_labels_of_agree`). This is the count for the conjugate
`J′`, whose product agrees with that of `J` on the pairs of grade zero.

Paper: Lemma 15.66.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SymPlGH.Paper.Section15

open CategoryTheory MonoidalCategory SymPlGH SymPlGH.Decision.Spaces.Pair
open SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Symmetric
open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat
  SymPlGH.Evaluation.Odd.Selection SymPlGH.Evaluation.Frames SymPlGH.TwoSorted

attribute [local instance] StrandComponent.positionGroup

variable {Kk : Type} [Ring Kk] [Algebra ℂ Kk] [StarRing Kk] {Fr : RefFrobenius Kk} {ℓ : Type}
  {Aw : ℓ → BimCat Fr} {R : PositiveRead (BalObj.monoidalDagger Aw)} {Ks : CutStrands R}
  {Cr : CutCrossingsCore Ks} (W : CutVacuumCentre Cr) (laws : Ks.host.FrobeniusLaws) (hstd : Ks.host.FlatStandard)
  {nc : ℕ} {c : Fin nc → (𝟙_ (BalObj Aw) ⟶ Ks.hostObj)}
  (hnat : ∀ i, NaturalStateC Cr (c i))
  (hvac : ∀ i, vacF W * hostStateVec Ks.host (c i) = hostStateVec Ks.host (c i))
  (hloop : ∀ i, loopF W * hostStateVec Ks.host (c i) = hostStateVec Ks.host (c i))
  (hvv : ∀ i j, frobeniusLeftAction (hostFlatMul Ks.host) (hostStateVec Ks.host (c i)) *
    frobeniusLeftAction (hostFlatMul Ks.host) (hostStateVec Ks.host (c j)) =
      if i = j then frobeniusLeftAction (hostFlatMul Ks.host) (hostStateVec Ks.host (c i)) else 0)
  (hv1 : ∑ i, frobeniusLeftAction (hostFlatMul Ks.host) (hostStateVec Ks.host (c i)) = 1)

include laws hstd hnat hvac hloop hvv hv1 in
/-- **The labels of a second product on `J` over the pairs of summands**: for a product `m′` that keeps `J` and
agrees with `m_J = ρ^{-1/2} (J ⊗ J) v J` on `u_ij ⊗ t` for every `t` in `J`, in every COPY reading of `J` with `m′`
and the unit `√ρ (η ⊗ η)`, the labels lie over the pairs `u_ij`, `|Γ_a|` of them over each pair. -/
theorem copyPairs_labels_of_agree (hscal : ClosedScalarC Cr) (hlines : CentreLinesC W c)
    (hpass : ∀ i, (λ_ Ks.hostObj).inv ≫ (c i ▷ Ks.hostObj) ≫ Cr.hostCable = (ρ_ Ks.hostObj).inv ≫ (Ks.hostObj ◁ c i))
    (hk : 0 < Fr.k) (htr : TraceCountC W c) (hne : ∀ i, hostStateVec Ks.host (c i) ≠ 0) (hP : Cr.PairsPass)
    {ρ : ℝ} (hρ : 0 < ρ)
    (hn : (BalObj.monoidalDagger Aw).adjoint W.jMul ≫ W.jMul =
      ((((W.V.dB : ℂ) * (W.k : ℂ) ^ 2) ^ 2) * ρ) • W.jUncutRange)
    (m' : (Ks.hostObj ⊗ Ks.hostObj) ⊗ (Ks.hostObj ⊗ Ks.hostObj) ⟶ Ks.hostObj ⊗ Ks.hostObj)
    (hm'J : ∀ s t, s ≫ W.jUncutRange = s → t ≫ W.jUncutRange = t →
      (ptensor s t ≫ m') ≫ W.jUncutRange = ptensor s t ≫ m')
    (hagree : ∀ i j (t : 𝟙_ (BalObj Aw) ⟶ Ks.hostObj ⊗ Ks.hostObj), t ≫ W.jUncutRange = t →
      ptensor (copyPair ρ c i j) t ≫ m' =
        ptensor (copyPair ρ c i j) t ≫ ((((Real.sqrt ρ : ℝ) : ℂ))⁻¹ • rawPairMul W))
    (X : Type) [Fintype X] [DecidableEq X] (Φ : (𝟙_ (BalObj Aw) ⟶ Ks.hostObj ⊗ Ks.hostObj) →ₗ[ℂ] (X → ℂ))
    (hΦ : IsCopyReading R W.jUncutRange m'
      (((Real.sqrt ρ : ℝ) : ℂ) • ptensor (hostUnitState (Ks := Ks)) hostUnitState) X Φ) :
    CopyLabels W.jUncutRange m' (((Real.sqrt ρ : ℝ) : ℂ) • ptensor (hostUnitState (Ks := Ks)) hostUnitState)
      (copyPair ρ c)
      (fun a => ((Finset.univ.filter fun g => LoopSystem.loopSpace
          (summandBlocks laws hstd hnat hvac hloop hvv hv1 hscal hlines)
          (hostLoopAlgebra W.hostLoopProj laws hstd) a g ≠ ⊥).card : ℂ)) X Φ := by
  classical
  obtain ⟨h1, h2, h3, h4, h5, -⟩ :=
    copyPairs_laws W laws hstd hnat hvac hloop hvv hv1 hscal hlines hpass hk htr hne hP hρ hn
  have huJin : (((Real.sqrt ρ : ℝ) : ℂ) • ptensor (hostUnitState (Ks := Ks)) hostUnitState) ≫ W.jUncutRange =
      ((Real.sqrt ρ : ℝ) : ℂ) • ptensor (hostUnitState (Ks := Ks)) hostUnitState := by
    rw [← h3, Preadditive.sum_comp]
    exact Finset.sum_congr rfl fun i _ => by rw [Preadditive.sum_comp]; exact Finset.sum_congr rfl fun j _ => h1 i j
  refine copyLabels_of_pairIdempotents R hm'J huJin h1 (fun i j k l => ?_) h3 (fun i j a => ?_) X Φ hΦ
  · rw [hagree i j _ (h1 k l), h2]
    by_cases h : i = k ∧ j = l
    · rw [if_pos h, if_pos (by rw [h.1, h.2])]
    · rw [if_neg h, if_neg (fun h' => h ⟨congrArg Prod.fst h', congrArg Prod.snd h'⟩)]
  · rw [h4, if_pos ⟨rfl, rfl⟩, map_smul, R.read_id, smul_eq_mul, mul_one, ← h5 a a]
    simp only [and_self]

end SymPlGH.Paper.Section15
