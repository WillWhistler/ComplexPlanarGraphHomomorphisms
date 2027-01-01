module

public import SymPlGH.Evaluation.Odd.Fine.OpenedHom
public import SymPlGH.Evaluation.Odd.Structure.OuterChartNatural

/-!
# The opened actions of `N = F(A_L)` on the wire `W = F(V_(L,1))` (Lemma 15.16)

Lemma 15.16 (the pointwise product of row functions `V_(L,r) ⊗_(A_L) V_(L,s) → V_(L,r+s)` is an isomorphism of
`A_L`-bimodules and a signed cyclic product, natural for the old passages, Theorem 15.11; the right action `r` of `N`
on `M`; `W = Np ⊗_A M`).

* `openedTensorHom`: the opening of a natural map `f : P ⊗ Q → Z` of carriers, read on the
  balanced product of the openings, `F(P) ⊗ F(Q) ≅ F(P ⊗ Q) → F(Z)` (`carrierTensorIso` followed by
  `carrierHom`);
* `OddSupportPair.pointwiseActs_of_cyclic`: at a support pair the pointwise products
  `V_(L,1) ⊗ A_L → V_(L,1)` and `A_L ⊗ V_(L,1) → V_(L,1)` (the matrix `copyᴴ`) are natural maps of
  carriers of the outer code family (Theorem 15.11: `carrierPowerPassage_copyProduct` at the grades
  `1 + 0` and `0 + 1` on both shores);
* `wireRightAct`, `wireLeftAct`: their openings, the right action `r_W : W ⊗ N → W` and the left
  action `λ_W : N ⊗ W → W` of `N = F(A_L)` on the wire `W = F(V_(L,1))`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Chains

section Tensor

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) {Y Y' Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Y']
  [DecidableEq Y'] [Fintype Z] [DecidableEq Z] {P : F.Carrier Y} {Q : F.Carrier Y'} {Zc : F.Carrier Z}
  {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ} (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)

/-- **The opening of a natural map `f : P ⊗ Q → Z` on the balanced product of the openings**
(Lemma 13.19). -/
def openedTensorHom {f : Matrix Z (Y × Y') ℂ} (hf : CodeFamily.Carrier.Hom (P.tensor Q) Zc f)
    (passP : PassesCarrier (F.compMulOf sort R.ι) R.unitCol (F.compPass P sort R.ι) (V * Vᴴ))
    (passQ : PassesCarrier (F.compMulOf sort R.ι) R.unitCol (F.compPass Q sort R.ι) (V * Vᴴ))
    (passPQ : PassesCarrier (F.compMulOf sort R.ι) R.unitCol (F.compPass (P.tensor Q) sort R.ι)
      (V * Vᴴ))
    (passZ : PassesCarrier (F.compMulOf sort R.ι) R.unitCol (F.compPass Zc sort R.ι) (V * Vᴴ)) :
    (carrierData R P hV hp passP).letter ⊗ (carrierData R Q hV hp passQ).letter ⟶
      (carrierData R Zc hV hp passZ).letter :=
  (carrierTensorIso R P Q hV hp passP passQ passPQ).hom ≫ carrierHom R hV hp hf passPQ passZ

end Tensor

variable {q : ℕ} {Pr : Presentation q q} {R₀ : ResiduePalette Pr} {D : FramedProductData Pr R₀}
  {period : ℕ}

open scoped Classical in
/-- **The pointwise products of `V_(L,1)` with `A_L` on both sides are natural** for both outer
codes (Theorem 15.11). -/
theorem OddSupportPair.pointwiseActs_of_cyclic
    (C : FramedCyclicPresentation D period) (finite : C.HasFiniteRawType)
    (pair : OddSupportPair (FramedCyclicPresentation.localPalette D period))
    (charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport)
    {hL : SelfPassageLaws (restrictBetweenCurrentCharts charts.left.classInclusion
      charts.left.classInclusion charts.left.neutralPassage)}
    {hR : SelfPassageLaws (restrictBetweenCurrentCharts charts.right.classInclusion
      charts.right.classInclusion charts.right.neutralPassage)}
    (L1 AL : (outerCodeFamily _ _ hL hR).Carrier (Fin q))
    (hL1t : L1.pass true = carrierPowerPassage (transportCodePassage
      (MaskedDoubleHadamardForm.normalizedSource (core D.presentation)) charts.right.chargedPassage) 1)
    (hL1f : L1.pass false = carrierPowerPassage charts.left.chargedPassage ((period - 1) * 1))
    (hALt : AL.pass true = carrierPowerPassage (transportCodePassage
      (MaskedDoubleHadamardForm.normalizedSource (core D.presentation)) charts.right.chargedPassage) 0)
    (hALf : AL.pass false = carrierPowerPassage charts.left.chargedPassage ((period - 1) * 0)) :
    Carrier.Hom (L1.tensor AL) L1 (coordinateCopy (C := Fin q))ᴴ ∧
      Carrier.Hom (AL.tensor L1) L1 (coordinateCopy (C := Fin q))ᴴ := by
  obtain ⟨a₀, _⟩ := pair.right.rightSupport_nonempty
  have positive : 0 < q := a₀.pos
  have hadamard := core_isHadamard_of_cyclic C positive
  obtain ⟨-, entL⟩ := pair.complexEntrance_of_cyclic C finite charts
  obtain ⟨normalPL, gramPL⟩ := charts.rightForm.chargedSourceTransport_support hadamard
  constructor
  · apply Carrier.hom_of_pass
    intro s
    cases s
    · rw [Carrier.tensor_pass, hL1f, hALf]
      have e := carrierPowerPassage_copyProduct charts.left.chargedPassage entL.normal entL.magic
        ((period - 1) * 1) ((period - 1) * 0)
      dsimp only at e
      rw [show (period - 1) * 1 + (period - 1) * 0 = (period - 1) * 1 by ring] at e
      exact e
    · rw [Carrier.tensor_pass, hL1t, hALt]
      have e := carrierPowerPassage_copyProduct _ normalPL gramPL 1 0
      dsimp only at e
      rw [add_zero] at e
      exact e
  · apply Carrier.hom_of_pass
    intro s
    cases s
    · rw [Carrier.tensor_pass, hL1f, hALf]
      have e := carrierPowerPassage_copyProduct charts.left.chargedPassage entL.normal entL.magic
        ((period - 1) * 0) ((period - 1) * 1)
      dsimp only at e
      rw [show (period - 1) * 0 + (period - 1) * 1 = (period - 1) * 1 by ring] at e
      exact e
    · rw [Carrier.tensor_pass, hL1t, hALt]
      have e := carrierPowerPassage_copyProduct _ normalPL gramPL 0 1
      dsimp only at e
      rw [zero_add] at e
      exact e

namespace OuterOpening

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} (O : OuterOpening F)
  {L1 AL : F.Carrier (Fin q)}
  {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ} (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg)

/-- **The right action of `N = F(A_L)` on the wire `W = F(V_(L,1))`**: the opening of the pointwise
product `V_(L,1) ⊗ A_L → V_(L,1)` (Lemma 15.16). -/
def wireRightAct (hρ : Carrier.Hom (L1.tensor AL) L1 (coordinateCopy (C := Fin q))ᴴ)
    (pass_l1 : PassesCarrier (F.compMulOf O.sort O.res.ι) O.res.unitCol (F.compPass L1 O.sort O.res.ι)
      (V * Vᴴ))
    (pass_al : PassesCarrier (F.compMulOf O.sort O.res.ι) O.res.unitCol (F.compPass AL O.sort O.res.ι)
      (V * Vᴴ))
    (passL1AL : PassesCarrier (F.compMulOf O.sort O.res.ι) O.res.unitCol
      (F.compPass (L1.tensor AL) O.sort O.res.ι) (V * Vᴴ)) :
    (carrierData O.res L1 hV hp pass_l1).letter ⊗ (carrierData O.res AL hV hp pass_al).letter ⟶
      (carrierData O.res L1 hV hp pass_l1).letter :=
  openedTensorHom O.res hV hp hρ pass_l1 pass_al passL1AL pass_l1

/-- **The left action of `N = F(A_L)` on the wire `W = F(V_(L,1))`**: the opening of the pointwise
product `A_L ⊗ V_(L,1) → V_(L,1)` (Lemma 15.16, `W = Np ⊗_A M`). -/
def wireLeftAct (hl : Carrier.Hom (AL.tensor L1) L1 (coordinateCopy (C := Fin q))ᴴ)
    (pass_l1 : PassesCarrier (F.compMulOf O.sort O.res.ι) O.res.unitCol (F.compPass L1 O.sort O.res.ι)
      (V * Vᴴ))
    (pass_al : PassesCarrier (F.compMulOf O.sort O.res.ι) O.res.unitCol (F.compPass AL O.sort O.res.ι)
      (V * Vᴴ))
    (passALL1 : PassesCarrier (F.compMulOf O.sort O.res.ι) O.res.unitCol
      (F.compPass (AL.tensor L1) O.sort O.res.ι) (V * Vᴴ)) :
    (carrierData O.res AL hV hp pass_al).letter ⊗ (carrierData O.res L1 hV hp pass_l1).letter ⟶
      (carrierData O.res L1 hV hp pass_l1).letter :=
  openedTensorHom O.res hV hp hl pass_al pass_l1 passALL1 pass_l1

end OuterOpening

end SymPlGH.Evaluation.Odd
