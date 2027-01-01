module

public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedWholeBase
public import SymPlGH.Evaluation.Odd.Chains.TurnedChartPairCross
public import SymPlGH.Evaluation.Odd.Record.Turned.Notation

/-!
# The turned actions of base data are modules for a crossed product, the crossing back read through the charts
(Lemma 15.17)

Lemma 15.17.

The realizations of maps of the vacua have the realized identities of the vacua, projections, as their identities, so
the realized native twist `κ` has no inverse among the opened words. The module laws of the turned actions of base
data only need the crossing back `c` to carry the products of the charts in the order `false`, `true` to the order
`true`, `false`:

* `RecordDatum.oLeftModLaw_base_of_charts_cross`, `RecordDatum.oRightModLaw_base_of_charts_cross`: **the turned
  actions of base data are modules for a crossed product of opened maps** whose readings are `κ`, `τ_b ≫ m_b`, under the
  chart and passage laws, with `c ≫ (F_f ⊗ F_t) ≫ μ = (F_t ⊗ F_f) ≫ μ` in place of `κ ≫ c = 𝟙`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Chains
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

section Base

variable {d : Fin R.letters} (hdd : R.dual (R.dual d) = d)

set_option hygiene false in
local notation "BWd" => (⟨[d, R.dual d, d, R.dual d]⟩ : WordCat laws)

set_option hygiene false in
local notation "Pd" => (⟨[d]⟩ : WordCat laws)

set_option hygiene false in
local notation "Pv" => (⟨[R.dual d]⟩ : WordCat laws)

open scoped Notation.ρB_B_etc

/-- **The turned left actions of base data are modules for a crossed product of opened maps** (Lemma 15.17): when the
readings of `κ₀`, `m_b₀` are `κ`, `τ_b ≫ m_b` and the readings of the charts and the
passages through `d` satisfy the chart and passage laws, the crossing back `c` being read through the charts. -/
theorem oLeftModLaw_base_of_charts_cross
    {p : Bool → R.OMap ([d, R.dual d, d, R.dual d] ++ [d]) ([d] ++ [d, R.dual d, d, R.dual d])}
    {F : Bool → R.OMap [d, R.dual d, d, R.dual d] [R.dual d, d]} (hp : ∀ b, R.OBimod laws (p b))
    (hF : ∀ b, R.OBimod laws (F b))
    {κ₀ : R.OMap ([d, R.dual d, d, R.dual d] ++ [d, R.dual d, d, R.dual d])
      ([d, R.dual d, d, R.dual d] ++ [d, R.dual d, d, R.dual d])}
    {m₁₀ m₂₀ : R.OMap ([d, R.dual d, d, R.dual d] ++ [d, R.dual d, d, R.dual d]) [d, R.dual d, d, R.dual d]}
    (hκ₀ : R.OBimod laws κ₀) (h₁₀ : R.OBimod laws m₁₀) (h₂₀ : R.OBimod laws m₂₀)
    {m₁ m₂ : BWd ⊗ BWd ⟶ BWd} {τ₁ τ₂ : BWd ⊗ BWd ⟶ BWd ⊗ BWd} {κ c : BWd ⊗ BWd ⟶ BWd ⊗ BWd}
    (eκ : wordRd laws κ₀ = κ) (e₁ : wordRd laws m₁₀ = τ₁ ≫ m₁) (e₂ : wordRd laws m₂₀ = τ₂ ≫ m₂)
    (hF₁ : m₁ ≫ wordRd laws (F true) =
      (wordRd laws (F true) ⊗ₘ wordRd laws (F true)) ≫ (midEnd laws d hdd).mul)
    (hF₂ : m₂ ≫ wordRd laws (F false) =
      (wordRd laws (F false) ⊗ₘ wordRd laws (F false)) ≫ (midEnd laws d hdd).mul)
    (hn₁ : (BWd ◁ ρB true) ≫ rB true = (α_ BWd Pd BWd).inv ≫ (rB true ▷ BWd) ≫ (α_ Pd BWd BWd).hom ≫
      (Pd ◁ τ₁) ≫ (α_ Pd BWd BWd).inv ≫ (ρB true ▷ BWd))
    (hp₁ : ((τ₁ ≫ m₁) ▷ Pd) ≫ rB true = (α_ BWd BWd Pd).hom ≫ (BWd ◁ rB true) ≫ (α_ BWd Pd BWd).inv ≫
      (rB true ▷ BWd) ≫ (α_ Pd BWd BWd).hom ≫ (Pd ◁ (τ₁ ≫ m₁)))
    (hn₂ : (BWd ◁ ρB false) ≫ rB false = (α_ BWd Pd BWd).inv ≫ (rB false ▷ BWd) ≫ (α_ Pd BWd BWd).hom ≫
      (Pd ◁ τ₂) ≫ (α_ Pd BWd BWd).inv ≫ (ρB false ▷ BWd))
    (hp₂ : ((τ₂ ≫ m₂) ▷ Pd) ≫ rB false = (α_ BWd BWd Pd).hom ≫ (BWd ◁ rB false) ≫ (α_ BWd Pd BWd).inv ≫
      (rB false ▷ BWd) ≫ (α_ Pd BWd BWd).hom ≫ (Pd ◁ (τ₂ ≫ m₂)))
    (h21 : (BWd ◁ ρB true) ≫ rB false = (α_ BWd Pd BWd).inv ≫ (rB false ▷ BWd) ≫ (α_ Pd BWd BWd).hom ≫
      (Pd ◁ κ) ≫ (α_ Pd BWd BWd).inv ≫ (ρB true ▷ BWd))
    (h12 : (BWd ◁ ρB false) ≫ rB true = (α_ BWd Pd BWd).inv ≫ (rB true ▷ BWd) ≫ (α_ Pd BWd BWd).hom ≫
      (Pd ◁ c) ≫ (α_ Pd BWd BWd).inv ≫ (ρB false ▷ BWd))
    (hκP : (α_ BWd BWd Pd).inv ≫ (κ ▷ Pd) ≫ (α_ BWd BWd Pd).hom ≫ (BWd ◁ rB false) ≫ (α_ BWd Pd BWd).inv ≫
      (rB true ▷ BWd) ≫ (α_ Pd BWd BWd).hom = (BWd ◁ rB true) ≫ (α_ BWd Pd BWd).inv ≫ (rB false ▷ BWd) ≫
      (α_ Pd BWd BWd).hom ≫ (Pd ◁ κ))
    (hμ : κ ≫ (wordRd laws (F true) ⊗ₘ wordRd laws (F false)) ≫ (midEnd laws d hdd).mul =
      (wordRd laws (F false) ⊗ₘ wordRd laws (F true)) ≫ (midEnd laws d hdd).mul)
    (hcμ : c ≫ (wordRd laws (F false) ⊗ₘ wordRd laws (F true)) ≫ (midEnd laws d hdd).mul =
      (wordRd laws (F true) ⊗ₘ wordRd laws (F false)) ≫ (midEnd laws d hdd).mul) :
    OLeftModLaw laws (ocrossedMul laws κ₀ m₁₀ m₂₀)
      (otensorAct laws (baseTurnD laws d hdd (p true) (F true)) (baseTurnD laws d hdd (p false) (F false))) := by
  have hM := obimod_ocrossedMul hκ₀ h₁₀ h₂₀
  have ht := fun b => obimod_baseTurnD hdd (hp b) (hF b)
  refine (oLeftModLaw_iff hM (obimod_otensorAct (ht true) (ht false))).2 ?_
  rw [wordRd_otensorAct (ht true) (ht false), wordRd_ocrossedMul hκ₀ h₁₀ h₂₀, wordRd_baseTurnD hdd (hp true) (hF true),
    wordRd_baseTurnD hdd (hp false) (hF false), eκ, e₁, e₂]
  exact turnLeftPair_mul_of_charts_cross (C := WordCat laws) (P := Pd)
    (M := (midEnd laws d hdd).M ⊗ (midEnd laws d hdd).Md) (X₁ := BWd) (X₂ := BWd)
    (midEnd_rightAct_assoc d hdd) hF₁ hF₂ hn₁ hp₁ hn₂ hp₂ h21 h12 hκP hμ hcμ

/-- **The turned right actions of base data are right modules for a crossed product of opened maps**
(Lemma 15.17), under
the mirror laws for the returns over `dᵛ`, the crossing back
`c` being read through the charts. -/
theorem oRightModLaw_base_of_charts_cross
    {q : Bool → R.OMap ([d, R.dual d, d, R.dual d] ++ [R.dual d]) ([R.dual d] ++ [d, R.dual d, d, R.dual d])}
    {F : Bool → R.OMap [d, R.dual d, d, R.dual d] [R.dual d, d]} (hq : ∀ b, R.OBimod laws (q b))
    (hF : ∀ b, R.OBimod laws (F b))
    {σ₀ : R.OMap ([d, R.dual d, d, R.dual d] ++ [d, R.dual d, d, R.dual d])
      ([d, R.dual d, d, R.dual d] ++ [d, R.dual d, d, R.dual d])}
    {m₁₀ m₂₀ : R.OMap ([d, R.dual d, d, R.dual d] ++ [d, R.dual d, d, R.dual d]) [d, R.dual d, d, R.dual d]}
    (hσ₀ : R.OBimod laws σ₀) (h₁₀ : R.OBimod laws m₁₀) (h₂₀ : R.OBimod laws m₂₀)
    {m₁ m₂ : BWd ⊗ BWd ⟶ BWd} {τ₁ τ₂ : BWd ⊗ BWd ⟶ BWd ⊗ BWd} {σ c : BWd ⊗ BWd ⟶ BWd ⊗ BWd}
    (eσ : wordRd laws σ₀ = σ) (e₁ : wordRd laws m₁₀ = τ₁ ≫ m₁) (e₂ : wordRd laws m₂₀ = τ₂ ≫ m₂)
    (hF₁ : m₁ ≫ wordRd laws (F true) =
      (wordRd laws (F true) ⊗ₘ wordRd laws (F true)) ≫ (midEnd laws d hdd).mul)
    (hF₂ : m₂ ≫ wordRd laws (F false) =
      (wordRd laws (F false) ⊗ₘ wordRd laws (F false)) ≫ (midEnd laws d hdd).mul)
    (hn₁ : (λB true ▷ BWd) ≫ vB true = (α_ BWd Pv BWd).hom ≫ (BWd ◁ vB true) ≫ (α_ BWd BWd Pv).inv ≫
      (τ₁ ▷ Pv) ≫ (α_ BWd BWd Pv).hom ≫ (BWd ◁ λB true))
    (hp₁ : (Pv ◁ (τ₁ ≫ m₁)) ≫ vB true = (α_ Pv BWd BWd).inv ≫ (vB true ▷ BWd) ≫ (α_ BWd Pv BWd).hom ≫
      (BWd ◁ vB true) ≫ (α_ BWd BWd Pv).inv ≫ ((τ₁ ≫ m₁) ▷ Pv))
    (hn₂ : (λB false ▷ BWd) ≫ vB false = (α_ BWd Pv BWd).hom ≫ (BWd ◁ vB false) ≫ (α_ BWd BWd Pv).inv ≫
      (τ₂ ▷ Pv) ≫ (α_ BWd BWd Pv).hom ≫ (BWd ◁ λB false))
    (hp₂ : (Pv ◁ (τ₂ ≫ m₂)) ≫ vB false = (α_ Pv BWd BWd).inv ≫ (vB false ▷ BWd) ≫ (α_ BWd Pv BWd).hom ≫
      (BWd ◁ vB false) ≫ (α_ BWd BWd Pv).inv ≫ ((τ₂ ≫ m₂) ▷ Pv))
    (h21 : (λB false ▷ BWd) ≫ vB true = (α_ BWd Pv BWd).hom ≫ (BWd ◁ vB true) ≫ (α_ BWd BWd Pv).inv ≫
      (σ ▷ Pv) ≫ (α_ BWd BWd Pv).hom ≫ (BWd ◁ λB false))
    (h12 : (λB true ▷ BWd) ≫ vB false = (α_ BWd Pv BWd).hom ≫ (BWd ◁ vB false) ≫ (α_ BWd BWd Pv).inv ≫
      (c ▷ Pv) ≫ (α_ BWd BWd Pv).hom ≫ (BWd ◁ λB true))
    (hσP : (Pv ◁ σ) ≫ (α_ Pv BWd BWd).inv ≫ (vB true ▷ BWd) ≫ (α_ BWd Pv BWd).hom ≫ (BWd ◁ vB false) ≫
      (α_ BWd BWd Pv).inv = (α_ Pv BWd BWd).inv ≫ (vB false ▷ BWd) ≫ (α_ BWd Pv BWd).hom ≫
      (BWd ◁ vB true) ≫ (α_ BWd BWd Pv).inv ≫ (σ ▷ Pv))
    (hμ : σ ≫ (wordRd laws (F true) ⊗ₘ wordRd laws (F false)) ≫ (midEnd laws d hdd).mul =
      (wordRd laws (F false) ⊗ₘ wordRd laws (F true)) ≫ (midEnd laws d hdd).mul)
    (hcμ : c ≫ (wordRd laws (F false) ⊗ₘ wordRd laws (F true)) ≫ (midEnd laws d hdd).mul =
      (wordRd laws (F true) ⊗ₘ wordRd laws (F false)) ≫ (midEnd laws d hdd).mul) :
    ORightModLaw laws (ocrossedMul laws σ₀ m₁₀ m₂₀)
      (otensorActR laws (baseTurnDv laws d hdd (q true) (F true)) (baseTurnDv laws d hdd (q false) (F false))) := by
  have hM := obimod_ocrossedMul hσ₀ h₁₀ h₂₀
  have ht := fun b => obimod_baseTurnDv hdd (hq b) (hF b)
  refine (oRightModLaw_iff hM (obimod_otensorActR (ht true) (ht false))).2 ?_
  rw [wordRd_otensorActR (ht true) (ht false), wordRd_ocrossedMul hσ₀ h₁₀ h₂₀,
    wordRd_baseTurnDv hdd (hq true) (hF true), wordRd_baseTurnDv hdd (hq false) (hF false), eσ, e₁, e₂]
  exact turnRightPair_mul_of_charts_cross (C := WordCat laws) (P := Pv)
    (M := (midEnd laws d hdd).M ⊗ (midEnd laws d hdd).Md) (X₁ := BWd) (X₂ := BWd)
    (EndAlgebra.leftAct_mul (midEnd laws d hdd)) hF₁ hF₂ hn₁ hp₁ hn₂ hp₂ h21 h12 hσP hμ hcμ

end Base

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
