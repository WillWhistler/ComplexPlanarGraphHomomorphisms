module

public import SymPlGH.Hardness.Ordinary.MomentBlockFrame
public import SymPlGH.Hardness.Sorted.FrameClassify
public import SymPlGH.Hardness.Sorted.CyclesAccess
public import SymPlGH.Hardness.Ordinary.MomentThetaCross
public import SymPlGH.Hardness.Ordinary.MomentPumpAlgebraic
public import SymPlGH.Hardness.Ordinary.MomentFormProof
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# The supported form of the moments (Theorem 37.6)

See Lemma 37.2. At every nonzero moment of
a separated chart of the selected pump:

* the moduli lines and the theta lines hold over one number field: the
  conjugation-closed field generated over `ℚ` by the hidden characters, the
  gauged moments and the Ising parameters, all algebraic
  (`exists_conjClosed_numberField`);
* the block classes hold by access of the block palette with the isotropic
  parameter `1/2` (`blockClasses_of_paletteAccess`).

`momentFormTheorem_of_access` derives `MomentFormTheorem` from the access of
the block palettes, the matchgate extraction of Lemma 27.12, and the no-pump
and torsion conditions of the residual calculus.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Moments

open SymPlGH.Hardness.Ordinary SymPlGH.Hardness.Sorted SymPlGH.Hardness.Sorted.Cycles
open SymPlGH.Assembly PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open scoped BigOperators ComplexConjugate

/-- **A conjugation-closed number field** containing a finite set of
algebraic numbers. -/
theorem exists_conjClosed_numberField (S : Finset ℂ) (hS : ∀ z ∈ S, IsAlgebraic ℚ z) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (ι : K →+* ℂ),
      (∀ z : K, ∃ z' : K, ι z' = conj (ι z)) ∧ ∀ z ∈ S, z ∈ Set.range ι := by
  classical
  set T : Finset ℂ := S ∪ S.image (starRingEnd ℂ)
  set E : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (T : Set ℂ)
  have hT : ∀ z ∈ (T : Set ℂ), IsIntegral ℚ z := by
    intro z hz
    rcases Finset.mem_union.mp hz with h | h
    · exact (hS z h).isIntegral
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp h
      exact ((hS w hw).algHom (Complex.conjAe.restrictScalars ℚ).toAlgHom).isIntegral
  have : FiniteDimensional ℚ E := IntermediateField.finiteDimensional_adjoin hT
  have : NumberField E := ⟨⟩
  refine ⟨E, inferInstance, inferInstance, E.val.toRingHom, fun z => ?_, fun z hz => ?_⟩
  · set φ : ℂ →ₐ[ℚ] ℂ := (Complex.conjAe.restrictScalars ℚ).toAlgHom
    have himg : φ '' (T : Set ℂ) = (T : Set ℂ) := by
      apply Set.Subset.antisymm
      · rintro _ ⟨w, hw, rfl⟩
        rcases Finset.mem_union.mp hw with h | h
        · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨w, h, rfl⟩)
        · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp h
          show φ (conj v) ∈ T
          have : φ (conj v) = v := by simp [φ]
          rw [this]; exact Finset.mem_union_left _ hv
      · intro w hw
        refine ⟨conj w, ?_, by simp [φ]⟩
        rcases Finset.mem_union.mp hw with h | h
        · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨w, h, rfl⟩)
        · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp h
          rw [Complex.conj_conj]
          exact Finset.mem_union_left _ hv
    have hmap : E.map φ = E := by
      show (IntermediateField.adjoin ℚ (T : Set ℂ)).map φ = _
      rw [IntermediateField.adjoin_map, himg]
    have hz : φ (z : ℂ) ∈ E := by
      have hw : ∀ w : ℂ, w ∈ E → φ w ∈ E := by
        intro w hwE
        have h1 : φ w ∈ E.map φ := ⟨w, hwE, rfl⟩
        rwa [hmap] at h1
      exact hw z z.2
    exact ⟨⟨φ z, hz⟩, by simp [φ]⟩
  · exact ⟨⟨z, IntermediateField.subset_adjoin ℚ _ (Finset.mem_union_left _ hz)⟩, rfl⟩

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}
  (C : SeparatedChart P L X)

/-- The algebraic numbers of the moduli and theta lines at degree `n`. -/
def lineValues (n : ℕ) : Finset ℂ := by
  classical
  exact (Finset.univ.image fun t : Fin C.h × Fin C.h × Fin C.h => C.U t.1 t.2.1 t.2.2) ∪
    (Finset.univ.image fun t : Fin C.h × Fin C.s × Cube C.e × Fin C.h =>
      field C n t.1 t.2.1 t.2.2.1 t.2.2.2) ∪
    (Finset.univ.image fun t : Fin C.h × Fin C.e => ((C.ρ t.1 t.2 : ℝ) : ℂ))

/-- **The moduli lines and the theta lines** at every degree, from the no-pump
and torsion conditions at every number field. -/
theorem lines_of (nh : ¬ IsTuringHard P) (hX : IsExtremalPump P L X) (hdiag : ∀ a, L.core a a = 1)
    (noPump : ∀ {K : Type} [Field K] (ι : K →+* ℂ), ResidualNoPump C ι)
    (torsion : ∀ {K : Type} [Field K] (ι : K →+* ℂ), ResidualTorsion C ι) (n : ℕ) :
    ModuliLines C n ∧ ThetaLines C n := by
  classical
  have halg : ∀ z ∈ lineValues C n, IsAlgebraic ℚ z := by
    intro z hz
    simp only [lineValues, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hz
    rcases hz with (⟨t, rfl⟩ | ⟨t, rfl⟩) | ⟨t, rfl⟩
    · exact mem_algC.mp (torsion_mem_algC (u_torsion C _ _ _))
    · exact mem_algC.mp (field_mem_algC C n _ _ _ _)
    · exact ρ_isAlgebraic hX C _ _
  obtain ⟨K, _, _, ι, conjι, hmem⟩ := exists_conjClosed_numberField (lineValues C n) halg
  have hU : ∀ i a k, C.U i a k ∈ Set.range ι := fun i a k => hmem _ (by
    simp only [lineValues, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inl (Or.inl ⟨(i, a, k), rfl⟩))
  have hfield : ∀ i p x a, field C n i p x a ∈ Set.range ι := fun i p x a => hmem _ (by
    simp only [lineValues, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inl (Or.inr ⟨(i, p, x, a), rfl⟩))
  have hρ : ∀ i c, ((C.ρ i c : ℝ) : ℂ) ∈ Set.range ι := fun i c => hmem _ (by
    simp only [lineValues, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inr ⟨(i, c), rfl⟩)
  exact ⟨moduliLines_of C nh hX hdiag ι conjι (noPump ι) (torsion ι) n hU hfield,
    thetaLines_of_crossing C nh hX hdiag ι conjι (noPump ι) (torsion ι) n hU hfield hρ⟩

end SymPlGH.Hardness.Ordinary.Moments
