module

public import SymPlGH.Problem.Odd.OddSpectrumChartMass
public import Mathlib.GroupTheory.GroupAction.Basic
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.List.Pairwise
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Flatten
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.TypeStar

/-!
# Translations preserving a spectrum

The stabilizer of the set of spectrum points acts by translations.
Its two independent offsets act on the two legs of a sweep state.
A chart representative gives the index of each translated point.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.SpectrumChart

open scoped Pointwise

variable {A I C : Type*} [AddCommGroup A] [AddCommGroup C]
variable {spectrum : I ↪ A}

/-- The subgroup translating the entire spectrum to itself. -/
def stabilizingTranslations (spectrum : I ↪ A) : AddSubgroup A :=
  AddAction.stabilizer A (Set.range spectrum)

/-- A translation stabilizes the spectrum exactly when it maps the spectrum onto itself. -/
theorem mem_stabilizingTranslations_iff (spectrum : I ↪ A) (a : A) :
    a ∈ stabilizingTranslations spectrum ↔ (fun v => v + a) '' Set.range spectrum = Set.range spectrum := by
  rw [stabilizingTranslations, AddAction.mem_stabilizer_iff]
  have translated : a +ᵥ Set.range spectrum = (fun v => v + a) '' Set.range spectrum := by
    ext v
    rw [Set.mem_vadd_set, Set.mem_image]
    simp only [vadd_eq_add, add_comm a]
  rw [translated]

/-- Translating a spectrum point by a stabilizing translation gives another spectrum point. -/
theorem exists_point_of_stabilizingTranslation (spectrum : I ↪ A) (a : A)
    (member : a ∈ stabilizingTranslations spectrum) (t : I) : ∃ u, spectrum u = spectrum t + a := by
  have translated := (mem_stabilizingTranslations_iff spectrum a).mp member
  change spectrum t + a ∈ Set.range spectrum
  rw [← translated]
  exact ⟨spectrum t, ⟨t, rfl⟩, rfl⟩

def translatedPoint (chart : SpectrumChart spectrum C) (H : AddSubgroup A) (a : H) (t : I) : I :=
  chart.representative (spectrum t + a.val)

theorem spectrum_translatedPoint (chart : SpectrumChart spectrum C) (H : AddSubgroup A)
    (stable : ∀ a ∈ H, ∀ t, ∃ u, spectrum u = spectrum t + a) (a : H) (t : I) :
    spectrum (chart.translatedPoint H a t) = spectrum t + a.val := by
  obtain ⟨u, moved⟩ := stable a.val a.property t
  have same : chart.read (spectrum (chart.translatedPoint H a t)) = chart.read (spectrum u) := by
    rw [translatedPoint, read_representative, moved]
  rw [chart.read_injective same, moved]

/-- Independent offsets on the two legs of a sweep state. -/
@[instance_reducible]
def translationAction (chart : SpectrumChart spectrum C) (H : AddSubgroup A)
    (stable : ∀ a ∈ H, ∀ t, ∃ u, spectrum u = spectrum t + a) :
    MulAction (Multiplicative H × Multiplicative H) (I × I) where
  smul g t := (chart.translatedPoint H g.1.toAdd t.1, chart.translatedPoint H g.2.toAdd t.2)
  one_smul t := by
    apply Prod.ext <;> apply spectrum.injective
    · exact (spectrum_translatedPoint chart H stable 0 t.1).trans (add_zero _)
    · exact (spectrum_translatedPoint chart H stable 0 t.2).trans (add_zero _)
  mul_smul g h t := by
    apply Prod.ext <;> apply spectrum.injective
    · change spectrum (chart.translatedPoint H (g.1.toAdd + h.1.toAdd) t.1) =
        spectrum (chart.translatedPoint H g.1.toAdd (chart.translatedPoint H h.1.toAdd t.1))
      simp only [spectrum_translatedPoint chart H stable, AddSubgroup.coe_add]
      abel
    · change spectrum (chart.translatedPoint H (g.2.toAdd + h.2.toAdd) t.2) =
        spectrum (chart.translatedPoint H g.2.toAdd (chart.translatedPoint H h.2.toAdd t.2))
      simp only [spectrum_translatedPoint chart H stable, AddSubgroup.coe_add]
      abel

/-- Under the translation action of a stable subgroup, each coordinate of a pair of spectrum points
    is translated by the corresponding subgroup element. -/
theorem translationAction_reads (chart : SpectrumChart spectrum C) (H : AddSubgroup A)
    (stable : ∀ a ∈ H, ∀ t, ∃ u, spectrum u = spectrum t + a)
    (g : Multiplicative H × Multiplicative H) (t : I × I) :
    letI := chart.translationAction H stable
    spectrum (g • t).1 = spectrum t.1 + g.1.toAdd.val ∧
      spectrum (g • t).2 = spectrum t.2 + g.2.toAdd.val :=
  ⟨spectrum_translatedPoint chart H stable g.1.toAdd t.1,
    spectrum_translatedPoint chart H stable g.2.toAdd t.2⟩

end SymPlGH.TwoSorted.SpectrumChart
