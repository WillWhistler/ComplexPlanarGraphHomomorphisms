module

public import SymPlGH.Problem.Odd.OddSpectrumChartMass
public import Mathlib.GroupTheory.QuotientGroup.Basic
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
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.List.MinMax
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.TypeStar

/-!
# Quotients of a spectrum chart

Project both the ambient spectrum and the chart coordinates by a
subgroup. The projected coordinates remain exact when they separate
projected spectrum points. This holds for subgroups of the chart
kernel and for subgroups translating the spectrum into itself.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.SpectrumChart

variable {A I C : Type*} [AddCommGroup A] [AddCommGroup C]
variable {spectrum : I ↪ A}

/-- The points of the image spectrum, with equal images identified. -/
def QuotientPoints (spectrum : I ↪ A) (H : AddSubgroup A) : Type _ :=
  Quotient (Setoid.ker fun i => QuotientAddGroup.mk' H (spectrum i))

/-- Projection from an original index to the image spectrum. -/
def quotientPoint (spectrum : I ↪ A) (H : AddSubgroup A) (t : I) : QuotientPoints spectrum H :=
  Quotient.mk _ t

/-- The map from spectrum points to quotient points is surjective. -/
theorem quotientPoint_surjective (spectrum : I ↪ A) (H : AddSubgroup A) :
    Function.Surjective (quotientPoint spectrum H) := Quotient.mk_surjective

/-- The image spectrum embeds in the quotient of the ambient group. -/
def quotientSpectrum (spectrum : I ↪ A) (H : AddSubgroup A) : QuotientPoints spectrum H ↪ A ⧸ H where
  toFun := Quotient.lift (fun t => QuotientAddGroup.mk' H (spectrum t)) (fun _ _ eq => eq)
  inj' := by
    intro x y
    refine Quotient.inductionOn₂ x y (fun a b eq => Quotient.sound eq)

/-- The quotient spectrum of the quotient point of `t` is the image of `spectrum t` in the quotient
    group. -/
@[simp] theorem quotientSpectrum_point (spectrum : I ↪ A) (H : AddSubgroup A) (t : I) :
    quotientSpectrum spectrum H (quotientPoint spectrum H t) = QuotientAddGroup.mk' H (spectrum t) := rfl

/-- Two spectrum points have the same quotient point exactly when their difference lies in the
    subgroup. -/
theorem quotientPoint_eq_iff (spectrum : I ↪ A) (H : AddSubgroup A) (t u : I) :
    quotientPoint spectrum H t = quotientPoint spectrum H u ↔ spectrum t - spectrum u ∈ H := by
  rw [← (quotientSpectrum spectrum H).injective.eq_iff, quotientSpectrum_point, quotientSpectrum_point]
  exact QuotientAddGroup.eq_iff_sub_mem

/-- The projected readout uses the image of the ambient subgroup in
the coordinate group. -/
def quotientRead (chart : SpectrumChart spectrum C) (H : AddSubgroup A) :
    A ⧸ H →+ C ⧸ H.map chart.read :=
  QuotientAddGroup.map H (H.map chart.read) chart.read (fun a ha => ⟨a, ha, rfl⟩)

/-- The quotient read of the class of `a` is the class of the read of `a` modulo the image
    subgroup. -/
@[simp] theorem quotientRead_mk (chart : SpectrumChart spectrum C) (H : AddSubgroup A) (a : A) :
    chart.quotientRead H (QuotientAddGroup.mk' H a) = QuotientAddGroup.mk' (H.map chart.read) (chart.read a) := rfl

/-- Projected coordinates separate the projected spectrum. -/
def SeparatesQuotient (chart : SpectrumChart spectrum C) (H : AddSubgroup A) : Prop :=
  ∀ t u : I, chart.read (spectrum t - spectrum u) ∈ H.map chart.read → spectrum t - spectrum u ∈ H

/-- A chart separates the quotient by any subgroup contained in the kernel of its read map. -/
theorem separatesQuotient_of_le_ker (chart : SpectrumChart spectrum C) (H : AddSubgroup A)
    (sub : H ≤ chart.read.ker) : chart.SeparatesQuotient H := by
  intro t u live
  obtain ⟨a, ha, eq⟩ := AddSubgroup.mem_map.mp live
  have value : chart.read (spectrum t - spectrum u) = 0 := eq.symm.trans (sub ha)
  rw [map_sub, sub_eq_zero] at value
  rw [chart.read_injective value, sub_self]
  exact H.zero_mem

/-- A chart separates the quotient by any subgroup whose translations preserve the spectrum. -/
theorem separatesQuotient_of_stable (chart : SpectrumChart spectrum C) (H : AddSubgroup A)
    (stable : ∀ a ∈ H, ∀ t, ∃ u, spectrum u = spectrum t + a) : chart.SeparatesQuotient H := by
  intro t u live
  obtain ⟨a, ha, eq⟩ := AddSubgroup.mem_map.mp live
  obtain ⟨v, moved⟩ := stable a ha u
  have same : chart.read (spectrum v) = chart.read (spectrum t) := by
    rw [moved, map_add, eq, map_sub]
    abel
  have difference : spectrum t - spectrum u = a := by
    rw [← chart.read_injective same, moved]
    abel
  exact difference.symm ▸ ha

/-- The quotient chart is defined on the actual image spectrum. -/
def quotientChart (chart : SpectrumChart spectrum C) (H : AddSubgroup A) (separates : chart.SeparatesQuotient H) :
    SpectrumChart (quotientSpectrum spectrum H) (C ⧸ H.map chart.read) where
  read := chart.quotientRead H
  coords := Equiv.ofBijective (fun x => chart.quotientRead H (quotientSpectrum spectrum H x)) (by
    constructor
    · intro x y same
      obtain ⟨t, rfl⟩ := quotientPoint_surjective spectrum H x
      obtain ⟨u, rfl⟩ := quotientPoint_surjective spectrum H y
      apply (quotientPoint_eq_iff spectrum H t u).2
      apply separates
      simp only [quotientSpectrum_point, quotientRead_mk] at same
      rw [map_sub]
      exact QuotientAddGroup.eq_iff_sub_mem.mp same
    · intro y
      obtain ⟨c, rfl⟩ := QuotientAddGroup.mk'_surjective (H.map chart.read) y
      refine ⟨quotientPoint spectrum H (chart.coords.symm c), ?_⟩
      simp only [quotientSpectrum_point, quotientRead_mk, chart.agrees, Equiv.apply_symm_apply])
  agrees _ := rfl

/-- Taking the representative in a chart commutes with projection. -/
theorem quotientPoint_representative (chart : SpectrumChart spectrum C) (H : AddSubgroup A)
    (separates : chart.SeparatesQuotient H) (a : A) :
    quotientPoint spectrum H (chart.representative a) =
      (chart.quotientChart H separates).representative (QuotientAddGroup.mk' H a) := by
  apply (chart.quotientChart H separates).read_injective
  simp only [read_representative]
  change chart.quotientRead H (QuotientAddGroup.mk' H (spectrum (chart.representative a))) =
    chart.quotientRead H (QuotientAddGroup.mk' H a)
  rw [quotientRead_mk, quotientRead_mk, read_representative]

/-- Taking a chart translation also commutes with projection. -/
theorem quotientPoint_translate (chart : SpectrumChart spectrum C) (H : AddSubgroup A)
    (separates : chart.SeparatesQuotient H) (c : C) (t : I) :
    quotientPoint spectrum H (chart.translate c t) =
      (chart.quotientChart H separates).translate (QuotientAddGroup.mk' (H.map chart.read) c)
        (quotientPoint spectrum H t) := by
  apply (chart.quotientChart H separates).read_injective
  simp only [read_translate]
  change chart.quotientRead H (QuotientAddGroup.mk' H (spectrum (chart.translate c t))) =
    chart.quotientRead H (QuotientAddGroup.mk' H (spectrum t)) + QuotientAddGroup.mk' (H.map chart.read) c
  rw [quotientRead_mk, quotientRead_mk, read_translate, map_add]

end SymPlGH.TwoSorted.SpectrumChart
