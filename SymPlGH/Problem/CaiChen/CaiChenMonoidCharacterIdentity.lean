module

public import Mathlib.LinearAlgebra.LinearIndependent.Basic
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
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Order.ConditionallyCompletePartialOrder.Indexed
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.TypeStar

/-!
# Finite identities among monoid characters

Liu–Meng, arXiv:2608.14845, Lemma 5.6 and Theorem 5.7 reduce a
universal identity on generated CSP tables to one exact coefficient
sum per equality class of monomial characters. Mathlib proves
Dedekind's independence theorem for monoid homomorphisms. This module
proves the finite grouping consequence, including repeated characters.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open scoped BigOperators Classical

variable {M L ι : Type*} [Monoid M] [Field L] [Fintype ι]

/-- Sum the coefficients of all terms with the same character. -/
noncomputable def characterClassCoefficient
    (characters : ι → M →* L) (coefficients : ι → L)
    (character : M →* L) : L := by
  classical
  exact ∑ i ∈ Finset.univ with characters i = character,
    coefficients i

/-- Grouping a finite character sum by equal characters preserves
its value at each monoid element. -/
theorem characterSum_eq_grouped
    (characters : ι → M →* L) (coefficients : ι → L)
    (x : M) :
    (∑ i : ι, coefficients i * characters i x) =
      ∑ character ∈ (Finset.univ.image characters),
        characterClassCoefficient characters coefficients character *
          character x := by
  classical
  let support : Finset (M →* L) := Finset.univ.image characters
  let tagged : ι → support := fun i =>
    ⟨characters i,
      Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
  have hgroup :
      (∑ character : support,
        (∑ i ∈ Finset.univ with tagged i = character,
          coefficients i) * character.val x) =
      ∑ i : ι, coefficients i * characters i x := by
    calc
      _ = ∑ character : support,
          ∑ i ∈ Finset.univ with tagged i = character,
            coefficients i * characters i x := by
        apply Finset.sum_congr rfl
        intro character _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i hi
        have hsame : characters i = character.val :=
          congrArg Subtype.val (Finset.mem_filter.mp hi).2
        rw [hsame]
      _ = _ := by
        simpa using
          (Finset.sum_fiberwise
            (s := Finset.univ) (g := tagged)
            (f := fun i => coefficients i * characters i x))
  rw [← hgroup]
  unfold characterClassCoefficient
  rw [Finset.sum_subtype support (fun _ => Iff.rfl)]
  apply Finset.sum_congr rfl
  intro character
  simp only [Finset.mem_univ, forall_const]
  congr 1
  apply Finset.sum_congr
  · ext i
    simp [tagged, Subtype.ext_iff]
  · intro i _
    rfl

/-- A finite sum of characters is the zero function precisely when
the coefficients in every character-equality class sum to zero. -/
theorem characterSum_zero_iff_classCoefficients_zero
    (characters : ι → M →* L) (coefficients : ι → L) :
    (∀ x : M, ∑ i : ι, coefficients i * characters i x = 0) ↔
      ∀ character : M →* L,
        characterClassCoefficient characters coefficients character = 0 := by
  classical
  let support : Finset (M →* L) := Finset.univ.image characters
  let grouped : support → L := fun character =>
    characterClassCoefficient characters coefficients character.val
  have hgroup (x : M) :
      (∑ i : ι, coefficients i * characters i x) =
        ∑ character : support, grouped character * character.val x := by
    calc
      _ = ∑ character ∈ support,
          characterClassCoefficient characters coefficients character *
            character x := by
        simpa only [support] using
          characterSum_eq_grouped characters coefficients x
      _ = _ := by
        rw [Finset.sum_subtype support (fun _ => Iff.rfl)]
  constructor
  · intro hzero character
    by_cases hmem : character ∈ support
    · let selected : support := ⟨character, hmem⟩
      have hindependent : LinearIndependent L
          (fun item : support => (item.val : M → L)) :=
        (linearIndependent_monoidHom M L).comp
          (fun item : support => item.val) Subtype.val_injective
      have hlinear :
          ∑ item ∈ Finset.univ,
            grouped item • (item.val : M → L) = 0 := by
        ext x
        simp only [Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, Pi.zero_apply]
        exact (hgroup x).symm.trans (hzero x)
      have hselected :=
        (linearIndependent_iff'.mp hindependent)
          Finset.univ grouped hlinear selected
          (Finset.mem_univ selected)
      exact hselected
    · unfold characterClassCoefficient
      apply Finset.sum_eq_zero
      intro i hi
      have hsame := (Finset.mem_filter.mp hi).2
      have : character ∈ support := by
        change character ∈ Finset.univ.image characters
        exact Finset.mem_image.mpr
          ⟨i, Finset.mem_univ i, hsame⟩
      exact (hmem this).elim
  · intro hzero x
    rw [hgroup]
    apply Finset.sum_eq_zero
    intro character _
    change characterClassCoefficient characters coefficients
      character.val * character.val x = 0
    rw [hzero character.val]
    ring

/-- A nonzero class coefficient gives a monoid element witnessing
failure of the universal identity. -/
theorem exists_characterSum_ne_zero_of_classCoefficient_ne_zero
    (characters : ι → M →* L) (coefficients : ι → L)
    (hclass : ∃ character : M →* L,
      characterClassCoefficient characters coefficients character ≠ 0) :
    ∃ x : M, (∑ i : ι,
      coefficients i * characters i x) ≠ 0 := by
  by_contra hnone
  push_neg at hnone
  obtain ⟨character, hnonzero⟩ := hclass
  exact hnonzero
    ((characterSum_zero_iff_classCoefficients_zero
      characters coefficients).mp hnone character)

end SymPlGH.Problem.CaiChen
