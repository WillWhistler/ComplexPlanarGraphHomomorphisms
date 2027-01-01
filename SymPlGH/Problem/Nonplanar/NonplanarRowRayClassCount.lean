module

public import SymPlGH.Problem.Nonplanar.NonplanarRowRayPPRelation
public import SymPlGH.Core.Finite.FiniteBiorthogonalRankBound

/-!
# At most `d` nonzero projective row classes

Choose one prefix from each distinct nonzero projective row class.
The phase Gram matrix on those representatives has nonzero diagonal
and zero off-diagonal entries. It factors through the `d` final
colours, so a finite matrix-rank bound limits the number of classes.
This is a semantic cardinality bound, not a costed enumeration of the
classes or their representative prefixes.
-/

@[expose] public section

namespace SymPlGH.Problem

open scoped BigOperators Classical

variable {d n : ℕ}

/-- All nonzero projective rays of final-coordinate rows of `f`.
The zero ray is removed before counting Cai–Chen row classes. -/
noncomputable def nonplanarNonzeroRowRaySet
    (P : Statement.Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K) :
    Finset (Submodule P.K (Fin d → P.K)) := by
  classical
  exact (Finset.univ.image (fun row : Fin n → Fin d =>
    projectiveRay P.K (nonplanarRowVector f row))).erase ⊥

/-- A finite list of pairwise distinct nonzero row rays has length at
most the domain size. The index type may be empty. -/
theorem NonplanarRealizable.nonzeroRowRayRepresentatives_card_le
    (P : Statement.Presentation d)
    (L : WeightedLanguage P.K d)
    (hfinite : L.FiniteFrameAt (d * d))
    {f : (Fin (n + 1) → Fin d) → P.K}
    (hf : NonplanarRealizable L (n + 1) f)
    {I : Type*} [Fintype I] [DecidableEq I]
    (representative : I → Fin n → Fin d)
    (hnonzero : ∀ i, nonplanarRowVector f (representative i) ≠ 0)
    (hdistinct : ∀ i j, i ≠ j →
      projectiveRay P.K (nonplanarRowVector f (representative i)) ≠
        projectiveRay P.K (nonplanarRowVector f (representative j))) :
    Fintype.card I ≤ d := by
  let left : I → Fin d → P.K := fun i z =>
    f (Fin.snoc (representative i) z)
  let right : I → Fin d → P.K := fun i z =>
    f (Fin.snoc (representative i) z) ^
      (rootExponentOfPresentation P - 1)
  have hdiag (i : I) :
      (∑ z : Fin d, left i z * right i z) ≠ 0 := by
    have h := hf.phaseGram_nonzero_of_ray_eq P L hfinite
      (representative i) (representative i) (hnonzero i) rfl
    simpa only [left, right, nonplanarCrossGramKernel_append] using h
  have hoff (i j : I) (hij : i ≠ j) :
      (∑ z : Fin d, left i z * right j z) = 0 := by
    have hzero : nonplanarCrossGramKernel f
        (fun a => f a ^ (rootExponentOfPresentation P - 1))
        (Fin.append (representative i) (representative j)) = 0 := by
      by_contra hnonzero
      exact hdistinct i j hij
        (hf.phaseGram_nonzero_ray_eq P L hfinite
          (presentationComplexEmbedding P)
          (representative i) (representative j) hnonzero)
    simpa only [left, right, nonplanarCrossGramKernel_append] using hzero
  simpa using SymPlGH.Core.finiteBiorthogonalFamily_card_le
    left right hdiag hoff

/-- The full set of nonzero row classes has at most `d` elements.
The proof chooses one representative per distinct ray for the finite
rank bound; it does not compute those representatives. -/
theorem NonplanarRealizable.nonzeroRowRaySet_card_le
    (P : Statement.Presentation d)
    (L : WeightedLanguage P.K d)
    (hfinite : L.FiniteFrameAt (d * d))
    {f : (Fin (n + 1) → Fin d) → P.K}
    (hf : NonplanarRealizable L (n + 1) f) :
    (nonplanarNonzeroRowRaySet P f).card ≤ d := by
  classical
  let rays := nonplanarNonzeroRowRaySet P f
  let I := {ray : Submodule P.K (Fin d → P.K) // ray ∈ rays}
  have hchoose (i : I) :
      ∃ row : Fin n → Fin d,
        projectiveRay P.K (nonplanarRowVector f row) = i.val := by
    have hi : i.val ∈ Finset.univ.image
        (fun row : Fin n → Fin d =>
          projectiveRay P.K (nonplanarRowVector f row)) :=
      (Finset.mem_erase.mp i.property).2
    obtain ⟨row, _, hrow⟩ := Finset.mem_image.mp hi
    exact ⟨row, hrow⟩
  let representative : I → Fin n → Fin d :=
    fun i => Classical.choose (hchoose i)
  have hrepr (i : I) :
      projectiveRay P.K
        (nonplanarRowVector f (representative i)) = i.val :=
    Classical.choose_spec (hchoose i)
  have hnonzero (i : I) :
      nonplanarRowVector f (representative i) ≠ 0 := by
    intro hzero
    have hbot : i.val = ⊥ := by
      rw [← hrepr i]
      exact (projectiveRay_eq_bot_iff P.K _).mpr hzero
    exact (Finset.mem_erase.mp i.property).1 hbot
  have hdistinct (i j : I) (hij : i ≠ j) :
      projectiveRay P.K (nonplanarRowVector f (representative i)) ≠
        projectiveRay P.K (nonplanarRowVector f (representative j)) := by
    rw [hrepr i, hrepr j]
    intro h
    exact hij (Subtype.ext h)
  have hcard := hf.nonzeroRowRayRepresentatives_card_le
    P L hfinite representative hnonzero hdistinct
  simpa [rays, I] using hcard

end SymPlGH.Problem
