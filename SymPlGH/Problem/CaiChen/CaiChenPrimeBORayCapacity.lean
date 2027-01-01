module

public import SymPlGH.Problem.CaiChen.CaiChenPrimeBOOriginalTransport
public import SymPlGH.Problem.Nonplanar.NonplanarRowRayClassCount
public import SymPlGH.Core.ComplexBlockOrthogonalInner

/-!
# Row-class capacity from prime-purified Block Orthogonality

Distinct nonzero source row rays become Hermitian-orthogonal rows in
the fixed complex embedding. This gives the `d`-class bound without a
finite-frame assumption. It is a semantic bound, not an enumeration
algorithm.
-/

@[expose] public section

namespace SymPlGH.Problem

open scoped BigOperators Classical

variable {d n : ℕ}

private theorem ray_eq_of_embedded_proportional
    (P : Statement.Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (first second : Fin n → Fin d)
    (hfirst : nonplanarRowVector f first ≠ 0)
    (hprop : NonzeroRowProportional
      (fun colour => presentationComplexEmbedding P
        (f (Fin.snoc first colour)))
      (fun colour => presentationComplexEmbedding P
        (f (Fin.snoc second colour)))) :
    projectiveRay P.K (nonplanarRowVector f first) =
      projectiveRay P.K (nonplanarRowVector f second) := by
  have hpivot : ∃ colour : Fin d,
      f (Fin.snoc first colour) ≠ 0 := by
    by_contra hnone
    push Not at hnone
    apply hfirst
    funext colour
    exact hnone colour
  obtain ⟨colour, hcolour⟩ := hpivot
  obtain ⟨scalar, hscalar, hpoint⟩ := hprop
  obtain ⟨c, hc, hsource⟩ :=
    proportional_reflect_complexEmbedding
      (presentationComplexEmbedding P)
      (nonplanarRowVector f second)
      (nonplanarRowVector f first)
      colour hcolour scalar hscalar hpoint
  have hvector : nonplanarRowVector f second =
      c • nonplanarRowVector f first := by
    funext z
    simpa only [Pi.smul_apply, smul_eq_mul] using hsource z
  rw [hvector, projectiveRay_smul_nonzero P.K c hc]

/-- Any finite family of pairwise distinct nonzero source row rays
has at most `d` members under singleton prime-purified BO. -/
theorem primePurifiedSingletonBO_rowRayRepresentatives_card_le
    (P : Statement.Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (hBO : HasPrimePurifiedSingletonBO P f)
    {I : Type*} [Fintype I] [DecidableEq I]
    (representative : I → Fin n → Fin d)
    (hnonzero : ∀ i,
      nonplanarRowVector f (representative i) ≠ 0)
    (hdistinct : ∀ i j, i ≠ j →
      projectiveRay P.K (nonplanarRowVector f (representative i)) ≠
        projectiveRay P.K (nonplanarRowVector f (representative j))) :
    Fintype.card I ≤ d := by
  let embedded : I → Fin d → ℂ := fun i z =>
    presentationComplexEmbedding P
      (f (Fin.snoc (representative i) z))
  have hrow (i : I) : embedded i ≠ 0 := by
    intro hzero
    apply hnonzero i
    funext z
    apply (presentationComplexEmbedding P).injective
    have hz := congrFun hzero z
    simpa only [embedded, nonplanarRowVector, Pi.zero_apply,
      map_zero] using hz
  have hdiag (i : I) :
      (∑ z : Fin d, embedded i z * star (embedded i z)) ≠ 0 :=
    complex_row_self_pairing_ne_zero (embedded i) (hrow i)
  have hoff (i j : I) (hij : i ≠ j) :
      (∑ z : Fin d, embedded i z * star (embedded j z)) = 0 := by
    rcases primePurifiedSingletonBO_originalRowAlternative
        P f hBO (representative i) (representative j) with
      hprop | horth
    · exact False.elim
        (hdistinct i j hij
          (ray_eq_of_embedded_proportional
            P f (representative i) (representative j)
              (hnonzero i) hprop))
    · exact horth.inner_zero _ _
  simpa using SymPlGH.Core.finiteBiorthogonalFamily_card_le
    embedded (fun i z => star (embedded i z)) hdiag hoff

/-- Prime-purified BO bounds the full set of nonzero row rays by the
domain size, independently of a finite-frame certificate. -/
theorem primePurifiedSingletonBO_nonzeroRowRaySet_card_le
    (P : Statement.Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (hBO : HasPrimePurifiedSingletonBO P f) :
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
  have hcard := primePurifiedSingletonBO_rowRayRepresentatives_card_le
    P f hBO representative hnonzero hdistinct
  simpa [rays, I] using hcard

end SymPlGH.Problem
