module

public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWFinisherSeparation

/-!
# Projective output colours for three finishers

The pair-separation determinant yields distinct projective output
classes. We use an explicit three-way colour: zero vector, the
vertical line, or a finite slope. This keeps the zero output visible
for the later nonzero-slope selection in Kowalczyk's Lemma 50.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Matrix Classical

variable {K : Type*} [Field K]

/-- `none` is the zero vector, `some none` is the vertical line,
and `some (some t)` is the line of slope `t`. -/
noncomputable def guoWilliamsProjectiveColor2
    (v : Fin 2 → K) : Option (Option K) :=
  if v 0 = 0 then
    if v 1 = 0 then none else some none
  else some (some (v 1 / v 0))

/-- Equal projective output colours have zero two-dimensional
determinant, including either zero-vector case. -/
theorem guoWilliamsProjectiveColor2_eq_implies_det_zero
    (v w : Fin 2 → K)
    (hcolor : guoWilliamsProjectiveColor2 v =
      guoWilliamsProjectiveColor2 w) :
    v 0 * w 1 - v 1 * w 0 = 0 := by
  by_cases hv0 : v 0 = 0
  · by_cases hw0 : w 0 = 0
    · simp [hv0, hw0]
    · by_cases hv1 : v 1 = 0
      · simp [guoWilliamsProjectiveColor2, hv0, hv1, hw0] at hcolor
      · simp [guoWilliamsProjectiveColor2, hv0, hv1, hw0] at hcolor
  · by_cases hw0 : w 0 = 0
    · by_cases hw1 : w 1 = 0
      · simp [guoWilliamsProjectiveColor2, hv0, hw0, hw1] at hcolor
      · simp [guoWilliamsProjectiveColor2, hv0, hw0, hw1] at hcolor
    · have hratio : v 1 / v 0 = w 1 / w 0 := by
        simpa [guoWilliamsProjectiveColor2, hv0, hw0] using hcolor
      have hcross : v 1 * w 0 = w 1 * v 0 :=
        (div_eq_div_iff hv0 hw0).mp hratio
      linear_combination -hcross

/-- Projective colours of a finisher family, with explicit zero and
vertical classes. -/
noncomputable def guoWilliamsFinisherColor
    (finisher : Fin 3 → Matrix (Fin 2) (Fin 3) K)
    (starter : Fin 3 → K) (i : Fin 3) : Option (Option K) :=
  guoWilliamsProjectiveColor2 ((finisher i) *ᵥ starter)

/-- Invertible finisher normals make the triple of projective colours
injective on every pairwise independent starter family. -/
theorem guoWilliamsFinisher_projectiveTriple_injective
    {A : Type*}
    (finisher : Fin 3 → Matrix (Fin 2) (Fin 3) K)
    (starter : A → Fin 3 → K)
    (hnormal : (guoWilliamsFinisherNormalMatrix finisher).det ≠ 0)
    (hstarter : ∀ a b, a ≠ b → starter a ⨯₃ starter b ≠ 0) :
    Function.Injective
      (fun a => (guoWilliamsFinisherColor finisher (starter a) 0,
        guoWilliamsFinisherColor finisher (starter a) 1,
        guoWilliamsFinisherColor finisher (starter a) 2)) := by
  intro a b hcolors
  by_contra hab
  obtain ⟨i, hdet⟩ := guoWilliamsFinisher_separates_pair
    finisher (starter a) (starter b) hnormal (hstarter a b hab)
  have hsame : guoWilliamsFinisherColor finisher (starter a) i =
      guoWilliamsFinisherColor finisher (starter b) i := by
    fin_cases i
    · exact congrArg (fun p => p.1) hcolors
    · exact congrArg (fun p => p.2.1) hcolors
    · exact congrArg (fun p => p.2.2) hcolors
  exact hdet (guoWilliamsProjectiveColor2_eq_implies_det_zero
    ((finisher i) *ᵥ starter a)
    ((finisher i) *ᵥ starter b) hsame)

/-- The complete algebraic and counting part of Lemma 49: one of
the three finishers has at least `n+2` distinct projective outputs
among `(n+1)^3+1` independent starter vectors. -/
theorem guoWilliamsFinisher_largeProjectiveImage
    (n : ℕ)
    (finisher : Fin 3 → Matrix (Fin 2) (Fin 3) K)
    (starter : Fin ((n + 1) ^ 3 + 1) → Fin 3 → K)
    (hnormal : (guoWilliamsFinisherNormalMatrix finisher).det ≠ 0)
    (hstarter : ∀ a b, a ≠ b → starter a ⨯₃ starter b ≠ 0) :
    n + 2 ≤ (@Finset.image _ _ (Classical.decEq _)
      (fun a => guoWilliamsFinisherColor finisher (starter a) 0)
      Finset.univ).card ∨
      n + 2 ≤ (@Finset.image _ _ (Classical.decEq _)
        (fun a => guoWilliamsFinisherColor finisher (starter a) 1)
        Finset.univ).card ∨
        n + 2 ≤ (@Finset.image _ _ (Classical.decEq _)
          (fun a => guoWilliamsFinisherColor finisher (starter a) 2)
          Finset.univ).card := by
  exact guoWilliams_threeFinisher_largeImage n
    (fun a => guoWilliamsFinisherColor finisher (starter a) 0)
    (fun a => guoWilliamsFinisherColor finisher (starter a) 1)
    (fun a => guoWilliamsFinisherColor finisher (starter a) 2)
    (guoWilliamsFinisher_projectiveTriple_injective
      finisher starter hnormal hstarter)

end SymPlGH.Bridge
