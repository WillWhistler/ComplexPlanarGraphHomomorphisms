module

public import SymPlGH.Paper.Section14RecordPlusEntryIslandProduct

/-!
# The strip step of the island comparison (Lemma 14.37, Section 14.10)

A strip on a word `Y` of the island core is the enlarged strip followed by the enlarged child between the identities
of `Y` and `Yᵛ`; in the expansion `D⁺` it is the crossing of the colour wire with `Y` after the cup `Y Yᵛ`, followed by
the child tree between the identities of `Y` and `Yᵛ`. When the child of the island core matches the child tree wrapped
in its rail, the strip matches the crossing wrapped in the rail of `Y U Yᵛ` (`halfU_strip_step`): the enlarged strip
is the bare strip on the middle strand with the two rails crossing `Y` and `Yᵛ` (`EnlargedStripLaw`), the crossings of
the rails pass the reference past `Y` and `Yᵛ` (their squares with the passages), and the rail of `Y U Yᵛ` is the rail
of `U` with the rails crossing `Y` and `Yᵛ` on its two sides.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open Matrix SymPlGH.Evaluation.Odd.Record
open scoped BigOperators Kronecker

section Core

variable {K : Type} [CommRing K] {Λ Ty Tyv Tv Ta Iu : Type} [Fintype Λ] [Fintype Ty] [Fintype Tyv] [Fintype Tv]
  [Fintype Ta] [Fintype Iu]

set_option maxHeartbeats 4000000 in
/-- **The strip step on index functions**: the enlarged strip (the left rail crossing `Y` by `D`, the bare strip on the
middle strand, the right rail crossing `Yᵛ` by `D'`) after the child wrapped in its rail, between the passages of `Y`
and `Yᵛ`, is the child after the crossing of the colour with `Y`, between the passages of `Y` and `Yᵛ`, wrapped in the
rail of `Y U Yᵛ`: the crossings of the rails move the passages of `Y` and `Yᵛ` past those of the rails (`hDl`, `hDr`),
join the rail of `U` into that of `Y U Yᵛ` (`hJ`), and the bare strip after the identification of the strand is the
identification after the crossing (`hstrip`). -/
theorem strip_core (Ly : Λ → Ty → Ty → Λ → K) (Lv Lv' : Λ → Tv → Tv → Λ → K) (Ra Ra' : Λ → Ta → Ta → Λ → K)
    (Ryv : Λ → Tyv → Tyv → Λ → K) (Hc : Λ → Iu → Ta → Λ → K) (cp : Ta → Tv → K) (Jc : Tv → Iu → Ta → K)
    (D : Ty → Tv → Tv → Ty → K) (D' : Ta → Tyv → Tyv → Ta → K) (strip : Tv → Ty → Tv → Tyv → K)
    (Xm : Ty → Ta → Tyv → Ta → K) (Jt : Tv → Ty → Iu → Tyv → Ta → K)
    (sl : Ty → Tv → Tv → Ta → Tyv → K)
    (i : Λ) (oY : Ty) (oYv : Tyv) (zV zC : Tv) (zA : Ta) (j : Λ)
    (hDl : ∀ o₁ o₂ q₁ q₂ s', ∑ m₁, ∑ m₂, (∑ s, Ly i o₁ m₁ s * Lv s o₂ m₂ s') * D m₁ m₂ q₁ q₂ =
      ∑ a, ∑ b, D o₁ o₂ a b * ∑ s, Lv' i a q₁ s * Ly s b q₂ s')
    (hDr : ∀ t' o₁ o₂ q₁ q₂, ∑ m₁, ∑ m₂, (∑ t, Ra t' o₁ m₁ t * Ryv t o₂ m₂ j) * D' m₁ m₂ q₁ q₂ =
      ∑ a, ∑ b, D' o₁ o₂ a b * ∑ t, Ryv t' a q₁ t * Ra' t b q₂ j)
    (hsl : ∀ mY mV mC mA mYv, sl mY mV mC mA mYv =
      ∑ yi, ∑ yi', D mY mV zV yi * strip zC yi mC yi' * D' mA mYv yi' zA)
    (hJ : ∀ XV XY XU XYd XA, Jt XV XY XU XYd XA = ∑ xV, ∑ xA, D oY xV XV XY * Jc xV XU xA * D' xA oYv XYd XA)
    (hstrip : ∀ yi c'' yi', ∑ c', strip zC yi c' yi' * cp c'' c' = ∑ c₀, Xm yi c'' yi' c₀ * cp c₀ zC) :
    (∑ mY, ∑ mV, ∑ mC, ∑ mA, ∑ mYv, (∑ s, ∑ t, Ly i oY mY s * ((∑ xV, ∑ xU, ∑ xA, Jc xV xU xA *
        ∑ s', ∑ t', Lv s xV mV s' * ((∑ c'', Hc s' xU c'' t' * cp c'' mC) * Ra t' xA mA t)) * Ryv t oYv mYv j)) *
        sl mY mV mC mA mYv) =
      ∑ XV, ∑ XY, ∑ XU, ∑ XYd, ∑ XA, Jt XV XY XU XYd XA * ∑ s, ∑ t, Lv' i XV zV s *
        ((∑ c₀, (∑ mY, ∑ mA, ∑ mYd, (∑ s₁, ∑ t₁, Ly s XY mY s₁ * (Hc s₁ XU mA t₁ * Ryv t₁ XYd mYd t)) *
          Xm mY mA mYd c₀) * cp c₀ zC) * Ra' t XA zA j) := by
  have h1 : (∑ mY, ∑ mV, ∑ mC, ∑ mA, ∑ mYv, (∑ s, ∑ t, Ly i oY mY s * ((∑ xV, ∑ xU, ∑ xA, Jc xV xU xA *
        ∑ s', ∑ t', Lv s xV mV s' * ((∑ c'', Hc s' xU c'' t' * cp c'' mC) * Ra t' xA mA t)) * Ryv t oYv mYv j)) *
        sl mY mV mC mA mYv) =
      ∑ xV, ∑ xU, ∑ xA, Jc xV xU xA * ∑ yi, ∑ yi', ∑ s', ∑ t',
        (∑ m₁, ∑ m₂, (∑ s, Ly i oY m₁ s * Lv s xV m₂ s') * D m₁ m₂ zV yi) *
        ((∑ c'', Hc s' xU c'' t' * ∑ mC, strip zC yi mC yi' * cp c'' mC) *
          (∑ m₁, ∑ m₂, (∑ t, Ra t' xA m₁ t * Ryv t oYv m₂ j) * D' m₁ m₂ yi' zA)) := by
    simp (config := {maxSteps := 10000000}) only [hsl, Finset.mul_sum, Finset.sum_mul]
    simp (config := {maxSteps := 10000000}) only [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv
      ⟨fun p => (p.2.2.2.2.2.2.2.2.2.1, (p.2.2.2.2.2.2.2.2.2.2.1, (p.2.2.2.2.2.2.2.2.2.2.2.1, (p.2.2.2.2.2.1, (p.2.2.2.2.2.2.1, (p.2.2.2.2.2.2.2.2.2.2.2.2.1, (p.2.2.2.2.2.2.2.2.2.2.2.2.2.1, (p.2.2.2.1, (p.2.2.2.2.1, (p.2.2.2.2.2.2.2.2.1, (p.2.2.2.2.2.2.2.2.2.2.2.2.2.2, (p.2.2.1, (p.1, (p.2.1, p.2.2.2.2.2.2.2.1)))))))))))))),
       fun q => (q.2.2.2.2.2.2.2.2.2.2.2.2.1, (q.2.2.2.2.2.2.2.2.2.2.2.2.2.1, (q.2.2.2.2.2.2.2.2.2.2.2.1, (q.2.2.2.2.2.2.2.1, (q.2.2.2.2.2.2.2.2.1, (q.2.2.2.1, (q.2.2.2.2.1, (q.2.2.2.2.2.2.2.2.2.2.2.2.2.2, (q.2.2.2.2.2.2.2.2.2.1, (q.1, (q.2.1, (q.2.2.1, (q.2.2.2.2.2.1, (q.2.2.2.2.2.2.1, q.2.2.2.2.2.2.2.2.2.2.1)))))))))))))),
       fun _ => rfl, fun _ => rfl⟩ _ _ fun p => ?_
    simp only [Equiv.coe_fn_mk]
    ring
  rw [h1]
  simp (config := {maxSteps := 10000000}) only [hDl, hDr, hstrip]
  simp (config := {maxSteps := 10000000}) only [hJ, Finset.mul_sum, Finset.sum_mul]
  simp (config := {maxSteps := 10000000}) only [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv
    ⟨fun p => (p.2.2.2.2.2.2.2.2.2.2.2.2.1, (p.2.2.2.2.2.2.2.2.2.2.2.2.2.1, (p.2.1, (p.2.2.2.2.2.2.2.1, (p.2.2.2.2.2.2.2.2.1, (p.2.2.2.2.2.2.2.2.2.2.2.2.2.2, (p.2.2.2.2.2.2.2.2.2.1, (p.2.2.2.2.2.2.2.2.2.2.2.1, (p.2.2.2.1, (p.2.2.2.2.2.2.2.2.2.2.1, (p.2.2.2.2.1, (p.2.2.2.2.2.1, (p.2.2.2.2.2.2.1, (p.1, p.2.2.1)))))))))))))),
       fun q => (q.2.2.2.2.2.2.2.2.2.2.2.2.2.1, (q.2.2.1, (q.2.2.2.2.2.2.2.2.2.2.2.2.2.2, (q.2.2.2.2.2.2.2.2.1, (q.2.2.2.2.2.2.2.2.2.2.1, (q.2.2.2.2.2.2.2.2.2.2.2.1, (q.2.2.2.2.2.2.2.2.2.2.2.2.1, (q.2.2.2.1, (q.2.2.2.2.1, (q.2.2.2.2.2.2.1, (q.2.2.2.2.2.2.2.2.2.1, (q.2.2.2.2.2.2.2.1, (q.1, (q.2.1, q.2.2.2.2.2.1)))))))))))))),
       fun _ => rfl, fun _ => rfl⟩ _ _ fun p => ?_
  simp only [Equiv.coe_fn_mk]
  ring

end Core

end SymPlGH.Paper.Section14Record
