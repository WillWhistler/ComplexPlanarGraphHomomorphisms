module

public import SymPlGH.Bridge.BooleanCSPCaiFuXZZ.BooleanCSPCaiFuXZZCyclePatchArches

/-!
# Drawing arcs on both sides of a line

Each edge receives one side of the line. Distinct edges on that side
may share endpoints but their intervals may only be disjoint or
properly nested. The two open half-planes separate the two pages.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Bridge.RotationContour

open unitInterval
open PlanarHom.MultiGraph PlanarHom.PlanarityLRRealization
open SymPlGH.Bridge.XZZCyclePatch

def RotationContourTwoPageDrawing.reflect (p : Plane) : Plane := (-p.1, p.2)
open RotationContourTwoPageDrawing

private theorem reflect_injective : Function.Injective reflect := by
  intro p q h
  have h₁ := congrArg (fun z : Plane => z.1) h
  have h₂ := congrArg (fun z : Plane => z.2) h
  exact Prod.ext (neg_injective h₁) h₂

def pageArch (left : Bool) (a b : ℝ) : C(I, Plane) :=
  if left then (⟨reflect, by unfold reflect; fun_prop⟩ : C(Plane, Plane)).comp
    (arch 0 a b)
  else arch 0 a b

@[simp] theorem pageArch_zero (left : Bool) (a b : ℝ) :
    pageArch left a b 0 = (0, a) := by
  cases left <;> simp [pageArch, reflect]

@[simp] theorem pageArch_one (left : Bool) (a b : ℝ) :
    pageArch left a b 1 = (0, b) := by
  cases left <;> simp [pageArch, reflect]

theorem pageArch_injective (left : Bool) {a b : ℝ} (hab : a ≠ b) :
    Function.Injective (pageArch left a b) := by
  intro s t h
  apply arch_injective_of_ne 0 a b hab
  cases left
  · exact h
  · exact reflect_injective h

theorem pageArch_first_sign (left : Bool) {a b : ℝ} (hab : a ≠ b)
    (t : I) (ht : Inside t) :
    if left then (pageArch left a b t).1 < 0 else 0 < (pageArch left a b t).1 := by
  have h := arch_right_of_ne 0 a b hab t ht
  cases left <;> simpa [pageArch, reflect] using h

theorem pageArch_open_disjoint (left : Bool) (a b c d : ℝ)
    (hab : a ≠ b) (hcd : c ≠ d)
    (horder : WeakNoninterleaving (min a b) (max a b) (min c d) (max c d))
    (s t : I) (hs : Inside s) (ht : Inside t) :
    pageArch left a b s ≠ pageArch left c d t := by
  intro h
  apply arch_open_disjoint_of_weak a b c d hab hcd horder s t hs ht
  cases left
  · exact h
  · exact reflect_injective h

/-- A concrete plane drawing from noninterleaving edge intervals on
each of two sides of the same vertex line. -/
def twoPageDrawing {V E : Type*} (G : PlanarHom.MultiGraph V E)
    (height : V → ℝ) (hinj : Function.Injective height) (left : E → Bool)
    (hends : ∀ e, G.src e ≠ G.dst e)
    (horder : ∀ e f, e ≠ f → left e = left f →
      WeakNoninterleaving
        (min (height (G.src e)) (height (G.dst e)))
        (max (height (G.src e)) (height (G.dst e)))
        (min (height (G.src f)) (height (G.dst f)))
        (max (height (G.src f)) (height (G.dst f)))) : PlaneDrawing G where
  point v := (0, height v)
  point_injective := fun _ _ h => hinj (congrArg Prod.snd h)
  curve e := pageArch (left e) (height (G.src e)) (height (G.dst e))
  curve_zero e := pageArch_zero _ _ _
  curve_one e := pageArch_one _ _ _
  interior_injective := by
    intro e f s t hs ht h
    by_cases hef : e = f
    · subst f
      exact ⟨rfl, pageArch_injective _ (hinj.ne (hends e)) h⟩
    have hpage : left e = left f := by
      have he := pageArch_first_sign (left e) (hinj.ne (hends e)) s hs
      have hf := pageArch_first_sign (left f) (hinj.ne (hends f)) t ht
      have hh := congrArg Prod.fst h
      cases hepage : left e <;> cases hfpage : left f <;>
        simp [hepage, hfpage] at he hf hh ⊢ <;> linarith
    rw [← hpage] at h
    exact (pageArch_open_disjoint _ _ _ _ _ (hinj.ne (hends e))
      (hinj.ne (hends f)) (horder e f hef hpage) s t hs ht h).elim
  interior_avoids := by
    intro e t ht v h
    have he := pageArch_first_sign (left e) (hinj.ne (hends e)) t ht
    have hh := congrArg Prod.fst h
    cases hepage : left e <;> simp [hepage] at he hh <;> linarith

end SymPlGH.Bridge.RotationContour
