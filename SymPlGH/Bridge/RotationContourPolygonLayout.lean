module

public import SymPlGH.Bridge.RotationContourNoncrossing
public import SymPlGH.Bridge.RotationContourTwoPageDrawing
public import PlanarHom.FisherPolygonRotation

/-!
# The polygon of a rotation as a graph on two pages

On the chosen contour, give each dart an original port `A` and a private
port `B`. The contour itself places `B` next to the next `A`. To recover
the polygon edges, connect `A` to its own `B` at an unselected dart, and
to the opposite dart's `B` at a selected dart. All edges that span a
selected pair fit on its side of the line. The private ports subdivide
the polygon edges exactly once.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Bridge.RotationContour

open Classical
open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.PlanarityLRRealization
open SymPlGH.Bridge.XZZCyclePatch

variable {E : Type}

/-- Reverse the darts of the edges in `S`. -/
def flipDart (S : Finset E) (a : Dart E) : Dart E :=
  if a.1 ∈ S then reversePerm E a else a

/-- Flipping a dart twice returns it. -/
@[simp] theorem flipDart_twice (S : Finset E) (a : Dart E) :
    flipDart S (flipDart S a) = a := by
  rcases a with ⟨e,b⟩
  by_cases he : e ∈ S <;> cases b <;> simp [flipDart, reversePerm, he]

/-- The vertices of the split contour: two copies of each dart. -/
abbrev SplitContourVertex (E : Type) := Dart E × Bool
/-- The edges of the split contour: the original edges and two copies of each dart. -/
abbrev SplitContourEdge (E : Type) := E ⊕ (Dart E ⊕ Dart E)

/-- The polygon of a rotation contour as a graph on two pages. -/
def splitContour (C : Equiv.Perm (Dart E)) (S : Finset E) :
    MultiGraph (SplitContourVertex E) (SplitContourEdge E) where
  src
    | .inl e => ((e,true),false)
    | .inr (.inl a) => (a,false)
    | .inr (.inr a) => (a,true)
  dst
    | .inl e => ((e,false),false)
    | .inr (.inl a) => (flipDart S a,true)
    | .inr (.inr a) => (C a,false)

/-- The page of an edge of the split contour. -/
def splitContourLeft (S : Finset E) : SplitContourEdge E → Bool
  | .inl e => decide (e ∈ S)
  | .inr _ => true

/-- Every edge of the split contour has distinct endpoints. -/
theorem splitContour_endpoints (C : Equiv.Perm (Dart E)) (S : Finset E)
    (e : SplitContourEdge E) : (splitContour C S).src e ≠ (splitContour C S).dst e := by
  rcases e with e | (a | a) <;> simp [splitContour]

private theorem splitContour_side_connector_distinct
    (C : Equiv.Perm (Dart E)) (S : Finset E)
    (hfix : ∀ a, flipped C S a ≠ a) (a b : Dart E)
    (ha : a = C b) (hb : flipDart S a = b) : False :=
  hfix a ((flipped_apply C S a).trans (congrArg C hb) |>.trans ha.symm)

theorem splitContour_endpoints_determine (C : Equiv.Perm (Dart E))
    (S : Finset E) (hfix : ∀ a, flipped C S a ≠ a) (e f : SplitContourEdge E) :
    let G := splitContour C S
    (G.src e = G.src f ∧ G.dst e = G.dst f) ∨
      (G.src e = G.dst f ∧ G.dst e = G.src f) → e = f := by
  rcases e with e | (a | a) <;> rcases f with f | (b | b) <;>
    simp [splitContour, Prod.mk.injEq]
  · exact fun h _ => h
  · exact splitContour_side_connector_distinct C S hfix a b
  · intro ha hb
    exact splitContour_side_connector_distinct C S hfix b a hb.symm ha.symm

def heightNat {n : ℕ} (r : Dart E ≃ Fin n) (a : SplitContourVertex E) : ℕ :=
  2 * (r a.1).val + a.2.toNat

theorem heightNat_injective {n : ℕ} (r : Dart E ≃ Fin n) :
    Function.Injective (heightNat r) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  have hpos : (r a).val = (r c).val := by
    cases b <;> cases d <;> simp [heightNat] at h <;> omega
  have hac : a = c := r.injective (Fin.ext hpos)
  subst c
  have hbd : b = d := by
    cases b <;> cases d <;> simp [heightNat] at h ⊢
  exact Prod.ext rfl hbd

theorem heightNat_lt {n : ℕ} (r : Dart E ≃ Fin n) (v : SplitContourVertex E) :
    heightNat r v < 2*n := by
  rcases v with ⟨a,b⟩
  have h := (r a).isLt
  cases b <;> simp [heightNat] <;> omega

def WeakIntervals (a b c d : ℕ) : Prop :=
  b ≤ c ∨ d ≤ a ∨
    (a ≤ c ∧ d ≤ b ∧ (a < c ∨ d < b)) ∨
    (c ≤ a ∧ b ≤ d ∧ (c < a ∨ b < d))

theorem WeakIntervals.symm {a b c d : ℕ} (h : WeakIntervals a b c d) :
    WeakIntervals c d a b := by
  unfold WeakIntervals at *
  omega

def BoundaryInterval (n lo hi : ℕ) : Prop :=
  hi = lo + 1 ∨ lo = 0 ∧ hi + 1 = 2*n

theorem boundaryInterval_weak {n a b c d : ℕ} (hb : BoundaryInterval n a b)
    (hd : d < 2*n) (hneq : ¬(a = c ∧ b = d)) :
    WeakIntervals a b c d := by
  unfold BoundaryInterval at hb
  unfold WeakIntervals
  omega

private theorem min_bounds {n : ℕ} (r : Dart E ≃ Fin n)
    (a b : SplitContourVertex E) :
    2 * min (r a.1).val (r b.1).val ≤ min (heightNat r a) (heightNat r b) ∧
      min (heightNat r a) (heightNat r b) ≤ 2 * min (r a.1).val (r b.1).val + 1 := by
  rcases a with ⟨a,i⟩
  rcases b with ⟨b,j⟩
  cases i <;> cases j <;> simp [heightNat] <;> omega

private theorem max_bounds {n : ℕ} (r : Dart E ≃ Fin n)
    (a b : SplitContourVertex E) :
    2 * max (r a.1).val (r b.1).val ≤ max (heightNat r a) (heightNat r b) ∧
      max (heightNat r a) (heightNat r b) ≤ 2 * max (r a.1).val (r b.1).val + 1 := by
  rcases a with ⟨a,i⟩
  rcases b with ⟨b,j⟩
  cases i <;> cases j <;> simp [heightNat] <;> omega

def BandInterval (outerLo outerHi lo hi : ℕ) : Prop :=
  (2*outerLo ≤ lo ∧ lo ≤ 2*outerLo + 1) ∧
    (2*outerHi ≤ hi ∧ hi ≤ 2*outerHi + 1) ∧
    (lo = 2*outerLo ∨ hi = 2*outerHi)

private theorem bandInterval_of_ports {n : ℕ} (r : Dart E ≃ Fin n) (a : Dart E)
    (b : Bool) :
    BandInterval (min (r a).val (r (reversePerm E a)).val)
      (max (r a).val (r (reversePerm E a)).val)
      (min (heightNat r (a,false)) (heightNat r (reversePerm E a,b)))
      (max (heightNat r (a,false)) (heightNat r (reversePerm E a,b))) := by
  refine ⟨min_bounds r (a,false) (reversePerm E a,b),
    max_bounds r (a,false) (reversePerm E a,b), ?_⟩
  have hne : (r a).val ≠ (r (reversePerm E a)).val := by
    intro h
    have he := r.injective (Fin.ext h)
    rcases a with ⟨e,c⟩
    cases c <;> simp [reversePerm] at he
  cases b <;> simp [heightNat] <;> omega

theorem bandInterval_weak_of_same {u v a b c d : ℕ}
    (hab : BandInterval u v a b) (hcd : BandInterval u v c d)
    (hneq : ¬(a = c ∧ b = d)) : WeakIntervals a b c d := by
  unfold BandInterval at *
  unfold WeakIntervals
  omega

theorem bandInterval_weak_of_order {u v w x a b c d : ℕ}
    (hab : BandInterval u v a b) (hcd : BandInterval w x c d)
    (horder : v < w ∨ x < u ∨ (u < w ∧ x < v) ∨ (w < u ∧ v < x)) :
    WeakIntervals a b c d := by
  unfold BandInterval at *
  unfold WeakIntervals
  omega

theorem boundary_or_band (C : Equiv.Perm (Dart E)) (S : Finset E)
    {n : ℕ} (r : Dart E ≃ Fin n) (hr : ∀ a, r (C a) = finRotate n (r a))
    (f : SplitContourEdge E) :
    let lo := min (heightNat r ((splitContour C S).src f))
      (heightNat r ((splitContour C S).dst f))
    let hi := max (heightNat r ((splitContour C S).src f))
      (heightNat r ((splitContour C S).dst f))
    BoundaryInterval n lo hi ∨
      ∃ e : E, splitContourLeft S f = decide (e ∈ S) ∧
        BandInterval (min (r (e,true)).val (r (e,false)).val)
          (max (r (e,true)).val (r (e,false)).val) lo hi := by
  rcases f with e | (⟨e,b⟩ | a)
  · right
    exact ⟨e, rfl, bandInterval_of_ports r (e,true) false⟩
  · by_cases he : e ∈ S
    · right
      refine ⟨e, by simp [splitContourLeft, he], ?_⟩
      cases b
      · simpa [splitContour, flipDart, he, reversePerm, min_comm (r (e,false)).val,
          max_comm (r (e,false)).val] using bandInterval_of_ports r (e,false) true
      · simpa [splitContour, flipDart, he, reversePerm] using bandInterval_of_ports r (e,true) true
    · left
      simp [splitContour, flipDart, he, heightNat, BoundaryInterval]
  · left
    have ha := (r a).isLt
    simp only [splitContour, heightNat, Bool.toNat_true, Bool.toNat_false,
      Nat.add_zero, hr, finRotate_value, BoundaryInterval]
    split_ifs <;> omega

/-- If the two sets of paired contour positions are internally
noncrossing, the subdivided polygon has a concrete plane drawing. -/
def splitContourDrawing (C : Equiv.Perm (Dart E)) (S : Finset E)
    {n : ℕ} (r : Dart E ≃ Fin n) (hr : ∀ a, r (C a) = finRotate n (r a))
    (hfix : ∀ a, flipped C S a ≠ a)
    (hbands : ∀ e f : E, e ≠ f → (e ∈ S ↔ f ∈ S) →
      PortNoncrossing (r (e,true)).val (r (e,false)).val
        (r (f,true)).val (r (f,false)).val) :
    PlaneDrawing (splitContour C S) := by
  let G := splitContour C S
  refine twoPageDrawing G (fun v => (heightNat r v : ℝ)) ?_
    (splitContourLeft S) (splitContour_endpoints C S) ?_
  · intro a b h
    change (heightNat r a : ℝ) = (heightNat r b : ℝ) at h
    exact heightNat_injective r (by exact_mod_cast h)
  · intro e f hef hleft
    let a := heightNat r (G.src e)
    let b := heightNat r (G.dst e)
    let c := heightNat r (G.src f)
    let d := heightNat r (G.dst f)
    have hneq : ¬(min a b = min c d ∧ max a b = max c d) := by
      intro h
      have heq : (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by omega
      apply hef
      apply splitContour_endpoints_determine C S hfix e f
      rcases heq with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
      · exact Or.inl ⟨heightNat_injective r h₁, heightNat_injective r h₂⟩
      · exact Or.inr ⟨heightNat_injective r h₁, heightNat_injective r h₂⟩
    have hw : WeakIntervals (min a b) (max a b) (min c d) (max c d) := by
      rcases boundary_or_band C S r hr e with hb | ⟨e₀,he₀,he⟩
      · apply boundaryInterval_weak hb _ hneq
        exact max_lt (heightNat_lt r (G.src f)) (heightNat_lt r (G.dst f))
      rcases boundary_or_band C S r hr f with hb | ⟨f₀,hf₀,hf⟩
      · apply WeakIntervals.symm
        apply boundaryInterval_weak hb _ (fun h => hneq ⟨h.1.symm,h.2.symm⟩)
        exact max_lt (heightNat_lt r (G.src e)) (heightNat_lt r (G.dst e))
      by_cases h : e₀ = f₀
      · subst f₀
        exact bandInterval_weak_of_same he hf hneq
      · apply bandInterval_weak_of_order he hf
        apply hbands e₀ f₀ h
        have hd := he₀.symm.trans (hleft.trans hf₀)
        by_cases he : e₀ ∈ S <;> by_cases hf : f₀ ∈ S <;> simp_all
    change WeakNoninterleaving (min (a : ℝ) b) (max (a : ℝ) b)
      (min (c : ℝ) d) (max (c : ℝ) d)
    rw [← Nat.cast_min, ← Nat.cast_max, ← Nat.cast_min, ← Nat.cast_max]
    unfold WeakIntervals at hw
    unfold WeakNoninterleaving
    exact_mod_cast hw

end SymPlGH.Bridge.RotationContour
