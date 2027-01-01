module

public import SymPlGH.Problem.Ordered.OrderedBoundarySeamDegree

/-!
# Identify an interval join by its vertex addresses

The two constituent graphs use distinct addresses within each
piece. They meet precisely at the declared seam, and their
addresses cover the assembled graph. The resulting incidence
equivalence keeps the separately numbered edge occurrences.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open PlanarHom PlanarHom.MultiGraph

variable {a b c : ℕ} {V W X : Type}

abbrev BoundarySeamAddressing.LeftSite := Fin a ⊕ (Fin b ⊕ V)
open BoundarySeamAddressing
abbrev BoundarySeamAddressing.RightSite := Fin c ⊕ (Fin b ⊕ W)
abbrev JoinedSite := Fin (a+c) ⊕ (Fin b ⊕ (V ⊕ W))

/-- Two indexed pieces of the same addressed final graph. -/
structure BoundarySeamPlacement (a b c : ℕ) (V W X : Type) where
  left : LeftSite (a := a) (b := b) (V := V) ↪ X
  right : RightSite (c := c) (b := b) (W := W) ↪ X
  meets : ∀ x y, left x = right y ↔ ∃ i : Fin b, x = .inr (.inl i) ∧ y = .inr (.inl i)
  covers : ∀ x, (∃ v, left v = x) ∨ (∃ w, right w = x)

namespace BoundarySeamPlacement

variable (P : BoundarySeamPlacement a b c V W X)

/-- The address of a joined site. -/
def address : JoinedSite (a := a) (b := b) (c := c) (V := V) (W := W) → X
  | .inl i => Fin.addCases (fun j => P.left (.inl j)) (fun j => P.right (.inl j.rev)) i
  | .inr (.inl j) => P.left (.inr (.inl j))
  | .inr (.inr (.inl v)) => P.left (.inr (.inr v))
  | .inr (.inr (.inr w)) => P.right (.inr (.inr w))

/-- The seam address of the joined left site of `v` is the left address of `v`. -/
@[simp] theorem address_left (v : LeftSite (a := a) (b := b) (V := V)) :
    P.address (seamLeft v) = P.left v := by
  rcases v with i | (j | v)
  · simp [address,seamLeft]
  · rfl
  · rfl

/-- The seam address of the joined right site of `w` is the right address of `w`. -/
@[simp] theorem address_right (w : RightSite (c := c) (b := b) (W := W)) :
    P.address (seamRight w) = P.right w := by
  rcases w with i | (j | w)
  · simp [address,seamRight]
  · exact (P.meets _ _).mpr ⟨j,rfl,rfl⟩
  · rfl

private theorem joinedSite_covered (z : JoinedSite (a := a) (b := b) (c := c) (V := V) (W := W)) :
    (∃ v, seamLeft v = z) ∨ (∃ w, seamRight w = z) := by
  rcases z with i | (j | (v | w))
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) i
    · exact Or.inl ⟨.inl k,rfl⟩
    · exact Or.inr ⟨.inl k.rev,by simp [seamRight]⟩
  · exact Or.inl ⟨.inr (.inl j),rfl⟩
  · exact Or.inl ⟨.inr (.inr v),rfl⟩
  · exact Or.inr ⟨.inr (.inr w),rfl⟩

/-- The vertex address map of an interval join is injective. -/
theorem address_injective : Function.Injective P.address := by
  intro x y same
  rcases joinedSite_covered x with ⟨v,rfl⟩ | ⟨w,rfl⟩ <;>
    rcases joinedSite_covered y with ⟨v',rfl⟩ | ⟨w',rfl⟩
  · exact congrArg seamLeft (P.left.injective (by simpa only [address_left] using same))
  · rw [address_left,address_right] at same
    exact (seamLeft_eq_seamRight_iff v w').mpr ((P.meets v w').mp same)
  · rw [address_right,address_left] at same
    exact ((seamLeft_eq_seamRight_iff v' w).mpr ((P.meets v' w).mp same.symm)).symm
  · exact congrArg seamRight (P.right.injective (by simpa only [address_right] using same))

/-- The vertex address map of an interval join is surjective. -/
theorem address_surjective : Function.Surjective P.address := by
  intro x
  rcases P.covers x with ⟨v,read⟩ | ⟨w,read⟩
  · exact ⟨seamLeft v,(P.address_left v).trans read⟩
  · exact ⟨seamRight w,(P.address_right w).trans read⟩

/-- The exact vertex numbering read by the physical join. -/
def vertices : JoinedSite (a := a) (b := b) (c := c) (V := V) (W := W) ≃ X :=
  Equiv.ofBijective P.address ⟨P.address_injective,P.address_surjective⟩

/-- The left address of `v` is the vertex address of a joined site `w` exactly when `w` is the
    joined left site of `v`. -/
theorem left_at (v : LeftSite (a := a) (b := b) (V := V))
    (w : JoinedSite (a := a) (b := b) (c := c) (V := V) (W := W)) :
    P.left v = P.vertices w ↔ seamLeft v = w := by
  change P.left v = P.address w ↔ _
  rw [← P.address_left v,P.address_injective.eq_iff]

/-- The right address of `v` is the vertex address of a joined site `w` exactly when `w` is the
    joined right site of `v`. -/
theorem right_at (v : RightSite (c := c) (b := b) (W := W))
    (w : JoinedSite (a := a) (b := b) (c := c) (V := V) (W := W)) :
    P.right v = P.vertices w ↔ seamRight v = w := by
  change P.right v = P.address w ↔ _
  rw [← P.address_right v,P.address_injective.eq_iff]

variable {E F T : Type}
    (G : MultiGraph (LeftSite (a := a) (b := b) (V := V)) E)
    (H : MultiGraph (RightSite (c := c) (b := b) (W := W)) F)
    (target : MultiGraph X T)
    (edges : E ⊕ F ≃ T)
    (src : ∀ e, target.src (edges e) = e.elim (P.left ∘ G.src) (P.right ∘ H.src))
    (dst : ∀ e, target.dst (edges e) = e.elim (P.left ∘ G.dst) (P.right ∘ H.dst))

/-- Realize the exact incidence graph with the split and the
recursive right operator in their common address space. -/
def incidence : IncidenceEquiv (boundarySeamGraph G H) target where
  vertex := P.vertices
  edge := edges
  src_eq e := by
    rw [src]
    cases e with
    | inl e => exact (P.address_left (G.src e)).symm
    | inr e => exact (P.address_right (H.src e)).symm
  dst_eq e := by
    rw [dst]
    cases e with
    | inl e => exact (P.address_left (G.dst e)).symm
    | inr e => exact (P.address_right (H.dst e)).symm

end BoundarySeamPlacement
end SymPlGH
