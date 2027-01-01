module

public import SymPlGH.Problem.Ordered.OrderedBoundarySeam
public import PlanarHom.RankOne

/-!
# Incidence degrees at an ordered seam

Joining neutral ports sums their degrees. The two old private
vertex sets and the two retained intervals keep their original
degrees and tags. Every parallel occurrence is counted, and a
loop contributes both of its incidences.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open PlanarHom PlanarHom.MultiGraph
open scoped Classical BigOperators

local instance (priority := 10000) seamDecidableEq (α : Type*) : DecidableEq α :=
  Classical.decEq α

variable {a b c : ℕ} {V W E F S : Type}

/-- The left seam vertex map is injective. -/
theorem seamLeft_injective :
    Function.Injective (seamLeft (a := a) (b := b) (c := c) (V := V) (W := W)) := by
  rintro (i | (j | v)) (i' | (j' | v')) equal <;> simp_all [seamLeft]

/-- The right seam inclusion is injective. -/
theorem seamRight_injective :
    Function.Injective (seamRight (a := a) (b := b) (c := c) (V := V) (W := W)) := by
  rintro (i | (j | w)) (i' | (j' | w')) equal <;> simp_all [seamRight]

/-- Exactly the matched seam ports are identified by the two
vertex maps. -/
theorem seamLeft_eq_seamRight_iff
    (u : Fin a ⊕ (Fin b ⊕ V)) (v : Fin c ⊕ (Fin b ⊕ W)) :
    seamLeft u = seamRight v ↔ ∃ i : Fin b, u = .inr (.inl i) ∧ v = .inr (.inl i) := by
  rcases u with i | (j | u) <;> rcases v with k | (l | v) <;>
    simp [seamLeft,seamRight]
  · have disjoint : (Fin.castAdd c i : Fin (a+c)).val ≠ (Fin.natAdd a k.rev).val := by
      exact (i.isLt.trans_le (Nat.le_add_right a k.rev.val)).ne
    exact fun eq => disjoint (congrArg Fin.val eq)
  · exact eq_comm

variable [Fintype E] [Fintype F]
variable (G : MultiGraph (Fin a ⊕ (Fin b ⊕ V)) E) (H : MultiGraph (Fin c ⊕ (Fin b ⊕ W)) F)

private theorem boundarySeam_degree_at
    (z : Fin (a+c) ⊕ (Fin b ⊕ (V ⊕ W))) :
    (boundarySeamGraph G H).degree z =
      ((Finset.univ.filter (fun e : E => seamLeft (G.src e) = z)).card +
        (Finset.univ.filter (fun e : F => seamRight (H.src e) = z)).card) +
      ((Finset.univ.filter (fun e : E => seamLeft (G.dst e) = z)).card +
        (Finset.univ.filter (fun e : F => seamRight (H.dst e) = z)).card) := by
  simp only [MultiGraph.degree, Finset.card_filter, Fintype.sum_sum_type]
  rfl

/-- On the left piece only its shared ports gain extra incidence
degree from the right piece. -/
theorem boundarySeam_degree_left (u : Fin a ⊕ (Fin b ⊕ V)) :
    (boundarySeamGraph G H).degree (seamLeft u) =
      G.degree u + match u with
      | .inr (.inl j) => H.degree (.inr (.inl j))
      | _ => 0 := by
  rw [boundarySeam_degree_at]
  rcases u with i | (j | v)
  · have untouched (x : Fin c ⊕ (Fin b ⊕ W)) :
        seamRight (V := V) x ≠ seamLeft (.inl i) := by
      intro eq
      obtain ⟨k,h,_⟩ := (seamLeft_eq_seamRight_iff _ _).mp eq.symm
      cases h
    simp [seamLeft_injective.eq_iff, untouched, MultiGraph.degree]
  · have matchPoint : seamLeft (W := W) (.inr (.inl j) : Fin a ⊕ (Fin b ⊕ V)) =
        seamRight (V := V) (.inr (.inl j) : Fin c ⊕ (Fin b ⊕ W)) := rfl
    have there (x : Fin c ⊕ (Fin b ⊕ W)) :
        seamRight (V := V) x = seamLeft (.inr (.inl j) : Fin a ⊕ (Fin b ⊕ V)) ↔
          x = .inr (.inl j) := by rw [matchPoint,seamRight_injective.eq_iff]
    simp only [seamLeft_injective.eq_iff, there, MultiGraph.degree]
    ac_rfl
  · have untouched (x : Fin c ⊕ (Fin b ⊕ W)) :
        seamRight (a := a) x ≠ seamLeft (.inr (.inr v)) := by
      intro eq
      obtain ⟨k,h,_⟩ := (seamLeft_eq_seamRight_iff _ _).mp eq.symm
      cases h
    simp [seamLeft_injective.eq_iff, untouched, MultiGraph.degree]

/-- The analogous degree formula at every vertex of the reflected
right piece. -/
theorem boundarySeam_degree_right (u : Fin c ⊕ (Fin b ⊕ W)) :
    (boundarySeamGraph G H).degree (seamRight u) =
      H.degree u + match u with
      | .inr (.inl j) => G.degree (.inr (.inl j))
      | _ => 0 := by
  rw [boundarySeam_degree_at]
  rcases u with i | (j | v)
  · have untouched (x : Fin a ⊕ (Fin b ⊕ V)) :
        seamLeft (W := W) x ≠ seamRight (.inl i) := by
      intro eq
      obtain ⟨k,_,h⟩ := (seamLeft_eq_seamRight_iff _ _).mp eq
      cases h
    simp [seamRight_injective.eq_iff, untouched, MultiGraph.degree]
  · have matchPoint : seamRight (V := V) (.inr (.inl j) : Fin c ⊕ (Fin b ⊕ W)) =
        seamLeft (W := W) (.inr (.inl j) : Fin a ⊕ (Fin b ⊕ V)) := rfl
    have there (x : Fin a ⊕ (Fin b ⊕ V)) :
        seamLeft (W := W) x = seamRight (.inr (.inl j) : Fin c ⊕ (Fin b ⊕ W)) ↔
          x = .inr (.inl j) := by rw [matchPoint,seamLeft_injective.eq_iff]
    simp only [seamRight_injective.eq_iff, there, MultiGraph.degree]
    ac_rfl
  · have untouched (x : Fin a ⊕ (Fin b ⊕ V)) :
        seamLeft (c := c) x ≠ seamRight (.inr (.inr v)) := by
      intro eq
      obtain ⟨k,_,h⟩ := (seamLeft_eq_seamRight_iff _ _).mp eq
      cases h
    simp [seamRight_injective.eq_iff, untouched, MultiGraph.degree]

end SymPlGH
