module

public import SymPlGH.Problem.Projecting.ProjectingSpiderCollapsedGraph
public import PlanarHom.PlanarSeparatedTreeQuotient

/-!
# Fibers of the spider port-collapse map

The host middle and left-star paths form one quotient class per left vertex.
Right-patch private vertices remain singleton classes. This identifies the
vertex-fiber premise needed by the separated-tree planarity theorem.
-/

@[expose] public section

namespace SymPlGH.ProjectingSpider
open PlanarHom.MultiGraph

variable {L R E : Type} [Fintype R] (I : Incidence L R E)
variable {d : PlaneDrawing I.ordinaryHostGraph} {r : ℝ} (T : d.Trimming r)
variable (k : R → ℕ)
  (order : ∀ u : R, Fin (k u) ≃ T.PortAt (.inr u))

/-- The left vertex owning a star, middle path, or its two ports. -/
def collapsedOwner :
    ((E × Bool) ⊕ Σ v : L ⊕ R, MixedPatchPrivate k v) → Option L
  | .inl (e, _) => some (I.left e)
  | .inr ⟨.inl l, _⟩ => some l
  | .inr ⟨.inr _, _⟩ => none

/-- A vertex has left owner `l` exactly when it collapses to `l`. -/
theorem collapsedOwner_some_iff (v)
    (l : L) :
    collapsedOwner I k v = some l ↔
      collapsedVertex I T k order v = .inl l := by
  cases v with
  | inl p => cases p with | mk e b => simp [collapsedOwner, collapsedVertex]
  | inr p =>
      rcases p with ⟨v,w⟩
      cases v with
      | inl l' => cases w; simp [collapsedOwner, collapsedVertex]
      | inr u => simp [collapsedOwner, collapsedVertex]

omit [Fintype R] in
/-- A vertex has no left owner exactly when it is a private vertex of a right spider. -/
theorem collapsedOwner_none_iff (v) :
    collapsedOwner I k v = none ↔
      ∃ u : R, ∃ w : FullSpiderPrivate (k u), v = .inr ⟨.inr u,w⟩ := by
  cases v with
  | inl p => cases p with | mk e b => simp [collapsedOwner]
  | inr p =>
      rcases p with ⟨v,w⟩
      cases v with
      | inl l =>
          cases w
          constructor
          · intro h; cases h
          · rintro ⟨u,a,h⟩; cases h
      | inr u =>
          constructor
          · intro _; exact ⟨u,w,rfl⟩
          · intro _; rfl

private noncomputable def rightPrivateCollapseEquiv :
    (Σ u : R, FullSpiderPrivate (k u)) ≃
      (Σ u : R, Fin (chainInternalCount (geometricLegs I T k order) u)) :=
  Equiv.sigmaCongrRight (fun u => fullSpiderPrivateChainEquiv
    (geometricLegs I T k order) u (k u)
    (geometricLegs_length I T k order u))

/-- Right private vertices remain injective under the collapse map. -/
theorem collapsedVertex_injective_of_none {v w}
    (hv : collapsedOwner I k v = none)
    (hw : collapsedOwner I k w = none)
    (h : collapsedVertex I T k order v = collapsedVertex I T k order w) :
    v = w := by
  obtain ⟨u,a,rfl⟩ := (collapsedOwner_none_iff I k v).mp hv
  obtain ⟨u',b,rfl⟩ := (collapsedOwner_none_iff I k w).mp hw
  have hh : rightPrivateCollapseEquiv I T k order ⟨u,a⟩ =
      rightPrivateCollapseEquiv I T k order ⟨u',b⟩ := by
    exact Sum.inr_injective h
  have hab := (rightPrivateCollapseEquiv I T k order).injective hh
  exact congrArg (fun z : Σ u : R, FullSpiderPrivate (k u) =>
    (Sum.inr ⟨Sum.inr z.1,z.2⟩ :
      (E × Bool) ⊕ Σ v : L ⊕ R, MixedPatchPrivate k v)) hab

/-- Exact quotient relation on the assembled vertices. -/
theorem collapsedVertex_eq_iff (v w) :
    collapsedVertex I T k order v = collapsedVertex I T k order w ↔
      v = w ∨ ∃ l : L,
        collapsedOwner I k v = some l ∧ collapsedOwner I k w = some l := by
  constructor
  · intro h
    cases hv : collapsedOwner I k v with
    | none =>
        cases hw : collapsedOwner I k w with
        | none => exact Or.inl (collapsedVertex_injective_of_none I T k order hv hw h)
        | some l =>
            have hright := (collapsedOwner_some_iff I T k order w l).mp hw
            have hleft := (collapsedOwner_none_iff I k v).mp hv
            obtain ⟨u,a,rfl⟩ := hleft
            rw [hright] at h
            cases h
    | some l =>
        have hleft := (collapsedOwner_some_iff I T k order v l).mp hv
        cases hw : collapsedOwner I k w with
        | none =>
            obtain ⟨u,a,rfl⟩ := (collapsedOwner_none_iff I k w).mp hw
            rw [hleft] at h
            cases h
        | some l' =>
            have hright := (collapsedOwner_some_iff I T k order w l').mp hw
            have hll : l = l' := Sum.inl_injective (hleft.symm.trans (h.trans hright))
            subst l'
            exact Or.inr ⟨l,rfl,rfl⟩
  · rintro (rfl | ⟨l,hv,hw⟩)
    · rfl
    · exact ((collapsedOwner_some_iff I T k order v l).mp hv).trans
        ((collapsedOwner_some_iff I T k order w l).mp hw).symm

end SymPlGH.ProjectingSpider
