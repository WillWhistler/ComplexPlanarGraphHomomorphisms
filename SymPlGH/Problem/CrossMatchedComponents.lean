module

public import SymPlGH.Problem.SupportBlockAllReduction
public import SymPlGH.Problem.TwoSorted.TwoSortedBlock

/-!
# Support components of a matched cross block

Each nonzero cross edge joins colours at one common site.
A pair of colours at a site connects its two full fibres.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open PlanarHom.RootedRestriction
open scoped Classical

variable {l r : ℕ} {I : Type}

/-- Read a common site on either shore of the symmetric block. -/
def jointCrossSite (left : Fin l → I) (right : Fin r → I) (v : Fin (l+r)) : I :=
  Sum.elim left right (finSumFinEquiv.symm v)

/-- The joint cross site of a left index is its left site. -/
@[simp] theorem jointCrossSite_left (left : Fin l → I) (right : Fin r → I) (a : Fin l) :
    jointCrossSite left right (Fin.castAdd r a) = left a := by
  change jointCrossSite left right (finSumFinEquiv (Sum.inl a)) = _
  simp [jointCrossSite]

/-- The joint cross site of a right index is its right site. -/
@[simp] theorem jointCrossSite_right (left : Fin l → I) (right : Fin r → I) (b : Fin r) :
    jointCrossSite left right (Fin.natAdd l b) = right b := by
  change jointCrossSite left right (finSumFinEquiv (Sum.inr b)) = _
  simp [jointCrossSite]

/-- Numbering the two physical fibres separately keeps their
original colours in the induced support block. -/
def jointCrossSiteFibreEquiv (left : Fin l → I) (right : Fin r → I) (site : I)
    (S : Finset (Fin (l+r))) (support : ∀ v, v ∈ S ↔ jointCrossSite left right v = site) :
    {i : Fin l // left i = site} ⊕ {j : Fin r // right j = site} ≃ {v : Fin (l+r) // v ∈ S} :=
  (Equiv.subtypeSum (p := fun v : Fin l ⊕ Fin r => v.elim left right = site)).symm.trans
    (finSumFinEquiv.subtypeEquiv fun v => by
      rw [support]
      simp only [jointCrossSite,Equiv.symm_apply_apply])

/-- The joint cross site fibre equivalence sends a left or right fibre element to its index in `Fin
    (l + r)`. -/
@[simp] theorem jointCrossSiteFibreEquiv_val
    (left : Fin l → I) (right : Fin r → I) (site : I) (S : Finset (Fin (l+r)))
    (support : ∀ v, v ∈ S ↔ jointCrossSite left right v = site)
    (v : {i : Fin l // left i = site} ⊕ {j : Fin r // right j = site}) :
    (jointCrossSiteFibreEquiv left right site S support v).val =
      finSumFinEquiv (v.map Subtype.val Subtype.val) := by
  cases v <;> rfl

set_option backward.isDefEq.respectTransparency false in
/-- Every cross site lies in a component. -/
theorem exists_crossSiteComponent
    (P : Presentation l r) (left : Fin l → I) (right : Fin r → I)
    (support : ∀ a b, P.block a b ≠ 0 ↔ left a = right b)
    (site : I) (a₀ : Fin l) (b₀ : Fin r) (atLeft : left a₀ = site) (atRight : right b₀ = site) :
    let A := P.symmetricBlockPresentation
    ∃ c : (colorSupport A.interaction.table A.interaction.symmetric).ConnectedComponent,
      ∀ v, v ∈ c.supp ↔ jointCrossSite left right v = site := by
  let G := colorSupport P.symmetricBlockPresentation.interaction.table P.symmetricBlockPresentation.interaction.symmetric
  have cross (a : Fin l) (b : Fin r) :
      G.Adj (Fin.castAdd r a) (Fin.natAdd l b) ↔ left a = right b := by
    have distinct : (Fin.castAdd r a : Fin (l+r)) ≠ Fin.natAdd l b := by
      intro same
      have side := congrArg (colourSide (leftColours := l) (rightColours := r)) same
      simp only [colourSide_left,colourSide_right] at side
      cases side
    change (Fin.castAdd r a ≠ Fin.natAdd l b ∧
      symmetricBlock P.block (Fin.castAdd r a) (Fin.natAdd l b) ≠ 0) ↔ _
    rw [and_iff_right distinct,symmetricBlock_left_right,support]
  have sameSite {x y : Fin (l+r)} (adjacent : G.Adj x y) :
      jointCrossSite left right x = jointCrossSite left right y := by
    obtain ⟨u,rfl⟩ := (finSumFinEquiv : Fin l ⊕ Fin r ≃ Fin (l+r)).surjective x
    obtain ⟨v,rfl⟩ := (finSumFinEquiv : Fin l ⊕ Fin r ≃ Fin (l+r)).surjective y
    rcases u with a | b <;> rcases v with a' | b'
    · exact (adjacent.2 (symmetricBlock_left_left P.block a a')).elim
    · change jointCrossSite left right (Fin.castAdd r a) = jointCrossSite left right (Fin.natAdd l b')
      rw [jointCrossSite_left,jointCrossSite_right]
      exact (cross a b').mp adjacent
    · change jointCrossSite left right (Fin.natAdd l b) = jointCrossSite left right (Fin.castAdd r a')
      rw [jointCrossSite_left,jointCrossSite_right]
      exact ((cross a' b).mp adjacent.symm).symm
    · exact (adjacent.2 (symmetricBlock_right_right P.block b b')).elim
  refine ⟨G.connectedComponentMk (Fin.castAdd r a₀),fun v => ?_⟩
  rw [SimpleGraph.ConnectedComponent.mem_supp_iff,SimpleGraph.ConnectedComponent.eq]
  constructor
  · intro path
    have same {u v : Fin (l+r)} (joined : G.Reachable u v) :
        jointCrossSite left right u = jointCrossSite left right v := by
      have chain := (SimpleGraph.reachable_iff_reflTransGen u v).mp joined
      clear joined
      induction chain with
      | refl => rfl
      | tail _ step prior => exact prior.trans (sameSite step)
    simpa only [jointCrossSite_left,atLeft] using same path
  · intro atSite
    obtain ⟨v,rfl⟩ := (finSumFinEquiv : Fin l ⊕ Fin r ≃ Fin (l+r)).surjective v
    rcases v with a | b
    · change jointCrossSite left right (Fin.castAdd r a) = site at atSite
      rw [jointCrossSite_left] at atSite
      exact ((cross a b₀).mpr (atSite.trans atRight.symm)).reachable.trans
        ((cross a₀ b₀).mpr (atLeft.trans atRight.symm)).symm.reachable
    · change jointCrossSite left right (Fin.natAdd l b) = site at atSite
      rw [jointCrossSite_right] at atSite
      exact ((cross a₀ b).mpr (atLeft.trans atSite.symm)).symm.reachable

end SymPlGH.TwoSorted
