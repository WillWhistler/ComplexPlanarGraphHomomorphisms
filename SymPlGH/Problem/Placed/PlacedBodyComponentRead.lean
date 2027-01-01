module

public import SymPlGH.Problem.Placed.PlacedBodyContraction

/-!
# Factor an exact placed-body contraction over its components

Each selected occurrence belongs to the component of both endpoints.
The restrictions keep the original owner, occurrence and boundary names.
Independent closed assignments therefore sum separately.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Set Kasteleyn
open scoped Classical BigOperators

variable {V E J : Type} {B K : Type*} {G : MultiGraph V E}

/-- A partition of the selected sites and occurrences respecting incidence. -/
structure BodyComponentPartition (S : SelectedSubgraph G) (J : Type) where
  site : V → J
  edge : E → J
  srcClass : ∀ e ∈ S.edges, site (G.src e) = edge e
  dstClass : ∀ e ∈ S.edges, site (G.dst e) = edge e

namespace BodyComponentPartition

variable {S : SelectedSubgraph G} (Q : BodyComponentPartition S J)

/-- A component uses only its original selected owners and edges. -/
def select (j : J) : SelectedSubgraph G where
  vertices := {v | v ∈ S.vertices ∧ Q.site v = j}
  edges := {e | e ∈ S.edges ∧ Q.edge e = j}
  source_mem e live := ⟨S.source_mem e live.1,(Q.srcClass e live.1).trans live.2⟩
  target_mem e live := ⟨S.target_mem e live.1,(Q.dstClass e live.1).trans live.2⟩

private def siteSplit : S.vertices ≃ Σ j : J, (Q.select j).vertices where
  toFun v := ⟨Q.site v.val,⟨v.val,⟨v.property,rfl⟩⟩⟩
  invFun v := ⟨v.2.val,v.2.property.1⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨j,v,live,label⟩
    change Q.site v = j at label
    subst j
    rfl

variable (F : PlacedBodyCoordinates (B := B) (K := K) G)

private def assignmentSplit :
    F.ClosedAssignment S ≃ ∀ j : J, F.ClosedAssignment (Q.select j) where
  toFun a := fun j e => a ⟨e.val,e.property.1⟩
  invFun a := fun e => a (Q.edge e.val) ⟨e.val,⟨e.property,rfl⟩⟩
  left_inv _ := rfl
  right_inv := by
    intro a
    funext j e
    obtain ⟨e,live,label⟩ := e
    change Q.edge e = j at label
    subst j
    rfl

/-- A free end of a component reads the same named global port. -/
def componentPins (pins : F.OpenAssignment S) (j : J) : F.OpenAssignment (Q.select j)
  | ⟨.inl a,⟨owner,openHere⟩⟩ => pins ⟨.inl a,⟨owner.1,by
      intro live
      apply openHere
      refine ⟨live,?_⟩
      rcases a with ⟨e,⟨⟩ | ⟨⟩⟩
      · exact (Q.dstClass e live).symm.trans owner.2
      · exact (Q.srcClass e live).symm.trans owner.2⟩⟩
  | ⟨.inr b,⟨owner,_⟩⟩ => pins ⟨.inr b,⟨owner.1,trivial⟩⟩

private theorem local_read (a : F.ClosedAssignment S) (pins : F.OpenAssignment S)
    (j : J) (v : (Q.select j).vertices) :
    F.siteAssignment S ⟨v.val,v.property.1⟩ a pins =
      F.siteAssignment (Q.select j) v (Q.assignmentSplit F a j) (Q.componentPins F pins j) := by
  funext p
  obtain ⟨⟨e,s⟩ | b, owned⟩ := p
  · by_cases live : e ∈ S.edges
    · have label : Q.edge e = j := by
        cases s
        · exact (Q.dstClass e live).symm.trans ((congrArg Q.site owned).trans v.property.2)
        · exact (Q.srcClass e live).symm.trans ((congrArg Q.site owned).trans v.property.2)
      have here : e ∈ (Q.select j).edges := ⟨live,label⟩
      simp only [PlacedBodyCoordinates.siteAssignment,live,here,↓reduceDIte]
      rfl
    · have absent : e ∉ (Q.select j).edges := fun h => live h.1
      simp only [PlacedBodyCoordinates.siteAssignment,live,absent,↓reduceDIte]
      rfl
  · rfl

private theorem assignmentWeight_eq [CommMonoid K] [Fintype J] [Finite V]
    (a : F.ClosedAssignment S) (pins : F.OpenAssignment S) :
    F.assignmentWeight S a pins =
      ∏ j : J, F.assignmentWeight (Q.select j) (Q.assignmentSplit F a j) (Q.componentPins F pins j) := by
  let _ : Fintype S.vertices := Fintype.ofFinite S.vertices
  let _ (j : J) : Fintype (Q.select j).vertices := Fintype.ofFinite (Q.select j).vertices
  let read (v : S.vertices) := F.tensor v.val (F.siteAssignment S v a pins)
  change (∏ v : S.vertices, read v) = _
  rw [← Q.siteSplit.symm.prod_comp read,Fintype.prod_sigma]
  refine Finset.prod_congr rfl (fun j _ => Finset.prod_congr rfl (fun v _ => ?_))
  exact congrArg (F.tensor v.val) (Q.local_read F a pins j v)

end BodyComponentPartition
end PlanarHom.MultiGraph
