module

public import SymPlGH.Problem.Fielded.FieldedComponentNumeric
public import Mathlib.Data.List.NodupEquivFin

/-!
# The written shore and edge addresses of a fielded component

The ordered part lists give explicit numberings of the selected
vertices and occurrences. These are the same sites that the
closed-selection construction retains.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.PlaneInput

variable (input : PlaneInput) (i : Fin input.completionComponentParts.length)

abbrev FieldedComponentNumbering.S := input.completionComponentSelection i
open FieldedComponentNumbering
abbrev FieldedComponentNumbering.source := input.completionComponentParts.get i

/-- Original left-shore numbers in the printed component. -/
def componentLeftAddresses : List ℕ := fieldedComponentLeft input.val.leftVertices (source input i)

/-- Original right-shore numbers in the printed component. -/
def componentRightAddresses : List ℕ := fieldedComponentRight input.val.leftVertices (source input i)

private theorem partNodup : (source input i).Nodup :=
  PlanarHom.GraphComponentCode.part_nodup input.markedMixedCode _ (List.get_mem _ _)

private theorem partAddress_lt (address : ℕ) (member : address ∈ source input i) :
    address < input.val.leftVertices + input.val.rightVertices :=
  PlanarHom.GraphComponentCode.part_vertex_lt input.markedMixedCode _ (List.get_mem _ _) address member

theorem componentLeftAddresses_nodup : (input.componentLeftAddresses i).Nodup :=
  (partNodup input i).filter _

theorem componentRightAddresses_nodup : (input.componentRightAddresses i).Nodup := by
  unfold componentRightAddresses fieldedComponentRight
  apply List.Nodup.map_on _ ((partNodup input i).filter _)
  intro a ha b hb same
  have left := of_decide_eq_true (List.mem_filter.mp ha).2
  have right := of_decide_eq_true (List.mem_filter.mp hb).2
  omega

theorem componentLeftAddress_lt (address : ℕ) (member : address ∈ input.componentLeftAddresses i) :
    address < input.val.leftVertices :=
  of_decide_eq_true (List.mem_filter.mp member).2

theorem componentRightAddress_lt (address : ℕ) (member : address ∈ input.componentRightAddresses i) :
    address < input.val.rightVertices := by
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp member
  have prefixSize := of_decide_eq_true (List.mem_filter.mp ha).2
  have size := partAddress_lt input i a (List.mem_filter.mp ha).1
  omega

theorem leftAddress_mem (v : Fin input.val.leftVertices) :
    v.val ∈ input.componentLeftAddresses i ↔ Sum.inl v ∈ (S input i).vertices := by
  change v.val ∈ fieldedComponentLeft input.val.leftVertices (source input i) ↔
    (input.completionVertexNumber (.inl v)).val ∈ source input i
  rw [input.completionVertexNumber_left]
  simp only [fieldedComponentLeft,List.mem_filter,decide_eq_true_eq,v.isLt,and_true]

theorem rightAddress_mem (v : Fin input.val.rightVertices) :
    v.val ∈ input.componentRightAddresses i ↔ Sum.inr v ∈ (S input i).vertices := by
  change v.val ∈ fieldedComponentRight input.val.leftVertices (source input i) ↔
    (input.completionVertexNumber (.inr v)).val ∈ source input i
  rw [input.completionVertexNumber_right]
  constructor
  · intro hv
    obtain ⟨a,ha,read⟩ := List.mem_map.mp hv
    have prefixSize := of_decide_eq_true (List.mem_filter.mp ha).2
    have number : a = input.val.leftVertices+v.val := by
      change a-input.val.leftVertices = v.val at read
      omega
    exact number ▸ (List.mem_filter.mp ha).1
  · intro hv
    exact List.mem_map.mpr ⟨input.val.leftVertices+v.val,List.mem_filter.mpr
      ⟨hv,decide_eq_true (Nat.le_add_right _ _)⟩,Nat.add_sub_cancel_left _ _⟩

def shoreNumbering_fieldedComponentNumbering {m : ℕ} (row : List ℕ) (unique : row.Nodup)
    (bounded : ∀ a ∈ row, a < m) (member : Fin m → Prop)
    (read : ∀ v : Fin m, v.val ∈ row ↔ member v) : Fin row.length ≃ Subtype member :=
  (List.Nodup.getEquiv row unique).trans
    { toFun := fun a => ⟨⟨a.val,bounded a.val a.property⟩,(read _).mp a.property⟩
      invFun := fun u => ⟨u.val.val,(read u.val).mpr u.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- The paid left numbering enumerates exactly the retained original sites. -/
def componentLeftNumbering :
    Fin (input.componentLeftAddresses i).length ≃ (S input i).LeftVertex :=
  shoreNumbering_fieldedComponentNumbering _ (componentLeftAddresses_nodup input i) (componentLeftAddress_lt input i)
    _ (leftAddress_mem input i)

/-- The paid right numbering enumerates exactly the retained original sites. -/
def componentRightNumbering :
    Fin (input.componentRightAddresses i).length ≃ (S input i).RightVertex :=
  shoreNumbering_fieldedComponentNumbering _ (componentRightAddresses_nodup input i) (componentRightAddress_lt input i)
    _ (rightAddress_mem input i)

/-- The left numbering of a component sends position `v` to the `v`-th left address of the
    component. -/
@[simp] theorem componentLeftNumbering_read (v : Fin (input.componentLeftAddresses i).length) :
    (input.componentLeftNumbering i v).val.val = (input.componentLeftAddresses i).get v := rfl

/-- The right numbering of a component sends position `v` to the `v`-th right address of the
    component. -/
@[simp] theorem componentRightNumbering_read (v : Fin (input.componentRightAddresses i).length) :
    (input.componentRightNumbering i v).val.val = (input.componentRightAddresses i).get v := rfl

/-- The local number of a left vertex of a component is its position in the component's left
    address list. -/
@[simp] theorem componentLeftNumbering_local (v : (S input i).LeftVertex) :
    ((input.componentLeftNumbering i).symm v).val = (input.componentLeftAddresses i).idxOf v.val.val := rfl

/-- The local number of a right vertex of a component is its position in the component's right
    address list. -/
@[simp] theorem componentRightNumbering_local (v : (S input i).RightVertex) :
    ((input.componentRightNumbering i).symm v).val = (input.componentRightAddresses i).idxOf v.val.val := rfl

/-- The retained original edge occurrences, in their original order. -/
def componentEdgeAddresses : List (Fin input.val.edges.length) :=
  (List.finRange _).filter (fun e => decide ((input.val.edges.get e).1 ∈ input.componentLeftAddresses i))

theorem componentEdgeAddresses_mem (e : Fin input.val.edges.length) :
    e ∈ input.componentEdgeAddresses i ↔ (input.val.toGraph (Classical.choose input.property)).src e ∈
      (S input i).vertices := by
  simp only [componentEdgeAddresses,List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq]
  exact leftAddress_mem input i ⟨(input.val.edges.get e).1,(Classical.choose input.property e).1⟩

/-- The written edge numbering enumerates exactly the retained
occurrences, even when several have identical endpoint rows. -/
def componentEdgeNumbering :
    Fin (input.componentEdgeAddresses i).length ≃ (S input i).Edge :=
  ((List.Nodup.getEquiv (input.componentEdgeAddresses i)) ((List.nodup_finRange _).filter _)).trans
    (Equiv.subtypeEquiv (Equiv.refl _) (componentEdgeAddresses_mem input i))

/-- The edge numbering reads the edge addresses. -/
@[simp] theorem componentEdgeNumbering_read (e : Fin (input.componentEdgeAddresses i).length) :
    (input.componentEdgeNumbering i e).val = (input.componentEdgeAddresses i).get e := rfl

end SymPlGH.TwoSorted.PlaneInput
