module

public import PlanarHom.PottsRandomCluster
public import Mathlib.Data.List.Chain

/-!
# The Q rim around the row-return components

The contact list is indexed by the components of the original
return occurrences. Both directions of each original cross
occurrence read the column at that row component's rim. The
rim tests therefore propagate one Q tag on a connected input.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom

variable {V E : Type*}

/-- The consecutive column contacts of each original row-return
component, keeping their order and repeated occurrences. -/
structure QrimCoverage (G : MultiGraph V E) (returns : Finset E) (column : V → Bool) where
  contacts : G.Components returns → List {v : V // column v = true}
  returnRows : ∀ e ∈ returns, column (G.src e) = false ∧ column (G.dst e) = false
  crossContacts : ∀ e ∉ returns,
    (∃ (endAt : column (G.dst e) = true), column (G.src e) = false ∧
      ⟨G.dst e,endAt⟩ ∈ contacts (Quotient.mk _ (G.src e))) ∨
    (∃ (startAt : column (G.src e) = true), column (G.dst e) = false ∧
      ⟨G.src e,startAt⟩ ∈ contacts (Quotient.mk _ (G.dst e)))

namespace QrimCoverage

variable {G : MultiGraph V E} {returns : Finset E} {column : V → Bool} {Q : Type*}

/-- Reading one common label along each exact emitted rim. -/
def Admits (rim : QrimCoverage G returns column) (tag : V → Q) : Prop :=
  ∀ c, (rim.contacts c).IsChain (fun i j => tag i.val = tag j.val)

/-- Consecutive agreement reads the first tag at every actual
contact, including repeated contacts. -/
theorem headLabel_of_contact {X : Type*} (tag : X → Q) (row : List X) (v : X)
    (kept : v ∈ row) (same : row.IsChain (fun a b => tag a = tag b)) :
    row.head?.map tag = some (tag v) := by
  induction row with
  | nil => simp at kept
  | cons u tail ih =>
    rcases List.mem_cons.mp kept with eq | member
    · subst v
      rfl
    · cases tail with
      | nil => simp at member
      | cons first rest =>
        obtain ⟨current,next⟩ := List.isChain_cons_cons.mp same
        have following : some (tag first) = some (tag v) := ih member next
        exact (congrArg some current).trans following

/-- Every admissible rim is constant at the label of the same
original column in a connected instance. A singleton column
requires no rim contact. -/
theorem admits_iff_constant_at_column (rim : QrimCoverage G returns column)
    [Fintype E] (connected : ∀ i j, G.componentSetoid Finset.univ i j)
    (root : V) (rootColumn : column root = true) (tag : V → Q) :
    rim.Admits tag ↔ ∀ i, column i = true → tag i = tag root := by
  constructor
  · intro admitted
    let assigned (v : V) : Option Q := if column v then some (tag v) else
      (rim.contacts (Quotient.mk _ v)).head?.map (fun u => tag u.val)
    have constant : G.EdgeConstant Finset.univ assigned := by
      intro e _
      by_cases used : e ∈ returns
      · have q : Quotient.mk (G.componentSetoid returns) (G.src e) = Quotient.mk _ (G.dst e) :=
          Quotient.sound (Relation.EqvGen.rel _ _ ⟨e,used,rfl,rfl⟩)
        have ⟨src,dst⟩ := rim.returnRows e used
        simp only [assigned,src,dst,Bool.false_eq_true,ite_false,q]
      · rcases rim.crossContacts e used with ⟨dst,src,seen⟩ | ⟨src,dst,seen⟩
        · simp only [assigned,src,dst,Bool.false_eq_true,ite_false,ite_true]
          exact headLabel_of_contact _ _ _ seen (admitted _)
        · simp only [assigned,src,dst,Bool.false_eq_true,ite_false,ite_true]
          exact (headLabel_of_contact _ _ _ seen (admitted _)).symm
    intro i side
    have read := G.edgeConstant_respects Finset.univ assigned constant (connected i root)
    simpa only [assigned,side,rootColumn,ite_true,Option.some.injEq] using read
  · intro uniform c
    rw [List.isChain_iff_getElem]
    intro i occupied
    exact (uniform _ (rim.contacts c)[i].property).trans (uniform _ (rim.contacts c)[i+1].property).symm

end QrimCoverage

end SymPlGH.TwoSorted
