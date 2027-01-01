module

public import SymPlGH.Core.TernaryRelationClosure
public import SymPlGH.Core.MalTsevCompactness

/-!
# A common-prefix frame generates a Mal'tsev relation

Dyer–Richerby's membership algorithm uses a small frame, not just
one representative of each coordinate value. The frame must provide
two witnesses with a common prefix whenever two coordinate values
have a common prefix in the full relation. One Mal'tsev combination
then extends a matching prefix by one coordinate. Iterating proves
that the frame generates the whole relation.

This is the semantic frame theorem. It does not construct or encode a
frame, run the membership algorithm, or supply a TM2 bound.
-/

@[expose] public section

namespace SymPlGH.Core

open SymPlGH

variable {D : Type*} {n : ℕ}

/-- The two facts about a frame used in the generation proof. The
common-prefix property is stronger than coordinate coverage alone. -/
structure MalTsevFrame
    (relation frame : (Fin n → D) → Prop) : Prop where
  subset : ∀ tuple, frame tuple → relation tuple
  nonempty_of_nonempty : ∀ tuple, relation tuple →
    ∃ witness, frame witness
  commonPrefix :
    ∀ (i : Fin n) (first second : Fin n → D),
      relation first → relation second →
      (∀ j : Fin n, j.val < i.val → first j = second j) →
      ∃ witnessFirst witnessSecond,
        frame witnessFirst ∧ frame witnessSecond ∧
        witnessFirst i = first i ∧
        witnessSecond i = second i ∧
        ∀ j : Fin n, j.val < i.val →
          witnessFirst j = witnessSecond j

/-- A polymorphism of a relation preserves all tuples generated from
a frame contained in that relation. -/
theorem ternaryClosure_subset_of_preserves
    (operation : D → D → D → D)
    (relation frame : (Fin n → D) → Prop)
    (hframe : ∀ tuple, frame tuple → relation tuple)
    (hpreserves : PreservesRelation operation relation)
    {tuple : Fin n → D}
    (h : TernaryClosure (tupleTernaryOperation operation) frame tuple) :
    relation tuple := by
  induction h with
  | of_seed hseed => exact hframe _ hseed
  | @combine first second third _ _ _ hfirst hsecond hthird =>
      exact hpreserves first second third hfirst hsecond hthird

/-- Dyer–Richerby's frame-generation lemma: a nonempty relation
closed under a Mal'tsev operation is exactly the ternary closure of
any contained common-prefix frame. It includes the nullary case. -/
theorem malTsevFrame_closure_iff
    (operation : D → D → D → D)
    (hmalTsev : IsMalTsev operation)
    (relation frame : (Fin n → D) → Prop)
    (hpreserves : PreservesRelation operation relation)
    (hframe : MalTsevFrame relation frame)
    (target : Fin n → D) :
    TernaryClosure (tupleTernaryOperation operation) frame target ↔
      relation target := by
  constructor
  · exact ternaryClosure_subset_of_preserves operation relation frame
      hframe.subset hpreserves
  · intro htarget
    have hprefix : ∀ length : ℕ, length ≤ n →
        ∃ tuple,
          TernaryClosure (tupleTernaryOperation operation)
            frame tuple ∧
          ∀ j : Fin n, j.val < length → tuple j = target j := by
      intro length
      induction length with
      | zero =>
          intro _
          obtain ⟨witness, hwitness⟩ :=
            hframe.nonempty_of_nonempty target htarget
          exact ⟨witness, .of_seed hwitness, by simp⟩
      | succ length ih =>
          intro hle
          obtain ⟨tuple, htuple, hprefix⟩ := ih (by omega)
          have htupleRelation :=
            ternaryClosure_subset_of_preserves operation relation frame
              hframe.subset hpreserves htuple
          let index : Fin n := ⟨length, by omega⟩
          have hmatch : ∀ j : Fin n, j.val < index.val →
              tuple j = target j := by
            exact hprefix
          obtain ⟨first, second, hfirst, hsecond,
            hfirstIndex, hsecondIndex, hshared⟩ :=
            hframe.commonPrefix index tuple target
              htupleRelation htarget hmatch
          let next := tupleTernaryOperation operation tuple first second
          refine ⟨next,
            .combine htuple (.of_seed hfirst) (.of_seed hsecond), ?_⟩
          intro j hj
          by_cases hlt : j.val < length
          · change operation (tuple j) (first j) (second j) = target j
            rw [hshared j hlt, hmalTsev.2, hprefix j hlt]
          · have hindex : j = index := by
              apply Fin.ext
              change j.val = length
              omega
            subst j
            change operation (tuple index) (first index)
              (second index) = target index
            rw [hfirstIndex, hmalTsev.1, hsecondIndex]
    obtain ⟨tuple, htuple, hmatches⟩ := hprefix n le_rfl
    have heq : tuple = target := by
      funext i
      exact hmatches i (by omega)
    exact heq ▸ htuple

end SymPlGH.Core
