module

public import SymPlGH.Core.MalTsevSingletonSplice

/-!
# Row equivalence and Type Partition

Liu–Meng, arXiv:2608.14845, Lemma 9.1 derives Type Partition
from one Mal'tsev operation preserving the relation of active rows
in the same row class. The argument uses only the row relation and
does not depend on how the row classes were obtained.
-/

@[expose] public section

namespace SymPlGH

open scoped Classical

variable {D C : Type*} {n front suffix : ℕ}

/-- An append restricted to the left part is the first word. -/
@[simp] theorem append_comp_castAdd
    (first : Fin front → D) (second : Fin suffix → D) :
    Fin.append first second ∘ Fin.castAdd suffix = first := by
  funext i
  exact Fin.append_left first second i

/-- An append restricted to the right part is the second word. -/
@[simp] theorem append_comp_natAdd
    (first : Fin front → D) (second : Fin suffix → D) :
    Fin.append first second ∘ Fin.natAdd front = second := by
  funext i
  exact Fin.append_right first second i

/-- Two active rows belong to the same class. The first and second
rows are the two blocks of one finite tuple. -/
def RowClassPairRelation
    (active : (Fin n → D) → Prop)
    (rowClass : (Fin n → D) → C)
    (pair : Fin (n + n) → D) : Prop :=
  let first := pair ∘ Fin.castAdd n
  let second := pair ∘ Fin.natAdd n
  active first ∧ active second ∧
    rowClass first = rowClass second

/-- Membership of an explicitly concatenated pair of rows. -/
theorem rowClassPairRelation_append
    (active : (Fin n → D) → Prop)
    (rowClass : (Fin n → D) → C)
    (first second : Fin n → D) :
    RowClassPairRelation active rowClass
        (Fin.append first second) ↔
      active first ∧ active second ∧
        rowClass first = rowClass second := by
  simp [RowClassPairRelation]

/-- Row classes attainable by active extensions of a given prefix. -/
def prefixRowClasses
    (active : (Fin (front + suffix) → D) → Prop)
    (rowClass : (Fin (front + suffix) → D) → C)
    (pre : Fin front → D) : Set C :=
  {classId | ∃ tail : Fin suffix → D,
    active (Fin.append pre tail) ∧
      rowClass (Fin.append pre tail) = classId}

/-- A Mal'tsev polymorphism preserving row equivalence forces the
classes attainable at two same-length prefixes to be equal or
disjoint. This includes empty classes and zero-row tables. -/
theorem rowClassTypes_equal_or_disjoint_of_malTsev
    (active : (Fin (front + suffix) → D) → Prop)
    (rowClass : (Fin (front + suffix) → D) → C)
    (operation : D → D → D → D)
    (hmal : IsMalTsev operation)
    (hpreserves : PreservesRelation operation
      (RowClassPairRelation active rowClass))
    (left right : Fin front → D) :
    prefixRowClasses active rowClass left =
        prefixRowClasses active rowClass right ∨
      Disjoint (prefixRowClasses active rowClass left)
        (prefixRowClasses active rowClass right) := by
  classical
  have transfer (start target : Fin front → D)
      (a b c : Fin (front + suffix) → D)
      (ha : active a) (hb : active b) (hc : active c)
      (hsame : rowClass a = rowClass b)
      (haPrefix : a ∘ Fin.castAdd suffix = start)
      (hbPrefix : b ∘ Fin.castAdd suffix = target)
      (hcPrefix : c ∘ Fin.castAdd suffix = start) :
      ∃ d : Fin (front + suffix) → D,
        active d ∧
        d ∘ Fin.castAdd suffix = target ∧
        rowClass d = rowClass c := by
    let d : Fin (front + suffix) → D :=
      fun i => operation (c i) (a i) (b i)
    have hfirst : RowClassPairRelation active rowClass
        (Fin.append c c) := by
      exact (rowClassPairRelation_append
        active rowClass c c).2 ⟨hc, hc, rfl⟩
    have hsecond : RowClassPairRelation active rowClass
        (Fin.append a a) := by
      exact (rowClassPairRelation_append
        active rowClass a a).2 ⟨ha, ha, rfl⟩
    have hthird : RowClassPairRelation active rowClass
        (Fin.append b a) := by
      exact (rowClassPairRelation_append
        active rowClass b a).2
          ⟨hb, ha, hsame.symm⟩
    have hresult := hpreserves
      (Fin.append c c) (Fin.append a a)
      (Fin.append b a) hfirst hsecond hthird
    have hpair :
        (fun i : Fin ((front + suffix) +
            (front + suffix)) =>
          operation (Fin.append c c i)
            (Fin.append a a i)
            (Fin.append b a i)) =
          Fin.append d c := by
      funext i
      cases i using Fin.addCases with
      | left j =>
          simp only [Fin.append_left]
          rfl
      | right j =>
          simpa only [Fin.append_right] using
            hmal.2 (c j) (a j)
    rw [hpair] at hresult
    have hrow : active d ∧
        rowClass d = rowClass c := by
      have h :=
        (rowClassPairRelation_append
          active rowClass d c).1 hresult
      exact ⟨h.1, h.2.2⟩
    have hprefix : d ∘ Fin.castAdd suffix = target := by
      funext i
      change operation
        (c (Fin.castAdd suffix i))
        (a (Fin.castAdd suffix i))
        (b (Fin.castAdd suffix i)) = target i
      have hci := congrFun hcPrefix i
      have hai := congrFun haPrefix i
      have hbi := congrFun hbPrefix i
      change c (Fin.castAdd suffix i) = start i at hci
      change a (Fin.castAdd suffix i) = start i at hai
      change b (Fin.castAdd suffix i) = target i at hbi
      rw [hci, hai, hbi]
      exact hmal.1 (start i) (target i)
    exact ⟨d, hrow.1, hprefix, hrow.2⟩
  by_cases hinter :
      ∃ classId : C,
        classId ∈ prefixRowClasses active rowClass left ∧
        classId ∈ prefixRowClasses active rowClass right
  · left
    obtain ⟨common, ⟨leftTail, hleftActive,
        hleftClass⟩, ⟨rightTail, hrightActive,
        hrightClass⟩⟩ := hinter
    let a := Fin.append left leftTail
    let b := Fin.append right rightTail
    have hab : rowClass a = rowClass b :=
      hleftClass.trans hrightClass.symm
    ext classId
    constructor
    · rintro ⟨tail, hactive, hclass⟩
      let c := Fin.append left tail
      obtain ⟨d, hdActive, hdPrefix, hdClass⟩ :=
        transfer left right a b c hleftActive hrightActive
          hactive hab (by simp [a]) (by simp [b])
          (by simp [c])
      have hdecomp :
          Fin.append right (d ∘ Fin.natAdd front) = d := by
        rw [← hdPrefix]
        exact Fin.append_castAdd_natAdd
      refine ⟨d ∘ Fin.natAdd front, ?_, ?_⟩
      · simpa only [hdecomp] using hdActive
      · simpa only [hdecomp] using
          hdClass.trans hclass
    · rintro ⟨tail, hactive, hclass⟩
      let c := Fin.append right tail
      obtain ⟨d, hdActive, hdPrefix, hdClass⟩ :=
        transfer right left b a c hrightActive hleftActive
          hactive hab.symm (by simp [b]) (by simp [a])
          (by simp [c])
      have hdecomp :
          Fin.append left (d ∘ Fin.natAdd front) = d := by
        rw [← hdPrefix]
        exact Fin.append_castAdd_natAdd
      refine ⟨d ∘ Fin.natAdd front, ?_, ?_⟩
      · simpa only [hdecomp] using hdActive
      · simpa only [hdecomp] using
          hdClass.trans hclass
  · right
    apply Set.disjoint_left.mpr
    intro classId hleft hright
    exact hinter ⟨classId, hleft, hright⟩

end SymPlGH
