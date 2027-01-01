module

public import SymPlGH.Core.MalTsevCoPrefixTransport
public import Mathlib.Tactic

/-!
# Co-prefix groups under one adjacent variable swap

The two affected levels of Cai–Chen Lemma 26 can be described by
one pinned unary projection and one pinned binary projection. The
binary group fixes the anchor's old second colour. Its completeness
uses Mal'tsev transport in the swapped relation, so no unpriced
search over arbitrary co-prefix witnesses is needed.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core

/-- Exchange two specified coordinates of a typed tuple. -/
def swapTuple {n : ℕ} (left right : Fin n)
    {D : Type*} (tuple : Fin n → D) : Fin n → D :=
  tuple ∘ Equiv.swap left right

/-- Swapping twice recovers the tuple. -/
@[simp] theorem swapTuple_swap {n : ℕ}
    (left right : Fin n) {D : Type*}
    (tuple : Fin n → D) :
    swapTuple left right (swapTuple left right tuple) =
      tuple := by
  funext index
  simp [swapTuple, Function.comp_def,
    Equiv.swap_apply_self]

/-- Swapping the entries at `left` and `right` puts `tuple right` at `left`. -/
@[simp] theorem swapTuple_left {n : ℕ}
    (left right : Fin n) {D : Type*}
    (tuple : Fin n → D) :
    swapTuple left right tuple left = tuple right := by
  simp [swapTuple]

/-- Swapping the entries at `left` and `right` puts `tuple left` at `right`. -/
@[simp] theorem swapTuple_right {n : ℕ}
    (left right : Fin n) {D : Type*}
    (tuple : Fin n → D) :
    swapTuple left right tuple right = tuple left := by
  simp [swapTuple]

/-- If `right` is the successor of `left`, then swapping the two entries leaves every entry at an
    index below `left` unchanged. -/
theorem swapTuple_before_left
    {n : ℕ} (left right : Fin n)
    (hnext : right.val = left.val + 1)
    {D : Type*} (tuple : Fin n → D)
    (index : Fin n) (hindex : index < left) :
    swapTuple left right tuple index = tuple index := by
  have hleft : index ≠ left := ne_of_lt hindex
  have hright : index ≠ right := by
    intro heq
    have hlt := Fin.lt_def.mp hindex
    have heqVal := congrArg Fin.val heq
    omega
  simp [swapTuple,
    Equiv.swap_apply_of_ne_of_ne hleft hright]

/-- The indices before the right index are those before the left index or the left index. -/
theorem before_right_eq_before_left_or_left
    {n : ℕ} (left right index : Fin n)
    (hnext : right.val = left.val + 1)
    (hindex : index < right) :
    index < left ∨ index = left := by
  by_cases hlt : index.val < left.val
  · exact Or.inl (Fin.lt_def.mpr hlt)
  · right
    apply Fin.ext
    have hright := Fin.lt_def.mp hindex
    omega

/-- The relation on tuples after exchanging adjacent coordinates. -/
def SwappedRelation {n : ℕ} {D : Type*}
    (relation : (Fin n → D) → Prop)
    (left right : Fin n) :
    (Fin n → D) → Prop :=
  fun tuple => relation (swapTuple left right tuple)

/-- A relation preserved by an operation stays preserved after swapping two variables. -/
theorem swappedRelation_preserved
    {n : ℕ} {D : Type*}
    (operation : D → D → D → D)
    (relation : (Fin n → D) → Prop)
    (hpreserves : PreservesRelation operation relation)
    (left right : Fin n) :
    PreservesRelation operation
      (SwappedRelation relation left right) := by
  exact hpreserves.reindex (Equiv.swap left right)

/-- The binary affected level: a value is co-prefix connected to the
anchor after swapping iff a related old-order tuple has the anchor's
earlier prefix and the same old second colour. This is the precise
same-`b` filter consumed by the projected-witness program. -/
theorem adjacentSwap_binaryGroup_iff
    {n : ℕ} {D : Type*}
    (operation : D → D → D → D)
    (hmalTsev : IsMalTsev operation)
    (relation : (Fin n → D) → Prop)
    (hpreserves : PreservesRelation operation relation)
    (left right : Fin n)
    (hnext : right.val = left.val + 1)
    (anchor : Fin n → D)
    (hanchor : relation anchor)
    (candidate : D) :
    CoPrefixAt (SwappedRelation relation left right)
      right (anchor left) candidate ↔
      ∃ witness : Fin n → D,
        relation witness ∧
        (∀ earlier : Fin n, earlier < left →
          witness earlier = anchor earlier) ∧
        witness left = candidate ∧
        witness right = anchor right := by
  let movedAnchor := swapTuple left right anchor
  have hmovedAnchor :
      SwappedRelation relation left right movedAnchor := by
    simpa [SwappedRelation, movedAnchor] using hanchor
  have hpreservesMoved :
      PreservesRelation operation
        (SwappedRelation relation left right) :=
    swappedRelation_preserved operation relation
      hpreserves left right
  constructor
  · intro hpair
    have hpair' :
        CoPrefixAt (SwappedRelation relation left right)
          right (movedAnchor right) candidate := by
      simpa [movedAnchor] using hpair
    obtain ⟨moved, hmoved, hvalue,
      hprefix⟩ :=
      coPrefixAt_transport operation hmalTsev
        (SwappedRelation relation left right)
        hpreservesMoved right
        (movedAnchor right) candidate movedAnchor
        hmovedAnchor rfl hpair'
    let witness := swapTuple left right moved
    refine ⟨witness, hmoved, ?_, ?_, ?_⟩
    · intro earlier hearier
      have hbefore : earlier < right := by
        apply Fin.lt_def.mpr
        have hleft := Fin.lt_def.mp hearier
        omega
      have h := hprefix earlier hbefore
      simpa [witness,
        swapTuple_before_left left right hnext
          moved earlier hearier,
        movedAnchor,
        swapTuple_before_left left right hnext
          anchor earlier hearier] using h
    · simpa [witness] using hvalue
    · have hleftRight : left < right :=
        Fin.lt_def.mpr (by omega)
      have h := hprefix left hleftRight
      simpa [witness, movedAnchor] using h
  · rintro ⟨witness, hwitness, hprefix,
      hvalue, hsecond⟩
    let moved := swapTuple left right witness
    have hmoved :
        SwappedRelation relation left right moved := by
      simpa [SwappedRelation, moved] using hwitness
    refine ⟨movedAnchor, moved,
      hmovedAnchor, hmoved, ?_, ?_, ?_⟩
    · simp [movedAnchor]
    · simpa [moved] using hvalue
    · intro earlier hearier
      rcases before_right_eq_before_left_or_left
          left right earlier hnext hearier with
        hbefore | heq
      · simpa [movedAnchor, moved,
          swapTuple_before_left left right hnext
            anchor earlier hbefore,
          swapTuple_before_left left right hnext
            witness earlier hbefore] using
            (hprefix earlier hbefore).symm
      · subst earlier
        simpa [movedAnchor, moved] using hsecond.symm

/-- The unary affected level: a value is co-prefix connected to the
anchor after swapping iff an old-order related tuple realizes it
over the anchor's prefix before the two exchanged coordinates. -/
theorem adjacentSwap_unaryGroup_iff
    {n : ℕ} {D : Type*}
    (operation : D → D → D → D)
    (hmalTsev : IsMalTsev operation)
    (relation : (Fin n → D) → Prop)
    (hpreserves : PreservesRelation operation relation)
    (left right : Fin n)
    (hnext : right.val = left.val + 1)
    (anchor : Fin n → D)
    (hanchor : relation anchor)
    (candidate : D) :
    CoPrefixAt (SwappedRelation relation left right)
      left (anchor right) candidate ↔
      ∃ witness : Fin n → D,
        relation witness ∧
        (∀ earlier : Fin n, earlier < left →
          witness earlier = anchor earlier) ∧
        witness right = candidate := by
  let movedAnchor := swapTuple left right anchor
  have hmovedAnchor :
      SwappedRelation relation left right movedAnchor := by
    simpa [SwappedRelation, movedAnchor] using hanchor
  have hpreservesMoved :
      PreservesRelation operation
        (SwappedRelation relation left right) :=
    swappedRelation_preserved operation relation
      hpreserves left right
  constructor
  · intro hpair
    have hpair' :
        CoPrefixAt (SwappedRelation relation left right)
          left (movedAnchor left) candidate := by
      simpa [movedAnchor] using hpair
    obtain ⟨moved, hmoved, hvalue, hprefix⟩ :=
      coPrefixAt_transport operation hmalTsev
        (SwappedRelation relation left right)
        hpreservesMoved left
        (movedAnchor left) candidate movedAnchor
        hmovedAnchor rfl hpair'
    let witness := swapTuple left right moved
    refine ⟨witness, hmoved, ?_, ?_⟩
    · intro earlier hearier
      have h := hprefix earlier hearier
      simpa [witness, movedAnchor,
        swapTuple_before_left left right hnext
          moved earlier hearier,
        swapTuple_before_left left right hnext
          anchor earlier hearier] using h
    · simpa [witness] using hvalue
  · rintro ⟨witness, hwitness, hprefix, hvalue⟩
    let moved := swapTuple left right witness
    have hmoved :
        SwappedRelation relation left right moved := by
      simpa [SwappedRelation, moved] using hwitness
    refine ⟨movedAnchor, moved,
      hmovedAnchor, hmoved, ?_, ?_, ?_⟩
    · simp [movedAnchor]
    · simpa [moved] using hvalue
    · intro earlier hearier
      simpa [movedAnchor, moved,
        swapTuple_before_left left right hnext
          anchor earlier hearier,
        swapTuple_before_left left right hnext
          witness earlier hearier] using
          (hprefix earlier hearier).symm

end SymPlGH.Problem.CaiChen
