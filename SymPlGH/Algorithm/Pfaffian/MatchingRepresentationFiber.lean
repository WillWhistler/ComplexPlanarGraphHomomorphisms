module

public import SymPlGH.Algorithm.Pfaffian.MatchingSelectionRealization

/-!
# Counting ordered representations of a perfect edge set

An ordered matching representation chooses an order for its `m` distinct
edges and one of two endpoint orientations for each edge. This file
constructs the corresponding permutation and starts the exact fiber count
over a fixed perfect labelled-edge set.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

open Finset
open scoped Classical

noncomputable section

/-- Addition modulo two on `Fin 2`, used to reverse a pair when the
orientation bit is one. -/
def flipBit (flip bit : Fin 2) : Fin 2 :=
  if flip = 0 then bit else Equiv.swap 0 1 bit

/-- Flipping the bit `0` by `flip` gives `flip`. -/
@[simp] theorem flipBit_zero (flip : Fin 2) : flipBit flip 0 = flip := by
  fin_cases flip <;> simp [flipBit]

/-- Flipping a bit twice by the same flip returns it. -/
@[simp] theorem flipBit_involutive (flip bit : Fin 2) :
    flipBit flip (flipBit flip bit) = bit := by
  fin_cases flip <;> fin_cases bit <;> simp [flipBit]

/-- Reverse pair `i` exactly when `flip i = 1`. This equivalence is its
own inverse. -/
def orientationAction {m : ℕ} (flip : Fin m → Fin 2) :
    Fin m × Fin 2 ≃ Fin m × Fin 2 where
  toFun pair := (pair.1, flipBit (flip pair.1) pair.2)
  invFun pair := (pair.1, flipBit (flip pair.1) pair.2)
  left_inv pair := by
    cases pair with
    | mk i bit => simp [flipBit_involutive]
  right_inv pair := by
    cases pair with
    | mk i bit => simp [flipBit_involutive]

/-- The orientation action sends the first slot of pair `i` to slot `flip i`. -/
@[simp] theorem orientationAction_first {m : ℕ}
    (flip : Fin m → Fin 2) (i : Fin m) :
    orientationAction flip (i, 0) = (i, flip i) := by
  simp [orientationAction]

/-- Endpoint zero is sent to the source when the flip bit is zero and to
the target when it is one. -/
def orientedSource {K : Type} {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (edge : Fin e) (flip : Fin 2) : Fin (2 * m) :=
  if flip = 0 then (edges edge).source else (edges edge).target

/-- Endpoint one is the opposite endpoint of the same labelled edge. -/
def orientedTarget {K : Type} {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (edge : Fin e) (flip : Fin 2) : Fin (2 * m) :=
  if flip = 0 then (edges edge).target else (edges edge).source

/-- A fixed perfect edge set, enumerated and individually oriented,
defines a vertex permutation for the normalized Pfaffian expansion. -/
def orderedPermutation {K : Type} {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (selected : Finset (Fin e))
    (hperfect : IsPerfectSelection edges selected)
    (enumeration : Fin m ≃ {edge : Fin e // edge ∈ selected})
    (flip : Fin m → Fin 2) : Equiv.Perm (Fin (2 * m)) :=
  let endpoints :
      {edge : Fin e // edge ∈ selected} × Fin 2 ≃ Fin (2 * m) :=
    Equiv.ofBijective (perfectSelectionEndpoint edges selected)
      (perfectSelectionEndpoint_bijective edges selected hperfect)
  (blockIndexEquiv m).symm |>.trans (orientationAction flip) |>.trans
    (Equiv.prodCongr enumeration (Equiv.refl (Fin 2))) |>.trans endpoints

/-- The ordered permutation of a perfect selection sends the first slot of pair `i` to the oriented
    source of the `i`-th enumerated edge. -/
theorem orderedPermutation_first {K : Type} {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (selected : Finset (Fin e))
    (hperfect : IsPerfectSelection edges selected)
    (enumeration : Fin m ≃ {edge : Fin e // edge ∈ selected})
    (flip : Fin m → Fin 2) (i : Fin m) :
    orderedPermutation edges selected hperfect enumeration flip
      (blockFirst i) =
        orientedSource edges (enumeration i).val (flip i) := by
  rw [← blockIndexEquiv_zero]
  simp [orderedPermutation, orientationAction, perfectSelectionEndpoint,
    orientedSource, flipBit]

/-- The ordered permutation of a perfect selection sends the second slot of pair `i` to the
    oriented target of the `i`-th enumerated edge. -/
theorem orderedPermutation_second {K : Type} {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (selected : Finset (Fin e))
    (hperfect : IsPerfectSelection edges selected)
    (enumeration : Fin m ≃ {edge : Fin e // edge ∈ selected})
    (flip : Fin m → Fin 2) (i : Fin m) :
    orderedPermutation edges selected hperfect enumeration flip
      (blockSecond i) =
        orientedTarget edges (enumeration i).val (flip i) := by
  rw [← blockIndexEquiv_one]
  by_cases hflip : flip i = 0
  · simp [orderedPermutation, orientationAction, perfectSelectionEndpoint,
      orientedTarget, flipBit, hflip]
  · have hone : flip i = 1 := by
      apply Fin.ext
      have hv := (flip i).isLt
      have hne : (flip i).val ≠ 0 := by
        intro hz
        exact hflip (Fin.ext hz)
      omega
    simp [orderedPermutation, orientationAction, perfectSelectionEndpoint,
      orientedTarget, flipBit, hone]

/-- An ordered valid matching whose selected labelled edge set is fixed. -/
abbrev OrderedRepresentation {K : Type} {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (selected : Finset (Fin e)) : Type :=
  {representation : Equiv.Perm (Fin (2 * m)) × (Fin m → Fin e) //
    IsMatchingChoice edges representation.1 representation.2 ∧
      selectedEdges representation.2 = selected}

/-- The ordered representation of a perfect edge set given by an enumeration of its edges and an
    orientation of each. -/
def representationOf {K : Type} {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (selected : Finset (Fin e))
    (hperfect : IsPerfectSelection edges selected)
    (enumeration : Fin m ≃ {edge : Fin e // edge ∈ selected})
    (flip : Fin m → Fin 2) : OrderedRepresentation edges selected := by
  let choice : Fin m → Fin e := fun i => (enumeration i).val
  let σ := orderedPermutation edges selected hperfect enumeration flip
  refine ⟨(σ, choice), ?_, ?_⟩
  · intro i
    by_cases hflip : flip i = 0
    · left
      simpa [σ, choice, orientedSource, orientedTarget, hflip]
        using And.intro
          (orderedPermutation_first edges selected hperfect enumeration flip i)
          (orderedPermutation_second edges selected hperfect enumeration flip i)
    · right
      simpa [σ, choice, orientedSource, orientedTarget, hflip]
        using And.intro
          (orderedPermutation_first edges selected hperfect enumeration flip i)
          (orderedPermutation_second edges selected hperfect enumeration flip i)
  · ext edge
    constructor
    · intro h
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
      rw [← hi]
      exact (enumeration i).property
    · intro h
      obtain ⟨i, hi⟩ := enumeration.surjective ⟨edge, h⟩
      apply Finset.mem_image.mpr
      exact ⟨i, Finset.mem_univ _, congrArg Subtype.val hi⟩

/-- The edge choices of a representation enumerate the selected edge
set; injectivity follows from disjointness of its vertex pairs. -/
def decodedEnumeration {K : Type} {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (selected : Finset (Fin e))
    (representation : OrderedRepresentation edges selected) :
    Fin m ≃ {edge : Fin e // edge ∈ selected} := by
  let σ := representation.val.1
  let choice := representation.val.2
  have hmatching := representation.property.1
  have hselected := representation.property.2
  let lift (i : Fin m) : {edge : Fin e // edge ∈ selected} :=
    ⟨choice i, by
      rw [← hselected]
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
  apply Equiv.ofBijective lift
  constructor
  · intro i j hij
    apply matchingChoice_injective edges σ choice hmatching
    exact congrArg Subtype.val hij
  · intro edge
    have hmem : edge.val ∈ selectedEdges choice := by
      rw [hselected]
      exact edge.property
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
    exact ⟨i, Subtype.ext hi⟩

/-- The orientation bit of each ordered pair, read from its first
endpoint. -/
def decodedFlip {K : Type} {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (selected : Finset (Fin e))
    (representation : OrderedRepresentation edges selected)
    (i : Fin m) : Fin 2 :=
  if representation.val.1 (blockFirst i) =
      (edges (representation.val.2 i)).source then 0 else 1

/-- The enumeration and orientations recovered from an ordered representation of a perfect edge
    set. -/
def decodeRepresentation {K : Type} {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (selected : Finset (Fin e))
    (representation : OrderedRepresentation edges selected) :
    (Fin m ≃ {edge : Fin e // edge ∈ selected}) ×
      (Fin m → Fin 2) :=
  (decodedEnumeration edges selected representation,
    decodedFlip edges selected representation)

/-- Decoding the representation of a perfect selection recovers the selection's permutation data. -/
theorem decodeRepresentation_representationOf
    {K : Type} {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (selected : Finset (Fin e))
    (hperfect : IsPerfectSelection edges selected)
    (enumeration : Fin m ≃ {edge : Fin e // edge ∈ selected})
    (flip : Fin m → Fin 2) :
    decodeRepresentation edges selected
      (representationOf edges selected hperfect enumeration flip) =
        (enumeration, flip) := by
  apply Prod.ext
  · apply Equiv.ext
    intro i
    apply Subtype.ext
    rfl
  · funext i
    by_cases hflip : flip i = 0
    · simp [decodeRepresentation, decodedFlip, representationOf,
        orderedPermutation_first, orientedSource, hflip]
    · have hone : flip i = 1 := by
        apply Fin.ext
        have hv := (flip i).isLt
        have hne : (flip i).val ≠ 0 := by
          intro hz
          exact hflip (Fin.ext hz)
        omega
      have hne : (edges (enumeration i).val).target ≠
          (edges (enumeration i).val).source :=
        (edges (enumeration i).val).distinct.symm
      simp [decodeRepresentation, decodedFlip, representationOf,
        orderedPermutation_first, orientedSource, hone, hne]

/-- The permutation of a representation places the oriented endpoints of the chosen edges, with the
    decoded flips, in the two slots of each pair. -/
theorem matching_endpoints_of_decodedFlip
    {K : Type} {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (selected : Finset (Fin e))
    (representation : OrderedRepresentation edges selected)
    (i : Fin m) :
    representation.val.1 (blockFirst i) =
        orientedSource edges (representation.val.2 i)
          (decodedFlip edges selected representation i) ∧
      representation.val.1 (blockSecond i) =
        orientedTarget edges (representation.val.2 i)
          (decodedFlip edges selected representation i) := by
  rcases representation.property.1 i with hforward | hreverse
  · have hflip : decodedFlip edges selected representation i = 0 := by
      simp [decodedFlip, hforward.1]
    simp [hflip, orientedSource, orientedTarget, hforward]
  · have hne : representation.val.1 (blockFirst i) ≠
        (edges (representation.val.2 i)).source := by
      rw [hreverse.1]
      exact (edges (representation.val.2 i)).distinct.symm
    have hflip : decodedFlip edges selected representation i = 1 := by
      simp [decodedFlip, hne]
    simp [hflip, orientedSource, orientedTarget, hreverse]

/-- Decoding representations is injective. -/
theorem decodeRepresentation_injective
    {K : Type} {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (selected : Finset (Fin e)) :
    Function.Injective (decodeRepresentation edges selected) := by
  intro first second hdecode
  have hchoice : first.val.2 = second.val.2 := by
    funext i
    have h := congrArg
      (fun output : (Fin m ≃ {edge : Fin e // edge ∈ selected}) ×
          (Fin m → Fin 2) => output.1 i) hdecode
    exact congrArg Subtype.val h
  have hflip : decodedFlip edges selected first =
      decodedFlip edges selected second := by
    exact congrArg Prod.snd hdecode
  have hperm : first.val.1 = second.val.1 := by
    apply Equiv.Perm.ext
    intro vertex
    let position := (blockIndexEquiv m).symm vertex
    have hvertex : vertex = blockIndexEquiv m position := by
      simp [position]
    rw [hvertex]
    rcases position with ⟨i, bit⟩
    have hcases : bit = 0 ∨ bit = 1 := by
      have hv := bit.isLt
      have hval : bit.val = 0 ∨ bit.val = 1 := by omega
      rcases hval with h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext h)
    rcases hcases with hzero | hone
    · subst bit
      simp only [blockIndexEquiv_zero]
      calc
        first.val.1 (blockFirst i) =
            orientedSource edges (first.val.2 i)
              (decodedFlip edges selected first i) :=
          (matching_endpoints_of_decodedFlip edges selected first i).1
        _ = orientedSource edges (second.val.2 i)
              (decodedFlip edges selected second i) := by
            rw [hchoice, hflip]
        _ = second.val.1 (blockFirst i) :=
          (matching_endpoints_of_decodedFlip edges selected second i).1.symm
    · subst bit
      simp only [blockIndexEquiv_one]
      calc
        first.val.1 (blockSecond i) =
            orientedTarget edges (first.val.2 i)
              (decodedFlip edges selected first i) :=
          (matching_endpoints_of_decodedFlip edges selected first i).2
        _ = orientedTarget edges (second.val.2 i)
              (decodedFlip edges selected second i) := by
            rw [hchoice, hflip]
        _ = second.val.1 (blockSecond i) :=
          (matching_endpoints_of_decodedFlip edges selected second i).2.symm
  apply Subtype.ext
  exact Prod.ext hperm hchoice

/-- Every representation of a perfect selection arises by decoding. -/
theorem decodeRepresentation_surjective
    {K : Type} {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (selected : Finset (Fin e))
    (hperfect : IsPerfectSelection edges selected) :
    Function.Surjective (decodeRepresentation edges selected) := by
  rintro ⟨enumeration, flip⟩
  exact ⟨representationOf edges selected hperfect enumeration flip,
    decodeRepresentation_representationOf edges selected
      hperfect enumeration flip⟩

/-- Every perfect selected set has exactly `2^m * m!` ordered matching
representations: `m!` edge orders and two endpoint choices per edge. -/
theorem orderedRepresentation_card
    {K : Type} {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (selected : Finset (Fin e))
    (hperfect : IsPerfectSelection edges selected) :
    Fintype.card (OrderedRepresentation edges selected) =
      2 ^ m * Nat.factorial m := by
  classical
  let decoder : OrderedRepresentation edges selected ≃
      (Fin m ≃ {edge : Fin e // edge ∈ selected}) ×
        (Fin m → Fin 2) :=
    Equiv.ofBijective (decodeRepresentation edges selected)
      ⟨decodeRepresentation_injective edges selected,
        decodeRepresentation_surjective edges selected hperfect⟩
  have hcard := Fintype.card_congr decoder
  let enumeration : Fin m ≃ {edge : Fin e // edge ∈ selected} :=
    (Fintype.equivFinOfCardEq
      (by simpa only [Fintype.card_coe] using
        perfectSelection_card edges selected hperfect)).symm
  have hpermCard := Fintype.card_equiv enumeration
  simp only [Fintype.card_fin] at hpermCard
  simp only [Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin, hpermCard] at hcard
  simpa only [Nat.mul_comm] using hcard

end
end SymPlGH.Algorithm.Pfaffian
