module

public import SymPlGH.Algorithm.Pfaffian.MatchingSelectionProperties

/-!
# Crossing parity for a chord and a perfect matching

A perfect matching crosses a vertex cut with the parity of the cut's
size. Pulling back the interval between two removed boundary vertices
gives the crossing sign used when a new chord is matched in the planar
matchgate comparison.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

open Finset
open scoped Classical

/-- A matching edge crosses a vertex cut when exactly one endpoint is inside. -/
def Edge.CrossesCut {K : Type} {n : ℕ}
    (edge : Edge K n) (inside : Finset (Fin n)) : Prop :=
  (edge.source ∈ inside) ≠ (edge.target ∈ inside)

/-- A perfect matching crosses every vertex cut with the parity of its size. -/
theorem perfectSelection_crossesCut_card_mod_two
    {K : Type} {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (selected : Finset (Fin e))
    (hperfect : IsPerfectSelection edges selected)
    (inside : Finset (Fin (2 * m))) :
    ((inside.card : ℕ) : ZMod 2) =
      (((selected.filter fun row => (edges row).CrossesCut inside).card : ℕ) : ZMod 2) := by
  have hsingle (vertex : Fin (2 * m)) :
      ∑ row ∈ selected,
        (if (edges row).Incident vertex then (1 : ZMod 2) else 0) = 1 := by
    obtain ⟨⟨row, hrow⟩, hinc, huniq⟩ := hperfect vertex
    have hzero (other : Fin e) (hother : other ∈ selected)
        (hne : other ≠ row) : ¬ (edges other).Incident vertex := by
      intro hinc'
      have heq := huniq ⟨other, hother⟩ hinc'
      exact hne (congrArg Subtype.val heq)
    rw [Finset.sum_eq_single row]
    · simp [hinc]
    · intro other hother hne
      simp [hzero other hother hne]
    · intro hnot
      exact False.elim (hnot hrow)
  have hindicator (row : Fin e) (vertex : Fin (2 * m)) :
      (if (edges row).Incident vertex then (1 : ZMod 2) else 0) =
      (if vertex = (edges row).source then 1 else 0) +
        (if vertex = (edges row).target then 1 else 0) := by
    by_cases hs : vertex = (edges row).source <;>
      by_cases ht : vertex = (edges row).target
    · exact False.elim ((edges row).distinct (hs.symm.trans ht))
    · simp [Edge.Incident, hs, (edges row).distinct]
    · simp [Edge.Incident, ht, (edges row).distinct.symm]
    · simp [Edge.Incident, hs, ht]
  have hrow (row : Fin e) :
      (∑ vertex ∈ inside,
        (if (edges row).Incident vertex then (1 : ZMod 2) else 0)) =
        (if (edges row).source ∈ inside then 1 else 0) +
          (if (edges row).target ∈ inside then 1 else 0) := by
    simp_rw [hindicator row]
    rw [Finset.sum_add_distrib]
    simp
  have hxor (row : Fin e) :
      (if (edges row).source ∈ inside then (1 : ZMod 2) else 0) +
        (if (edges row).target ∈ inside then 1 else 0) =
      (if (edges row).CrossesCut inside then 1 else 0) := by
    by_cases hs : (edges row).source ∈ inside <;>
      by_cases ht : (edges row).target ∈ inside <;>
      simp [Edge.CrossesCut, hs, ht, CharTwo.add_self_eq_zero]
  calc
    ((inside.card : ℕ) : ZMod 2) =
        ∑ vertex ∈ inside, (1 : ZMod 2) := by simp
    _ = ∑ vertex ∈ inside,
        ∑ row ∈ selected,
          (if (edges row).Incident vertex then (1 : ZMod 2) else 0) := by
      apply Finset.sum_congr rfl
      intro vertex _
      exact (hsingle vertex).symm
    _ = ∑ row ∈ selected,
        ∑ vertex ∈ inside,
          (if (edges row).Incident vertex then (1 : ZMod 2) else 0) := by
      rw [Finset.sum_comm]
    _ = ∑ row ∈ selected,
        (if (edges row).CrossesCut inside then (1 : ZMod 2) else 0) := by
      apply Finset.sum_congr rfl
      intro row _
      rw [hrow, hxor]
    _ = (((selected.filter fun row => (edges row).CrossesCut inside).card : ℕ) : ZMod 2) := by
      simp

/-- Active vertices whose original labels lie strictly between two
removed boundary vertices. -/
def chordInteriorVertices {n N : ℕ}
    (label : Fin n → Fin N) (first second : Fin N) :
    Finset (Fin n) :=
  Finset.univ.filter (fun vertex =>
    first < label vertex ∧ label vertex < second)

/-- A matching edge crosses the new chord when exactly one endpoint lies
between its ends and the other lies strictly outside the closed interval. -/
def Edge.CrossesChordVia {K : Type} {n N : ℕ}
    (edge : Edge K n) (label : Fin n → Fin N)
    (first second : Fin N) : Prop :=
  (first < label edge.source ∧ label edge.source < second ∧
    (label edge.target < first ∨ second < label edge.target)) ∨
  (first < label edge.target ∧ label edge.target < second ∧
    (label edge.source < first ∨ second < label edge.source))

/-- When active vertices avoid the two chord ends, crossing the interior
cut is exactly crossing the chord in the original label order. -/
theorem Edge.crossesCut_chordInterior_iff_crossesChordVia
    {K : Type} {n N : ℕ} (edge : Edge K n)
    (label : Fin n → Fin N) (first second : Fin N)
    (hsourceFirst : label edge.source ≠ first)
    (htargetFirst : label edge.target ≠ first)
    (hsourceSecond : label edge.source ≠ second)
    (htargetSecond : label edge.target ≠ second) :
    edge.CrossesCut (chordInteriorVertices label first second) ↔
      edge.CrossesChordVia label first second := by
  have houtsideS :
      (¬(first < label edge.source ∧ label edge.source < second)) ↔
        label edge.source < first ∨ second < label edge.source := by omega
  have houtsideT :
      (¬(first < label edge.target ∧ label edge.target < second)) ↔
        label edge.target < first ∨ second < label edge.target := by omega
  simp only [Edge.CrossesCut, Edge.CrossesChordVia,
    chordInteriorVertices, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← houtsideS, ← houtsideT]
  tauto

/-- The sign of the chord's crossing pairs is the parity of active
vertices between its ends. The two chord ends are absent from the
matching's renumbered vertex set. -/
theorem perfectSelection_chordCrossings_mod_two
    {K : Type} {m e N : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (selected : Finset (Fin e))
    (hperfect : IsPerfectSelection edges selected)
    (label : Fin (2 * m) → Fin N)
    (first second : Fin N)
    (hfirst : ∀ vertex, label vertex ≠ first)
    (hsecond : ∀ vertex, label vertex ≠ second) :
    (((chordInteriorVertices label first second).card : ℕ) : ZMod 2) =
      (((selected.filter fun row =>
          (edges row).CrossesChordVia label first second).card : ℕ) : ZMod 2) := by
  have hfilters :
      selected.filter (fun row =>
        (edges row).CrossesCut (chordInteriorVertices label first second)) =
      selected.filter (fun row =>
        (edges row).CrossesChordVia label first second) := by
    apply Finset.filter_congr
    intro row _
    exact (edges row).crossesCut_chordInterior_iff_crossesChordVia
      label first second
      (hfirst (edges row).source) (hfirst (edges row).target)
      (hsecond (edges row).source) (hsecond (edges row).target)
  rw [← hfilters]
  exact perfectSelection_crossesCut_card_mod_two
    edges selected hperfect (chordInteriorVertices label first second)

/-- The same parity statement as the sign factor in the Pfaffian term. -/
theorem perfectSelection_chordCrossings_sign
    {K : Type} {m e N : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (selected : Finset (Fin e))
    (hperfect : IsPerfectSelection edges selected)
    (label : Fin (2 * m) → Fin N)
    (first second : Fin N)
    (hfirst : ∀ vertex, label vertex ≠ first)
    (hsecond : ∀ vertex, label vertex ≠ second) :
    (-1 : ℤ) ^
      (selected.filter fun row =>
        (edges row).CrossesChordVia label first second).card =
      (-1 : ℤ) ^ (chordInteriorVertices label first second).card := by
  have hparity := perfectSelection_chordCrossings_mod_two
    edges selected hperfect label first second hfirst hsecond
  have hmod := (ZMod.natCast_eq_natCast_iff'
    (chordInteriorVertices label first second).card
    (selected.filter fun row =>
      (edges row).CrossesChordVia label first second).card 2).mp hparity
  calc
    _ = (-1 : ℤ) ^
        ((selected.filter fun row =>
          (edges row).CrossesChordVia label first second).card % 2) :=
      neg_one_pow_eq_pow_mod_two _
    _ = (-1 : ℤ) ^
        ((chordInteriorVertices label first second).card % 2) := by
      rw [← hmod]
    _ = _ := (neg_one_pow_eq_pow_mod_two _).symm

end SymPlGH.Algorithm.Pfaffian
