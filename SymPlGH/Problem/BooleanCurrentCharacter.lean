module

public import SymPlGH.Statement.GHDefs
public import Mathlib

/-!
# Boolean current characters

For the Boolean current family, the hidden label at
each graph vertex is a vector over `ZMod 2`. The sign character below
is multiplicative in either argument. Summing over all hidden vectors
annihilates every nonzero visible constraint.
-/

@[expose] public section

namespace SymPlGH.BooleanCurrent

open scoped Classical BigOperators

abbrev Vector (d : ℕ) := Fin d → ZMod 2

def bitSign {K : Type*} [CommRing K] (bit : ZMod 2) : K :=
  if bit = 0 then 1 else -1

theorem bitSign_zero {K : Type*} [CommRing K] :
    bitSign (0 : ZMod 2) = (1 : K) := by
  simp [bitSign]

theorem bitSign_one {K : Type*} [CommRing K] :
    bitSign (1 : ZMod 2) = (-1 : K) := by
  simp [bitSign, show (1 : ZMod 2) ≠ 0 by decide]

theorem bitSign_add {K : Type*} [CommRing K]
    (first second : ZMod 2) :
    bitSign (first + second) =
      (bitSign first : K) * bitSign second := by
  fin_cases first <;> fin_cases second
  · change (1 : K) = 1 * 1
    ring
  · change (-1 : K) = 1 * (-1)
    ring
  · change (-1 : K) = (-1) * 1
    ring
  · change (1 : K) = (-1) * (-1)
    ring

/-- The coordinatewise parity character. -/
def character {K : Type*} [CommRing K] {d : ℕ}
    (hidden visible : Vector d) : K :=
  ∏ coordinate : Fin d,
    bitSign (hidden coordinate * visible coordinate)

theorem character_add_hidden {K : Type*} [CommRing K]
    {d : ℕ} (first second visible : Vector d) :
    character (first + second) visible =
      (character first visible : K) * character second visible := by
  unfold character
  simp only [Pi.add_apply, add_mul, bitSign_add,
    Finset.prod_mul_distrib]

theorem character_add_visible {K : Type*} [CommRing K]
    {d : ℕ} (hidden first second : Vector d) :
    character hidden (first + second) =
      (character hidden first : K) * character hidden second := by
  unfold character
  simp only [Pi.add_apply, mul_add, bitSign_add,
    Finset.prod_mul_distrib]

theorem character_zero_hidden {K : Type*} [CommRing K]
    {d : ℕ} (visible : Vector d) :
    character (0 : Vector d) visible = (1 : K) := by
  simp [character, bitSign]

theorem character_zero_visible {K : Type*} [CommRing K]
    {d : ℕ} (hidden : Vector d) :
    character hidden (0 : Vector d) = (1 : K) := by
  simp [character, bitSign]

theorem character_finset_sum {K : Type*} [CommRing K]
    {d : ℕ} {ι : Type*} (indices : Finset ι)
    (hidden : Vector d) (visible : ι → Vector d) :
    character hidden (∑ index ∈ indices, visible index) =
      ∏ index ∈ indices, (character hidden (visible index) : K) := by
  classical
  induction indices using Finset.induction with
  | empty => simp [character_zero_visible]
  | @insert index rest hnot ih =>
      simp [hnot, ih, character_add_visible]

private theorem bitSign_sum {K : Type*} [CommRing K]
    (visible : ZMod 2) :
    (∑ hidden : ZMod 2, bitSign (hidden * visible) : K) =
      if visible = 0 then 2 else 0 := by
  have hsum :
      (∑ hidden : ZMod 2, bitSign (hidden * visible) : K) =
        ∑ hidden : Fin 2,
          bitSign ((ZMod.finEquiv 2) hidden * visible) := by
    exact (Fintype.sum_equiv (ZMod.finEquiv 2)
      (fun hidden : Fin 2 =>
        (bitSign ((ZMod.finEquiv 2) hidden * visible) : K))
      (fun hidden : ZMod 2 => bitSign (hidden * visible))
      (fun _ => rfl)).symm
  rw [hsum, Fin.sum_univ_two]
  fin_cases visible
  · change (1 : K) + 1 = 2
    ring
  · change (1 : K) + (-1) = 0
    ring

/-- Orthogonality of the entire hidden Boolean vector: the one
surviving constraint has the exact factor `2^d`. -/
theorem sum_character {K : Type*} [CommRing K]
    {d : ℕ} (visible : Vector d) :
    (∑ hidden : Vector d, character hidden visible : K) =
      if visible = 0 then (2 ^ d : K) else 0 := by
  classical
  unfold character
  have hfactor :
      (∑ hidden : Vector d,
        ∏ coordinate : Fin d,
          (bitSign (hidden coordinate * visible coordinate) : K)) =
      ∏ coordinate : Fin d,
        ∑ hidden : ZMod 2,
          bitSign (hidden * visible coordinate) := by
    exact (Fintype.prod_sum
      (fun coordinate (hidden : ZMod 2) =>
        (bitSign (hidden * visible coordinate) : K))).symm
  rw [hfactor]
  simp_rw [bitSign_sum]
  by_cases hzero : visible = 0
  · subst visible
    simp
  · have hcoordinate : ∃ coordinate : Fin d,
        visible coordinate ≠ 0 := by
      by_contra h
      push Not at h
      exact hzero (funext h)
    obtain ⟨coordinate, hcoordinate⟩ := hcoordinate
    rw [if_neg hzero]
    exact Finset.prod_eq_zero (Finset.mem_univ coordinate)
      (if_neg hcoordinate)

/-- The visible difference on one labelled edge occurrence. -/
def edgeDifference {d : ℕ} {V E : Type*}
    (source target : E → V) (visible : V → Vector d)
    (edge : E) : Vector d :=
  visible (source edge) + visible (target edge)

/-- The mod-two current at a vertex. A loop contributes twice, and thus
zero, while parallel occurrences remain separate summands. -/
noncomputable def laplacianCurrent {d : ℕ} {V E : Type*}
    [Fintype E] (source target : E → V)
    (visible : V → Vector d) (vertex : V) : Vector d :=
  ∑ edge : E,
    ((if source edge = vertex then
      edgeDifference source target visible edge else 0) +
    (if target edge = vertex then
      edgeDifference source target visible edge else 0))

/-- Every edge phase can be collected at its two endpoints. This is
the finite algebra behind hidden-label elimination. -/
theorem edgePhase_eq_vertexPhase {K : Type*} [CommRing K]
    {d : ℕ} {V E : Type*} [Fintype V] [Fintype E]
    (source target : E → V)
    (visible hidden : V → Vector d) :
    (∏ edge : E,
      (character (hidden (source edge) + hidden (target edge))
        (edgeDifference source target visible edge) : K)) =
      ∏ vertex : V,
        (character (hidden vertex)
          (laplacianCurrent source target visible vertex) : K) := by
  classical
  let difference := edgeDifference source target visible
  let leftTerm (vertex : V) (edge : E) : K :=
    if source edge = vertex then character (hidden vertex) (difference edge) else 1
  let rightTerm (vertex : V) (edge : E) : K :=
    if target edge = vertex then character (hidden vertex) (difference edge) else 1
  have hvertex (vertex : V) :
      (character (hidden vertex)
        (laplacianCurrent source target visible vertex) : K) =
        ∏ edge : E, leftTerm vertex edge * rightTerm vertex edge := by
    rw [laplacianCurrent,
      character_finset_sum (K := K) (Finset.univ : Finset E)]
    apply Finset.prod_congr rfl
    intro edge _
    rw [character_add_visible]
    by_cases hsource : source edge = vertex <;>
      by_cases htarget : target edge = vertex <;>
      simp [leftTerm, rightTerm, difference,
        hsource, htarget, character_zero_visible]
  have hedge (edge : E) :
      (∏ vertex : V, leftTerm vertex edge * rightTerm vertex edge) =
        (character (hidden (source edge) + hidden (target edge))
          (difference edge) : K) := by
    rw [Finset.prod_mul_distrib]
    have hleft : (∏ vertex : V, leftTerm vertex edge) =
        (character (hidden (source edge)) (difference edge) : K) := by
      simp [leftTerm, eq_comm]
    have hright : (∏ vertex : V, rightTerm vertex edge) =
        (character (hidden (target edge)) (difference edge) : K) := by
      simp [rightTerm, eq_comm]
    rw [hleft, hright]
    exact (character_add_hidden _ _ _).symm
  calc
    (∏ edge : E,
      (character (hidden (source edge) + hidden (target edge))
        (edgeDifference source target visible edge) : K)) =
        ∏ edge : E,
          ∏ vertex : V, leftTerm vertex edge * rightTerm vertex edge := by
      apply Finset.prod_congr rfl
      intro edge _
      exact (hedge edge).symm
    _ = ∏ vertex : V,
          ∏ edge : E, leftTerm vertex edge * rightTerm vertex edge :=
      Finset.prod_comm
    _ = ∏ vertex : V,
          (character (hidden vertex)
            (laplacianCurrent source target visible vertex) : K) := by
      apply Finset.prod_congr rfl
      intro vertex _
      exact (hvertex vertex).symm

/-- Summing the hidden labels enforces the current equation at every
vertex and contributes one factor `2^d` per original vertex. -/
theorem hiddenPhase_sum {K : Type*} [CommRing K]
    {d : ℕ} {V E : Type*} [Fintype V] [Fintype E]
    (source target : E → V) (visible : V → Vector d) :
    (∑ hidden : V → Vector d,
      ∏ edge : E,
        (character (hidden (source edge) + hidden (target edge))
          (edgeDifference source target visible edge) : K)) =
      if ∀ vertex : V,
          laplacianCurrent source target visible vertex = 0
      then (2 ^ d : K) ^ Fintype.card V else 0 := by
  classical
  calc
    (∑ hidden : V → Vector d,
      ∏ edge : E,
        (character (hidden (source edge) + hidden (target edge))
          (edgeDifference source target visible edge) : K)) =
        ∑ hidden : V → Vector d,
          ∏ vertex : V,
            (character (hidden vertex)
              (laplacianCurrent source target visible vertex) : K) := by
      apply Finset.sum_congr rfl
      intro hidden _
      exact edgePhase_eq_vertexPhase source target visible hidden
    _ = ∏ vertex : V,
          ∑ hidden : Vector d,
            (character hidden
              (laplacianCurrent source target visible vertex) : K) := by
      exact (Fintype.prod_sum
        (fun vertex (hidden : Vector d) =>
          (character hidden
            (laplacianCurrent source target visible vertex) : K))).symm
    _ = ∏ vertex : V,
          if laplacianCurrent source target visible vertex = 0
          then (2 ^ d : K) else 0 := by
      apply Finset.prod_congr rfl
      intro vertex _
      exact sum_character _
    _ = if ∀ vertex : V,
          laplacianCurrent source target visible vertex = 0
        then (2 ^ d : K) ^ Fintype.card V else 0 := by
      by_cases hzero : ∀ vertex : V,
          laplacianCurrent source target visible vertex = 0
      · simp [hzero]
      · obtain ⟨vertex, hvertex⟩ := not_forall.mp hzero
        rw [if_neg hzero]
        exact Finset.prod_eq_zero (Finset.mem_univ vertex)
          (if_neg hvertex)

end SymPlGH.BooleanCurrent
