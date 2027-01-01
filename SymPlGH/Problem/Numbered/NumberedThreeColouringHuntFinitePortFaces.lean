module

public import SymPlGH.Problem.Numbered.NumberedThreeColouringHuntPortFaceIndices
public import SymPlGH.Problem.Numbered.NumberedThreeColouringHalfMatrixSchedule
public import Mathlib.Tactic

/-!
# A finite four-port face-count lower bound

The raw compact permutation acts on all coordinate addresses, but
every packet endpoint belongs to a real lower-triangular cell. It
therefore restricts to the finite set of real cell ports. The
square, triangle, and exterior representatives remain distinct
orbits after restriction, giving a uniform lower bound on the number
of compact face cycles.
-/

@[expose] public section

namespace SymPlGH.Problem.NumberedThreeColouringHuntPortPacket

open NumberedThreeColouringHalfMatrixSchedule
open NumberedThreeColouringHalfMatrixGlueSchedule
open SymPlGH.Source.Permutation

/-- The port lies in a cell below the diagonal of the grid of size `n`. -/
def ValidPort (n : ℕ) (port : Port) : Prop :=
  port.1.2 < port.1.1 ∧ port.1.1 < n

/-- Valid ports. -/
abbrev FinitePort (n : ℕ) := {port : Port // ValidPort n port}

noncomputable instance (n : ℕ) : Fintype (FinitePort n) := by
  have hfinite : Finite (FinitePort n) := by
    let embed : FinitePort n → Fin n × Fin n × Fin 4 := fun port =>
      (⟨port.val.1.1, port.property.2⟩,
       ⟨port.val.1.2, by
         have hfirst := port.property.1
         have hsecond := port.property.2
         change port.val.1.2 < port.val.1.1 at hfirst
         omega⟩,
       port.val.2)
    apply Finite.of_injective embed
    intro first second heq
    apply Subtype.ext
    apply Prod.ext
    · apply Prod.ext
      · exact congrArg (fun p : Fin n × Fin n × Fin 4 => p.1.val) heq
      · exact congrArg (fun p : Fin n × Fin n × Fin 4 => p.2.1.val) heq
    · exact congrArg (fun p : Fin n × Fin n × Fin 4 => p.2.2) heq
  exact Fintype.ofFinite (FinitePort n)

/-- Both endpoints of every entry of the full packet are valid ports. -/
theorem fullPacket_endpoints_valid (n : ℕ)
    (entry : Port × Port) (hentry : entry ∈ fullPacket n) :
    ValidPort n entry.1 ∧ ValidPort n entry.2 := by
  rcases List.mem_append.mp hentry with hsignal | hturn
  · rcases List.mem_append.mp hsignal with hsouth | heast
    · obtain ⟨pair, hpair, rfl⟩ := List.mem_map.mp hsouth
      obtain ⟨cell, hcell, rfl⟩ := List.mem_map.mp hpair
      obtain ⟨hmember, hbelow⟩ := List.mem_filter.mp hcell
      have hvalid := (halfMatrixCells_mem_iff n cell.1 cell.2).mp hmember
      have hnext : cell.1 + 1 < n := of_decide_eq_true hbelow
      simp only [ValidPort, south]
      exact ⟨⟨hvalid.1, hvalid.2⟩, ⟨by omega, hnext⟩⟩
    · obtain ⟨pair, hpair, rfl⟩ := List.mem_map.mp heast
      obtain ⟨cell, hcell, rfl⟩ := List.mem_map.mp hpair
      obtain ⟨hmember, hbelow⟩ := List.mem_filter.mp hcell
      have hvalid := (halfMatrixCells_mem_iff n cell.1 cell.2).mp hmember
      have hnext : cell.2 + 1 < cell.1 := of_decide_eq_true hbelow
      simp only [ValidPort, east]
      exact ⟨hvalid, ⟨hnext, hvalid.2⟩⟩
  · obtain ⟨pair, hpair, rfl⟩ := List.mem_map.mp hturn
    obtain ⟨cell, hcell, rfl⟩ := List.mem_map.mp hpair
    obtain ⟨hmember, hturn⟩ := List.mem_filter.mp hcell
    have hvalid := (halfMatrixCells_mem_iff n cell.1 cell.2).mp hmember
    have hturn' : cell.2 + 1 = cell.1 ∧ cell.1 + 1 < n :=
      of_decide_eq_true hturn
    simp only [ValidPort]
    exact ⟨⟨by omega, hturn'.2⟩, hvalid⟩

private theorem validPort_swap (n : ℕ) (first second point : Port)
    (hfirst : ValidPort n first) (hsecond : ValidPort n second) :
    ValidPort n (Equiv.swap first second point) ↔
      ValidPort n point := by
  by_cases hleft : point = first
  · subst point
    simp [Equiv.swap_apply_left, hfirst, hsecond]
  by_cases hright : point = second
  · subst point
    simp [Equiv.swap_apply_right, hfirst, hsecond]
  · simp [Equiv.swap_apply_of_ne_of_ne hleft hright]

private theorem swapFoldFrom_valid_iff (n : ℕ)
    (start : Equiv.Perm Port) (packet : List (Port × Port))
    (hstart : ∀ point, ValidPort n (start point) ↔ ValidPort n point)
    (hpacket : ∀ entry ∈ packet,
      ValidPort n entry.1 ∧ ValidPort n entry.2)
    (point : Port) :
    ValidPort n (swapFoldFrom start packet point) ↔
      ValidPort n point := by
  induction packet generalizing start with
  | nil => exact hstart point
  | cons entry rest ih =>
      have hhead := hpacket entry (by simp)
      have htail : ∀ item ∈ rest,
          ValidPort n item.1 ∧ ValidPort n item.2 := by
        intro item hitem
        exact hpacket item (by simp [hitem])
      change ValidPort n
          (swapFoldFrom (Equiv.swap entry.1 entry.2 * start) rest point) ↔
        ValidPort n point
      apply ih _ ?_ htail
      intro value
      rw [Equiv.Perm.mul_apply]
      exact (validPort_swap n entry.1 entry.2 (start value)
        hhead.1 hhead.2).trans (hstart value)

/-- The final port return is valid exactly when the port is. -/
theorem finalPortReturn_valid_iff (n : ℕ) (point : Port) :
    ValidPort n (finalPortReturn n point) ↔ ValidPort n point := by
  apply swapFoldFrom_valid_iff n initialPortReturn (fullPacket n)
  · intro value
    rfl
  · exact fullPacket_endpoints_valid n

theorem faceRepresentative_valid (n : ℕ)
    (hn : 2 ≤ n) (face : FaceIndex n) :
    ValidPort n (faceRepresentative n face) := by
  rcases face with (_ | ⟨⟨i, j⟩, hcell⟩ | ⟨i, hrow⟩)
  · change 0 < 1 ∧ 1 < n
    omega
  · change j < i ∧ i < n
    omega
  · change i - 1 < i ∧ i < n
    omega

/-- A valid representative port of a face. -/
def finiteFaceRepresentative (n : ℕ) (hn : 2 ≤ n)
    (face : FaceIndex n) : FinitePort n :=
  ⟨faceRepresentative n face, faceRepresentative_valid n hn face⟩

end SymPlGH.Problem.NumberedThreeColouringHuntPortPacket
