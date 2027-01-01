module

public import SymPlGH.Paper.Section14PlusDiscFamilyCapGroupSrc
public import SymPlGH.Paper.Section14PlusDiscFamilyGroupBounds

/-!
# Bounds for grouped caps, including their two identity blocks at each depth
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Paper.Section14Composite

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

theorem capGroup_count_step (p q : ℕ × Bool) (qs : List (ℕ × Bool)) :
    leafCount (Cat.capPorts ws (p :: q :: qs)) =
      (q :: qs).length + (1 + (q :: qs).length) + leafCount (Cat.capPorts ws (q :: qs)) := by
  have h : leafCount (Cat.idPorts ws (dualPorts (q :: qs))) = (q :: qs).length := by
    rw [capGroup_idcount Cat ws _ (by simp [dualPorts])]
    simp [dualPorts]
  change leafCount (Cat.idPorts ws (dualPorts (q :: qs))) + (1 + leafCount (Cat.idPorts ws (q :: qs))) +
    leafCount (Cat.capPorts ws (q :: qs)) = _
  rw [h, capGroup_idcount Cat ws (q :: qs) (by simp)]

theorem capGroup_count : ∀ ps : List (ℕ × Bool), ps ≠ [] →
    leafCount (Cat.capPorts ws ps) = ps.length ^ 2
  | [], h => (h rfl).elim
  | [_], _ => rfl
  | p::q::qs, _ => by
    rw [capGroup_count_step, capGroup_count (q :: qs) (by simp),
      show (p :: q :: qs).length = (q :: qs).length + 1 from rfl]
    simp only [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    omega

local notation "𝐖" => Cat.plusProgram ws

theorem capGroupIndex_bounds {ps : List (ℕ × Bool)} {o : ℕ} {x : ℕ × ℕ} {i : ℕ}
    (h : capGroupIndex (portLens 𝐖 ps) o x = some i) :
    o ≤ x.1 ∧ x.1 < o + leafCount (Cat.capPorts ws ps) ∧ i < (portLens 𝐖 ps).sum := by
  induction ps generalizing o i with
  | nil => simp [portLens, capGroupIndex] at h
  | cons p ps ih =>
    cases ps with
    | nil =>
      simp only [portLens, List.map_cons, List.map_nil, capGroupIndex] at h
      split at h
      · simp only [Option.some.injEq] at h
        simp only [PlusCatalogue.capPorts, leafCount, portLens, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil]
        omega
      · contradiction
    | cons q qs =>
      let ls := portLens 𝐖 (q :: qs)
      change capGroupIndex ((portWordAt 𝐖 p).length :: ls) o x = some i at h
      rw [capGroup_count_step]
      change _ ∧ _ ∧ i < ((portWordAt 𝐖 p).length :: ls).sum
      rw [List.sum_cons]
      unfold ls at h
      simp only [portLens, List.map_cons, capGroupIndex] at h
      simp only [ls, portLens, List.map_cons, List.length_cons]
      split at h
      · contradiction
      · split at h
        · obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp h
          have hj' := (identsLetter_bounds hj).2
          simp only [List.sum_reverse] at hj'
          simp only [List.length_cons, List.length_map] at *
          omega
        · split at h
          · split at h
            · simp only [Option.some.injEq] at h
              simp only [List.length_cons, List.length_map] at *
              omega
            · contradiction
          · split at h
            · obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp h
              have hj' := (identsLetter_bounds hj).2
              simp only [List.length_cons, List.length_map] at *
              omega
            · obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp h
              have hm := ih hj
              simp only [portLens, List.length_cons, List.map_cons, List.length_map] at hm
              omega

end SymPlGH.Paper.Section14Record
