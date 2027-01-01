module

public import SymPlGH.Source.TwoDartVertexSuppression
public import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# A short orbit away from the rooted vertex and face

The two colours on an alternating cycle give an even cycle length.
Euler's identity then forces a two-dart vertex or face away from the
two marked orbits.
-/

@[expose] public section

namespace SymPlGH.Source.Permutation

open Equiv Equiv.Perm
open scoped BigOperators

variable {D : Type*}

/-- The two successive darts fill an entire cycle of length two. -/
abbrev TwoDartCycle (p : Perm D) (d : D) : Prop :=
  IsDisplayedTwoCycle p d (p d)

/-- The successor of a dart on a two-dart cycle is on a two-dart cycle. -/
theorem TwoDartCycle.next {p : Perm D} {d : D} (h : TwoDartCycle p d) :
    TwoDartCycle p (p d) :=
  ⟨fun same => h.first_moved (same.trans h.second_to_first), rfl,
    congrArg p h.second_to_first⟩

/-- On a two-dart cycle, a point is on the cycle of `d` exactly when it is `d` or `p d`. -/
theorem TwoDartCycle.sameCycle_iff [Finite D] {p : Perm D} {d e : D}
    (h : TwoDartCycle p d) : p.SameCycle d e ↔ e = d ∨ e = p d := by
  constructor
  · intro same
    obtain ⟨n, rfl⟩ := same.exists_nat_pow_eq
    clear same
    induction n with
    | zero => exact Or.inl (Equiv.Perm.one_apply d)
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      rcases ih with read | read
      · exact Or.inr (congrArg p read)
      · exact Or.inl ((congrArg p read).trans h.second_to_first)
  · rintro (rfl | rfl)
    · exact SameCycle.refl p _
    · exact ⟨1, by rw [zpow_one]⟩

/-- Every point lies on the cycle of its successor. -/
theorem TwoDartCycle.sameCycle_next {p : Perm D} {d : D} :
    p.SameCycle d (p d) :=
  ⟨1, by rw [zpow_one]⟩

variable [Fintype D] [DecidableEq D]

/-- A moved point lies on a two-dart cycle exactly when its cycle has two points. -/
theorem twoDartCycle_iff_card_cycleSupport {p : Perm D} {d : D} (moved : p d ≠ d) :
    TwoDartCycle p d ↔ (p.cycleOf d).supportFinset.card = 2 := by
  classical
  let s := (p.cycleOf d).supportFinset
  have mem (e : D) : e ∈ s ↔ p.SameCycle d e := mem_supportFinset_cycleOf_iff' moved
  have subset : {d, p d} ⊆ s := by
    intro e he
    rcases Finset.mem_insert.mp he with rfl | h
    · exact (mem _).mpr (SameCycle.refl p _)
    · obtain rfl := Finset.mem_singleton.mp h
      exact (mem _).mpr TwoDartCycle.sameCycle_next
  have card : ({d, p d} : Finset D).card = 2 := Finset.card_pair moved.symm
  constructor
  · intro two
    have read : s = {d, p d} := by
      ext e
      rw [mem, two.sameCycle_iff]
      simp
    exact congrArg Finset.card read |>.trans card
  · intro width
    have read : ({d, p d} : Finset D) = s :=
      Finset.eq_of_subset_of_card_le subset (width.trans card.symm).le
    have reached : p.SameCycle d (p (p d)) :=
      TwoDartCycle.sameCycle_next.trans TwoDartCycle.sameCycle_next
    have inside : p (p d) ∈ ({d, p d} : Finset D) := read ▸ ((mem _).mpr reached)
    rcases Finset.mem_insert.mp inside with fixed | back
    · exact ⟨moved.symm, rfl, fixed⟩
    · exact (moved (p.injective (Finset.mem_singleton.mp back))).elim

omit [Fintype D] [DecidableEq D] in
/-- A permutation flipping a Boolean colour has no fixed points. -/
theorem not_fixed_of_colour_flip {p : Perm D} (colour : D → Bool)
    (flips : ∀ d, colour (p d) = !(colour d)) (d : D) : p d ≠ d := by
  intro fixed
  have read := flips d
  rw [fixed] at read
  cases bit : colour d <;> simp [bit] at read

/-- If the permutation flips a Boolean colouring, every cycle has even length. -/
theorem even_card_cycleSupport_of_colour_flip (p : Perm D) (colour : D → Bool)
    (flips : ∀ d, colour (p d) = !(colour d)) (d : D) : Even (p.cycleOf d).supportFinset.card := by
  classical
  have hpow (n : ℕ) :
      colour ((p ^ n) d) = if n % 2 = 0 then colour d else !(colour d) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, flips, ih]
      by_cases even : n % 2 = 0
      · have odd : (n + 1) % 2 ≠ 0 := by omega
        simp [even, odd]
      · have even' : (n + 1) % 2 = 0 := by omega
        simp [even, even']
  let width := (p.cycleOf d).supportFinset.card
  have fixes : (p ^ width) d = d := by
    rw [← cycleOf_pow_apply_self, show width = orderOf (p.cycleOf d) from
      (isCycle_cycleOf p (not_fixed_of_colour_flip colour flips d)).orderOf.symm, pow_orderOf_eq_one]
    rfl
  have even : width % 2 = 0 := by
    by_contra odd
    have impossible := hpow width
    rw [fixes, ite_eq_right odd] at impossible
    cases bit : colour d <;> simp [bit] at impossible
  exact Nat.even_iff.mpr even

private theorem four_mul_orbitCount_le_of_only_root_twoDart (p : Perm D) (root : D)
    (colour : D → Bool) (flips : ∀ d, colour (p d) = !(colour d))
    (atRoot : ∀ d, TwoDartCycle p d → p.SameCycle d root) :
    4 * orbitCount p ≤ Fintype.card D + 2 := by
  classical
  let cycles := p.cycleFactorsFinset
  let chosen := p.cycleOf root
  have moved := not_fixed_of_colour_flip colour flips
  have chosenMem : chosen ∈ cycles :=
    cycleOf_mem_cycleFactorsFinset_iff.mpr (mem_supportFinset_iff.mpr (moved root))
  have chosenSize : 2 ≤ chosen.supportFinset.card := (isCycle_cycleOf p (moved root)).two_le_card_supportFinset
  have lower (c : Perm D) (hc : c ∈ cycles.erase chosen) : 4 ≤ c.supportFinset.card := by
    have listed := (Finset.mem_erase.mp hc).2
    have cycle := (mem_cycleFactorsFinset_iff.mp listed).1
    obtain ⟨d, hd⟩ := cycle.nonempty_supportFinset
    have read : c = p.cycleOf d := (eq_cycleOf_of_mem_cycleFactorsFinset_iff p c listed d).mpr hd
    have positive := cycle.two_le_card_supportFinset
    have even : c.supportFinset.card % 2 = 0 := Nat.even_iff.mp
      (read ▸ even_card_cycleSupport_of_colour_flip p colour flips d)
    by_contra short
    have two : c.supportFinset.card = 2 := by omega
    have centre := (twoDartCycle_iff_card_cycleSupport (moved d)).mpr (read ▸ two)
    exact (Finset.mem_erase.mp hc).1 (read.trans (atRoot d centre).cycleOf_eq)
  have total : (∑ c ∈ cycles, c.supportFinset.card) = Fintype.card D := by
    have full : p.supportFinset = Finset.univ := by
      ext d
      simp [moved d]
    rw [← Finset.card_univ, ← full, ← sum_cycleType]
    rfl
  have split : (∑ c ∈ cycles.erase chosen, c.supportFinset.card) + chosen.supportFinset.card =
      ∑ c ∈ cycles, c.supportFinset.card := Finset.sum_erase_add _ _ chosenMem
  have count : (cycles.erase chosen).card + 1 = orbitCount p := by
    rw [Finset.card_erase_add_one chosenMem, orbitCount_eq_card_cycleFactorsFinset_add]
    have noFixed : Fintype.card {d // p d = d} = 0 := by
      rw [Fintype.card_subtype]
      simp [moved]
    rw [noFixed, add_zero]
  have sumLower : 4 * (cycles.erase chosen).card ≤ ∑ c ∈ cycles.erase chosen, c.supportFinset.card := by
    simpa [Nat.mul_comm] using Finset.sum_le_sum (s := cycles.erase chosen)
      (f := fun _ => (4 : ℕ)) (fun c hc => lower c hc)
  omega

/-- A connected planar Euler identity with alternating vertex and face
cycles forces a two-dart orbit outside the two named root cycles. -/
theorem exists_twoDartCycle_away_of_planar_counts (vertex face : Perm D) (root : D)
    (vertexColour faceColour : D → Bool)
    (vertexFlips : ∀ d, vertexColour (vertex d) = !(vertexColour d))
    (faceFlips : ∀ d, faceColour (face d) = !(faceColour d))
    (euler : orbitCount vertex + orbitCount face = Fintype.card D / 2 + 2) :
    (∃ d, TwoDartCycle vertex d ∧ ¬ vertex.SameCycle d root) ∨
      (∃ d, TwoDartCycle face d ∧ ¬ face.SameCycle d root) := by
  by_contra missing
  push Not at missing
  have left := four_mul_orbitCount_le_of_only_root_twoDart vertex root vertexColour vertexFlips missing.1
  have right := four_mul_orbitCount_le_of_only_root_twoDart face root faceColour faceFlips missing.2
  omega

end SymPlGH.Source.Permutation
