module

public import SymPlGH.Paper.Section14PlusDiscFamilyWrapBand
public import SymPlGH.Paper.Section14PlusDiscTotalSim

/-!
# Moves along wires and the simulation of the steps of letters (Lemma 14.47)

A move along a wire reverses to the inverse permutation and moves compose (`WireMove.symm`, `WireMove.trans_one_left`,
`WireMove.via`); a simulation of the steps of letters may be checked between representatives of the two images
(`LetterStepSimOn.of_wire`, `LetterStepSimOn.of_wire_one`).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {inProgram outP : CExpr R₀.signature → H} {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {ρ : H} {c c' : CExpr R₀.signature} {y y' : List (Fin d)}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐰" => WireMove T code act inProgram outP X ws passes ρ c y
local notation "𝐖" => WireMove T code act inProgram outP X ws passes ρ c' y'
local notation "𝐬" => stepPerm T code act inProgram outP X ws ρ c y

section Moves

variable {x u v z : ℕ × ℕ} {π α β : Equiv.Perm ℕ}

/-- Traversing a wire in reverse inverts its permutation. -/
theorem WireMove.symm (h : 𝐰 x z π) : 𝐰 z x π⁻¹ := by
  obtain ⟨s, hs, rfl⟩ := h
  exact ⟨revSteps s, letterChainOK_rev passes c s _ _ hs, chainTransport_rev code act ρ c y s⟩

theorem WireMove.symm_one (h : 𝐰 x z 1) : 𝐰 z x 1 := by
  simpa only [inv_one] using h.symm

theorem WireMove.step {st : FlowStep} (h : StepJoins ws passes c st x z) :
    𝐰 x z (𝐬 st true) := by
  exact ⟨[(st,true)], ⟨z,h,rfl⟩, by simp only [chainTransport, one_mul]⟩

theorem WireMove.of_eq (h : x = z) : 𝐰 x z 1 := h ▸ WireMove.refl x

theorem WireMove.trans_one_left (h : 𝐰 x u 1) (h' : 𝐰 u z π) : 𝐰 x z π := by
  simpa only [mul_one] using h.trans h'

theorem WireMove.trans_one_right (h : 𝐰 x u π) (h' : 𝐰 u z 1) : 𝐰 x z π := by
  simpa only [one_mul] using h.trans h'

/-- Move between two letters via representatives, cancelling the changes of coordinates at both ends. -/
theorem WireMove.via (hx : 𝐰 x u α) (hz : 𝐰 z v β) (hm : 𝐰 u v (β * π * α⁻¹)) :
    𝐰 x z π := by
  have h := (hx.trans hm).trans hz.symm
  simpa only [mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left] using h

end Moves

variable {lm : ℕ × ℕ → ℕ × ℕ} {U : ℕ × ℕ → Prop}

/-- It suffices to simulate a step between representatives of the two images.
The move to each representative can depend on the letter. -/
theorem LetterStepSimOn.of_wire (M : ℕ × ℕ → ℕ × ℕ) (p : ℕ × ℕ → Equiv.Perm ℕ)
    (hentry : ∀ x a, U x → LeafEntry T inProgram outP X ws ρ c 0 x a →
      LeafEntry T inProgram outP X ws ρ c' 0 (lm x) a)
    (hmove : ∀ x, U x → 𝐖 (lm x) (M x) (p x))
    (hstep : ∀ st x z, U x → U z → StepJoins ws passes c st x z →
      𝐖 (M x) (M z) (p z * 𝐬 st true * (p x)⁻¹)) :
    LetterStepSimOn T code act inProgram outP X ws passes ρ c c' y y' lm U where
  entry := hentry
  step st x z hx hz hs :=
    (hmove x hx).via (hmove z hz) (hstep st x z hx hz hs)

/-- If the moves to representatives are trivial, each step keeps its original permutation. -/
theorem LetterStepSimOn.of_wire_one (M : ℕ × ℕ → ℕ × ℕ)
    (hentry : ∀ x a, U x → LeafEntry T inProgram outP X ws ρ c 0 x a →
      LeafEntry T inProgram outP X ws ρ c' 0 (lm x) a)
    (hmove : ∀ x, U x → 𝐖 (lm x) (M x) 1)
    (hstep : ∀ st x z, U x → U z → StepJoins ws passes c st x z →
      𝐖 (M x) (M z) (𝐬 st true)) :
    LetterStepSimOn T code act inProgram outP X ws passes ρ c c' y y' lm U := by
  apply LetterStepSimOn.of_wire M (fun _ => 1) hentry hmove
  intro st x z hx hz hs
  simpa only [inv_one, one_mul, mul_one] using hstep st x z hx hz hs


end SymPlGH.Paper.Section14Record
