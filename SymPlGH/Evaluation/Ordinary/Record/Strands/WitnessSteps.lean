module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.WitnessValues
public import SymPlGH.Evaluation.Ordinary.Record.Strands.Witness

@[expose] public section

attribute [local simp] Function.swap

/-!
# The steps of the witness

The product start followed by the caps is in range from the empty word (`witness_range`), its states
after `t` caps are the step states, and after all caps it is the layered program
(`stateOf_witness`). On templates, `witnessStepsT` lists one cap step per cap: the comparison of the
state before the cap on the capped pair and the test of the state after it. With checked caps the
state template read at a tuple is the identity-cap state scaled by the checks done so far
(`refMoves_stateT_scaled`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open Strand

open Strand

variable {K : Type} [CommRing K] {d : ℕ} [NeZero d] (par : Fin d → ZMod 2)

/-- The program of valid blocks is in range. -/
theorem blocksProg_range : ∀ (bs : List (ℕ × List (Move K d))) (L : ℕ), ValidBlocks bs L →
    InRange (blocksProg bs) L ∧ widthOut (blocksProg bs) L = L + blocksWidth bs
  | [], _, _ => ⟨trivial, by simp [blocksProg, blocksWidth, widthOut]⟩
  | (q, B) :: R, L, ⟨hq, hB, hR⟩ => by
    obtain ⟨h1, h2⟩ := inRange_map_shift B 0 q (L - q) hB
    rw [show q + 0 + (L - q) = L by omega] at h1 h2
    rw [show q + widthOut B 0 + (L - q) = L + widthOut B 0 by omega] at h2
    obtain ⟨h3, h4⟩ := blocksProg_range R _ hR
    refine ⟨inRange_append _ _ _ h1 (by rw [h2]; exact h3), ?_⟩
    rw [blocksProg_cons, widthOut_append, h2, h4]
    simp [blocksWidth]; omega

/-! ## The steps on templates -/

section Templates

variable {m R D : ℕ} [NeZero R] [NeZero D]
  (idLetter : Fin m) (adjLetter conjLetter : Fin m → Fin m) (adjTab conjTab : Fin R → Fin R)

/-- The state template after `t` caps. -/
def stateT (Ls : List (LayerT m R)) (t : ℕ) : List (RefEntry m R) :=
  blocksT (startBlocksT idLetter Ls) ++ (capsT idLetter Ls).take t

variable {K : Type} [CommRing K] {sd : ℕ} [NeZero sd] (Tab : Fin m → Matrix (Fin sd) (Fin sd) K)
  (tab : Fin R → Config D → Fin m × ZMod 2)

end Templates

/-! ## Homogeneity and range of the step states -/

section StepFacts

open PlanarCounting.Statement Matrix

variable {m R D : ℕ} [NeZero R] [NeZero D]
  (idLetter : Fin m) (adjLetter conjLetter : Fin m → Fin m) (adjTab conjTab : Fin R → Fin R)
  (L : ExactFieldPresentation) {d : ℕ} [NeZero d] (par : Fin d → ZMod 2)
  (T : Fin m → Matrix (Fin d) (Fin d) L.K) (tab : Fin R → Config D → Fin m × ZMod 2)

end StepFacts

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
