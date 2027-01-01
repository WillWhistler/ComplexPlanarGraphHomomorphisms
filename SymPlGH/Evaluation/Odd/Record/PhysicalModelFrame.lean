module

public import SymPlGH.Evaluation.Odd.Record.PhysicalModelLaws
public import SymPlGH.Evaluation.Odd.Record.PhysicalLegs

/-!
# The physical frame of the code datum

Lemma 13.19 (on `F(D_s)` the merges `β_i = m(I ⊗ γ_i)` together identify it unitarily with `n_s`
copies of `K`). For the code datum (`codeDatum`) with its code legs on
the slots (`RecordCodeLegs.ofSlots`, leg values the global slot numbers, `q` the number of slots), a
physical frame: a reference with `p` legs is the frame cable (a list `t` of points, one at each slot,
points numbered globally) followed by `p` code lines (a point `x_l` on each); the opening of a reference
with its block is the compression of the merges, `[t = k][x_l = k(v_l)]` at the regular list `k` and the
leg values `v` (`codeBlockOpen`); the regular list `k` reads the slot `j` as the point `codeAct k j`.
The alphabet has all matrices as generators (`codeFrame`): the actual maps of the record are checked
on it by their matrices.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Evaluation.Frames CodeModel SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

variable (S : Type) [Fintype S] [DecidableEq S] (n : S → ℕ) (a₀ : S)

local notation "D" => codeDatum S n a₀
local notation "W" => RecordDatum.slotWidth (codeDatum S n a₀)

/-- The physical coordinates of a reference with `p` legs: a point at every slot and on every leg. -/
abbrev CodePB (p : ℕ) := (Fin W → Fin W) × (Fin p → Fin W)

/-- The letters of the physical alphabet: a reference with `p` legs, and the letters of the datum. -/
abbrev CodeLetter := ℕ ⊕ Fin (D).letters

/-- **The physical alphabet**: all matrices between two words are generators. -/
abbrev codeAlphabet : Alphabet (CodeLetter S n a₀) where
  dim := fun x => match x with
    | .inl p => Fintype.card (CodePB S n a₀ p)
    | .inr a => (D).letterDim a
  Gen X Y := Matrix (Index (fun x => match x with
    | .inl p => Fintype.card (CodePB S n a₀ p)
    | .inr a => (D).letterDim a) Y) (Index (fun x => match x with
    | .inl p => Fintype.card (CodePB S n a₀ p)
    | .inr a => (D).letterDim a) X) ℂ
  read g := g

end SymPlGH.Evaluation.Odd.Record
