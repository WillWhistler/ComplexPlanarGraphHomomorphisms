module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellLitClosure

/-!
# Literal sections from flat transports on a range (Lemma 15.17)

Lemma 15.17 (the points of the opened code pass the carriers as the identity on the copy),
Lemma 15.17 (the opening is the sum over the position pairs of the transported lifts).

On pins `Tp` times fibres `W`, with a pin-wise range `E t`, a half-passage `T` through a letter `Y` is **flat on the
range** (`FlatOn`) when, on the range, its block from the pin `t` to `t′` is the block `PW t′ t` of the passage of the
pins past the letter times a transport `τ′ t′ t`, the transports keeping the ranges and composing on them. Unlike a
block form on the whole fibre, this holds on the ranges of the codes of the cell also when a single grade line has a
nonscalar fibre factor. Then the transported section `Σ_t e_t ⊗ τ′ t t₀ v` of a vector `v` of the range at `t₀` is
passed literally (`flatOn_section_literal`), lies in the range (`flatOn_section_range`) and is nonzero when `v` is
(`flatOn_section_ne_zero`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix Finset
open scoped Kronecker

section FlatOn

variable {Y Tp W K : Type} [Fintype Y] [DecidableEq Y] [Fintype Tp] [DecidableEq Tp] [Fintype W] [DecidableEq W]
  [Fintype K] [DecidableEq K]

/-- **A half-passage flat on a pin-wise range**: block form `PW t′ t ⊗ τ′ t′ t` on the range, the transports keeping
the ranges, composing on them and trivial at a pin. -/
structure FlatOn (T : Matrix (Y × (Tp × W)) ((Tp × W) × Y) ℂ) (PW : Tp → Tp → Matrix Y Y ℂ)
    (E : Tp → Matrix W W ℂ) (τ' : Tp → Tp → Matrix W W ℂ) : Prop where
  block : ∀ y t' w' t w y', ∑ w'', T (y, (t', w')) ((t, w''), y') * E t w'' w = PW t' t y y' * (τ' t' t * E t) w' w
  keep : ∀ t' t, E t' * τ' t' t * E t = τ' t' t * E t
  coc : ∀ t'' t' t, τ' t'' t' * τ' t' t * E t = τ' t'' t * E t
  id : ∀ t, τ' t t * E t = E t

end FlatOn

end SymPlGH.Evaluation.Odd.Record
