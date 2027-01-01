module

public import SymPlGH.Evaluation.Odd.Record.RowsEval

/-!
# The tables of the row evaluator

Lemma 14.37. Full rows are kept as zero or a ledger times one of
finitely many representatives. Every representative is a row at one input block and one output column (`inBlock`, `outCol`): the input
block of a row is forced by its column and the output column of a twisted right-linear map is the image of
its input column. The evaluator reads three tables on the representatives:
- `comp`: the composite map of two representatives (the second read at the output column of the first);
- `tens`: the tensor map at a middle block;
- `root`: the reading of a representative at the root column, `rootRead`.
Each entry is `none` (not needed), `some none` (zero) or `some (some (g, r))` (the ledger `g` times the
representative `r`). It is correct when given, and given whenever the result is zero or a nonzero multiple
of a representative. The leaf rows are read from the banks in the same form.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace MoritaLines

variable {M : MoritaLines R laws}

/-- **The root reading of a full row at the column `c`** (for Theorem 15.11): the root constants of the matrix
units against the row at the input and output pairs of the column, output right index `0`. -/
def rootRead (hsize : ∀ b, 0 < M.size b) (c : Fin M.blocks) (x : M.FullRow) : L.K :=
  ∑ j : Fin (M.size c), ∑ j' : Fin (M.size c),
    x (⟨c,j⟩,(⟨c,j'⟩,⟨c,⟨0,hsize c⟩⟩)) * WordLines.rootConst (M := M) c j' j

end MoritaLines

/-- A vector is zero or a nonzero multiple of a representative. -/
def InLines {M : MoritaLines R laws} {n : ℕ} (rep : Fin n → M.FullRow) (x : M.FullRow) : Prop :=
  x = 0 ∨ ∃ (s : L.K) (r : Fin n), s ≠ 0 ∧ x = s • rep r

/-- **The tables of the row evaluator** (Lemma 14.37), over a ledger group `Λ` with values `val`. -/
structure EvenTables (M : MoritaLines R laws) (hsize : ∀ b, 0 < M.size b) (Λ : Type) [CommGroup Λ]
    (val : Λ →* L.Kˣ) where
  /-- The representatives of the lines. -/
  n : ℕ
  rep : Fin n → M.FullRow
  rep_ne : ∀ r, rep r ≠ 0
  /-- Every representative is a row at one input block and one output column. -/
  inBlock : Fin n → Fin M.blocks
  rep_inBlock : ∀ r q, rep r q ≠ 0 → q.1.1 = inBlock r
  outCol : Fin n → Fin M.blocks
  rep_outCol : ∀ r q, rep r q ≠ 0 → q.2.2.1 = outCol r
  /-- The composite table. -/
  comp : Fin n → Fin n → Option (Option (Λ × Fin n))
  comp_zero : ∀ r r', comp r r' = some none → M.compMap hsize (rep r) (fun _ => rep r') = 0
  comp_line : ∀ r r' g r'', comp r r' = some (some (g,r'')) →
    M.compMap hsize (rep r) (fun _ => rep r') = ((val g : L.Kˣ) : L.K) • rep r''
  comp_defined : ∀ r r', InLines rep (M.compMap hsize (rep r) (fun _ => rep r')) → comp r r' ≠ none
  /-- The tensor table at a middle block. -/
  tens : Fin M.blocks → Fin n → Fin n → Option (Option (Λ × Fin n))
  tens_zero : ∀ c₁ r r', tens c₁ r r' = some none → M.tensMap hsize c₁ (rep r) (rep r') = 0
  tens_line : ∀ c₁ r r' g r'', tens c₁ r r' = some (some (g,r'')) →
    M.tensMap hsize c₁ (rep r) (rep r') = ((val g : L.Kˣ) : L.K) • rep r''
  tens_defined : ∀ c₁ r r', InLines rep (M.tensMap hsize c₁ (rep r) (rep r')) → tens c₁ r r' ≠ none
  /-- The root table. -/
  root : Fin M.blocks → Fin n → Option (Option Λ)
  root_zero : ∀ c r, root c r = some none → M.rootRead hsize c (rep r) = 0
  root_unit : ∀ c r g, root c r = some (some g) → M.rootRead hsize c (rep r) = ((val g : L.Kˣ) : L.K)
  root_total : ∀ c r, root c r ≠ none

end SymPlGH.Evaluation.Odd.Record
