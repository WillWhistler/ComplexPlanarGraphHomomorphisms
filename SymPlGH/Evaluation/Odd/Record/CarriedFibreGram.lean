module

public import SymPlGH.Evaluation.Odd.Record.ReaderCarried
public import SymPlGH.Evaluation.Odd.Codes.PlaceGramSupport

@[expose] public section

attribute [local simp] Function.swap

/-!
# The counit traces of the carried fibres from their Gram (Lemma 15.17)

Lemma 15.17 (the right trace at the surviving index is the counit times the normalization, which needs the scalar
hypothesis; the trace computation by the multiplication Gram), Lemma 13.1 (the powers rule).

Let `c` be a passage of a code `K` through a strand `Y` (unitary, keeping the support, natural for the unit) and `ρ` a
natural dagger action of `K` on `Y` by slices. The carried fibres `F_h' = Σ_h B_(h'h) ρ_hᴴ` of the adjoint slices
through the blocks `B` of the passage are the slices of the converted right action:

* the counit passes the strand, `Σ_h' conj η_h' B_(h'x) = conj η_x 1` (`sum_counit_smul_codeBlock`), so the carried
  fibres expand the identity with the counit, `Σ_h' conj η_h' F_h' = 1` (`sum_counit_smul_carriedFibre`), and their
  adjoints with the unit (`sum_unit_smul_carriedFibre_adj`);
* they read their index on the support, `Σ_x P_(h'x) F_x = F_h'` (`sum_P_smul_carriedFibre`).

So the powers rule on the support (`trace_eq_counit_of_powers_fam`) applies to the adjoint carried fibres: if their
Gram `tr(F_h F_h'ᴴ)` has finitely many power rays, a combination `Σ_h' u_h' F_h'ᴴ` vanishes only when `P u = 0` (the
faithfulness of the converted right action, which fails without the scalar magic matrix: Mirror 937, traces `(4, 0)`,
Gram `diag(4, 0)`) and `d |η|² = |Y|`, then `tr F_h' = d η_h'` (`trace_carriedFibre_adj_of_powers`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Codes SymPlGH.CopyPartition
open ComplexRecordData (codeBlock carriedFibre)
open scoped Kronecker

variable {Y : Type} [Fintype Y] [DecidableEq Y]

end SymPlGH.Evaluation.Odd.Record
