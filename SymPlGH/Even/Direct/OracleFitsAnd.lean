module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenOracleTurns

/-!
# Fitting oracles under weaker conditions

An oracle fitting an expression under a condition fits it under every weaker condition (`oracleFits_weaken`), the
expression over the signature of any datum; in particular under the first part of a conjunction (`oracleFits_fst`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr)

variable {L : ExactFieldPresentation} {R R₀ : RecordDatum L} {wp : CExpr R₀.signature → List ℕ} {A : SelAlg R}
  {O : ℕ → A.Sel}

/-- **An oracle fitting under a condition fits under every weaker condition.** -/
theorem oracleFits_weaken {Q Q' : CExpr R₀.signature → A.Sel → Prop} (himp : ∀ c σ, Q c σ → Q' c σ) :
    ∀ (c : CExpr R₀.signature) (off : ℕ), OracleFits wp A O Q c off → OracleFits wp A O Q' c off
  | .comp f g, off, h => ⟨oracleFits_weaken himp f off h.1, oracleFits_weaken himp g _ h.2⟩
  | .tensor f g, off, h => ⟨oracleFits_weaken himp f off h.1, oracleFits_weaken himp g _ h.2⟩
  | .table _ _ _, _, h => ⟨h.1, himp _ _ h.2⟩
  | .identity _, _, h => ⟨h.1, himp _ _ h.2⟩
  | .cup _, _, h => ⟨h.1, himp _ _ h.2⟩
  | .cap _, _, h => ⟨h.1, himp _ _ h.2⟩
  | .occ _, _, _ => trivial
  | .read _, _, _ => trivial
  | .select _, _, _ => trivial

end SymPlGH.Evaluation.Odd.Record
