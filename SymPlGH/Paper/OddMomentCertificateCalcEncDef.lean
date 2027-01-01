module

public import SymPlGH.Paper.OddMomentCertificateCalcRl2

/-!
# The encoding of a string from a standard string

Section 43.2: the encoding `enc_{p;X}` of `X` from the standard string `p` (`Calc.encS`), the wires of
`X` appended one at a time.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.OddMomentCertificate

open SymPlGH.Decision.Compile
open scoped BigOperators

namespace Calc

variable (K : Calc)

/-- **The encoding of `X` from the standard string `p`.** -/
def encS (p : Std) (X : List Lt) : List (Std × FM) :=
  (List.range X.length).foldl
    (fun parts k => K.encStep (K.ssz p * K.sz (X.take k)) parts (X.getD k (Lt.ex false))) [(p, fid (K.ssz p))]

variable {K}

theorem encFrom_eq (i : Option ℕ) (X : List Lt) : K.encFrom i X = K.encS (i, []) X := rfl

theorem enc_eq (X : List Lt) : K.enc X = K.encS (none, []) X := rfl

theorem encS_nil (p : Std) : K.encS p [] = [(p, fid (K.ssz p))] := rfl

end Calc

end SymPlGH.Paper.OddMomentCertificate
