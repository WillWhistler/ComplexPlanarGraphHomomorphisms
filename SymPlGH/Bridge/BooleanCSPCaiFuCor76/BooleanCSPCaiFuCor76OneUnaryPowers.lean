module

public import SymPlGH.Bridge.BooleanCSPCaiFuCor76.BooleanCSPCaiFuCor76RawCompiler
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuNamedFourWeightMenu

/-!
# One named fourth-root unary for the Cai–Fu four-weight menu

The four normalized source-query unary rows are powers 4, 2, 1, 3
of one named unary weight ω. The physical printer replaces each
menu row by that many occurrences of the *original* named unary.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP

variable {K : Type} [Field K]

/-- Number of original ω-unary occurrences for each Corollary 7.6 label.
The neutral weight 1 uses ω⁴ so that every source edge stays in the
physical incidence code. -/
def caiFuCor76PowerCount : Fin 4 → ℕ := ![4, 2, 1, 3]

/-- Exactly the two original source symbols: the named ordered right
ternary and the named projective right unary `[s,sω]`. -/
def caiFuCor76NamedPowerTargetLanguage
    (table : (Fin 3 → Fin 2) → K) (scalar ω : K) :
    WeightedLanguage K 2 where
  signatureCount := 2
  arity := Fin.cases 3 (fun _ : Fin 1 => 1)
  signature := Fin.cases
    (motive := fun label : Fin 2 =>
      Signature K 2 (Fin.cases 3 (fun _ : Fin 1 => 1) label))
    (by change Signature K 2 3; exact table)
    (fun _ : Fin 1 => by
      change Signature K 2 1
      exact fun bits => scalar *
        (if bits 0 = 0 then 1 else ω))

/-- Symbol `0` of the named power target language is the ternary table. -/
@[simp] theorem caiFuCor76NamedPowerTargetLanguage_signature_zero
    (table : (Fin 3 → Fin 2) → K) (scalar ω : K)
    (bits : Fin 3 → Fin 2) :
    (caiFuCor76NamedPowerTargetLanguage table scalar ω).signature
      (0 : Fin 2) bits = table bits := rfl

/-- Symbol `1` of the named power target language is the unary `scalar * (1, ω)`. -/
@[simp] theorem caiFuCor76NamedPowerTargetLanguage_signature_one
    (table : (Fin 3 → Fin 2) → K) (scalar ω : K)
    (bits : Fin 1 → Fin 2) :
    (caiFuCor76NamedPowerTargetLanguage table scalar ω).signature
      (1 : Fin 2) bits =
        scalar * (if bits 0 = 0 then 1 else ω) := rfl

end SymPlGH.Bridge
