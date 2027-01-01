module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPGuoWilliamsGramObstruction
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPGuoWilliamsUnaryObstruction
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuCanonicalH2MFP

/-!
# The two-symbol Boolean language

The symmetric Gram binary and the unary ratio are kept as separate
ordered symbols. A single language then fails each checked Cai–Fu
easy-side alternative for concrete algebraic reasons.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Problem.GraphMatrix
open SymPlGH.Core.Gaussian
open scoped Matrix

variable (P : Presentation 2)

/-- The binary Gram symbol followed by the unary `[1,t]` symbol. -/
def guoWilliamsTwoSymbolLanguage
    (p q r s w t : P.K) : WeightedLanguage P.K 2 where
  signatureCount := 2
  arity := fun label => if label = 0 then 2 else 1
  signature := by
    intro label
    by_cases hzero : label = 0
    · subst label
      exact fun assignment =>
        weightedBooleanGram P p q r s 1 w
          (assignment 0) (assignment 1)
    · have hone : label = 1 := by
        apply Fin.ext
        have hlt := label.isLt
        have hne : label.val ≠ 0 := by
          intro hz
          exact hzero (Fin.ext hz)
        omega
      subst label
      exact fun assignment => if assignment 0 = 0 then 1 else t

/-- The label of the binary signature of the two-symbol language. -/
def guoWilliamsBinaryLabel (p q r s w t : P.K) :
    Fin (guoWilliamsTwoSymbolLanguage P p q r s w t).signatureCount :=
  ⟨0, by simp [guoWilliamsTwoSymbolLanguage]⟩

/-- The label of the unary signature of the two-symbol language. -/
def guoWilliamsUnaryLabel (p q r s w t : P.K) :
    Fin (guoWilliamsTwoSymbolLanguage P p q r s w t).signatureCount :=
  ⟨1, by simp [guoWilliamsTwoSymbolLanguage]⟩

/-- The binary label of the two-symbol language carries the binary signature. -/
@[simp] theorem guoWilliamsTwoSymbolLanguage_binary
    (p q r s w t : P.K) (bits : Fin 2 → Fin 2) :
    (guoWilliamsTwoSymbolLanguage P p q r s w t).signature
      (guoWilliamsBinaryLabel P p q r s w t) bits =
      weightedBooleanGram P p q r s 1 w (bits 0) (bits 1) := by
  simp [guoWilliamsTwoSymbolLanguage, guoWilliamsBinaryLabel]

/-- The unary label of the two-symbol language carries the unary signature. -/
@[simp] theorem guoWilliamsTwoSymbolLanguage_unary
    (p q r s w t : P.K) (bits : Fin 1 → Fin 2) :
    (guoWilliamsTwoSymbolLanguage P p q r s w t).signature
      (guoWilliamsUnaryLabel P p q r s w t) bits =
      (if bits 0 = 0 then 1 else t) := by
  simp [guoWilliamsTwoSymbolLanguage, guoWilliamsUnaryLabel]

end SymPlGH.Bridge
