module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuChartParityAffine
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPGuoWilliamsUnaryObstruction
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuAntipodalProductType

/-!
# The class premise of Cai–Fu's symmetric hard seed

Theorem 3.11 pairs a symmetric signature outside product type with
one unary `[1,b]` outside the fourth roots. The two-symbol language
then fails all three tractable alternatives. This file checks that
class statement for an arbitrary ordered table. The cited general
symmetric hardness theorem remains a separate obligation.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Core.CaiFu
open scoped Classical BigOperators

/-- An arbitrary ordered table followed by one unary ratio `[1,b]`. -/
def caiFuTableUnaryLanguage (P : Presentation 2) {n : ℕ}
    (table : (Fin n → Fin 2) → P.K) (b : P.K) :
    WeightedLanguage P.K 2 :=
  languageOfList
    [{ arity := n, table := table },
      booleanUnarySignature P (unaryRatioVector P b)]

/-- The label of the table in the table-unary language. -/
def caiFuTableUnaryTableLabel (P : Presentation 2) {n : ℕ}
    (table : (Fin n → Fin 2) → P.K) (b : P.K) :
    Fin (caiFuTableUnaryLanguage P table b).signatureCount :=
  ⟨0, by simp [caiFuTableUnaryLanguage]⟩

/-- The label of the ratio unary in the table-unary language. -/
def caiFuTableUnaryRatioLabel (P : Presentation 2) {n : ℕ}
    (table : (Fin n → Fin 2) → P.K) (b : P.K) :
    Fin (caiFuTableUnaryLanguage P table b).signatureCount :=
  ⟨1, by simp [caiFuTableUnaryLanguage]⟩

/-- The table label of the table-unary language carries the table. -/
@[simp] theorem caiFuTableUnary_table
    (P : Presentation 2) {n : ℕ}
    (table : (Fin n → Fin 2) → P.K) (b : P.K)
    (assignment : Fin n → Fin 2) :
    (caiFuTableUnaryLanguage P table b).signature
      (caiFuTableUnaryTableLabel P table b) assignment =
      table assignment := by
  simp [caiFuTableUnaryLanguage, caiFuTableUnaryTableLabel,
    languageOfList]

/-- The ratio label of the table-unary language carries the unary. -/
@[simp] theorem caiFuTableUnary_unary
    (P : Presentation 2) {n : ℕ}
    (table : (Fin n → Fin 2) → P.K) (b : P.K)
    (assignment : Fin 1 → Fin 2) :
    (caiFuTableUnaryLanguage P table b).signature
      (caiFuTableUnaryRatioLabel P table b) assignment =
      unaryRatioVector P b (assignment 0) := by
  simp [caiFuTableUnaryLanguage, caiFuTableUnaryRatioLabel,
    languageOfList, booleanUnarySignature]

end SymPlGH.Bridge
