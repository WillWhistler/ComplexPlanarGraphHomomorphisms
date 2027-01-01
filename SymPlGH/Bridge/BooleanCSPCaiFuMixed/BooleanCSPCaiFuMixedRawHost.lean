module

public import SymPlGH.Problem.Nonplanar.NonplanarMixedOpenCSPSubstitution
public import SymPlGH.Bridge.BooleanCSPCaiFuCor76.BooleanCSPCaiFuCor76MixedSourceQuery
public import SymPlGH.Bridge.PaletteNegative.PaletteNegativeBoundaryCopyValue

/-!
# Splitting a checked mixed Cai–Fu source by its exceptional label

The physical source language is the original ordered right palette
followed by one additional ordered table. A checked numeric code splits its
constraint occurrences into original rows and exceptional rows.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open scoped Classical BigOperators

variable {arity : ℕ}

/-- The original right roster with one additional ordered table. -/
abbrev caiFuMixedSourceLanguage
    (P : Presentation 2) (table : (Fin arity → Fin 2) → P.K) : WeightedLanguage P.K 2 :=
  caiFuCor710NamedAmbientLanguage P table

/-- Original-language occurrences in one checked mixed source. -/
def CaiFuMixedRawOrdinary
    (P : Presentation 2)
    (table : (Fin arity → Fin 2) → P.K)
    (input : CheckedRawCSP (caiFuMixedSourceLanguage P table)) :=
  { c : Fin input.val.constraints.length //
    (input.val.labelAt input.property c).val < P.palette.right.length }

/-- Adjoined-label occurrences in one checked mixed source. -/
def CaiFuMixedRawExceptional
    (P : Presentation 2)
    (table : (Fin arity → Fin 2) → P.K)
    (input : CheckedRawCSP (caiFuMixedSourceLanguage P table)) :=
  { c : Fin input.val.constraints.length //
    ¬ (input.val.labelAt input.property c).val < P.palette.right.length }

/-- `CaiFuMixedRawOrdinary P table input` is finite. -/
noncomputable instance caiFuMixedRawOrdinaryFintype
    (P : Presentation 2)
    (table : (Fin arity → Fin 2) → P.K)
    (input : CheckedRawCSP (caiFuMixedSourceLanguage P table)) :
    Fintype (CaiFuMixedRawOrdinary P table input) := by
  unfold CaiFuMixedRawOrdinary
  infer_instance

/-- `CaiFuMixedRawExceptional P table input` is finite. -/
noncomputable instance caiFuMixedRawExceptionalFintype
    (P : Presentation 2)
    (table : (Fin arity → Fin 2) → P.K)
    (input : CheckedRawCSP (caiFuMixedSourceLanguage P table)) :
    Fintype (CaiFuMixedRawExceptional P table input) := by
  unfold CaiFuMixedRawExceptional
  infer_instance

/-- The original label retains its numeric index in the prefix. -/
def CaiFuMixedRawOrdinary.label
    (P : Presentation 2)
    (table : (Fin arity → Fin 2) → P.K)
    (input : CheckedRawCSP (caiFuMixedSourceLanguage P table))
    (c : CaiFuMixedRawOrdinary P table input) :
    Fin (languageOfList P.palette.right).signatureCount :=
  ⟨(input.val.labelAt input.property c.1).val, c.2⟩

/-- Along an equality of signatures, the table of the first at `bits` is the table of the second at
    `bits` reindexed by the cast of arities. -/
theorem caiFuMixed_signature_cast
    {K : Type} {d : ℕ}
    {first second : Statement.Signature K d}
    (heq : first = second)
    (bits : Fin first.arity → Fin d) :
    first.table bits = second.table
      (bits ∘ Fin.cast (congrArg (fun sig => sig.arity) heq).symm) := by
  cases heq
  rfl

end SymPlGH.Bridge
