module

public import SymPlGH.Problem.CaiChen.CaiChenBaseFixedTerminalCaps

/-!
# First successor table from a finite frame

A finite frame at square arity supplies a common Mal'tsev
operation and preserved fixed support tables. Choosing those
resources once for the fixed language leaves a single costed
program whose runtime input is only the checked CSP.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured
open SymPlGH.Problem.CSP

/-- A fixed operation selected from the structural certificate
given by finite type at square arity. -/
noncomputable def baseFiniteFrameOperation
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hfinite : L.FiniteFrameAt (d * d)) :
    Fin d → Fin d → Fin d → Fin d :=
  Classical.choose
    (L.finite_type_structural_certificate P hfinite).commonMalTsev

/-- The base frame operation is a Mal'tsev operation that preserves every nonplanar primitive
    positive relation of the language. -/
theorem baseFiniteFrameOperation_spec
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hfinite : L.FiniteFrameAt (d * d)) :
    IsMalTsev (baseFiniteFrameOperation P L hfinite) ∧
    ∀ (n : ℕ) (relation : (Fin n → Fin d) → Prop),
      NonplanarPPRelation P L n relation →
        PreservesRelation
          (baseFiniteFrameOperation P L hfinite) relation := by
  exact Classical.choose_spec
    (L.finite_type_structural_certificate P hfinite).commonMalTsev

/-- Fixed support tables are preserved by the chosen operation. -/
noncomputable def baseFiniteFramePaletteTables
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hfinite : L.FiniteFrameAt (d * d)) :
    MalTsevPaletteTables L (baseFiniteFrameOperation P L
      hfinite) := {
  table := L.fixedSupportTable P
  correct := L.mem_fixedSupportTable_iff P
  preserves := L.fixedSupportTable_preserved P
    (baseFiniteFrameOperation P L hfinite)
    (baseFiniteFrameOperation_spec P L hfinite).2
}

end SymPlGH.Problem.CaiChen
