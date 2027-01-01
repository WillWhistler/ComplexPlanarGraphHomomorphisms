module

public import SymPlGH.Problem.CaiChenGuarded.CaiChenGuardedPivotCallLocal
public import SymPlGH.Problem.CaiChen.CaiChenStackIndexedScalarRequest
public import SymPlGH.Problem.CaiChen.CaiChenHigherClassPacketAt
public import SymPlGH.Encoding.Table
/-!
# Inductive validity of completed marginal packet stacks

Records are appended in increasing suffix order. A valid record
names the same checked CSP and has exact zero/pivot packet equations
at its own suffix. The predicate carries no runtime bits; its only
constructor appends one record at the current stack length.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- The selected physical packet has the exact row equation at the
record's own completed split. -/
def HasExactOriginalMarginalPacketRecordAt
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (input : CheckedRawCSP L)
    (index : ℕ)
    (record : OriginalMarginalPacketRecord P L) : Prop :=
  let base := record.1.1.val.1
  let output := fun pre : List (Fin d) =>
    (higherClassNormalizedPacketSelectorProgram
      P fallback operation).run (pre, record.2)
  base = (input, index) ∧
  ∀ (pre : List (Fin d)),
    pre.length = originalMarginalPrefixArity P L base →
    (output pre = none →
      ∀ child : Fin d,
        suffixMarginal (rawListWeight L base.1) base.2
          (pre ++ [child]) = 0) ∧
    (∀ (pivot : Fin d) (printed : List P.K),
      output pre = some (pivot, printed) →
      ∃ vector : Fin d → P.K,
        printed = List.ofFn vector ∧
        ∀ child : Fin d,
          suffixMarginal (rawListWeight L base.1) base.2
            (pre ++ [child]) =
          suffixMarginal (rawListWeight L base.1) base.2
            (pre ++ [pivot]) * vector child)

/-- The empty stack is valid. Appending at the current length puts
the next completed marginal at exactly that suffix index. -/
inductive IsValidOriginalMarginalPacketStack
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (input : CheckedRawCSP L) :
    OriginalMarginalPacketStack P L → Prop
  | nil : IsValidOriginalMarginalPacketStack P L fallback
      operation input []
  | snoc {stack : OriginalMarginalPacketStack P L}
      (record : OriginalMarginalPacketRecord P L)
      (hstack : IsValidOriginalMarginalPacketStack P L
        fallback operation input stack)
      (hrecord : HasExactOriginalMarginalPacketRecordAt
        P L fallback operation input stack.length record) :
      IsValidOriginalMarginalPacketStack P L fallback
        operation input (stack ++ [record])

/-- Validity of the stack is preserved by appending a record at its
current suffix index. -/
theorem validOriginalMarginalPacketStack_snoc
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (input : CheckedRawCSP L)
    (stack : OriginalMarginalPacketStack P L)
    (record : OriginalMarginalPacketRecord P L)
    (hstack : IsValidOriginalMarginalPacketStack P L
      fallback operation input stack)
    (hrecord : HasExactOriginalMarginalPacketRecordAt
      P L fallback operation input stack.length record) :
    IsValidOriginalMarginalPacketStack P L fallback
      operation input (stack ++ [record]) :=
  .snoc record hstack hrecord

/-- Every selected physical record of a valid stack has its packet
contract at exactly the selected suffix index. -/
theorem validOriginalMarginalPacketStack_selected
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (input : CheckedRawCSP L)
    (stack : OriginalMarginalPacketStack P L)
    (hstack : IsValidOriginalMarginalPacketStack P L
      fallback operation input stack)
    (index : ℕ) (record : OriginalMarginalPacketRecord P L)
    (hselected : stack[index]? = some record) :
    HasExactOriginalMarginalPacketRecordAt P L fallback
      operation input index record := by
  induction hstack with
  | nil => simp at hselected
  | @snoc earlier last hprev hlast ih =>
      by_cases hindex : index < earlier.length
      · rw [List.getElem?_append_left hindex] at hselected
        exact ih hselected
      · have hbound : index < (earlier ++ [last]).length :=
          (List.getElem?_eq_some_iff.mp hselected).1
        have hlastIndex : index = earlier.length := by
          simp only [List.length_append, List.length_singleton]
            at hbound
          omega
        subst index
        have hlookup :
            (earlier ++ [last])[earlier.length]? =
              some last := by
          rw [List.getElem?_append_right (by omega)]
          simp
        rw [hlookup] at hselected
        have hEq : last = record :=
          Option.some.inj hselected
        subst record
        exact hlast

end SymPlGH.Problem.CaiChen
