module

public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeSearchStep
public import SymPlGH.Complexity.Structured.CappedThreadFold

/-!
# Source-paid capped iteration of type-discovery transitions

Every transition is a costed standard-TM2 program. A physical list
of unit markers pays for the number of transitions and a unary cap
pays for the maximum mutable state size. The capped host is
unconditionally polynomial time. On a run whose ordinary prefix
states fit the cap, it agrees exactly with the ordinary step fold.
Sufficient markers and a sufficient cap from the encoded CSP instance,
and a run reaching an empty stack with the exact root type, are not part
of this file.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

abbrev CaiChenPhysicalTypeCappedSearch.Full {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) :=
  physicalTypeSearchFullStateEncoding
    contextEncoding d
open CaiChenPhysicalTypeCappedSearch
abbrev CaiChenPhysicalTypeCappedSearch.ClientInput {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) :=
  prodBitEncoding (Full contextEncoding d)
    unitBitEncoding
noncomputable abbrev CaiChenPhysicalTypeCappedSearch.CapState {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) :=
  cappedThreadStateEncoding
    (Full contextEncoding d)
noncomputable abbrev Input_caiChenPhysicalTypeCappedSearch {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) :=
  inputEncoding
    (CapState contextEncoding d)
    unitBitEncoding

/-- One transition client, ignoring the physical unit marker that
pays for the call. -/
noncomputable def physicalTypeSearchClientProgram
    {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (arity : Context → ℕ)
    (support : (context : Context) →
      (Fin (arity context) → Fin d) → Prop)
    (label : (context : Context) →
      (Fin (arity context) → Fin d) → Fin d)
    (oracle : CostedClassLabelOracle
      Context contextEncoding d arity support label) :
    Program
      (PhysicalTypeSearchFullState Context d × Unit)
      (PhysicalTypeSearchFullState Context d)
      (ClientInput contextEncoding d)
      (Full contextEncoding d) :=
  (physicalTypeSearchStepProgram
    contextEncoding d default operation
      arity support label oracle).comp
        (projectFirst
          (Full contextEncoding d)
          unitBitEncoding)

/-- The search client program performs one type-discovery transition. -/
@[simp] theorem physicalTypeSearchClientProgram_run
    {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (arity : Context → ℕ)
    (support : (context : Context) →
      (Fin (arity context) → Fin d) → Prop)
    (label : (context : Context) →
      (Fin (arity context) → Fin d) → Fin d)
    (oracle : CostedClassLabelOracle
      Context contextEncoding d arity support label)
    (state : PhysicalTypeSearchFullState
      Context d)
    (marker : Unit) :
    (physicalTypeSearchClientProgram
      contextEncoding d default operation
      arity support label oracle).run
        (state, marker) =
      (physicalTypeSearchStepProgram
        contextEncoding d default operation
        arity support label oracle).run
          state := rfl

/-- A fully costed list fold with a physically supplied unary state
cap and physical unit markers for every transition. -/
noncomputable def physicalTypeCappedSearchProgram
    {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (arity : Context → ℕ)
    (support : (context : Context) →
      (Fin (arity context) → Fin d) → Prop)
    (label : (context : Context) →
      (Fin (arity context) → Fin d) → Fin d)
    (oracle : CostedClassLabelOracle
      Context contextEncoding d arity support label)
    (reset : PhysicalTypeSearchFullState
      Context d) :
    Program
      ((ℕ × PhysicalTypeSearchFullState
          Context d) × List Unit)
      (ℕ × PhysicalTypeSearchFullState
        Context d)
      (Input_caiChenPhysicalTypeCappedSearch contextEncoding d)
      (CapState contextEncoding d) :=
  cappedThreadFold (Full contextEncoding d)
    unitBitEncoding
    (physicalTypeSearchClientProgram
      contextEncoding d default operation
        arity support label oracle)
    reset

/-- If every ordinary prefix state fits the source-supplied unary
cap, the capped machine executes the exact ordinary type-search
transition fold. -/
theorem physicalTypeCappedSearchProgram_exact_of_prefixBound
    {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (arity : Context → ℕ)
    (support : (context : Context) →
      (Fin (arity context) → Fin d) → Prop)
    (label : (context : Context) →
      (Fin (arity context) → Fin d) → Fin d)
    (oracle : CostedClassLabelOracle
      Context contextEncoding d arity support label)
    (reset initial : PhysicalTypeSearchFullState
      Context d)
    (cap : ℕ) (markers : List Unit)
    (hprefix : ∀ consumed remaining,
      markers = consumed ++ remaining →
      (Full contextEncoding d).size
        (stateAfter
          (physicalTypeSearchClientProgram
            contextEncoding d default operation
            arity support label oracle).run
          initial consumed) ≤ cap) :
    (physicalTypeCappedSearchProgram
      contextEncoding d default operation
      arity support label oracle reset).run
        ((cap, initial), markers) =
      (cap,
        foldWords
          (physicalTypeSearchClientProgram
            contextEncoding d default operation
            arity support label oracle).run
          (initial, markers)) :=
  cappedThreadFold_run_of_prefixBound
    (Full contextEncoding d)
      unitBitEncoding
      (physicalTypeSearchClientProgram
        contextEncoding d default operation
        arity support label oracle)
      reset initial cap markers hprefix

end SymPlGH.Problem.CaiChen
