module

public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalMissUpdateProgram
public import SymPlGH.Complexity.Structured.FramedListSingleton

/-!
# Source-paid terminal singleton type row

At a complete prefix of length n there is only one full tuple. Its
row-class type is the singleton containing that tuple's class label.
The supplied uniform label program, bounded numeric-label checker,
and singleton framer produce the physical row with explicit TM2 cost.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity

abbrev Row_caiChenTerminalTypeRowProgram (d : ℕ) :=
  listBitEncoding (finBitEncoding d)

/-- Query a supplied complete physical tuple and print its one-class
terminal type row. Unsupported or malformed rows are totalized by the
explicit default finite label. -/
noncomputable def terminalTypeRowProgram
    {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) (default : Fin d)
    (arity : Context → ℕ)
    (support : (context : Context) →
      (Fin (arity context) → Fin d) → Prop)
    (label : (context : Context) →
      (Fin (arity context) → Fin d) → Fin d)
    (oracle : CostedClassLabelOracle
      Context contextEncoding d arity support label) :
    Program (Context × List (Fin d))
      (List (Fin d))
      (prodBitEncoding contextEncoding (Row_caiChenTerminalTypeRowProgram d))
      (Row_caiChenTerminalTypeRowProgram d) :=
  (singletonFramedList (finBitEncoding d)).comp
    ((optionGetD (finBitEncoding d) default).comp
      ((boundedLabelProgram d).comp
        oracle.program))

/-- The terminal type row program computes the terminal type row. -/
@[simp] theorem terminalTypeRowProgram_run
    {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) (default : Fin d)
    (arity : Context → ℕ)
    (support : (context : Context) →
      (Fin (arity context) → Fin d) → Prop)
    (label : (context : Context) →
      (Fin (arity context) → Fin d) → Fin d)
    (oracle : CostedClassLabelOracle
      Context contextEncoding d arity support label)
    (context : Context) (row : List (Fin d)) :
    (terminalTypeRowProgram contextEncoding d
      default arity support label oracle).run
        (context, row) =
      [((boundedLabelProgram d).run
        (oracle.program.run
          (context, row))).getD default] := by
  simp [terminalTypeRowProgram]

/-- The supplied label program prints exactly the semantic class for
a supported complete tuple. -/
theorem terminalTypeRowProgram_supported
    {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) (default : Fin d)
    (arity : Context → ℕ)
    (support : (context : Context) →
      (Fin (arity context) → Fin d) → Prop)
    (label : (context : Context) →
      (Fin (arity context) → Fin d) → Fin d)
    (oracle : CostedClassLabelOracle
      Context contextEncoding d arity support label)
    (context : Context)
    (tuple : Fin (arity context) → Fin d)
    (hsupport : support context tuple) :
    (terminalTypeRowProgram contextEncoding d
      default arity support label oracle).run
        (context, List.ofFn tuple) =
      [label context tuple] := by
  rw [terminalTypeRowProgram_run,
    oracle.correct context tuple hsupport,
    boundedLabelProgram_of_fin]
  rfl

/-- A supported complete physical prefix has exactly one possible
class label. -/
theorem prefixType_full_eq_singleton
    {d n : ℕ}
    (support : (Fin n → Fin d) → Prop)
    (label : (Fin n → Fin d) → Fin d)
    (tuple : Fin n → Fin d)
    (hsupport : support tuple) :
    prefixType support label
      (List.ofFn tuple) =
        {label tuple} := by
  classical
  ext classId
  rw [mem_prefixType_iff]
  constructor
  · rintro ⟨other, _, hprefix,
      hclass⟩
    simp only [List.length_ofFn] at hprefix
    have hwhole : List.ofFn other =
        List.ofFn tuple := by
      have htake :
          (List.ofFn other).take n =
            List.ofFn other := by
        simpa only [List.length_ofFn] using
          (List.take_length
            (l := List.ofFn other))
      exact htake.symm.trans hprefix
    have heq : other = tuple :=
      List.ofFn_injective hwhole
    simp [← hclass, heq]
  · intro hclass
    have heq : classId = label tuple :=
      Finset.mem_singleton.mp hclass
    subst classId
    refine ⟨tuple, hsupport, ?_, rfl⟩
    simp

/-- At a supported full prefix, the physical terminal row represents
its exact semantic type and contains no duplicate class label. -/
theorem terminalTypeRowProgram_exact
    {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) (default : Fin d)
    (arity : Context → ℕ)
    (support : (context : Context) →
      (Fin (arity context) → Fin d) → Prop)
    (label : (context : Context) →
      (Fin (arity context) → Fin d) → Fin d)
    (oracle : CostedClassLabelOracle
      Context contextEncoding d arity support label)
    (context : Context)
    (tuple : Fin (arity context) → Fin d)
    (hsupport : support context tuple) :
    ((terminalTypeRowProgram contextEncoding d
      default arity support label oracle).run
        (context, List.ofFn tuple)).toFinset =
      prefixType (support context)
        (label context) (List.ofFn tuple) := by
  rw [terminalTypeRowProgram_supported
    contextEncoding d default arity support
      label oracle context tuple hsupport]
  simpa [List.toFinset_cons,
    List.toFinset_nil]
    using (prefixType_full_eq_singleton
      (support context) (label context)
        tuple hsupport).symm

end SymPlGH.Problem.CaiChen
