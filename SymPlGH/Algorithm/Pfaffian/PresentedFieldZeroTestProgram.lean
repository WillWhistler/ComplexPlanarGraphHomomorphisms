module

public import SymPlGH.Statement.FieldArithmeticProgram
public import SymPlGH.Complexity.Structured.FramedListFirstIndex
public import SymPlGH.Complexity.Structured.FramedListSingleton
public import SymPlGH.Complexity.Structured.Natural

/-!
# Exact zero test for a fixed presented field

The generic framed-list first-occurrence machine compares encoded words
literally. A singleton search for zero therefore gives a standard TM2
zero test for any injectively encoded field presentation.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

noncomputable section

@[instance_reducible] def presentationBEq
    {d : ℕ} (P : Presentation d) : BEq P.K :=
  ⟨fun first second =>
    decide (P.bitEncoding.encode first =
      P.bitEncoding.encode second)⟩

theorem presentation_lawful_b_eq
    {d : ℕ} (P : Presentation d) :
    @LawfulBEq P.K (presentationBEq P) := by
  letI := presentationBEq P
  haveI : ReflBEq P.K := ⟨by
    intro a
    change decide (P.bitEncoding.encode a =
      P.bitEncoding.encode a) = true
    simp⟩
  constructor
  intro first second h
  exact P.bitEncoding.encode_injective
    (by
      change decide (P.bitEncoding.encode first =
        P.bitEncoding.encode second) = true at h
      exact decide_eq_true_eq.mp h)

def presentedFieldIsZero
    {d : ℕ} (P : Presentation d) (value : P.K) : Bool :=
  decide (P.bitEncoding.encode value =
    P.bitEncoding.encode 0)

/-- One standard TM2 decides exact equality with zero in a fixed
number field. -/
noncomputable def presentedFieldIsZeroProgram
    {d : ℕ} (P : Presentation d) :
    Program P.K Bool P.bitEncoding boolBitEncoding := by
  letI : BEq P.K := presentationBEq P
  letI : LawfulBEq P.K := presentation_lawful_b_eq P
  let zero : Program P.K P.K
      P.bitEncoding P.bitEncoding :=
    constant P.bitEncoding P.bitEncoding 0
  let single : Program P.K (List P.K)
      P.bitEncoding (listBitEncoding P.bitEncoding) :=
    singletonFramedList P.bitEncoding
  let index : Program P.K ℕ
      P.bitEncoding natBitEncoding :=
    (firstIndexFramedList P.bitEncoding).comp
      (zero.fanout single)
  let zeroIndex : Program P.K ℕ
      P.bitEncoding natBitEncoding :=
    constant P.bitEncoding natBitEncoding 0
  exact (equal.comp (index.fanout zeroIndex)).transport
    (presentedFieldIsZero P)
    (by
      intro value
      change decide (List.idxOf 0 [value] = 0) =
        decide (P.bitEncoding.encode value =
          P.bitEncoding.encode 0)
      by_cases h : value = 0
      · subst value
        simp
      · have henc : P.bitEncoding.encode value ≠
            P.bitEncoding.encode 0 := by
          intro heq
          exact h (P.bitEncoding.encode_injective heq)
        rw [List.idxOf_cons_ne [] h]
        change decide (1 = 0) =
          decide (P.bitEncoding.encode value =
            P.bitEncoding.encode 0)
        simp only [henc, decide_false]
        norm_num)

/-- The zero-test program decides whether an element of the presented field is zero. -/
@[simp] theorem presentedFieldIsZeroProgram_run
    {d : ℕ} (P : Presentation d)
    (value : P.K) :
    (presentedFieldIsZeroProgram P).run value =
      presentedFieldIsZero P value := rfl

/-- The zero test program on a presented field returns `true` exactly at zero. -/
theorem presentedFieldIsZeroProgram_run_iff
    {d : ℕ} (P : Presentation d)
    (value : P.K) :
    (presentedFieldIsZeroProgram P).run value = true ↔
      value = 0 := by
  rw [presentedFieldIsZeroProgram_run]
  change decide (P.bitEncoding.encode value =
    P.bitEncoding.encode 0) = true ↔ value = 0
  rw [decide_eq_true_eq]
  exact P.bitEncoding.encode_injective.eq_iff

end
end SymPlGH.Algorithm.Pfaffian
