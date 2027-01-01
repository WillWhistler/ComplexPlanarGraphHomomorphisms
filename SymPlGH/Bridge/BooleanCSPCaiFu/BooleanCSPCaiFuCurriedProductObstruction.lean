module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuIncompatibleTypeReindex

/-!
# Incompatible contractions of a curried original signature

The first port of Cai–Fu Theorem 3.5 is represented by `none`, with
all remaining physical ports represented by `some`. Deleting `none`
gives a subtype of `Option Port`, canonically equivalent to `Port`.
The compatible-type reindexing theorem turns this into the exact
nonproduct obstruction used in the incompatible branch.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical

/-- The ports remaining after deleting the distinguished `none`
port of `Option Port` are canonically the original tail ports. -/
def caiFuOptionRemainingEquiv (Port : Type) :
    {port : Option Port // port ≠ none} ≃ Port where
  toFun := fun port => match port with
    | ⟨none, h⟩ => False.elim (h rfl)
    | ⟨some value, _⟩ => value
  invFun := fun port => ⟨some port, by simp⟩
  left_inv := by
    rintro ⟨port, hport⟩
    cases port with
    | none => exact False.elim (hport rfl)
    | some value => rfl
  right_inv := by
    intro port
    rfl

/-- The inverse of the remaining-option equivalence sends a port to `some port`. -/
@[simp] theorem caiFuOptionRemainingEquiv_symm
    {Port : Type} (port : Port) :
    (caiFuOptionRemainingEquiv Port).symm port =
      ⟨some port, by simp⟩ := rfl

/-- The normalized contraction of the distinguished option port is
the expected curried linear combination, with no permutation or
scalar correction. -/
theorem cai_fu_curried_delete_none
    {K Port : Type} [Field K]
    (original : Fin 2 → (Port → Fin 2) → K)
    (weight : K)
    (remaining : {port : Option Port // port ≠ none} →
      Fin 2) :
    caiFuDeletePortUnary
        (fun bits : Option Port → Fin 2 =>
          original (bits none)
            (fun port => bits (some port)))
        none weight remaining =
      original 0
          (fun port => remaining ⟨some port, by simp⟩) +
        weight * original 1
          (fun port => remaining ⟨some port, by simp⟩) := by
  simp [caiFuDeletePortUnary, Fin.sum_univ_two,
    caiFuFillRemovedPort]

/-- If a normalized unary contraction is nonzero, the original
table is nonzero. -/
theorem caiFuDeletePortUnary_nonzero_original
    {K Port : Type} [Field K]
    (table : (Port → Fin 2) → K)
    (removed : Port) (weight : K)
    (hcontract : ∃ bits,
      caiFuDeletePortUnary table removed weight bits ≠ 0) :
    ∃ bits, table bits ≠ 0 := by
  by_contra hzero
  push Not at hzero
  obtain ⟨bits, hbits⟩ := hcontract
  have hvalue : caiFuDeletePortUnary table removed
      weight bits = 0 := by
    simp [caiFuDeletePortUnary, hzero]
  exact hbits hvalue

/-- The first curried contraction, after the canonical retained-port
equivalence, is exactly its named tail table. -/
theorem caiFuCurriedDeleteNone_eq_reindexed
    {K Port : Type} [Field K]
    (original : Fin 2 → (Port → Fin 2) → K)
    (tail : (Port → Fin 2) → K)
    (weight : K)
    (htail : ∀ bits,
      tail bits = original 0 bits +
        weight * original 1 bits) :
    caiFuDeletePortUnary
        (fun bits : Option Port → Fin 2 =>
          original (bits none)
            (fun port => bits (some port)))
        none weight =
      (fun bits : {port : Option Port // port ≠ none} →
          Fin 2 =>
        tail (fun port => bits
          ((caiFuOptionRemainingEquiv Port).symm port))) := by
  funext bits
  rw [cai_fu_curried_delete_none original weight bits]
  simpa using (htail
    (fun port => bits ⟨some port, by simp⟩)).symm

end SymPlGH.Bridge
