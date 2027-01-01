module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuThreeContractionPreparation

/-!
# The zero first-slice ternary base case

If every entry with the first Boolean port zero vanishes, any
nonzero-weight first-port contraction is a nonzero scalar multiple
of the surviving first-one slice. Product type of that contraction
therefore forces product type of the whole table. This is the
zero-first-slice case in Cai–Fu Lemma 7.3.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open scoped Classical

/-- A zero first slice and one product-type normalized contraction
at a nonzero weight make the original ordered table product type.
The statement holds at every remaining arity, including zero. -/
theorem caiFuZeroFirstSlice_productType
    (P : Presentation 2)
    {n : ℕ}
    (table : (Fin (n + 1) → Fin 2) → P.K)
    (weight : P.K) (hweight : weight ≠ 0)
    (hzero : ∀ suffix : Fin n → Fin 2,
      table (Fin.cons 0 suffix) = 0)
    (hcontract : FixedLanguageProductType P
      (caiFuOneTableLanguage
        (caiFuFirstUnaryContraction table weight))) :
    FixedLanguageProductType P
      (caiFuOneTableLanguage table) := by
  let original : Fin 2 → (Fin n → Fin 2) → P.K :=
    fun state suffix => table (Fin.cons state suffix)
  let first := caiFuFirstUnaryContraction table weight
  let second := caiFuFirstUnaryContraction table 0
  have hfirst : ∀ suffix,
      first suffix = original 0 suffix +
        weight * original 1 suffix := fun _ => rfl
  have hsecond : ∀ suffix,
      second suffix = original 0 suffix +
        (0 : P.K) * original 1 suffix := fun _ => rfl
  have hdependent : ∀ suffix,
      second suffix = (0 : P.K) * first suffix := by
    intro suffix
    simp [second, caiFuFirstUnaryContraction,
      hzero suffix]
  have hcontract' : FixedLanguageProductType P
      (caiFuOneTableLanguage
        (caiFuReindexedTable
          (Equiv.refl (Fin n)) first)) := by
    have htable : caiFuReindexedTable
        (Equiv.refl (Fin n)) first = first := by
      funext bits
      simp [caiFuReindexedTable]
    rw [htable]
    exact hcontract
  have hfull := caiFuDependentContractions_fullProductType
    P original first second weight 0 0 hweight
    hfirst hsecond hdependent
    (Equiv.refl (Fin n)) (finSuccEquiv n)
    hcontract'
  have hordered :
      (fun bits : Fin (n + 1) → Fin 2 =>
        original (bits 0) (fun port => bits port.succ)) =
      table := by
    funext bits
    change table (Fin.cons (bits 0) (Fin.tail bits)) =
      table bits
    rw [Fin.cons_self_tail]
  simpa only [caiFuFinSucc_sourceTable, hordered]
    using hfull

end SymPlGH.Bridge
