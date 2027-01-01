module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuPrimitivePresentationProductType

/-!
# Nonzero scalar invariance of one-table Cai–Fu product type

At any Boolean arity, multiplying every value of a fixed ordered
table by one nonzero scalar preserves and reflects the official
fixed-language product-type predicate.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open scoped Classical

/-- An arbitrary-arity one-table language is product type exactly
when any nonzero scalar multiple of its table is product type. -/
theorem caiFuOneTableProductType_scale_iff
    (P : Presentation 2)
    {n : ℕ}
    (table : (Fin n → Fin 2) → P.K)
    (scale : P.K) (hscale : scale ≠ 0) :
    FixedLanguageProductType P
        (caiFuOneTableLanguage
          (fun bits => scale * table bits)) ↔
      FixedLanguageProductType P
        (caiFuOneTableLanguage table) := by
  constructor
  · intro hscaled
    have hinverse := caiFuOneTableProductType_const_mul
      P scale⁻¹ (fun bits => scale * table bits) hscaled
    have htable :
        (fun bits => scale⁻¹ * (scale * table bits)) =
          table := by
      funext bits
      simp [hscale]
    simpa only [htable] using hinverse
  · intro hproduct
    exact caiFuOneTableProductType_const_mul
      P scale table hproduct

end SymPlGH.Bridge
