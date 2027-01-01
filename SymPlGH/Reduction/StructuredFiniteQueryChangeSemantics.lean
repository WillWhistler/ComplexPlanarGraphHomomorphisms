module

public import SymPlGH.Reduction.StructuredFiniteQuery

/-! Exact semantic equality changes the displayed source or oracle value of a
costed reduction without changing its queries, recovery, or bit programs. -/

@[expose] public section

namespace SymPlGH.Reduction.Exact
namespace StructuredFiniteQuery

variable {Source Target SourceValue TargetValue : Type}
variable {sourceEncoding : SymPlGH.BitEncoding Source}
variable {targetEncoding : SymPlGH.BitEncoding Target}
variable {sourceValueEncoding : SymPlGH.BitEncoding SourceValue}
variable {targetValueEncoding : SymPlGH.BitEncoding TargetValue}
variable {source source' : Source → SourceValue}
variable {target target' : Target → TargetValue}

/-- Transport a structured reduction along literal equality of its value
functions. The concrete programs and their costs are inherited unchanged. -/
def changeSemantics
    (reduction : StructuredFiniteQuery sourceEncoding targetEncoding
      sourceValueEncoding targetValueEncoding source target)
    (hsource : source = source') (htarget : target = target') :
    StructuredFiniteQuery sourceEncoding targetEncoding
      sourceValueEncoding targetValueEncoding source' target' := by
  cases hsource
  cases htarget
  exact reduction

end StructuredFiniteQuery
end SymPlGH.Reduction.Exact
