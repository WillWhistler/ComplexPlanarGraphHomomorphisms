module

public import SymPlGH.Problem.Two.TwoSorted
public import SymPlGH.Statement.PlanarCountingEncodingProperties

/-!
# Encodings of two-sorted planar GH graphs

The two shore counts are encoded in unary. Consequently the public graph
word pays for every vertex, including isolates, and every edge occurrence.
-/

@[expose] public section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement

private theorem comma_not_mem_unary (n : ℕ) :
    Computability.Γ'.comma ∉ encodeUnaryNat n := by
  simp [encodeUnaryNat]

private theorem innerCode_injective :
    Function.Injective
      (encodePair encodeUnaryNat
        (encodeList (encodePair encodeNat encodeNat))) :=
  SymPlGH.Statement.encodePair_injective_of_noComma
    encodeUnaryNat (encodeList (encodePair encodeNat encodeNat))
    PlanarCounting.Statement.encodeUnaryNat_injective
    PlanarCounting.Statement.edgeCodeList_injective
    comma_not_mem_unary

/-- The encoding of two-sorted graph codes is injective. -/
theorem encodeGraphCode_injective : Function.Injective encodeGraphCode := by
  intro a b hab
  have hpair :
      (a.leftVertices, (a.rightVertices, a.edges)) =
        (b.leftVertices, (b.rightVertices, b.edges)) :=
    SymPlGH.Statement.encodePair_injective_of_noComma
      encodeUnaryNat
      (encodePair encodeUnaryNat
        (encodeList (encodePair encodeNat encodeNat)))
      PlanarCounting.Statement.encodeUnaryNat_injective
      innerCode_injective comma_not_mem_unary hab
  cases a
  cases b
  cases hpair
  rfl

/-- The encoding of two-sorted plane inputs is injective. -/
theorem encodePlaneInput_injective : Function.Injective encodePlaneInput := by
  intro a b hab
  apply Subtype.ext
  exact encodeGraphCode_injective hab

end SymPlGH.TwoSorted
