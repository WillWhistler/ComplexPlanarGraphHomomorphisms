module

public import SymPlGH.Paper.WireSystemRoute
public import SymPlGH.Paper.Section14RecordKitValues

/-!
# The kit of the wire system of Lemma 14.13

Section 14 fixes the wire system with base vectors of Lemma 14.13 at the matrix of the datum, and reads the closed
diagrams of Lemma 14.23 and the scalars of Lemma 14.38 in its kit. `Section14Record.IsWireSystemKit C K` says that the
kit `K` is that kit: there is an entrance of the route at the datum with a wire system (Lemma 14.13), and `K` is the
kit of the values of the record at that entrance (`recordKit`), at the tag period of `C`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH
open SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute

/-- **The kit of the wire system of Lemma 14.13** at a datum with a framed cyclic presentation `C`: an entrance `E` of
the route at the datum carries a wire system with base vectors (`RouteWireSystem`), and `K` is the kit of the values
of the record at `E` (`recordKit`), at the tag period of `C`. -/
def IsWireSystemKit {q : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀} {D : FramedProductData P₀ R₀}
    {period : ℕ} (C : FramedCyclicPresentation D period) (K : RecordKit) : Prop :=
  ∃ E : EvenRouteEntrance D C,
    letI := E.nonempty
    Nonempty (RouteWireSystem E.X) ∧ K = recordKit E.X C.tagPeriod

end SymPlGH.Paper.Section14Record
