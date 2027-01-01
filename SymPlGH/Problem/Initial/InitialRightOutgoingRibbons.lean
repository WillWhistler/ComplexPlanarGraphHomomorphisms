module

public import SymPlGH.Problem.Initial.InitialRightSiteCapNames
public import SymPlGH.Problem.Entrance.EntranceSourceLaneComparisonMate

/-!
# The original right site is a source on its actual old rails

Every incident original rail has its site end first, and the
other end at an original signed or trace coupon. The counted
right triples enumerate exactly those outgoing occurrences.
-/

@[expose] public section

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Record

open SymPlGH.TwoSorted NativeSourceOneRoster.EntranceCompletion
open PlanarHom MultiGraph Kasteleyn SymPlGH.Source
open scoped Classical

section NativeSkeleton

variable (input : TwoSorted.PlaneInput)
    (success : (numberedCheckerboardProgram.run
      (numericCheckerboardTables (publicBlockFaceMap input))).1 = true)
    (seed : PublicBlackDart input)

local notation "G" => checkerboardNativeRailSkeleton input success seed

/-- No wire of the rail skeleton ends at the original right site. -/
theorem checkerboardNativeRailSkeleton_dst_ne_site (e : CheckerboardNativeWire input success)
    (v : PublicExteriorSite input) : (G).dst e ≠ Sum.inl v := by
  intro visit
  have owner : ((G).dartPair (e,false)).1 = Sum.inl v := visit
  obtain ⟨p,read⟩ := (checkerboardNativeHostSocket input success seed (.inl v)).surjective ⟨(e,false),owner⟩
  have direction := congrArg (fun d => d.val.2) read
  change (!(checkerboardNativeSocketEnds input success seed ⟨.inl v,p⟩).2) = false at direction
  rw [checkerboardNativeSocketEnds_site] at direction
  exact Bool.false_ne_true direction.symm

theorem oldSite_outgoing (v : PublicExteriorSite input)
    (a : {d : Dart (CheckerboardNativeWire input success) // ((G).dartPair d).1 = Sum.inl v}) :
    a.val.2 = true := by
  obtain ⟨⟨e,b⟩,owner⟩ := a
  cases b
  · exact (checkerboardNativeRailSkeleton_dst_ne_site input success seed e v owner).elim
  · rfl

/-- The outgoing wire name is exactly its original directed
occurrence at the site, with the source direction fixed. -/
def checkerboardNativeSiteOutgoing (v : PublicExteriorSite input) :
    {d : Dart (CheckerboardNativeWire input success) // ((G).dartPair d).1 = Sum.inl v} ≃
      {e : CheckerboardNativeWire input success // (G).src e = Sum.inl v} where
  toFun a := ⟨a.val.1,by
    have hit := a.property
    have direction := oldSite_outgoing input success seed v a
    obtain ⟨⟨e,b⟩,own⟩ := a
    change b = true at direction
    subst b
    exact own⟩
  invFun a := ⟨(a.val,true),a.property⟩
  left_inv a := Subtype.ext (Prod.ext rfl (oldSite_outgoing input success seed v a).symm)
  right_inv _ := rfl

end NativeSkeleton

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} (D : FramedProductData P R)
  (x : FieldedNonzeroConnectedInput D.residuePalette)
  (v : Fin x.val.val.val.val.graph.val.rightVertices)

abbrev InitialRightOutgoingRibbons.graph := x.val.val.val.val.graph
open InitialRightOutgoingRibbons
abbrev InitialRightOutgoingRibbons.ready := ((fieldedNonzeroConnectedSeedProgram D.residuePalette).run x).val
abbrev InitialRightOutgoingRibbons.skeleton := checkerboardNativeRailSkeleton (graph D x) (ready D x).success (ready D x).seed
local notation "site" => (Sum.inl (Sum.inr v))
local notation "m" => initialRightSiteArmCount D x v

/-- Original numbered triples enumerate the outgoing wires of
the selected clock-zero right site, with repeated owners kept. -/
def initialRightSiteOutgoingOrder :
    Fin m × Fin 3 ≃ {e : CheckerboardNativeWire (graph D x) (ready D x).success //
      (skeleton D x).src e = site} :=
  (initialRightSiteCoarseCaps D x v).trans (((skeleton D x).subdivideOriginalDartEquiv site).trans
    (checkerboardNativeSiteOutgoing (graph D x) (ready D x).success (ready D x).seed (.inr v)))

/-- The coarse cap of the initial right site at `p` is the `false` half of the outgoing order at
    `p`. -/
theorem initialRightSiteOutgoingOrder_half (p : Fin m × Fin 3) :
    (initialRightSiteCoarseCaps D x v p).val.1 = ((initialRightSiteOutgoingOrder D x v p).val,false) :=
  original_source_half_label (G := skeleton D x) (Sum.inl (Sum.inr v)) (initialRightSiteCoarseCaps D x v p)
    (initialRightSiteCoarseCaps_direction D x v p)

end SymPlGH.Record
