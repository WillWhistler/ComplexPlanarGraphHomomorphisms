module

public import SymPlGH.Problem.NativeSeam.NativeSeamFactorChildren
public import SymPlGH.Problem.NativeSeam.NativeSeamRetainedFactors

/-!
# The unchanged physical socket names of an opened factor
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.TwoSorted.NativeSeamPlacement

open Set SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Classical

variable {q a b c d : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {Site Wire : Type} {Port : Site → Type}
  {A : NativeSeamPlacement R Port Wire} {site : Site}

abbrev NativeMeasuredFactorEnds.selection (site : Site) : Finset Site := {site}
open NativeMeasuredFactorEnds

namespace RetainedFactors

variable {Site' Wire' : Type} {Port' : Site' → Type} {B : NativeSeamPlacement R Port' Wire'}
  {selected : Set Site} (read : RetainedFactors A B selected)

/-- The transported wire keeps its original endpoint direction. -/
def endName (p : Wire × Bool) : Wire' × Bool := (read.wire p.1,p.2)

/-- Each retained tile keeps the same incident directed end at
every printed rank. -/
def ReadsEnds : Prop :=
  ∀ (s : {s : Site // s ∉ selected}) {n : ℕ} {word : Fin n → Bool}
    {G : ResidueBoundaryGadget R word} (f : A.MeasuredFactor s.val G) (i : Fin n),
      B.ends ⟨read.site s,(read.factor s f).order i⟩ = read.endName (A.ends ⟨s.val,f.order i⟩)

variable {Site'' Wire'' : Type} {Port'' : Site'' → Type} {C : NativeSeamPlacement R Port'' Wire''}
  {next : Set Site'} (later : RetainedFactors B C next)

end RetainedFactors

namespace RegionReplacement

variable {Y E : Type} {NewPort : Y → Type}
  (patch : RegionReplacement A (selection site : Set Site) NewPort E)
  (outside : ∀ p : Port site, A.seam site p ∉ A.internalWires (selection site : Set Site))
/-- A child port attached to the old cut socket has the original
directed wire name in the new placed graph. -/
theorem namedEnd_atOldPort (s : Y) (p : NewPort s) (old : Port site)
    (name : patch.ends ⟨s,p⟩ = .inl (A.portsOfSingletonCut site outside old)) :
    patch.placement.ends ⟨.inr s,p⟩ =
      (patch.retainedFactorsAtSingleton outside).endName (A.ends ⟨site,old⟩) := by
  refine (A.regionReplacementEnds_boundary (selection site : Set Site) NewPort patch.ends s p _ name).trans ?_
  let pin := A.portsOfSingletonCut site outside old
  have read := A.portsOfSingletonCut_read site outside old
  have wire : pin.val.1.val = (A.ends ⟨site,old⟩).1 := congrArg Prod.fst read
  have direction : pin.val.2 = (A.ends ⟨site,old⟩).2 := congrArg Prod.snd read
  refine Prod.ext ?_ direction
  exact congrArg Sum.inl (Subtype.ext wire)


end RegionReplacement

section Series

variable {v : Fin b → Bool} {w : Fin c → Bool} {word : Fin a → Bool}
  (first : ResidueBoundaryGadget R (operatorContour word v))
  (second : ResidueBoundaryGadget R (operatorContour v w))
  (patch : RegionReplacement A (selection site : Set Site) (RectangularSeriesPort a b c) (Fin b))
  (outside : ∀ p : Port site, A.seam site p ∉ A.internalWires (selection site : Set Site))
  (order : Fin (a+c) ≃ Port site)
  (atEnds : patch.ends = rectangularSeriesEnds (order.trans (A.portsOfSingletonCut site outside)))
include atEnds in
/-- The first serial child reads each original entering end. -/
theorem seriesFirst_namedEnd (child : patch.placement.MeasuredFactor (.inr false) first)
    (childOrder : child.order = Equiv.refl _) (i : Fin a) :
    patch.placement.ends ⟨.inr false,child.order (Fin.castAdd b i)⟩ =
      (patch.retainedFactorsAtSingleton outside).endName (A.ends ⟨site,order (Fin.castAdd c i)⟩) := by
  rw [childOrder]
  apply patch.namedEnd_atOldPort outside
  exact (congrArg (fun e => e ⟨false,Fin.castAdd b i⟩) atEnds).trans (rectangularSeriesEnds_firstOuter _ i)

include atEnds in
/-- The second serial child reads each original outgoing end. -/
theorem seriesSecond_namedEnd (child : patch.placement.MeasuredFactor (.inr true) second)
    (childOrder : child.order = MeasuredFactor.seriesTurnOrder b c) (i : Fin c) :
    patch.placement.ends ⟨.inr true,child.order (Fin.natAdd b i)⟩ =
      (patch.retainedFactorsAtSingleton outside).endName (A.ends ⟨site,order (Fin.natAdd a i)⟩) := by
  have atRank : child.order (Fin.natAdd b i) = Fin.castAdd b i.rev := by
    rw [childOrder]
    apply Fin.ext
    change (Fin.cast (Nat.add_comm b c) (Fin.natAdd b i).rev).val = _
    simp only [Fin.val_cast,Fin.val_rev,Fin.val_natAdd,Fin.val_castAdd]
    have fit := i.isLt
    omega
  rw [atRank]
  apply patch.namedEnd_atOldPort outside
  rw [atEnds,rectangularSeriesEnds_secondOuter,Fin.rev_rev]
  rfl


end Series

section Parallel

variable {u₁ : Fin a → Bool} {v₁ : Fin b → Bool} {u₂ : Fin c → Bool} {v₂ : Fin d → Bool}
  (first : ResidueBoundaryGadget R (operatorContour u₁ v₁))
  (second : ResidueBoundaryGadget R (operatorContour u₂ v₂))
  (patch : RegionReplacement A (selection site : Set Site) (RectangularSeriesPort (a+b) 0 (d+c)) (Fin 0))
  (outside : ∀ p : Port site, A.seam site p ∉ A.internalWires (selection site : Set Site))
  (order : Fin ((a+c)+(b+d)) ≃ Port site)
  (atEnds : patch.ends = rectangularSeriesEnds
    ((parallelSeamPortOrder.symm.trans order).trans (A.portsOfSingletonCut site outside)))

end Parallel

section ParallelOutlets

open SymPlGH.TwoSorted.NativeRailPiece SymPlGH.Record.CheckerboardSiteCoupon

variable {u₁ : Fin a → Bool} {v₁ : Fin b → Bool} {u₂ : Fin c → Bool} {v₂ : Fin d → Bool}
  {p₁ : Fin a → R.PortCurrent} {p₂ : Fin c → R.PortCurrent}
  {q₁ : Fin b → R.PortCurrent} {q₂ : Fin d → R.PortCurrent}
  (G : MarkedRectangularOperator R u₁ v₁ p₁ q₁) (T : MarkedRectangularOperator R u₂ v₂ p₂ q₂)

variable (F : A.MeasuredFactor site (G.parallel T).gadget)
  (patch : RegionReplacement A (selection site : Set Site) (RectangularSeriesPort (a+b) 0 (d+c)) (Fin 0))
  (atEnds : patch.ends = rectangularSeriesEnds
    ((parallelSeamPortOrder.symm.trans F.order).trans (A.portsOfSingletonCut site F.outside)))

end ParallelOutlets

end SymPlGH.TwoSorted.NativeSeamPlacement
