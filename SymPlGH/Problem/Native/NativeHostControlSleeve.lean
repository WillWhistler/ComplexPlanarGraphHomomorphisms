module

public import SymPlGH.Problem.NativeCheckerboard.NativeCheckerboardLeaf
public import SymPlGH.Problem.Marked.MarkedOpenSiteArc
public import SymPlGH.Problem.Marked.MarkedOppositeCut
public import SymPlGH.Problem.NativeMeasured.NativeMeasuredFactorEnds

/-!
# Split a physical COPY control sleeve from its marked host leaf
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open PlanarHom Matrix
open scoped Classical BigOperators

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {side target : Bool} {p q : R.PortCurrent}

local notation "one[" s "]" => (fun _ : Fin 1 => s)
local notation "Out" => (Fin.append one[target] one[target])
local notation "Charges" => (Fin.append one[q] one[-q])
local notation "Colour" => (Fin l ⊕ Fin r)

variable (unit : MarkedRectangularOperator R one[side] one[side] 0 0)
  (primal : MarkedRectangularOperator R one[side] one[target] one[p] one[q])
  (dual : MarkedRectangularOperator R one[side] one[target] one[-p] one[-q])

/-- The original neutral wire kept with its physical root-to-leaf
input on the boundary of the same paid leaf. -/
def nativeHostControlSleeve : MarkedRectangularOperator R one[side] one[side] 0 0 :=
  unit.oppositeCut.castWordsAndCurrents rfl rfl neg_zero neg_zero

theorem nativeHostControlSleeve_table (x y : Fin 1 → Colour) :
    unit.nativeHostControlSleeve.table y x = unit.table x y := by
  rw [nativeHostControlSleeve,table_castWordsAndCurrents,table_oppositeCut]

def signedHostPair : MarkedRectangularOperator R (fun _ : Fin 2 => side) Out
    (Fin.append one[p] one[-p]) Charges :=
  (primal.parallel dual).castWordsAndCurrents (by funext i; fin_cases i <;> rfl) rfl rfl rfl

theorem hostBodyWord : Fin.append Out one[side] ∘
    (finAddFlip : Fin (2+1) ≃ Fin (1+2)).symm = operatorContour one[side] Out := by
  funext i
  fin_cases i <;> rfl

/-- The two literal primal and dual arms identify their exposed
input at the original shared COPY colour. -/
def nativeHostControlBody : MarkedRectangularOperator R one[side] Out 0 Charges where
  gadget := hostBodyWord ▸ (signedHostPair primal dual).gatherInputs.rotateMarkedBoundary
  entry i := by
    rw [ResidueBoundaryGadget.castMarkedWord_current,ResidueBoundaryGadget.rotateMarkedBoundary_current]
    simp only [Pi.zero_apply,add_zero]
    have rank : (finAddFlip : Fin (2+1) ≃ Fin (1+2)).symm (Fin.castAdd 2 i.rev) = Fin.last 2 := by
      rw [Fin.eq_zero i]
      rfl
    rw [rank]
    have centred := (signedHostPair primal dual).gatherInputs_siteCurrent
    have zero : (∑ j : Fin 2, Fin.append one[p] one[-p] j) = 0 := by
      rw [Fin.sum_univ_two]
      exact add_neg_cancel p
    rwa [zero,add_zero] at centred
  exit i := by
    rw [ResidueBoundaryGadget.castMarkedWord_current,ResidueBoundaryGadget.rotateMarkedBoundary_current]
    have rank : (finAddFlip : Fin (2+1) ≃ Fin (1+2)).symm (Fin.natAdd 1 i) = Fin.castAdd 1 i :=
      (finAddFlip.symm_apply_eq).2 (finAddFlip_apply_castAdd i 1).symm
    rw [rank,gatherInputs_exitCurrent]
    exact (signedHostPair primal dual).exit i

private theorem nativeHostControlBody_table (y : Fin 2 → Colour) (z : Colour) :
    (nativeHostControlBody primal dual).table y one[z] = (primal.parallel dual).table y (fun _ : Fin 2 => z) := by
  change (hostBodyWord ▸ (signedHostPair primal dual).gatherInputs.rotateMarkedBoundary :
      ResidueBoundaryGadget R (operatorContour one[side] Out)).tensor (operatorContour one[z] y) = _
  rw [ResidueBoundaryGadget.castMarkedWord_tensor,ResidueBoundaryGadget.rotateMarkedBoundary_tensor]
  have pins : (operatorContour one[z] y) ∘ (finAddFlip : Fin (2+1) ≃ Fin (1+2)) = Fin.append y one[z] := by
    funext i
    fin_cases i <;> rfl
  rw [pins,gatherInputs_tensor,signedHostPair,table_castWordsAndCurrents]

/-- Splitting the paid original sleeve from the two output arms
has exactly the old field tensor on every pin assignment. -/
theorem nativeCheckerboardLeaf_splitControlSleeve :
    (nativeCheckerboardLeaf unit primal dual).table =
      (unit.nativeHostControlSleeve.series (nativeHostControlBody primal dual)).table := by
  ext y x
  rw [table_series,Matrix.mul_apply]
  let parameter := (Equiv.funUnique (Fin 1) Colour).symm
  rw [← parameter.sum_comp]
  have original : (nativeCheckerboardLeaf unit primal dual).table y x =
      ∑ c : Colour, unit.table x one[c] * (primal.parallel dual).table y (fun _ => c) := by
    let fan := unit.parallel (primal.parallel dual)
    have inShore (i : Fin 3) : (Fin.append one[side] (Fin.append one[side] one[side])) i = side := by
      fin_cases i <;> rfl
    have neutral : R.CurrentNeutral side (∑ i : Fin 3,
        (Fin.append (0 : Fin 1 → R.PortCurrent) (Fin.append one[p] one[-p])) i) := by
      have currents : Fin.append (0 : Fin 1 → R.PortCurrent) (Fin.append one[p] one[-p]) = ![0,p,-p] := by
        funext i
        fin_cases i <;> rfl
      rw [currents,Fin.sum_univ_three]
      cases side <;> simp [ResiduePalette.CurrentNeutral]
    change (fan.copyInputs side inShore neutral).tensor (operatorContour x y) = _
    have pins : operatorContour x y = Fin.append x y := by
      have one : x ∘ Fin.rev = x := by
        funext i
        exact congrArg x ((Fin.eq_zero i.rev).trans (Fin.eq_zero i).symm)
      rw [operatorContour,one]
    rw [pins,fan.copyInputs_tensor side inShore neutral]
    change (∑ c : Colour, (unit.parallel (primal.parallel dual)).table (Fin.append x y) (fun _ => c)) = _
    apply Finset.sum_congr rfl
    intro c _
    have same : (fun _ : Fin 3 => c) = Fin.append one[c] (fun _ : Fin 2 => c) := by
      funext i
      fin_cases i <;> rfl
    rw [same,table_parallel]
  rw [original]
  apply Finset.sum_congr rfl
  intro c _
  change unit.table x one[c] * (primal.parallel dual).table y (fun _ => c) =
    (nativeHostControlBody primal dual).table y one[c] * unit.nativeHostControlSleeve.table one[c] x
  rw [nativeHostControlSleeve_table,nativeHostControlBody_table,mul_comm]

end SymPlGH.TwoSorted.MarkedRectangularOperator

namespace SymPlGH.TwoSorted.NativeSeamPlacement

open PlanarHom MultiGraph Set SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Classical

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {side target : Bool} {p charge : R.PortCurrent}
  {Site Wire : Type} [Fintype Site] [Fintype Wire] {Port : Site → Type}
  {A : NativeSeamPlacement R Port Wire} {site : Site}

local notation "one[" s "]" => (fun _ : Fin 1 => s)

section HostControlSplit

variable (unit : MarkedRectangularOperator R one[side] one[side] 0 0)
  (primal : MarkedRectangularOperator R one[side] one[target] one[p] one[charge])
  (dual : MarkedRectangularOperator R one[side] one[target] one[-p] one[-charge])
  (F : A.MeasuredFactor site (nativeCheckerboardLeaf unit primal dual).gadget)

/-- The paid split keeps the original incoming and outgoing names.
The two new inner ports share one directed connector. -/
structure MeasuredFactor.HostControlSplit where
  patch : RegionReplacement A (({site} : Finset Site) : Set Site) (RectangularSeriesPort 1 1 2) (Fin 1)
  sleeve : patch.placement.MeasuredFactor (.inr false) unit.nativeHostControlSleeve.gadget
  body : patch.placement.MeasuredFactor (.inr true) (nativeHostControlBody primal dual).gadget
  value : patch.placement.tensorContraction = A.tensorContraction
  inward : patch.placement.ends ⟨.inr false,sleeve.order (Fin.castAdd 1 (0 : Fin 1))⟩ =
    (patch.retainedFactorsAtSingleton F.outside).endName (A.ends ⟨site,F.order (Fin.castAdd 2 (0 : Fin 1))⟩)
  sleeveJoin : patch.placement.ends ⟨.inr false,sleeve.order (Fin.natAdd 1 (0 : Fin 1))⟩ = (.inr 0,false)
  bodyJoin : patch.placement.ends ⟨.inr true,body.order (Fin.castAdd 2 (0 : Fin 1))⟩ = (.inr 0,true)
  outward : ∀ j : Fin 2, patch.placement.ends ⟨.inr true,body.order (Fin.natAdd 1 j)⟩ =
    (patch.retainedFactorsAtSingleton F.outside).endName (A.ends ⟨site,F.order (Fin.natAdd 1 j)⟩)

end HostControlSplit

set_option maxRecDepth 3000 in
/-- Expose the literal paid neutral sleeve on any placed checkerboard
host leaf. The sleeve meets the same incoming cut end. Its far end
is the new exact connector to the gathered host arms, which keep
their two existing directed outputs. -/
theorem MeasuredFactor.exists_splitNativeHostControlSleeve
    (unit : MarkedRectangularOperator R one[side] one[side] 0 0)
    (primal : MarkedRectangularOperator R one[side] one[target] one[p] one[charge])
    (dual : MarkedRectangularOperator R one[side] one[target] one[-p] one[-charge])
    (F : A.MeasuredFactor site (nativeCheckerboardLeaf unit primal dual).gadget) :
    Nonempty (MeasuredFactor.HostControlSplit unit primal dual F) := by
  let front := unit.nativeHostControlSleeve
  let back := nativeHostControlBody primal dual
  have paid (pins : Port site → Fin q ⊕ Fin q) : (A.pieces site).socketTensor pins =
      (front.series back).gadget.tensor (pins ∘ F.order) := by
    rw [F.tensor]
    let x := (pins ∘ F.order) ∘ Fin.castAdd 2
    let y := (pins ∘ F.order) ∘ Fin.natAdd 1
    have combined : operatorContour x y = pins ∘ F.order := by
      funext i
      fin_cases i <;> rfl
    rw [← combined]
    exact congrFun (congrFun (nativeCheckerboardLeaf_splitControlSleeve unit primal dual) y) x
  obtain ⟨patch,atEnds,_,value,⟨sleeve,sleeveOrder⟩,⟨body,bodyOrder⟩⟩ :=
    exists_refineSeriesWithPortOrder (A := A) (site := site) front back F.outside F.order F.typed paid
      F.room F.base F.time F.live F.sorted F.fits F.point
  refine ⟨⟨patch,sleeve,body,value,?_,?_,?_,fun j => ?_⟩⟩
  · exact seriesFirst_namedEnd _ patch F.outside F.order atEnds sleeve sleeveOrder 0
  · rw [sleeveOrder,Equiv.refl_apply]
    exact A.regionReplacementEnds_inserted _ _ patch.ends false _ (0,false)
      ((congrArg (fun e => e ⟨false,Fin.natAdd 1 (0 : Fin 1)⟩) atEnds).trans (rectangularSeriesEnds_firstInner _ _))
  · have first : body.order (Fin.castAdd 2 (0 : Fin 1)) = Fin.natAdd 2 (0 : Fin 1) := by
      rw [bodyOrder]
      rfl
    rw [first]
    exact A.regionReplacementEnds_inserted _ _ patch.ends true _ (0,true)
      ((congrArg (fun e => e ⟨true,Fin.natAdd 2 (0 : Fin 1)⟩) atEnds).trans (rectangularSeriesEnds_secondInner _ _))
  · exact seriesSecond_namedEnd _ patch F.outside F.order atEnds body bodyOrder j

end SymPlGH.TwoSorted.NativeSeamPlacement
