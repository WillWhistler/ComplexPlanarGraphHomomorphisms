module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellVacChartCup
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreCode
public import SymPlGH.Evaluation.Odd.Chains.BimSplitDual
public import SymPlGH.Decision.Spaces.Pair.ChartRangeStar
public import SymPlGH.Evaluation.Odd.Structure.CellPairChartR1
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The `*`-law of the chart of the twisted vacuum of the cell (Lemma 15.17)

Lemma 15.17 (the block units act on `S` as orthogonal projections), Lemma 15.17 (the range is
adjoint-closed), Lemma 15.17 (`C = e F Fᵛ e`, the vacuum cut by the position of the cell).

At the cell of the last pair of slots, with `ψ` the chart of the twisted vacuum into `W Wᵛ` and the pairing of `W`
with its dual by the contraction and the unit of `W.dualEnd s` (`BimCat.endPairing`):

* `RNatCell.cellHost_unscaled`: the unscaled product `m₀` of the twisted vacuum keeps the Frobenius law and has the
  unscaled unit `η₀` as unit (the host has product `k m₀` and unit `k' η₀`, `k k' = 1`);
* `RNatCell.cellVacChart_star`: **for every self-adjoint block cut `Q` of the twisted vacuum commuting with its
  product and with the position of the cell, the element `(η₀ Q) ψ` of `W Wᵛ` obeys the `*`-law**
  `elementActR^* = elementActR` (`elementActR_star_of_chartCut` with the central cut `E' = e` the position of the
  cell, Section 15).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
open scoped Kronecker

section EndPairing

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] (d : MonoidalDagger C)

set_option linter.style.haveILetI false in
/-- **The `*`-law through a chart into an endomorphism algebra `E = M Mᵛ`**, for the pairing of `M` with `Mᵛ` by the
contraction and the unit of `E` (`elementActR_star_of_chartCut` with `η = unit`, `pairMidProd = mul`). -/
theorem elementActR_star_of_endChartCut (A : EndAlgebra d) (hs : A.Snake) (hsd : A.SnakeDual) {H : C}
    {M : H ⊗ H ⟶ H} {U : 𝟙_ C ⟶ H} {E E' Q : H ⟶ H} {ψ : H ⟶ A.M ⊗ A.Md}
    (hfrobH : (H ◁ d.adjoint M) ≫ (α_ H H H).inv ≫ (M ▷ H) = M ≫ d.adjoint M)
    (hmuH : (ρ_ H).inv ≫ (H ◁ U) ≫ M = E) (humH : (λ_ H).inv ≫ (U ▷ H) ≫ M = E)
    (hEMH : E ≫ d.adjoint M = d.adjoint M) (hUE : U ≫ E = U) (hE : d.adjoint E = E)
    (hE'i : E' ≫ E' = E') (hE'a : d.adjoint E' = E') (hE'L : (E' ▷ H) ≫ M = M ≫ E')
    (hE'R : (H ◁ E') ≫ M = M ≫ E') (hE'E : E' ≫ E = E ≫ E') (hE'ψ : E' ≫ ψ = ψ)
    (hmul : (ψ ⊗ₘ ψ) ≫ A.mul = M ≫ ψ) (hiso : ψ ≫ d.adjoint ψ = E ≫ E') (hEψ : E ≫ ψ = ψ)
    (hcup : CupInvariant (A.unit ≫ d.adjoint A.mul) (d.adjoint ψ ≫ ψ))
    (hQ : d.adjoint Q = Q) (hQM : (H ◁ Q) ≫ M = M ≫ Q) (hQE : Q ≫ E = Q) (hQE' : Q ≫ E' = E' ≫ Q) :
    letI := BimCat.endPairing A hs hsd
    elementActRStar d A.M A.Md ((U ≫ Q) ≫ ψ) = elementActR A.M A.Md ((U ≫ Q) ≫ ψ) := by
  letI := BimCat.endPairing A hs hsd
  exact elementActR_star_of_chartCut d A.M A.Md hfrobH hmuH humH hEMH hUE hE hE'i hE'a hE'L hE'R hE'E hE'ψ hmul
    hiso hEψ ((Category.assoc _ _ _).symm.trans (hcup.trans (Category.assoc _ _ _))) hQ hQM hQE hQE'

end EndPairing

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.ExtCY_2 Notation.CrossEY Notation.MuCY Notation.VIY Notation.WY Notation.padIncl_2 Notation.padιY
  Notation.JCY Notation.SplRY_SplLY Notation.posY Notation.chiY Notation.LiftsY_2 Notation.URealY_2 Notation.FixY_2
  Notation.HutY_2 Notation.VacY Notation.Mul₀Y_2 Notation.Unit₀Y_2 Notation.HostY_2 Notation.sY Notation.dB

set_option maxHeartbeats 4000000 in
/-- **The unscaled product of the twisted vacuum keeps the Frobenius law and has the unscaled unit**, read in the
bimodules. -/
theorem cellHost_unscaled :
    ((_ ◁ (dB).adjoint (Mul₀Y).hom.hom) ≫ (α_ _ _ _).inv ≫ ((Mul₀Y).hom.hom ▷ _) =
        (Mul₀Y).hom.hom ≫ (dB).adjoint (Mul₀Y).hom.hom) ∧
      ((ρ_ _).inv ≫ (_ ◁ (Unit₀Y).hom.hom) ≫ (Mul₀Y).hom.hom = 𝟙 _) ∧
      ((λ_ _).inv ≫ ((Unit₀Y).hom.hom ▷ _) ≫ (Mul₀Y).hom.hom = 𝟙 _) := by
  have hm := Detectors.Alpha.liftHost_mul_eq (D := ExtCY) (S := (ExtCY).side) (side := id)
    (fun k => ((URealY) k).toReal) (fun k => ((URealY) k).retract) (LiftsY) (fun k => ((URealY) k).unit_retract)
    (FixY) (HutY) Y.vacLaw (VacY) Y.symm
  have hu := Detectors.Alpha.liftHost_unit_eq (D := ExtCY) (S := (ExtCY).side) (side := id)
    (fun k => ((URealY) k).toReal) (fun k => ((URealY) k).retract) (LiftsY) (fun k => ((URealY) k).unit_retract)
    (FixY) (HutY) Y.vacLaw (VacY) Y.symm
  have hab : (RangeClosure.k ((VacY) true).s * RangeClosure.k ((VacY) false).s) *
      (RangeClosure.k' ((VacY) true).s * RangeClosure.k' ((VacY) false).s) = 1 := by
    rw [mul_mul_mul_comm, Detectors.Alpha.rangeClosure_k_mul_k' ((VacY) true).closure.pos,
      Detectors.Alpha.rangeClosure_k_mul_k' ((VacY) false).closure.pos, one_mul]
  have ha : star (RangeClosure.k ((VacY) true).s * RangeClosure.k ((VacY) false).s) =
      RangeClosure.k ((VacY) true).s * RangeClosure.k ((VacY) false).s := by
    simp only [RangeClosure.k, star_mul', Complex.star_def, Complex.conj_ofReal]
  have h := frobeniusAlgebra_unscaled _ (HostY).toFrobeniusAlgebra hm hu hab ha
  exact ⟨congrArg (fun f => f.hom.hom) h.1, congrArg (fun f => f.hom.hom) h.2.1,
    congrArg (fun f => f.hom.hom) h.2.2⟩

set_option maxHeartbeats 4000000 in
/-- **The `*`-law of the image of a block cut of the twisted vacuum through its chart into `W Wᵛ`** (Lemma 15.17): for a
self-adjoint block cut `Q` commuting with the unscaled product and with the position of the cell, `(η₀ Q) ψ` obeys the
`*`-law. -/
theorem cellVacChart_star {Q : _ ⟶ _}
    (hQ : (dB).adjoint Q = Q) (hQM : (_ ◁ Q) ≫ (Mul₀Y).hom.hom = (Mul₀Y).hom.hom ≫ Q)
    (hQE' : Q ≫ unitLeft (posY) _ = unitLeft (posY) _ ≫ Q) :
    letI := BimCat.endPairing (BimCat.dualEnd (WY) (sY)) (BimCat.dualEnd_snake Y.M.cellPairScale_ne)
      (BimCat.dualEnd_snakeDual Y.M.cellPairScale_ne)
    elementActRStar (dB) (BimCat.dualEnd (WY) (sY)).M (BimCat.dualEnd (WY) (sY)).Md
        (((Unit₀Y).hom.hom ≫ Q) ≫ Y.cellVacChart) =
      elementActR (BimCat.dualEnd (WY) (sY)).M (BimCat.dualEnd (WY) (sY)).Md
        (((Unit₀Y).hom.hom ≫ Q) ≫ Y.cellVacChart) := by
  have hF := Y.cellHost_unscaled
  have hcup := Y.cellVacChart_cupInvariant
  have hmul := Y.cellVacChart_mul₀
  have hiso := Y.cellVacChart_comp_adj
  have hfix := Y.cellVacChart_fixed
  have hL := Y.cellVacPos_mul_left
  have hR := Y.cellVacPos_mul_right
  have hE'a : ∀ X, (dB).adjoint (unitLeft (posY) X) = unitLeft (posY) X := fun X =>
    (unitLeft_adjoint (d := dB) _ X).trans (congrArg (fun z => unitLeft z _)
      (BimCat.adj_centralUnit _ _ (Y.M.cellPos_star Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR))))
  have a := elementActR_star_of_endChartCut (dB) (BimCat.dualEnd (WY) (sY))
    (BimCat.dualEnd_snake Y.M.cellPairScale_ne)
    (BimCat.dualEnd_snakeDual Y.M.cellPairScale_ne) (U := (Unit₀Y).hom.hom) (E := 𝟙 _)
    (E' := unitLeft (posY) _) (Q := Q) (ψ := Y.cellVacChart) hF.1 hF.2.1 hF.2.2 (Category.id_comp _)
    (Category.comp_id _) ((dB).adjoint_id _) (unitLeft_idem' Y.posY_idem _) (hE'a _) hL hR
    ((Category.comp_id _).trans (Category.id_comp _).symm) hfix hmul (hiso.trans (Category.id_comp _).symm)
    (Category.id_comp _) hcup hQ hQM (Category.comp_id _) hQE'
  exact a

end RNatCell

end SymPlGH.Evaluation.Odd.Record
