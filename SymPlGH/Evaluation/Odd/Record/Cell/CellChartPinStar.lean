module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellChartPinCuts
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCapLoop
public import SymPlGH.Evaluation.Odd.Record.Cell.CellActRead
public import SymPlGH.Evaluation.Odd.Record.Cell.CellReadTensor
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJUnitPinK3
public import SymPlGH.Evaluation.Odd.Chains.BalancedPlainRead
public import SymPlGH.Evaluation.Odd.Chains.PtReadChartStar
public import SymPlGH.Evaluation.Odd.Chains.PtReadNestSwap
public import SymPlGH.Evaluation.Odd.Fine.LtensorPinSlices
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The `*`-law of the chart `χ_(t₀)` read at the copied point pair (Lemma 15.17)

Lemma 15.17 (the chart read at the copied point pair).

The map-level `*`-law of `χ_(t₀)` (`cellVacChartPin_cup_intertwine`) lifts to the words over the alphabet of the
cell: the nested cup of `W Wᵛ` (`cellNestAW`, the coproduct of the unit of `W.dualEnd s`, `s` real) followed by
`W Wᵛ ◁ χ_(t₀)†` equals the cup `η₀ m₀†` of the host letters followed by `χ_(t₀) ▷ H` (`cellChartPinAW_cup`). Read
at the copied point pair `t₀`, through the same-pin law of the passages and the cuts of `χ_(t₀)`:

* `cellChartPinAW_star`: **`conj χ((x, x') | b) = Σ_b' ĉ(b', b) χ((x', x) | b')`**, `ĉ` the host cup read at `t₀`
  (the premise `hχd` of `cellMidL_legL_adjoint`, with `c(b, b') = ĉ(b', b)`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.ExtCY_2 Notation.LObjY Notation.EActY Notation.PosEY Notation.VIY Notation.WY Notation.padIncl_2
  Notation.YB Notation.CBaseY Notation.posY Notation.EDagY Notation.URealY_2 Notation.LiftsY_2 Notation.FixY_2
  Notation.HutY_2 Notation.VacY Notation.Mul₀Y_2 Notation.Unit₀Y_2 Notation.sY Notation.dB Notation.AWY

/-! ### The nested cup of `W Wᵛ` and the lifted `*`-law -/

/-- **The nested cup of `W Wᵛ`** as a map of words: the adjoint of the cap `W Wᵛ → 𝟙` outside, the cup `𝟙 → Wᵛ W`
inside. -/
abbrev cellNestAW : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ (cellW Y ⊗ cellWv Y) ⊗ (cellW Y ⊗ cellWv Y) :=
  Detectors.nestCup ((AWY).adjoint (cellCapW Y)) (cellCupW Y)

/-- The nested map of the cell is actual. -/
theorem cellNestAW_actual : (cellNestAW Y).hom ∈ (EActY).actual := by
  have hcap : (cellCapW Y).hom ∈ (EActY).actual := (ExtCY).cap_actual
  have hcup : (cellCupW Y).hom ∈ (EActY).actual := (ExtCY).cup_actual
  exact (EActY).comp_mem ((EActY).adjoint_mem hcap) ((EActY).comp_mem ((EActY).whiskerLeft_mem _
    ((EActY).comp_mem (ChainData.leftUnitor_inv_actual (act := EActY) _) ((EActY).whiskerRight_mem _ hcup)))
    ((EActY).comp_mem ((EActY).whiskerLeft_mem _ ((EActY).associator_mem _ _ _))
      (ChainData.associator_inv_actual (act := EActY) _ _ _)))

/-- The scale of the pad algebra is real. -/
theorem star_sY : star (sY) = (sY) := by
  rw [star_mul', hadamardClassScale_adjoint, chartUnitScale_star]

/-- The coproduct of the unit of `W.dualEnd s` is the nested cup of `coev_W` and `ev_W†` (`s` real). -/
theorem dualEnd_cup_nest : (BimCat.dualEnd (WY) (sY)).unit ≫ (dB).adjoint (BimCat.dualEnd (WY) (sY)).mul =
    Detectors.nestCup (WY).dualCoev ((dB).adjoint (WY).dualEv) := by
  have hs : (sY) ≠ 0 := Y.M.cellPairScale_ne
  rw [BimCat.dualEnd_unit_comul, star_sY, mul_inv_cancel₀ hs, one_smul]

/-- The bimodule map of the nested cup of `W Wᵛ` as a map of words. -/
theorem cellNestAW_hom_nest : (cellNestAW Y).hom.hom =
    Detectors.nestCup (WY).dualCoev ((dB).adjoint (WY).dualEv) := by
  have hc : (dB).adjoint (cellCapW Y).hom.hom = (WY).dualCoev :=
    (congrArg (dB).adjoint (cellCap_hom Y)).trans ((dB).adjoint_adjoint _)
  have hu : (cellCupW Y).hom.hom = (dB).adjoint (WY).dualEv :=
    ((dB).adjoint_adjoint _).symm.trans (congrArg (dB).adjoint (cellCupAdj_hom Y))
  simp only [Detectors.nestCup, InducedCategory.comp_hom, Detectors.Alpha.AWords.whiskerLeft_hom,
    Detectors.Alpha.AWords.whiskerRight_hom, Detectors.Alpha.AWords.associator_hom_hom,
    Detectors.Alpha.AWords.associator_inv_hom, Detectors.Alpha.AWords.leftUnitor_inv_hom,
    Detectors.Alpha.AWords.dagger_adjoint_hom, ReadWords.whiskerLeft_hom, ReadWords.whiskerRight_hom,
    ReadWords.associator_hom_hom, ReadWords.associator_inv_hom, ReadWords.leftUnitor_inv_hom,
    ReadWords.dagger_adjoint_hom]
  simp only [hc, hu]
  rfl

/-- **The nested cup of `W Wᵛ` is the coproduct of the unit of `W.dualEnd s`.** -/
theorem cellNestAW_hom : (cellNestAW Y).hom.hom =
    (BimCat.dualEnd (WY) (sY)).unit ≫ (dB).adjoint (BimCat.dualEnd (WY) (sY)).mul :=
  (cellNestAW_hom_nest Y).trans (dualEnd_cup_nest Y).symm

/-! ### The readings at the copied point pair -/

/-- The adjoint of the cap `W Wᵛ → 𝟙` reads at every point as the coordinate pairing. -/
theorem cellCapAdj_read (s : oneSlotPt S) (a a' : Fin q × Unit) :
    (cellPtRead Y).rd ((AWY).adjoint (cellCapW Y)) (s, (cellPtRead Y).pt (cellW Y) (cellWv Y) a a') (s, ()) =
      if (Equiv.refl (Fin q × Unit)) a = a' then 1 else 0 := by
  have hcap : (cellCapW Y).hom ∈ (EActY).actual := (ExtCY).cap_actual
  obtain ⟨y, ⟨⟩⟩ := a
  obtain ⟨y', ⟨⟩⟩ := a'
  change pairReadAll Y ((AWY).adjoint (cellCapW Y)) _ _ = _
  rw [pairReadAll_adjoint Y hcap, Matrix.conjTranspose_apply]
  change star (pairReadAll Y (cellCapW Y) (s, ()) (s, (cellAppendEquiv Y (FreeMonoidalCategory.of (Sum.inl false))
    (FreeMonoidalCategory.of (Sum.inl true))).symm ((y, ()), (y', ())))) = _
  rw [pairReadAll_cellCapW]
  by_cases hy : y = y' <;> simp [hy]

/-- The cup `𝟙 → Wᵛ W` reads at every point as the coordinate pairing. -/
theorem cellCupW_read (s : oneSlotPt S) (a' a : Fin q × Unit) :
    (cellPtRead Y).rd (cellCupW Y) (s, (cellPtRead Y).pt (cellWv Y) (cellW Y) a' a) (s, ()) =
      if a' = (Equiv.refl (Fin q × Unit)) a then 1 else 0 := by
  obtain ⟨y', ⟨⟩⟩ := a'
  obtain ⟨y, ⟨⟩⟩ := a
  change pairReadAll Y (cellCupW Y) (s, (cellAppendEquiv Y (FreeMonoidalCategory.of (Sum.inl true))
    (FreeMonoidalCategory.of (Sum.inl false))).symm ((y', ()), (y, ()))) (s, ()) = _
  rw [pairReadAll_cellCupW]
  by_cases hy : y' = y <;> simp [hy]

/-- The inverse left unitor of `Wᵛ` reads at every point as the identity of the coordinates. -/
theorem cellLeftUnitorInv_read (s : oneSlotPt S) (x y : Fin q × Unit) :
    (cellPtRead Y).rd (λ_ (cellWv Y)).inv (s, (cellPtRead Y).pt (𝟙_ _) (cellWv Y) () x) (s, y) =
      if x = y then 1 else 0 := by
  have hinv : ∀ u w, (cellPtRead Y).rd (λ_ (cellWv Y)).inv u w = if u.1 = w.1 ∧
      ((cellPtRead Y).tens (𝟙_ (Detectors.Alpha.AWords (LObjY))) (cellWv Y) u.2).2 = w.2 then 1 else 0 :=
    fun u w => (congrFun (congrFun (pairReadAll_leftUnitor_inv Y (show cellWireWords Y (cellWv Y) from rfl)) u)
      w).trans ((Matrix.one_apply).trans (if_congr Prod.ext_iff rfl rfl))
  refine (hinv _ _).trans (if_congr ?_ rfl rfl)
  simp only [PtRead.tens_pt, true_and]
  exact Iff.rfl

/-- The nested cup of `W Wᵛ` with its whiskers merged. -/
theorem cellNestAW_eq : cellNestAW Y = (AWY).adjoint (cellCapW Y) ≫ (cellW Y ◁ ((λ_ (cellWv Y)).inv ≫
    (cellCupW Y ▷ cellWv Y) ≫ (α_ (cellWv Y) (cellW Y) (cellWv Y)).hom)) ≫
      (α_ (cellW Y) (cellWv Y) (cellW Y ⊗ cellWv Y)).inv := by
  simp only [Detectors.nestCup, MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- The identification of the coordinates of `W` and `Wᵛ` (both `Fin q × Unit`). -/
abbrev wwvE : (cellPtRead Y).ι (cellW Y) ≃ (cellPtRead Y).ι (cellWv Y) := Equiv.refl (Fin q × Unit)

/-- The reading of the adjoint cap at a pin is `1` when `a'` is the dual of `a` and `0` otherwise. -/
theorem cellCapAdj_readK (s : oneSlotPt S) (a : (cellPtRead Y).ι (cellW Y)) (a' : (cellPtRead Y).ι (cellWv Y)) :
    (cellPtRead Y).rd ((AWY).adjoint (cellCapW Y)) (s, (cellPtRead Y).pt (cellW Y) (cellWv Y) a a') (s, ()) =
      if Y.wwvE a = a' then 1 else 0 :=
  (Y.cellCapAdj_read s a a').trans (if_congr Iff.rfl rfl rfl)

/-- The reading of the cup of `W` at a pin is `1` when `a'` is the dual of `a` and `0` otherwise. -/
theorem cellCupW_readK (s : oneSlotPt S) (a' : (cellPtRead Y).ι (cellWv Y)) (a : (cellPtRead Y).ι (cellW Y)) :
    (cellPtRead Y).rd (cellCupW Y) (s, (cellPtRead Y).pt (cellWv Y) (cellW Y) a' a) (s, ()) =
      if a' = Y.wwvE a then 1 else 0 :=
  (Y.cellCupW_read s a' a).trans (if_congr Iff.rfl rfl rfl)

/-- The reading of the inverse left unitor at a pin is the identity: `1` at `x = y` and `0`
    otherwise. -/
theorem cellLeftUnitorInv_readK (s : oneSlotPt S) (x y : (cellPtRead Y).ι (cellWv Y)) :
    (cellPtRead Y).rd (λ_ (cellWv Y)).inv (s, (cellPtRead Y).pt (𝟙_ _) (cellWv Y) () x) (s, y) =
      if x = y then 1 else 0 :=
  (Y.cellLeftUnitorInv_read s x y).trans (if_congr Iff.rfl rfl rfl)

/-- **The nested cup of `W Wᵛ` reads at every point as the nested pairing of the letters.** -/
theorem cellNestAW_read_pt (t : oneSlotPt S) (a₁ : (cellPtRead Y).ι (cellW Y)) (a₂ : (cellPtRead Y).ι (cellWv Y))
    (a₃ : (cellPtRead Y).ι (cellW Y)) (a₄ : (cellPtRead Y).ι (cellWv Y)) :
    (cellPtRead Y).rd (cellNestAW Y) (t, (cellPtRead Y).pt (cellW Y ⊗ cellWv Y) (cellW Y ⊗ cellWv Y)
      ((cellPtRead Y).pt (cellW Y) (cellWv Y) a₁ a₂) ((cellPtRead Y).pt (cellW Y) (cellWv Y) a₃ a₄)) (t, ()) =
      if a₂ = Y.wwvE a₃ ∧ a₄ = Y.wwvE a₁ then 1 else 0 := by
  have hcap : (cellCapW Y).hom ∈ (EActY).actual := (ExtCY).cap_actual
  have hcup : (cellCupW Y).hom ∈ (EActY).actual := (ExtCY).cup_actual
  have h := (cellPtRead Y).rd_nestCup (W := cellW Y) (Wv := cellWv Y) (coev := (AWY).adjoint (cellCapW Y))
    (cup := cellCupW Y) rfl rfl ((EActY).adjoint_mem hcap) hcup
    (ChainData.leftUnitor_inv_actual (act := EActY) _) () (fun _ => rfl) Y.wwvE
    (Y.cellCapAdj_readK) (Y.cellCupW_readK) (Y.cellLeftUnitorInv_readK)
    (cellPairPassMat_unitary' Y (cellW Y)) t a₁ a₂ a₃ a₄
  rw [← cellNestAW_eq] at h
  exact h

/-- **The nested cup of `W Wᵛ` reads at every point as the exchange of the letters.** -/
theorem cellNestAW_read (t : oneSlotPt S) (Y₁ Y₂ : (cellPtRead Y).ι (cellW Y ⊗ cellWv Y)) :
    (cellPtRead Y).rd (cellNestAW Y) (t, (cellPtRead Y).pt (cellW Y ⊗ cellWv Y) (cellW Y ⊗ cellWv Y) Y₁ Y₂) (t, ()) =
      if Y₂ = (cellPtRead Y).swapPt Y.wwvE Y₁ then 1 else 0 :=
  (cellPtRead Y).rd_eq_ite_swap_of_pt Y.wwvE () t (Y.cellNestAW_read_pt t) Y₁ Y₂

end RNatCell

end SymPlGH.Evaluation.Odd.Record
