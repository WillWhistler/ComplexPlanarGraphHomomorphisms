module

public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostSquareNat
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The slot conjugates of the crossings of two words of the cell (Lemmas 15.17 and 13.27)

Lemma 15.17 (the crossings of the codes at the transported pairs), Lemma 13.27 (`α_g` is
a unitary algebra automorphism intertwined by the cables), Lemma 13.27 (the slot arrows act on the maps
by conjugation with `α_g`).

The forms of `bridge_slotConj`, `square_slotConj` and `carried_slotConj` for a crossing of a word `U` through a second
word `T`: an equation between composites of maps of words whiskered by the second word holds for maps whose opened
transports are the slot conjugates of those of the given maps (`bridge_slotConj₂`, `square_slotConj₂`,
`carried_slotConj₂`).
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
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.OrderedCoordinateMatrix
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.passcY Notation.LObjY Notation.CBaseY Notation.CTY Notation.CTinjY
  Notation.MatY

/-- **The bridge of a cut crossing of a word through a second word passes to the slot conjugates.** -/
theorem bridge_slotConj₂ (g : SlotPerm (S.outer.slotCount Y.O.sort)) {U T M : Detectors.Alpha.AWords (LObjY)}
    (hT : cellWireWords Y T) {E Eg : U ⟶ U} {r rg : U ⟶ M} {ι ιg : M ⟶ U} {x xg : U ⊗ T ⟶ T ⊗ U}
    {l lg : M ⊗ T ⟶ T ⊗ M} {XE : MatY U U} {Xr : MatY U M} {Xι : MatY M U}
    {Xx : MatY (U ⊗ T) (T ⊗ U)} {Xl : MatY (M ⊗ T) (T ⊗ M)}
    (tE : OpenedTr Y E XE) (tr : OpenedTr Y r Xr) (tι : OpenedTr Y ι Xι) (tx : OpenedTr Y x Xx)
    (tl : OpenedTr Y l Xl) (tE' : OpenedTr Y Eg (kronConj (Y.O.res.α g) XE))
    (tr' : OpenedTr Y rg (kronConj (Y.O.res.α g) Xr)) (tι' : OpenedTr Y ιg (kronConj (Y.O.res.α g) Xι))
    (tx' : OpenedTr Y xg (kronConj (Y.O.res.α g) Xx)) (tl' : OpenedTr Y lg (kronConj (Y.O.res.α g) Xl))
    (hx : (E ▷ T) ≫ x = (E ▷ T) ≫ (r ▷ T) ≫ l ≫ (T ◁ ι) ≫ (T ◁ E)) :
    (Eg ▷ T) ≫ xg = (Eg ▷ T) ≫ (rg ▷ T) ≫ lg ≫ (T ◁ ιg) ≫ (T ◁ Eg) := by
  have hu := Fine.slotAct_adj_mul Y.O.res g
  have tL := OpenedTr.comp Y (OpenedTr.whiskerRight Y hT tE) tx
  have tR := OpenedTr.comp Y (OpenedTr.whiskerRight Y hT tE) (OpenedTr.comp Y (OpenedTr.whiskerRight Y hT tr)
    (OpenedTr.comp Y tl (OpenedTr.comp Y (OpenedTr.whiskerLeft Y hT tι) (OpenedTr.whiskerLeft Y hT tE))))
  have eM := OpenedTr.unique Y (OpenedTr.congr Y hx tL) tR
  have c1 := cellTransport_of_openedTr Y (OpenedTr.comp Y (OpenedTr.whiskerRight Y hT tE') tx')
  have c2 := cellTransport_of_openedTr Y (OpenedTr.comp Y (OpenedTr.whiskerRight Y hT tE')
    (OpenedTr.comp Y (OpenedTr.whiskerRight Y hT tr') (OpenedTr.comp Y tl'
      (OpenedTr.comp Y (OpenedTr.whiskerLeft Y hT tι') (OpenedTr.whiskerLeft Y hT tE')))))
  have m1 : kronConj (Y.O.res.α g) (Xx * whiskerRightTr Y T XE) =
      kronConj (Y.O.res.α g) Xx * whiskerRightTr Y T (kronConj (Y.O.res.α g) XE) := by
    rw [Fine.kronConj_mul hu, kronConj_whiskerRightTr Y g]
  have m2 : kronConj (Y.O.res.α g) (whiskerLeftTr Y T XE * whiskerLeftTr Y T Xι * Xl * whiskerRightTr Y T Xr *
      whiskerRightTr Y T XE) = whiskerLeftTr Y T (kronConj (Y.O.res.α g) XE) *
        whiskerLeftTr Y T (kronConj (Y.O.res.α g) Xι) * kronConj (Y.O.res.α g) Xl *
          whiskerRightTr Y T (kronConj (Y.O.res.α g) Xr) * whiskerRightTr Y T (kronConj (Y.O.res.α g) XE) := by
    rw [Fine.kronConj_mul hu, Fine.kronConj_mul hu, Fine.kronConj_mul hu, Fine.kronConj_mul hu,
      kronConj_whiskerRightTr Y g, kronConj_whiskerRightTr Y g, kronConj_whiskerLeftTr Y g,
      kronConj_whiskerLeftTr Y g]
  have eM' : Xx * whiskerRightTr Y T XE = whiskerLeftTr Y T XE * whiskerLeftTr Y T Xι * Xl *
      whiskerRightTr Y T Xr * whiskerRightTr Y T XE := eM
  exact (CTinjY) (c1.trans (m1.symm.trans ((congrArg (kronConj (Y.O.res.α g)) eM').trans (m2.trans c2.symm))))

/-- **A naturality square of a crossing of a word through a second word passes to the slot conjugates.** -/
theorem square_slotConj₂ (g : SlotPerm (S.outer.slotCount Y.O.sort)) {W T : Detectors.Alpha.AWords (LObjY)}
    (hW : cellWireWords Y W) {ψ ψg : T ⟶ T} {l lg : W ⊗ T ⟶ T ⊗ W} {Xψ Yψ : MatY T T}
    {Xl Yl : MatY (W ⊗ T) (T ⊗ W)} (tψ : OpenedTr Y ψ Xψ) (tl : OpenedTr Y l Xl) (tψ' : OpenedTr Y ψg Yψ)
    (tl' : OpenedTr Y lg Yl) (eψ : Yψ = kronConj (Y.O.res.α g) Xψ) (el : Yl = kronConj (Y.O.res.α g) Xl)
    (h : (W ◁ ψ) ≫ l = l ≫ (ψ ▷ W)) : (W ◁ ψg) ≫ lg = lg ≫ (ψg ▷ W) := by
  have hu := Fine.slotAct_adj_mul Y.O.res g
  have eM := OpenedTr.unique Y (OpenedTr.congr Y h (OpenedTr.comp Y (OpenedTr.whiskerLeft Y hW tψ) tl))
    (OpenedTr.comp Y tl (OpenedTr.whiskerRight Y hW tψ))
  have c1 := cellTransport_of_openedTr Y (OpenedTr.comp Y (OpenedTr.whiskerLeft Y hW tψ') tl')
  have c2 := cellTransport_of_openedTr Y (OpenedTr.comp Y tl' (OpenedTr.whiskerRight Y hW tψ'))
  have m : Yl * whiskerLeftTr Y W Yψ = whiskerRightTr Y W Yψ * Yl := by
    rw [eψ, el, ← kronConj_whiskerLeftTr Y g, ← kronConj_whiskerRightTr Y g, ← Fine.kronConj_mul hu,
      ← Fine.kronConj_mul hu, eM]
  exact (CTinjY) (c1.trans (m.trans c2.symm))

/-- **A map carried by a crossing of its word through a second word passes to the slot conjugates.** -/
theorem carried_slotConj₂ (g : SlotPerm (S.outer.slotCount Y.O.sort)) {W T : Detectors.Alpha.AWords (LObjY)}
    (hT : cellWireWords Y T) {ψ ψg : W ⟶ W} {l lg : W ⊗ T ⟶ T ⊗ W} {Xψ Yψ : MatY W W}
    {Xl Yl : MatY (W ⊗ T) (T ⊗ W)} (tψ : OpenedTr Y ψ Xψ) (tl : OpenedTr Y l Xl) (tψ' : OpenedTr Y ψg Yψ)
    (tl' : OpenedTr Y lg Yl) (eψ : Yψ = kronConj (Y.O.res.α g) Xψ) (el : Yl = kronConj (Y.O.res.α g) Xl)
    (h : (ψ ▷ T) ≫ l = l ≫ (T ◁ ψ)) : (ψg ▷ T) ≫ lg = lg ≫ (T ◁ ψg) := by
  have hu := Fine.slotAct_adj_mul Y.O.res g
  have eM := OpenedTr.unique Y (OpenedTr.congr Y h (OpenedTr.comp Y (OpenedTr.whiskerRight Y hT tψ) tl))
    (OpenedTr.comp Y tl (OpenedTr.whiskerLeft Y hT tψ))
  have c1 := cellTransport_of_openedTr Y (OpenedTr.comp Y (OpenedTr.whiskerRight Y hT tψ') tl')
  have c2 := cellTransport_of_openedTr Y (OpenedTr.comp Y tl' (OpenedTr.whiskerLeft Y hT tψ'))
  have m : Yl * whiskerRightTr Y T Yψ = whiskerLeftTr Y T Yψ * Yl := by
    rw [eψ, el, ← kronConj_whiskerLeftTr Y g, ← kronConj_whiskerRightTr Y g, ← Fine.kronConj_mul hu,
      ← Fine.kronConj_mul hu, eM]
  exact (CTinjY) (c1.trans (m.trans c2.symm))

end RNatCell

end SymPlGH.Evaluation.Odd.Record
