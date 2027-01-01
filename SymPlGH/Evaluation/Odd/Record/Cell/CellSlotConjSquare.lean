module

public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostSquareNat
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# Squares, carried maps and composites under the slot conjugation (Lemmas 15.17 and 13.27)

Lemma 13.27 (`α_g` is a unitary algebra automorphism intertwined by the cables), Lemma 13.27 (the slot arrows act on the
maps by conjugation with `α_g`), Lemma 15.17.

As for the bridges (`bridge_slotConj`), equations between composites of whiskered maps of words in the wire hold for
maps whose opened transports are the conjugates by `α_g` of those of the given maps: the naturality squares
(`square_slotConj`), the carried maps (`carried_slotConj`) and the composites (`comp_slotConj`). The conjugation by
`α_g` after that by `α_(g⁻¹)` is the identity (`kronConj_slot_inv`).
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

/-- **The conjugation by `α_g` after that by `α_(g⁻¹)` is the identity.** -/
theorem kronConj_slot_inv (g : SlotPerm (S.outer.slotCount Y.O.sort)) {U V : Detectors.Alpha.AWords (LObjY)}
    (X : MatY U V) : kronConj (Y.O.res.α g) (kronConj (Y.O.res.α g⁻¹) X) = X := by
  rw [kronConj_kronConj, ← Y.O.res.α_mul, mul_inv_cancel, Y.O.res.α_one, kronConj_by_one]

/-- **A composite passes to the slot conjugates** (Lemma 13.27). -/
theorem comp_slotConj (g : SlotPerm (S.outer.slotCount Y.O.sort)) {U V W : Detectors.Alpha.AWords (LObjY)}
    {a ag : U ⟶ V} {b bg : V ⟶ W} {c cg : U ⟶ W} {Xa Ya : MatY U V} {Xb Yb : MatY V W} {Xc Yc : MatY U W}
    (ta : OpenedTr Y a Xa) (tb : OpenedTr Y b Xb) (tc : OpenedTr Y c Xc) (ta' : OpenedTr Y ag Ya)
    (tb' : OpenedTr Y bg Yb) (tc' : OpenedTr Y cg Yc) (ea : Ya = kronConj (Y.O.res.α g) Xa)
    (eb : Yb = kronConj (Y.O.res.α g) Xb) (ec : Yc = kronConj (Y.O.res.α g) Xc) (h : a ≫ b = c) :
    ag ≫ bg = cg := by
  have hu := Fine.slotAct_adj_mul Y.O.res g
  have eM := OpenedTr.unique Y (OpenedTr.congr Y h (OpenedTr.comp Y ta tb)) tc
  have c1 := cellTransport_of_openedTr Y (OpenedTr.comp Y ta' tb')
  have c2 := cellTransport_of_openedTr Y tc'
  have m : Yb * Ya = Yc := by rw [ea, eb, ec, ← Fine.kronConj_mul hu, eM]
  exact (CTinjY) (c1.trans (m.trans c2.symm))

end RNatCell

end SymPlGH.Evaluation.Odd.Record
