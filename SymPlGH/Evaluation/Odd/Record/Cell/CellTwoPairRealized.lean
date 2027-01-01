module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellTwoPairSymm

/-!
# The two-pair symmetry from a realized identity (Lemma 15.17)

Lemma 15.17 (the relative crossing between the transports at two independent slot
pairs is an actual ordinary crossing whose square with the reverse is the identity; the independent
products), Section 15 (the slot arrows act on the maps by conjugation with `α_g`).

The slot conjugates of the compressions of actual maps are the opened transports of maps supported over the whole bank
(`exists_slotConj₁`). The conjugation commutes with the two tensor rules, so the regular reading of the projection
`e ⊗ e_g` is `cmp(e ▷ U) · α_g(cmp(U ◁ e))` when `e_g` has opened transport `α_g(cmp e)`, and that of `e_g ⊗ e` is
`α_g(cmp(e ▷ U)) · cmp(U ◁ e)`. Hence the two-pair symmetry of `x` holds as soon as, for every slot permutation `g`,
some maps `e_g`, `x_g` with opened transports `α_g(cmp e)`, `α_g(cmp x)` satisfy the realized identity
`(e ⊗ e_g) ≫ x ≫ (e_g ⊗ e) ≫ x_g ≫ (e ⊗ e_g) = e ⊗ e_g` (`twoPairSymm_of_realized`).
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

/-- A product `A Xg B X A` equal to `A` when its right-nested form is. -/
theorem mul_five_of_assoc {ι : Type} [Fintype ι] (A Xg B X : Matrix ι ι ℂ) (h : A * (Xg * (B * (X * A))) = A) :
    A * Xg * B * X * A = A := by
  simpa only [Matrix.mul_assoc] using h

set_option maxHeartbeats 900000 in
/-- **The two-pair symmetry from the realized identity** (Lemma 15.17): if for every slot permutation `g` there
are maps `e_g`, `x_g` whose opened transports are the slot conjugates `α_g(cmp e)`, `α_g(cmp x)` and which satisfy
`(e ⊗ e_g) ≫ x ≫ (e_g ⊗ e) ≫ x_g ≫ (e ⊗ e_g) = e ⊗ e_g`, then `x` has the two-pair symmetry for `e`. -/
theorem twoPairSymm_of_realized {U : (onePairRead Y).𝒜} {e : U ⟶ U} {x : U ⊗ U ⟶ U ⊗ U}
    (he : (onePairRead Y).act e) (hx : (onePairRead Y).act x)
    (H : ∀ g : SlotPerm (S.outer.slotCount Y.O.sort), ∃ (eg : U ⟶ U) (xg : U ⊗ U ⟶ U ⊗ U),
      OpenedTr Y eg.hom (kronConj (Y.O.res.α g) (cmpFM Y e)) ∧
        OpenedTr Y xg.hom (kronConj (Y.O.res.α g) (cmpFM Y x)) ∧
          ((U ◁ eg) ≫ (e ▷ U)) ≫ x ≫ ((U ◁ e) ≫ (eg ▷ U)) ≫ xg ≫ ((U ◁ eg) ≫ (e ▷ U)) =
            (U ◁ eg) ≫ (e ▷ U)) :
    TwoPairSymm Y e x := by
  intro g
  obtain ⟨eg, xg, teg, txg, hid⟩ := H g
  have te := (openedTr_of_act Y he).1
  have tE1 := (openedTr_of_act Y ((onePairRead Y).act_whiskerRight he U)).1
  have tE2 := (openedTr_of_act Y ((onePairRead Y).act_whiskerLeft U he)).1
  have tX := (openedTr_of_act Y hx).1
  have l1 : cmpFM Y (U ◁ e) = whiskerLeftTr Y U.obj (cmpFM Y e) :=
    OpenedTr.unique Y tE2 (OpenedTr.whiskerLeft Y U.property te)
  have r1 : cmpFM Y (e ▷ U) = whiskerRightTr Y U.obj (cmpFM Y e) :=
    OpenedTr.unique Y tE1 (OpenedTr.whiskerRight Y U.property te)
  have aL : whiskerLeftTr Y U.obj (kronConj (Y.O.res.α g) (cmpFM Y e)) =
      kronConj (Y.O.res.α g) (cmpFM Y (U ◁ e)) :=
    ((congrArg (kronConj (Y.O.res.α g)) l1).trans (kronConj_whiskerLeftTr Y g U.obj (cmpFM Y e))).symm
  have aR : whiskerRightTr Y U.obj (kronConj (Y.O.res.α g) (cmpFM Y e)) =
      kronConj (Y.O.res.α g) (cmpFM Y (e ▷ U)) :=
    ((congrArg (kronConj (Y.O.res.α g)) r1).trans (kronConj_whiskerRightTr Y g U.obj (cmpFM Y e))).symm
  have tF2 : OpenedTr Y (U.obj ◁ eg.hom) (kronConj (Y.O.res.α g) (cmpFM Y (U ◁ e))) :=
    aL ▸ OpenedTr.whiskerLeft Y U.property teg
  have tF1 : OpenedTr Y (eg.hom ▷ U.obj) (kronConj (Y.O.res.α g) (cmpFM Y (e ▷ U))) :=
    aR ▸ OpenedTr.whiskerRight Y U.property teg
  have tA := OpenedTr.comp Y tF2 tE1
  have tB := OpenedTr.comp Y tE2 tF1
  have t := OpenedTr.comp Y (OpenedTr.comp Y (OpenedTr.comp Y (OpenedTr.comp Y tA tX) tB) txg) tA
  have hid' : (((((U ◁ eg) ≫ (e ▷ U)) ≫ x) ≫ ((U ◁ e) ≫ (eg ▷ U))) ≫ xg) ≫ ((U ◁ eg) ≫ (e ▷ U)) =
      (U ◁ eg) ≫ (e ▷ U) := by
    simpa only [Category.assoc] using hid
  have u := OpenedTr.unique Y (OpenedTr.congr Y (congrArg (fun φ : U ⊗ U ⟶ U ⊗ U => φ.hom) hid') t) tA
  exact mul_five_of_assoc _ _ _ _ u

end RNatCell

end SymPlGH.Evaluation.Odd.Record
