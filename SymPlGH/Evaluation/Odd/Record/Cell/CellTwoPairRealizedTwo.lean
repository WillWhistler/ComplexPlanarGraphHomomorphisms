module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellTwoPairRealized
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCodeSymmFrame

/-!
# The two-pair symmetry of two words from a realized identity (Lemma 15.17)

Lemma 15.17 (the relative crossing between the transports at two independent slot
pairs, whose square with the reverse is the identity; the independent products), Section 15 (the slot arrows act on
the maps by conjugation with `α_g`).

For words `U`, `V` with projections `e`, `f`, a crossing `x` of `U` through `V` and a crossing `y` of `V` through `U`,
the two-pair symmetry `TwoPairSymm₂ e f x y` holds as soon as, for every slot permutation `g`, some maps `e_g`, `x_g`
with opened transports `α_g(cmp e)`, `α_g(cmp x)` satisfy the realized identity
`(f ⊗ e_g) ≫ y ≫ (e_g ⊗ f) ≫ x_g ≫ (f ⊗ e_g) = f ⊗ e_g` (`twoPairSymm₂_of_realized`): the conjugation commutes with
the two tensor rules, so the regular readings of `f ⊗ e_g` and `e_g ⊗ f` are those of the two-pair symmetry.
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

/-- A product `A Xg B X A` equal to `A` when its right-nested form is, for matrices between two index types. -/
theorem mul_five_of_assoc₂ {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι ι ℂ) (Xg : Matrix ι κ ℂ)
    (B : Matrix κ κ ℂ) (X : Matrix κ ι ℂ) (h : A * (Xg * (B * (X * A))) = A) : A * Xg * B * X * A = A := by
  simpa only [Matrix.mul_assoc] using h

set_option maxHeartbeats 900000 in
/-- **The two-pair symmetry of two words from the realized identity** (Lemma 15.17). -/
theorem twoPairSymm₂_of_realized {U V : (onePairRead Y).𝒜} {e : U ⟶ U} {f : V ⟶ V} {x : U ⊗ V ⟶ V ⊗ U}
    {y : V ⊗ U ⟶ U ⊗ V} (he : (onePairRead Y).act e) (hf : (onePairRead Y).act f) (hy : (onePairRead Y).act y)
    (H : ∀ g : SlotPerm (S.outer.slotCount Y.O.sort), ∃ (eg : U ⟶ U) (xg : U ⊗ V ⟶ V ⊗ U),
      OpenedTr Y eg.hom (kronConj (Y.O.res.α g) (cmpFM Y e)) ∧
        OpenedTr Y xg.hom (kronConj (Y.O.res.α g) (cmpFM Y x)) ∧
          ((V ◁ eg) ≫ (f ▷ U)) ≫ y ≫ ((U ◁ f) ≫ (eg ▷ V)) ≫ xg ≫ ((V ◁ eg) ≫ (f ▷ U)) =
            (V ◁ eg) ≫ (f ▷ U)) :
    Y.TwoPairSymm₂ e f x y := by
  intro g
  obtain ⟨eg, xg, teg, txg, hid⟩ := H g
  have te := (openedTr_of_act Y he).1
  have tE1 := (openedTr_of_act Y ((onePairRead Y).act_whiskerRight hf U)).1
  have tE2 := (openedTr_of_act Y ((onePairRead Y).act_whiskerLeft U hf)).1
  have tEe1 := (openedTr_of_act Y ((onePairRead Y).act_whiskerRight he V)).1
  have tEe2 := (openedTr_of_act Y ((onePairRead Y).act_whiskerLeft V he)).1
  have tY := (openedTr_of_act Y hy).1
  have l1 : cmpFM Y (V ◁ e) = whiskerLeftTr Y V.obj (cmpFM Y e) :=
    OpenedTr.unique Y tEe2 (OpenedTr.whiskerLeft Y V.property te)
  have r1 : cmpFM Y (e ▷ V) = whiskerRightTr Y V.obj (cmpFM Y e) :=
    OpenedTr.unique Y tEe1 (OpenedTr.whiskerRight Y V.property te)
  have aL : whiskerLeftTr Y V.obj (kronConj (Y.O.res.α g) (cmpFM Y e)) =
      kronConj (Y.O.res.α g) (cmpFM Y (V ◁ e)) :=
    ((congrArg (kronConj (Y.O.res.α g)) l1).trans (kronConj_whiskerLeftTr Y g V.obj (cmpFM Y e))).symm
  have aR : whiskerRightTr Y V.obj (kronConj (Y.O.res.α g) (cmpFM Y e)) =
      kronConj (Y.O.res.α g) (cmpFM Y (e ▷ V)) :=
    ((congrArg (kronConj (Y.O.res.α g)) r1).trans (kronConj_whiskerRightTr Y g V.obj (cmpFM Y e))).symm
  have tF2 : OpenedTr Y (V.obj ◁ eg.hom) (kronConj (Y.O.res.α g) (cmpFM Y (V ◁ e))) :=
    aL ▸ OpenedTr.whiskerLeft Y V.property teg
  have tF1 : OpenedTr Y (eg.hom ▷ V.obj) (kronConj (Y.O.res.α g) (cmpFM Y (e ▷ V))) :=
    aR ▸ OpenedTr.whiskerRight Y V.property teg
  have tA := OpenedTr.comp Y tF2 tE1
  have tB := OpenedTr.comp Y tE2 tF1
  have t := OpenedTr.comp Y (OpenedTr.comp Y (OpenedTr.comp Y (OpenedTr.comp Y tA tY) tB) txg) tA
  have hid' : (((((V ◁ eg) ≫ (f ▷ U)) ≫ y) ≫ ((U ◁ f) ≫ (eg ▷ V))) ≫ xg) ≫ ((V ◁ eg) ≫ (f ▷ U)) =
      (V ◁ eg) ≫ (f ▷ U) := by
    simpa only [Category.assoc] using hid
  have u := OpenedTr.unique Y (OpenedTr.congr Y (congrArg (fun φ : V ⊗ U ⟶ V ⊗ U => φ.hom) hid') t) tA
  exact mul_five_of_assoc₂ _ _ _ _ u

end RNatCell

end SymPlGH.Evaluation.Odd.Record
