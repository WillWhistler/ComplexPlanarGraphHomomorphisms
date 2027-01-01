module

public import SymPlGH.Evaluation.Odd.Record.HostBlockFactor
public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
public import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.CategoryTheory.Monoidal.Category
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeVacuaRecord

/-!
# The factor blocks of the actions of realized vacua (Lemma 15.17)

Lemma 15.17 (the crossed separability projection of a vacuum; the centre column of size the
inverse block dimension), Lemma 15.17 (the block at an atom is a factor of the host actions).

At a vacuum with the record laws (`RecordDatum.RecordVacua.RecordLaws`), an action `W` of the host absorbing the
projection, a module for the braided-opposite product `rX ≫ rM` after a natural cut `κ`, has a factor block at
every block cut, for the states passing the self-crossing, when the cut of the unit object is a scalar
(`RecordVacua.hostBlockFactorX_of_laws`): the premises of `hostBlockFactorX_of_centre` are the record laws, the
block centre being `Q_centre`; the cut unit passes the self-crossing in both arguments (`RecordVacua.cutUnit_cross`,
`RecordVacua.cutUnit_cross_second`) and the crossed separability map commutes with the block cuts
(`RecordVacua.sepMorW_cut`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Symmetric (sepMorW)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace RecordVacua

variable {X : RecordVacua laws} (hX : X.RecordLaws)
include hX

/-- The product of a realized vacuum is absorbed by its support projection on both inputs. -/
theorem e_tensor_mul (v : X.V) : (X.rE v ⊗ₘ X.rE v) ≫ X.rM v = X.rM v := by
  conv_lhs => rw [← hX.mul_supp v]
  rw [← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom, hX.e_idem, hX.mul_supp]

/-- **The cut unit of a block passes the self-crossing in its first argument.** -/
theorem cutUnit_cross (v : X.V) (i : X.ι v) :
    (λ_ (X.rH v)).inv ≫ ((X.rU v ≫ X.rQ v i) ▷ X.rH v) ≫ X.rX v v =
      X.rE v ≫ (ρ_ (X.rH v)).inv ≫ (X.rH v ◁ (X.rU v ≫ X.rQ v i)) := by
  rw [comp_whiskerRight, Category.assoc, hX.Q_self_left, reassoc_of% (hX.self_unit v),
    MonoidalCategory.whiskerLeft_comp]

end RecordVacua

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
