module

public import SymPlGH.Even.Direct.Even.EvenRouteDatum
public import SymPlGH.Even.Direct.Even.EvenRouteCarriers

/-!
# The even record datum of the route from the carriers of its names, and its Morita lines

See Section 14. Every name of the datum (an old letter of the table or a rail)
carries the carriers of its two orientations in the letter coordinates, the dual orientation carrying
the genuine mates, a natural reader on each orientation, and, on the orientations read as lines, the
letter facts (`NameCarriers`). These are exactly the per-name inputs of the datum
(`EvenDatumCore.ofNames`). The letters read as lines are those of the names
(`EvenDatumCore.nameIsLine`), and with the letter facts the lifted datum carries Morita lines whose
lines are these letters (`EvenDatumCore.ofNames_exists_moritaLines`, from
`exists_even_moritaLines_of_facts`), in an exact field containing a given one and any given finite set
of algebraic numbers.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Matrix

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ}

/-- **The even record datum of the route from the carriers of its names** (for Lemma 14.32): the
carriers, mates, sorts and readers of the datum are those of the names. -/
def EvenDatumCore.ofNames (names_pos : 0 < names.length) {σ : Type} [Fintype σ] [DecidableEq σ]
    (F : CodeFamily σ) {n : ℕ} (sort : Fin (n + 2) → σ) {k : ℕ} (R : F.SlotResolution sort k)
    (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s))
    (cross_algebraic : ∀ s t x y, IsAlgebraic ℚ (F.cross s t x y))
    (ι_algebraic : ∀ x i, IsAlgebraic ℚ (R.ι x i))
    (N : ∀ i : Fin names.length, NameCarriers F (dimOf names[i]))
    (carrier_algebraic : ∀ i o s u v, IsAlgebraic ℚ (((N i).carrier o).pass s u v))
    (reader_algebraic : ∀ i o x u v, IsAlgebraic ℚ (((N i).reader o).proj x u v))
    (coupons : ℕ) (couponWords : Fin coupons → Word × Word) (couponTable : Fin coupons → List ℕ → List ℕ → K')
    (table_algebraic : ∀ x, IsAlgebraic ℚ (e x)) (A : RangeActuals R) : EvenDatumCore K' e names dimOf where
  names_pos := names_pos
  sorts := σ
  family := F
  frameSize := n
  sort := sort
  rank := k
  resolution := R
  full := full
  cross_algebraic := cross_algebraic
  ι_algebraic := ι_algebraic
  carrier i o := (N i).carrier o
  mate i := (N i).mate
  letterSort i o := (N i).sort o
  reader i o := (N i).reader o
  sortMate i := (N i).sameSort
  cupLaw i := (N i).cupLaw
  carrier_algebraic := carrier_algebraic
  reader_algebraic := reader_algebraic
  coupons := coupons
  couponWords := couponWords
  couponTable := couponTable
  table_algebraic := table_algebraic
  actuals := A

namespace EvenDatumCore

/-- The datum letters read as lines: the orientations of the names read as lines (Lemma 13.23). -/
def nameIsLine {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ}
    (N : ∀ i : Fin names.length, NameCarriers F (dimOf names[i])) (j : Fin (2 * names.length)) : Prop :=
  (N (nameOf j)).isLine (orientOf j)

end EvenDatumCore

end SymPlGH.Record.Direct
