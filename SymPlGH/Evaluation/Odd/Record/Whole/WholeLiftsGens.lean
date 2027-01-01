module

public import SymPlGH.Evaluation.Odd.Record.Whole.WholeLiftsFinite

/-!
# The generators of the whole lifts

Lemmas 13.28, 15.16 and 15.17.

The maps of the whole lifts (the range projections, products, units, passages and crossings of the whole types with
their adjoints, the readers of the pieces, and the charts with their adjoints) are taken as generators with no free legs
(`WholeLifts.LiftGen`). Over these generators the whole lifts are actual (`WholeLifts.actual_gens`), and the
generators are realized physically in a frame when each of these maps is (`WholeLifts.PhysicalWhole`,
`WholeLifts.physicalGens`).

More generators give more maps physical at fixed leg values (`PinHolds.mono`, `WholeLifts.Actual.mono`). Over the
generators of the whole lifts with further generators (`LegGens.sup`) the whole lifts stay actual
(`WholeLifts.actual_gens_sup`), and the union is realized physically when the maps of the whole lifts and the further
generators are (`PhysicalGens.sup`, `WholeLifts.physicalGens_sup`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix Shape SymPlGH.TwoSorted SymPlGH.Decision.Spaces
open PlanarCounting.Statement (ExactFieldPresentation)

section Union

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {q : ℕ}

local notation "⟦" s "⟧" => Idx R.Reg R.letterDim s

/-- **The union of two sets of generators with free code legs.** -/
def LegGens.sup (X Y : LegGens R q) : LegGens R q := fun T => X T ∨ Y T

/-- **More generators give more maps physical at fixed leg values.** -/
theorem PinHolds.mono {CL : RecordCodeLegs R laws q} {X Y : LegGens R q}
    (hXY : ∀ {m : ℕ} {s t : Shape R.letters} (T : (Fin m → Fin q) → Matrix ⟦t⟧ ⟦s⟧ L.K), X T → Y T)
    {s t : Shape R.letters} {M : Matrix ⟦t⟧ ⟦s⟧ L.K} (h : PinHolds CL X M) : PinHolds CL Y M := by
  rcases h with h | ⟨c, m, T, x, hT, rfl⟩
  · exact Or.inl h
  · exact Or.inr ⟨c, m, T, x, hT.mono hXY, rfl⟩

/-- **A union of generators realized physically**: each of the two sets is realized in the frame. -/
theorem PhysicalGens.sup {PF : PhysicalFrame R q} {X Y : LegGens R q} (hX : PhysicalGens PF X)
    (hY : PhysicalGens PF Y) : PhysicalGens PF (LegGens.sup X Y) :=
  fun hT => Or.elim hT hX hY

end Union

namespace RecordDatum

namespace WholeLifts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (W : R.WholeLifts laws) {p : ℕ}
  {base : Fin p → Fin R.letters} {rd : R.PieceReaders base} (Ch : W.LocalCharts rd) (q : ℕ)

local notation "⟦" s "⟧" => Idx R.Reg R.letterDim s

/-- An opened map as a map with no free legs. -/
abbrev noLegs {u v : List (Fin R.letters)} (f : R.OMap u v) :
    (Fin 0 → Fin q) → Matrix ⟦.prod .ref (.word v)⟧ ⟦.prod (.prod .ref .ref) (.word u)⟧ L.K :=
  fun _ => f

/-- **The generators of the whole lifts** (Section 15): the range projections, products, units, passages
and crossings of the whole types with their adjoints, the readers of the pieces, and the charts with their adjoints,
as maps with no free legs. -/
inductive LiftGen : ∀ {m : ℕ} {s t : Shape R.letters}, ((Fin m → Fin q) → Matrix ⟦t⟧ ⟦s⟧ L.K) → Prop
  | proj (t : W.T) : LiftGen (noLegs q (W.proj t))
  | mul (t : W.T) : LiftGen (noLegs q (W.mul t))
  | mulAdj (t : W.T) : LiftGen (noLegs q (oadj laws (W.mul t)))
  | unit (t : W.T) : LiftGen (noLegs q (W.unit t))
  | unitAdj (t : W.T) : LiftGen (noLegs q (oadj laws (W.unit t)))
  | pass (t : W.T) (c : Fin R.letters) : LiftGen (noLegs q (W.pass t c))
  | passAdj (t : W.T) (c : Fin R.letters) : LiftGen (noLegs q (oadj laws (W.pass t c)))
  | cross (t t' : W.T) : LiftGen (noLegs q (W.cross t t'))
  | crossAdj (t t' : W.T) : LiftGen (noLegs q (oadj laws (W.cross t t')))
  | reader (a : Fin p) : LiftGen (noLegs q (rd a))
  | chart (a : Fin p) : LiftGen (noLegs q (Ch.chart a))
  | chartAdj (a : Fin p) : LiftGen (noLegs q (oadj laws (Ch.chart a)))

variable {q} (CL : RecordCodeLegs R laws q)

/-- **The whole lifts are actual over their generators** (Lemmas 13.28 and 15.16): each of their maps is a generator. -/
theorem actual_gens : W.Actual CL (LiftGen W Ch q) Ch where
  proj t := PinHolds.planar0 (PlanarHolds.extra _ (LiftGen.proj t))
  mul t := PinHolds.planar0 (PlanarHolds.extra _ (LiftGen.mul t))
  mul_adj t := PinHolds.planar0 (PlanarHolds.extra _ (LiftGen.mulAdj t))
  unit t := PinHolds.planar0 (PlanarHolds.extra _ (LiftGen.unit t))
  unit_adj t := PinHolds.planar0 (PlanarHolds.extra _ (LiftGen.unitAdj t))
  pass t c := PinHolds.planar0 (PlanarHolds.extra _ (LiftGen.pass t c))
  pass_adj t c := PinHolds.planar0 (PlanarHolds.extra _ (LiftGen.passAdj t c))
  cross t t' := PinHolds.planar0 (PlanarHolds.extra _ (LiftGen.cross t t'))
  cross_adj t t' := PinHolds.planar0 (PlanarHolds.extra _ (LiftGen.crossAdj t t'))
  reader a := PinHolds.planar0 (PlanarHolds.extra _ (LiftGen.reader a))
  chart a := PinHolds.planar0 (PlanarHolds.extra _ (LiftGen.chart a))
  chart_adj a := PinHolds.planar0 (PlanarHolds.extra _ (LiftGen.chartAdj a))

/-- **The whole lifts realized physically in a frame** (Lemmas 17.24 and 15.17): each of their maps, as a map with no
free legs, is realized in the frame. -/
structure PhysicalWhole (PF : PhysicalFrame R q) : Prop where
  proj : ∀ t, PhysHolds PF (noLegs q (W.proj t))
  mul : ∀ t, PhysHolds PF (noLegs q (W.mul t))
  mul_adj : ∀ t, PhysHolds PF (noLegs q (oadj laws (W.mul t)))
  unit : ∀ t, PhysHolds PF (noLegs q (W.unit t))
  unit_adj : ∀ t, PhysHolds PF (noLegs q (oadj laws (W.unit t)))
  pass : ∀ t c, PhysHolds PF (noLegs q (W.pass t c))
  pass_adj : ∀ t c, PhysHolds PF (noLegs q (oadj laws (W.pass t c)))
  cross : ∀ t t', PhysHolds PF (noLegs q (W.cross t t'))
  cross_adj : ∀ t t', PhysHolds PF (noLegs q (oadj laws (W.cross t t')))
  reader : ∀ a, PhysHolds PF (noLegs q (rd a))
  chart : ∀ a, PhysHolds PF (noLegs q (Ch.chart a))
  chart_adj : ∀ a, PhysHolds PF (noLegs q (oadj laws (Ch.chart a)))

/-- **The generators of the whole lifts are realized physically** when each map of the whole lifts is. -/
theorem physicalGens {PF : PhysicalFrame R q} (h : W.PhysicalWhole Ch PF) : PhysicalGens PF (LiftGen W Ch q) := by
  intro m s t T hT
  cases hT with
  | proj t => exact h.proj t
  | mul t => exact h.mul t
  | mulAdj t => exact h.mul_adj t
  | unit t => exact h.unit t
  | unitAdj t => exact h.unit_adj t
  | pass t c => exact h.pass t c
  | passAdj t c => exact h.pass_adj t c
  | cross t t' => exact h.cross t t'
  | crossAdj t t' => exact h.cross_adj t t'
  | reader a => exact h.reader a
  | chart a => exact h.chart a
  | chartAdj a => exact h.chart_adj a

variable {W Ch CL} in
/-- **The whole lifts stay actual over more generators.** -/
theorem Actual.mono {X Y : LegGens R q}
    (hXY : ∀ {m : ℕ} {s t : Shape R.letters} (T : (Fin m → Fin q) → Matrix ⟦t⟧ ⟦s⟧ L.K), X T → Y T)
    (h : W.Actual CL X Ch) : W.Actual CL Y Ch where
  proj t := PinHolds.mono hXY (h.proj t)
  mul t := PinHolds.mono hXY (h.mul t)
  mul_adj t := PinHolds.mono hXY (h.mul_adj t)
  unit t := PinHolds.mono hXY (h.unit t)
  unit_adj t := PinHolds.mono hXY (h.unit_adj t)
  pass t c := PinHolds.mono hXY (h.pass t c)
  pass_adj t c := PinHolds.mono hXY (h.pass_adj t c)
  cross t t' := PinHolds.mono hXY (h.cross t t')
  cross_adj t t' := PinHolds.mono hXY (h.cross_adj t t')
  reader a := PinHolds.mono hXY (h.reader a)
  chart a := PinHolds.mono hXY (h.chart a)
  chart_adj a := PinHolds.mono hXY (h.chart_adj a)

/-- **The whole lifts are actual over their generators with further generators** (Lemmas 13.28 and 15.16). -/
theorem actual_gens_sup (Y : LegGens R q) : W.Actual CL (LegGens.sup (LiftGen W Ch q) Y) Ch :=
  (W.actual_gens Ch CL).mono fun _ => Or.inl

/-- **The generators of the whole lifts with further generators are realized physically** (Lemmas 17.24 and 15.17)
when each map of the whole lifts is and the further generators are. -/
theorem physicalGens_sup {PF : PhysicalFrame R q} (h : W.PhysicalWhole Ch PF) {Y : LegGens R q}
    (hY : PhysicalGens PF Y) : PhysicalGens PF (LegGens.sup (LiftGen W Ch q) Y) :=
  PhysicalGens.sup (X := LiftGen W Ch q) (fun hT => W.physicalGens Ch h hT) hY

end WholeLifts

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
