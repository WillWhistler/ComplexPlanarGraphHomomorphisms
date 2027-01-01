module

public import SymPlGH.Evaluation.Odd.Record.Piece.PieceDual
public import SymPlGH.Evaluation.Odd.Record.WeightFaithful
public import SymPlGH.Evaluation.Odd.Record.TransportPasses
public import SymPlGH.Evaluation.Odd.Record.Cut.CutPassExpands
public import SymPlGH.Evaluation.Odd.Record.PhaseMemberAlgebra
public import SymPlGH.Evaluation.Odd.Record.RecordFamily

/-!
# The slot duality at the copy of a component

Lemma 15.17 (the action of a point of the opened code on a pair is an orthogonal projection;
the projections of the distinct points sum to the identity; the mate on the dual pair is the bend through
the cup of the pair), Theorem 15.20, Lemma 13.19, Section 13 (`Θ_i = ∑ₓ R(h_(i,x)) ⊗ E_x`).

The readers of a record datum read points (`ReaderPoints`): on each letter a family of opened point readers `ρ̂_x`
and the coordinate idempotents `h(ι,x)` of the slots at the points, central, orthogonal and complete in each slot
and at each point, with `Θ_ι = ∑ₓ h(ι,x) ρ̂_x`; the mate of a point reader is the point reader of the dual point on the
dual letter, and the coordinate idempotents pass the point readers of the dual letter.

At a component reading one point at each slot (`ReaderPoints.CopyPure`: every `e h(ι,x)` is `0` or `e`), the slots
and the points correspond by a bijection, its copy `u_e` (`ReaderPoints.copy`). The cut reader at a slot is then the
cut point reader of its point, `e Θ_ι = e ρ̂_{u_e ι}` (`ocut_oreader_copy`), and since the mate swaps the left and the
right cut, `e mate(Θ_ι) = e ρ̂^∨_{(u_e ι)^∨}`: the cut mate is the cut reader of the slot `π_e ι = u_e⁻¹ (u_e ι)^∨` of
the dual letter (`ReaderPoints.pi`, `ocut_oreader_pi`). This is a duality of the reader slots at the copy-pure
components (`VerificationInput.copyDualPieces`, through `DualPieceData.ofSlotDuality`), an involution
(`ReaderPoints.slotDualityInvolutive`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- The cut of a finite sum of maps is the sum of the cuts. -/
theorem ocut_sum {ι : Type} {u v : List (Fin R.letters)} (z : R.Reg → L.K) (s : Finset ι) (f : ι → R.OMap u v) :
    ocut R z (∑ i ∈ s, f i) = ∑ i ∈ s, ocut R z (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, ocut_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ocut_add, ih]

variable (R) in
/-- **The points read by the readers** (Lemmas 15.17, 13.19 and 13.23): on each letter the points of the code
read on it, their opened point readers and the coordinate idempotents of the slots at the points; the reader of a slot
is the sum of the point readers cut by its coordinate idempotents, and its mate is the sum of the point readers of the
dual points on the dual letter cut by the same idempotents (`mateLetter_sum_ocut`). -/
structure ReaderPoints where
  Pt : Fin R.letters → Type
  [fin : ∀ a, Fintype (Pt a)]
  [dec : ∀ a, DecidableEq (Pt a)]
  ptReader : ∀ a, Pt a → R.OMap [a] [a]
  coord : ∀ a, Fin (R.readerCount a) → Pt a → R.Reg → L.K
  coord_central : ∀ a i x, R.IsCentral (coord a i x)
  coord_slot_orth : ∀ a i x x', x ≠ x' → R.prod (coord a i x) (coord a i x') = 0
  coord_slot_sum : ∀ a i, ∑ x, coord a i x = R.unit
  coord_point_orth : ∀ a i i' x, i ≠ i' → R.prod (coord a i x) (coord a i' x) = 0
  coord_point_sum : ∀ a x, ∑ i, coord a i x = R.unit
  reader_eq : ∀ a i, oreader laws a i = ∑ x, ocut R (coord a i x) (ptReader a x)
  dualPt : ∀ a, Pt a ≃ Pt (R.dual a)
  dualPt_dualPt : ∀ a x, HEq (dualPt (R.dual a) (dualPt a x)) x
  mate_reader_eq : ∀ a i, mateLetter laws a (oreader laws a i) =
    ∑ x, ocut R (coord a i x) (ptReader (R.dual a) (dualPt a x))
  dual_dual : ∀ a, R.dual (R.dual a) = a
  count_dual : ∀ a, R.readerCount (R.dual a) = R.readerCount a

attribute [instance] ReaderPoints.fin ReaderPoints.dec

namespace ReaderPoints

variable {laws} (P : R.ReaderPoints laws)

/-- **A component reading one point at each slot**: a nonzero central idempotent on which every coordinate idempotent
is `0` or the component. -/
def CopyPure (e : R.Reg → L.K) : Prop :=
  R.IsCentral e ∧ R.prod e e = e ∧ e ≠ 0 ∧ ∀ a i x, R.prod e (P.coord a i x) = 0 ∨ R.prod e (P.coord a i x) = e

variable {P}

/-- If `e c = e` and `e c' = e` for a pure copy `e`, then `e (c c') = e`. -/
theorem prod_prod_coord {e : R.Reg → L.K} (he : P.CopyPure e) {c c' : R.Reg → L.K}
    (h1 : R.prod e c = e) (h2 : R.prod e c' = e) : R.prod e (R.prod c c') = e := by
  have _hee := he.2.1
  calc R.prod e (R.prod c c') = R.prod (R.prod e c) c' := (R.prod_assoc laws e c c').symm
    _ = e := by rw [h1, h2]

/-- Every reader of a pure copy has a point. -/
theorem exists_pt {e : R.Reg → L.K} (he : P.CopyPure e) (a : Fin R.letters) (i : Fin (R.readerCount a)) :
    ∃ x, R.prod e (P.coord a i x) = e := by
  classical
  have hsum : ∑ x, R.prod e (P.coord a i x) = e := by
    rw [← R.prod_sum_right, P.coord_slot_sum, R.prod_unit_right' laws]
  by_contra hno
  apply he.2.2.1
  rw [← hsum]
  exact Finset.sum_eq_zero fun x _ => (he.2.2.2 a i x).resolve_right fun h => hno ⟨x, h⟩

/-- The point of a reader of a pure copy is unique. -/
theorem pt_unique {e : R.Reg → L.K} (he : P.CopyPure e) {a : Fin R.letters} {i : Fin (R.readerCount a)}
    {x x' : P.Pt a} (h : R.prod e (P.coord a i x) = e) (h' : R.prod e (P.coord a i x') = e) : x = x' := by
  by_contra hne
  apply he.2.2.1
  rw [← prod_prod_coord he h h', P.coord_slot_orth a i x x' hne, R.prod_zero_right']

/-- The slot of a point of a pure copy is unique. -/
theorem slot_unique {e : R.Reg → L.K} (he : P.CopyPure e) {a : Fin R.letters} {i i' : Fin (R.readerCount a)}
    {x : P.Pt a} (h : R.prod e (P.coord a i x) = e) (h' : R.prod e (P.coord a i' x) = e) : i = i' := by
  by_contra hne
  apply he.2.2.1
  rw [← prod_prod_coord he h h', P.coord_point_orth a i i' x hne, R.prod_zero_right']

/-- Every point of a pure copy has a slot. -/
theorem exists_slot_of_pt {e : R.Reg → L.K} (he : P.CopyPure e) (a : Fin R.letters) (x : P.Pt a) :
    ∃ i, R.prod e (P.coord a i x) = e := by
  classical
  have hsum : ∑ i, R.prod e (P.coord a i x) = e := by
    rw [← R.prod_sum_right, P.coord_point_sum, R.prod_unit_right' laws]
  by_contra hno
  apply he.2.2.1
  rw [← hsum]
  exact Finset.sum_eq_zero fun i _ => (he.2.2.2 a i x).resolve_right fun h => hno ⟨i, h⟩

variable (laws) in
/-- The point read at a slot by a copy-pure component. -/
def copyPt {e : R.Reg → L.K} (he : P.CopyPure e) (a : Fin R.letters) (i : Fin (R.readerCount a)) : P.Pt a :=
  (exists_pt he a i).choose

/-- The product of a pure copy `e` with the coordinate at its copy point is `e`. -/
theorem copyPt_spec {e : R.Reg → L.K} (he : P.CopyPure e) (a : Fin R.letters) (i : Fin (R.readerCount a)) :
    R.prod e (P.coord a i (copyPt laws he a i)) = e :=
  (exists_pt he a i).choose_spec

variable (laws) in
/-- **The copy of a component**: the bijection of the slots of a letter with the points read at them. -/
def copy {e : R.Reg → L.K} (he : P.CopyPure e) (a : Fin R.letters) : Fin (R.readerCount a) ≃ P.Pt a :=
  Equiv.ofBijective (copyPt laws he a)
    ⟨fun i i' h => slot_unique he (copyPt_spec he a i) (h ▸ copyPt_spec he a i'),
      fun x => by
        obtain ⟨i, hi⟩ := exists_slot_of_pt he a x
        exact ⟨i, pt_unique he (copyPt_spec he a i) hi⟩⟩

open Classical in
variable (laws) (P) in
/-- **The slot duality**: at a copy-pure component `e` the slot `u_e⁻¹ (u_e ι)^∨` of the dual letter, the copy
permutation of the text; elsewhere the identity of the slot numbers. -/
def pi (e : R.Reg → L.K) (a : Fin R.letters) : Fin (R.readerCount a) ≃ Fin (R.readerCount (R.dual a)) :=
  if he : P.CopyPure e then (copy laws he a).trans ((P.dualPt a).trans (copy laws he (R.dual a)).symm)
  else finCongr (P.count_dual a).symm

end ReaderPoints

end RecordDatum

namespace VerificationInput

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (I : VerificationInput R laws)

end VerificationInput

end SymPlGH.Evaluation.Odd.Record
