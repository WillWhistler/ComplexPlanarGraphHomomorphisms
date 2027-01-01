module

public import SymPlGH.Evaluation.Odd.Record.Atom.AtomSetup
public import SymPlGH.Evaluation.Odd.Record.Atom.AtomLetterFibre
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeTransportLaws
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeActionLinear
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeStructural
public import SymPlGH.Evaluation.Odd.Record.DatumExpect

/-!
# Lemma 15.16(c): a central projection with scalar closed diagrams gives a scalar calculus

The objects of grade zero are the whole types of the whole lifts `W` and the words in a finite family `ty` of
them; their maps are the neutral maps: maps of words that commute with the two actions of the numberings and that
every whole type passes. Let `e` be a nonzero projection of the scalar algebra (a central element acting alike on
both sides of every whole type) on which the closed diagrams are scalars: every neutral map of the empty word, cut by
`e`, is a multiple of `e` (`ClosedScalarsAt`). No minimality of `e` is assumed.

* `isAtom_of_closedScalarsAt`: such an `e` is an atom of the scalar algebra: a projection `z` of the scalar algebra
  below `e` gives the closed diagram `z`, which is a multiple of `e`, so `z` is `0` or `e`;
* `closedScalarsDatum`: the datum of the category of the words of `ty` cut by `e`;
* `unit_scalar_of_closedScalarsAt`: in the category of the words cut by `e` every endomorphism of the unit is a scalar;
* `pairSetupOfClosedScalars`, `nonempty_pairSetup_of_closedScalarsAt`: the words cut by `e`, with the linear
  combinations of the neutral maps, are a scalar calculus: symmetric passages, cups with the snake equations, and
  scalar closed diagrams, the hypotheses of Theorem 13.32(a);
* `exists_unitarySuperFibre_of_closedScalarsAt`: so the ranges have signed coordinates at `e`: a faithful unitary
  symmetric functor into super Hilbert spaces with ordinary cups;
* `exists_atomChart_of_closedScalarsAt`: in these coordinates the algebra of each piece of the family is a matrix
  superalgebra, with the even indices first.

The library states the same at an atom `e` when the field splits the scalar algebra
(`AtomWord.exists_unitarySuperFibre`); here the only hypothesis on `e` is that of the paper.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.GradeZero

open CategoryTheory MonoidalCategory Idempotents Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.RecordDatum SymPlGH.Evaluation.Odd.Record.RecordDatum.WholeLifts
open SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.Evaluation.Symmetric
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Sharp
  SymPlGH.Decision.Spaces.Pair SymPlGH.Tensor.Symmetry

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal CompactOpening.karoubi_monoidal_preadditive
  CompactOpening.karoubi_monoidal_linear IdempotentCompletion.symmetric

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- **The closed diagrams are scalars on `e`**: every neutral map of the empty word (a closed diagram of maps
commuting with the two actions of the numberings and with the passages of the whole types), cut by `e`, is a
multiple of `e`. -/
def ClosedScalarsAt (W : R.WholeLifts laws) (e : R.Reg → L.K) : Prop :=
  ∀ g : R.OMap [] [], W.NeutralMap (U := []) (U' := []) g →
    ∃ c : L.K, ocut R e g = c • ocut R e (oid laws [])

variable {W : R.WholeLifts laws}

/-- **A nonzero projection of the scalar algebra on which the closed diagrams are scalars is an atom**: a
projection `z` of the scalar algebra below `e` is the closed diagram `z · 1`, a multiple `c e` of `e`; then
`c² = c`, so `z = 0` or `z = e`. -/
theorem isAtom_of_closedScalarsAt (hW : W.Laws) {e : R.Reg → L.K} (hS : W.Scalar e) (hstar : R.star e = e)
    (hidem : R.prod e e = e) (hne : e ≠ 0) (hcl : ClosedScalarsAt W e) : W.IsAtom e := by
  refine ⟨hS, hstar, hidem, hne, fun z hz _ hzz hez => ?_⟩
  have hn : W.NeutralMap (U := []) (U' := []) (ocut R z (oid laws [])) :=
    neutralMap_ocut hW hz (neutralMap_projWord hW [])
  obtain ⟨c, hc⟩ := hcl _ hn
  have key : ocut R (R.prod e z) (oid laws ([] : List (Fin R.letters))) = ocut R (c • e) (oid laws []) := by
    rw [← ocut_ocut laws, ocut_smul_left]
    exact hc
  have hzc : z = c • e := by
    rw [← hez]
    exact ocut_oid_nil_injective (laws := laws) key
  have hcc : (c * c - c) • e = 0 := by
    have h2 : R.prod (c • e) (c • e) = c • e := by rw [← hzc]; exact hzz
    rw [R.prod_smul_left, R.prod_smul_right, hidem, smul_smul] at h2
    rw [sub_smul, h2, sub_self]
  rcases smul_eq_zero.mp hcc with h | h
  · have : c * (c - 1) = 0 := by rw [mul_sub, mul_one]; exact h
    rcases mul_eq_zero.mp this with h0 | h1
    · left; rw [hzc, h0, zero_smul]
    · right; rw [hzc, sub_eq_zero.mp h1, one_smul]
  · exact absurd h hne

/-- **The category of the words of a family of whole types cut by `e`**, for a nonzero projection `e` of the scalar
algebra on which the closed diagrams are scalars. -/
def closedScalarsDatum (hW : W.Laws) {p : ℕ} (ty : Fin p → W.T) {e : R.Reg → L.K} (hS : W.Scalar e)
    (hstar : R.star e = e) (hidem : R.prod e e = e) (hne : e ≠ 0) (hcl : ClosedScalarsAt W e) : AtomDatum laws where
  W := W
  hW := hW
  p := p
  ty := ty
  ev := e
  hev := isAtom_of_closedScalarsAt hW hS hstar hidem hne hcl

section Datum

variable {D : AtomDatum laws} (hcl : ClosedScalarsAt D.W D.ev)

include hcl in
/-- **The endomorphisms of the unit are scalars** in the category of the words cut by `e`. -/
theorem unit_scalar_of_closedScalarsAt (f : 𝟙_ (AtomWord laws D) ⟶ 𝟙_ (AtomWord laws D)) :
    ∃ c : ℂ, f = c • 𝟙 _ := by
  obtain ⟨f, hf⟩ := f
  suffices h : ∃ c : ℂ, f = c • D.rd (D.idm []) (D.at_idm []) by
    obtain ⟨c, hc⟩ := h
    exact ⟨c, Subtype.ext hc⟩
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g, hg, rfl⟩ := hx
    obtain ⟨c, hc⟩ := hcl g hg.1
    have hgc : g = c • D.idm [] := by
      rw [← hg.2]
      exact hc
    refine ⟨L.complexEmbedding c, ?_⟩
    rw [AtomDatum.rd_congr hgc hg (AtomDatum.at_smul c (D.at_idm [])), AtomDatum.rd_smul]
  | zero => exact ⟨0, by rw [zero_smul]⟩
  | add x y _ _ h1 h2 =>
    obtain ⟨c1, hc1⟩ := h1
    obtain ⟨c2, hc2⟩ := h2
    exact ⟨c1 + c2, by rw [hc1, hc2, add_smul]⟩
  | smul c x _ h1 =>
    obtain ⟨c1, hc1⟩ := h1
    exact ⟨c * c1, by rw [hc1, smul_smul]⟩

include hcl in
/-- **The words cut by `e` are a scalar calculus** (Lemma 15.16(c)): the pieces are central letters, with the
symmetric passages of the whole types, self-dual by the cups of their algebras with the snake equations, with
faithful positive traces and finite-dimensional maps, a nonzero unit, and scalar closed diagrams. -/
def pairSetupOfClosedScalars :
    PairSetup (AtomWord.monoidalDagger (D := D)) (fun a : Fin D.p => AtomWord.letter (D := D) a) where
  Z := AtomWord.centralLetters
  Q := AtomWord.centralDuals
  rows := AtomWord.rowState
  fin := AtomWord.finiteDimensional
  ne := AtomWord.unit_ne_zero
  hcu f _ := unit_scalar_of_closedScalarsAt hcl f

include hcl in
/-- The unitary super fibre of the words cut by `e`. -/
theorem exists_unitarySuperFibre_of_closedScalars :
    Nonempty (UnitarySuperFibre (AtomWord.Ranges D) (AtomWord.rangesDagger D)) :=
  (pairSetupOfClosedScalars hcl).exists_unitarySuperFibre_of_units (fun b => AtomWord.unit b)
    (fun b => AtomWord.isCentral_all (U := .empty) (W := .letter b) (AtomWord.unit b)) AtomWord.letter_zero_of_unit

end Datum

section Category

variable (hW : W.Laws) {p : ℕ} (ty : Fin p → W.T) {e : R.Reg → L.K} (hS : W.Scalar e)
  (hstar : R.star e = e) (hidem : R.prod e e = e) (hne : e ≠ 0) (hcl : ClosedScalarsAt W e)

/-- The datum of the category cut by `e`. -/
local notation "Dt" => closedScalarsDatum hW ty hS hstar hidem hne hcl

/-- **Lemma 15.16(c), the scalar calculus**: for a nonzero projection `e` of the scalar algebra on which the closed
diagrams of the neutral maps are scalars, the words of the family cut by `e`, with the linear combinations of the
neutral maps, carry the data of a scalar calculus: symmetric passages, self-dual pieces with the snake equations,
faithful positive traces, finite-dimensional maps, a nonzero unit and scalar endomorphisms of the unit. -/
theorem nonempty_pairSetup_of_closedScalarsAt :
    Nonempty (PairSetup (AtomWord.monoidalDagger (D := Dt)) (fun a : Fin p => AtomWord.letter (D := Dt) a)) :=
  ⟨pairSetupOfClosedScalars (D := Dt) hcl⟩

/-- **Lemma 15.16(c), signed coordinates at `e`**: for a nonzero projection `e` of the scalar algebra on which the
closed diagrams of the neutral maps are scalars, the ranges of the words of the family cut by `e` have a faithful
unitary symmetric functor into super Hilbert spaces with ordinary positive cups. -/
theorem exists_unitarySuperFibre_of_closedScalarsAt :
    Nonempty (UnitarySuperFibre (AtomWord.Ranges (Dt)) (AtomWord.rangesDagger (Dt))) :=
  exists_unitarySuperFibre_of_closedScalars (D := Dt) hcl

/-- **Lemma 15.16(c), the algebras of the pieces in signed coordinates**: in signed coordinates at `e`, the algebra
of a piece of the family whose loop support contains `e` is the matrix superalgebra of its dimension `b`, with
`(b + t) / 2` even indices first, where `t` is the difference of the even and odd dimensions and `t²` is the trace of
its parity. -/
theorem exists_atomChart_of_closedScalarsAt (a : Fin p) (hinc : R.prod e (W.inc (ty a)) = e) :
    ∃ ω : UnitarySuperFibre (AtomWord.Ranges (Dt)) (AtomWord.rangesDagger (Dt)),
      ∃ t : ℕ, t ≤ W.dim (ty a) ∧ Even (W.dim (ty a) + t) ∧
        (ω.γ (AtomWord.XR (Dt) [a])).trace = (t : ℂ) ^ 2 ∧
        Nonempty (AtomWord.AtomChart ω a (AtomWord.evenFirst (W.dim (ty a)) t)) := by
  obtain ⟨ω⟩ := exists_unitarySuperFibre_of_closedScalarsAt hW ty hS hstar hidem hne hcl
  exact ⟨ω, AtomWord.exists_atomChart (ω := ω) a hinc⟩

end Category

end SymPlGH.Paper.GradeZero
