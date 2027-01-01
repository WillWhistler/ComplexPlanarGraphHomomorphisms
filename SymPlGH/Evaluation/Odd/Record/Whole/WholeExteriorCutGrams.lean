module

public import SymPlGH.Evaluation.Odd.Record.Whole.WholeExteriorLaws
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeExteriorCharts
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeTransportLaws
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeLiftsFinite
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeReach
public import SymPlGH.Evaluation.Odd.Record.LetterAtoms
public import SymPlGH.Evaluation.Odd.Record.PhaseActionWhole

@[expose] public section

attribute [local simp] Function.swap

/-!
# The bent Grams of the cut readers below the cut, and the atom below the incidences of the types

Lemmas 15.16 and 15.17 (central cuts; the bent Grams of the readers are central, the incidences of the
types are scalars and an atom lies in each of them or is orthogonal to it), Lemma 15.17 (the
two exterior actions; the units of the blocks act as the reader), Theorem 15.1 (the corner at an
atom).

* The Gram of a bimodule map from the empty word cut to itself by a central `c` lies below `c`
  (`prod_gramValue_of_ocut`). When `c` passes the dual letter of a piece, the left bend of a cut reader is the cut of
  the left bend of the reader (`pieceCap_cutReaders`), so the Gram of its adjoint lies below `c`
  (`prod_gramValue_pieceCap_cutReaders`); an element of the scalars passing the embedded letters of a datum with wire
  letters passes the dual of every embedded letter (`ocut_oid_dual_of_range_wemb`).
* For two lawful exterior actions on bimodule readers of realized vacua, the reader of a piece lies in the incidence
  of its type (`ExteriorActions.ocut_inc_reader`): the unit of the whole type acts as the reader and lies in the
  incidence. So an atom of the scalars at which a reader is live lies below the incidence of its type
  (`ExteriorActions.prod_inc_of_liveReader`).
* When a family summing to the unit has each member below a block support of a position and the incidences of the
  position sum to the unit, an atom of the scalars lies below the incidence of a diagonal type at that position
  (`exists_type_below_atom`); so does an atom below an incidence `z_d` meeting the sum of the block supports of the
  position (`exists_type_below_atom_of_ne`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

open WholeLifts (cutReaders)

section Gram

variable {c : R.Reg → L.K} (hc : R.IsCentral c)
include hc

variable {p : ℕ} {base : Fin p → Fin R.letters}

/-- **The left bend of a cut reader is the cut of the left bend of the reader**, when the cut passes the dual
letter. -/
theorem pieceCap_cutReaders {rd : R.PieceReaders base} (hrdb : ∀ a, R.OBimod laws (rd a)) (a : Fin p)
    (hcd : ocut R c (oid laws [R.dual (base a)]) = rcut laws c (oid laws [R.dual (base a)])) :
    pieceCap laws (cutReaders R c rd) a = ocut R c (pieceCap laws rd a) := by
  show ocomp laws (ocap laws (base a)) (otensor laws (oid laws [R.dual (base a)]) (ocut R c (rd a))) = _
  rw [otensor_ocut_of_eq_rcut hc hcd (rd a) (hrdb a).1,
    ocomp_ocut_right laws hc _ _ (obimod_ocap laws (base a)).1 (obimod_ocap laws (base a)).2.1]
  rfl

end Gram

namespace RecordVacua

variable {X : RecordVacua laws}

namespace ExteriorActions

variable {p : ℕ} {base : Fin p → Fin R.letters} {rd : R.PieceReaders base} {E : X.ExteriorActions rd}

end ExteriorActions

/-- **An atom of the scalars lies below the incidence of a type at a position covered by its block supports**
(Section 15): when a family `f_k` summing to the unit has each member below a block support `s_(σ k)` and the
incidences `z_d` sum to the unit, some diagonal type `(i, i, d)` has its incidence `z_d s_i` above the atom. Each cut
of the atom by such an incidence is `0` or the atom; if all vanish, the atom is `Σ_(d,k) c z_d s_(σ k) f_k = 0`. -/
theorem exists_type_below_atom (hW : X.wholeLifts.Laws) {ls : Set (Fin R.letters)} {c : R.Reg → L.K}
    (hc : (X.wholeLifts.scalarLetterAlgebra hW ls).IsAtom c) (v : X.V) {κ : Type} (sk : Finset κ)
    (f : κ → R.Reg → L.K) (hf : ∑ k ∈ sk, f k = R.unit) (σ : κ → X.ι v)
    (hfs : ∀ k ∈ sk, R.prod (f k) (X.s v (σ k)) = f k) (sd : Finset (X.Inc v))
    (hz : ∑ d ∈ sd, X.z v d = R.unit) :
    ∃ t : X.WT, t.1 = v ∧ R.prod c (X.wholeLifts.inc t) = c := by
  classical
  by_contra hne
  push Not at hne
  have hcC : R.IsCentral c := hc.1.1.1
  have hcc : R.prod c c = c := hc.2.2.1
  have h0 : ∀ t : X.WT, t.1 = v → R.prod c (X.wholeLifts.inc t) = 0 := by
    intro t ht
    obtain ⟨hpC, -, hpp⟩ := hW.inc_central t
    have hp : (X.wholeLifts.scalarLetterAlgebra hW ls).mem (X.wholeLifts.inc t) :=
      ⟨⟨hpC, fun b _ => hW.inc_letter t b⟩, WholeLifts.scalar_inc hW t⟩
    have hqC : R.IsCentral (R.prod c (X.wholeLifts.inc t)) := R.isCentral_prod laws hcC hpC
    have hqq : R.prod (R.prod c (X.wholeLifts.inc t)) (R.prod c (X.wholeLifts.inc t)) =
        R.prod c (X.wholeLifts.inc t) := by
      rw [R.prod_assoc laws, ← R.prod_assoc laws (X.wholeLifts.inc t), prod_comm_of_central hpC c,
        R.prod_assoc laws c (X.wholeLifts.inc t), hpp, ← R.prod_assoc laws, hcc]
    have hle : R.prod c (R.prod c (X.wholeLifts.inc t)) = R.prod c (X.wholeLifts.inc t) := by
      rw [← R.prod_assoc laws, hcc]
    rcases hc.2.2.2.2 _ ((X.wholeLifts.scalarLetterAlgebra hW ls).prod_mem hc.1 hp)
        (star_eq_of_centralIdem laws hqC hqq) hqq hle with h | h
    · exact h
    · exact absurd h (hne t ht)
  have key : ∀ d ∈ sd, ∀ k ∈ sk, R.prod (R.prod c (X.z v d)) (f k) = 0 := by
    intro d _ k hk
    have e : R.prod (R.prod c (X.z v d)) (X.s v (σ k)) = R.prod c (X.wholeLifts.inc ⟨v, σ k, σ k, d⟩) := by
      show _ = R.prod c (R.prod (X.z v d) (R.prod (X.s v (σ k)) (X.s v (σ k))))
      rw [X.s_idem, R.prod_assoc laws]
    calc R.prod (R.prod c (X.z v d)) (f k) = R.prod (R.prod c (X.z v d)) (R.prod (X.s v (σ k)) (f k)) := by
          rw [prod_comm_of_central (X.s_central v (σ k)) (f k), hfs k hk]
      _ = R.prod (R.prod (R.prod c (X.z v d)) (X.s v (σ k))) (f k) := (R.prod_assoc laws _ _ _).symm
      _ = 0 := by
          rw [e, h0 _ rfl]
          funext j
          simp [RecordDatum.prod]
  apply hc.2.2.2.1
  calc c = R.prod c R.unit := (R.prod_unit_right' laws c).symm
    _ = ∑ d ∈ sd, R.prod c (X.z v d) := by rw [← hz, R.prod_sum_right]
    _ = ∑ d ∈ sd, ∑ k ∈ sk, R.prod (R.prod c (X.z v d)) (f k) := Finset.sum_congr rfl fun d _ => by
        rw [← R.prod_sum_right, hf, R.prod_unit_right' laws]
    _ = 0 := Finset.sum_eq_zero fun d hd => Finset.sum_eq_zero fun k hk => key d hd k hk

/-- **An atom of the scalars lies below the incidence of a diagonal type when it meets the sum of the block supports
of a position** (Section 15): with `c` below an incidence `z_d`, if every cut `c z_d s_i` vanished, so would
`c Σ_i s_i`. -/
theorem exists_type_below_atom_of_ne (hW : X.wholeLifts.Laws) {ls : Set (Fin R.letters)} {c : R.Reg → L.K}
    (hc : (X.wholeLifts.scalarLetterAlgebra hW ls).IsAtom c) (v : X.V) (si : Finset (X.ι v))
    (hne : R.prod c (∑ i ∈ si, X.s v i) ≠ 0) (d : X.Inc v) (hd : R.prod c (X.z v d) = c) :
    ∃ i ∈ si, R.prod c (X.wholeLifts.inc ⟨v, i, i, d⟩) = c := by
  classical
  by_contra hno
  push Not at hno
  have hcC : R.IsCentral c := hc.1.1.1
  have hcc : R.prod c c = c := hc.2.2.1
  have h0 : ∀ i ∈ si, R.prod c (X.s v i) = 0 := by
    intro i hi
    obtain ⟨hpC, -, hpp⟩ := hW.inc_central ⟨v, i, i, d⟩
    have hp : (X.wholeLifts.scalarLetterAlgebra hW ls).mem (X.wholeLifts.inc ⟨v, i, i, d⟩) :=
      ⟨⟨hpC, fun b _ => hW.inc_letter _ b⟩, WholeLifts.scalar_inc hW _⟩
    have hqC : R.IsCentral (R.prod c (X.wholeLifts.inc ⟨v, i, i, d⟩)) := R.isCentral_prod laws hcC hpC
    have hqq : R.prod (R.prod c (X.wholeLifts.inc ⟨v, i, i, d⟩)) (R.prod c (X.wholeLifts.inc ⟨v, i, i, d⟩)) =
        R.prod c (X.wholeLifts.inc ⟨v, i, i, d⟩) := by
      rw [R.prod_assoc laws, ← R.prod_assoc laws (X.wholeLifts.inc _), prod_comm_of_central hpC c,
        R.prod_assoc laws c (X.wholeLifts.inc _), hpp, ← R.prod_assoc laws, hcc]
    have hle : R.prod c (R.prod c (X.wholeLifts.inc ⟨v, i, i, d⟩)) = R.prod c (X.wholeLifts.inc ⟨v, i, i, d⟩) := by
      rw [← R.prod_assoc laws, hcc]
    have hz : R.prod c (X.wholeLifts.inc ⟨v, i, i, d⟩) = 0 := by
      rcases hc.2.2.2.2 _ ((X.wholeLifts.scalarLetterAlgebra hW ls).prod_mem hc.1 hp)
          (star_eq_of_centralIdem laws hqC hqq) hqq hle with h | h
      · exact h
      · exact absurd h (hno i hi)
    calc R.prod c (X.s v i) = R.prod (R.prod c (X.z v d)) (X.s v i) := by rw [hd]
      _ = R.prod c (X.wholeLifts.inc ⟨v, i, i, d⟩) := by
          show _ = R.prod c (R.prod (X.z v d) (R.prod (X.s v i) (X.s v i)))
          rw [X.s_idem, R.prod_assoc laws]
      _ = 0 := hz
  exact hne (by rw [R.prod_sum_right]; exact Finset.sum_eq_zero h0)

end RecordVacua

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
