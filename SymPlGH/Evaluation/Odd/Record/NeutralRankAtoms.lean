module

public import SymPlGH.Evaluation.Odd.Record.NeutralTraceLaw
public import SymPlGH.Evaluation.Odd.Record.PhaseActionAtoms
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeReach
public import SymPlGH.Evaluation.Odd.Record.RecordFamily

/-!
# The dimension law at the atoms of the whole lifts and the rank of an actual idempotent there

Lemma 15.24 (the dimension of a neutral object of verifying dimension `l` over `e` is `l dim(e R)`; the two
realisations on the corner), Lemma 15.17.

At the member of the whole lifts at an atom `e` (`WholeLifts.atomMember`), given the trace law of the range projections
of the whole types below their incidence (`tr (p proj_t) = (dim t)^2 dim(p R)` at the unit for every central `p ≤ inc
t`, the whole-lift trace law at the standard bends):

* `WholeLifts.trace_atUnit_id_atomMember`: **the dimension law at the letters**: `tr 1_a = (dim S_a)^2 dim(e R)` at
  the unit for every piece `a`. The atom lies in the incidence of the type of `a` or is orthogonal to it
  (`atom_inc_cases`); orthogonal, the identity of `a` vanishes, against the fibre reading it as the identity of a
  nonzero space; inside, it is the trace law at `p = e`, the reading giving `dim S_a = dim t` (`AtomReading.Laws`).
* `WholeLifts.rank_atUnit_idem_atomMember`: **`rank P = rank ω(P) · dim(e R)`** for an actual idempotent `P` of any word
  of pieces at the atom (`PhaseComp.rank_atUnit_idem`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (SiteMatrix WordSiteIdx)
open RecordDatum
open scoped BigOperators

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace RecordDatum

/-- The trace of a cut of `f ⊗ 1_[]` along an equality of words is the trace of the cut of `f`. -/
theorem trace_atUnit_ocut_ocast_otensor_oid_nil {u w : List (Fin R.letters)} (h : u ++ [] = w) (z : R.Reg → L.K)
    (f : R.OMap u u) (hf : R.LeftLinear f) :
    Matrix.trace (atUnit (R.regAlgebra laws) (ocut R z (ocast R h h (otensor laws f (oid laws []))))) =
      Matrix.trace (atUnit (R.regAlgebra laws) (ocut R z f)) := by
  subst h
  rw [otensor_oid_nil laws f hf, ocut_ocast, ocut_ocast, trace_atUnit_ocast, trace_atUnit_ocast]

/-- A cut of `f ⊗ 1_[]` along an equality of words vanishes with the cut of `f`. -/
theorem ocut_ocast_otensor_oid_nil_eq_zero {u w : List (Fin R.letters)} (h : u ++ [] = w) (z : R.Reg → L.K)
    (f : R.OMap u u) (hf : R.LeftLinear f) (hz : ocut R z f = 0) :
    ocut R z (ocast R h h (otensor laws f (oid laws []))) = 0 := by
  subst h
  rw [otensor_oid_nil laws f hf, ocut_ocast, ocut_ocast, hz, ocast_zero, ocast_zero]

end RecordDatum

namespace RecordDatum.WholeLifts

variable {W : R.WholeLifts laws} (V : VerShared R laws) {rd₀ : R.PieceReaders V.base}
  (Ch : W.LocalCharts rd₀) (c₀ : R.Reg → L.K)

/-- **The dimension law at the letters of an atom** (Section 15): given the trace law of the range projections of
the whole types below their incidence, the identity of every piece at the member of an atom `e` below the corner `c₀`
has trace `(dim S_a)^2 dim(e R)` at the unit. -/
theorem trace_atUnit_id_atomMember (hW : W.Laws) (hsplit : W.Split) (e : W.Atom) (he : R.prod e.1 c₀ = e.1)
    (ρ : W.AtomReading Ch.ty V.spin V.parity e) (hρ : ρ.Laws)
    (hT : ∀ (t : W.T) {p : R.Reg → L.K}, R.IsCentral p → R.prod p (W.inc t) = p →
      Matrix.trace (atUnit (R.regAlgebra laws) (ocut R p (W.proj t))) =
        (W.dim t : L.K) ^ 2 * Matrix.trace (R.leftMul p))
    (a : Fin V.pieces) :
    Matrix.trace (atUnit (R.regAlgebra laws)
        (PhaseComp.NMor.id (atomMember V Ch c₀ hW hsplit e he ρ hρ) [a]).1) =
      ((V.spin a : ℕ) : L.K) ^ 2 *
        Matrix.trace (R.leftMul (atomMember V Ch c₀ hW hsplit e he ρ hρ).comp) := by
  set C := atomMember V Ch c₀ hW hsplit e he ρ hρ with hCdef
  set t := Ch.ty a
  have hcomp : C.comp = e.1 := rfl
  have hcases := atom_inc_cases hW e t
  have hcen : R.IsCentral e.1 := e.2.1.1
  have hid : (PhaseComp.NMor.id C [a]).1 = ocut R e.1 (W.projWord [t]) := rfl
  -- the identity of the piece is the cut range projection of its type
  have hpw : Matrix.trace (atUnit (R.regAlgebra laws) (ocut R e.1 (W.projWord [t]))) =
      Matrix.trace (atUnit (R.regAlgebra laws) (ocut R e.1 (W.proj t))) :=
    trace_atUnit_ocut_ocast_otensor_oid_nil (W.wword_cons t []).symm e.1 (W.proj t) (hW.obimod_proj t).1
  set E : R.Reg → L.K := e.1 with hE
  refine hpw.trans ?_
  rw [hcomp]
  rcases hcases with h | h
  · rw [hT t hcen h, congrFun hρ.spin_eq a]
    rfl
  · exfalso
    -- the identity of the piece vanishes
    have hz : ocut R E (W.proj t) = 0 := by
      rw [hW.proj_inc t, ocut_ocut laws, h, ocut_zero_left]
    have h0 : (PhaseComp.NMor.id C [a]).1 = 0 :=
      ocut_ocast_otensor_oid_nil_eq_zero (W.wword_cons t []).symm E (W.proj t) (hW.obimod_proj t).1 hz
    -- while the fibre reads it as the identity of a nonzero space
    have h1 : (PhaseComp.NMor.id C [a]).ω = 1 := PhaseComp.NMor.ω_id [a] (fun _ _ => trivial)
    have h2 : (PhaseComp.NMor.id C [a]).ω = 0 := by
      change C.omega [a] [a] (cplx (PhaseComp.NMor.id C [a]).1) = 0
      rw [h0]
      have e0 : cplx (0 : R.OMap ((phaseAction V Ch c₀).nw [a]) ((phaseAction V Ch c₀).nw [a])) =
          0 := by
        ext y x
        simp [cplx]
      rw [e0, map_zero]
    have hpos := V.spin_pos a
    have h3 := congrFun (congrFun (h1.symm.trans h2) ((⟨0, hpos⟩, ⟨0, hpos⟩), ())) ((⟨0, hpos⟩, ⟨0, hpos⟩), ())
    simp at h3

/-- **The rank of an actual idempotent at an atom** (Lemmas 15.17 and 15.24): given the trace law
of the range projections of the whole types below their incidence, an actual idempotent `P` of a word of pieces at
the member of an atom `e` below the corner `c₀` has `rank P = rank ω(P) · dim(e R)` at the unit. -/
theorem rank_atUnit_idem_atomMember (hW : W.Laws) (hsplit : W.Split) (e : W.Atom) (he : R.prod e.1 c₀ = e.1)
    (ρ : W.AtomReading Ch.ty V.spin V.parity e) (hρ : ρ.Laws) (hA : (phaseAction V Ch c₀).Laws)
    (hs : R.Snake) (hb : R.StandardBends)
    (hT : ∀ (t : W.T) {p : R.Reg → L.K}, R.IsCentral p → R.prod p (W.inc t) = p →
      Matrix.trace (atUnit (R.regAlgebra laws) (ocut R p (W.proj t))) =
        (W.dim t : L.K) ^ 2 * Matrix.trace (R.leftMul p))
    {U : List (Fin V.pieces)} (P : (atomMember V Ch c₀ hW hsplit e he ρ hρ).NMor U U)
    (hP : P.comp P = P) :
    (atUnit (R.regAlgebra laws) P.1).rank = P.ω.rank * (R.leftMul e.1).rank :=
  PhaseComp.rank_atUnit_idem hA hs hb (fun a _ => trace_atUnit_id_atomMember V Ch c₀ hW hsplit e he ρ hρ hT a)
    (fun _ _ => trivial) P hP

end RecordDatum.WholeLifts

end SymPlGH.Evaluation.Odd.Record
