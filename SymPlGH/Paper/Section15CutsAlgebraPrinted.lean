module

public import SymPlGH.Paper.Section15PieceTransportClauses

/-!
# Lemma 15.72(iii): the algebra `𝒞` of the cuts as printed, and its finite test

The print defines `𝒞` as the set of the central elements whose two actions agree on the lift, at every place, of every
object of grade zero. Here a family of lifts of objects of grade zero (`GradeZeroLifts`) is a set of objects, each
with an opened word and a self-adjoint idempotent bimodule projection on it (its lift), such that

* every whole type is the lift of an object (the lifts of the generating wire are the whole types), and
* the lift of every object is a sub-bimodule of a word of whole types: an injective bimodule map `f` with
  `f^* P_U f = P_X` (Lemma 15.44(iii)).

`GradeZeroLifts.AgreesOnLifts` is the printed `𝒞`, and `GradeZeroLifts.agreesOnLifts_iff_scalar` proves that it is the
scalar algebra of the whole lifts: the finite test of clause (CU).

Paper: Lemma 15.72(iii); Lemma 15.44(iii).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section15Steps

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.RecordDatum
  SymPlGH.Evaluation.Odd.Record.RecordDatum.WholeLifts
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- **The lifts of the objects of grade zero** over whole lifts `W`: objects with their lifts, every whole type the
lift of an object, and every lift a sub-bimodule of a word of whole types. -/
structure GradeZeroLifts (W : R.WholeLifts laws) where
  O : Type
  word : O → List (Fin R.letters)
  lift : ∀ o, R.OMap (word o) (word o)
  /-- Every whole type is the lift of an object. -/
  ofType : W.T → O
  word_ofType : ∀ t, word (ofType t) = W.word t
  lift_ofType : ∀ t, HEq (lift (ofType t)) (W.proj t)
  /-- The lift of every object is a sub-bimodule of a word of whole types. -/
  emb : ∀ o, ∃ U : List W.T, ∃ f : R.OMap (word o) (W.wword U), R.OBimod laws f ∧
    ocomp laws (oadj laws f) (ocomp laws (W.projWord U) f) = lift o

namespace GradeZeroLifts

variable {W : R.WholeLifts laws} (G : GradeZeroLifts W)

/-- **The algebra `𝒞` as printed**: the central elements whose two actions agree on the lift of every object of grade
zero. -/
def AgreesOnLifts (z : R.Reg → L.K) : Prop :=
  R.IsCentral z ∧ ∀ o, ocut R z (G.lift o) = rcut laws z (G.lift o)

theorem ocut_heq {u v u' v' : List (Fin R.letters)} (hu : u = u') (hv : v = v') {f : R.OMap u v}
    {f' : R.OMap u' v'} (h : HEq f f') (z : R.Reg → L.K) :
    (ocut R z f = rcut laws z f) ↔ (ocut R z f' = rcut laws z f') := by
  subst hu hv
  cases eq_of_heq h
  exact Iff.rfl

/-- **The finite test of clause (CU)** (Lemma 15.72(iii), Lemma 15.44(iii)): the printed `𝒞` is the scalar algebra
of the whole lifts. -/
theorem agreesOnLifts_iff_scalar (hW : W.Laws) (z : R.Reg → L.K) : G.AgreesOnLifts z ↔ W.Scalar z := by
  constructor
  · rintro ⟨hz, h⟩
    refine ⟨hz, fun t => ?_⟩
    exact (ocut_heq (G.word_ofType t) (G.word_ofType t) (G.lift_ofType t) z).mp (h (G.ofType t))
  · intro hS
    refine ⟨hS.1, fun o => ?_⟩
    obtain ⟨U, f, hf, hff⟩ := G.emb o
    have hP := WholeLifts.projWord_ocut_eq_rcut W hW hS U
    have hfa := obimod_oadj laws hf
    have hPf : R.OBimod laws (ocomp laws (W.projWord U) f) := obimod_ocomp (W.obimod_projWord hW U) hf
    rw [← hff, ← ocomp_ocut_right laws hS.1 _ _ hfa.1 hfa.2.1, ocut_ocomp, hP, ← rcut_ocomp hS.1 _ f hf,
      ocomp_rcut hS.1 _ _ hfa.1 hPf]

end GradeZeroLifts

end SymPlGH.Paper.Section15Steps
