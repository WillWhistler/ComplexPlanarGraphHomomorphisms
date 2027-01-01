module

public import SymPlGH.Paper.Section15CutsTwoLetterTests

/-!
# Clause (CU), step 15.p.9.cuts: the printed `𝒞` is the algebra of the scalars with the tests

The print defines `𝒞` as the set of the central elements whose two actions agree on the lift, at every place, of every
object of grade zero (step 15.cuts). The finite test of clause (CU) reduces membership to the lifts of the parts of
grade zero of the two strings `F_L F_L` and `F_R F_R`, at every place, together with the hosts. Over whole lifts `W`
with tests `T` (the lifts of the two-letter parts), the generating letters are the whole types and the tests, and the
lift of every object of grade zero is a sub-bimodule of a word of generating letters (step 15.p.9.cuts: the part of
grade zero of every string is carried into a string of copies of the generating wire by an injective map of `𝔉₀`,
whose lift is an injective bimodule map; Lemma 15.44(iii), (L2)).

* `mixProjWord`: the projection of a word of generating letters (whole types and tests), by tensor products;
  `obimod_mixProjWord`: it is a bimodule map.
* `mixProjWord_ocut_eq_rcut`: **the two actions of an element of `𝒞` agree on every word of generating letters**, the
  element being moved across the balanced factors.
* `TestLifts`: a family of lifts of the objects of grade zero over `W` and `T`; `TestLifts.InPrintedC`: the printed
  `𝒞`.
* `TestLifts.testScalar_inPrintedC`: **every element of the algebra of the scalars with the tests lies in the
  printed `𝒞`**; `TestLifts.inPrintedC_testScalar`: the converse; `TestLifts.inPrintedC_iff_testScalar`: the
  printed `𝒞` is the algebra `TestScalar W T` of the scalars of the whole lifts with the tests.

Paper: step 15.cuts; clause (CU); step 15.p.9.cuts; Lemma 15.44(iii).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section15Steps

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.RecordDatum
  SymPlGH.Evaluation.Odd.Record.RecordDatum.WholeLifts
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

theorem ocut_eq_rcut_heq {u v u' v' : List (Fin R.letters)} (hu : u = u') (hv : v = v') {f : R.OMap u v}
    {f' : R.OMap u' v'} (h : HEq f f') (z : R.Reg → L.K) :
    (ocut R z f = rcut laws z f) ↔ (ocut R z f' = rcut laws z f') := by
  subst hu hv
  cases eq_of_heq h
  exact Iff.rfl

section Mixed

variable (W : R.WholeLifts laws) (T : LiftTests R laws)

/-- **The word of a generating letter**: a whole type or a test. -/
def mixWord : W.T ⊕ T.ι → List (Fin R.letters)
  | .inl t => W.word t
  | .inr i => T.word i

/-- **The projection of a generating letter**: the range projection of a whole type, or a test. -/
def mixProj : ∀ x : W.T ⊕ T.ι, R.OMap (mixWord W T x) (mixWord W T x)
  | .inl t => W.proj t
  | .inr i => T.proj i

/-- **The ambient word of a word of generating letters.** -/
def mixWWord (U : List (W.T ⊕ T.ι)) : List (Fin R.letters) := (U.map (mixWord W T)).flatten

theorem mixWWord_cons (x : W.T ⊕ T.ι) (U : List (W.T ⊕ T.ι)) :
    mixWWord W T (x :: U) = mixWord W T x ++ mixWWord W T U := by
  simp [mixWWord]

/-- **The projection of a word of generating letters**, by tensor products. -/
def mixProjWord : ∀ U : List (W.T ⊕ T.ι), R.OMap (mixWWord W T U) (mixWWord W T U)
  | [] => oid laws []
  | x :: U => ocast R (mixWWord_cons W T x U).symm (mixWWord_cons W T x U).symm
      (otensor laws (mixProj W T x) (mixProjWord U))

variable {W T}

theorem obimod_mixProj (hW : W.Laws) : ∀ x : W.T ⊕ T.ι, R.OBimod laws (mixProj W T x)
  | .inl t => hW.obimod_proj t
  | .inr i => T.obimod i

/-- The projection of every word of generating letters is a bimodule map. -/
theorem obimod_mixProjWord (hW : W.Laws) : ∀ U : List (W.T ⊕ T.ι), R.OBimod laws (mixProjWord W T U)
  | [] => obimod_oid laws []
  | x :: U => obimod_ocast _ _ (obimod_otensor (obimod_mixProj hW x) (obimod_mixProjWord hW U))

/-- The two actions of an element of `𝒞` agree on every generating letter. -/
theorem mixProj_ocut_eq_rcut {z : R.Reg → L.K} (hz : TestScalar W T z) :
    ∀ x : W.T ⊕ T.ι, ocut R z (mixProj W T x) = rcut laws z (mixProj W T x)
  | .inl t => hz.1.2 t
  | .inr i => hz.2 i

/-- **The two actions of an element of `𝒞` agree on every word of generating letters** (step 15.p.9.cuts: the
element is moved across the balanced factors). -/
theorem mixProjWord_ocut_eq_rcut (hW : W.Laws) {z : R.Reg → L.K} (hz : TestScalar W T z) :
    ∀ U : List (W.T ⊕ T.ι), ocut R z (mixProjWord W T U) = rcut laws z (mixProjWord W T U)
  | [] => (rcut_oid_nil hz.1.1).symm
  | x :: U => by
    show ocut R z (ocast R _ _ (otensor laws (mixProj W T x) (mixProjWord W T U))) =
      rcut laws z (ocast R _ _ (otensor laws (mixProj W T x) (mixProjWord W T U)))
    rw [ocut_ocast, rcut_ocast, ← otensor_ocut_left laws hz.1.1, mixProj_ocut_eq_rcut hz x,
      otensor_rcut_left laws hz.1.1 _ _ (obimod_mixProjWord hW U).1, mixProjWord_ocut_eq_rcut hW hz U,
      otensor_rcut_right]

end Mixed

/-- **The lifts of the objects of grade zero** over whole lifts `W` with tests `T`: objects with their lifts, every
whole type and every test the lift of an object (the hosts and the two-letter parts are objects of grade zero), and
every lift a sub-bimodule of a word of generating letters: an injective bimodule map `f` with `f^* P_U f = P_X`
(step 15.p.9.cuts; Lemma 15.44(iii)). -/
structure TestLifts (W : R.WholeLifts laws) (T : LiftTests R laws) where
  O : Type
  word : O → List (Fin R.letters)
  lift : ∀ o, R.OMap (word o) (word o)
  /-- Every whole type and every test is the lift of an object. -/
  ofMix : W.T ⊕ T.ι → O
  word_ofMix : ∀ x, word (ofMix x) = mixWord W T x
  lift_ofMix : ∀ x, HEq (lift (ofMix x)) (mixProj W T x)
  /-- The lift of every object is a sub-bimodule of a word of generating letters. -/
  emb : ∀ o, ∃ U : List (W.T ⊕ T.ι), ∃ f : R.OMap (word o) (mixWWord W T U), R.OBimod laws f ∧
    ocomp laws (oadj laws f) (ocomp laws (mixProjWord W T U) f) = lift o

namespace TestLifts

variable {W : R.WholeLifts laws} {T : LiftTests R laws} (G : TestLifts W T)

/-- **The algebra `𝒞` as printed** (step 15.cuts): the central elements whose two actions agree on the lift of every
object of grade zero. -/
def InPrintedC (z : R.Reg → L.K) : Prop :=
  R.IsCentral z ∧ ∀ o, ocut R z (G.lift o) = rcut laws z (G.lift o)

/-- **Every element of the algebra of the scalars with the tests lies in the printed `𝒞`** (clause (CU), the finite
test; step 15.p.9.cuts): its two actions agree on the lift of every object of grade zero. -/
theorem testScalar_inPrintedC (hW : W.Laws) {z : R.Reg → L.K} (hS : TestScalar W T z) : G.InPrintedC z := by
  refine ⟨hS.1.1, fun o => ?_⟩
  obtain ⟨U, f, hf, hff⟩ := G.emb o
  have hP := mixProjWord_ocut_eq_rcut hW hS U
  have hfa := obimod_oadj laws hf
  have hPf : R.OBimod laws (ocomp laws (mixProjWord W T U) f) := obimod_ocomp (obimod_mixProjWord hW U) hf
  rw [← hff, ← ocomp_ocut_right laws hS.1.1 _ _ hfa.1 hfa.2.1, ocut_ocomp, hP, ← rcut_ocomp hS.1.1 _ f hf,
    ocomp_rcut hS.1.1 _ _ hfa.1 hPf]

/-- **Every element of the printed `𝒞` is a scalar of the whole lifts agreeing on the tests.** -/
theorem inPrintedC_testScalar {z : R.Reg → L.K} (h : G.InPrintedC z) : TestScalar W T z := by
  refine ⟨⟨h.1, fun t => ?_⟩, fun i => ?_⟩
  · exact (ocut_eq_rcut_heq (G.word_ofMix (.inl t)) (G.word_ofMix (.inl t)) (G.lift_ofMix (.inl t)) z).mp
      (h.2 (G.ofMix (.inl t)))
  · exact (ocut_eq_rcut_heq (G.word_ofMix (.inr i)) (G.word_ofMix (.inr i)) (G.lift_ofMix (.inr i)) z).mp
      (h.2 (G.ofMix (.inr i)))

/-- **The printed `𝒞` is the algebra of the scalars of the whole lifts with the tests** (step 15.cuts, clause (CU),
step 15.p.9.cuts): a central element agrees on the lift of every object of grade zero exactly when it agrees on the
hosts and on the lifts of the two-letter parts at every place. -/
theorem inPrintedC_iff_testScalar (hW : W.Laws) (z : R.Reg → L.K) : G.InPrintedC z ↔ TestScalar W T z :=
  ⟨G.inPrintedC_testScalar, G.testScalar_inPrintedC hW⟩

end TestLifts

end SymPlGH.Paper.Section15Steps
