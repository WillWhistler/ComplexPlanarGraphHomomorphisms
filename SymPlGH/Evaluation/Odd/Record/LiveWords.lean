module

public import SymPlGH.Evaluation.Odd.Record.PassageRange
public import SymPlGH.Evaluation.Odd.Record.VerificationSyntax

/-!
# The live pieces of a verification component

Lemma 15.17 (on every verifying component
`H_Y` is the matrix superalgebra `End(S_Y)`, under its supports), Lemma 15.24 (a word is
carried to a member where it is alive).

A piece is live at a component when the component does not cut its letter algebra to zero (`VerComp.Live`). The
component passes the ranges of the letter algebras, so its cut moves through the identity of a word to every letter
algebra of the word: a dead piece kills the identity of every word containing it (`VerComp.ocut_projWord_eq_zero`),
hence every actual map from or to such a word (`VerComp.eq_zero_of_not_liveWord_src`, `_tgt`). A nonzero actual map
therefore lives on words of live pieces (`VerComp.liveWord_of_actual_ne_zero`): this discharges the guards of the
structure laws of the fibre, and an identity between actual maps holds at a word with a dead piece because both
sides vanish.

Under the same relations of the two readings on all diagrams every piece is live (`live_of_sameRelations`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (SiteMatrix WordSiteIdx)
open RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace VerComp

variable {S : VerLetters R laws} (C : VerComp S)

/-- **A dead piece kills the identity of every word containing it**: the cut by the component moves through the
letter algebras before it (it passes their ranges) to the dead letter algebra. -/
theorem ocut_projWord_eq_zero {p : Fin S.pieces} (hp : ¬ C.Live p) :
    ∀ {U : List (Fin S.pieces)}, p ∈ U → ocut R C.comp (projWord laws S.proj U) = 0
  | [], h => absurd h (by simp)
  | a :: U, h => by
    let V : VerificationData R laws := ⟨S, C⟩
    have hdead : ocut R C.comp (S.proj p) = 0 := not_not.1 hp
    have hQ : compress laws (U := [a]) (V := [a]) V.proj (V.proj a) = V.proj a := by
      show ocomp laws (projWord laws V.proj [a]) (ocomp laws (V.proj a) (projWord laws V.proj [a])) = V.proj a
      rw [V.projWord_single]
      show ocomp laws (V.proj a) (ocomp laws (V.proj a) (V.proj a)) = V.proj a
      rw [V.proj_idem, V.proj_idem]
    rw [projWord, ocut_ocast]
    rcases List.mem_cons.1 h with rfl | h
    · rw [← otensor_ocut_left laws C.comp_central, hdead, otensor_zero_left, ocast_zero]
    · have e := V.otensor_ocut_compressed (U := [a]) (W := [a]) (V.proj a) (projWord laws V.proj U) hQ
        (V.obimod_proj a)
      change otensor laws (S.proj a) (ocut R C.comp (projWord laws S.proj U)) =
        ocut R C.comp (otensor laws (S.proj a) (projWord laws S.proj U)) at e
      rw [← e, ocut_projWord_eq_zero hp h]
      have h0 : otensor laws (S.proj a) (0 : R.OMap (R.jflat S.base U) (R.jflat S.base U)) = 0 :=
        (otensorL laws (S.proj a)).map_zero
      rw [h0, ocast_zero]

/-- The identity of a word that is not a word of live pieces is cut to zero. -/
theorem ocut_projWord_eq_zero_of_not {U : List (Fin S.pieces)} (h : ¬ C.LiveWord U) :
    ocut R C.comp (projWord laws S.proj U) = 0 := by
  by_contra h0
  exact h fun p hpU => fun hp => h0 (C.ocut_projWord_eq_zero (fun hl => hl hp) hpU)

/-- Composing with the zero map on the right gives zero. -/
theorem ocomp_zero_right' {X Y Z : List (Fin S.pieces)} (g : R.OMap (R.jflat S.base Y) (R.jflat S.base Z)) :
    ocomp laws g (0 : R.OMap (R.jflat S.base X) (R.jflat S.base Y)) = 0 :=
  (ocompL laws g).map_zero

/-- Composing with the zero map on the left gives zero. -/
theorem ocomp_zero_left' {X Y Z : List (Fin S.pieces)} (g : R.OMap (R.jflat S.base X) (R.jflat S.base Y)) :
    ocomp laws (0 : R.OMap (R.jflat S.base Y) (R.jflat S.base Z)) g = 0 :=
  LinearMap.map_zero₂ (ocompL laws) g

/-- **An actual map into a word with a dead piece is zero.** -/
theorem eq_zero_of_not_liveWord_tgt {U W : List (Fin S.pieces)} {f : R.OMap (R.jflat S.base U) (R.jflat S.base W)}
    (hf : f ∈ C.actual U W) (h : ¬ C.LiveWord W) : f = 0 := by
  rw [← C.actual_cut U W f hf, ← C.actual_proj U W f hf, compress, ocut_ocomp, C.ocut_projWord_eq_zero_of_not h,
    ocomp_zero_left']

/-- **An actual map out of a word with a dead piece is zero.** -/
theorem eq_zero_of_not_liveWord_src {U W : List (Fin S.pieces)} {f : R.OMap (R.jflat S.base U) (R.jflat S.base W)}
    (hf : f ∈ C.actual U W) (h : ¬ C.LiveWord U) : f = 0 := by
  have hadj := C.adj_mem f hf
  have hA : oadj laws f = 0 := C.eq_zero_of_not_liveWord_tgt hadj h
  rw [← oadj_oadj laws f (C.actual_bimodule f hf).1, hA, oadj_zero]

/-- **The fibre of an actual map into a word with a dead piece is zero.** -/
theorem omega_eq_zero_of_not_liveWord_tgt {U W : List (Fin S.pieces)}
    {f : R.OMap (R.jflat S.base U) (R.jflat S.base W)} (hf : f ∈ C.actual U W) (h : ¬ C.LiveWord W) :
    C.omega U W (cplx f) = 0 := by
  rw [C.eq_zero_of_not_liveWord_tgt hf h, cplx_zero, map_zero]

end VerComp

/-- **The transports of a family on words of live pieces** (Lemma 15.17): the transport along a word of pieces live at
a member reaches a member, and the rest of a word of live pieces is live at the member reached after its
beginning. -/
structure VerFamily.LiveTransports {S : VerLetters R laws} (Fam : VerFamily S) : Prop where
  isSome : ∀ (i : Fam.ι) (U : List (Fin S.pieces)), (Fam.F i).LiveWord U → (Fam.trm i U).isSome
  right : ∀ {i j : Fam.ι} {A B : List (Fin S.pieces)}, Fam.trm i A = some j → (Fam.F i).LiveWord (A ++ B) →
    (Fam.F j).LiveWord B

/-- **One reading per class of members connected by live transports** (Lemma 15.17): a piece live at both ends of a
live transport has the same parities there. -/
structure VerFamily.ClassParity {S : VerLetters R laws} (Fam : VerFamily S) : Prop where
  par_trm : ∀ {i j : Fam.ι} {U : List (Fin S.pieces)}, Fam.trm i U = some j → (Fam.F i).LiveWord U →
    ∀ p, (Fam.F i).Live p → (Fam.F j).Live p → Fam.par j p = Fam.par i p

end SymPlGH.Evaluation.Odd.Record
