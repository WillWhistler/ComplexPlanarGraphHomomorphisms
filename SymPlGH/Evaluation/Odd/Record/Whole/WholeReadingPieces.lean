module

public import SymPlGH.Evaluation.Odd.Record.Whole.WholeReading

/-!
# The placed states over words of pieces

Lemma 15.23 (the balanced partial trace over a window of a word), Lemma 15.17.

The placed states of `WholeLifts.placeMid`, `WholeLifts.placeExt` and `WholeLifts.midTrace` over the words of whole
types of words of pieces, as maps between the neutral words of the joined words of pieces: `placeMidP`, `placeExtP` and
`midTraceP`, each the corresponding map on the words of whole types with the words joined after the whole types are
taken (`placeMidP_def`, `placeExtP_def`, `midTraceP_def`; `heq_placeMidP`, `heq_placeExtP`, `heq_midTraceP`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

namespace WholeLifts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (W : R.WholeLifts laws)
variable {p : ℕ} (ty : Fin p → W.T)

/-- **A state of the middle word of pieces placed between the units**: `u_L ⊗ y ⊗ u_R` on `(L M R).map ty`. -/
def placeMidP (Lw M Rw : List (Fin p)) (y : R.OMap [] (W.wword (M.map ty))) :
    R.OMap [] (W.wword ((Lw ++ M ++ Rw).map ty)) :=
  ocast R rfl (by simp [wword]) (W.placeMid (Lw.map ty) (M.map ty) (Rw.map ty) y)

/-- **An exterior state of words of pieces with the unit on the middle word**: `(1_L ⊗ u_M ⊗ 1_R) y'`. -/
def placeExtP (Lw M Rw : List (Fin p)) (y' : R.OMap [] (W.wword ((Lw ++ Rw).map ty))) :
    R.OMap [] (W.wword ((Lw ++ M ++ Rw).map ty)) :=
  ocast R rfl (by simp [wword]) (W.placeExt (Lw.map ty) (M.map ty) (Rw.map ty) (ocast R rfl (by simp [wword]) y'))

/-- **The middle trace of a state of words of pieces against a placed state**: `(1_L ⊗ u_M^† ⊗ 1_R)(ỹ x)`. -/
def midTraceP (Lw M Rw : List (Fin p)) (y : R.OMap [] (W.wword (M.map ty)))
    (x : R.OMap [] (W.wword ((Lw ++ M ++ Rw).map ty))) : R.OMap [] (W.wword ((Lw ++ Rw).map ty)) :=
  ocast R rfl (by simp [wword]) (W.midTrace (Lw.map ty) (M.map ty) (Rw.map ty) y (ocast R rfl (by simp [wword]) x))

variable {W ty}

/-- The placed outer insertion on pieces is the outer insertion on their types. -/
theorem placeExtP_def (Lw M Rw : List (Fin p)) (y' : R.OMap [] (W.wword ((Lw ++ Rw).map ty))) :
    W.placeExtP ty Lw M Rw y' = ocast R rfl (by simp [wword])
      (W.placeExt (Lw.map ty) (M.map ty) (Rw.map ty) (ocast R rfl (by simp [wword]) y')) :=
  rfl

/-- The placed state over words of pieces is the placed state over their words of whole types. -/
theorem heq_placeMidP (Lw M Rw : List (Fin p)) (y : R.OMap [] (W.wword (M.map ty))) :
    HEq (W.placeMidP ty Lw M Rw y) (W.placeMid (Lw.map ty) (M.map ty) (Rw.map ty) y) :=
  heq_ocast _ _ _

/-- The exterior state over words of pieces is the exterior state over their words of whole types. -/
theorem heq_placeExtP (Lw M Rw : List (Fin p)) {y' : R.OMap [] (W.wword ((Lw ++ Rw).map ty))}
    {y'' : R.OMap [] (W.wword (Lw.map ty ++ Rw.map ty))} (h : HEq y' y'') :
    HEq (W.placeExtP ty Lw M Rw y') (W.placeExt (Lw.map ty) (M.map ty) (Rw.map ty) y'') := by
  refine (heq_ocast _ _ _).trans ?_
  have e : ocast R rfl (by simp [wword]) y' = y'' := eq_of_heq ((heq_ocast _ _ _).trans h)
  rw [e]

/-- The middle trace over words of pieces is the middle trace over their words of whole types. -/
theorem heq_midTraceP (Lw M Rw : List (Fin p)) (y : R.OMap [] (W.wword (M.map ty)))
    {x : R.OMap [] (W.wword ((Lw ++ M ++ Rw).map ty))} {x' : R.OMap [] (W.wword (Lw.map ty ++ M.map ty ++ Rw.map ty))}
    (h : HEq x x') :
    HEq (W.midTraceP ty Lw M Rw y x) (W.midTrace (Lw.map ty) (M.map ty) (Rw.map ty) y x') := by
  refine (heq_ocast _ _ _).trans ?_
  have e : ocast R rfl (by simp [wword]) x = x' := eq_of_heq ((heq_ocast _ _ _).trans h)
  rw [e]

end WholeLifts

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
