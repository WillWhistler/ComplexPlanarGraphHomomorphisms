module

public import SymPlGH.Evaluation.Odd.Record.NeutralCategory
public import SymPlGH.Evaluation.Odd.Record.LiveWords

/-!
# Actual neutral maps at words with a dead piece

Lemma 15.17 (on every verifying component `H_Y` is `End(S_Y)` under its supports),
Lemma 15.24 (a word is carried to a member where it is alive).

An actual neutral map from or to a word with a dead piece is zero, and so is its reading by the fibre
(`NMor.eq_zero_of_not_liveWord_src`, `_tgt`, `NMor.ω_eq_zero_of_not_liveWord_src`, `_tgt`): an identity between
actual maps or their readings holds at such a word because both sides vanish (`NMor.eq_of_not_liveWord_src`,
`_tgt`). A map with a nonzero reading lives on words of live pieces (`NMor.liveWord_of_ω_ne_zero`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum

namespace VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}

/-- **An actual neutral map into a word with a dead piece is zero.** -/
theorem NMor.eq_zero_of_not_liveWord_tgt {U W : List (Fin V.pieces)} (f : V.NMor U W) (h : ¬ V.LiveWord W) :
    f.1 = 0 :=
  V.toComp.eq_zero_of_not_liveWord_tgt f.2 h

/-- **An actual neutral map out of a word with a dead piece is zero.** -/
theorem NMor.eq_zero_of_not_liveWord_src {U W : List (Fin V.pieces)} (f : V.NMor U W) (h : ¬ V.LiveWord U) :
    f.1 = 0 :=
  V.toComp.eq_zero_of_not_liveWord_src f.2 h

/-- The reading of the zero map is zero. -/
theorem NMor.ω_eq_zero_of_val {U W : List (Fin V.pieces)} (f : V.NMor U W) (h : f.1 = 0) : f.ω = 0 := by
  unfold NMor.ω
  rw [h, cplx_zero, map_zero]

/-- A neutral map into a word with a dead piece has zero coordinates. -/
theorem NMor.ω_eq_zero_of_not_liveWord_tgt {U W : List (Fin V.pieces)} (f : V.NMor U W) (h : ¬ V.LiveWord W) :
    f.ω = 0 :=
  f.ω_eq_zero_of_val (f.eq_zero_of_not_liveWord_tgt h)

/-- A neutral map out of a word with a dead piece has zero coordinates. -/
theorem NMor.ω_eq_zero_of_not_liveWord_src {U W : List (Fin V.pieces)} (f : V.NMor U W) (h : ¬ V.LiveWord U) :
    f.ω = 0 :=
  f.ω_eq_zero_of_val (f.eq_zero_of_not_liveWord_src h)

/-- **Two actual maps into a word with a dead piece are equal**, both being zero. -/
theorem NMor.eq_of_not_liveWord_tgt {U W : List (Fin V.pieces)} (f g : V.NMor U W) (h : ¬ V.LiveWord W) : f = g :=
  Subtype.ext ((f.eq_zero_of_not_liveWord_tgt h).trans (g.eq_zero_of_not_liveWord_tgt h).symm)

/-- **Two actual maps out of a word with a dead piece are equal**, both being zero. -/
theorem NMor.eq_of_not_liveWord_src {U W : List (Fin V.pieces)} (f g : V.NMor U W) (h : ¬ V.LiveWord U) : f = g :=
  Subtype.ext ((f.eq_zero_of_not_liveWord_src h).trans (g.eq_zero_of_not_liveWord_src h).symm)

/-- **A map with a nonzero reading lives on words of live pieces.** -/
theorem NMor.liveWord_of_ω_ne_zero {U W : List (Fin V.pieces)} (f : V.NMor U W) (h : f.ω ≠ 0) :
    V.LiveWord U ∧ V.LiveWord W :=
  ⟨by_contra fun hU => h (f.ω_eq_zero_of_not_liveWord_src hU),
    by_contra fun hW => h (f.ω_eq_zero_of_not_liveWord_tgt hW)⟩

end VerificationData

end SymPlGH.Evaluation.Odd.Record
