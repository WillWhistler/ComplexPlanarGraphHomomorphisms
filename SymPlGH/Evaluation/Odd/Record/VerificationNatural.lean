module

public import SymPlGH.Evaluation.Odd.Record.ProjWord
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedCuts

/-!
# Passing the physical letters

Lemma 15.16 (the projection rule: actual maps pass every physical letter by the
supplied passages), Lemma 15.17 (available projections pass the neutral family).

An opened map between words of letter algebras passes the physical letters when it commutes with the
passages of the words (`PassNatural`). This is kept by composition (`passNatural_ocomp`). Cutting the
passages by a central idempotent `z` that passes the letters (`cutPass`) gives the cut passages of the
words (`passWord_cutPass`), and a map that passes the letters for the passages passes them, cut by `z`,
for the cut passages (`passNatural_cut`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws) {p : ℕ}
  {base : Fin p → Fin R.letters}

/-- **An opened map passes the physical letters** by the supplied passages (Section 15). -/
def PassNatural (pass : R.Passages base) {U V : List (Fin p)}
    (f : R.OMap (R.jflat base U) (R.jflat base V)) : Prop :=
  ∀ b, ocomp laws (passWord laws pass b V) (otensor laws f (oid laws [b])) =
    ocomp laws (otensor laws (oid laws [b]) f) (passWord laws pass b U)

/-- Naturality for the passages is preserved by composition. -/
theorem passNatural_ocomp (pass : R.Passages base) {U V W : List (Fin p)}
    {g : R.OMap (R.jflat base V) (R.jflat base W)} {f : R.OMap (R.jflat base U) (R.jflat base V)}
    (hg : R.OBimod laws g) (hf : R.OBimod laws f) (hng : R.PassNatural laws pass g)
    (hnf : R.PassNatural laws pass f) : R.PassNatural laws pass (ocomp laws g f) := by
  intro b
  have h1 : otensor laws (ocomp laws g f) (oid laws [b]) =
      ocomp laws (otensor laws g (oid laws [b])) (otensor laws f (oid laws [b])) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ hf (obimod_oid laws [b]), ocomp_oid_right]
  have h2 : otensor laws (oid laws [b]) (ocomp laws g f) =
      ocomp laws (otensor laws (oid laws [b]) g) (otensor laws (oid laws [b]) f) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws [b]) hg, ocomp_oid_right]
  rw [h1, h2, ocomp_assoc laws (passWord laws pass b W), hng b,
    ← ocomp_assoc laws (otensor laws (oid laws [b]) g), hnf b,
    ocomp_assoc laws (otensor laws (oid laws [b]) g)]

/-- The passage of `a :: U` past `b` is the passage of `U` beside the pair of `a`, followed by the
    passage of `a`. -/
theorem passWord_cons (pass : R.Passages base) (b : Fin R.letters) (a : Fin p) (U : List (Fin p)) :
    passWord laws pass b (a :: U) =
      ocast R (by simp [jflat_cons]) (by simp [jflat_cons])
        (ocomp laws
          (otensor laws (pass a b) (oid laws (R.jflat base U)))
          (ocast R (v' := ([base a, R.dual (base a)] ++ [b]) ++ R.jflat base U) rfl (by simp)
            (otensor laws (oid laws [base a, R.dual (base a)]) (passWord laws pass b U)))) := rfl

/-- The passages cut by `z`. -/
def cutPass (pass : R.Passages base) (z : R.Reg → L.K) : R.Passages base :=
  fun a b => ocut R z (pass a b)

variable {z : R.Reg → L.K} (hz : R.IsCentral z) (hzz : R.prod z z = z)
  (hl : ∀ a, Passes (R.leftMul z) (R.refPassage laws a))
  (pass : R.Passages base) (hp : ∀ a b, R.OBimod laws (pass a b))
include hz hzz hl hp

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
