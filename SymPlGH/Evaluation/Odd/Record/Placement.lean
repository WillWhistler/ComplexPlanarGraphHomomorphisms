module

public import SymPlGH.Evaluation.Odd.Record.PhaseFacts
public import SymPlGH.Evaluation.Odd.Record.LiveMaps

/-!
# States placed into longer words

See Section 15.

* `NMor.unitWord U`: the unit state of a word; `NMor.ω_unitWord`: on a word of live pieces its coordinates are
  the diagonal indicator.
* `NMor.insertAt W₁ W₂ b f`: a state `f` of `W₁ W₂` with the unit of the letter `b` inserted between
  the two parts, `(moveLeft b W₁ W₂)^* (η_b ⊗ f)`; `NMor.ω_insertAt`: its coordinates are those of `f`
  times the diagonal indicator of the inserted site (no sign: a diagonal matrix unit is even).
* `NMor.insertWord W₁ W₂ C f`: the units of a word `C` inserted; `NMor.ω_insertWord`.

The unit state of a word and its coordinates hold at every member of the phase calculation over an abstract action
(`PhaseComp.NMor.unitWord`, `PhaseComp.NMor.ω_unitWord`); at the verification data as one member the unit state is
that of the member (`NMor.unitWord_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (SiteMatrix siteKron siteAdj siteUnit WordSiteIdx SiteIdx siteParity sgn)
open RecordDatum
open scoped BigOperators

namespace VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)

/-- The unit state of a word. -/
def NMor.unitWord : ∀ U : List (Fin V.pieces), V.NMor [] U
  | [] => NMor.id V []
  | a :: U => (NMor.unit V a).tensor (NMor.unitWord U)

/-- **The unit of a letter inserted into a state** between the two parts of its word. -/
def NMor.insertAt (W₁ W₂ : List (Fin V.pieces)) (b : Fin V.pieces) (f : V.NMor [] (W₁ ++ W₂)) :
    V.NMor [] (W₁ ++ b :: W₂) :=
  (NMor.moveLeft V b W₁ W₂).adj.comp ((NMor.unit V b).tensor f)

variable {V}

end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerShared R laws)
variable {V}

/-- The diagonal indicator of a coordinate of a word: `1` at diagonal matrix units, else `0`. -/
def diagInd : ∀ {U : List (Fin V.pieces)}, WordSiteIdx (pieceSites V.spin V.parity) U → ℂ
  | [], _ => 1
  | _ :: _, y => (if y.1.1 = y.1.2 then 1 else 0) * diagInd y.2

end VerShared

namespace VerificationData
open VerShared (diagInd)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)
variable {V}

end VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace PhaseComp

variable {V : VerShared R laws} {A : PhaseAction V} (C : PhaseComp A)

/-- The unit state of a word at the member. -/
def NMor.unitWord : ∀ U : List (Fin V.pieces), C.NMor [] U
  | [] => NMor.id C []
  | a :: U => (NMor.unit C a).tensor (NMor.unitWord U)

variable {C}

/-- **The unit state of a word of read pieces in the fibre** is the diagonal indicator. -/
theorem NMor.ω_unitWord :
    ∀ (U : List (Fin V.pieces)), C.LiveWord U → ∀ (y : WordSiteIdx (pieceSites V.spin V.parity) U)
      (u : WordSiteIdx (pieceSites V.spin V.parity) []),
      (NMor.unitWord C U).ω y u = VerShared.diagInd (V := V) y
  | [], _, y, u => by
    have h : (NMor.unitWord C []).ω =
        (1 : Matrix (WordSiteIdx (pieceSites V.spin V.parity) [])
          (WordSiteIdx (pieceSites V.spin V.parity) []) ℂ) := NMor.ω_id [] C.liveWord_nil
    rw [h]
    rfl
  | a :: U, hlive, ⟨y₁, yr⟩, u => by
    have ha : C.Live a := hlive a (by simp)
    have h : (NMor.unitWord C (a :: U)).ω (y₁, yr) u =
        siteUnit (S := pieceSites V.spin V.parity) a (y₁, ()) () * (NMor.unitWord C U).ω yr () := by
      simp only [NMor.unitWord, NMor.ω_tensor, NMor.ω_unit a ha]
      rfl
    rw [h, NMor.ω_unitWord U (fun p hp => hlive p (by simp [hp])) yr ()]
    rfl

end PhaseComp

namespace VerificationData
open VerShared (diagInd)

variable {V : VerificationData R laws}

/-- The unit state of a word at the verification data is the one at the verification data as a member. -/
theorem NMor.unitWord_eq : ∀ U : List (Fin V.pieces), PhaseComp.NMor.unitWord V.phaseComp U = NMor.unitWord V U
  | [] => rfl
  | a :: U => by
    show (PhaseComp.NMor.unit V.phaseComp a).tensor (PhaseComp.NMor.unitWord V.phaseComp U) = _
    rw [NMor.unitWord_eq U]
    rfl

/-- **The unit state of a word of live pieces in the fibre** at the verification data
(`PhaseComp.NMor.ω_unitWord`). -/
theorem NMor.ω_unitWord (U : List (Fin V.pieces)) (hU : V.LiveWord U) (y : WordSiteIdx (pieceSites V.spin V.parity) U)
    (u : WordSiteIdx (pieceSites V.spin V.parity) []) : (NMor.unitWord V U).ω y u = diagInd y := by
  rw [← NMor.unitWord_eq]
  exact PhaseComp.NMor.ω_unitWord (C := V.phaseComp) U hU y u

end VerificationData

end SymPlGH.Evaluation.Odd.Record
