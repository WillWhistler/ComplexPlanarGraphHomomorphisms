module

public import SymPlGH.Evaluation.Odd.Record.OMateTwist

/-!
# The nested pairing of a host of four pairs read from opened maps (Section 15)

Lemma 15.17 (the slot covariance).

From pairings of the letters `d`, `dᵛ` read from opened maps, the nested pairing of the fused pair word `[d, dᵛ]`
(`RecordDatum.OPairing.fused`), of a block (`RecordDatum.OPairing.block`) and of the host of four pairs
(`RecordDatum.OPairing.host`) are read from opened maps; their pairings are `fusedSelfPairing` and
`RecordVacua.hostSelfPairing` (`RecordDatum.OPairing.host_P`). The cup and the cap of the letters give such pairings
(`RecordDatum.OPairing.dualLetter`), fixed by every slot twist (`RecordDatum.OPairing.fixed_host`), so the adjoint of
the mate for the nested pairing of the host commutes with the slot twists
(`RecordDatum.OPairing.mateAdjoint_host_otwist`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Structure (mateAdjoint)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace OPairing

variable {d : Fin R.letters}

variable (laws) in
/-- **The pairing of the dual of a letter with the letter** by the cup and the cap of the dual letter. -/
def dualLetter (snake : R.Snake) (d : Fin R.letters) (hdd : R.dual (R.dual d) = d) :
    OPairing laws [R.dual d] [d] :=
  (ofLetter laws snake (R.dual d)).congr rfl (congrArg (fun x => [x]) hdd.symm)

/-- The pairing of a letter with its dual is fixed by every label. -/
theorem fixed_dualLetter (snake : R.Snake) (hdd : R.dual (R.dual d) = d) (g : R.Perms) :
    (dualLetter laws snake d hdd).Fixed g :=
  fixed_congr _ _ _ g (fixed_ofLetter snake (R.dual d) g)

/-- **The nested pairing of the fused pair word `[d, dᵛ]`.** -/
abbrev fused (O₁ : OPairing laws [d] [R.dual d]) (O₂ : OPairing laws [R.dual d] [d]) :
    OPairing laws [d, R.dual d] [d, R.dual d] :=
  O₁.tensor O₂

/-- **The nested pairing of a block `[d, dᵛ, d, dᵛ]`.** -/
abbrev block (O₁ : OPairing laws [d] [R.dual d]) (O₂ : OPairing laws [R.dual d] [d]) :
    OPairing laws [d, R.dual d, d, R.dual d] [d, R.dual d, d, R.dual d] :=
  (fused O₁ O₂).tensor (fused O₁ O₂)

/-- **The nested pairing of a host of four pairs `[d, dᵛ]`**, transported to a word equal to it. -/
abbrev host (O₁ : OPairing laws [d] [R.dual d]) (O₂ : OPairing laws [R.dual d] [d]) (h : List (Fin R.letters))
    (hH : h = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d]) : OPairing laws h h :=
  ((fused O₁ O₂).tensor ((fused O₁ O₂).tensor ((fused O₁ O₂).tensor (fused O₁ O₂)))).congr hH hH

/-- The host of four pairs built from two fixed pairings is fixed. -/
theorem fixed_host (O₁ : OPairing laws [d] [R.dual d]) (O₂ : OPairing laws [R.dual d] [d]) (g : R.Perms)
    (h₁ : O₁.Fixed g) (h₂ : O₂.Fixed g) (h : List (Fin R.letters))
    (hH : h = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d]) : (host O₁ O₂ h hH).Fixed g := by
  have hZ : (fused O₁ O₂).Fixed g := fixed_tensor O₁ O₂ g h₁ h₂
  exact fixed_congr _ _ _ g (fixed_tensor _ _ g hZ (fixed_tensor _ _ g hZ (fixed_tensor _ _ g hZ hZ)))

/-- The block built from two fixed pairings is fixed. -/
theorem fixed_block (O₁ : OPairing laws [d] [R.dual d]) (O₂ : OPairing laws [R.dual d] [d]) (g : R.Perms)
    (h₁ : O₁.Fixed g) (h₂ : O₂.Fixed g) : (block O₁ O₂).Fixed g :=
  fixed_tensor _ _ g (fixed_tensor O₁ O₂ g h₁ h₂) (fixed_tensor O₁ O₂ g h₁ h₂)

/-- **The adjoint of the mate for the nested self-pairing of a host commutes with the slot twists**: for a map of
the host word, the adjoint of the mate of the reading of its slot twist is the reading of the slot twist of the
adjoint of its bend. -/
theorem mateAdjoint_host_otwist {X : RecordVacua laws} (O₁ : OPairing laws [d] [R.dual d])
    (O₂ : OPairing laws [R.dual d] [d]) (g : R.Perms) (h₁ : O₁.Fixed g) (h₂ : O₂.Fixed g) (v : X.V)
    (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d]) {f : R.OMap (X.host v) (X.host v)}
    (hf : R.OBimod laws f) :
    mateAdjoint (wordDagger laws) (X.hostSelfPairing d O₁.P O₂.P v hH) (X.hostSelfPairing d O₁.P O₂.P v hH)
        (wordRd laws (otwist laws g f)) =
      wordRd laws (otwist laws g (oadj laws (obend (host O₁ O₂ (X.host v) hH) (host O₁ O₂ (X.host v) hH) f))) :=
  mateAdjoint_wordRd_otwist _ _ g (fixed_host O₁ O₂ g h₁ h₂ _ hH) (fixed_host O₁ O₂ g h₁ h₂ _ hH) hf

end OPairing

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
