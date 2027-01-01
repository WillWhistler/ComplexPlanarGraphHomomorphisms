module

public import SymPlGH.Evaluation.Odd.Record.HostOPairing

/-!
# The twisted mirror of the projection of a vacuum from an identity of opened maps (Lemmas 15.16 and 15.17)

Lemmas 15.16 and 15.17.

When the projection of a vacuum and a twist of its host are the slot twists of opened bimodule maps `E₀` and `θ₀`, and
at the base the bend of `E₀` through the nested pairing of the host, adjoined and followed by `θ₀`, is `θ₀` followed
by `E₀`, then at the vacuum the adjoint of the mate of the projection followed by the twist is the twist followed by
the projection (`RecordDatum.RecordVacua.mateAdjoint_rE_twist_of_base`): the premise `hE` of the mirror up to the
twist (`RecordVacua.wholeLetterMirrorT_of_side`).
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

namespace RecordVacua

variable {X : RecordVacua laws} {d : Fin R.letters}

/-- **The twisted mirror of the projection of a vacuum from an identity of opened maps at the base**
(Lemmas 15.16 and 15.17). -/
theorem mateAdjoint_rE_twist_of_base (O₁ : OPairing laws [d] [R.dual d]) (O₂ : OPairing laws [R.dual d] [d])
    (g : R.Perms) (h₁ : O₁.Fixed g) (h₂ : O₂.Fixed g) (v : X.V)
    (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d]) {E₀ θ₀ : R.OMap (X.host v) (X.host v)}
    (hE₀ : R.OBimod laws E₀) (hθ₀ : R.OBimod laws θ₀) (he : X.e v = otwist laws g E₀)
    (hbase : ocomp laws θ₀ (oadj laws (OPairing.obend (OPairing.host O₁ O₂ (X.host v) hH)
      (OPairing.host O₁ O₂ (X.host v) hH) E₀)) = ocomp laws E₀ θ₀) :
    mateAdjoint (wordDagger laws) (X.hostSelfPairing d O₁.P O₂.P v hH) (X.hostSelfPairing d O₁.P O₂.P v hH) (X.rE v) ≫
        wordRd laws (otwist laws g θ₀) =
      wordRd laws (otwist laws g θ₀) ≫ X.rE v := by
  have hM := obimod_oadj laws (OPairing.obimod_obend (OPairing.host O₁ O₂ (X.host v) hH)
    (OPairing.host O₁ O₂ (X.host v) hH) hE₀)
  show mateAdjoint (wordDagger laws) _ _ (wordRd laws (X.e v)) ≫ _ = _ ≫ wordRd laws (X.e v)
  rw [he, OPairing.mateAdjoint_host_otwist O₁ O₂ g h₁ h₂ v hH hE₀,
    ← wordRd_ocomp laws (obimod_otwist laws g hM) (obimod_otwist laws g hθ₀),
    ← wordRd_ocomp laws (obimod_otwist laws g hθ₀) (obimod_otwist laws g hE₀),
    ← otwist_ocomp laws g hθ₀.1, ← otwist_ocomp laws g hE₀.1, hbase]

end RecordVacua

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
