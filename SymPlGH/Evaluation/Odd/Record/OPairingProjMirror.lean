module

public import SymPlGH.Evaluation.Odd.Record.HostOPairing
public import SymPlGH.Evaluation.Odd.Structure.BlockChartRead

/-!
# The bend of an opened chart through a projection is its adjoint (Lemma 15.17)

See Lemma 15.17.

For self-pairings `PB` of `u` and `PY` of `v` read from opened maps, an opened bimodule idempotent `e` of `u` which is
self-adjoint and its own mate for the cap of `PB`, and an opened bimodule map `f : u → v` with `f e = f` whose adjoint
beside `e`, bent through the cap of `PB` cut by `e` on both legs, is `f` bent through the cap of `PY`, the adjoint of
the bend of `f` is `f` (`RecordDatum.OPairing.oadj_obend_of_proj`); hence the adjoint of the mate of the reading of a
slot twist of `f` is the reading of the slot twist, for pairings fixed by the twist
(`RecordDatum.OPairing.mateAdjoint_wordRd_otwist_of_proj`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Structure (mateAdjoint mateAdjoint_self_of_read)

namespace RecordDatum

namespace OPairing

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {u v : List (Fin R.letters)}

/-- **The adjoint of the bend of an opened chart through a projection is the chart** (Lemma 15.17). -/
theorem oadj_obend_of_proj (PB : OPairing laws u u) (PY : OPairing laws v v) {f : R.OMap u v} {e : R.OMap u u}
    (hf : R.OBimod laws f) (he : R.OBimod laws e) (hfe : ocomp laws f e = f) (hea : oadj laws e = e)
    (hee : ocomp laws e e = e)
    (hEt : ocomp laws PB.cap (otensor laws e (oid laws u)) = ocomp laws PB.cap (otensor laws (oid laws u) e))
    (hR : ocomp laws (ocomp laws PB.cap (otensor laws e e)) (otensor laws (oadj laws f) e) =
      ocomp laws PY.cap (otensor laws (oid laws v) f)) :
    oadj laws (obend PB PY f) = f := by
  have hfa := obimod_oadj laws hf
  have hW : mateAdjoint (wordDagger laws) PB.P PY.P (wordRd laws f) = wordRd laws f := by
    refine mateAdjoint_self_of_read (wordDagger laws) PB.P PY.P (wordRd laws f) (wordRd laws e) ?_ ?_ ?_ ?_ ?_
    · rw [← wordRd_ocomp laws he hf, hfe]
    · rw [← wordRd_oadj laws he, hea]
    · rw [← wordRd_ocomp laws he he, hee]
    · have h := congrArg (wordRd laws) hEt
      rw [wordRd_ocomp laws (obimod_otensor he (obimod_oid laws u)) PB.obimod_cap,
        wordRd_ocomp laws (obimod_otensor (obimod_oid laws u) he) PB.obimod_cap,
        wordRd_otensor laws he (obimod_oid laws u), wordRd_otensor laws (obimod_oid laws u) he, wordRd_oid,
        ← PB.hcap, MonoidalCategory.tensorHom_id, MonoidalCategory.id_tensorHom] at h
      exact h
    · have h := congrArg (wordRd laws) hR
      rw [wordRd_ocomp laws (obimod_otensor hfa he) (obimod_ocomp PB.obimod_cap (obimod_otensor he he)),
        wordRd_ocomp laws (obimod_otensor he he) PB.obimod_cap, wordRd_otensor laws hfa he,
        wordRd_otensor laws he he, wordRd_oadj laws hf,
        wordRd_ocomp laws (obimod_otensor (obimod_oid laws v) hf) PY.obimod_cap,
        wordRd_otensor laws (obimod_oid laws v) hf, wordRd_oid, ← PB.hcap, ← PY.hcap,
        MonoidalCategory.id_tensorHom] at h
      exact h
  have h2 := (mateAdjoint_wordRd PB PY hf).symm.trans hW
  exact wordRd_injective laws (obimod_oadj laws (obimod_obend PB PY hf)) hf h2

/-- **The adjoint of the mate of the reading of a slot twist of an opened chart through a projection is the reading
of the slot twist**, for pairings fixed by the twist. -/
theorem mateAdjoint_wordRd_otwist_of_proj (PB : OPairing laws u u) (PY : OPairing laws v v) (g : R.Perms)
    (hB : PB.Fixed g) (hY : PY.Fixed g) {f : R.OMap u v} (hf : R.OBimod laws f)
    (hfix : oadj laws (obend PB PY f) = f) :
    mateAdjoint (wordDagger laws) PB.P PY.P (wordRd laws (otwist laws g f)) = wordRd laws (otwist laws g f) := by
  rw [mateAdjoint_wordRd_otwist PB PY g hB hY hf, hfix]

/-! ### The middle pair -/

variable {d : Fin R.letters}

/-- **The nested pairing of the middle pair `[dᵛ, d]`.** -/
abbrev midPair (O₁ : OPairing laws [d] [R.dual d]) (O₂ : OPairing laws [R.dual d] [d]) :
    OPairing laws [R.dual d, d] [R.dual d, d] :=
  O₂.tensor O₁

/-- The middle pairing of two pairings fixed by a twist is fixed by it. -/
theorem fixed_midPair (O₁ : OPairing laws [d] [R.dual d]) (O₂ : OPairing laws [R.dual d] [d]) (g : R.Perms)
    (h₁ : O₁.Fixed g) (h₂ : O₂.Fixed g) : (midPair O₁ O₂).Fixed g :=
  fixed_tensor O₂ O₁ g h₂ h₁

end OPairing

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
