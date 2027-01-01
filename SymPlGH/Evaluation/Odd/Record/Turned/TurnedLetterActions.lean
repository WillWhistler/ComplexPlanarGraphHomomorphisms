module

public import SymPlGH.Evaluation.Odd.Record.Whole.WholeExteriorFusedPairs

/-!
# The one-letter turned actions of a host of two blocks (Lemma 15.17)

Lemma 15.17 (the code is brought past `Vᵛ` by its half-passage and acts on `Wᵛ e` and `eW` in
the middle by the `C`-actions: the right action on `Sᵛ`, the left action on `S`; the right action of the lifted
opposite is `ℓ r⁻¹`), Lemma 15.16.

For a host of two blocks `[d, dᵛ, d, dᵛ]` (the first block `true`, the second `false`), the data
`RecordVacua.BlockLetterActs`: for every vacuum and block, its passages through `d` and `dᵛ` and its chart
`F_b : [d, dᵛ, d, dᵛ] ⟶ [dᵛ, d]` (the `C`-leg of the block, landing in the middle pair). The actions of a block act
through the middle pair:

* `BlockLetterActs.actD`: **the right `C`-action on `d`**, `(d ◁ F_b) ≫ rightActD`, with `rightActD` the cap of
  `d` with `dᵛ` on the first two letters of `[d, dᵛ, d]` (`RecordDatum.rightActD`);
* `BlockLetterActs.actDv`: **the left `C`-action on `dᵛ`**, `(F_b ▷ dᵛ) ≫ leftActDv`, with `leftActDv` the cap of
  `d` with `dᵛ` on the last two letters of `[dᵛ, d, dᵛ]` (`RecordDatum.leftActDv`);
* `BlockLetterActs.turnD`: the block passes `d`, then acts on it; `BlockLetterActs.turnDv`: the block returns over
  `dᵛ` by the adjoint passage, then acts on it;
* `RecordVacua.turnedSideRU`: **the left action of the host on the letter `d`**: each block passes `d` and acts on
  it, the second block first; `RecordVacua.turnedSideR`: after the cut of a block of the vacuum, at a scale `ξ`;
* `RecordVacua.turnedSideLU`: **the right action of the host on the letter `dᵛ`**: each block returns over `dᵛ` and
  acts on it, the first block first; `RecordVacua.turnedSideL`: after the cut of a block, at a scale `ξ`;
* their bimodule property from that of the passages and the charts.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

variable (laws) in
/-- **The right action of the middle pair on `d`** (Lemma 15.17): on `[d, dᵛ, d]`, the cap of `d` with `dᵛ` on the
first two letters; the last letter remains. -/
def rightActD (d : Fin R.letters) (hdd : R.dual (R.dual d) = d) : R.OMap ([d] ++ [R.dual d, d]) [d] :=
  otensor laws (capDual laws d hdd) (oid laws [d])

variable (laws) in
/-- **The left action of the middle pair on `dᵛ`** (Lemma 15.17): on `[dᵛ, d, dᵛ]`, the cap of `d` with `dᵛ` on the
last two letters; the first letter remains. -/
def leftActDv (d : Fin R.letters) (hdd : R.dual (R.dual d) = d) : R.OMap ([R.dual d, d] ++ [R.dual d]) [R.dual d] :=
  otensor laws (oid laws [R.dual d]) (capDual laws d hdd)

/-- The right action of the dual letter is a bimodule map. -/
theorem obimod_rightActD (d : Fin R.letters) (hdd : R.dual (R.dual d) = d) : R.OBimod laws (rightActD laws d hdd) :=
  obimod_otensor (obimod_capDual d hdd) (obimod_oid laws _)

/-- The left action of the dual letter is a bimodule map. -/
theorem obimod_leftActDv (d : Fin R.letters) (hdd : R.dual (R.dual d) = d) : R.OBimod laws (leftActDv laws d hdd) :=
  obimod_otensor (obimod_oid laws _) (obimod_capDual d hdd)

namespace RecordVacua

variable (X : RecordVacua laws) (d : Fin R.letters)

/-- **The passages and the charts of the two blocks of the hosts**: for every vacuum, the block `b` (`true` the first,
`false` the second) of `[d, dᵛ, d, dᵛ]` passes `d` and `dᵛ`, and has its chart into the middle pair `[dᵛ, d]`. -/
structure BlockLetterActs where
  /-- The passage of the block `b` of the host of `v` through the letter `d`. -/
  passD : X.V → Bool → R.OMap ([d, R.dual d, d, R.dual d] ++ [d]) ([d] ++ [d, R.dual d, d, R.dual d])
  /-- The passage of the block `b` of the host of `v` through the letter `dᵛ`. -/
  passDv : X.V → Bool →
    R.OMap ([d, R.dual d, d, R.dual d] ++ [R.dual d]) ([R.dual d] ++ [d, R.dual d, d, R.dual d])
  /-- The chart of the block `b` of the host of `v` into the middle pair `[dᵛ, d]`. -/
  chart : X.V → Bool → R.OMap [d, R.dual d, d, R.dual d] [R.dual d, d]
  /-- The letter `d` is the dual of its dual. -/
  hdd : R.dual (R.dual d) = d

variable {X d}

/-- **The right action of a block on `d`** through its chart: `(d ◁ F_b) ≫ rightActD`. -/
def BlockLetterActs.actD (B : X.BlockLetterActs d) (v : X.V) (b : Bool) :
    R.OMap ([d] ++ [d, R.dual d, d, R.dual d]) [d] :=
  ocomp laws (rightActD laws d B.hdd) (otensor laws (oid laws [d]) (B.chart v b))

/-- **The left action of a block on `dᵛ`** through its chart: `(F_b ▷ dᵛ) ≫ leftActDv`. -/
def BlockLetterActs.actDv (B : X.BlockLetterActs d) (v : X.V) (b : Bool) :
    R.OMap ([d, R.dual d, d, R.dual d] ++ [R.dual d]) [R.dual d] :=
  ocomp laws (leftActDv laws d B.hdd) (otensor laws (B.chart v b) (oid laws [R.dual d]))

/-- **The turned left action of a block on `d`**: it passes `d`, then acts on it from the right. -/
def BlockLetterActs.turnD (B : X.BlockLetterActs d) (v : X.V) (b : Bool) :
    R.OMap ([d, R.dual d, d, R.dual d] ++ [d]) [d] :=
  ocomp laws (B.actD v b) (B.passD v b)

/-- **The turned right action of a block on `dᵛ`**: it returns over `dᵛ` by the adjoint passage, then acts on it
from the left. -/
def BlockLetterActs.turnDv (B : X.BlockLetterActs d) (v : X.V) (b : Bool) :
    R.OMap ([R.dual d] ++ [d, R.dual d, d, R.dual d]) [R.dual d] :=
  ocomp laws (B.actDv v b) (oadj laws (B.passDv v b))

/-- **The left action of the host on the letter `d`** (Lemma 15.17): the second block acts first by its
turned action, then the first. -/
def turnedSideRU (B : X.BlockLetterActs d) (v : X.V)
    (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d]) :
    R.OMap (X.host v ++ [d]) [d] :=
  ocast R (by rw [hH]; rfl) rfl
    (ocomp laws (B.turnD v true) (otensor laws (oid laws [d, R.dual d, d, R.dual d]) (B.turnD v false)) :
      R.OMap ([d, R.dual d, d, R.dual d] ++ ([d, R.dual d, d, R.dual d] ++ [d])) [d])

/-- **The right action of the host on the letter `dᵛ`** (Lemma 15.17): the first block acts first by its
turned right action, then the second. -/
def turnedSideLU (B : X.BlockLetterActs d) (v : X.V)
    (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d]) :
    R.OMap ([R.dual d] ++ X.host v) [R.dual d] :=
  ocast R (by rw [hH]; rfl) rfl
    (ocomp laws (B.turnDv v false)
        (otensor laws (B.turnDv v true) (oid laws [d, R.dual d, d, R.dual d])) :
      R.OMap (([R.dual d] ++ [d, R.dual d, d, R.dual d]) ++ [d, R.dual d, d, R.dual d]) [R.dual d])

/-- **The left action of the host on `d` after the cut of the block `i` of the vacuum, at the scale `ξ`.** -/
def turnedSideR (B : X.BlockLetterActs d) (ξ : L.K) (v : X.V) (i : X.ι v)
    (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d]) :
    R.OMap (X.host v ++ [d]) [d] :=
  ξ • ocomp laws (X.turnedSideRU B v hH) (otensor laws (X.Q v i) (oid laws [d]))

/-- **The right action of the host on `dᵛ` after the cut of the block `j` of the vacuum, at the scale `ξ`.** -/
def turnedSideL (B : X.BlockLetterActs d) (ξ : L.K) (v : X.V) (j : X.ι v)
    (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d]) :
    R.OMap ([R.dual d] ++ X.host v) [R.dual d] :=
  ξ • ocomp laws (X.turnedSideLU B v hH) (otensor laws (oid laws [R.dual d]) (X.Q v j))

/-- **The block data are bimodule maps.** -/
structure BlockLetterActs.Obimod (B : X.BlockLetterActs d) : Prop where
  passD : ∀ v b, R.OBimod laws (B.passD v b)
  passDv : ∀ v b, R.OBimod laws (B.passDv v b)
  chart : ∀ v b, R.OBimod laws (B.chart v b)

variable {B : X.BlockLetterActs d} (hB : B.Obimod)
include hB

/-- Each letter action is a bimodule map. -/
theorem obimod_actD (v : X.V) (b : Bool) : R.OBimod laws (B.actD v b) :=
  obimod_ocomp (obimod_rightActD d B.hdd) (obimod_otensor (obimod_oid laws _) (hB.chart v b))

/-- Each dual letter action is a bimodule map. -/
theorem obimod_actDv (v : X.V) (b : Bool) : R.OBimod laws (B.actDv v b) :=
  obimod_ocomp (obimod_leftActDv d B.hdd) (obimod_otensor (hB.chart v b) (obimod_oid laws _))

/-- Each turned letter is a bimodule map. -/
theorem obimod_turnD (v : X.V) (b : Bool) : R.OBimod laws (B.turnD v b) :=
  obimod_ocomp (obimod_actD hB v b) (hB.passD v b)

/-- Each turned dual letter is a bimodule map. -/
theorem obimod_turnDv (v : X.V) (b : Bool) : R.OBimod laws (B.turnDv v b) :=
  obimod_ocomp (obimod_actDv hB v b) (obimod_oadj laws (hB.passDv v b))

/-- The turned right side unit is a bimodule map. -/
theorem obimod_turnedSideRU (v : X.V) (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d]) :
    R.OBimod laws (X.turnedSideRU B v hH) :=
  obimod_ocast _ _ (obimod_ocomp (obimod_turnD hB v true)
    (obimod_otensor (obimod_oid laws _) (obimod_turnD hB v false)))

/-- The turned left side unit is a bimodule map. -/
theorem obimod_turnedSideLU (v : X.V) (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d]) :
    R.OBimod laws (X.turnedSideLU B v hH) :=
  obimod_ocast _ _ (obimod_ocomp (obimod_turnDv hB v false)
    (obimod_otensor (obimod_turnDv hB v true) (obimod_oid laws _)))

/-- The turned right side is a bimodule map. -/
theorem obimod_turnedSideR (ξ : L.K) (v : X.V) (i : X.ι v)
    (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d]) :
    R.OBimod laws (X.turnedSideR B ξ v i hH) :=
  obimod_smul ξ <| obimod_ocomp (obimod_turnedSideRU hB v hH)
    (obimod_otensor (X.obimod_Q v i) (obimod_oid laws _))

/-- The turned left side is a bimodule map. -/
theorem obimod_turnedSideL (ξ : L.K) (v : X.V) (j : X.ι v)
    (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d]) :
    R.OBimod laws (X.turnedSideL B ξ v j hH) :=
  obimod_smul ξ <| obimod_ocomp (obimod_turnedSideLU hB v hH)
    (obimod_otensor (obimod_oid laws _) (X.obimod_Q v j))

end RecordVacua

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
