module

public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedChartLaws
public import SymPlGH.Evaluation.Odd.Record.Turned.Notation

/-!
# The inputs of the whole turned laws at a vacuum from laws of base data (Lemmas 13.27 and 15.17)

Lemmas 13.27 and 15.17 (the maps at a position are the slot twists of the maps at the base).

For base data of two blocks on `[d, dᵛ, d, dᵛ]` (passages `p_b` through `d`, `q_b` through `dᵛ`, charts `F_b` into the
middle pair), the turned actions `baseTurnD` and `baseTurnDv` are those of `BlockLetterActs`:

* `RecordDatum.oLeftModLaw_base_of_charts`, `RecordDatum.oRightModLaw_base_of_charts`: **the turned actions of the
  base data are modules for a crossed product of opened maps** whose readings are `κ`, `τ_b ≫ m_b`, when the readings
  of the charts and passages satisfy the chart and passage laws of `turnLeftPair_mul_of_charts` and
  `turnRightPair_mul_of_charts`;
* `RecordDatum.RecordVacua.wholeTurnedInputs_of_base`: **at a vacuum whose data are the slot twists of base data**,
  the crossed-product law of the base host and the module laws of the base turned actions give the five inputs of
  the whole turned laws.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Chains
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **The turned left action of base data**: the passage through `d`, then the right action through the chart. -/
def baseTurnD (d : Fin R.letters) (hdd : R.dual (R.dual d) = d)
    (p : R.OMap ([d, R.dual d, d, R.dual d] ++ [d]) ([d] ++ [d, R.dual d, d, R.dual d]))
    (F : R.OMap [d, R.dual d, d, R.dual d] [R.dual d, d]) : R.OMap ([d, R.dual d, d, R.dual d] ++ [d]) [d] :=
  ocomp laws (ocomp laws (rightActD laws d hdd) (otensor laws (oid laws [d]) F)) p

/-- **The turned right action of base data**: the return over `dᵛ` by the adjoint passage, then the left action
through the chart. -/
def baseTurnDv (d : Fin R.letters) (hdd : R.dual (R.dual d) = d)
    (p : R.OMap ([d, R.dual d, d, R.dual d] ++ [R.dual d]) ([R.dual d] ++ [d, R.dual d, d, R.dual d]))
    (F : R.OMap [d, R.dual d, d, R.dual d] [R.dual d, d]) :
    R.OMap ([R.dual d] ++ [d, R.dual d, d, R.dual d]) [R.dual d] :=
  ocomp laws (ocomp laws (leftActDv laws d hdd) (otensor laws F (oid laws [R.dual d]))) (oadj laws p)

variable {laws}

/-- The word reading of the base letter action is the right action of the middle end on the reading.
-/
theorem wordRd_actD_base {d : Fin R.letters} (hdd : R.dual (R.dual d) = d)
    {F : R.OMap [d, R.dual d, d, R.dual d] [R.dual d, d]} (hF : R.OBimod laws F) :
    wordRd laws (ocomp laws (rightActD laws d hdd) (otensor laws (oid laws [d]) F)) =
      algRightAct (midEnd laws d hdd).rightAct (wordRd laws F) := by
  unfold algRightAct
  rw [wordRd_ocomp laws (obimod_otensor (obimod_oid laws _) hF) (obimod_rightActD d hdd),
    wordRd_otensor laws (obimod_oid laws _) hF, wordRd_oid, MonoidalCategory.id_tensorHom, wordRd_rightActD]
  rfl

/-- The word reading of the base dual letter action is the left action of the middle end on the
reading. -/
theorem wordRd_actDv_base {d : Fin R.letters} (hdd : R.dual (R.dual d) = d)
    {F : R.OMap [d, R.dual d, d, R.dual d] [R.dual d, d]} (hF : R.OBimod laws F) :
    wordRd laws (ocomp laws (leftActDv laws d hdd) (otensor laws F (oid laws [R.dual d]))) =
      algLeftAct (midEnd laws d hdd).leftAct (wordRd laws F) := by
  unfold algLeftAct
  rw [wordRd_ocomp laws (obimod_otensor hF (obimod_oid laws _)) (obimod_leftActDv d hdd),
    wordRd_otensor laws hF (obimod_oid laws _), wordRd_oid, MonoidalCategory.tensorHom_id, wordRd_leftActDv]
  rfl

/-- The base turn is a bimodule map. -/
theorem obimod_baseTurnD {d : Fin R.letters} (hdd : R.dual (R.dual d) = d)
    {p : R.OMap ([d, R.dual d, d, R.dual d] ++ [d]) ([d] ++ [d, R.dual d, d, R.dual d])}
    {F : R.OMap [d, R.dual d, d, R.dual d] [R.dual d, d]} (hp : R.OBimod laws p) (hF : R.OBimod laws F) :
    R.OBimod laws (baseTurnD laws d hdd p F) :=
  obimod_ocomp (obimod_ocomp (obimod_rightActD d hdd) (obimod_otensor (obimod_oid laws _) hF)) hp

/-- The base dual turn is a bimodule map. -/
theorem obimod_baseTurnDv {d : Fin R.letters} (hdd : R.dual (R.dual d) = d)
    {p : R.OMap ([d, R.dual d, d, R.dual d] ++ [R.dual d]) ([R.dual d] ++ [d, R.dual d, d, R.dual d])}
    {F : R.OMap [d, R.dual d, d, R.dual d] [R.dual d, d]} (hp : R.OBimod laws p) (hF : R.OBimod laws F) :
    R.OBimod laws (baseTurnDv laws d hdd p F) :=
  obimod_ocomp (obimod_ocomp (obimod_leftActDv d hdd) (obimod_otensor hF (obimod_oid laws _))) (obimod_oadj laws hp)

/-- The word reading of the base turn is the turned right action of the middle end. -/
theorem wordRd_baseTurnD {d : Fin R.letters} (hdd : R.dual (R.dual d) = d)
    {p : R.OMap ([d, R.dual d, d, R.dual d] ++ [d]) ([d] ++ [d, R.dual d, d, R.dual d])}
    {F : R.OMap [d, R.dual d, d, R.dual d] [R.dual d, d]} (hp : R.OBimod laws p) (hF : R.OBimod laws F) :
    wordRd laws (baseTurnD laws d hdd p F) =
      turnLeftAct (wordRd laws p) (algRightAct (midEnd laws d hdd).rightAct (wordRd laws F)) := by
  unfold baseTurnD turnLeftAct
  rw [wordRd_ocomp laws hp (obimod_ocomp (obimod_rightActD d hdd) (obimod_otensor (obimod_oid laws _) hF)),
    wordRd_actD_base hdd hF]
  rfl

/-- The word reading of the base dual turn is the turned left action of the middle end. -/
theorem wordRd_baseTurnDv {d : Fin R.letters} (hdd : R.dual (R.dual d) = d)
    {p : R.OMap ([d, R.dual d, d, R.dual d] ++ [R.dual d]) ([R.dual d] ++ [d, R.dual d, d, R.dual d])}
    {F : R.OMap [d, R.dual d, d, R.dual d] [R.dual d, d]} (hp : R.OBimod laws p) (hF : R.OBimod laws F) :
    wordRd laws (baseTurnDv laws d hdd p F) =
      turnRightAct (wordRd laws (oadj laws p)) (algLeftAct (midEnd laws d hdd).leftAct (wordRd laws F)) := by
  unfold baseTurnDv turnRightAct
  rw [wordRd_ocomp laws (obimod_oadj laws hp)
      (obimod_ocomp (obimod_leftActDv d hdd) (obimod_otensor hF (obimod_oid laws _))),
    wordRd_actDv_base hdd hF]
  rfl

section Base

variable {d : Fin R.letters} (hdd : R.dual (R.dual d) = d)

set_option hygiene false in
local notation "BWd" => (⟨[d, R.dual d, d, R.dual d]⟩ : WordCat laws)

set_option hygiene false in
local notation "Pd" => (⟨[d]⟩ : WordCat laws)

set_option hygiene false in
local notation "Pv" => (⟨[R.dual d]⟩ : WordCat laws)

open scoped Notation.ρB_B_etc

end Base

namespace RecordVacua

variable {X : RecordVacua laws} {d : Fin R.letters}

set_option hygiene false in
local notation "BWd" => (⟨[d, R.dual d, d, R.dual d]⟩ : WordCat laws)

/-- **The five inputs of the whole turned laws at a vacuum whose data are the slot twists of base data**
(Lemmas 13.27 and 15.17): when the projection, the product, the passages, the passages of the
blocks and their charts at `v` are the twists by `g` of base data whose braided-opposite product is `ξ` times the
crossed product of `m₁₀`, `m₂₀` through `κ₀` and whose turned actions are modules for it, the product of the host of
`v` is, through the identification of the host with the two blocks, a scaled crossed product, it absorbs the
projection, and the turned actions of the two blocks are modules for the crossed product. -/
theorem wholeTurnedInputs_of_base (hX : X.RecordLaws) {B : X.BlockLetterActs d} (hB : B.Obimod) (ξ : L.K)
    (v : X.V) (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d]) (g : R.Perms)
    {e₀ : R.OMap (X.host v) (X.host v)} {mul₀ : R.OMap (X.host v ++ X.host v) (X.host v)}
    {pass₀ : ∀ c, R.OMap (X.host v ++ [c]) ([c] ++ X.host v)}
    {p₀ : Bool → R.OMap ([d, R.dual d, d, R.dual d] ++ [d]) ([d] ++ [d, R.dual d, d, R.dual d])}
    {q₀ : Bool → R.OMap ([d, R.dual d, d, R.dual d] ++ [R.dual d]) ([R.dual d] ++ [d, R.dual d, d, R.dual d])}
    {F₀ : Bool → R.OMap [d, R.dual d, d, R.dual d] [R.dual d, d]}
    {κ₀ : R.OMap ([d, R.dual d, d, R.dual d] ++ [d, R.dual d, d, R.dual d])
      ([d, R.dual d, d, R.dual d] ++ [d, R.dual d, d, R.dual d])}
    {m₁₀ m₂₀ : R.OMap ([d, R.dual d, d, R.dual d] ++ [d, R.dual d, d, R.dual d]) [d, R.dual d, d, R.dual d]}
    (he : X.e v = otwist laws g e₀) (hm : X.mul v = otwist laws g mul₀)
    (hp : ∀ c, X.pass v c = otwist laws g (pass₀ c)) (hpD : ∀ b, B.passD v b = otwist laws g (p₀ b))
    (hpDv : ∀ b, B.passDv v b = otwist laws g (q₀ b)) (hc : ∀ b, B.chart v b = otwist laws g (F₀ b))
    (he₀ : R.LeftLinear e₀) (hm₀ : R.LeftLinear mul₀) (hp₀ : ∀ b, R.OBimod laws (p₀ b))
    (hq₀ : ∀ b, R.OBimod laws (q₀ b)) (hF₀ : ∀ b, R.OBimod laws (F₀ b)) (hκ₀ : R.OBimod laws κ₀)
    (h₁₀ : R.OBimod laws m₁₀) (h₂₀ : R.OBimod laws m₂₀)
    (hN₀ : OCrossedHostLaw laws (a := [d, R.dual d, d, R.dual d]) (b := [d, R.dual d, d, R.dual d]) hH ξ e₀ mul₀
      pass₀ κ₀ m₁₀ m₂₀)
    (hT₀ : OLeftModLaw laws (ocrossedMul laws κ₀ m₁₀ m₂₀)
      (otensorAct laws (baseTurnD laws d B.hdd (p₀ true) (F₀ true)) (baseTurnD laws d B.hdd (p₀ false) (F₀ false))))
    (hT₀' : ORightModLaw laws (ocrossedMul laws κ₀ m₁₀ m₂₀)
      (otensorActR laws (baseTurnDv laws d B.hdd (q₀ true) (F₀ true))
        (baseTurnDv laws d B.hdd (q₀ false) (F₀ false)))) :
    ∃ (κ : BWd ⊗ BWd ⟶ BWd ⊗ BWd) (m₁ m₂ : BWd ⊗ BWd ⟶ BWd),
      X.rX v v ≫ X.rM v =
          ((hostBlocksIso (X := X) v hH).hom ⊗ₘ (hostBlocksIso (X := X) v hH).hom) ≫
          (L.complexEmbedding ξ • crossedMul κ m₁ m₂) ≫ (hostBlocksIso (X := X) v hH).inv ∧
        (X.rX v v ≫ X.rM v) ≫ X.rE v = X.rX v v ≫ X.rM v ∧
        (X.rE v ⊗ₘ X.rE v) ≫ X.rX v v ≫ X.rM v = X.rX v v ≫ X.rM v ∧
        (crossedMul κ m₁ m₂ ▷ (⟨[d]⟩ : WordCat laws)) ≫
            tensorAct (turnLeftAct (wordRd laws (B.passD v true)) (wordRd laws (B.actD v true)))
              (turnLeftAct (wordRd laws (B.passD v false)) (wordRd laws (B.actD v false))) =
          (α_ _ _ _).hom ≫ (_ ◁ tensorAct (turnLeftAct (wordRd laws (B.passD v true)) (wordRd laws (B.actD v true)))
              (turnLeftAct (wordRd laws (B.passD v false)) (wordRd laws (B.actD v false)))) ≫
            tensorAct (turnLeftAct (wordRd laws (B.passD v true)) (wordRd laws (B.actD v true)))
              (turnLeftAct (wordRd laws (B.passD v false)) (wordRd laws (B.actD v false))) ∧
        ((⟨[R.dual d]⟩ : WordCat laws) ◁ crossedMul κ m₁ m₂) ≫
            tensorActR (turnRightAct (wordRd laws (oadj laws (B.passDv v true))) (wordRd laws (B.actDv v true)))
              (turnRightAct (wordRd laws (oadj laws (B.passDv v false))) (wordRd laws (B.actDv v false))) =
          (α_ _ _ _).inv ≫
            (tensorActR (turnRightAct (wordRd laws (oadj laws (B.passDv v true))) (wordRd laws (B.actDv v true)))
              (turnRightAct (wordRd laws (oadj laws (B.passDv v false))) (wordRd laws (B.actDv v false))) ▷ _) ≫
            tensorActR (turnRightAct (wordRd laws (oadj laws (B.passDv v true))) (wordRd laws (B.actDv v true)))
              (turnRightAct (wordRd laws (oadj laws (B.passDv v false))) (wordRd laws (B.actDv v false))) := by
  have ht : ∀ b, B.turnD v b = otwist laws g (baseTurnD laws d B.hdd (p₀ b) (F₀ b)) := fun b =>
    BlockLetterActs.turnD_eq_otwist B v b g (p₀ b) (F₀ b) (hpD b) (hc b)
  have htv : ∀ b, B.turnDv v b = otwist laws g (baseTurnDv laws d B.hdd (q₀ b) (F₀ b)) := fun b =>
    BlockLetterActs.turnDv_eq_otwist B v b g (q₀ b) (F₀ b) (hpDv b) (hc b)
  obtain ⟨hN, hT, hT'⟩ := crossedLaws_of_twist ξ v hH g he hm hp ht htv he₀ hm₀
    (obimod_baseTurnD B.hdd (hp₀ true) (hF₀ true)).1 (obimod_baseTurnDv B.hdd (hq₀ false) (hF₀ false)).1 hN₀ hT₀ hT₀'
  exact ⟨_, _, _, wholeTurnedInputs_of_laws hX hB ξ v hH (obimod_otwist laws g hκ₀) (obimod_otwist laws g h₁₀)
    (obimod_otwist laws g h₂₀) hN hT hT'⟩

end RecordVacua

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
