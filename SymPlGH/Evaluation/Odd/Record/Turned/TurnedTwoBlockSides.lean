module

public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedActMates
public import SymPlGH.Decision.Spaces.Pair.LetterActionTwoBlocks

/-!
# The turned one-letter actions of a host of two blocks on a passing element (Lemma 15.17)

Lemma 15.17 (each block is brought past the letter by its half-passage and acts in the middle by
the `C`-actions, the second block first), Lemma 15.17.

For the block data `B` of a host of two blocks `[d, dᵛ, d, dᵛ]` and a pairing of `[dᵛ]` with `[d]` whose evaluation
is the cap of `d`:

* `RecordVacua.wordRd_turnedSideRU_eq`, `RecordVacua.wordRd_turnedSideLU_eq`: the readings of the turned actions of
  the host on `d` and on `dᵛ` are the two-block actions `twoBlockSideR`, `twoBlockSideL` of the passages, the returns
  and the charts of the blocks;
* `RecordVacua.turnedSides_element`: **the turned actions of the host on an element passing the blocks are the
  actions of one element of the middle pair** (`Decision.Spaces.Pair.twoBlock_elementActs`): the image of the element
  of the host under the chart of the two blocks `twoBlockChart c F_t F_f`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Decision.Spaces.Pair (chartActR chartActL elementActR elementActL twoBlockSideR twoBlockSideL
  twoBlockChart twoBlock_elementActs)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- An element of a word carried along an equality of words, beside a word on the right. -/
theorem whiskerRight_eqToHom_word {H H' : List (Fin R.letters)} (e : H = H') (a : 𝟙_ (WordCat laws) ⟶ ⟨H⟩)
    (y : List (Fin R.letters)) :
    (a ▷ (⟨y⟩ : WordCat laws)) ≫ eqToHom (congrArg (WordCat.mk (laws := laws)) (congrArg (· ++ y) e)) =
      (a ≫ eqToHom (congrArg (WordCat.mk (laws := laws)) e)) ▷ (⟨y⟩ : WordCat laws) := by
  subst e
  simp

/-- An element of a word carried along an equality of words, beside a word on the left. -/
theorem whiskerLeft_eqToHom_word {H H' : List (Fin R.letters)} (e : H = H') (a : 𝟙_ (WordCat laws) ⟶ ⟨H⟩)
    (x : List (Fin R.letters)) :
    ((⟨x⟩ : WordCat laws) ◁ a) ≫ eqToHom (congrArg (WordCat.mk (laws := laws)) (congrArg (x ++ ·) e)) =
      (⟨x⟩ : WordCat laws) ◁ (a ≫ eqToHom (congrArg (WordCat.mk (laws := laws)) e)) := by
  subst e
  simp

set_option hygiene false in
local notation "Bw" => (⟨[d, R.dual d, d, R.dual d]⟩ : WordCat laws)

set_option hygiene false in
local notation "Xw" => (⟨[R.dual d]⟩ : WordCat laws)

set_option hygiene false in
local notation "Yw" => (⟨[d]⟩ : WordCat laws)

namespace RecordVacua

variable {X : RecordVacua laws} {d : Fin R.letters} (B : X.BlockLetterActs d) (hB : B.Obimod)
  (P : ExactPairing (⟨[R.dual d]⟩ : WordCat laws) ⟨[d]⟩)
  (hε : P.evaluation' = wordRd laws (capDual laws d B.hdd))
include hB hε

/-- **The reading of the turned action of the host on `d` is the two-block action** of the passages and the charts of
the blocks, after the identification of the host with its two blocks. -/
theorem wordRd_turnedSideRU_eq (v : X.V) (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d]) :
    letI := P
    wordRd laws (X.turnedSideRU B v hH) =
      eqToHom (congrArg (WordCat.mk (laws := laws)) (congrArg (· ++ [d]) hH)) ≫
        twoBlockSideR Xw ⟨[d]⟩ (wordRd laws (B.passD v true))
          (wordRd laws (B.passD v false)) (wordRd laws (B.chart v true)) (wordRd laws (B.chart v false)) := by
  let _ := P
  have ht := fun b => wordRd_ocomp laws (hB.passD v b) (obimod_actD hB v b)
  unfold turnedSideRU
  rw [wordRd_ocast, wordRd_ocomp laws (obimod_otensor (obimod_oid laws _) (obimod_turnD hB v false))
      (obimod_turnD hB v true), wordRd_otensor_oid_left laws _ (obimod_turnD hB v false)]
  unfold BlockLetterActs.turnD
  rw [ht, ht, B.wordRd_actD hB P hε, B.wordRd_actD hB P hε, eqToHom_refl, Category.comp_id, twoBlockSideR,
    show (α_ Bw ⟨[d, R.dual d, d, R.dual d]⟩ ⟨[d]⟩).hom = 𝟙 _ from rfl,
    Category.id_comp]

/-- **The reading of the turned action of the host on `dᵛ` is the two-block action** of the returns and the charts of
the blocks, after the identification of the host with its two blocks. -/
theorem wordRd_turnedSideLU_eq (v : X.V) (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d]) :
    letI := P
    wordRd laws (X.turnedSideLU B v hH) =
      eqToHom (congrArg (WordCat.mk (laws := laws)) (congrArg ([R.dual d] ++ ·) hH)) ≫
        twoBlockSideL Xw ⟨[d]⟩ ((wordDagger laws).adjoint (wordRd laws (B.passDv v true)))
          ((wordDagger laws).adjoint (wordRd laws (B.passDv v false))) (wordRd laws (B.chart v true))
          (wordRd laws (B.chart v false)) := by
  let _ := P
  have ht := fun b => wordRd_ocomp laws (obimod_oadj laws (hB.passDv v b)) (obimod_actDv hB v b)
  unfold turnedSideLU
  rw [wordRd_ocast, wordRd_ocomp laws (obimod_otensor (obimod_turnDv hB v true) (obimod_oid laws _))
      (obimod_turnDv hB v false), wordRd_otensor_oid_right laws (obimod_turnDv hB v true) _]
  unfold BlockLetterActs.turnDv
  rw [ht, ht, B.wordRd_actDv hB P hε, B.wordRd_actDv hB P hε, wordRd_oadj laws (hB.passDv v true),
    wordRd_oadj laws (hB.passDv v false), eqToHom_refl, Category.comp_id, twoBlockSideL,
    show (α_ Xw ⟨[d, R.dual d, d, R.dual d]⟩ ⟨[d, R.dual d, d, R.dual d]⟩).inv = 𝟙 _
      from rfl, Category.id_comp]

/-- **The turned actions of the host on an element passing its blocks are the actions of one element of the middle
pair** (Lemma 15.17): for an element `a` of the host whose image `a'` on the two blocks passes the cable of the
passages of the blocks through `d` and the cable of their returns over `dᵛ`, the passage of the first block being
natural for the chart action of the second through crosses `c`, `c'` agreeing on `a'`, the turned action of the host
on `d` beside `a` is the right action of `a' (twoBlockChart c F_t F_f)` and its turned action on `dᵛ` the left
action. -/
theorem turnedSides_element (v : X.V) (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d])
    (a : 𝟙_ (WordCat laws) ⟶ X.rH v)
    (c c' : Bw ⊗ ⟨[d, R.dual d, d, R.dual d]⟩ ⟶
      Bw ⊗ ⟨[d, R.dual d, d, R.dual d]⟩)
    (hP : letI := P
      ((a ≫ eqToHom (congrArg (WordCat.mk (laws := laws)) hH)) ▷ Yw) ≫ (α_ Bw Bw Yw).hom ≫
        (Bw ◁ wordRd laws (B.passD v false)) ≫ (α_ Bw Yw Bw).inv ≫
        (wordRd laws (B.passD v true) ▷ Bw) ≫ (α_ Yw Bw Bw).hom =
      (λ_ Yw).hom ≫ (ρ_ Yw).inv ≫
        (Yw ◁ (a ≫ eqToHom (congrArg (WordCat.mk (laws := laws)) hH))))
    (hN : letI := P
      (Bw ◁
          chartActR Xw ⟨[d]⟩ (wordRd laws (B.chart v false))) ≫
        wordRd laws (B.passD v true) =
      (α_ Bw Yw Bw).inv ≫ (wordRd laws (B.passD v true) ▷ Bw) ≫
        (α_ Yw Bw Bw).hom ≫ (Yw ◁ c) ≫ (α_ Yw Bw Bw).inv ≫
        (chartActR Xw ⟨[d]⟩ (wordRd laws (B.chart v false)) ▷
          Bw))
    (hP' : letI := P
      (Xw ◁ (a ≫ eqToHom (congrArg (WordCat.mk (laws := laws)) hH))) ≫
        (α_ Xw Bw Bw).inv ≫ ((wordDagger laws).adjoint (wordRd laws (B.passDv v true)) ▷
          Bw) ≫ (α_ Bw Xw Bw).hom ≫
        (Bw ◁
          (wordDagger laws).adjoint (wordRd laws (B.passDv v false))) ≫ (α_ Bw Bw Xw).inv =
      (ρ_ Xw).hom ≫ (λ_ Xw).inv ≫
        ((a ≫ eqToHom (congrArg (WordCat.mk (laws := laws)) hH)) ▷ Xw))
    (hN' : letI := P
      (chartActL Xw ⟨[d]⟩ (wordRd laws (B.chart v true)) ▷
          Bw) ≫
        (wordDagger laws).adjoint (wordRd laws (B.passDv v false)) =
      (α_ Bw Xw Bw).hom ≫ (Bw ◁
          (wordDagger laws).adjoint (wordRd laws (B.passDv v false))) ≫ (α_ Bw Bw Xw).inv ≫
        (c' ▷ Xw) ≫ (α_ Bw Bw Xw).hom ≫
        (Bw ◁
          chartActL Xw ⟨[d]⟩ (wordRd laws (B.chart v true))))
    (hc : (a ≫ eqToHom (congrArg (WordCat.mk (laws := laws)) hH)) ≫ c =
      (a ≫ eqToHom (congrArg (WordCat.mk (laws := laws)) hH)) ≫ c') :
    letI := P
    (λ_ Yw).inv ≫ (a ▷ Yw) ≫ wordRd laws (X.turnedSideRU B v hH) =
        elementActR Xw ⟨[d]⟩ ((a ≫ eqToHom (congrArg (WordCat.mk (laws := laws)) hH)) ≫
          twoBlockChart Xw ⟨[d]⟩ c (wordRd laws (B.chart v true))
            (wordRd laws (B.chart v false))) ∧
      (ρ_ Xw).inv ≫ (Xw ◁ a) ≫
          wordRd laws (X.turnedSideLU B v hH) =
        elementActL Xw ⟨[d]⟩ ((a ≫ eqToHom (congrArg (WordCat.mk (laws := laws)) hH)) ≫
          twoBlockChart Xw ⟨[d]⟩ c (wordRd laws (B.chart v true))
            (wordRd laws (B.chart v false))) := by
  let _ := P
  have h := twoBlock_elementActs (X := Xw) (Y := Yw)
    (p₁ := wordRd laws (B.passD v true)) (p₂ := wordRd laws (B.passD v false))
    (q₁ := (wordDagger laws).adjoint (wordRd laws (B.passDv v true)))
    (q₂ := (wordDagger laws).adjoint (wordRd laws (B.passDv v false)))
    (F₁ := wordRd laws (B.chart v true)) (F₂ := wordRd laws (B.chart v false))
    (a ≫ eqToHom (congrArg (WordCat.mk (laws := laws)) hH)) c c' hP hN hP' hN' hc
  constructor
  · rw [wordRd_turnedSideRU_eq B hB P hε v hH, ← Category.assoc (a ▷ _), whiskerRight_eqToHom_word hH a [d]]
    exact h.1
  · rw [wordRd_turnedSideLU_eq B hB P hε v hH, ← Category.assoc (_ ◁ a), whiskerLeft_eqToHom_word hH a [R.dual d]]
    exact h.2

end RecordVacua

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
