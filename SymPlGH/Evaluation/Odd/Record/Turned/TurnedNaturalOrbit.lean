module

public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedTwoBlockSides
public import SymPlGH.Evaluation.Odd.Record.Copy.CopyCutPositions
public import SymPlGH.Evaluation.Odd.Record.Turned.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The passage of a block natural for the chart action of the other block, at the positions of an
orbit (Lemmas 13.27 and 15.17)

Lemma 15.17 (the `C`-actions are natural for the code passages), Lemma 15.17
(the two actions commute through the crossing of the two vacua), Lemma 13.27 (the data at a position
are the slot twists of the data at the base).

For block data whose passages and charts at a position are the maps at the position of base passages and charts, and
caps of the middle pair fixed by the slot twists:

* `RecordDatum.RecordVacua.passD_natural_of_orbit`: **the passage of the first block through `d` is natural for the
  right chart action of the second block through the cross `c`** at the position (the premise `hN` of
  `RecordVacua.turnedCut_element_of_strands`), `c` the reading of the map at the position of a base cross, when this
  holds at the base;
* `RecordDatum.RecordVacua.passDv_return_natural_of_orbit`: **the return of the second block over `dᵛ` is natural for
  the left chart action of the first block through the cross `c'`** (the premise `hN'`), when this holds at the base.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces.Pair
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace RecordVacua

set_option hygiene false in
local notation "Bw" => (⟨[d, R.dual d, d, R.dual d]⟩ : WordCat laws)

open scoped Notation.bw

variable {X : RecordVacua laws} {d : Fin R.letters} {B : X.BlockLetterActs d} (hB : B.Obimod)
  (P : ExactPairing (⟨[R.dual d]⟩ : WordCat laws) ⟨[d]⟩) (hε : P.evaluation' = wordRd laws (capDual laws d B.hdd))
include hB hε

set_option maxHeartbeats 400000 in
/-- **The passage of the first block through `d` is natural for the right chart action of the second block through
the cross `c`** at a position of a slot orbit (Lemmas 13.27 and 15.17), when the passage and the chart at
the position are the maps at the position of base maps for which this holds at the base. -/
theorem passD_natural_of_orbit (O : SlotOrbit R) (v : X.V) (p : O.V)
    (hR : ∀ k, otwist laws k (rightActD laws d B.hdd) = rightActD laws d B.hdd)
    (D₀ : R.OMap (bw ++ [d]) ([d] ++ bw)) (F₀ : R.OMap bw [R.dual d, d]) (c₀ : R.OMap (bw ++ bw) (bw ++ bw))
    (hD₀ : R.OBimod laws D₀) (hF₀ : R.OBimod laws F₀) (hc₀ : R.OBimod laws c₀)
    (hD : B.passD v true = O.mapAt laws D₀ p) (hF : B.chart v false = O.mapAt laws F₀ p)
    (H : ocomp laws D₀ (otensor laws (oid laws bw)
        (ocomp laws (rightActD laws d B.hdd) (otensor laws (oid laws [d]) F₀)) :
          R.OMap (bw ++ ([d] ++ bw)) (bw ++ [d])) =
      ocomp laws (otensor laws (ocomp laws (rightActD laws d B.hdd) (otensor laws (oid laws [d]) F₀))
          (oid laws bw) : R.OMap (([d] ++ bw) ++ bw) ([d] ++ bw))
        (ocomp laws (otensor laws (oid laws [d]) c₀ : R.OMap ([d] ++ (bw ++ bw)) ([d] ++ (bw ++ bw)))
          (otensor laws D₀ (oid laws bw) : R.OMap ((bw ++ [d]) ++ bw) (([d] ++ bw) ++ bw)))) :
    letI := P
    (Bw ◁ chartActR (⟨[R.dual d]⟩ : WordCat laws) ⟨[d]⟩ (wordRd laws (B.chart v false))) ≫
        wordRd laws (B.passD v true) =
      (α_ Bw (⟨[d]⟩ : WordCat laws) Bw).inv ≫ (wordRd laws (B.passD v true) ▷ Bw) ≫
        (α_ (⟨[d]⟩ : WordCat laws) Bw Bw).hom ≫ ((⟨[d]⟩ : WordCat laws) ◁ wordRd laws (O.mapAt laws c₀ p)) ≫
        (α_ (⟨[d]⟩ : WordCat laws) Bw Bw).inv ≫
        (chartActR (⟨[R.dual d]⟩ : WordCat laws) ⟨[d]⟩ (wordRd laws (B.chart v false)) ▷ Bw) := by
  let _ := P
  have hRl : R.LeftLinear (rightActD laws d B.hdd) := (obimod_rightActD (laws := laws) d B.hdd).1
  have hA₀ : R.OBimod laws (ocomp laws (rightActD laws d B.hdd) (otensor laws (oid laws [d]) F₀)) :=
    obimod_ocomp (obimod_rightActD d B.hdd) (obimod_otensor (obimod_oid laws _) hF₀)
  have hA : B.actD v false = otwist laws (O.shift p)
      (ocomp laws (rightActD laws d B.hdd) (otensor laws (oid laws [d]) F₀)) := by
    unfold BlockLetterActs.actD
    rw [hF, otwist_ocomp laws _ hRl, otwist_otensor, otwist_oid, hR]
    rfl
  have hD' : B.passD v true = otwist laws (O.shift p) D₀ := hD
  have h1 := congrArg (otwist laws (O.shift p)) H
  rw [otwist_ocomp laws _ hD₀.1, otwist_ocomp laws _ (leftLinear_otensor laws _ _),
    otwist_ocomp laws _ (leftLinear_otensor laws _ _)] at h1
  simp only [otwist_otensor, otwist_oid] at h1
  rw [← hA, ← hD'] at h1
  have hc' : R.OBimod laws (otwist laws (O.shift p) c₀) := obimod_otwist laws _ hc₀
  have h2 := congrArg (wordRd laws) h1
  rw [wordRd_ocomp laws ?a1 ?a2, wordRd_otensor_oid_left laws _ ?a3, wordRd_ocomp laws ?a4 ?a5,
    wordRd_ocomp laws ?a6 ?a7, wordRd_otensor_oid_left laws _ ?a8, wordRd_otensor_oid_right laws ?a9,
    wordRd_otensor_oid_right laws ?a10, B.wordRd_actD hB P hε] at h2
  · have a1 : (α_ Bw (⟨[d]⟩ : WordCat laws) Bw).inv = 𝟙 _ := rfl
    have a2 : (α_ (⟨[d]⟩ : WordCat laws) Bw Bw).hom = 𝟙 _ := rfl
    have a3 : (α_ (⟨[d]⟩ : WordCat laws) Bw Bw).inv = 𝟙 _ := rfl
    rw [a1, a2, a3]
    repeat (erw [Category.id_comp])
    unfold SlotOrbit.mapAt
    simpa only [Category.assoc] using h2
  all_goals repeat' first | exact hc' | exact hB.passD v true | exact obimod_actD hB v false |
    exact obimod_oid laws _ | apply obimod_ocomp | apply obimod_otensor

set_option maxHeartbeats 400000 in
/-- **The return of the second block over `dᵛ` is natural for the left chart action of the first block through the
cross `c'`** at a position of a slot orbit (Lemmas 13.27 and 15.17), when the passage and the chart at the
position are the maps at the position of base maps for which this holds at the base. -/
theorem passDv_return_natural_of_orbit (O : SlotOrbit R) (v : X.V) (p : O.V)
    (hL : ∀ k, otwist laws k (leftActDv laws d B.hdd) = leftActDv laws d B.hdd)
    (D₀ : R.OMap (bw ++ [R.dual d]) ([R.dual d] ++ bw)) (F₀ : R.OMap bw [R.dual d, d])
    (c₀ : R.OMap (bw ++ bw) (bw ++ bw))
    (hD₀ : R.OBimod laws D₀) (hc₀ : R.OBimod laws c₀)
    (hD : B.passDv v false = O.mapAt laws D₀ p) (hF : B.chart v true = O.mapAt laws F₀ p)
    (H : ocomp laws (oadj laws D₀) (otensor laws
        (ocomp laws (leftActDv laws d B.hdd) (otensor laws F₀ (oid laws [R.dual d]))) (oid laws bw) :
          R.OMap ((bw ++ [R.dual d]) ++ bw) ([R.dual d] ++ bw)) =
      ocomp laws (otensor laws (oid laws bw)
          (ocomp laws (leftActDv laws d B.hdd) (otensor laws F₀ (oid laws [R.dual d]))) :
            R.OMap (bw ++ (bw ++ [R.dual d])) (bw ++ [R.dual d]))
        (ocomp laws
          (otensor laws c₀ (oid laws [R.dual d]) : R.OMap ((bw ++ bw) ++ [R.dual d]) ((bw ++ bw) ++ [R.dual d]))
          (otensor laws (oid laws bw) (oadj laws D₀) :
            R.OMap (bw ++ ([R.dual d] ++ bw)) (bw ++ (bw ++ [R.dual d]))))) :
    letI := P
    (chartActL (⟨[R.dual d]⟩ : WordCat laws) ⟨[d]⟩ (wordRd laws (B.chart v true)) ▷ Bw) ≫
        (wordDagger laws).adjoint (wordRd laws (B.passDv v false)) =
      (α_ Bw (⟨[R.dual d]⟩ : WordCat laws) Bw).hom ≫
        (Bw ◁ (wordDagger laws).adjoint (wordRd laws (B.passDv v false))) ≫
        (α_ Bw Bw (⟨[R.dual d]⟩ : WordCat laws)).inv ≫
        (wordRd laws (O.mapAt laws c₀ p) ▷ (⟨[R.dual d]⟩ : WordCat laws)) ≫
        (α_ Bw Bw (⟨[R.dual d]⟩ : WordCat laws)).hom ≫
        (Bw ◁ chartActL (⟨[R.dual d]⟩ : WordCat laws) ⟨[d]⟩ (wordRd laws (B.chart v true))) := by
  let _ := P
  have hLl : R.LeftLinear (leftActDv laws d B.hdd) := (obimod_leftActDv (laws := laws) d B.hdd).1
  have hA : B.actDv v true = otwist laws (O.shift p)
      (ocomp laws (leftActDv laws d B.hdd) (otensor laws F₀ (oid laws [R.dual d]))) := by
    unfold BlockLetterActs.actDv
    rw [hF, otwist_ocomp laws _ hLl, otwist_otensor, otwist_oid, hL]
    rfl
  have hD' : B.passDv v false = otwist laws (O.shift p) D₀ := hD
  have h1 := congrArg (otwist laws (O.shift p)) H
  rw [otwist_ocomp laws _ (obimod_oadj laws hD₀).1, otwist_ocomp laws _ (leftLinear_otensor laws _ _),
    otwist_ocomp laws _ (leftLinear_otensor laws _ _)] at h1
  simp only [otwist_otensor, otwist_oid, otwist_oadj] at h1
  rw [← hA, ← hD'] at h1
  have hc' : R.OBimod laws (otwist laws (O.shift p) c₀) := obimod_otwist laws _ hc₀
  have hq : R.OBimod laws (oadj laws (B.passDv v false)) := obimod_oadj laws (hB.passDv v false)
  have h2 := congrArg (wordRd laws) h1
  rw [wordRd_ocomp laws ?a1 ?a2, wordRd_otensor_oid_right laws ?a3, wordRd_ocomp laws ?a4 ?a5,
    wordRd_ocomp laws ?a6 ?a7, wordRd_otensor_oid_right laws ?a8, wordRd_otensor_oid_left laws _ ?a9,
    wordRd_otensor_oid_left laws _ ?a10, B.wordRd_actDv hB P hε, wordRd_oadj laws (hB.passDv v false)] at h2
  · have a1 : (α_ Bw (⟨[R.dual d]⟩ : WordCat laws) Bw).hom = 𝟙 _ := rfl
    have a2 : (α_ Bw Bw (⟨[R.dual d]⟩ : WordCat laws)).inv = 𝟙 _ := rfl
    have a3 : (α_ Bw Bw (⟨[R.dual d]⟩ : WordCat laws)).hom = 𝟙 _ := rfl
    rw [a1, a2, a3]
    repeat (erw [Category.id_comp])
    unfold SlotOrbit.mapAt
    simpa only [Category.assoc] using h2
  all_goals repeat' first | exact hc' | exact hq | exact obimod_actDv hB v true |
    exact obimod_oid laws _ | apply obimod_ocomp | apply obimod_otensor

end RecordVacua

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
