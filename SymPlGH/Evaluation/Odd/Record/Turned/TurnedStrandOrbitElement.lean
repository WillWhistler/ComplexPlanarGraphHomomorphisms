module

public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedStrandOrbit
public import SymPlGH.Evaluation.Odd.Record.StrandPositionLaws

/-!
# The turned actions of the host on the cut unit at a position of a slot orbit (Lemmas 13.27, 15.16 and 15.17)

Lemmas 13.27, 15.16 and 15.17 (the data at a position are the slot twists of the data at the base).

`RecordDatum.RecordVacua.turnedCut_element_of_orbit`: **the turned actions of the host of a vacuum on its unit cut by
a block are the actions of one element of the middle pair** (`RecordVacua.turnedCut_element_of_strands`), when the
projection, the passages of the host and the passages of the blocks at the position are the maps at the position of
base maps such that, at the base: the record cable of the host through `d` and through `dᵛ` is the record cable of its
two strands with projections `P_t`, `P_f`; the block passages absorb the projections on both sides; the passages
through `dᵛ` followed by their adjoints are the projections beside the letter; and the projection of the host lies
under `P_t ⊗ P_f`.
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

namespace RecordVacua

set_option hygiene false in
local notation "Bw" => (⟨[d, R.dual d, d, R.dual d]⟩ : WordCat laws)

variable {X : RecordVacua laws} (hX : X.RecordLaws) {d : Fin R.letters} {B : X.BlockLetterActs d} (hB : B.Obimod)
  (P : ExactPairing (⟨[R.dual d]⟩ : WordCat laws) ⟨[d]⟩) (hε : P.evaluation' = wordRd laws (capDual laws d B.hdd))
include hX hB hε

/-- **The turned actions of the host of a vacuum on its unit cut by a block are the actions of one element of the
middle pair** at a position of a slot orbit (Lemmas 13.27, 15.16 and 15.17), when the data at
the position are the maps at the position of base data with the strand laws at the base. -/
theorem turnedCut_element_of_orbit (O : SlotOrbit R) (v : X.V) (p : O.V) (i : X.ι v)
    (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d])
    (e₀ : R.OMap (X.host v) (X.host v)) (he₀ : R.OBimod laws e₀)
    (pass₀ : ∀ c, R.OMap (X.host v ++ [c]) ([c] ++ X.host v)) (he : X.e v = O.mapAt laws e₀ p)
    (hpass : ∀ c, X.pass v c = O.mapAt laws (pass₀ c) p)
    (P₀ : Bool → R.OMap [d, R.dual d, d, R.dual d] [d, R.dual d, d, R.dual d]) (hP₀ : ∀ b, R.OBimod laws (P₀ b))
    (D₀ : Bool → R.OMap ([d, R.dual d, d, R.dual d] ++ [d]) ([d] ++ [d, R.dual d, d, R.dual d]))
    (Dv₀ : Bool → R.OMap ([d, R.dual d, d, R.dual d] ++ [R.dual d]) ([R.dual d] ++ [d, R.dual d, d, R.dual d]))
    (hD₀ : ∀ b, R.OBimod laws (D₀ b)) (hDv₀ : ∀ b, R.OBimod laws (Dv₀ b))
    (hD : ∀ b, B.passD v b = O.mapAt laws (D₀ b) p) (hDv : ∀ b, B.passDv v b = O.mapAt laws (Dv₀ b) p)
    (HS : letterCable laws e₀ pass₀ [d] =
      ocomp laws (ocast R (congrArg (· ++ [d]) hH.symm) (congrArg ([d] ++ ·) hH.symm)
          (strandCable laws (P₀ true) (D₀ true) (P₀ false) (D₀ false)))
        (otensor laws e₀ (oid laws [d])))
    (HSv : letterCable laws e₀ pass₀ [R.dual d] =
      ocomp laws (ocast R (congrArg (· ++ [R.dual d]) hH.symm) (congrArg ([R.dual d] ++ ·) hH.symm)
          (strandCable laws (P₀ true) (Dv₀ true) (P₀ false) (Dv₀ false)))
        (otensor laws e₀ (oid laws [R.dual d])))
    (ha₁ : ∀ b, ocomp laws (D₀ b) (otensor laws (P₀ b) (oid laws [d])) = D₀ b)
    (ha₂ : ∀ b, ocomp laws (otensor laws (oid laws [d]) (P₀ b)) (D₀ b) = D₀ b)
    (hv₁ : ∀ b, ocomp laws (Dv₀ b) (otensor laws (P₀ b) (oid laws [R.dual d])) = Dv₀ b)
    (hv₂ : ∀ b, ocomp laws (otensor laws (oid laws [R.dual d]) (P₀ b)) (Dv₀ b) = Dv₀ b)
    (hvu : ∀ b, ocomp laws (oadj laws (Dv₀ b)) (Dv₀ b) = otensor laws (P₀ b) (oid laws [R.dual d]))
    (hEE : ocomp laws (otensor laws (P₀ true) (P₀ false)) (ocast R hH hH e₀) = ocast R hH hH e₀)
    (c c' : Bw ⊗ Bw ⟶ Bw ⊗ Bw)
    (hN : letI := P
      (Bw ◁ SymPlGH.Decision.Spaces.Pair.chartActR (⟨[R.dual d]⟩ : WordCat laws) ⟨[d]⟩
          (wordRd laws (B.chart v false))) ≫ wordRd laws (B.passD v true) =
      (α_ Bw (⟨[d]⟩ : WordCat laws) Bw).inv ≫ (wordRd laws (B.passD v true) ▷ Bw) ≫
        (α_ (⟨[d]⟩ : WordCat laws) Bw Bw).hom ≫ ((⟨[d]⟩ : WordCat laws) ◁ c) ≫
        (α_ (⟨[d]⟩ : WordCat laws) Bw Bw).inv ≫
        (SymPlGH.Decision.Spaces.Pair.chartActR (⟨[R.dual d]⟩ : WordCat laws) ⟨[d]⟩
          (wordRd laws (B.chart v false)) ▷ Bw))
    (hN' : letI := P
      (SymPlGH.Decision.Spaces.Pair.chartActL (⟨[R.dual d]⟩ : WordCat laws) ⟨[d]⟩
          (wordRd laws (B.chart v true)) ▷ Bw) ≫
        (wordDagger laws).adjoint (wordRd laws (B.passDv v false)) =
      (α_ Bw (⟨[R.dual d]⟩ : WordCat laws) Bw).hom ≫
        (Bw ◁ (wordDagger laws).adjoint (wordRd laws (B.passDv v false))) ≫
        (α_ Bw Bw (⟨[R.dual d]⟩ : WordCat laws)).inv ≫ (c' ▷ (⟨[R.dual d]⟩ : WordCat laws)) ≫
        (α_ Bw Bw (⟨[R.dual d]⟩ : WordCat laws)).hom ≫
        (Bw ◁ SymPlGH.Decision.Spaces.Pair.chartActL (⟨[R.dual d]⟩ : WordCat laws) ⟨[d]⟩
          (wordRd laws (B.chart v true))))
    (hc : blockImage v hH (X.rU v ≫ X.rQ v i) ≫ c = blockImage v hH (X.rU v ≫ X.rQ v i) ≫ c') :
    letI := P
    (λ_ (⟨[d]⟩ : WordCat laws)).inv ≫ ((X.rU v ≫ X.rQ v i) ▷ (⟨[d]⟩ : WordCat laws)) ≫
        wordRd laws (X.turnedSideRU B v hH) =
        SymPlGH.Decision.Spaces.Pair.elementActR (⟨[R.dual d]⟩ : WordCat laws) ⟨[d]⟩
          (blockImage v hH (X.rU v ≫ X.rQ v i) ≫
            SymPlGH.Decision.Spaces.Pair.twoBlockChart (⟨[R.dual d]⟩ : WordCat laws) ⟨[d]⟩ c
              (wordRd laws (B.chart v true)) (wordRd laws (B.chart v false))) ∧
      (ρ_ (⟨[R.dual d]⟩ : WordCat laws)).inv ≫ ((⟨[R.dual d]⟩ : WordCat laws) ◁ (X.rU v ≫ X.rQ v i)) ≫
          wordRd laws (X.turnedSideLU B v hH) =
        SymPlGH.Decision.Spaces.Pair.elementActL (⟨[R.dual d]⟩ : WordCat laws) ⟨[d]⟩
          (blockImage v hH (X.rU v ≫ X.rQ v i) ≫
            SymPlGH.Decision.Spaces.Pair.twoBlockChart (⟨[R.dual d]⟩ : WordCat laws) ⟨[d]⟩ c
              (wordRd laws (B.chart v true)) (wordRd laws (B.chart v false))) := by
  have hS := pass_strandCable_of_orbit hX O v p hH.symm d e₀ pass₀ he hpass (hP₀ true) (hD₀ true) (hP₀ false)
    (hD₀ false) HS
  have hSv := pass_strandCable_of_orbit hX O v p hH.symm (R.dual d) e₀ pass₀ he hpass (hP₀ true) (hDv₀ true)
    (hP₀ false) (hDv₀ false) HSv
  rw [← hD true, ← hD false] at hS
  rw [← hDv true, ← hDv false] at hSv
  have ha₁' : ∀ b, (wordRd laws (O.mapAt laws (P₀ b) p) ▷ (⟨[d]⟩ : WordCat laws)) ≫ wordRd laws (B.passD v b) =
      wordRd laws (B.passD v b) := fun b => by
    rw [hD b]
    exact O.mapAt_absorb_left p (hP₀ b) (hD₀ b) (ha₁ b)
  have ha₂' : ∀ b, wordRd laws (B.passD v b) ≫ ((⟨[d]⟩ : WordCat laws) ◁ wordRd laws (O.mapAt laws (P₀ b) p)) =
      wordRd laws (B.passD v b) := fun b => by
    rw [hD b]
    exact O.mapAt_absorb_right p (hP₀ b) (hD₀ b) (ha₂ b)
  have hv₁' : ∀ b, (wordRd laws (O.mapAt laws (P₀ b) p) ▷ (⟨[R.dual d]⟩ : WordCat laws)) ≫
      wordRd laws (B.passDv v b) = wordRd laws (B.passDv v b) := fun b => by
    rw [hDv b]
    exact O.mapAt_absorb_left p (hP₀ b) (hDv₀ b) (hv₁ b)
  have hv₂' : ∀ b, wordRd laws (B.passDv v b) ≫
      ((⟨[R.dual d]⟩ : WordCat laws) ◁ wordRd laws (O.mapAt laws (P₀ b) p)) = wordRd laws (B.passDv v b) :=
    fun b => by
      rw [hDv b]
      exact O.mapAt_absorb_right p (hP₀ b) (hDv₀ b) (hv₂ b)
  have hvu' : ∀ b, wordRd laws (B.passDv v b) ≫ (wordDagger laws).adjoint (wordRd laws (B.passDv v b)) =
      wordRd laws (O.mapAt laws (P₀ b) p) ▷ (⟨[R.dual d]⟩ : WordCat laws) := fun b => by
    rw [hDv b]
    exact O.mapAt_partialIso p (hP₀ b) (hDv₀ b) (hvu b)
  have hEE' := e_under_strands_of_orbit O v p hH.symm e₀ he₀ he (hP₀ true) (hP₀ false) hEE
  exact turnedCut_element_of_strands hX hB P hε v i hH (fun b => O.mapAt laws (P₀ b) p)
    (fun b => obimod_otwist laws _ (hP₀ b)) hS hSv ha₁' ha₂' hv₁' hv₂' hvu' hEE' c c' hN hN' hc

end RecordVacua

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
