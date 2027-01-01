module

public import SymPlGH.Evaluation.Odd.Record.Cut.CutUnitBlocks
public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedWholeCutActs

/-!
# The turned actions of the cut units compose as the blocks, from the laws of the whole turned actions
(Lemma 15.17)

Lemma 15.17.

The whole turned actions of the host of a vacuum on `d` and on `dᵛ` are modules for the braided-opposite product
`rX ≫ rM`. The cut units pass the self-crossing as the unit does and are fixed by the projection, so for cut units read
from opened states multiplying as the blocks:

* `RecordDatum.RecordVacua.turnedR_cutUnit_blocks`: the actions of the cut units through `ξ` times the turned left
  action on `d` compose as the blocks;
* `RecordDatum.RecordVacua.cutUnit_rightActs_blocks_cross`: a right module of `rX ≫ rM` is acted on by the cut units as
  the blocks;
* `RecordDatum.RecordVacua.turnedL_cutUnit_blocks`: the actions of the cut units from the right through `ξ` times the
  turned right action on `dᵛ` compose as the blocks.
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

variable {X : RecordVacua laws}

/-- **The cut units act from the right as the blocks on a right module of the braided-opposite product**
(Lemma 15.17): for `G` a right module of `rX ≫ rM` at `v`, with the cut units read from opened states `c_i`
satisfying `mul ∘ (c_k ⊗ c_i) = [i = k] c_i`, `act(u_i) ≫ act(u_k) = [i = k] act(u_i)`. -/
theorem cutUnit_rightActs_blocks_cross (hX : X.RecordLaws) (v : X.V) {d : Fin R.letters}
    (G : (⟨[d]⟩ : WordCat laws) ⊗ X.rH v ⟶ ⟨[d]⟩)
    (hlaw : ((⟨[d]⟩ : WordCat laws) ◁ (X.rX v v ≫ X.rM v)) ≫ G = (α_ _ _ _).inv ≫ (G ▷ X.rH v) ≫ G)
    [DecidableEq (X.ι v)] (c : X.ι v → R.OMap [] (X.host v)) (hcb : ∀ i, R.OBimod laws (c i))
    (hcu : ∀ i, X.rU v ≫ X.rQ v i = wordRd laws (c i))
    (hprod : ∀ i k, ocomp laws (X.mul v) (otensor laws (c k) (c i)) = if i = k then c i else 0) (i k : X.ι v) :
    rightStateAct G (X.rU v ≫ X.rQ v i) ≫ rightStateAct G (X.rU v ≫ X.rQ v k) =
      if i = k then rightStateAct G (X.rU v ≫ X.rQ v i) else 0 := by
  have hzero : ((⟨[d]⟩ : WordCat laws) ◁ (0 : 𝟙_ (WordCat laws) ⟶ X.rH v)) = 0 := by
    have e : (0 : 𝟙_ (WordCat laws) ⟶ X.rH v) = wordRd laws (0 : R.OMap [] (X.host v)) := wordRd_zero'.symm
    rw [e, ← MonoidalCategory.id_tensorHom, ← wordRd_oid,
      ← wordRd_otensor laws (obimod_oid laws _) obimod_zero, otensor_zero_right, wordRd_zero']
  refine rightStateAct_blocks_of_law G (X.rX v v ≫ X.rM v) hlaw hzero (fun i => X.rU v ≫ X.rQ v i)
    (fun i k => ?_) i k
  rw [crossProd_of_laws (X.rX v v) (X.rE v) (X.rM v) (X.rU v ≫ X.rQ v i) (X.rU v ≫ X.rQ v k)
    (cutUnit_cross hX v i) (by rw [Category.assoc, hX.Q_supp v k]),
    hcu, hcu, ← wordRd_otensor laws (hcb k) (hcb i),
    ← wordRd_ocomp laws (obimod_otensor (hcb k) (hcb i)) (X.obimod_mul v), hprod]
  split_ifs
  · exact leftUnitor_inv_comp_word laws [] _
  · rw [wordRd_zero']
    exact leftUnitor_inv_comp_word laws [] _

variable {d : Fin R.letters} {B : X.BlockLetterActs d}

/-- **The turned left actions of the cut units compose as the blocks** (Lemma 15.17): when the whole turned
left action on `d` is a module of `rX ≫ rM` at `v` and the cut units are read from opened states multiplying as the
blocks, the actions of the cut units through `ξ` times the turned left action compose as the blocks. -/
theorem turnedR_cutUnit_blocks (hX : X.RecordLaws) (hB : B.Obimod) (ξ : L.K) (v : X.V)
    (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d])
    (hlaw : ((X.rX v v ≫ X.rM v) ▷ (⟨[d]⟩ : WordCat laws)) ≫ X.wholeTurnedR B ξ v hH =
      (α_ _ _ _).hom ≫ (X.rH v ◁ X.wholeTurnedR B ξ v hH) ≫ X.wholeTurnedR B ξ v hH)
    [DecidableEq (X.ι v)] (c : X.ι v → R.OMap [] (X.host v)) (hcb : ∀ i, R.OBimod laws (c i))
    (hcu : ∀ i, X.rU v ≫ X.rQ v i = wordRd laws (c i))
    (hprod : ∀ i k, ocomp laws (X.mul v) (otensor laws (c k) (c i)) = if i = k then c i else 0) (i k : X.ι v) :
    copyStateAct (wordRd laws (ξ • X.turnedSideRU B v hH)) (X.rU v ≫ X.rQ v i) ≫
        copyStateAct (wordRd laws (ξ • X.turnedSideRU B v hH)) (X.rU v ≫ X.rQ v k) =
      if i = k then copyStateAct (wordRd laws (ξ • X.turnedSideRU B v hH)) (X.rU v ≫ X.rQ v i) else 0 := by
  have h := cutUnit_acts_blocks hX v (X.wholeTurnedR B ξ v hH) hlaw c hcb hcu hprod i k
  rw [copyStateAct_wholeTurnedR hX hB ξ v i hH, copyStateAct_wholeTurnedR hX hB ξ v k hH] at h
  exact h

/-- **The turned right actions of the cut units compose as the blocks** (Lemma 15.17): when the whole turned
right action on `dᵛ` is a right module of `rX ≫ rM` at `v` and the cut units are read from opened states multiplying
as the blocks, the actions of the cut units from the right through `ξ` times the turned right action compose as the
blocks. -/
theorem turnedL_cutUnit_blocks (hX : X.RecordLaws) (hB : B.Obimod) (ξ : L.K) (v : X.V)
    (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d])
    (hlaw : ((⟨[R.dual d]⟩ : WordCat laws) ◁ (X.rX v v ≫ X.rM v)) ≫ X.wholeTurnedL B ξ v hH =
      (α_ _ _ _).inv ≫ (X.wholeTurnedL B ξ v hH ▷ X.rH v) ≫ X.wholeTurnedL B ξ v hH)
    [DecidableEq (X.ι v)] (c : X.ι v → R.OMap [] (X.host v)) (hcb : ∀ i, R.OBimod laws (c i))
    (hcu : ∀ i, X.rU v ≫ X.rQ v i = wordRd laws (c i))
    (hprod : ∀ i k, ocomp laws (X.mul v) (otensor laws (c k) (c i)) = if i = k then c i else 0) (i k : X.ι v) :
    ((ρ_ (⟨[R.dual d]⟩ : WordCat laws)).inv ≫ ((⟨[R.dual d]⟩ : WordCat laws) ◁ (X.rU v ≫ X.rQ v i)) ≫
        wordRd laws (ξ • X.turnedSideLU B v hH)) ≫
      ((ρ_ (⟨[R.dual d]⟩ : WordCat laws)).inv ≫ ((⟨[R.dual d]⟩ : WordCat laws) ◁ (X.rU v ≫ X.rQ v k)) ≫
        wordRd laws (ξ • X.turnedSideLU B v hH)) =
      if i = k then (ρ_ (⟨[R.dual d]⟩ : WordCat laws)).inv ≫
          ((⟨[R.dual d]⟩ : WordCat laws) ◁ (X.rU v ≫ X.rQ v i)) ≫ wordRd laws (ξ • X.turnedSideLU B v hH)
        else 0 := by
  have h := cutUnit_rightActs_blocks_cross hX v (X.wholeTurnedL B ξ v hH) hlaw c hcb hcu hprod i k
  rw [rightStateAct_wholeTurnedL hX hB ξ v i hH, rightStateAct_wholeTurnedL hX hB ξ v k hH] at h
  exact h

end RecordVacua

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
