module

public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedTLCharts
public import SymPlGH.Evaluation.Odd.Record.Copy.CopyCutLaws

/-!
# The charts of the right turned block actions of a cut unit on the fused pair words (Lemma 15.17)

Lemma 15.17 (the code is brought past `V` by its return and acts by the `C`-actions in the
middle), Lemma 15.17.

The mirror of the left actions (`RecordVacua.wordMatChart_turnedTL_true`): the right block action of a vacuum on the
fused pair word of a side, through the unit cut by the block `k`, is `ρ⁻¹ ≫ (PW ◁ (u ≫ Q_k)) ≫ turnedFusedRact`.
On `[d, dᵛ]` (side `true`) it is the action of the cut unit on `dᵛ` by `turnedSideL`, beside `d` on the left; on
`[dᵛ, d]` (side `false`), when the cut unit passes `d` back, it is that action beside `d` on the right.

* `stateAct_pairR`, `stateAct_backAct`: a state acting from the right through `pairR` is its action on the second
  letter beside the first; a state passing the second letter back acts through `backAct` as its action on the first
  letter beside the second;
* `RecordDatum.stateActRO`: the action of a state from the right through a map, as an opened map;
* `RecordVacua.wordMatChart_turnedTR_true`, `RecordVacua.wordMatChart_turnedTR_false`: the charts of the two sides.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

section StatesR

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- **A state acting from the right through `pairR`** acts on the second letter beside the first. -/
theorem stateAct_pairR {D x y : C} (r : y ⊗ D ⟶ y) (s : 𝟙_ C ⟶ D) :
    (ρ_ (x ⊗ y)).inv ≫ ((x ⊗ y) ◁ s) ≫ pairR x r = x ◁ ((ρ_ y).inv ≫ (y ◁ s) ≫ r) := by
  have c : (ρ_ (x ⊗ y)).inv ≫ (α_ x y (𝟙_ C)).hom = x ◁ (ρ_ y).inv := by monoidal
  unfold pairR
  simp only [MonoidalCategory.whiskerLeft_comp]
  rw [MonoidalCategory.associator_naturality_right_assoc, reassoc_of% c]

end StatesR

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **The action of a state on a word from the right through a map**, as an opened map: `G ∘ (1_x ⊗ c)`. -/
def stateActRO {H x : List (Fin R.letters)} (c : R.OMap [] H) (G : R.OMap (x ++ H) x) : R.OMap x x :=
  ocast R (List.append_nil x) rfl (ocomp laws G (otensor laws (oid laws x) c))

variable {laws}

/-- The right state action of a bimodule state is a bimodule map. -/
theorem obimod_stateActRO {H x : List (Fin R.letters)} {c : R.OMap [] H} {G : R.OMap (x ++ H) x}
    (hc : R.OBimod laws c) (hG : R.OBimod laws G) : R.OBimod laws (stateActRO laws c G) :=
  obimod_ocast _ _ (obimod_ocomp hG (obimod_otensor (obimod_oid laws x) hc))

/-- **The action of a state from the right through a map is the opened map `stateActRO`.** -/
theorem wordRd_stateActRO {H x : List (Fin R.letters)} {c : R.OMap [] H} {G : R.OMap (x ++ H) x}
    (hc : R.OBimod laws c) (hG : R.OBimod laws G) :
    (ρ_ (⟨x⟩ : WordCat laws)).inv ≫ ((⟨x⟩ : WordCat laws) ◁ wordRd laws c) ≫ wordRd laws G =
      wordRd laws (stateActRO laws c G) := by
  unfold stateActRO
  rw [wordRd_ocast_append_nil, wordRd_ocomp laws (obimod_otensor (obimod_oid laws x) hc) hG,
    wordRd_otensor laws (obimod_oid laws x) hc, wordRd_oid, MonoidalCategory.id_tensorHom]

namespace RecordVacua

variable {X : RecordVacua laws} {d : Fin R.letters} {B : X.BlockLetterActs d} {ξ : L.K}

/-- **The chart of the right block action of the cut unit on `[d, dᵛ]`** (side `true`): from the Kronecker form
`∑_w B_w ⊗ P_w` of the value of the action of the cut unit on `dᵛ` by `turnedSideL` and the loops
`∑_t B'_(w t) ⊗ Q_(w t)` of the reference parts through `d`, the chart is `∑_(w, t) B'_(w t) ⊗ (Q_(w t) ⊗ P_w)`. -/
theorem wordMatChart_turnedTR_true (hB : B.Obimod) (v : X.V) (k : X.ι v)
    (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d])
    (hu : R.OBimod laws (X.unit v)) (hq : R.OBimod laws (X.Q v k)) {ι : Type} [Fintype ι]
    (Bw : ι → Matrix R.Reg R.Reg ℂ)
    (P : ι → Matrix (WordIdx R.letterDim [R.dual d]) (WordIdx R.letterDim [R.dual d]) ℂ)
    (hU : R.unitValC laws (stateActRO laws (ocomp laws (X.Q v k) (X.unit v)) (X.turnedSideL B ξ v k hH)) =
      ∑ w, Bw w ⊗ₖ P w)
    {κ : ι → Type} [∀ w, Fintype (κ w)] (B' : ∀ w, κ w → Matrix R.Reg R.Reg ℂ)
    (Q : ∀ w, κ w → Matrix (WordIdx R.letterDim [d]) (WordIdx R.letterDim [d]) ℂ)
    (hBl : ∀ w, rightCutMat (R.wordPassC laws [d]) (Bw w) = ∑ t, B' w t ⊗ₖ Q w t) :
    wordMatChart laws ((ρ_ (⟨[d]⟩ ⊗ ⟨[R.dual d]⟩ : WordCat laws)).inv ≫
        ((⟨[d]⟩ ⊗ ⟨[R.dual d]⟩ : WordCat laws) ◁ (X.rU v ≫ X.rQ v k)) ≫
        wordRd laws (X.turnedFusedRact B ξ v k hH true)) =
      ∑ wt : (Σ w, κ w), B' wt.1 wt.2 ⊗ₖ ((Q wt.1 wt.2 ⊗ₖ P wt.1).submatrix
        (appendEquiv R.letterDim [d] [R.dual d]) (appendEquiv R.letterDim [d] [R.dual d])) := by
  have hs := obimod_ocomp hq hu
  have hT := obimod_turnedSideL hB ξ v k hH
  have h := stateAct_pairR (x := (⟨[d]⟩ : WordCat laws)) (wordRd laws (X.turnedSideL B ξ v k hH))
    (X.rU v ≫ X.rQ v k)
  rw [← wordRd_turnedFusedRact_true hB v k hH] at h
  refine (congrArg (wordMatChart laws) h).trans ?_
  have e1 : X.rU v ≫ X.rQ v k = wordRd laws (ocomp laws (X.Q v k) (X.unit v)) := (wordRd_ocomp laws hu hq).symm
  rw [e1, wordRd_stateActRO hs hT]
  exact wordMatChart_whiskerLeft_kron laws [d] (obimod_stateActRO hs hT) Bw P hU B' Q hBl

end RecordVacua

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
