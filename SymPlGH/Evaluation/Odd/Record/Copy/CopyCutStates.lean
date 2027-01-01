module

public import SymPlGH.Evaluation.Odd.Record.Copy.CopyCutIdem

/-!
# The copy cut applied to a state (Lemma 15.17)

Lemma 15.17 (the cuts by the lifted block units of the copies).

* `RecordDatum.ocomp_copyCutO_state`: the copy cut by `c` applied to a state `c'` is the product `m (c ⊗ c')`.
* `RecordDatum.copyCutO_states`: for idempotent, mutually orthogonal copies, `Q_y c_x = δ_{xy} c_y`
  (the hypothesis `hQc` of `RecordDatum.centre_of_sum`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {w : List (Fin R.letters)}
  {mul : R.OMap (w ++ w) w}

/-- **The copy cut applied to a state is the product**: `m (c ⊗ 1) c' = m (c ⊗ c')`. -/
theorem ocomp_copyCutO_state (hm : R.OBimod laws mul) {c c' : R.OMap [] w} (hc : R.OBimod laws c)
    (hc' : R.OBimod laws c') : ocomp laws (copyCutO laws mul c) c' = ocomp laws mul (otensor laws c c') := by
  refine wordRd_injective laws (obimod_ocomp (obimod_copyCutO hm hc) hc') (obimod_ocomp hm (obimod_otensor hc hc')) ?_
  rw [wordRd_ocomp laws hc' (obimod_copyCutO hm hc), wordRd_copyCutO hm hc, Structure.state_mulByState,
    wordRd_ocomp laws (obimod_otensor hc hc') hm, wordRd_otensor laws hc hc']
  have hl : (λ_ (𝟙_ (WordCat laws))).inv = 𝟙 _ := leftUnitor_inv_word laws []
  rw [hl, Category.id_comp]

/-- **The copy cuts act on idempotent mutually orthogonal copies by `Q_y c_x = δ_{xy} c_y`.** -/
theorem copyCutO_states {ι : Type} [DecidableEq ι] (hm : R.OBimod laws mul) {c : ι → R.OMap [] w}
    (hc : ∀ x, R.OBimod laws (c x)) (hidem : ∀ x, ocomp laws mul (otensor laws (c x) (c x)) = c x)
    (horth : ∀ x y, x ≠ y → ocomp laws mul (otensor laws (c y) (c x)) = 0) (x y : ι) :
    ocomp laws (copyCutO laws mul (c y)) (c x) = if x = y then c y else 0 := by
  rw [ocomp_copyCutO_state hm (hc y) (hc x)]
  split_ifs with h
  · subst h
    exact hidem x
  · exact horth x y h

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
