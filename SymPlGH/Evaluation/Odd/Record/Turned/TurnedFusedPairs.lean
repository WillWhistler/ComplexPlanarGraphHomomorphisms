module

public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedLetterActions
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedPairHalfLaws

/-!
# The fused pair actions by the one-letter turned actions, and their laws (Lemma 15.17)

Lemmas 15.16 and 15.17.

On a host of four pairs `[d, dᵛ]` with the block data `B` (`RecordVacua.BlockLetterActs`), the left exterior action on a
fused pair word is the turned left action `turnedSideR` of the host on the letter `d`, and the right one the turned
right action `turnedSideL` on the letter `dᵛ`: on `[d, dᵛ]` (side `true`) directly, on `[dᵛ, d]` (side `false`) after
the half-passage of the host over `dᵛ`, resp. its return over `d` (`RecordVacua.turnedFusedLact`, `turnedFusedRact`).

* `RecordVacua.wholeTurnedR`, `wholeTurnedL`: the uncut turned actions after the projection of the vacuum;
  `wordRd_turnedSideR_eq`, `wordRd_turnedSideL_eq`: the action cut by a block is the whole one after the block cut;
* `RecordVacua.TurnedContractLaws`: the plain laws of the one-letter turned actions after a cut;
  `turnedContractLaws_of_whole`: **from the module laws of the whole turned actions for the braided-opposite product
  `rX ≫ rM`**;
* `RecordVacua.BlockLetterActs.Passes`: a vacuum passes the block data; `vpasses_turnedSideR`, `vpasses_turnedSideL`;
* `RecordVacua.turned_fused_hostPairLaws`: **the laws of the host carrier for the turned fused pair actions** after a
  cut, from the turned contraction laws and the reader and unit laws of the projection of the pair: on side `true` the
  two actions act on different letters and commute; on side `false` they commute through the involutive
  self-crossing.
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

variable (X : RecordVacua laws) {d : Fin R.letters} (B : X.BlockLetterActs d) (ξ : L.K)

/-- **The left action of a vacuum on a fused pair word by the turned action** (Lemma 15.17): the left
action on the letter `d` by `turnedSideR`; on `[d, dᵛ]` (side `true`) directly, on `[dᵛ, d]` (side `false`) after the
half-passage of the host over `dᵛ`. -/
def turnedFusedLact (v : X.V) (i : X.ι v) (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d]) :
    ∀ b : Bool, R.OMap (X.host v ++ [fusedX R d b, fusedY R d b]) [fusedX R d b, fusedY R d b]
  | true => ocast R (List.append_assoc _ _ _) rfl (otensor laws (X.turnedSideR B ξ v i hH) (oid laws [R.dual d]))
  | false => X.passLeft v (R.dual d) d
      (ocast R (List.append_assoc _ _ _).symm rfl (otensor laws (oid laws [R.dual d]) (X.turnedSideR B ξ v i hH)))

/-- **The right action of a vacuum on a fused pair word by the turned action** (Lemma 15.17): the right
action on the letter `dᵛ` by `turnedSideL`; on `[d, dᵛ]` (side `true`) directly, on `[dᵛ, d]` (side `false`) after the
return of the host over `d`. -/
def turnedFusedRact (v : X.V) (j : X.ι v) (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d]) :
    ∀ b : Bool, R.OMap ([fusedX R d b, fusedY R d b] ++ X.host v) [fusedX R d b, fusedY R d b]
  | true => otensor laws (oid laws [d]) (X.turnedSideL B ξ v j hH)
  | false => X.passRight v (R.dual d) d (otensor laws (X.turnedSideL B ξ v j hH) (oid laws [d]))

/-- **The whole turned left action on `d`**: the uncut action after the projection of the vacuum, at the scale
`ξ`. -/
abbrev wholeTurnedR (v : X.V) (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d]) :
    X.rH v ⊗ (⟨[d]⟩ : WordCat laws) ⟶ ⟨[d]⟩ :=
  L.complexEmbedding ξ • ((X.rE v ▷ (⟨[d]⟩ : WordCat laws)) ≫ wordRd laws (X.turnedSideRU B v hH))

/-- **The whole turned right action on `dᵛ`**: the uncut action after the projection of the vacuum, at the scale
`ξ`. -/
abbrev wholeTurnedL (v : X.V) (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d]) :
    (⟨[R.dual d]⟩ : WordCat laws) ⊗ X.rH v ⟶ ⟨[R.dual d]⟩ :=
  L.complexEmbedding ξ • (((⟨[R.dual d]⟩ : WordCat laws) ◁ X.rE v) ≫ wordRd laws (X.turnedSideLU B v hH))

/-- **The plain laws of the one-letter turned actions after a cut** (Lemma 15.17): the left action on `d`
cut by the block `i` and the right action on `dᵛ` cut by the block `j` are modules for the braided-opposite products
of the blocks, the block cuts absorbed. -/
def TurnedContractLaws (κ : ∀ Y : WordCat laws, Y ⟶ Y) (v : X.V)
    (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d]) (i j : X.ι v) : Prop :=
  X.PlainContractLaws κ v i j d (R.dual d) (wordRd laws (X.turnedSideR B ξ v i hH))
    (wordRd laws (X.turnedSideL B ξ v j hH))

variable {X B ξ}

/-- **The block data are passed by a vacuum.** -/
structure BlockLetterActs.Passes (B : X.BlockLetterActs d) (w : X.V) : Prop where
  passD : ∀ v b, X.VPasses w (wordRd laws (B.passD v b))
  passDv : ∀ v b, X.VPasses w (wordRd laws (B.passDv v b))
  chart : ∀ v b, X.VPasses w (wordRd laws (B.chart v b))

variable (hX : X.RecordLaws) (hB : B.Obimod)

include hX hB in
/-- **The turned left action cut by a block is the whole one after the block cut.** -/
theorem wordRd_turnedSideR_eq (v : X.V) (i : X.ι v)
    (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d]) :
    wordRd laws (X.turnedSideR B ξ v i hH) =
      (X.rQ v i ▷ (⟨[d]⟩ : WordCat laws)) ≫ X.wholeTurnedR B ξ v hH := by
  have hf : R.OBimod laws (ocomp laws (X.turnedSideRU B v hH) (otensor laws (X.Q v i) (oid laws [d]))) :=
    obimod_ocomp (obimod_turnedSideRU hB v hH) (obimod_otensor (X.obimod_Q v i) (obimod_oid laws _))
  unfold turnedSideR
  rw [wordRd_smul laws ξ hf (obimod_smul ξ hf), wordRd_ocomp laws (obimod_otensor (X.obimod_Q v i)
    (obimod_oid laws _)) (obimod_turnedSideRU hB v hH), wordRd_otensor laws (X.obimod_Q v i) (obimod_oid laws _),
    wordRd_oid, MonoidalCategory.tensorHom_id, Linear.comp_smul, ← Category.assoc,
    ← MonoidalCategory.comp_whiskerRight, hX.Q_supp]

include hX hB in
/-- **The turned right action cut by a block is the whole one after the block cut.** -/
theorem wordRd_turnedSideL_eq (v : X.V) (j : X.ι v)
    (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d]) :
    wordRd laws (X.turnedSideL B ξ v j hH) =
      ((⟨[R.dual d]⟩ : WordCat laws) ◁ X.rQ v j) ≫ X.wholeTurnedL B ξ v hH := by
  have hf : R.OBimod laws (ocomp laws (X.turnedSideLU B v hH) (otensor laws (oid laws [R.dual d]) (X.Q v j))) :=
    obimod_ocomp (obimod_turnedSideLU hB v hH) (obimod_otensor (obimod_oid laws _) (X.obimod_Q v j))
  unfold turnedSideL
  rw [wordRd_smul laws ξ hf (obimod_smul ξ hf), wordRd_ocomp laws (obimod_otensor (obimod_oid laws _)
    (X.obimod_Q v j)) (obimod_turnedSideLU hB v hH), wordRd_otensor laws (obimod_oid laws _) (X.obimod_Q v j),
    wordRd_oid, MonoidalCategory.id_tensorHom, Linear.comp_smul, ← Category.assoc,
    ← MonoidalCategory.whiskerLeft_comp, hX.Q_supp]

include hX hB in
/-- **The turned contraction laws from the module laws of the whole turned actions** (Lemma 15.17): when, after a
central cut `κ`, the whole turned left action is a module for the braided-opposite product `rX ≫ rM` of the host and
the whole turned right action likewise, the actions cut by the blocks `i` and `j` satisfy the plain laws for those
blocks. -/
theorem turnedContractLaws_of_whole {κ : ∀ Y : WordCat laws, Y ⟶ Y} (hκ : CentralCutFamily κ)
    (v : X.V) (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d]) (i j : X.ι v)
    (hL : κ _ ≫ ((X.rX v v ≫ X.rM v) ▷ (⟨[d]⟩ : WordCat laws)) ≫ X.wholeTurnedR B ξ v hH =
      κ _ ≫ (α_ _ _ _).hom ≫ (X.rH v ◁ X.wholeTurnedR B ξ v hH) ≫ X.wholeTurnedR B ξ v hH)
    (hR : κ _ ≫ ((⟨[R.dual d]⟩ : WordCat laws) ◁ (X.rX v v ≫ X.rM v)) ≫ X.wholeTurnedL B ξ v hH =
      κ _ ≫ (α_ _ _ _).inv ≫ (X.wholeTurnedL B ξ v hH ▷ X.rH v) ≫ X.wholeTurnedL B ξ v hH) :
    X.TurnedContractLaws B ξ κ v hH i j where
  mul_left := by
    rw [wordRd_turnedSideR_eq hX hB v i hH, rMop_eq_cutMul]
    exact blockCut_mul_left hκ (hX.Q_idem v i) (hX.Q_mul_left v i) (hX.Q_mul_right v i) (hX.Q_self_left v i)
      (hX.Q_self_right v i) hL
  cut_left := by
    rw [wordRd_turnedSideR_eq hX hB v i hH, ← MonoidalCategory.comp_whiskerRight_assoc, hX.Q_idem]
  mul_right := by
    rw [wordRd_turnedSideL_eq hX hB v j hH, rMop_eq_cutMul]
    exact blockCut_mul_right hκ (hX.Q_idem v j) (hX.Q_mul_left v j) (hX.Q_mul_right v j) (hX.Q_self_left v j)
      (hX.Q_self_right v j) hR
  cut_right := by
    rw [wordRd_turnedSideL_eq hX hB v j hH, ← MonoidalCategory.whiskerLeft_comp_assoc, hX.Q_idem]

/-! ### The vacua passing the turned actions -/

section VPass

variable (hcc : X.CupCap) {w : X.V} (hp : B.Passes w)
include hX hB hcc hp

/-- The word reading of each letter action passes the vacuum. -/
theorem vpasses_actD (v : X.V) (b : Bool) : X.VPasses w (wordRd laws (B.actD v b)) :=
  vpasses_ocomp (obimod_otensor (obimod_oid laws _) (hB.chart v b)) (obimod_rightActD d B.hdd)
    (vpasses_otensor hX (obimod_oid laws _) (hB.chart v b) (vpasses_oid w _) (hp.chart v b))
    (vpasses_otensor hX (obimod_capDual d B.hdd) (obimod_oid laws _) (vpasses_capDual hcc w) (vpasses_oid w _))

/-- The word reading of each dual letter action passes the vacuum. -/
theorem vpasses_actDv (v : X.V) (b : Bool) : X.VPasses w (wordRd laws (B.actDv v b)) :=
  vpasses_ocomp (obimod_otensor (hB.chart v b) (obimod_oid laws _)) (obimod_leftActDv d B.hdd)
    (vpasses_otensor hX (hB.chart v b) (obimod_oid laws _) (hp.chart v b) (vpasses_oid w _))
    (vpasses_otensor hX (obimod_oid laws _) (obimod_capDual d B.hdd) (vpasses_oid w _) (vpasses_capDual hcc w))

/-- The word reading of the turned right side unit passes the vacuum. -/
theorem vpasses_turnedSideRU (v : X.V) (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d]) :
    X.VPasses w (wordRd laws (X.turnedSideRU B v hH)) := by
  have t := fun b => vpasses_ocomp (hB.passD v b) (obimod_actD hB v b) (hp.passD v b)
    (vpasses_actD hX hB hcc hp v b)
  unfold turnedSideRU
  exact vpasses_ocast _ _ (vpasses_ocomp (obimod_otensor (obimod_oid laws _) (obimod_turnD hB v false))
    (obimod_turnD hB v true) (vpasses_otensor hX (obimod_oid laws _) (obimod_turnD hB v false)
      (vpasses_oid w _) (t false)) (t true))

/-- The word reading of the turned left side unit passes the vacuum. -/
theorem vpasses_turnedSideLU (v : X.V) (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d]) :
    X.VPasses w (wordRd laws (X.turnedSideLU B v hH)) := by
  have t := fun b => vpasses_ocomp (obimod_oadj laws (hB.passDv v b)) (obimod_actDv hB v b)
    (vpasses_oadj hX (hB.passDv v b) (hp.passDv v b)) (vpasses_actDv hX hB hcc hp v b)
  unfold turnedSideLU
  exact vpasses_ocast _ _ (vpasses_ocomp (obimod_otensor (obimod_turnDv hB v true) (obimod_oid laws _))
    (obimod_turnDv hB v false) (vpasses_otensor hX (obimod_turnDv hB v true) (obimod_oid laws _)
      (t true) (vpasses_oid w _)) (t false))

/-- **A vacuum passing the block data passes the turned left action.** -/
theorem vpasses_turnedSideR (v : X.V) (i : X.ι v)
    (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d]) :
    X.VPasses w (wordRd laws (X.turnedSideR B ξ v i hH)) :=
  vpasses_smul _ (obimod_ocomp (obimod_turnedSideRU hB v hH) (obimod_otensor (X.obimod_Q v i) (obimod_oid laws _)))
    <| vpasses_ocomp (obimod_otensor (X.obimod_Q v i) (obimod_oid laws _)) (obimod_turnedSideRU hB v hH)
      (vpasses_otensor hX (X.obimod_Q v i) (obimod_oid laws _) (vpasses_rQ hX w v i) (vpasses_oid w _))
      (vpasses_turnedSideRU hX hB hcc hp v hH)

/-- **A vacuum passing the block data passes the turned right action.** -/
theorem vpasses_turnedSideL (v : X.V) (j : X.ι v)
    (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d]) :
    X.VPasses w (wordRd laws (X.turnedSideL B ξ v j hH)) :=
  vpasses_smul _ (obimod_ocomp (obimod_turnedSideLU hB v hH) (obimod_otensor (obimod_oid laws _) (X.obimod_Q v j)))
    <| vpasses_ocomp (obimod_otensor (obimod_oid laws _) (X.obimod_Q v j)) (obimod_turnedSideLU hB v hH)
      (vpasses_otensor hX (obimod_oid laws _) (X.obimod_Q v j) (vpasses_oid w _) (vpasses_rQ hX w v j))
      (vpasses_turnedSideLU hX hB hcc hp v hH)

end VPass

/-! ### The fused pair actions on the opened words -/

omit hX hB in
/-- The word reading of the true turned fused left action is the turned right side beside the dual
letter. -/
theorem wordRd_turnedFusedLact_true (hB : B.Obimod) (v : X.V) (i : X.ι v)
    (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d]) :
    wordRd laws (X.turnedFusedLact B ξ v i hH true) =
      pairL (wordRd laws (X.turnedSideR B ξ v i hH)) (⟨[R.dual d]⟩ : WordCat laws) := by
  change wordRd laws (ocast R (List.append_assoc (X.host v) [d] [R.dual d]) rfl
    (otensor laws (X.turnedSideR B ξ v i hH) (oid laws [R.dual d]))) = _
  unfold pairL
  rw [wordRd_ocast, wordRd_otensor laws (obimod_turnedSideR hB ξ v i hH) (obimod_oid laws _), wordRd_oid,
    MonoidalCategory.tensorHom_id]
  simp only [eqToHom_refl, Category.comp_id]
  rfl

omit hX hB in
/-- The word reading of the true turned fused right action is the letter beside the turned left
side. -/
theorem wordRd_turnedFusedRact_true (hB : B.Obimod) (v : X.V) (j : X.ι v)
    (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d]) :
    wordRd laws (X.turnedFusedRact B ξ v j hH true) =
      pairR (⟨[d]⟩ : WordCat laws) (wordRd laws (X.turnedSideL B ξ v j hH)) := by
  change wordRd laws (otensor laws (oid laws [d]) (X.turnedSideL B ξ v j hH)) = _
  unfold pairR
  rw [wordRd_otensor laws (obimod_oid laws _) (obimod_turnedSideL hB ξ v j hH), wordRd_oid,
    MonoidalCategory.id_tensorHom,
    show (α_ (⟨[d]⟩ : WordCat laws) ⟨[R.dual d]⟩ (X.rH v)).hom = 𝟙 _ from rfl, Category.id_comp]

omit hX hB in
/-- **The left action on `[dᵛ, d]` is the turned action on `d` through the half-passage over `dᵛ`.** -/
theorem wordRd_turnedFusedLact_false (hB : B.Obimod) (v : X.V) (i : X.ι v)
    (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d]) :
    wordRd laws (X.turnedFusedLact B ξ v i hH false) =
      passAct (y := (⟨[d]⟩ : WordCat laws)) (X.rP v (R.dual d)) (wordRd laws (X.turnedSideR B ξ v i hH)) := by
  change wordRd laws (X.passLeft v (R.dual d) d _) = _
  unfold passLeft passAct
  rw [wordRd_ocomp laws (obimod_ocast _ _ (obimod_otensor (X.obimod_pass v _) (obimod_oid laws _)))
      (obimod_ocast _ _ (obimod_otensor (obimod_oid laws _) (obimod_turnedSideR hB ξ v i hH))),
    wordRd_ocast, wordRd_ocast, wordRd_otensor laws (X.obimod_pass v _) (obimod_oid laws _),
    wordRd_otensor laws (obimod_oid laws _) (obimod_turnedSideR hB ξ v i hH), wordRd_oid, wordRd_oid,
    MonoidalCategory.tensorHom_id, MonoidalCategory.id_tensorHom]
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp, Category.assoc]
  rw [show (α_ (⟨[R.dual d]⟩ : WordCat laws) (X.rH v) ⟨[d]⟩).hom = 𝟙 _ from rfl, Category.id_comp]
  congr 1

omit hX hB in
/-- **The right action on `[dᵛ, d]` is the turned action on `dᵛ` through the return over `d`.** -/
theorem wordRd_turnedFusedRact_false (hB : B.Obimod) (v : X.V) (j : X.ι v)
    (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d]) :
    wordRd laws (X.turnedFusedRact B ξ v j hH false) =
      backAct (x := (⟨[R.dual d]⟩ : WordCat laws)) ((wordDagger laws).adjoint (X.rP v d))
        (wordRd laws (X.turnedSideL B ξ v j hH)) := by
  change wordRd laws (X.passRight v (R.dual d) d _) = _
  unfold passRight backAct
  rw [wordRd_ocomp laws (obimod_ocast _ _ (obimod_otensor (obimod_oid laws _)
      (obimod_oadj laws (X.obimod_pass v d)))) (obimod_otensor (obimod_turnedSideL hB ξ v j hH)
        (obimod_oid laws _)),
    wordRd_ocast, wordRd_otensor laws (obimod_oid laws _) (obimod_oadj laws (X.obimod_pass v d)),
    wordRd_otensor laws (obimod_turnedSideL hB ξ v j hH) (obimod_oid laws _), wordRd_oid, wordRd_oid,
    wordRd_oadj laws (X.obimod_pass v d), MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_id]
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
  rw [show (α_ (⟨[R.dual d]⟩ : WordCat laws) ⟨[d]⟩ (X.rH v)).hom = 𝟙 _ from rfl,
    show (α_ (⟨[R.dual d]⟩ : WordCat laws) (X.rH v) ⟨[d]⟩).inv = 𝟙 _ from rfl, Category.id_comp, Category.id_comp]

include hX hB in
/-- **The laws of the turned fused pair actions** (Lemma 15.17) after a cut `κ`, from the turned
contraction laws, the passing of the block data by the vacuum `v`, and the commutation of the projection `Pc` with both
actions after the cut. -/
theorem turned_fused_hostPairLaws {κ : ∀ Y : WordCat laws, Y ⟶ Y} (hκ : CentralCutFamily κ) (hcc : X.CupCap)
    (v : X.V) (hp : B.Passes v) (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d])
    (i j : X.ι v) (b : Bool) (hc : X.TurnedContractLaws B ξ κ v hH i j)
    {Pc : (⟨[fusedX R d b, fusedY R d b]⟩ : WordCat laws) ⟶ ⟨[fusedX R d b, fusedY R d b]⟩}
    (hrl : κ _ ≫ (X.rH v ◁ Pc) ≫ wordRd laws (X.turnedFusedLact B ξ v i hH b) =
      κ _ ≫ wordRd laws (X.turnedFusedLact B ξ v i hH b) ≫ Pc)
    (hrr : κ _ ≫ (Pc ▷ X.rH v) ≫ wordRd laws (X.turnedFusedRact B ξ v j hH b) =
      κ _ ≫ wordRd laws (X.turnedFusedRact B ξ v j hH b) ≫ Pc)
    (hul : κ _ ≫ Pc ≫ (λ_ _).inv ≫ ((X.rU v ≫ X.rQ v i) ▷ _) ≫ wordRd laws (X.turnedFusedLact B ξ v i hH b) =
      κ _ ≫ Pc)
    (hur : κ _ ≫ Pc ≫ (ρ_ _).inv ≫ (_ ◁ (X.rU v ≫ X.rQ v j)) ≫ wordRd laws (X.turnedFusedRact B ξ v j hH b) =
      κ _ ≫ Pc) :
    X.HostPairLaws (P := ⟨[fusedX R d b, fusedY R d b]⟩) κ v i j
      (wordRd laws (X.turnedFusedLact B ξ v i hH b)) (wordRd laws (X.turnedFusedRact B ξ v j hH b)) Pc := by
  have heR : (X.rE v ▷ (⟨[d]⟩ : WordCat laws)) ≫ wordRd laws (X.turnedSideR B ξ v i hH) =
      wordRd laws (X.turnedSideR B ξ v i hH) := by
    rw [wordRd_turnedSideR_eq hX hB v i hH, ← Category.assoc, ← MonoidalCategory.comp_whiskerRight, e_rQ hX v i]
  have heL : ((⟨[R.dual d]⟩ : WordCat laws) ◁ X.rE v) ≫ wordRd laws (X.turnedSideL B ξ v j hH) =
      wordRd laws (X.turnedSideL B ξ v j hH) := by
    rw [wordRd_turnedSideL_eq hX hB v j hH, ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, e_rQ hX v j]
  cases b
  · rw [wordRd_turnedFusedLact_false hB] at hrl hul ⊢
    rw [wordRd_turnedFusedRact_false hB] at hrr hur ⊢
    exact PlainContractLaws.farHostPairLaws hX hκ hc (vpasses_turnedSideR hX hB hcc hp v i hH)
      (vpasses_turnedSideL hX hB hcc hp v j hH) heR heL hrl hrr hul hur
  · rw [wordRd_turnedFusedLact_true hB] at hrl hul ⊢
    rw [wordRd_turnedFusedRact_true hB] at hrr hur ⊢
    exact PlainContractLaws.hostPairLaws hκ hc hrl hrr hul hur

end RecordVacua

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
