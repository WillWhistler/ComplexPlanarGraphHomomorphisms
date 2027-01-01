module

public import SymPlGH.Evaluation.Odd.Chains.ShoreRealize
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.LiftVacua
public import SymPlGH.Evaluation.Odd.Detectors.ProjLetters
public import SymPlGH.Evaluation.Odd.Structure.NativeSpan

/-!
# The joint crossing is actual when the Gram of the cut cup is a scalar (Section 15)

See Lemma 15.16 and its proof (the unscaled contraction of `Mᵛ M` is the partial trace of `p` on `W`, `a I`,
so `d d^* = 1`; if `1_M f` is actual, then `f = (d ⊗ 1)(1_(Mᵛ) ⊗ 1_M f)(d^* ⊗ 1)` is actual; and the joint crossing
`C` is actual by the same rule with `M = eW` and `a = m`, the rank of `z_c` being constant in every block).

* `CutCancel.eta_actual`, `CutCancel.cancelR_actual`: the cut cup and the contraction by it on the right keep actual
  maps;
* `ReadWords.gram_inlHom`: the Gram of the cut cup is kept on the words with more letters;
* `ChainData.JointCorner.crossing_actual_of_gram`: **the joint crossing is actual when the Gram of the cut cup is a
  nonzero scalar `c` and the actual maps are closed under `c⁻¹`**: the contraction of its cut through `Wᵛ`, actual by
  `crossing_right_actual`, is `c` times the crossing (`cancelR_whisker`);
* `BimCat.cutCup_gram`: in the bimodules over a reference, **the Gram of the cup `ev_Y^*` cut on its letter `Y` by a
  central projection `z` is the Gram `a` of the evaluation of the cut `M = zY`**, carried by an isometry `j : M → Y`
  onto the cut (`dualEv_carry`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### The contraction by the cut cup keeps actual maps -/

namespace SymPlGH.Evaluation.Odd.Chains.CutCancel

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Decision.Spaces.Pair

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} (act : ActualClass d)
  {W Wd : C} {cup : 𝟙_ C ⟶ Wd ⊗ W} {e : 𝟙_ C ⟶ 𝟙_ C}

/-- The cut cup of an actual cup at an actual scalar is actual. -/
theorem eta_actual (hcup : cup ∈ act.actual) (he : e ∈ act.actual) : eta cup e ∈ act.actual := by
  unfold eta lact
  exact act.comp_mem hcup (act.whiskerLeft_mem Wd (act.comp_mem (ActualClass.leftUnitor_inv_mem (act := act) W)
    (act.comp_mem (act.whiskerRight_mem W he) (act.leftUnitor_mem W))))

/-- **The contraction on the right by the cut cup keeps actual maps.** -/
theorem cancelR_actual (hcup : cup ∈ act.actual) (he : e ∈ act.actual) {X Y : C} {F : X ⊗ Wd ⟶ Y ⊗ Wd}
    (hF : F ∈ act.actual) : cancelR (d := d) cup e F ∈ act.actual := by
  have hη := eta_actual act hcup he
  unfold cancelR
  exact act.comp_mem (ActualClass.rightUnitor_inv_mem (act := act) X) (act.comp_mem (act.whiskerLeft_mem X hη)
    (act.comp_mem (ActualClass.associator_inv_mem (act := act) X Wd W) (act.comp_mem (act.whiskerRight_mem W hF)
      (act.comp_mem (act.associator_mem Y Wd W) (act.comp_mem (act.whiskerLeft_mem Y (act.adjoint_mem hη))
        (act.rightUnitor_mem Y))))))

end SymPlGH.Evaluation.Odd.Chains.CutCancel

/-! ### The Gram of the cut cup on the words with more letters -/

namespace SymPlGH.Evaluation.Odd.Chains.ReadWords

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Decision.Spaces.Pair

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {L Ξ : Type} {B : L → C} {B' : Ξ → C}

/-- **The Gram of the cut cup is kept on the words with more letters.** -/
theorem gram_inlHom {W Wd : Words B} (cup : 𝟙_ (Words B) ⟶ Wd ⊗ W) (e : 𝟙_ (Words B) ⟶ 𝟙_ (Words B)) :
    CutCancel.gram (d := dagger (Sum.elim B B') d) (W := inlWord W) (Wd := inlWord Wd) (inlHom (B' := B') cup)
        (inlHom (B' := B') e) =
      inlHom (B' := B') (CutCancel.gram (d := dagger B d) cup e) := by
  unfold CutCancel.gram CutCancel.eta
  rw [inlHom_comp, inlHom_adjoint, inlHom_comp, inlHom_whiskerLeft, inlHom_lact]
  rfl

end SymPlGH.Evaluation.Odd.Chains.ReadWords

/-! ### The joint crossing is actual when the Gram of the cut cup is a scalar -/

namespace SymPlGH.Evaluation.Odd.Chains.ChainData.JointCorner

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Decision.Spaces
  SymPlGH.Decision.Spaces.Pair

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {L : Type} {read : L → BimCat F}
  {act : ActualClass (ReadWords.dagger read (BimCat.bimMonoidalDagger (F := F)))}
  {D : ChainData (ReadWords.dagger read (BimCat.bimMonoidalDagger (F := F))) act} (J : D.JointCorner)

/-- **The joint crossing is actual when the Gram of the cut cup is a scalar** (in the proof of Lemma 15.16, by the
contraction rule with `M = eW` and `a = m`): its cut through `Wᵛ` is actual (`crossing_right_actual`), and
the contraction of that cut by the cut cup is the crossing times the Gram (`cancelR_whisker`). -/
theorem crossing_actual_of_gram {c : ℂ} (hc : c ≠ 0)
    (hg : CutCancel.gram (d := ReadWords.dagger read (BimCat.bimMonoidalDagger (F := F))) D.cup J.e = c • 𝟙 _)
    (hs : ∀ {X Y : ReadWords.Words read} {f : X ⟶ Y}, f ∈ act.actual → c⁻¹ • f ∈ act.actual) :
    J.jointCrossing.C ∈ act.actual := by
  have h := CutCancel.cancelR_whisker (d := ReadWords.dagger read (BimCat.bimMonoidalDagger (F := F)))
    (cup := D.cup) J.e_idem J.jointCrossing.C
  have hr : ract (c • 𝟙 (𝟙_ (ReadWords.Words read))) (D.P.obj ⊗ D.Q.obj) = c • 𝟙 _ := by
    unfold ract
    rw [MonoidalLinear.whiskerLeft_smul, MonoidalCategory.whiskerLeft_id, Linear.smul_comp, Linear.comp_smul,
      Category.id_comp, Iso.inv_hom_id]
  rw [hg, hr, Linear.smul_comp, Category.id_comp] at h
  have hF : (J.jointCrossing.C ▷ D.Wd) ≫ ((D.Q.obj ⊗ D.P.obj) ◁ ract J.e D.Wd) ∈ act.actual := by
    rw [← ract_tensor]
    exact J.crossing_right_actual
  have hk := hs (CutCancel.cancelR_actual act D.cup_actual J.e_actual hF)
  rw [h, smul_smul, inv_mul_cancel₀ hc, one_smul] at hk
  exact hk

end SymPlGH.Evaluation.Odd.Chains.ChainData.JointCorner

/-! ### The Gram of a cut cup in the bimodules -/

namespace SymPlGH.Evaluation.Odd.Chains.BimCat

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
  {z : K} (hz : ∀ a, z * a = a * z) (hidem : z * z = z) (hstar : star z = z)

include hidem hstar in
/-- **The Gram of the cup cut by a central projection** (Lemma 15.16): for an isometry `j : M → Y`
with range projection the cut `z Y`, the cup `ev_Y^*` cut
by `z` on its letter `Y` has the Gram `a` of the evaluation of `M`. -/
theorem cutCup_gram {M Y : BimCat F} (j : M ⟶ Y) (hj : j ≫ adj j = 𝟙 M)
    (hP : adj j ≫ j = unitLeft (centralUnit z hz) Y) {a : ℂ} (hMr : adj M.dualEv ≫ M.dualEv = a • 𝟙 _) :
    (adj Y.dualEv ≫ (dualObj Y ◁ unitLeft (centralUnit z hz) Y)) ≫
      adj (adj Y.dualEv ≫ (dualObj Y ◁ unitLeft (centralUnit z hz) Y)) = a • 𝟙 _ := by
  have hcj : conjHom j ≫ adj (conjHom j) = 𝟙 _ := conjHom_iso j hj
  have h1 : (conjHom j ⊗ₘ j) ≫ adj (conjHom j ⊗ₘ j) = 𝟙 _ := by
    rw [adj_tensorHom_bim, tensorHom_comp_tensorHom, hcj, hj, MonoidalCategory.id_tensorHom_id]
  rw [← dualEv_carry hz hidem hstar j hj hP, adj_comp_bim', Category.assoc, reassoc_of% h1, adj_adj_host, hMr]

end SymPlGH.Evaluation.Odd.Chains.BimCat
