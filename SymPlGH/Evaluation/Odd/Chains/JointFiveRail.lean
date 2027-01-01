module

public import SymPlGH.Evaluation.Odd.Chains.FiveRailExtract
public import SymPlGH.Evaluation.Odd.Chains.JointCorner
public import SymPlGH.Evaluation.Odd.Chains.WordsPowers
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.Realized

/-!
# The five-rail relation at the joint corner (Lemma 15.16)

See Lemma 15.16, at a chain datum over the words read in the bimodules over the
reference, with the corner crossing of `ChainData.JointCorner`: for a carrier `T` with passages of both probes,
natural for products and units, and a state of `T` transparent for both with a left inverse, the five-rail relation
holds on `e ((P ⊗ Q) ⊗ T) e` (`JointCorner.fiveRail`). The rails are orthogonal projections by the faithful Gram of
the words (`ReadWords.eq_zero_of_comp_adjoint`), and the commutation of the rail with the conjugated mirror rail is
the point lemma at whole finite type (`ReadWords.commute_of_common_fixed`, Lemma 15.16): the compression of the two
projections is actual.

The transparent states are the tensor products of the seed `v` on the letters `W` and of the dual seed `v^v` on the
letters `Wᵛ` (Lemma 15.16), with left inverses `v^*` and `(v ⊗ 1) cap` (`dualSeed_retract`).
The words used are `W Wᵛ`, `W W Wᵛ` and `W Wᵛ Wᵛ` (`fiveRail_WWd`, `fiveRail_WWWd`, `fiveRail_WWdWd`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.LiftDagger

universe u v

/-! ### Actuality of the rails -/

namespace FiveRail

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {ac : ActualClass d}

/-- The five-rail action is actual when the multiplication and the passage are. -/
theorem act_mem (P : FrobeniusAlgebra d) {T : C} (r : Passage d P.obj T) (hm : P.mul ∈ ac.actual)
    (hr : r.map ∈ ac.actual) : FiveRail.act P r ∈ ac.actual := by
  unfold FiveRail.act
  exact ac.comp_mem (actual_associator_inv' _ _ _) (ac.comp_mem (ac.whiskerRight_mem _ hr)
    (ac.comp_mem (ac.associator_mem _ _ _) (ac.whiskerLeft_mem _ hm)))

/-- The control projection is actual when the multiplication and the passage are. -/
theorem control_mem (P : FrobeniusAlgebra d) {T : C} (r : Passage d P.obj T) (hm : P.mul ∈ ac.actual)
    (hr : r.map ∈ ac.actual) : control P r ∈ ac.actual := by
  unfold control proj
  exact ac.comp_mem (ac.whiskerRight_mem _ (ac.adjoint_mem hm)) (ac.comp_mem (ac.associator_mem _ _ _)
    (ac.whiskerLeft_mem _ (act_mem P r hm hr)))

namespace Data

variable (D : Data d)

/-- The comparison `beta` at the joint corner is actual. -/
theorem beta_mem : D.beta ∈ ac.actual := by
  unfold beta
  exact ac.comp_mem (ac.associator_mem _ _ _) (ac.comp_mem (ac.whiskerLeft_mem _ (ac.whiskerLeft_mem _
    (actual_associator_inv' _ _ _))) (ac.whiskerLeft_mem _ (actual_associator_inv' _ _ _)))

/-- The rail projection is actual when its inputs are. -/
theorem rail_mem (hm : D.Q.mul ∈ ac.actual) (hs : D.S.map ∈ ac.actual) : D.rail ∈ ac.actual := by
  unfold rail
  exact ac.comp_mem (D.beta_mem) (ac.comp_mem (ac.whiskerLeft_mem _ (ac.whiskerRight_mem _
    (control_mem D.Q D.S hm hs))) (ac.adjoint_mem D.beta_mem))

/-- The map `omega` is actual when the crossing is. -/
theorem omega_mem (hX : D.X ∈ ac.actual) : D.omega ∈ ac.actual := by
  unfold omega
  rw [MonoidalCategory.tensorHom_def]
  exact ac.comp_mem (ac.whiskerRight_mem _ hX) (ac.whiskerLeft_mem _ (ac.whiskerLeft_mem _
    (ac.adjoint_mem hX)))

/-- The five-rail crossing projection is actual when its inputs are. -/
theorem cross5_mem (hX : D.X ∈ ac.actual) (hm : D.P.mul ∈ ac.actual) (hr : D.R.map ∈ ac.actual) :
    D.cross5 ∈ ac.actual := by
  unfold cross5
  exact ac.comp_mem (D.omega_mem hX) (ac.comp_mem (D.mirror.rail_mem hm hr) (ac.adjoint_mem (D.omega_mem hX)))

end Data

end FiveRail

/-! ### The dual seed and the tensor states -/

section States

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d}

/-- The costate `(v ⊗ 1) cap` of `Wᵛ`. -/
def ChainData.dualCostate (D : ChainData d act) : D.Wd ⟶ 𝟙_ C := (λ_ D.Wd).inv ≫ (D.seed ▷ D.Wd) ≫ D.cap

/-- **The dual seed has the left inverse `(v ⊗ 1) cap`**: bending back through the cap gives `v^* v = 1`. -/
theorem ChainData.dualSeed_retract (D : ChainData d act) : dualSeed D ≫ D.dualCostate = 𝟙 _ := by
  unfold ChainData.dualCostate
  calc dualSeed D ≫ (λ_ D.Wd).inv ≫ (D.seed ▷ D.Wd) ≫ D.cap
      = D.seed ≫ ((ρ_ D.W).inv ≫ D.W ◁ dualSeed D ≫ D.cap) := by
        rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, unitors_inv_equal,
          ← rightUnitor_inv_naturality_assoc]
    _ = 𝟙 _ := by rw [← seedAdj_eq_dualSeed, D.seed_iso]

/-- A tensor product of states with left inverses has the tensor product of the left inverses. -/
theorem tensorState_retract {X Y : C} {s : 𝟙_ C ⟶ X} {s' : X ⟶ 𝟙_ C} {t : 𝟙_ C ⟶ Y} {t' : Y ⟶ 𝟙_ C}
    (hs : s ≫ s' = 𝟙 _) (ht : t ≫ t' = 𝟙 _) :
    ((λ_ (𝟙_ C)).inv ≫ (s ⊗ₘ t)) ≫ ((s' ⊗ₘ t') ≫ (λ_ (𝟙_ C)).hom) = 𝟙 _ := by
  rw [Category.assoc, ← Category.assoc (s ⊗ₘ t), tensorHom_comp_tensorHom, hs, ht, id_tensorHom_id,
    Category.id_comp, Iso.inv_hom_id]

variable (D : ChainData d act)

/-- The seed tensor `v ⊗ v^v` of `W ⊗ Wᵛ`. -/
def ChainData.seedWWd : 𝟙_ C ⟶ D.W ⊗ D.Wd := (λ_ (𝟙_ C)).inv ≫ (D.seed ⊗ₘ dualSeed D)

/-- Its left inverse `v^* ⊗ (v ⊗ 1) cap`. -/
def ChainData.costWWd : D.W ⊗ D.Wd ⟶ 𝟙_ C := (d.adjoint D.seed ⊗ₘ D.dualCostate) ≫ (λ_ (𝟙_ C)).hom

/-- The seed tensor `v ⊗ v ⊗ v^v` of `W ⊗ (W ⊗ Wᵛ)`. -/
def ChainData.seedWWWd : 𝟙_ C ⟶ D.W ⊗ (D.W ⊗ D.Wd) := (λ_ (𝟙_ C)).inv ≫ (D.seed ⊗ₘ D.seedWWd)

/-- The costate on `W ⊗ (W ⊗ Wᵈ)`: the adjoint of the seed tensored with the costate on `W ⊗ Wᵈ`. -/
def ChainData.costWWWd : D.W ⊗ (D.W ⊗ D.Wd) ⟶ 𝟙_ C := (d.adjoint D.seed ⊗ₘ D.costWWd) ≫ (λ_ (𝟙_ C)).hom

/-- The seed tensor `v^v ⊗ v^v` of `Wᵛ ⊗ Wᵛ`. -/
def ChainData.seedWdWd : 𝟙_ C ⟶ D.Wd ⊗ D.Wd := (λ_ (𝟙_ C)).inv ≫ (dualSeed D ⊗ₘ dualSeed D)

/-- The costate on `Wᵈ ⊗ Wᵈ`: the tensor square of the dual costate. -/
def ChainData.costWdWd : D.Wd ⊗ D.Wd ⟶ 𝟙_ C := (D.dualCostate ⊗ₘ D.dualCostate) ≫ (λ_ (𝟙_ C)).hom

/-- The seed tensor `v ⊗ v^v ⊗ v^v` of `W ⊗ (Wᵛ ⊗ Wᵛ)`. -/
def ChainData.seedWWdWd : 𝟙_ C ⟶ D.W ⊗ (D.Wd ⊗ D.Wd) := (λ_ (𝟙_ C)).inv ≫ (D.seed ⊗ₘ D.seedWdWd)

/-- The costate on `W ⊗ (Wᵈ ⊗ Wᵈ)`: the adjoint of the seed tensored with the costate on `Wᵈ ⊗ Wᵈ`. -/
def ChainData.costWWdWd : D.W ⊗ (D.Wd ⊗ D.Wd) ⟶ 𝟙_ C := (d.adjoint D.seed ⊗ₘ D.costWdWd) ≫ (λ_ (𝟙_ C)).hom

/-- The seed of `W Wᵛ` followed by its costate is the identity. -/
theorem ChainData.seedWWd_retract : D.seedWWd ≫ D.costWWd = 𝟙 _ :=
  tensorState_retract D.seed_iso D.dualSeed_retract

/-- The seed of `W W Wᵛ` followed by its costate is the identity. -/
theorem ChainData.seedWWWd_retract : D.seedWWWd ≫ D.costWWWd = 𝟙 _ :=
  tensorState_retract D.seed_iso D.seedWWd_retract

/-- The seed of `Wᵛ Wᵛ` followed by its costate is the identity. -/
theorem ChainData.seedWdWd_retract : D.seedWdWd ≫ D.costWdWd = 𝟙 _ :=
  tensorState_retract D.dualSeed_retract D.dualSeed_retract

/-- The seed of `W Wᵛ Wᵛ` followed by its costate is the identity. -/
theorem ChainData.seedWWdWd_retract : D.seedWWdWd ≫ D.costWWdWd = 𝟙 _ :=
  tensorState_retract D.seed_iso D.seedWdWd_retract

/-- The seed tensors pass the cabled passages of a probe whose passage through `W` passes the seed and whose passage
through `Wᵛ` is the genuine mate. -/
theorem ChainData.seedWWd_transparent {X : C} (r : Passage d X D.W) (rd : Passage d X D.Wd)
    (hv : r.Transparent D.seed) (hm : CupPasses D.cup r rd) : (r.cable rd).Transparent D.seedWWd :=
  Passage.transparent_cable hv (dualSeed_transparent r rd hv hm)

/-- A passage transparent to the seed and passing the cup is transparent to the seed of `W W Wᵛ`. -/
theorem ChainData.seedWWWd_transparent {X : C} (r : Passage d X D.W) (rd : Passage d X D.Wd)
    (hv : r.Transparent D.seed) (hm : CupPasses D.cup r rd) :
    (r.cable (r.cable rd)).Transparent D.seedWWWd :=
  Passage.transparent_cable hv (D.seedWWd_transparent r rd hv hm)

/-- A passage transparent to the seed and passing the cup is transparent to the seed of `W Wᵛ Wᵛ`. -/
theorem ChainData.seedWWdWd_transparent {X : C} (r : Passage d X D.W) (rd : Passage d X D.Wd)
    (hv : r.Transparent D.seed) (hm : CupPasses D.cup r rd) :
    (r.cable (rd.cable rd)).Transparent D.seedWWdWd :=
  Passage.transparent_cable hv (Passage.transparent_cable (dualSeed_transparent r rd hv hm)
    (dualSeed_transparent r rd hv hm))

end States

/-! ### The five-rail relation at the joint corner -/

section Words

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {L : Type} {read : L → BimCat F}
  {act : ActualClass (ReadWords.dagger read (BimCat.bimMonoidalDagger (F := F)))}
  {D : ChainData (ReadWords.dagger read (BimCat.bimMonoidalDagger (F := F))) act} (J : D.JointCorner)

namespace ChainData.JointCorner

/-- **The five-rail data of the joint corner** at a carrier with passages of both probes and a transparent state
with a left inverse. -/
def fiveRailData {T : ReadWords.Words read}
    (RT : Passage (ReadWords.dagger read (BimCat.bimMonoidalDagger (F := F))) D.P.obj T)
    (ST : Passage (ReadWords.dagger read (BimCat.bimMonoidalDagger (F := F))) D.Q.obj T)
    (hRm : RT.MulNatural D.P) (hRu : RT.UnitFlip D.P) (hSm : ST.MulNatural D.Q) (hSu : ST.UnitFlip D.Q)
    (ξ : 𝟙_ (ReadWords.Words read) ⟶ T) (ξ' : T ⟶ 𝟙_ (ReadWords.Words read)) (hRξ : RT.Transparent ξ)
    (hSξ : ST.Transparent ξ) (hξ : ξ ≫ ξ' = 𝟙 _) :
    FiveRail.Data (ReadWords.dagger read (BimCat.bimMonoidalDagger (F := F))) where
  P := D.P
  Q := D.Q
  T := T
  R := RT
  S := ST
  R_mul := hRm
  R_unit := hRu
  S_mul := hSm
  S_unit := hSu
  ξ := ξ
  ξ' := ξ'
  R_ξ := hRξ
  S_ξ := hSξ
  retract := hξ
  e := J.e
  e_idem := J.e_idem
  e_adjoint := J.e_adjoint
  e_P := J.e_P
  e_Q := J.e_Q
  X := J.cross
  X_iso := J.cross_iso
  X_coiso := J.cross_coiso
  lact_X := J.lact_cross
  X_unitP := J.cross_unitP
  X_unitQ := J.cross_unitQ
  X_nest := J.cross_nest

/-- **The five-rail relation at the joint corner** (Lemma 15.16): on `e ((P ⊗ Q) ⊗ T) e`,
`(1 ⊗ C_0)(R_T ⊗ 1)(1 ⊗ S_T) = (S_T ⊗ 1)(1 ⊗ R_T)(C_0 ⊗ 1)`. -/
theorem fiveRail {T : ReadWords.Words read}
    (RT : Passage (ReadWords.dagger read (BimCat.bimMonoidalDagger (F := F))) D.P.obj T)
    (ST : Passage (ReadWords.dagger read (BimCat.bimMonoidalDagger (F := F))) D.Q.obj T)
    (hRm : RT.MulNatural D.P) (hRu : RT.UnitFlip D.P) (hSm : ST.MulNatural D.Q) (hSu : ST.UnitFlip D.Q)
    (hRa : RT.map ∈ act.actual) (hSa : ST.map ∈ act.actual)
    (ξ : 𝟙_ (ReadWords.Words read) ⟶ T) (ξ' : T ⟶ 𝟙_ (ReadWords.Words read)) (hRξ : RT.Transparent ξ)
    (hSξ : ST.Transparent ξ) (hξ : ξ ≫ ξ' = 𝟙 _) :
    lact J.e ((D.P.obj ⊗ D.Q.obj) ⊗ T) ≫ ract J.e ((D.P.obj ⊗ D.Q.obj) ⊗ T) ≫ (RT.tensorLeft ST).map ≫
        (T ◁ J.cross) =
      lact J.e ((D.P.obj ⊗ D.Q.obj) ⊗ T) ≫ ract J.e ((D.P.obj ⊗ D.Q.obj) ⊗ T) ≫ (J.cross ▷ T) ≫
        (ST.tensorLeft RT).map := by
  set D5 := J.fiveRailData RT ST hRm hRu hSm hSu ξ ξ' hRξ hSξ hξ with hD5
  have pos : ∀ {X Y : ReadWords.Words read} (f : X ⟶ Y),
      f ≫ (ReadWords.dagger read (BimCat.bimMonoidalDagger (F := F))).adjoint f = 0 → f = 0 :=
    fun f h => ReadWords.eq_zero_of_comp_adjoint f h
  have powers : D5.nested ≠ 0 → D5.rail ≫ D5.cross5 = D5.cross5 ≫ D5.rail := fun hw =>
    ReadWords.commute_of_common_fixed D.finite D5.rail_idem (D5.rail_adjoint pos) D5.cross5_idem
      (D5.cross5_adjoint pos) hw D5.nested_rail D5.nested_cross5
      (act.comp_mem (D5.rail_mem D.Q_mul_actual hSa) (act.comp_mem
        (D5.cross5_mem J.cross_actual D.P_mul_actual hRa) (D5.rail_mem D.Q_mul_actual hSa)))
  have h := D5.relation powers
  simp only [FiveRail.Data.cut, Category.assoc] at h
  exact h

/-- **The five-rail relation on `e W Wᵛ e`** (Lemma 15.16). -/
theorem fiveRail_WWd :
    lact J.e ((D.P.obj ⊗ D.Q.obj) ⊗ (D.W ⊗ D.Wd)) ≫ ract J.e ((D.P.obj ⊗ D.Q.obj) ⊗ (D.W ⊗ D.Wd)) ≫
        ((D.R.cable D.Rd).tensorLeft (D.S.cable D.Sd)).map ≫ ((D.W ⊗ D.Wd) ◁ J.cross) =
      lact J.e ((D.P.obj ⊗ D.Q.obj) ⊗ (D.W ⊗ D.Wd)) ≫ ract J.e ((D.P.obj ⊗ D.Q.obj) ⊗ (D.W ⊗ D.Wd)) ≫
        (J.cross ▷ (D.W ⊗ D.Wd)) ≫ ((D.S.cable D.Sd).tensorLeft (D.R.cable D.Rd)).map :=
  J.fiveRail _ _ (cable_mulNatural _ D.R_mul D.Rd_mul) (cable_unitFlip _ D.R_unit D.Rd_unit)
    (cable_mulNatural _ D.S_mul D.Sd_mul) (cable_unitFlip _ D.S_unit D.Sd_unit)
    (cable_actual D.R_actual D.Rd_actual) (cable_actual D.S_actual D.Sd_actual) D.seedWWd D.costWWd
    (D.seedWWd_transparent D.R D.Rd D.R_seed D.R_mate) (D.seedWWd_transparent D.S D.Sd D.S_seed D.S_mate)
    D.seedWWd_retract

/-- **The five-rail relation on `e W W Wᵛ e`** (Lemma 15.16). -/
theorem fiveRail_WWWd :
    lact J.e ((D.P.obj ⊗ D.Q.obj) ⊗ (D.W ⊗ (D.W ⊗ D.Wd))) ≫
        ract J.e ((D.P.obj ⊗ D.Q.obj) ⊗ (D.W ⊗ (D.W ⊗ D.Wd))) ≫
        ((D.R.cable (D.R.cable D.Rd)).tensorLeft (D.S.cable (D.S.cable D.Sd))).map ≫
        ((D.W ⊗ (D.W ⊗ D.Wd)) ◁ J.cross) =
      lact J.e ((D.P.obj ⊗ D.Q.obj) ⊗ (D.W ⊗ (D.W ⊗ D.Wd))) ≫
        ract J.e ((D.P.obj ⊗ D.Q.obj) ⊗ (D.W ⊗ (D.W ⊗ D.Wd))) ≫
        (J.cross ▷ (D.W ⊗ (D.W ⊗ D.Wd))) ≫ ((D.S.cable (D.S.cable D.Sd)).tensorLeft (D.R.cable (D.R.cable D.Rd))).map :=
  J.fiveRail _ _ (cable_mulNatural _ D.R_mul (cable_mulNatural _ D.R_mul D.Rd_mul))
    (cable_unitFlip _ D.R_unit (cable_unitFlip _ D.R_unit D.Rd_unit))
    (cable_mulNatural _ D.S_mul (cable_mulNatural _ D.S_mul D.Sd_mul))
    (cable_unitFlip _ D.S_unit (cable_unitFlip _ D.S_unit D.Sd_unit))
    (cable_actual D.R_actual (cable_actual D.R_actual D.Rd_actual))
    (cable_actual D.S_actual (cable_actual D.S_actual D.Sd_actual)) D.seedWWWd D.costWWWd
    (D.seedWWWd_transparent D.R D.Rd D.R_seed D.R_mate) (D.seedWWWd_transparent D.S D.Sd D.S_seed D.S_mate)
    D.seedWWWd_retract

/-- **The five-rail relation on `e W Wᵛ Wᵛ e`**, the cut word for the identity through `Wᵛ`. -/
theorem fiveRail_WWdWd :
    lact J.e ((D.P.obj ⊗ D.Q.obj) ⊗ (D.W ⊗ (D.Wd ⊗ D.Wd))) ≫
        ract J.e ((D.P.obj ⊗ D.Q.obj) ⊗ (D.W ⊗ (D.Wd ⊗ D.Wd))) ≫
        ((D.R.cable (D.Rd.cable D.Rd)).tensorLeft (D.S.cable (D.Sd.cable D.Sd))).map ≫
        ((D.W ⊗ (D.Wd ⊗ D.Wd)) ◁ J.cross) =
      lact J.e ((D.P.obj ⊗ D.Q.obj) ⊗ (D.W ⊗ (D.Wd ⊗ D.Wd))) ≫
        ract J.e ((D.P.obj ⊗ D.Q.obj) ⊗ (D.W ⊗ (D.Wd ⊗ D.Wd))) ≫
        (J.cross ▷ (D.W ⊗ (D.Wd ⊗ D.Wd))) ≫
        ((D.S.cable (D.Sd.cable D.Sd)).tensorLeft (D.R.cable (D.Rd.cable D.Rd))).map :=
  J.fiveRail _ _ (cable_mulNatural _ D.R_mul (cable_mulNatural _ D.Rd_mul D.Rd_mul))
    (cable_unitFlip _ D.R_unit (cable_unitFlip _ D.Rd_unit D.Rd_unit))
    (cable_mulNatural _ D.S_mul (cable_mulNatural _ D.Sd_mul D.Sd_mul))
    (cable_unitFlip _ D.S_unit (cable_unitFlip _ D.Sd_unit D.Sd_unit))
    (cable_actual D.R_actual (cable_actual D.Rd_actual D.Rd_actual))
    (cable_actual D.S_actual (cable_actual D.Sd_actual D.Sd_actual)) D.seedWWdWd D.costWWdWd
    (D.seedWWdWd_transparent D.R D.Rd D.R_seed D.R_mate) (D.seedWWdWd_transparent D.S D.Sd D.S_seed D.S_mate)
    D.seedWWdWd_retract

end ChainData.JointCorner

end Words

end SymPlGH.Evaluation.Odd.Chains
