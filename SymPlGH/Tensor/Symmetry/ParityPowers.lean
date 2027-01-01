module

public import SymPlGH.Tensor.Symmetry.PowerTransducer
public import SymPlGH.Literature.CompactOpeningNeutralSubcategories

/-!
# An even generator from a grade-one object

See Section 17. Let `W` have grade one, with an arrow
`𝟙 → W` with a left inverse, in a category with grade projectors and a balanced twist whose
square is the identity on grade one. The twist splits `W` into its parts `W^±` (the ranges of
`(1 ± θ)/2`), and the even object `V0 := (W ⊗ W)^+` contains `W^+ ⊗ W^+` and `W^- ⊗ W^-`.
Every even object with a nonzero arrow into a power of `W` has a nonzero arrow into a power of
`V0` (`exists_even_ne_zero_power`).

The arrow is read factor by factor. A plus factor enters `V0` beside the unit arrow `𝟙 → W^+`. A
minus factor is carried until the next minus factor, and the two enter `V0` together. A plus
factor arriving while a minus factor is carried passes it by the braiding of the category. At
the end nothing is carried, because the twist is `-1` on a power of `V0` times `W^-` and `+1` on
the even source.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Tensor.Symmetry

open CategoryTheory MonoidalCategory Limits
open SymPlGH.CompactOpening

universe u v

namespace Parity

section Signs

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- The tensor product of scalar multiples of two morphisms is the product of the scalars times
    their tensor product. -/
theorem smul_tensorHom_smul {X Y X' Y' : C} (a b : ℂ) (f : X ⟶ Y) (g : X' ⟶ Y') :
    (a • f) ⊗ₘ (b • g) = (a * b) • (f ⊗ₘ g) := by
  rw [tensorHom_def, tensorHom_def, MonoidalLinear.smul_whiskerRight,
    MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, smul_smul, mul_comm]

/-- The sign projector `(1 + ε θ) / 2` of an involution. -/
def signProj {W : C} (θ : W ⟶ W) (ε : ℂ) : W ⟶ W := (1 / 2 : ℂ) • (𝟙 W + ε • θ)

variable {W : C} (θ : W ⟶ W) (hθ : θ ≫ θ = 𝟙 W) (ε : ℂ) (hε : ε * ε = 1)

include hθ hε in
/-- The sign projection is an eigenprojection of the twist. -/
theorem signProj_twist : signProj θ ε ≫ θ = ε • signProj θ ε := by
  unfold signProj
  simp only [Linear.smul_comp, Preadditive.add_comp, hθ, Category.id_comp, smul_add, smul_smul]
  rw [show ε * (1 / 2 * ε) = 1 / 2 by linear_combination (1 / 2 : ℂ) * hε, mul_comm ε (1 / 2),
    add_comm]

include hθ hε in
/-- The sign projection is idempotent. -/
theorem signProj_idem : signProj θ ε ≫ signProj θ ε = signProj θ ε := by
  nth_rewrite 2 [signProj]
  rw [Linear.comp_smul, Preadditive.comp_add, Linear.comp_smul, signProj_twist θ hθ ε hε,
    Category.comp_id, smul_smul, hε, one_smul, ← two_smul ℂ, smul_smul]
  norm_num

include hθ hε in
/-- The inclusion of the range of the sign projector is an eigenvector of the involution. -/
theorem incl_twist {R : C} (i : R ⟶ W) (p : W ⟶ R) (ip : i ≫ p = 𝟙 R)
    (pi : p ≫ i = signProj θ ε) : i ≫ θ = ε • i := by
  calc
    i ≫ θ = i ≫ (p ≫ i) ≫ θ := by rw [← Category.assoc, ← Category.assoc, ip, Category.id_comp]
    _ = ε • i := by
      rw [pi, signProj_twist θ hθ ε hε, Linear.comp_smul, ← pi, ← Category.assoc, ip,
        Category.id_comp]

end Signs

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [Preadditive C]
  [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [LeftRigidCategory C]
  [IsIdempotentComplete C] {Γ : Type} [CommGroup Γ] [Fintype Γ] (D : GradeProjectors C Γ)
  (T : D.toStructuralGrading.Balanced)

/-- The twist of a tensor product of a grade-one object is the tensor product of the twists. -/
theorem twist_tensor_of_gradeOne {X : C} (hX : D.Homogeneous X 1) (Y : C) :
    T.twist.app (X ⊗ Y) = T.twist.app X ⊗ₘ T.twist.app Y := by
  rw [T.tensor_twist, T.neutral_transparent D.toStructuralGrading hX, Category.id_comp]

/-- The powers of an even object are even. -/
theorem even_tensorPow {X : C} (hX : D.evenProperty T X) :
    ∀ m, D.evenProperty T (SymPlGH.tensorPow C X m)
  | 0 => (D.evenProperty T).prop_unit
  | m + 1 => ObjectProperty.prop_tensor (even_tensorPow hX m) hX

/-- The underlying object of a power in the even part. -/
theorem even_tensorPow_obj (V0 : D.Even T) :
    ∀ m, (SymPlGH.tensorPow (D.Even T) V0 m).obj = SymPlGH.tensorPow C V0.obj m
  | 0 => rfl
  | m + 1 => by
    change (SymPlGH.tensorPow (D.Even T) V0 m).obj ⊗ V0.obj = SymPlGH.tensorPow C V0.obj m ⊗ V0.obj
    rw [even_tensorPow_obj V0 m]

/-- The data of the parity transducer: the sign summands of `W`, the even object `V0` with its
inclusion into `W ⊗ W`, and the unit arrow into `W^+`. -/
structure Data (W : C) where
  Wp : C
  Wm : C
  ip : Wp ⟶ W
  pp : W ⟶ Wp
  im : Wm ⟶ W
  pm : W ⟶ Wm
  ip_pp : ip ≫ pp = 𝟙 Wp
  im_pm : im ≫ pm = 𝟙 Wm
  total : pp ≫ ip + pm ≫ im = 𝟙 W
  ip_twist : ip ≫ T.twist.app W = ip
  im_twist : im ≫ T.twist.app W = (-1 : ℂ) • im
  V0 : C
  i0 : V0 ⟶ W ⊗ W
  p0 : W ⊗ W ⟶ V0
  i0_p0 : i0 ≫ p0 = 𝟙 V0
  p0_i0 : p0 ≫ i0 = signProj (T.twist.app (W ⊗ W)) 1
  unitP : 𝟙_ C ⟶ Wp
  unitP_split : SplitArrow unitP

namespace Data

variable {D T} {W : C} (hW : D.Homogeneous W 1)
  (sq : ∀ X, D.Homogeneous X 1 → T.twist.app X ≫ T.twist.app X = 𝟙 X) (P : Data D T W)

include hW in
/-- Two factors of the same sign enter `V0`. -/
theorem pair_split {A B : C} (i : A ⟶ W) (k : B ⟶ W) (ε : ℂ) (hε : ε * ε = 1)
    (hi : i ≫ T.twist.app W = ε • i) (hk : k ≫ T.twist.app W = ε • k) (p : W ⟶ A) (q : W ⟶ B)
    (hip : i ≫ p = 𝟙 A) (hkq : k ≫ q = 𝟙 B) : SplitArrow ((i ⊗ₘ k) ≫ P.p0) := by
  refine ⟨P.i0 ≫ (p ⊗ₘ q), ?_⟩
  have fix : (i ⊗ₘ k) ≫ signProj (T.twist.app (W ⊗ W)) 1 = i ⊗ₘ k := by
    unfold signProj
    rw [twist_tensor_of_gradeOne D T hW, Linear.comp_smul, Preadditive.comp_add,
      Linear.comp_smul, tensorHom_comp_tensorHom, hi, hk, smul_tensorHom_smul, hε, one_smul,
      one_smul, Category.comp_id, ← two_smul ℂ, smul_smul]
    norm_num
  rw [Category.assoc, ← Category.assoc P.p0, P.p0_i0, ← Category.assoc, fix,
    tensorHom_comp_tensorHom, hip, hkq, id_tensorHom_id]

/-- A plus factor enters `V0` beside the unit arrow into `W^+`. -/
def plus : P.Wp ⟶ P.V0 := (ρ_ P.Wp).inv ≫ (P.Wp ◁ P.unitP) ≫ (P.ip ⊗ₘ P.ip) ≫ P.p0

include hW in
/-- The plus projection is a split arrow. -/
theorem plus_split : SplitArrow P.plus :=
  (SplitArrow.ofIsoInv (ρ_ _)).comp ((P.unitP_split.whiskerLeft _).comp
    (pair_split hW P P.ip P.ip 1 (one_mul 1) (by rw [P.ip_twist, one_smul])
      (by rw [P.ip_twist, one_smul]) P.pp P.pp P.ip_pp P.ip_pp))

/-- Two minus factors enter `V0`. -/
def pair : P.Wm ⊗ P.Wm ⟶ P.V0 := (P.im ⊗ₘ P.im) ≫ P.p0

include hW in
/-- The minus pair projection is a split arrow. -/
theorem pair_minus_split : SplitArrow P.pair :=
  pair_split hW P P.im P.im (-1) (by norm_num) P.im_twist P.im_twist P.pm P.pm P.im_pm P.im_pm

/-- The carried objects: nothing, or one minus factor. -/
def carry : Bool → C
  | false => 𝟙_ C
  | true => P.Wm

/-- The sign summands of `W`. -/
def piece : Bool → C
  | false => P.Wp
  | true => P.Wm

/-- The projections onto the sign summands. -/
def proj : ∀ b, W ⟶ P.piece b
  | false => P.pp
  | true => P.pm

/-- The inclusions of the sign summands. -/
def incl : ∀ b, P.piece b ⟶ W
  | false => P.ip
  | true => P.im

/-- One step of the parity transducer. -/
def step : ∀ s b, P.carry s ⊗ P.piece b ⟶ P.V0 ⊗ P.carry (xor s b)
  | false, false => (λ_ P.Wp).hom ≫ P.plus ≫ (ρ_ P.V0).inv
  | false, true => (P.unitP ≫ P.plus) ▷ P.Wm
  | true, false => (β_ P.Wm P.Wp).hom ≫ (P.plus ▷ P.Wm)
  | true, true => P.pair ≫ (ρ_ P.V0).inv

include hW in
/-- Every parity step arrow splits. -/
theorem step_split : ∀ s b, SplitArrow (P.step s b)
  | false, false => (SplitArrow.ofIso _).comp ((plus_split hW P).comp (SplitArrow.ofIsoInv _))
  | false, true => (P.unitP_split.comp (plus_split hW P)).whiskerRight _
  | true, false => (SplitArrow.ofIso _).comp ((plus_split hW P).whiskerRight _)
  | true, true => (pair_minus_split hW P).comp (SplitArrow.ofIsoInv _)

/-- **The parity transducer.** -/
def transducer : PowerTransducer W P.V0 where
  ι := Bool
  piece := P.piece
  proj := P.proj
  incl := P.incl
  total := by
    rw [Fintype.sum_bool]
    change P.pm ≫ P.im + P.pp ≫ P.ip = 𝟙 W
    rw [add_comm]
    exact P.total
  σ := Bool
  carry := P.carry
  start := false
  init := 𝟙 _
  init_split := SplitArrow.id _
  next := xor
  step := P.step
  step_split := step_split hW P

include sq in
/-- The twist is `-1` on the minus summand. -/
theorem twist_minus : T.twist.app P.Wm = (-1 : ℂ) • 𝟙 P.Wm := by
  have natural := T.twist.naturality P.im
  change P.im ≫ T.twist.app W = T.twist.app P.Wm ≫ P.im at natural
  calc
    T.twist.app P.Wm = T.twist.app P.Wm ≫ P.im ≫ P.pm := by
      rw [P.im_pm]; exact (Category.comp_id _).symm
    _ = _ := by
      rw [← Category.assoc, ← natural, P.im_twist, Linear.smul_comp, P.im_pm]

end Data

end Parity

open Parity in
/-- **An even generator from a grade-one object** (for Lemma 17.16): if the twist
squares to the identity on grade one, a grade-one object `W` with an arrow `𝟙 → W` with a left
inverse gives an even object `V0` such that every even object with a nonzero arrow into a power of
`W` has a nonzero arrow into a power of `V0`. -/
theorem exists_even_ne_zero_power {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C]
    [MonoidalLinear ℂ C] [LeftRigidCategory C] [IsIdempotentComplete C] {Γ : Type} [CommGroup Γ]
    [Fintype Γ] (D : GradeProjectors C Γ) (T : D.toStructuralGrading.Balanced)
    (sq : ∀ X, D.Homogeneous X 1 → T.twist.app X ≫ T.twist.app X = 𝟙 X)
    {W : C} (hW : D.Homogeneous W 1) (u : 𝟙_ C ⟶ W) (hu : SplitArrow u) :
    ∃ V0 : D.Even T, ∀ (Y : D.Even T) (N : ℕ) (f : Y.obj ⟶ SymPlGH.tensorPow C W N), f ≠ 0 →
      ∃ (m : ℕ) (x : Y ⟶ SymPlGH.tensorPow (D.Even T) V0 m), x ≠ 0 := by
  let θ := T.twist.app W
  have hθ : θ ≫ θ = 𝟙 W := sq W hW
  have hWW : D.Homogeneous (W ⊗ W) 1 := by simpa using D.tensor_homogeneous hW hW
  have hθ2 := sq (W ⊗ W) hWW
  obtain ⟨Wp, ip, pp, ip_pp, pp_ip⟩ := IsIdempotentComplete.idempotents_split W
    (signProj θ 1) (signProj_idem θ hθ 1 (one_mul 1))
  obtain ⟨Wm, im, pm, im_pm, pm_im⟩ := IsIdempotentComplete.idempotents_split W
    (signProj θ (-1)) (signProj_idem θ hθ (-1) (by norm_num))
  obtain ⟨V0, i0, p0, i0_p0, p0_i0⟩ := IsIdempotentComplete.idempotents_split (W ⊗ W)
    (signProj (T.twist.app (W ⊗ W)) 1) (signProj_idem _ hθ2 1 (one_mul 1))
  obtain ⟨ru, hru⟩ := hu
  have u_twist : u ≫ θ = u := by
    have natural := T.twist.naturality u
    change u ≫ θ = T.twist.app (𝟙_ C) ≫ u at natural
    rw [natural, T.twist_unit, Category.id_comp]
  have ip_twist : ip ≫ θ = ip := by
    rw [incl_twist θ hθ 1 (one_mul 1) ip pp ip_pp pp_ip, one_smul]
  let P : Data D T W :=
    { Wp, Wm, ip, pp, im, pm, ip_pp, im_pm
      total := by
        rw [pp_ip, pm_im]
        unfold signProj
        rw [← smul_add, add_add_add_comm, ← add_smul, add_neg_cancel, zero_smul, add_zero,
          ← two_smul ℂ, smul_smul]
        norm_num
      ip_twist
      im_twist := incl_twist θ hθ (-1) (by norm_num) im pm im_pm pm_im
      V0, i0, p0, i0_p0, p0_i0
      unitP := u ≫ pp
      unitP_split := by
        refine ⟨ip ≫ ru, ?_⟩
        rw [Category.assoc, ← Category.assoc pp, pp_ip]
        have : u ≫ signProj θ 1 = u := by
          unfold signProj
          rw [Linear.comp_smul, Preadditive.comp_add, one_smul, u_twist, Category.comp_id,
            ← two_smul ℂ, smul_smul]
          norm_num
        rw [← Category.assoc, this, hru] }
  have even0 : D.evenProperty T V0 := by
    have hV0 : D.Homogeneous V0 1 := D.retract i0 p0 i0_p0 hWW
    refine ⟨hV0, ?_⟩
    have natural := T.twist.naturality i0
    change i0 ≫ T.twist.app (W ⊗ W) = T.twist.app V0 ≫ i0 at natural
    have fix : i0 ≫ T.twist.app (W ⊗ W) = i0 := by
      rw [incl_twist _ hθ2 1 (one_mul 1) i0 p0 i0_p0 p0_i0, one_smul]
    calc
      T.twist.app V0 = T.twist.app V0 ≫ i0 ≫ p0 := by
        rw [i0_p0]; exact (Category.comp_id _).symm
      _ = 𝟙 V0 := by rw [← Category.assoc, ← natural, fix, i0_p0]
  refine ⟨⟨V0, even0⟩, ?_⟩
  intro Y N f hf
  obtain ⟨m, s, g, hg⟩ := (P.transducer hW).exists_ne_zero N f hf
  cases s with
  | false =>
    let g' : Y.obj ⟶ SymPlGH.tensorPow C V0 m := g ≫ (ρ_ _).hom
    have hg' : g' ≠ 0 := SplitArrow.comp_ne_zero hg (SplitArrow.ofIso _)
    let e := even_tensorPow_obj D T ⟨V0, even0⟩ m
    refine ⟨m, ObjectProperty.homMk (g' ≫ eqToHom e.symm), fun z => hg' ?_⟩
    have z' := congrArg (fun x : Y ⟶ SymPlGH.tensorPow (D.Even T) ⟨V0, even0⟩ m => x.hom) z
    simp only [ObjectProperty.homMk_hom] at z'
    simpa using congrArg (fun x => x ≫ eqToHom e) z'
  | true =>
    exfalso
    let g' : Y.obj ⟶ SymPlGH.tensorPow C V0 m ⊗ Wm := g
    apply hg
    change g' = 0
    have hpow := even_tensorPow D T even0 m
    have tw : T.twist.app (SymPlGH.tensorPow C V0 m ⊗ P.Wm) =
        (-1 : ℂ) • 𝟙 (SymPlGH.tensorPow C V0 m ⊗ P.Wm) := by
      have h1 := twist_tensor_of_gradeOne D T hpow.1 P.Wm
      have h2 : T.twist.app (SymPlGH.tensorPow C V0 m) = 𝟙 _ := hpow.2
      have h3 := P.twist_minus sq
      erw [h1, h2, h3, id_tensorHom, MonoidalLinear.whiskerLeft_smul,
        MonoidalCategory.whiskerLeft_id]
      rfl
    have natural : g' ≫ T.twist.app (SymPlGH.tensorPow C V0 m ⊗ P.Wm) = T.twist.app Y.obj ≫ g :=
      T.twist.naturality g
    have hY2 : T.twist.app Y.obj = 𝟙 Y.obj := Y.property.2
    rw [hY2, tw] at natural
    have e : (-1 : ℂ) • g' = g' := by
      have h := natural
      rw [Linear.comp_smul] at h
      erw [Category.comp_id, Category.id_comp] at h
      exact h
    have two : (2 : ℂ) • g' = 0 := by
      rw [two_smul]
      nth_rewrite 2 [← e]
      rw [neg_one_smul, add_neg_cancel]
    exact (smul_eq_zero.mp two).resolve_left two_ne_zero

end SymPlGH.Tensor.Symmetry
