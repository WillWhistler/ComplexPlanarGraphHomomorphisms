module

public import SymPlGH.Evaluation.Odd.Structure.ShoreSideSquares
public import SymPlGH.Evaluation.Odd.Structure.OuterCornerAction
public import SymPlGH.Evaluation.Odd.Structure.OuterChartCurry
public import SymPlGH.Evaluation.Odd.Fine.SHostAssembly
public import SymPlGH.Evaluation.Odd.Chains.HostRL
public import SymPlGH.Evaluation.Odd.Chains.BimHostIso
public import SymPlGH.Evaluation.Odd.Chains.ChainLeftHost
public import SymPlGH.Evaluation.Odd.Chains.CornerRightMorita
public import SymPlGH.Evaluation.Odd.Chains.CornerPositions
public import SymPlGH.Evaluation.Odd.Structure.CornerActRestrict
public import SymPlGH.Evaluation.Odd.Structure.CornerCarrierCentral
public import SymPlGH.Evaluation.Odd.Fine.SHostHostKeep
public import SymPlGH.Evaluation.Odd.Fine.CornerCutSquare
public import SymPlGH.Evaluation.Odd.Fine.CornerRightSquare
public import SymPlGH.Evaluation.Odd.Fine.SHostCornerKeep
public import SymPlGH.Evaluation.Odd.Fine.ShoreHostSeedCurry
public import SymPlGH.Evaluation.Odd.Fine.WireImprimitivity
public import SymPlGH.Evaluation.Odd.Fine.ShoreHostOpen

@[expose] public section

attribute [local simp] Function.swap

/-!
# The left square of the compressed action and the projection onto `A`, over a side (Lemma 15.16)

The host passage maps `D ⊗ A` onto `A ⊗ D` by the opened `R_L`: `A` sits in `E_p` as the left action of the
opened fine algebra, `G_L(e_λ ⊗ η) = a^(1/2) P_λ`, so `χ` intertwines the left `A`-action twisted by the opened `R_L`
with the plain one. On `A`, `χ` restricted to `pWp` is `F(U c U^*)`, which satisfies the right `A`-square with the
twist `F(R_L)`; `pWp` is an invertible `A`-bimodule, so `pWp ⊗_A -` is faithful, and the uniqueness of `b` on
`D ⊗ pWp ⊗ A` gives `b = F(R_L)` on `A`; and `M ⊗_N -` is `p(W ⊗_N -)` (Lemma 15.16).

`ShoreSide.Corner σ` collects the corner data of a side: the fine classes with the scaled class indicator
`J : D → N` (an isometry with `J J^* = B^*` at the copied point, multiplicative and unital up to the class scale),
the chart on the unit of `A` (`unit_slice`), an isometry `U_m` whose range is kept by the wire with the own code
reading its point as `U_m U_m^*` (so `Y = U_m^* W U_m` is a carrier, `Carrier.restrict`), the right action `act'` of
`D` on `Y` (Lemma 15.16), the corner passage `c~` with its right square, and the curries `t = G^* (U_m ⊗ w̄) ρ⁻¹` of
the corner against the seed, read by the chart and kept by the S-host. Over a side with these data (namespace
`ShoreSide.Corner`), with `p` the position of the own code at a slot of its sort:

* `shoreGam_eq`: the compressed left action `Γ(n ⊗ m) = p n m` of `N` on `M = pW` factors through the corner
  `i_A = k ≫ F(J)` of `calA = F(D)` (`OuterOpening.gam_corner`, Lemma 15.16);
* `cornerCurry_host`: the S-host carries the curry `j_A` of the corner action past the probe by the corner `R_E` of
  the opened `R^*` (`ShoreHost.host_RL` with `hostMap_curry`);
* the corner `pWp = κ F(U_m) ι^*` of the cut wire (`cornerιp_iso`, `cornerιp_range`), the restriction `r_S` of the
  right action of `N` to it (`cornerRS_restrict`), the corner passage `c_p = (k ⊗ κ) F(c~) (κ ⊗ k)^*` keeping the
  curries of the corner (`cornerCurry_keep`) with its right square (`cornerCS_square`), and the corner algebra
  `p calA` inside `N` (`shoreIA_mul`, `shoreIA_unit`);
* `hΓ_holds`: **the left square of the compressed action with the twist `b`** (Step 6);
* `shore_morita`, `shore_piOf_eq`, `shore_hcpi`: the Morita identity on `M`, the projection onto `A` as a multiple of
  `j_A^* j_A`, and **the field `hcpi` of the shore packages** (Steps 5–6).

The monoidal lemmas of the cut (`wireCorner_iso`, `cut_rInner`, `morita_cut`, `piOf_of_morita`, …) hold in any
monoidal dagger category.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains.EndAlgebra.FrobeniusProbe

open CategoryTheory MonoidalCategory

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-- The curry of a scaled action is the scaled curry. -/
theorem curryOf_smul {A : EndAlgebra d} {Aobj : C} (c : ℂ) (lam : Aobj ⊗ A.M ⟶ A.M) :
    curryOf (A := A) (c • lam) = c • curryOf (A := A) lam := by
  unfold curryOf
  rw [MonoidalLinear.smul_whiskerRight, Linear.comp_smul, Linear.comp_smul, Linear.comp_smul]

/-- A host square `(j ⊗ 1) c = R (1 ⊗ j)` holds for every multiple of `j`. -/
theorem hostSquare_smul {X Y E : C} (j : X ⟶ Y) (c : Y ⊗ E ⟶ E ⊗ Y) (R : X ⊗ E ⟶ E ⊗ X) (s : ℂ)
    (h : (j ▷ E) ≫ c = R ≫ (E ◁ j)) : ((s • j) ▷ E) ≫ c = R ≫ (E ◁ (s • j)) := by
  rw [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, h]

end SymPlGH.Evaluation.Odd.Chains.EndAlgebra.FrobeniusProbe

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-- **A corner of a wire through an inclusion is an isometry**: for an isometry `κ ≫ c_I` whose range
lies in the range `e` of an isometry `ι`, `κ c_I ι^*` is an isometry. -/
theorem wireCorner_iso {X Y Z W : C} (κ : X ⟶ Y) (cI : Y ⟶ Z) (ι : W ⟶ Z) (e : Z ⟶ Z)
    (hθ : (κ ≫ cI) ≫ d.adjoint (κ ≫ cI) = 𝟙 X) (hr : d.adjoint ι ≫ ι = e) (hs : κ ≫ cI ≫ e = κ ≫ cI) :
    (κ ≫ cI ≫ d.adjoint ι) ≫ d.adjoint (κ ≫ cI ≫ d.adjoint ι) = 𝟙 X := by
  rw [d.adjoint_comp, d.adjoint_comp, d.adjoint_adjoint]
  rw [d.adjoint_comp] at hθ
  simp only [Category.assoc] at hθ ⊢
  rw [reassoc_of% hr, reassoc_of% hs, hθ]

/-- A corner `κ c_I ι^*` whose image `κ c_I` is fixed by the right action of `p` is fixed by it. -/
theorem wireCorner_suppR (p : 𝟙_ C ⟶ 𝟙_ C) {X Y Z W : C} (κ : X ⟶ Y) (cI : Y ⟶ Z) (ι : W ⟶ Z)
    (hs : κ ≫ cI ≫ unitRight p Z = κ ≫ cI) :
    (κ ≫ cI ≫ d.adjoint ι) ≫ unitRight p W = κ ≫ cI ≫ d.adjoint ι := by
  simp only [Category.assoc]
  rw [← unitRight_natural p (d.adjoint ι), reassoc_of% hs]

/-- **The range of a corner of a wire**: if the range of `κ c_I` is `l(p) r(p)` and `ι` is an isometry
onto a range fixed by `l(p)`, the range of `κ c_I ι^*` is `r(p)`. -/
theorem wireCorner_range (p : 𝟙_ C ⟶ 𝟙_ C) {X Y Z W : C} (κ : X ⟶ Y) (cI : Y ⟶ Z) (ι : W ⟶ Z)
    (hθr : d.adjoint (κ ≫ cI) ≫ (κ ≫ cI) = unitLeft p Z ≫ unitRight p Z) (hιs : ι ≫ unitLeft p Z = ι)
    (hιiso : ι ≫ d.adjoint ι = 𝟙 W) :
    d.adjoint (κ ≫ cI ≫ d.adjoint ι) ≫ (κ ≫ cI ≫ d.adjoint ι) = unitRight p W := by
  have e : d.adjoint (κ ≫ cI ≫ d.adjoint ι) = ι ≫ d.adjoint (κ ≫ cI) := by
    rw [← Category.assoc κ cI, d.adjoint_comp, d.adjoint_adjoint]
  rw [e]
  simp only [Category.assoc]
  rw [reassoc_of% hθr, reassoc_of% hιs, unitRight_natural, reassoc_of% hιiso]

/-- A right square of a passage with an action holds for every multiple of the action. -/
theorem rightSquare_smul {D Mp E : C} (rS : Mp ⊗ E ⟶ Mp) (cS : D ⊗ Mp ⟶ Mp ⊗ D) (bD : D ⊗ E ⟶ E ⊗ D) (s : ℂ)
    (h : (D ◁ rS) ≫ cS = (α_ D Mp E).inv ≫ (cS ▷ E) ≫ (α_ Mp D E).hom ≫ (Mp ◁ bD) ≫
      (α_ Mp E D).inv ≫ (rS ▷ D)) :
    (D ◁ (s • rS)) ≫ cS = (α_ D Mp E).inv ≫ (cS ▷ E) ≫ (α_ Mp D E).hom ≫ (Mp ◁ bD) ≫
      (α_ Mp E D).inv ≫ ((s • rS) ▷ D) := by
  rw [MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, h, Linear.comp_smul,
    Linear.comp_smul, Linear.comp_smul, Linear.comp_smul, Linear.comp_smul]

namespace ShoreHost

variable {A : EndAlgebra d} (H : ShoreHost A)

/-- The adjoint of the corner of `g^*` is `(k ⊗ k) g (k ⊗ k)^*`. -/
theorem adjoint_cornerR_adjoint (g : H.cA.obj ⊗ H.cA.obj ⟶ H.cA.obj ⊗ H.cA.obj) :
    d.adjoint (H.cornerR (d.adjoint g)) = (H.k ⊗ₘ H.k) ≫ g ≫ (d.adjoint H.k ⊗ₘ d.adjoint H.k) := by
  rw [H.adjoint_cornerR, d.adjoint_adjoint]
  unfold cornerR
  simp only [MonoidalCategory.tensorHom_def, Category.assoc]

end ShoreHost

end SymPlGH.Evaluation.Odd.Chains

namespace SymPlGH.Evaluation.Odd

open CategoryTheory MonoidalCategory Matrix MulOpposite SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.TwoSorted
open scoped Kronecker

section Monoidal

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] (p : 𝟙_ C ⟶ 𝟙_ C)

/-- Naturality of the left unit cut by `p`, in the form with a trailing composite. -/
theorem unitLeft_natural_assoc' {X Y Z : C} (f : X ⟶ Y) (h : Y ⟶ Z) :
    unitLeft p X ≫ f ≫ h = f ≫ unitLeft p Y ≫ h := by
  rw [← Category.assoc, unitLeft_natural, Category.assoc]

/-- Naturality of the right unit cut by `p`, in the form with a trailing composite. -/
theorem unitRight_natural_assoc' {X Y Z : C} (f : X ⟶ Y) (h : Y ⟶ Z) :
    unitRight p X ≫ f ≫ h = f ≫ unitRight p Y ≫ h := by
  rw [← Category.assoc, unitRight_natural, Category.assoc]

/-- **The right inner product of a cut, read through the inclusions**: for an isometry `ι : M → W` onto the
left action of `p` and an evaluation of `M` read through `ῑ ⊗ ι`, the curry of `ι r_W^* (ι^* ⊗ 1)` against it
is the curry of `r_W^*` against the evaluation of `W`, after `ῑ ⊗ ι`. -/
theorem cut_rInner {M Md W Wd N : C} (ι : M ⟶ W) (ιa : W ⟶ M) (hιi : ι ≫ ιa = 𝟙 M)
    (hιr : ιa ≫ ι = unitLeft p W) (ῑ : Md ⟶ Wd) (evW : Wd ⊗ W ⟶ 𝟙_ C) (rWa : W ⟶ W ⊗ N) :
    (Md ◁ (ι ≫ rWa ≫ (ιa ▷ N))) ≫ (α_ Md M N).inv ≫ (((ῑ ⊗ₘ ι) ≫ evW) ▷ N) ≫ (λ_ N).hom =
      (ῑ ⊗ₘ ι) ≫ (Wd ◁ rWa) ≫ (α_ Wd W N).inv ≫ (evW ▷ N) ≫ (λ_ N).hom := by
  have hι : ι ≫ unitLeft p W = ι := by rw [← hιr, ← Category.assoc, hιi, Category.id_comp]
  have h1 : (ι ≫ rWa ≫ (ιa ▷ N)) ≫ (ι ▷ N) = ι ≫ rWa := by
    rw [Category.assoc, Category.assoc, ← MonoidalCategory.comp_whiskerRight, hιr,
      ← MoritaWire.unitLeft_tensor, ← unitLeft_natural, ← Category.assoc, hι]
  have hA : (α_ Md M N).inv ≫ ((ῑ ⊗ₘ ι) ▷ N) = (ῑ ⊗ₘ (ι ▷ N)) ≫ (α_ Wd W N).inv := by
    have h := MonoidalCategory.associator_inv_naturality ῑ ι (𝟙 N)
    simp only [MonoidalCategory.tensorHom_id] at h
    exact h.symm
  have hB : (Md ◁ (ι ≫ rWa ≫ (ιa ▷ N))) ≫ (ῑ ⊗ₘ (ι ▷ N)) = (ῑ ⊗ₘ ι) ≫ (Wd ◁ rWa) := by
    calc (Md ◁ (ι ≫ rWa ≫ (ιa ▷ N))) ≫ (ῑ ⊗ₘ (ι ▷ N)) = ῑ ⊗ₘ ((ι ≫ rWa ≫ (ιa ▷ N)) ≫ (ι ▷ N)) := by
          rw [← MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp]
      _ = ῑ ⊗ₘ (ι ≫ rWa) := by rw [h1]
      _ = (ῑ ⊗ₘ ι) ≫ (Wd ◁ rWa) := by
          rw [← MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id]
  simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]
  rw [reassoc_of% hA, reassoc_of% hB]

/-- **The bent right inner product of a cut, read through the inclusions.** -/
theorem cut_theta {M Md W Wd N : C} (ι : M ⟶ W) (ιa : W ⟶ M) (ῑ : Md ⟶ Wd) (X : Wd ⊗ W ⟶ N)
    (rW : W ⊗ N ⟶ W) :
    (α_ M Md M).hom ≫ (M ◁ ((ῑ ⊗ₘ ι) ≫ X)) ≫ (ι ▷ N) ≫ rW ≫ ιa =
      ((ι ⊗ₘ ῑ) ⊗ₘ ι) ≫ (α_ W Wd W).hom ≫ (W ◁ X) ≫ rW ≫ ιa := by
  have h1 : (M ◁ ((ῑ ⊗ₘ ι) ≫ X)) ≫ (ι ▷ N) = (ι ⊗ₘ (ῑ ⊗ₘ ι)) ≫ (W ◁ X) := by
    rw [MonoidalCategory.whisker_exchange, MonoidalCategory.whiskerLeft_comp, ← Category.assoc,
      ← MonoidalCategory.tensorHom_def]
  rw [reassoc_of% h1, ← MonoidalCategory.associator_naturality_assoc]

/-- **The left action of a corner, read through the inclusions**: for `k^* k = l(p)` and `ι^* ι = l(p)`,
`((g k^*) ⊗ 1)(k ⊗ 1)(1 ⊗ ι) λ ι^* = (1 ⊗ ι)(g ⊗ 1) λ ι^*`. -/
theorem cut_cornerAct {M W A Ea Xo : C} (ι : M ⟶ W) (ιa : W ⟶ M) (hιi : ι ≫ ιa = 𝟙 M)
    (hιr : ιa ≫ ι = unitLeft p W) (k : Ea ⟶ A) (ka : A ⟶ Ea) (hk : ka ≫ k = unitLeft p A) (g : Xo ⟶ A)
    (lam : A ⊗ W ⟶ W) :
    ((g ≫ ka) ▷ M) ≫ (k ▷ M) ≫ (A ◁ ι) ≫ lam ≫ ιa = (Xo ◁ ι) ≫ (g ▷ W) ≫ lam ≫ ιa := by
  have hιa : unitLeft p W ≫ ιa = ιa := by rw [← hιr, Category.assoc, hιi, Category.comp_id]
  rw [← MonoidalCategory.comp_whiskerRight_assoc, Category.assoc, hk, MonoidalCategory.comp_whiskerRight_assoc,
    ← MonoidalCategory.whisker_exchange_assoc, ← MoritaWire.unitLeft_tensor, unitLeft_natural_assoc' p, hιa,
    ← MonoidalCategory.whisker_exchange_assoc]

/-- `((1 ⊗ ι)(((ι ⊗ ῑ) h) ⊗ 1) = ((ι ⊗ ῑ) ⊗ ι)(h ⊗ 1)`. -/
theorem whisker_tensor_cut {M Md W Wd A : C} (ι : M ⟶ W) (ῑ : Md ⟶ Wd) (h : W ⊗ Wd ⟶ A) :
    ((M ⊗ Md) ◁ ι) ≫ (((ι ⊗ₘ ῑ) ≫ h) ▷ W) = ((ι ⊗ₘ ῑ) ⊗ₘ ι) ≫ (h ▷ W) := by
  rw [MonoidalCategory.comp_whiskerRight, ← Category.assoc, MonoidalCategory.whisker_exchange,
    ← MonoidalCategory.tensorHom_def]

/-- **The curry of a composite action**: the curry of `(J ▷ W) ≫ λ` against a coevaluation is `J` followed by
the curry of `λ`. -/
theorem curry_whiskerRight {A N W Wd : C} (J : A ⟶ N) (lam : N ⊗ W ⟶ W) (coev : 𝟙_ C ⟶ W ⊗ Wd) :
    (ρ_ A).inv ≫ (A ◁ coev) ≫ (α_ A W Wd).inv ≫ (((J ▷ W) ≫ lam) ▷ Wd) =
      J ≫ (ρ_ N).inv ≫ (N ◁ coev) ≫ (α_ N W Wd).inv ≫ (lam ▷ Wd) := by
  rw [MonoidalCategory.rightUnitor_inv_naturality_assoc, ← MonoidalCategory.whisker_exchange_assoc,
    MonoidalCategory.associator_inv_naturality_left_assoc, ← MonoidalCategory.comp_whiskerRight]

/-- **A map out of the corner `p W ⊗ (p W)ᵛ` lands in the corner `pNp`**, on which `J^* J` acts as the identity
when `J^* J l(p) = l(p) r(p)`. -/
theorem corner_lands {W Wd N A M Md : C} (ι : M ⟶ W) (hι : ι ≫ unitLeft p W = ι) (ῑ : Md ⟶ Wd)
    (hῑ : ῑ ≫ unitRight p Wd = ῑ) (h : W ⊗ Wd ⟶ N) (ja : N ⟶ A) (j : A ⟶ N)
    (hJ : ja ≫ j ≫ unitLeft p N = unitLeft p N ≫ unitRight p N) (hp2 : p ≫ p = p) :
    (ι ⊗ₘ ῑ) ≫ h ≫ ja ≫ j = (ι ⊗ₘ ῑ) ≫ h := by
  have hrr : unitRight p N ≫ unitRight p N = unitRight p N := by
    unfold unitRight
    simp only [Category.assoc, Iso.hom_inv_id_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, hp2]
  have hcut : (ι ⊗ₘ ῑ) = (ι ⊗ₘ ῑ) ≫ unitLeft p (W ⊗ Wd) ≫ unitRight p (W ⊗ Wd) := by
    rw [MoritaWire.unitLeft_tensor, MoritaWire.unitRight_tensor, ← MonoidalCategory.tensorHom_def,
      MonoidalCategory.tensorHom_comp_tensorHom, hι, hῑ]
  have e : unitLeft p N ≫ unitRight p N ≫ ja ≫ j = unitLeft p N ≫ unitRight p N := by
    rw [unitRight_natural p (ja ≫ j), ← Category.assoc, unitLeft_natural p (ja ≫ j), Category.assoc,
      Category.assoc, reassoc_of% hJ, hrr]
  calc (ι ⊗ₘ ῑ) ≫ h ≫ ja ≫ j = ((ι ⊗ₘ ῑ) ≫ unitLeft p (W ⊗ Wd) ≫ unitRight p (W ⊗ Wd)) ≫ h ≫ ja ≫ j := by
        rw [← hcut]
    _ = (ι ⊗ₘ ῑ) ≫ h ≫ (unitLeft p N ≫ unitRight p N ≫ ja ≫ j) := by
        simp only [Category.assoc]
        rw [unitRight_natural_assoc' p, unitLeft_natural_assoc' p]
    _ = (ι ⊗ₘ ῑ) ≫ h ≫ (unitLeft p N ≫ unitRight p N) := by rw [e]
    _ = ((ι ⊗ₘ ῑ) ≫ unitLeft p (W ⊗ Wd) ≫ unitRight p (W ⊗ Wd)) ≫ h := by
        simp only [Category.assoc]
        rw [unitRight_natural, unitLeft_natural_assoc' p]
    _ = (ι ⊗ₘ ῑ) ≫ h := by rw [← hcut]

end Monoidal

section Dagger

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-- **A passage carrying a map past a probe by a unitary commutes with the multiples of its range
projection**: if `(j ⊗ 1) c = R (1 ⊗ j)` with `R^* R = 1`, then `c` commutes with `s j^* j`. -/
theorem commutes_of_hostSquare {X E D : C} (j : X ⟶ E) (c : Passage d E D) (R : X ⊗ D ⟶ D ⊗ X)
    (hR : d.adjoint R ≫ R = 𝟙 _) (hsq : (j ▷ D) ≫ c.map = R ≫ (D ◁ j)) (s : ℂ) :
    ((s • (d.adjoint j ≫ j)) ▷ D) ≫ c.map = c.map ≫ (D ◁ (s • (d.adjoint j ≫ j))) := by
  have hadj : d.adjoint c.map ≫ (d.adjoint j ▷ D) = (D ◁ d.adjoint j) ≫ d.adjoint R := by
    have h := congrArg d.adjoint hsq
    simpa only [d.adjoint_comp, d.adjoint_whiskerRight, d.adjoint_whiskerLeft] using h
  have h2 : (d.adjoint j ▷ D) = c.map ≫ (D ◁ d.adjoint j) ≫ d.adjoint R := by
    rw [← hadj, ← Category.assoc, c.unitary_left, Category.id_comp]
  rw [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul]
  congr 1
  rw [MonoidalCategory.comp_whiskerRight, Category.assoc, hsq, h2]
  simp only [Category.assoc]
  rw [reassoc_of% hR, MonoidalCategory.whiskerLeft_comp]

/-- The curry against a unit `c • coev` is `c` times the curry against `coev`. -/
theorem curryOf_unit_smul {A : EndAlgebra d} (c : ℂ) (coev : 𝟙_ C ⟶ A.M ⊗ A.Md) (hunit : A.unit = c • coev)
    {X : C} (lam : X ⊗ A.M ⟶ A.M) :
    EndAlgebra.FrobeniusProbe.curryOf (A := A) lam =
      c • ((ρ_ X).inv ≫ (X ◁ coev) ≫ (α_ X A.M A.Md).inv ≫ (lam ▷ A.Md)) := by
  unfold EndAlgebra.FrobeniusProbe.curryOf
  rw [hunit, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul]

/-- **The right inner product of a cut endomorphism algebra** (Lemma 15.16): for `M = pW` with the cut
right action `r = (ι ⊗ 1) r_W ι^*` and the evaluation `c⁻¹ (ῑ ⊗ ι) ev_W`, `j^* = c⁻¹ (ῑ ⊗ ι) ⟨·, ·⟩_W`. -/
theorem jcurry_cut (p : 𝟙_ C ⟶ 𝟙_ C) (A : EndAlgebra d) {N : FrobeniusAlgebra d} (r : A.M ⊗ N.obj ⟶ A.M)
    {W Wd : C} (ι : A.M ⟶ W) (hιi : ι ≫ d.adjoint ι = 𝟙 A.M) (hιr : d.adjoint ι ≫ ι = unitLeft p W)
    (ῑ : A.Md ⟶ Wd) (evW : Wd ⊗ W ⟶ 𝟙_ C) (rW : W ⊗ N.obj ⟶ W) (c : ℂ)
    (hev : A.ev = c⁻¹ • ((ῑ ⊗ₘ ι) ≫ evW)) (hr : r = (ι ▷ N.obj) ≫ rW ≫ d.adjoint ι) :
    d.adjoint (EndAlgebra.jcurry A r) = c⁻¹ • ((ῑ ⊗ₘ ι) ≫ (Wd ◁ d.adjoint rW) ≫ (α_ Wd W N.obj).inv ≫
      (evW ▷ N.obj) ≫ (λ_ N.obj).hom) := by
  rw [EndAlgebra.adjoint_jcurry]
  have har : d.adjoint r = ι ≫ d.adjoint rW ≫ (d.adjoint ι ▷ N.obj) := by
    rw [hr, d.adjoint_comp, d.adjoint_comp, d.adjoint_adjoint, d.adjoint_whiskerRight, Category.assoc]
  rw [har, hev, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul, Linear.comp_smul]
  congr 1
  exact cut_rInner p ι (d.adjoint ι) hιi hιr ῑ evW (d.adjoint rW)

/-- **The curry of a corner action of a cut** (Lemma 15.16): for `E = M Mᵛ` with unit `c coev_M` and the
corner action `(k ⊗ ι)((J ⊗ 1) λ_W) ι^*`, `j_A (ι ⊗ ῑ) = c k J C_λ` with `C_λ` the curry of `λ_W` on `W`. -/
theorem jA_cut (p : 𝟙_ C ⟶ 𝟙_ C) (A : EndAlgebra d) {N W Wd Dc Ea : C} (c : ℂ)
    (coevM : 𝟙_ C ⟶ A.M ⊗ A.Md) (hunit : A.unit = c • coevM) (coevW : 𝟙_ C ⟶ W ⊗ Wd) (ι : A.M ⟶ W)
    (ιa : W ⟶ A.M) (hιr : ιa ≫ ι = unitLeft p W) (ῑ : A.Md ⟶ Wd)
    (hcoev : coevM ≫ (ι ⊗ₘ ῑ) = coevW ≫ (unitLeft p W ▷ Wd)) (k : Ea ⟶ Dc) (hk : k ≫ unitLeft p Dc = k)
    (hpD : UnitCommutes p Dc) (J : Dc ⟶ N) (lamW : N ⊗ W ⟶ W) :
    EndAlgebra.FrobeniusProbe.curryOf (A := A) ((k ▷ A.M) ≫ (Dc ◁ ι) ≫ ((J ▷ W) ≫ lamW) ≫ ιa) ≫ (ι ⊗ₘ ῑ) =
      c • (k ≫ J ≫ (ρ_ N).inv ≫ (N ◁ coevW) ≫ (α_ N W Wd).inv ≫ (lamW ▷ Wd)) := by
  rw [curryOf_unit_smul c coevM hunit, Linear.smul_comp]
  congr 1
  have h := curry_corner_tensor p k hk hpD ι ιa hιr ῑ coevM coevW hcoev ((J ▷ W) ≫ lamW)
  rw [curry_whiskerRight] at h
  simp only [Category.assoc] at h ⊢
  exact h

/-- **The Morita identity on a cut wire** (Lemma 15.16): `x ⟨ξ, m⟩_N = |c|⁻² _A⟨x, ξ⟩ m` on `M = pW`,
from the imprimitivity identity on `W` (`himp`), the corner range `J^* J l(p) = l(p) r(p)` and the curry of
the corner action (`hjA`). -/
theorem morita_cut (p : 𝟙_ C ⟶ 𝟙_ C) (hp2 : p ≫ p = p) (A : EndAlgebra d) {N : FrobeniusAlgebra d}
    (r : A.M ⊗ N.obj ⟶ A.M) {W Wd Dc Ea : C} (ι : A.M ⟶ W) (hιi : ι ≫ d.adjoint ι = 𝟙 A.M)
    (hιr : d.adjoint ι ≫ ι = unitLeft p W) (ῑ : A.Md ⟶ Wd) (hῑi : ῑ ≫ d.adjoint ῑ = 𝟙 A.Md)
    (hῑ : ῑ ≫ unitRight p Wd = ῑ) (hadjT : d.adjoint (d.adjoint ι ⊗ₘ d.adjoint ῑ) = ι ⊗ₘ ῑ)
    (c : ℂ) (hc : c ≠ 0) (rW : W ⊗ N.obj ⟶ W) (hr : r = (ι ▷ N.obj) ≫ rW ≫ d.adjoint ι)
    (X : Wd ⊗ W ⟶ N.obj) (hjr : d.adjoint (EndAlgebra.jcurry A r) = c⁻¹ • ((ῑ ⊗ₘ ι) ≫ X))
    (lamW : N.obj ⊗ W ⟶ W) (Cl : N.obj ⟶ W ⊗ Wd)
    (himp : (α_ W Wd W).hom ≫ (W ◁ X) ≫ rW = (d.adjoint Cl ▷ W) ≫ lamW)
    (k : Ea ⟶ Dc) (hk : d.adjoint k ≫ k = unitLeft p Dc) (J : Dc ⟶ N.obj)
    (hJ : d.adjoint J ≫ J ≫ unitLeft p N.obj = unitLeft p N.obj ≫ unitRight p N.obj)
    (jA : Ea ⟶ A.M ⊗ A.Md) (hjA : jA ≫ (ι ⊗ₘ ῑ) = c • (k ≫ J ≫ Cl)) :
    (α_ A.M A.Md A.M).hom ≫ (A.M ◁ d.adjoint (EndAlgebra.jcurry A r)) ≫ r =
      (c * star c)⁻¹ • ((d.adjoint jA ▷ A.M) ≫ (k ▷ A.M) ≫ (Dc ◁ ι) ≫ ((J ▷ W) ≫ lamW) ≫ d.adjoint ι) := by
  have hι : ι ≫ unitLeft p W = ι := by rw [← hιr, ← Category.assoc, hιi, Category.id_comp]
  have hT : (ι ⊗ₘ ῑ) ≫ (d.adjoint ι ⊗ₘ d.adjoint ῑ) = 𝟙 _ := by
    rw [MonoidalCategory.tensorHom_comp_tensorHom, hιi, hῑi, MonoidalCategory.tensorHom_id,
      MonoidalCategory.id_whiskerRight]
  have hjA' : jA = c • (k ≫ J ≫ Cl ≫ (d.adjoint ι ⊗ₘ d.adjoint ῑ)) := by
    calc jA = (jA ≫ (ι ⊗ₘ ῑ)) ≫ (d.adjoint ι ⊗ₘ d.adjoint ῑ) := by rw [Category.assoc, hT, Category.comp_id]
      _ = _ := by rw [hjA, Linear.smul_comp]; simp only [Category.assoc]
  have hadjA : d.adjoint jA = star c • ((ι ⊗ₘ ῑ) ≫ d.adjoint Cl ≫ d.adjoint J ≫ d.adjoint k) := by
    rw [hjA', LinearMap.map_smulₛₗ, d.adjoint_comp, d.adjoint_comp, d.adjoint_comp, hadjT]
    simp only [Category.assoc, starRingEnd_apply]
  have hsc : (c * star c)⁻¹ * star c = c⁻¹ := by
    have hc' : star c ≠ 0 := star_ne_zero.mpr hc
    field_simp
  have hX : ((ι ⊗ₘ ῑ) ⊗ₘ ι) ≫ ((d.adjoint Cl ≫ d.adjoint J ≫ J) ▷ W) =
      ((ι ⊗ₘ ῑ) ⊗ₘ ι) ≫ (d.adjoint Cl ▷ W) := by
    rw [← MonoidalCategory.tensorHom_id, ← MonoidalCategory.tensorHom_id, MonoidalCategory.tensorHom_comp_tensorHom,
      MonoidalCategory.tensorHom_comp_tensorHom, corner_lands p ι hι ῑ hῑ (d.adjoint Cl) (d.adjoint J) J hJ hp2]
  rw [hjr, hr, hadjA, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul,
    MonoidalLinear.smul_whiskerRight, Linear.smul_comp, smul_smul, hsc]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
  rw [cut_theta ι (d.adjoint ι) ῑ X rW, reassoc_of% himp,
    show (ι ⊗ₘ ῑ) ≫ d.adjoint Cl ≫ d.adjoint J ≫ d.adjoint k =
      ((ι ⊗ₘ ῑ) ≫ d.adjoint Cl ≫ d.adjoint J) ≫ d.adjoint k by simp only [Category.assoc],
    cut_cornerAct p ι (d.adjoint ι) hιi hιr k (d.adjoint k) hk,
    reassoc_of% (whisker_tensor_cut ι ῑ (d.adjoint Cl ≫ d.adjoint J))]
  simp only [Category.assoc]
  rw [← MonoidalCategory.comp_whiskerRight_assoc]
  simp only [Category.assoc]
  rw [reassoc_of% hX]

/-- **The projection of the right-action data through the Morita identity**: if `Θ = κ (j^* ⊗ 1) λ_E`, then
`π = c_R κ j^* curry(λ_E)`. -/
theorem piOf_of_morita (A : EndAlgebra d) {N : FrobeniusAlgebra d} (r : A.M ⊗ N.obj ⟶ A.M) (cR κ : ℂ) {X : C}
    (adjA : A.M ⊗ A.Md ⟶ X) (lamE : X ⊗ A.M ⟶ A.M)
    (hmor : (α_ A.M A.Md A.M).hom ≫ (A.M ◁ d.adjoint (EndAlgebra.jcurry A r)) ≫ r =
      κ • ((adjA ▷ A.M) ≫ lamE)) :
    EndAlgebra.piOf A r (EndAlgebra.phiOf A r cR) =
      (cR * κ) • (adjA ≫ EndAlgebra.FrobeniusProbe.curryOf (A := A) lamE) := by
  unfold EndAlgebra.piOf EndAlgebra.phiOf EndAlgebra.FrobeniusProbe.curryOf
  rw [MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, hmor, smul_smul,
    MonoidalLinear.smul_whiskerRight, Linear.comp_smul, Linear.comp_smul, Linear.comp_smul]
  congr 1
  exact curry_whiskerRight adjA lamE A.unit

end Dagger

/-- The adjoint of the tensor product of two adjoints of bimodule maps. -/
theorem bim_adj_tensor_adj {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
    {X Y X' Y' : BimCat F} (f : X ⟶ Y) (g : X' ⟶ Y') :
    BimCat.adj (BimCat.adj f ⊗ₘ BimCat.adj g) = f ⊗ₘ g := by
  rw [Chains.BimCat.adj_tensorHom_bim, Chains.BimCat.adj_adj_bim, Chains.BimCat.adj_adj_bim]

variable {σ' : Type} [Fintype σ'] [DecidableEq σ'] {F : CodeFamily σ'} {e : Bool → σ'} {pt : ∀ b, F.X (e b)}
  {q : ℕ}

/-- The class scale `h^(-1/2)` of a side. -/
abbrev ShoreSide.classScale (σ : ShoreSide F e pt q) : ℂ := hadamardClassScale (Fin (Fintype.card (Fin q) / σ.S.card))

/-- The curries `t = G^* (U ⊗ w̄) ρ⁻¹` of a corner `U` against the seed. -/
abbrev ShoreSide.cornerTOf (σ : ShoreSide F e pt q) (um : Matrix (Fin q) σ.S ℂ) : Matrix (σ.S × Fin q) σ.S ℂ :=
  σ.gᴴ * ((um ⊗ₖ σ.w.map star) * (Carrier.rightUnitorMat σ.S)ᴴ)

/-- **The corner data of a shore** (Lemma 15.16): the fine classes `cls` with the scaled
class indicator `J : D → N`, the chart on the unit of `A`, the corner `U_m` of the wire, the right action `act'` of
`D` on the corner carrier `Y = U_m^* W U_m`, the corner passage `c~` of the S-host and the curries of the corner
against the seed. -/
structure ShoreSide.Corner (σ : ShoreSide F e pt q) where
  /-- The fine class of a coordinate. -/
  cls : Fin q → σ.S
  /-- `J = h^(-1/2) 1_cls : D → N` is natural, an isometry with `J J^* = B^*` at the copied point (Lemma 15.16),
  multiplicative and unital up to the class scale. -/
  j_hom : Carrier.Hom σ.D σ.N (classIndicator cls σ.classScale)
  j_iso : (classIndicator cls σ.classScale)ᴴ * classIndicator cls σ.classScale = 1
  j_block : classIndicator cls σ.classScale * (classIndicator cls σ.classScale)ᴴ =
    (passageBlock (σ.N.pass (e σ.s)) (pt σ.s) (pt σ.s))ᴴ
  j_copy : (coordinateCopy (C := Fin q))ᴴ * (classIndicator cls σ.classScale ⊗ₖ classIndicator cls σ.classScale) =
    σ.classScale • (classIndicator cls σ.classScale * (coordinateCopy (C := σ.S))ᴴ)
  j_ones : classIndicator cls σ.classScale * onesCol σ.S = σ.classScale • onesCol (Fin q)
  /-- The chart on `D ⊗ η`: `G (1 ⊗ η) = a^(1/2) (classAct ⊗ 1) α (1 ⊗ cup)` (Lemma 15.16). -/
  unit_slice : σ.g * ((1 : Matrix σ.S σ.S ℂ) ⊗ₖ onesCol (Fin q)) =
    chartUnitScale (Fin q) σ.S • ((classAct cls ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) *
      CodeFamily.Carrier.assocMat σ.S (Fin q) (Fin q) *
      ((1 : Matrix σ.S σ.S ℂ) ⊗ₖ (coordinateCopy (C := Fin q) * (Carrier.onesRow (Fin q))ᴴ)))
  /-- The corner `U_m` of the wire: an isometry whose range is kept by every block of the codes, the own code reading
  its point as `U_m U_m^*` and killing it by its other blocks there (Lemma 15.16). -/
  um : Matrix (Fin q) σ.S ℂ
  um_iso : umᴴ * um = 1
  um_keep : ∀ t a b, passageBlock (σ.W.pass t) a b * um = um * (umᴴ * passageBlock (σ.W.pass t) a b * um)
  W_pt : passageBlock (σ.W.pass (e σ.s)) (pt σ.s) (pt σ.s) = um * umᴴ
  W_off : ∀ b, b ≠ pt σ.s → passageBlock (σ.W.pass (e σ.s)) b (pt σ.s) * (um * umᴴ) = 0
  /-- The right action `act'` of `D` on the corner carrier (Lemma 15.16): the restriction of the right action of `N`
  through `U_m ⊗ J`, up to the class scale. -/
  act : Matrix σ.S (σ.S × σ.S) ℂ
  copy_source : (coordinateCopy (C := Fin q))ᴴ * (um ⊗ₖ classIndicator cls σ.classScale) =
    σ.classScale • (um * act)
  /-- The corner passage `c~` of the S-host with its right square (Lemma 15.16). -/
  cm : Matrix (σ.S × σ.S) (σ.S × σ.S) ℂ
  cm_square : cm * ((1 : Matrix σ.S σ.S ℂ) ⊗ₖ act) =
    (act ⊗ₖ (1 : Matrix σ.S σ.S ℂ)) * Carrier.assocMat σ.S σ.S σ.S * ((1 : Matrix σ.S σ.S ℂ) ⊗ₖ σ.r) *
      (Carrier.assocMat σ.S σ.S σ.S)ᴴ * (cm ⊗ₖ (1 : Matrix σ.S σ.S ℂ)) * Carrier.assocMat σ.S σ.S σ.S
  /-- The chart reads the curries `t` of the corner against the seed as `(U_m ⊗ w̄) ρ⁻¹`, and the S-host keeps them,
  acting as `c~` (Lemma 15.16). -/
  ct_chart : σ.g * σ.cornerTOf um = (um ⊗ₖ σ.w.map star) * (Carrier.rightUnitorMat σ.S)ᴴ
  ct_keep : Carrier.assocMat σ.S (Fin q) σ.S * ((1 : Matrix σ.S σ.S ℂ) ⊗ₖ σ.sm) *
      (Carrier.assocMat σ.S σ.S (Fin q))ᴴ * (σ.r ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) *
      Carrier.assocMat σ.S σ.S (Fin q) * ((1 : Matrix σ.S σ.S ℂ) ⊗ₖ σ.cornerTOf um) =
    (σ.cornerTOf um ⊗ₖ (1 : Matrix σ.S σ.S ℂ)) * cm

namespace ShoreSide

variable (σ : ShoreSide F e pt q)

/-- The Hadamard class scale of the shore is nonzero. -/
theorem classScale_ne : σ.classScale ≠ 0 :=
  hadamardClassScale_ne_zero' _

variable (O : OuterOpening F) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg) (i : Fin (O.n + 2))
  (pD : CPass O.res V σ.D) (pA : CPass O.res V σ.A) (pW : CPass O.res V σ.W)
  (pWv : CPass O.res V σ.Wv) (pN : CPass O.res V σ.N)

/-- The splitting `k : p calA → calA` of the corner of `calA = F(D)`. -/
abbrev calAι := BimCat.cutι (σ.pos O hV i) (σ.pos_central O hV i) (carrierData O.res σ.D hV hp pD).letter
  (σ.pos_idem O hV i) (σ.pos_star O hV i)

/-- The inclusion `ι : M = pW → W` of the cut wire. -/
abbrev wireι := BimCat.cutι (σ.pos O hV i) (σ.pos_central O hV i) (carrierData O.res σ.W hV hp pW).letter
  (σ.pos_idem O hV i) (σ.pos_star O hV i)

/-- The cut `p calA` of `calA = F(D)`. -/
abbrev calAE := BimCat.cutObj (σ.pos O hV i) (σ.pos_central O hV i) (carrierData O.res σ.D hV hp pD).letter
  (σ.pos_idem O hV i) (σ.pos_star O hV i)

/-- The range of the cut inclusion at a position is the left action of that position. -/
theorem cutι_range' (X : BimCat (cornerRefFrobenius hV)) :
    BimCat.adj (BimCat.cutι (σ.pos O hV i) (σ.pos_central O hV i) X (σ.pos_idem O hV i) (σ.pos_star O hV i)) ≫
        BimCat.cutι (σ.pos O hV i) (σ.pos_central O hV i) X (σ.pos_idem O hV i) (σ.pos_star O hV i) =
      unitLeft (σ.posUnit O hV i) X :=
  BimCat.cutι_range _ _ _ _ _

/-- The cut inclusion at a position is supported on that position. -/
theorem cutι_supp (X : BimCat (cornerRefFrobenius hV)) :
    BimCat.cutι (σ.pos O hV i) (σ.pos_central O hV i) X (σ.pos_idem O hV i) (σ.pos_star O hV i) ≫
        unitLeft (σ.posUnit O hV i) X =
      BimCat.cutι (σ.pos O hV i) (σ.pos_central O hV i) X (σ.pos_idem O hV i) (σ.pos_star O hV i) := by
  rw [← σ.cutι_range' O hV i X, ← Category.assoc, BimCat.cutι_iso, Category.id_comp]

/-- The wire inclusion at a position is supported on that position. -/
theorem wireι_supp :
    σ.wireι O hV hp i pW ≫ unitLeft (σ.posUnit O hV i) (carrierData O.res σ.W hV hp pW).letter =
      σ.wireι O hV hp i pW :=
  σ.cutι_supp O hV i _

/-- The cut `p Mᵛ → Mᵛ` of the dual of the cut wire by the left action of `p`. -/
abbrev cornerιd := BimCat.cutι (σ.pos O hV i) (σ.pos_central O hV i) (σ.shoreEnd O hV hp i pW).Md
  (σ.pos_idem O hV i) (σ.pos_star O hV i)

/-- **The corner `R_E` of the opened `R^*`** along the splitting of `p calA`. -/
abbrev cornerRL (hi : O.sort i = e σ.s) :=
  (σ.shoreHost O hV hp i pD pA pW pWv hi).cornerR
    (BimCat.adj (shostR σ.r_hom σ.laws (σ.hostPasses O hV hp pD pA)).map)

/-- **`R_E` is unitary.** -/
theorem cornerRL_unitary (hi : O.sort i = e σ.s) :
    σ.cornerRL O hV hp i pD pA pW pWv hi ≫ BimCat.adj (σ.cornerRL O hV hp i pD pA pW pWv hi) = 𝟙 _ ∧
      BimCat.adj (σ.cornerRL O hV hp i pD pA pW pWv hi) ≫ σ.cornerRL O hV hp i pD pA pW pWv hi = 𝟙 _ := by
  refine (σ.shoreHost O hV hp i pD pA pW pWv hi).cornerR_unitary _ ?_ ?_
  · show BimCat.adj (shostR σ.r_hom σ.laws (σ.hostPasses O hV hp pD pA)).map ≫
      BimCat.adj (BimCat.adj (shostR σ.r_hom σ.laws (σ.hostPasses O hV hp pD pA)).map) = 𝟙 _
    rw [BimCat.adj_adj_host]
    exact (shostR σ.r_hom σ.laws (σ.hostPasses O hV hp pD pA)).unitary_right
  · show BimCat.adj (BimCat.adj (shostR σ.r_hom σ.laws (σ.hostPasses O hV hp pD pA)).map) ≫
      BimCat.adj (shostR σ.r_hom σ.laws (σ.hostPasses O hV hp pD pA)).map = 𝟙 _
    rw [BimCat.adj_adj_host]
    exact (shostR σ.r_hom σ.laws (σ.hostPasses O hV hp pD pA)).unitary_left

/-- The twist `b_D = (k ⊗ k) F(R) (k ⊗ k)^*` on `p calA ⊗ p calA`. -/
abbrev cornerBD := (σ.calAι O hV hp i pD ⊗ₘ σ.calAι O hV hp i pD) ≫
  (shostR σ.r_hom σ.laws (σ.hostPasses O hV hp pD pA)).map ≫
  (BimCat.adj (σ.calAι O hV hp i pD) ⊗ₘ BimCat.adj (σ.calAι O hV hp i pD))

/-- The adjoint of the corner map from the right shore is the corner map `cornerBD`. -/
theorem cornerBD_eq (hi : O.sort i = e σ.s) :
    BimCat.adj (σ.cornerRL O hV hp i pD pA pW pWv hi) = σ.cornerBD O hV hp i pD pA :=
  (σ.shoreHost O hV hp i pD pA pW pWv hi).adjoint_cornerR_adjoint
    (d := BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)) _

/-- **The right inner product of the wire** `⟨ξ, w⟩_N`: the adjoint curry of the right action of `N` against
the genuine evaluation of `W`. -/
abbrev wireRInner : BimCat.dualObj (carrierData O.res σ.W hV hp pW).letter ⊗
      (carrierData O.res σ.W hV hp pW).letter ⟶ (σ.shoreN O hV hp pN).obj :=
  (BimCat.dualObj (carrierData O.res σ.W hV hp pW).letter ◁ BimCat.adj (σ.shoreRW O hV hp pW pN)) ≫
    (α_ _ _ _).inv ≫ ((carrierData O.res σ.W hV hp pW).letter.dualEv ▷ (σ.shoreN O hV hp pN).obj) ≫
    (λ_ _).hom

/-- **The curry of the left action of `N` on the wire** against the genuine coevaluation of `W`; its adjoint is
the left inner product `_N⟨x, ξ⟩`. -/
abbrev wireLCurry : (σ.shoreN O hV hp pN).obj ⟶
    (carrierData O.res σ.W hV hp pW).letter ⊗ BimCat.dualObj (carrierData O.res σ.W hV hp pW).letter :=
  (ρ_ _).inv ≫ ((σ.shoreN O hV hp pN).obj ◁ (carrierData O.res σ.W hV hp pW).letter.dualCoev) ≫
    (α_ _ _ _).inv ≫ (σ.shoreLamW O hV hp pW pN ▷ BimCat.dualObj (carrierData O.res σ.W hV hp pW).letter)

include pWv in
/-- **The wire is an imprimitivity bimodule** (Lemma 15.16): `x ⟨ξ, w⟩_N = _N⟨x, ξ⟩ w` on `W`. -/
theorem shore_wireImprimitivity :
    (α_ _ _ _).hom ≫ ((carrierData O.res σ.W hV hp pW).letter ◁ σ.wireRInner O hV hp pW pN) ≫
        σ.shoreRW O hV hp pW pN =
      (BimCat.adj (σ.wireLCurry O hV hp pW pN) ▷ (carrierData O.res σ.W hV hp pW).letter) ≫
        σ.shoreLamW O hV hp pW pN := by
  have pU := passesCarrier_unitC O.res hV hp
  exact Fine.wire_imprimitivity (R := O.res) (hV := hV) (hp := hp) (P := σ.W) (Q := σ.Wv) (A := σ.N)
    (hρ := σ.rightAct_hom) (hν := σ.leftAct_hom) (hcap := σ.cap_hom) (hcup := σ.cup_hom) (pP := pW) (pQ := pWv)
    (pA := pN) (pU := pU) (pPA := passesCarrier_tensor O.res hV hp _ _ pW pN)
    (pAP := passesCarrier_tensor O.res hV hp _ _ pN pW) (pPQ := passesCarrier_tensor O.res hV hp _ _ pW pWv)
    (pQP := passesCarrier_tensor O.res hV hp _ _ pWv pW)
    (pQ_PA := passesCarrier_tensor O.res hV hp _ _ pWv (passesCarrier_tensor O.res hV hp _ _ pW pN))
    (pQP_A := passesCarrier_tensor O.res hV hp _ _ (passesCarrier_tensor O.res hV hp _ _ pWv pW) pN)
    (pUA := passesCarrier_tensor O.res hV hp _ _ pU pN) (pAU := passesCarrier_tensor O.res hV hp _ _ pN pU)
    (pA_PQ := passesCarrier_tensor O.res hV hp _ _ pN (passesCarrier_tensor O.res hV hp _ _ pW pWv))
    (pAP_Q := passesCarrier_tensor O.res hV hp _ _ (passesCarrier_tensor O.res hV hp _ _ pN pW) pWv)
    (pP_QP := passesCarrier_tensor O.res hV hp _ _ pW (passesCarrier_tensor O.res hV hp _ _ pWv pW))
    (pPQ_P := passesCarrier_tensor O.res hV hp _ _ (passesCarrier_tensor O.res hV hp _ _ pW pWv) pW)
    (pUP := passesCarrier_tensor O.res hV hp _ _ pU pW) (pPU := passesCarrier_tensor O.res hV hp _ _ pW pU)
    (pUQ := passesCarrier_tensor O.res hV hp _ _ pU pWv) (pQU := passesCarrier_tensor O.res hV hp _ _ pWv pU)
    (pQP_Q := passesCarrier_tensor O.res hV hp _ _ (passesCarrier_tensor O.res hV hp _ _ pWv pW) pWv)
    (pQ_PQ := passesCarrier_tensor O.res hV hp _ _ pWv (passesCarrier_tensor O.res hV hp _ _ pW pWv))
    (hcapG := onesRow_copyAdj_gram) (hcupG := copy_onesRowAdj_gram)

/-- The cut of the dual wire is supported on the right action of `p`: `ῑ r(p) = ῑ`. -/
theorem conjWire_supp :
    BimCat.conjHom (σ.wireι O hV hp i pW) ≫
        unitRight (σ.posUnit O hV i) (BimCat.dualObj (carrierData O.res σ.W hV hp pW).letter) =
      BimCat.conjHom (σ.wireι O hV hp i pW) := by
  have hcr : BimCat.adj (BimCat.conjHom (σ.wireι O hV hp i pW)) ≫ BimCat.conjHom (σ.wireι O hV hp i pW) =
      unitRight (σ.posUnit O hV i) (BimCat.dualObj (carrierData O.res σ.W hV hp pW).letter) := by
    apply BimCat.mat_injective
    rw [BimCat.mat_conjHom_range, BimCat.cutι_range, BimCat.mat_unitLeft, BimCat.mat_unitRight]
    rfl
  rw [← hcr, ← Category.assoc, BimCat.conjHom_iso _ (BimCat.cutι_iso _ _ _ _ _), Category.id_comp]

end ShoreSide

namespace ShoreSide.Corner

variable {σ : ShoreSide F e pt q} (κ : σ.Corner)

/-- The corner carrier `Y = U_m^* W U_m` (Lemma 15.16). -/
abbrev Y : F.Carrier σ.S := σ.W.restrict κ.um κ.um_iso κ.um_keep

/-- The scaled class indicator `J = h^(-1/2) 1_cls`. -/
abbrev jm : Matrix (Fin q) σ.S ℂ := classIndicator κ.cls σ.classScale

/-- The corner matrix `jm` is the class scale times the class indicator. -/
theorem jm_eq_smul : κ.jm = σ.classScale • classIndicatorOne κ.cls := by
  ext x l
  simp only [jm, classIndicator, classIndicatorOne, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, mul_ite,
    mul_one, mul_zero]

/-- **The class action of the fine classes is natural** from `D ⊗ W` to `W` (Lemma 15.16): the left action of `N`
after `J`, up to the class scale. -/
theorem classActHom : Carrier.Hom (σ.D.tensor σ.W) σ.W (classAct κ.cls) := by
  have h := ((κ.j_hom.kron (Carrier.Hom.id σ.W)).comp σ.leftAct_hom).smul σ.classScale⁻¹
  have e : σ.classScale⁻¹ • ((coordinateCopy (C := Fin q))ᴴ * (κ.jm ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ))) =
      classAct κ.cls := by
    rw [κ.jm_eq_smul, smul_kronecker, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ σ.classScale_ne, one_smul,
      classAct]
  rwa [e] at h

/-- **The right action `act'` of `D` on the corner is natural** (Lemma 15.16): `act' = s⁻¹ U_m^* r (U_m ⊗ J)`. -/
theorem act_hom : Carrier.Hom (κ.Y.tensor σ.D) κ.Y κ.act := by
  have hI := Carrier.Hom.restrict σ.W κ.um κ.um_iso κ.um_keep
  have h := (((hI.kron κ.j_hom).comp σ.rightAct_hom).comp hI.adjoint).smul σ.classScale⁻¹
  have e : σ.classScale⁻¹ • (κ.umᴴ * ((coordinateCopy (C := Fin q))ᴴ * (κ.um ⊗ₖ κ.jm))) = κ.act := by
    rw [κ.copy_source, Matrix.mul_smul, ← Matrix.mul_assoc, κ.um_iso, Matrix.one_mul, smul_smul,
      inv_mul_cancel₀ σ.classScale_ne, one_smul]
  rwa [e] at h

/-- **The curries of the corner against the seed are an isometry**: `t^* t = 1` (the chart is isometric on its range
and the seed is a unit vector). -/
theorem ct_gram : (σ.cornerTOf κ.um)ᴴ * σ.cornerTOf κ.um = 1 := by
  have hw : (σ.w.map star)ᴴ * σ.w.map star = 1 := by
    ext ⟨⟩ ⟨⟩
    have h := σ.w_norm
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply, star_star, Matrix.one_apply_eq] at h ⊢
    exact (Finset.sum_congr rfl fun i _ => mul_comm _ _).trans h
  have hxx : ((κ.um ⊗ₖ σ.w.map star) * (Carrier.rightUnitorMat σ.S)ᴴ)ᴴ *
      ((κ.um ⊗ₖ σ.w.map star) * (Carrier.rightUnitorMat σ.S)ᴴ) = 1 := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc (κ.um ⊗ₖ σ.w.map star)ᴴ, conjTranspose_kronecker, ← mul_kronecker_mul, κ.um_iso, hw,
      one_kronecker_one, Matrix.one_mul, rightUnitorMat_mul_adj]
  calc (σ.cornerTOf κ.um)ᴴ * σ.cornerTOf κ.um
      = ((κ.um ⊗ₖ σ.w.map star) * (Carrier.rightUnitorMat σ.S)ᴴ)ᴴ * (σ.g * σ.cornerTOf κ.um) := by
        rw [ShoreSide.cornerTOf, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    _ = 1 := by rw [κ.ct_chart, hxx]

/-- **The curries of the corner against the seed are natural**: `t = G^* (U_m ⊗ w̄) ρ⁻¹`. -/
theorem cornerT_hom : Carrier.Hom κ.Y (σ.D.tensor σ.A) (σ.cornerTOf κ.um) :=
  hostCurry_hom (Carrier.Hom.restrict σ.W κ.um κ.um_iso κ.um_keep) σ.seedBra_hom σ.chart_hom

/-- **The S-host compresses to `c~` on the curries of the corner**: `(t^* ⊗ 1) c^S (1 ⊗ t) = c~`. -/
theorem cm_compress :
    ((σ.cornerTOf κ.um)ᴴ ⊗ₖ (1 : Matrix σ.S σ.S ℂ)) * sHostMatrix σ.r σ.sm *
        ((1 : Matrix σ.S σ.S ℂ) ⊗ₖ σ.cornerTOf κ.um) = κ.cm := by
  have hk := κ.ct_keep
  rw [← sHostMatrix_eq_assoc] at hk
  rw [Matrix.mul_assoc, hk, ← Matrix.mul_assoc, ← mul_kronecker_mul, κ.ct_gram, Matrix.one_mul,
    one_kronecker_one, Matrix.one_mul]

/-- **The corner passage `c~` is unitary.** -/
theorem cm_iso : κ.cmᴴ * κ.cm = 1 := by
  have hk := κ.ct_keep
  rw [← sHostMatrix_eq_assoc] at hk
  have hs := sHostMatrix_isometry σ.r σ.sm σ.laws.r_iso σ.laws.s_iso
  have e : ((σ.cornerTOf κ.um ⊗ₖ (1 : Matrix σ.S σ.S ℂ)) * κ.cm)ᴴ *
      ((σ.cornerTOf κ.um ⊗ₖ (1 : Matrix σ.S σ.S ℂ)) * κ.cm) = κ.cmᴴ * κ.cm := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (σ.cornerTOf κ.um ⊗ₖ (1 : Matrix σ.S σ.S ℂ))ᴴ,
      conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, κ.ct_gram, Matrix.one_mul,
      one_kronecker_one, Matrix.one_mul]
  rw [← e, ← hk, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (sHostMatrix σ.r σ.sm)ᴴ, hs,
    Matrix.one_mul, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul, κ.ct_gram,
    one_kronecker_one]

/-- The corner matrix `cm` is a coisometry. -/
theorem cm_coiso : κ.cm * κ.cmᴴ = 1 :=
  (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp κ.cm_iso

/-- **The corner passage `c~` is natural** (Lemma 15.16): the compression of the natural S-host by the natural
curries of the corner. -/
theorem cm_hom : Carrier.Hom (σ.D.tensor κ.Y) (κ.Y.tensor σ.D) κ.cm := by
  have h := cornerPassage_hom (sHostMatrix_hom σ.r_hom σ.s_hom) κ.cornerT_hom 1
  rwa [one_smul, κ.cm_compress] at h

variable (O : OuterOpening F) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg) (i : Fin (O.n + 2))
  (pD : CPass O.res V σ.D) (pA : CPass O.res V σ.A) (pW : CPass O.res V σ.W)
  (pWv : CPass O.res V σ.Wv) (pN : CPass O.res V σ.N)

include hV hp pW in
/-- The corner carrier of the shore passes the reference. -/
theorem pY : CPass O.res V κ.Y :=
  O.restrict_pass_of σ.W κ.um κ.um_iso κ.um_keep hV hp pW

/-- The opened fine incidence `F(J) : calA → N`. -/
abbrev cornerJ := openedIsometry O.res hV hp κ.j_hom pD pN

/-- **The corner inclusion** `i_A = k ≫ F(J) : p calA → N` (Lemma 15.16, `A = pNp = p calA`). -/
abbrev cornerIA := neutralCornerIncl O.res hV hp κ.j_hom pD pN (σ.calAι O hV hp i pD)

/-- **The corner action** `λ_E = (k ⊗ ι) λ_A ι^*` of `p calA` on `M = pW`, with `λ_A = (F(J) ▷ W) ≫ λ_W`. -/
abbrev cornerLam : σ.calAE O hV hp i pD ⊗ (σ.shoreEnd O hV hp i pW).M ⟶ (σ.shoreEnd O hV hp i pW).M :=
  (σ.calAι O hV hp i pD ▷ (σ.shoreEnd O hV hp i pW).M) ≫
    ((carrierData O.res σ.D hV hp pD).letter ◁ σ.wireι O hV hp i pW) ≫
    O.fineWireAct hV hp κ.j_hom σ.leftAct_hom pD pW pN (passesCarrier_tensor O.res hV hp _ _ pN pW) ≫
    BimCat.adj (σ.wireι O hV hp i pW)

/-- The corner action through the unscaled class action `λ'_A`, the opening of `classAct`. -/
abbrev cornerLam' : σ.calAE O hV hp i pD ⊗ (σ.shoreEnd O hV hp i pW).M ⟶ (σ.shoreEnd O hV hp i pW).M :=
  (σ.calAι O hV hp i pD ▷ (σ.shoreEnd O hV hp i pW).M) ≫
    ((carrierData O.res σ.D hV hp pD).letter ◁ σ.wireι O hV hp i pW) ≫
    openedTensorHom O.res hV hp κ.classActHom pD pW (passesCarrier_tensor O.res hV hp _ _ pD pW) pW ≫
    BimCat.adj (σ.wireι O hV hp i pW)

/-- **The compressed left action factors through the corner** (Lemma 15.16):
`Γ = (i_A^* ▷ M) ≫ λ_E`. -/
theorem shoreGam_eq (hi : O.sort i = e σ.s) :
    MoritaWire.gam (σ.shoreN O hV hp pN) (σ.shoreLamW O hV hp pW pN) (σ.wireι O hV hp i pW) =
      (BimCat.adj (κ.cornerIA O hV hp i pD pN) ▷ (σ.shoreEnd O hV hp i pW).M) ≫
        κ.cornerLam O hV hp i pD pW pN := by
  have hj : F.slotAt O.sort (e σ.s)
      (Fin.cast (congrArg (F.slotCount O.sort) hi) (slotSigma O.sort i).2) = i :=
    slotAt_slotSigma _ O.sort i hi
  exact O.gam_corner_at σ.N hV hp pN σ.N_magic σ.N_rowUnit (pt σ.s) (σ.flips σ.s) _ i hj κ.j_hom pD κ.j_block
    (σ.pos_central O hV i) (σ.shoreLamW O hV hp pW pN) (σ.wireι O hV hp i pW) (σ.calAι O hV hp i pD)
    (O.fineWireAct hV hp κ.j_hom σ.leftAct_hom pD pW pN (passesCarrier_tensor O.res hV hp _ _ pN pW)) rfl
    (BimCat.cutι_range (σ.pos O hV i) (σ.pos_central O hV i) (carrierData O.res σ.D hV hp pD).letter
      (σ.pos_idem O hV i) (σ.pos_star O hV i))
    (BimCat.cutι_iso _ _ _ _ _) (BimCat.cutι_range _ _ _ _ _)

/-- The corner action is the class scale times the corner action through `classAct`. -/
theorem cornerLam_eq_smul :
    κ.cornerLam O hV hp i pD pW pN = σ.classScale • κ.cornerLam' O hV hp i pD pW := by
  have e := O.fineWireAct_eq_smul hV hp κ.cls κ.classActHom pD pW (passesCarrier_tensor O.res hV hp _ _ pD pW)
    κ.j_hom σ.leftAct_hom σ.classScale κ.jm_eq_smul pN (passesCarrier_tensor O.res hV hp _ _ pN pW)
  unfold OuterOpening.fineLeftAct at e
  rw [cornerLam, e]
  simp only [Linear.smul_comp, Linear.comp_smul]

/-- **The curry `j_A : p calA → E_p` of the corner action** (Lemma 15.16: `A` sits in `E_p` as the left action of
the opened fine algebra). -/
abbrev cornerCurry :=
  EndAlgebra.FrobeniusProbe.curryOf (A := σ.shoreEnd O hV hp i pW) (κ.cornerLam O hV hp i pD pW pN)

/-- The curry of the corner action through `classAct`. -/
abbrev cornerCurry' :=
  EndAlgebra.FrobeniusProbe.curryOf (A := σ.shoreEnd O hV hp i pW) (κ.cornerLam' O hV hp i pD pW)

/-- The action read from the corner curry is the corner action. -/
theorem lamOf_cornerCurry :
    EndAlgebra.FrobeniusProbe.lamOf (κ.cornerCurry O hV hp i pD pW pN) = κ.cornerLam O hV hp i pD pW pN :=
  EndAlgebra.FrobeniusProbe.lamOf_curryOf (hs := σ.shoreEnd_snake O hV hp i pW) _

/-- The corner curry is the class scale times the unscaled corner curry. -/
theorem cornerCurry_eq_smul :
    κ.cornerCurry O hV hp i pD pW pN = σ.classScale • κ.cornerCurry' O hV hp i pD pW :=
  (congrArg (EndAlgebra.FrobeniusProbe.curryOf (A := σ.shoreEnd O hV hp i pW))
    (κ.cornerLam_eq_smul O hV hp i pD pW pN)).trans (EndAlgebra.FrobeniusProbe.curryOf_smul _ _)

/-- **The host map on the curry of the corner action** (Lemma 15.16): `j'_A s = k ⊗ η_A` read through the tensor
comparison (`hostMap_curry` with the chart on the unit). -/
theorem cornerCurry_hostMap :
    κ.cornerCurry' O hV hp i pD pW ≫ σ.shoreHostMap O hV hp i pD pA pW pWv =
      σ.calAι O hV hp i pD ≫ (ρ_ _).inv ≫ ((carrierData O.res σ.D hV hp pD).letter ◁
        ((unitCarrierIso O.res hV hp (passesCarrier_unitC O.res hV hp)).hom ≫
          carrierHom O.res hV hp (hom_onesCol σ.A σ.A_rowUnit) (passesCarrier_unitC O.res hV hp) pA)) ≫
        (carrierTensorIso O.res σ.D σ.A hV hp pD pA (passesCarrier_tensor O.res hV hp _ _ pD pA)).hom := by
  have pU := passesCarrier_unitC O.res hV hp
  exact hostMap_curry (R := O.res) (hV := hV) (hp := hp) (P := σ.W) (Q := σ.Wv)
    (hcap := σ.cap_hom) (hcup := σ.cup_hom) (pP := pW) (pQ := pWv) (pU := pU)
    (pPQ := passesCarrier_tensor O.res hV hp _ _ pW pWv) (pQP := passesCarrier_tensor O.res hV hp _ _ pWv pW)
    (pUP := passesCarrier_tensor O.res hV hp _ _ pU pW) (pPU := passesCarrier_tensor O.res hV hp _ _ pW pU)
    (pUQ := passesCarrier_tensor O.res hV hp _ _ pU pWv) (pQU := passesCarrier_tensor O.res hV hp _ _ pWv pU)
    (pPQ_P := passesCarrier_tensor O.res hV hp _ _ (passesCarrier_tensor O.res hV hp _ _ pW pWv) pW)
    (pP_QP := passesCarrier_tensor O.res hV hp _ _ pW (passesCarrier_tensor O.res hV hp _ _ pWv pW))
    (pQP_Q := passesCarrier_tensor O.res hV hp _ _ (passesCarrier_tensor O.res hV hp _ _ pWv pW) pWv)
    (pQ_PQ := passesCarrier_tensor O.res hV hp _ _ pWv (passesCarrier_tensor O.res hV hp _ _ pW pWv))
    (snakeL := copy_snake_left) (snakeR := copy_snake_right) (hcapG := onesRow_copyAdj_gram)
    (hcupG := copy_onesRowAdj_gram) (z := σ.pos O hV i) (hz := σ.pos_central O hV i)
    (hidem := σ.pos_idem O hV i) (hstar := σ.pos_star O hV i) (Dc := σ.D) (Ac := σ.A)
    (hact := κ.classActHom) (huA := hom_onesCol σ.A σ.A_rowUnit) (hGc := σ.chart_hom) (pD := pD) (pA := pA)
    (pDA := passesCarrier_tensor O.res hV hp _ _ pD pA) (pDU := passesCarrier_tensor O.res hV hp _ _ pD pU)
    (pDP := passesCarrier_tensor O.res hV hp _ _ pD pW)
    (pD_PQ := passesCarrier_tensor O.res hV hp _ _ pD (passesCarrier_tensor O.res hV hp _ _ pW pWv))
    (pDP_Q := passesCarrier_tensor O.res hV hp _ _ (passesCarrier_tensor O.res hV hp _ _ pD pW) pWv)
    σ.chart_iso (chartUnitScale (Fin q) σ.S) (σ.calAι O hV hp i pD)
    (BimCat.cutι_iso (σ.pos O hV i) (σ.pos_central O hV i) (carrierData O.res σ.D hV hp pD).letter
      (σ.pos_idem O hV i) (σ.pos_star O hV i))
    (BimCat.cutι_range (σ.pos O hV i) (σ.pos_central O hV i) (carrierData O.res σ.D hV hp pD).letter
      (σ.pos_idem O hV i) (σ.pos_star O hV i)) (σ.pos_calA O hV hp i pD) κ.unit_slice

/-- **The S-host carries the curry of the corner action by `R_E`** (Lemma 15.16: the host passage maps `D ⊗ A`
onto `A ⊗ D` by the opened `R_L`), at the curry through `classAct`. -/
theorem cornerCurry'_host (hi : O.sort i = e σ.s) :
    (κ.cornerCurry' O hV hp i pD pW ▷ (σ.shoreHost O hV hp i pD pA pW pWv hi).E) ≫
        (σ.shoreHost O hV hp i pD pA pW pWv hi).corner.host.map =
      σ.cornerRL O hV hp i pD pA pW pWv hi ≫
        ((σ.shoreHost O hV hp i pD pA pW pWv hi).E ◁ κ.cornerCurry' O hV hp i pD pW) := by
  have pU := passesCarrier_unitC O.res hV hp
  have hS := tensorOpened_throughUnit (R := O.res) (hV := hV) (hp := hp) pU (hom_onesCol σ.A σ.A_rowUnit)
    σ.s_hom pD pA (passesCarrier_tensor O.res hV hp _ _ pD pA)
    (passesCarrier_tensor O.res hV hp _ _ pA pD) (passesCarrier_tensor O.res hV hp _ _ pU pD)
    (passesCarrier_tensor O.res hV hp _ _ pD pU) σ.laws.s_unitThrough
  exact (σ.shoreHost O hV hp i pD pA pW pWv hi).host_RL
    (shostR σ.r_hom σ.laws (σ.hostPasses O hV hp pD pA))
    (shostS σ.s_hom σ.laws (σ.hostPasses O hV hp pD pA))
    (carrierTensorIso O.res σ.D σ.A hV hp pD pA (passesCarrier_tensor O.res hV hp _ _ pD pA)) rfl rfl
    ((unitCarrierIso O.res hV hp pU).hom ≫ carrierHom O.res hV hp (hom_onesCol σ.A σ.A_rowUnit) pU pA) hS
    (κ.cornerCurry' O hV hp i pD pW) (κ.cornerCurry_hostMap O hV hp i pD pA pW pWv)

/-- **The host square of the corner curry** (the hypothesis `host` of `cornerPass_leftSquare`). -/
theorem cornerCurry_host (hi : O.sort i = e σ.s) :
    (κ.cornerCurry O hV hp i pD pW pN ▷ (σ.shoreHost O hV hp i pD pA pW pWv hi).E) ≫
        (σ.shoreHost O hV hp i pD pA pW pWv hi).corner.host.map =
      σ.cornerRL O hV hp i pD pA pW pWv hi ≫
        ((σ.shoreHost O hV hp i pD pA pW pWv hi).E ◁ κ.cornerCurry O hV hp i pD pW pN) := by
  rw [κ.cornerCurry_eq_smul O hV hp i pD pW pN]
  exact EndAlgebra.FrobeniusProbe.hostSquare_smul _ _ _ _ (κ.cornerCurry'_host O hV hp i pD pA pW pWv hi)

/-! ### The corner `pWp` of the wire (Lemma 15.16) -/

/-- The splitting `κ : p F(Y) → F(Y)`. -/
abbrev cornerκ := BimCat.cutι (σ.pos O hV i) (σ.pos_central O hV i)
  (carrierData O.res κ.Y hV hp (κ.pY O hV hp pW)).letter (σ.pos_idem O hV i) (σ.pos_star O hV i)

/-- The opened inclusion `F(U_m) : F(Y) → W` of the corner. -/
abbrev cornerI := O.restrictIncl σ.W κ.um κ.um_iso κ.um_keep hV hp pW

/-- **The corner of the cut wire** `ι_p = κ F(U_m) ι^* : pWp → M` (Lemma 15.16, `pWp = pK ⊗ U Y`). -/
abbrev cornerιp := κ.cornerκ O hV hp i pW ≫ κ.cornerI O hV hp pW ≫ BimCat.adj (σ.wireι O hV hp i pW)

/-- **The position acts equally on both sides of `F(Y)`.** -/
theorem cornerY_commutes :
    UnitCommutes (σ.posUnit O hV i) (carrierData O.res κ.Y hV hp (κ.pY O hV hp pW)).letter :=
  O.restrict_unitCommutes_of σ.W κ.um κ.um_iso κ.um_keep (pt σ.s) (σ.flips σ.s) κ.W_pt κ.W_off hV hp pW i
    (σ.pos O hV i) rfl (σ.pos_central O hV i)

/-- The corner inclusion is supported on the position. -/
theorem cornerκ_supp :
    κ.cornerκ O hV hp i pW ≫ unitLeft (σ.posUnit O hV i) (carrierData O.res κ.Y hV hp (κ.pY O hV hp pW)).letter =
      κ.cornerκ O hV hp i pW :=
  σ.cutι_supp O hV i _

/-- The corner chart is supported on the position on the left. -/
theorem cornerθ_suppL :
    κ.cornerκ O hV hp i pW ≫ κ.cornerI O hV hp pW ≫
        unitLeft (σ.posUnit O hV i) (carrierData O.res σ.W hV hp pW).letter =
      κ.cornerκ O hV hp i pW ≫ κ.cornerI O hV hp pW := by
  rw [← unitLeft_natural (σ.posUnit O hV i) (κ.cornerI O hV hp pW), ← Category.assoc,
    κ.cornerκ_supp O hV hp i pW]

/-- The corner chart is supported on the position on the right. -/
theorem cornerθ_suppR :
    κ.cornerκ O hV hp i pW ≫ κ.cornerI O hV hp pW ≫
        unitRight (σ.posUnit O hV i) (carrierData O.res σ.W hV hp pW).letter =
      κ.cornerκ O hV hp i pW ≫ κ.cornerI O hV hp pW := by
  rw [← unitRight_natural (σ.posUnit O hV i) (κ.cornerI O hV hp pW), ← Category.assoc,
    ← unitLeft_eq_unitRight (κ.cornerY_commutes O hV hp i pW), κ.cornerκ_supp O hV hp i pW]

/-- The corner chart is an isometry. -/
theorem cornerθ_iso :
    (κ.cornerκ O hV hp i pW ≫ κ.cornerI O hV hp pW) ≫
      BimCat.adj (κ.cornerκ O hV hp i pW ≫ κ.cornerI O hV hp pW) = 𝟙 _ := by
  rw [adj_comp_bim, Category.assoc, ← Category.assoc (κ.cornerI O hV hp pW),
    O.restrictIncl_iso σ.W κ.um κ.um_iso κ.um_keep hV hp pW, Category.id_comp, BimCat.cutι_iso]

/-- The range of the corner chart is the two-sided cut by the position. -/
theorem cornerθ_range :
    BimCat.adj (κ.cornerκ O hV hp i pW ≫ κ.cornerI O hV hp pW) ≫ (κ.cornerκ O hV hp i pW ≫ κ.cornerI O hV hp pW) =
      unitLeft (σ.posUnit O hV i) (carrierData O.res σ.W hV hp pW).letter ≫
        unitRight (σ.posUnit O hV i) (carrierData O.res σ.W hV hp pW).letter :=
  O.wire_corner_range_of σ.W κ.um κ.um_iso κ.um_keep (pt σ.s) (σ.flips σ.s) κ.W_pt κ.W_off hV hp pW i
    (σ.pos O hV i) rfl (σ.pos_central O hV i) (σ.pos_idem O hV i) (σ.pos_star O hV i)

/-- **The corner of the cut wire is an isometry.** -/
theorem cornerιp_iso : κ.cornerιp O hV hp i pW ≫ BimCat.adj (κ.cornerιp O hV hp i pW) = 𝟙 _ :=
  wireCorner_iso (d := BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)) (κ.cornerκ O hV hp i pW)
    (κ.cornerI O hV hp pW) (σ.wireι O hV hp i pW) _ (κ.cornerθ_iso O hV hp i pW) (σ.cutι_range' O hV i _)
    (κ.cornerθ_suppL O hV hp i pW)

/-- **The corner of the cut wire lies in `M p`** (the hypothesis `hιr` of `b_restrict_of_keep`). -/
theorem cornerιp_suppR :
    κ.cornerιp O hV hp i pW ≫ unitRight (σ.posUnit O hV i) (σ.shoreEnd O hV hp i pW).M =
      κ.cornerιp O hV hp i pW :=
  wireCorner_suppR (d := BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)) (σ.posUnit O hV i)
    (κ.cornerκ O hV hp i pW) (κ.cornerI O hV hp pW) (σ.wireι O hV hp i pW) (κ.cornerθ_suppR O hV hp i pW)

/-- **The range of the corner of the cut wire is `M p`.** -/
theorem cornerιp_range :
    BimCat.adj (κ.cornerιp O hV hp i pW) ≫ κ.cornerιp O hV hp i pW =
      unitRight (σ.posUnit O hV i) (σ.shoreEnd O hV hp i pW).M :=
  wireCorner_range (d := BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)) (σ.posUnit O hV i)
    (κ.cornerκ O hV hp i pW) (κ.cornerI O hV hp pW) (σ.wireι O hV hp i pW) (κ.cornerθ_range O hV hp i pW)
    (σ.wireι_supp O hV hp i pW)
    (BimCat.cutι_iso (σ.pos O hV i) (σ.pos_central O hV i) (carrierData O.res σ.W hV hp pW).letter
      (σ.pos_idem O hV i) (σ.pos_star O hV i))

/-! ### The right action of `N` on the corner (Lemma 15.16) -/

/-- The opened right action `F(act') : F(Y) ⊗ calA → F(Y)`. -/
abbrev cornerAct := openedTensorHom O.res hV hp κ.act_hom (κ.pY O hV hp pW) pD
  (passesCarrier_tensor O.res hV hp _ _ (κ.pY O hV hp pW) pD) (κ.pY O hV hp pW)

/-- **The right action of `N` on `W`, restricted to the corner, is the opened `act'`** up to the class scale:
`(F(U_m) ⊗ F(J)) r_W = s F(act') F(U_m)`. -/
theorem cornerAct_restrict :
    (κ.cornerI O hV hp pW ⊗ₘ κ.cornerJ O hV hp pD pN) ≫ σ.shoreRW O hV hp pW pN =
      σ.classScale • (κ.cornerAct O hV hp pD pW ≫ κ.cornerI O hV hp pW) :=
  carrierHom_tensor_openedTensorHom O.res hV hp (Carrier.Hom.restrict σ.W κ.um κ.um_iso κ.um_keep)
    κ.j_hom σ.rightAct_hom κ.act_hom (Carrier.Hom.restrict σ.W κ.um κ.um_iso κ.um_keep)
    _ κ.copy_source (κ.pY O hV hp pW) pD
    (passesCarrier_tensor O.res hV hp _ _ (κ.pY O hV hp pW) pD) pW pN
    (passesCarrier_tensor O.res hV hp _ _ pW pN) (κ.pY O hV hp pW) pW

/-- The action `r_S = s (κ ⊗ k) F(act') κ^*` of `p calA` on the corner. -/
abbrev cornerRS := σ.classScale •
  ((κ.cornerκ O hV hp i pW ⊗ₘ σ.calAι O hV hp i pD) ≫ κ.cornerAct O hV hp pD pW ≫
    BimCat.adj (κ.cornerκ O hV hp i pW))

/-- **The right action of `N` restricts to the corner** (Lemma 15.16, the hypothesis `hrS`). -/
theorem cornerRS_restrict :
    (κ.cornerιp O hV hp i pW ▷ σ.calAE O hV hp i pD) ≫
        ((σ.shoreEnd O hV hp i pW).M ◁ κ.cornerIA O hV hp i pD pN) ≫ σ.shoreCutAct O hV hp i pW pN =
      κ.cornerRS O hV hp i pD pW ≫ κ.cornerιp O hV hp i pW :=
  cornerRestrict_act (d := BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)) (σ.posUnit O hV i)
    (σ.wireι O hV hp i pW)
    (BimCat.cutι_range (σ.pos O hV i) (σ.pos_central O hV i) (carrierData O.res σ.W hV hp pW).letter
      (σ.pos_idem O hV i) (σ.pos_star O hV i)) (κ.cornerκ O hV hp i pW)
    (BimCat.cutι_iso (σ.pos O hV i) (σ.pos_central O hV i)
      (carrierData O.res κ.Y hV hp (κ.pY O hV hp pW)).letter (σ.pos_idem O hV i) (σ.pos_star O hV i))
    (BimCat.cutι_range (σ.pos O hV i) (σ.pos_central O hV i)
      (carrierData O.res κ.Y hV hp (κ.pY O hV hp pW)).letter (σ.pos_idem O hV i) (σ.pos_star O hV i))
    (κ.cornerI O hV hp pW) (κ.cornerJ O hV hp pD pN) (σ.calAι O hV hp i pD) (κ.cornerAct O hV hp pD pW)
    (σ.shoreRW O hV hp pW pN) _ (κ.cornerAct_restrict O hV hp pD pW pN)

/-! ### The corner passage of the S-host (Lemma 15.16) -/

/-- **The opened corner passage** `F(c~)` of `calA` through `F(Y)`. -/
abbrev crossingPassage := tensorOpenedPassage O.res hV hp κ.cm_hom κ.cm_iso κ.cm_coiso
  pD (κ.pY O hV hp pW) (passesCarrier_tensor O.res hV hp _ _ pD (κ.pY O hV hp pW))
  (passesCarrier_tensor O.res hV hp _ _ (κ.pY O hV hp pW) pD)

/-- **The host map on the curries of the corner against the seed** (Lemma 15.16). -/
theorem cornerCurry_seed :
    (σ.shoreEnd O hV hp i pW).seedCurry (σ.cutSeed O hV hp i pW) (κ.cornerιp O hV hp i pW) ≫
        σ.shoreHostMap O hV hp i pD pA pW pWv =
      chartUnitScale (Fin q) σ.S • (κ.cornerκ O hV hp i pW ≫
        carrierHom O.res hV hp κ.cornerT_hom (κ.pY O hV hp pW) (passesCarrier_tensor O.res hV hp _ _ pD pA) ≫
        unitLeft (σ.posUnit O hV i)
          (carrierData O.res (σ.D.tensor σ.A) hV hp (passesCarrier_tensor O.res hV hp _ _ pD pA)).letter ≫
        unitRight (σ.posUnit O hV i)
          (carrierData O.res (σ.D.tensor σ.A) hV hp (passesCarrier_tensor O.res hV hp _ _ pD pA)).letter) := by
  have pU := passesCarrier_unitC O.res hV hp
  have hw := OuterOpening.hom_unitC_of_literal σ.W σ.w_literal
  have hseed : O.wireSeed σ.W hV hp pW σ.w_literal =
      (unitCarrierIso O.res hV hp pU).hom ≫ carrierHom O.res hV hp hw pU pW :=
    seed_eq_unitState O.res hV hp σ.W pW pU hw _
  have h := hostMap_seedCurry (R := O.res) (hV := hV) (hp := hp) (P := σ.W) (Q := σ.Wv)
    (hcap := σ.cap_hom) (hcup := σ.cup_hom) (pP := pW) (pQ := pWv) (pU := pU)
    (pPQ := passesCarrier_tensor O.res hV hp _ _ pW pWv) (pQP := passesCarrier_tensor O.res hV hp _ _ pWv pW)
    (pUP := passesCarrier_tensor O.res hV hp _ _ pU pW) (pPU := passesCarrier_tensor O.res hV hp _ _ pW pU)
    (pUQ := passesCarrier_tensor O.res hV hp _ _ pU pWv) (pQU := passesCarrier_tensor O.res hV hp _ _ pWv pU)
    (pPQ_P := passesCarrier_tensor O.res hV hp _ _ (passesCarrier_tensor O.res hV hp _ _ pW pWv) pW)
    (pP_QP := passesCarrier_tensor O.res hV hp _ _ pW (passesCarrier_tensor O.res hV hp _ _ pWv pW))
    (pQP_Q := passesCarrier_tensor O.res hV hp _ _ (passesCarrier_tensor O.res hV hp _ _ pWv pW) pWv)
    (pQ_PQ := passesCarrier_tensor O.res hV hp _ _ pWv (passesCarrier_tensor O.res hV hp _ _ pW pWv))
    (snakeL := copy_snake_left) (snakeR := copy_snake_right) (hcapG := onesRow_copyAdj_gram)
    (hcupG := copy_onesRowAdj_gram) (H := σ.D.tensor σ.A) (hG := σ.chart_hom)
    (pH := passesCarrier_tensor O.res hV hp _ _ pD pA) (z := σ.pos O hV i) (hz := σ.pos_central O hV i)
    (hidem := σ.pos_idem O hV i) (hstar := σ.pos_star O hV i) σ.chart_iso
    (chartUnitScale (Fin q) σ.S) hw σ.seedBra_hom (leftUnitor_bra_cup σ.w) κ.Y
    (κ.pY O hV hp pW) (passesCarrier_tensor O.res hV hp _ _ (κ.pY O hV hp pW) pU)
    (passesCarrier_tensor O.res hV hp _ _ (κ.pY O hV hp pW) pWv)
    (Carrier.Hom.restrict σ.W κ.um κ.um_iso κ.um_keep) κ.cornerT_hom κ.ct_chart (κ.cornerκ O hV hp i pW)
  unfold ShoreSide.cutSeed
  rw [hseed]
  exact h

/-- The corner passage `c_p = (k ⊗ κ) F(c~) (κ ⊗ k)^*` of the S-host on `p calA ⊗ pWp`. -/
abbrev cornerCS := (σ.calAι O hV hp i pD ⊗ₘ κ.cornerκ O hV hp i pW) ≫ (κ.crossingPassage O hV hp pD pW).map ≫
  (BimCat.adj (κ.cornerκ O hV hp i pW) ⊗ₘ BimCat.adj (σ.calAι O hV hp i pD))

/-- **The corner of the S-host keeps the curries of the corner of the wire** (Lemma 15.16, the hypothesis
`hkeep` of `b_restrict_of_keep`). -/
theorem cornerCurry_keep (hi : O.sort i = e σ.s) :
    ((σ.shoreHost O hV hp i pD pA pW pWv hi).corner.DF.obj ◁
        (σ.shoreEnd O hV hp i pW).seedCurry (σ.cutSeed O hV hp i pW) (κ.cornerιp O hV hp i pW)) ≫
        BimCat.adj (σ.shoreHost O hV hp i pD pA pW pWv hi).corner.host.map =
      κ.cornerCS O hV hp i pD pW ≫
        ((σ.shoreEnd O hV hp i pW).seedCurry (σ.cutSeed O hV hp i pW) (κ.cornerιp O hV hp i pW) ▷
          (σ.shoreHost O hV hp i pD pA pW pWv hi).corner.DF.obj) := by
  refine (σ.shoreHost O hV hp i pD pA pW pWv hi).host_keep _ _ ?_
  have hc : BimCat.adj (σ.shoreHost O hV hp i pD pA pW pWv hi).c.map =
      (shostPassage σ.r_hom σ.s_hom σ.laws (σ.hostPasses O hV hp pD pA)).map := by
    change BimCat.adj (BimCat.adj (shostPassage σ.r_hom σ.s_hom σ.laws
      (σ.hostPasses O hV hp pD pA)).map) = _
    rw [BimCat.adj_adj_host]
  have hO := shostPassage_keep (hV := hV) (hp := hp) (hr := σ.r_hom) (hs := σ.s_hom)
    (L := σ.laws) (π := σ.hostPasses O hV hp pD pA) κ.Y (κ.pY O hV hp pW)
    (passesCarrier_tensor O.res hV hp _ _ pD (κ.pY O hV hp pW))
    (passesCarrier_tensor O.res hV hp _ _ (κ.pY O hV hp pW) pD) κ.cornerT_hom κ.cm_hom κ.ct_keep
  have hJ := κ.cornerCurry_seed O hV hp i pD pA pW pWv
  have key := keep_of_cut (d := BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)) (σ.posUnit O hV i)
    (BimCat.centralUnit_idem (σ.pos O hV i) (σ.pos_central O hV i) (σ.pos_idem O hV i))
    (σ.calAι O hV hp i pD) (κ.cornerκ O hV hp i pW)
    (carrierHom O.res hV hp κ.cornerT_hom (κ.pY O hV hp pW) (passesCarrier_tensor O.res hV hp _ _ pD pA))
    (shostPassage σ.r_hom σ.s_hom σ.laws (σ.hostPasses O hV hp pD pA)).map _ hO
    (σ.cutι_range' O hV i _) (σ.cutι_range' O hV i _) (σ.pos_calA O hV hp i pD)
    (chartUnitScale (Fin q) σ.S)
  exact (congrArg₂ (fun x y => (σ.calAι O hV hp i pD ⊗ₘ x) ≫ y) hJ hc).trans
    (key.trans (congrArg (fun x => κ.cornerCS O hV hp i pD pW ≫ (x ⊗ₘ σ.calAι O hV hp i pD)) hJ.symm))

/-- **The corner passage is a coisometry** (the hypothesis `hcS`). -/
theorem cornerCS_coiso :
    BimCat.adj (κ.cornerCS O hV hp i pD pW) ≫ κ.cornerCS O hV hp i pD pW = 𝟙 _ :=
  cut_coisometry (d := BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)) (σ.posUnit O hV i)
    (BimCat.centralUnit_idem (σ.pos O hV i) (σ.pos_central O hV i) (σ.pos_idem O hV i))
    (σ.calAι O hV hp i pD) (κ.cornerκ O hV hp i pW) (κ.crossingPassage O hV hp pD pW).map
    (κ.crossingPassage O hV hp pD pW).unitary_right (σ.cutι_range' O hV i _) (σ.cutι_range' O hV i _)
    (BimCat.cutι_iso _ _ _ _ _) (BimCat.cutι_iso _ _ _ _ _) (σ.pos_calA O hV hp i pD)

/-- **The right square of the corner passage** (Lemma 15.16, `c(I ⊗ act') = (act' ⊗ I)(I ⊗ R)(c ⊗ I)`, opened
and cut by `p`; the hypothesis `hsqS`). -/
theorem cornerCS_square :
    (σ.calAE O hV hp i pD ◁ κ.cornerRS O hV hp i pD pW) ≫ κ.cornerCS O hV hp i pD pW =
      (α_ _ _ _).inv ≫ (κ.cornerCS O hV hp i pD pW ▷ σ.calAE O hV hp i pD) ≫ (α_ _ _ _).hom ≫
        (_ ◁ σ.cornerBD O hV hp i pD pA) ≫ (α_ _ _ _).inv ≫ (κ.cornerRS O hV hp i pD pW ▷ σ.calAE O hV hp i pD) := by
  have hsq := tensorOpened_rightSquare (R := O.res) (hV := hV) (hp := hp) κ.cm_hom κ.act_hom σ.r_hom
    pD (κ.pY O hV hp pW) (passesCarrier_tensor O.res hV hp _ _ pD (κ.pY O hV hp pW))
    (passesCarrier_tensor O.res hV hp _ _ (κ.pY O hV hp pW) pD) (passesCarrier_tensor O.res hV hp _ _ pD pD)
    (passesCarrier_tensor O.res hV hp _ _ pD (passesCarrier_tensor O.res hV hp _ _ (κ.pY O hV hp pW) pD))
    (passesCarrier_tensor O.res hV hp _ _ (passesCarrier_tensor O.res hV hp _ _ pD (κ.pY O hV hp pW)) pD)
    (passesCarrier_tensor O.res hV hp _ _ (κ.pY O hV hp pW) (passesCarrier_tensor O.res hV hp _ _ pD pD))
    (passesCarrier_tensor O.res hV hp _ _ (passesCarrier_tensor O.res hV hp _ _ (κ.pY O hV hp pW) pD) pD)
    κ.cm_square
  have h0 := cut_rightSquare (d := BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)) (σ.posUnit O hV i)
    (BimCat.centralUnit_idem (σ.pos O hV i) (σ.pos_central O hV i) (σ.pos_idem O hV i))
    (BimCat.adj_centralUnit (σ.pos O hV i) (σ.pos_central O hV i) (σ.pos_star O hV i))
    (σ.pos_calA O hV hp i pD) (κ.cornerY_commutes O hV hp i pW) (σ.calAι O hV hp i pD)
    (κ.cornerκ O hV hp i pW) (σ.cutι_range' O hV i _) (σ.cutι_range' O hV i _) (BimCat.cutι_iso _ _ _ _ _)
    (BimCat.cutι_iso _ _ _ _ _) (κ.cornerAct O hV hp pD pW) (κ.crossingPassage O hV hp pD pW).map
    (shostR σ.r_hom σ.laws (σ.hostPasses O hV hp pD pA)).map hsq
  exact rightSquare_smul _ _ _ _ h0

/-! ### The corner algebra `A = pNp = p calA` inside `N` (Lemma 15.16) -/

/-- The corner inclusion `cornerJ` is an isometry. -/
theorem cornerJ_iso : κ.cornerJ O hV hp pD pN ≫ BimCat.adj (κ.cornerJ O hV hp pD pN) = 𝟙 _ :=
  openedIsometry_iso O.res hV hp κ.j_hom κ.j_iso pD pN

/-- The inclusion of the corner into the algebra of the shore is an isometry. -/
theorem shoreIA_iso : κ.cornerIA O hV hp i pD pN ≫ BimCat.adj (κ.cornerIA O hV hp i pD pN) = 𝟙 _ :=
  neutralCornerIncl_iso O.res hV hp κ.j_hom κ.j_iso pD pN (σ.calAι O hV hp i pD) (BimCat.cutι_iso _ _ _ _ _)

/-- **The corner at the shore** (Lemma 15.16): `F(J)^* F(J) l(p) = l(p) r(p)` on `N`. -/
theorem cornerJ_corner (hi : O.sort i = e σ.s) :
    BimCat.adj (κ.cornerJ O hV hp pD pN) ≫ κ.cornerJ O hV hp pD pN ≫
        unitLeft (σ.posUnit O hV i) (carrierData O.res σ.N hV hp pN).letter =
      unitLeft (σ.posUnit O hV i) (carrierData O.res σ.N hV hp pN).letter ≫
        unitRight (σ.posUnit O hV i) (carrierData O.res σ.N hV hp pN).letter := by
  have hj : F.slotAt O.sort (e σ.s)
      (Fin.cast (congrArg (F.slotCount O.sort) hi) (slotSigma O.sort i).2) = i :=
    slotAt_slotSigma _ O.sort i hi
  exact O.corner_projection_letter_at σ.N hV hp pN (pt σ.s) (σ.flips σ.s) _ i hj κ.j_hom pD κ.j_block
    (σ.pos_central O hV i)

/-- The range of the corner inclusion is the two-sided cut of the shore algebra by the position. -/
theorem shoreIA_range (hi : O.sort i = e σ.s) :
    BimCat.adj (κ.cornerIA O hV hp i pD pN) ≫ κ.cornerIA O hV hp i pD pN =
      unitLeft (σ.posUnit O hV i) (σ.shoreN O hV hp pN).obj ≫ unitRight (σ.posUnit O hV i) (σ.shoreN O hV hp pN).obj :=
  cornerIA_range (d := BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)) (σ.posUnit O hV i)
    (σ.calAι O hV hp i pD) (κ.cornerJ O hV hp pD pN) (σ.cutι_range' O hV i _) (κ.cornerJ_corner O hV hp i pD pN hi)

/-- The corner inclusion is fixed by the left action of the position. -/
theorem shoreIA_left :
    κ.cornerIA O hV hp i pD pN ≫ unitLeft (σ.posUnit O hV i) (σ.shoreN O hV hp pN).obj =
      κ.cornerIA O hV hp i pD pN :=
  cornerIA_left (d := BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)) (σ.posUnit O hV i)
    (σ.calAι O hV hp i pD) (κ.cornerJ O hV hp pD pN) (BimCat.cutι_iso _ _ _ _ _) (σ.cutι_range' O hV i _)

/-- The corner inclusion is fixed by the right action of the position. -/
theorem shoreIA_right (hi : O.sort i = e σ.s) :
    κ.cornerIA O hV hp i pD pN ≫ unitRight (σ.posUnit O hV i) (σ.shoreN O hV hp pN).obj =
      κ.cornerIA O hV hp i pD pN :=
  cornerIA_right (d := BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)) (σ.posUnit O hV i)
    (σ.calAι O hV hp i pD) (κ.cornerJ O hV hp pD pN) (BimCat.cutι_iso _ _ _ _ _) (σ.cutι_range' O hV i _)
    (κ.cornerJ_iso O hV hp pD pN) (κ.cornerJ_corner O hV hp i pD pN hi)

/-- **`F(J)` is multiplicative up to the class scale** (`A = pNp` is multiplicative only up to `h^(-1/2)`). -/
theorem cornerJ_mul :
    (κ.cornerJ O hV hp pD pN ⊗ₘ κ.cornerJ O hV hp pD pN) ≫ (σ.shoreN O hV hp pN).mul =
      σ.classScale • ((letterAlg O.res σ.D coordinateCopy_specialDaggerFrobenius hV hp
        (Carrier.hom_copy_of_carrierMagic σ.D σ.D_magic) (hom_onesCol σ.D σ.D_rowUnit) pD).mul ≫
        κ.cornerJ O hV hp pD pN) := by
  have hN : (σ.shoreN O hV hp pN).mul = _ :=
    letterMul_eq O.res σ.N coordinateCopy_specialDaggerFrobenius hV hp
      (Carrier.hom_copy_of_carrierMagic σ.N σ.N_magic) (hom_onesCol σ.N σ.N_rowUnit) pN
      (passesCarrier_tensor O.res hV hp _ _ pN pN)
  have hA := letterMul_eq O.res σ.D coordinateCopy_specialDaggerFrobenius hV hp
    (Carrier.hom_copy_of_carrierMagic σ.D σ.D_magic) (hom_onesCol σ.D σ.D_rowUnit) pD
    (passesCarrier_tensor O.res hV hp _ _ pD pD)
  have h := carrierHom_tensor_openedTensorHom O.res hV hp κ.j_hom κ.j_hom
    (Carrier.hom_copy_of_carrierMagic σ.N σ.N_magic) (Carrier.hom_copy_of_carrierMagic σ.D σ.D_magic) κ.j_hom
    _ κ.j_copy pD pD (passesCarrier_tensor O.res hV hp _ _ pD pD) pN pN
    (passesCarrier_tensor O.res hV hp _ _ pN pN) pD pN
  exact (congrArg (fun x => (κ.cornerJ O hV hp pD pN ⊗ₘ κ.cornerJ O hV hp pD pN) ≫ x) hN).trans
    (h.trans (congrArg (fun x => σ.classScale • (x ≫ κ.cornerJ O hV hp pD pN)) hA.symm))

/-- **`F(J)` is unital up to the class scale.** -/
theorem cornerJ_unit :
    (letterAlg O.res σ.D coordinateCopy_specialDaggerFrobenius hV hp
        (Carrier.hom_copy_of_carrierMagic σ.D σ.D_magic) (hom_onesCol σ.D σ.D_rowUnit) pD).unit ≫
        κ.cornerJ O hV hp pD pN =
      σ.classScale • (σ.shoreN O hV hp pN).unit := by
  have pU := passesCarrier_unitC O.res hV hp
  have hA := letterUnit_eq O.res σ.D coordinateCopy_specialDaggerFrobenius hV hp
    (Carrier.hom_copy_of_carrierMagic σ.D σ.D_magic) (hom_onesCol σ.D σ.D_rowUnit) pD pU
  have hN : (σ.shoreN O hV hp pN).unit = _ :=
    letterUnit_eq O.res σ.N coordinateCopy_specialDaggerFrobenius hV hp
      (Carrier.hom_copy_of_carrierMagic σ.N σ.N_magic) (hom_onesCol σ.N σ.N_rowUnit) pN pU
  have hc : carrierHom O.res hV hp (hom_onesCol σ.D σ.D_rowUnit) pU pD ≫ κ.cornerJ O hV hp pD pN =
      σ.classScale • carrierHom O.res hV hp (hom_onesCol σ.N σ.N_rowUnit) pU pN := by
    unfold cornerJ openedIsometry
    rw [carrierHom_comp, carrierHom_congr O.res hV hp _ ((hom_onesCol σ.N σ.N_rowUnit).smul _) κ.j_ones,
      carrierHom_smul]
  have e3 : (unitCarrierIso O.res hV hp pU).hom ≫
      (σ.classScale • carrierHom O.res hV hp (hom_onesCol σ.N σ.N_rowUnit) pU pN) =
      σ.classScale • ((unitCarrierIso O.res hV hp pU).hom ≫ carrierHom O.res hV hp (hom_onesCol σ.N σ.N_rowUnit) pU pN) := by
    rw [Linear.comp_smul]
  exact ((congrArg (fun x => x ≫ κ.cornerJ O hV hp pD pN) hA).trans (Category.assoc _ _ _)).trans
    ((congrArg (fun x => (unitCarrierIso O.res hV hp pU).hom ≫ x) hc).trans (e3.trans
      (congrArg (fun x => σ.classScale • x) hN.symm)))

/-- The corner inclusion carries the corner multiplication to the class scale times the shore
    multiplication. -/
theorem shoreIA_mul (hi : O.sort i = e σ.s) :
    (κ.cornerIA O hV hp i pD pN ⊗ₘ κ.cornerIA O hV hp i pD pN) ≫ (σ.shoreN O hV hp pN).mul =
      σ.classScale • ((σ.shoreHost O hV hp i pD pA pW pWv hi).corner.DF.mul ≫ κ.cornerIA O hV hp i pD pN) := by
  have hk := positionSplit_kmul (d := BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV))
    (σ.shoreHost O hV hp i pD pA pW pWv hi).cA (σ.shoreHost O hV hp i pD pA pW pWv hi).p
    (σ.shoreHost O hV hp i pD pA pW pWv hi).hpA (σ.shoreHost O hV hp i pD pA pW pWv hi).k
    (σ.shoreHost O hV hp i pD pA pW pWv hi).kiso (σ.shoreHost O hV hp i pD pA pW pWv hi).krange
  rw [← Category.assoc, ← MonoidalCategory.tensorHom_def] at hk
  exact cornerRestrict_mul _ _ _ _ _ _ hk (κ.cornerJ_mul O hV hp pD pN)

/-- The corner inclusion carries the corner unit to the class scale times the cut shore unit. -/
theorem shoreIA_unit (hi : O.sort i = e σ.s) :
    (σ.shoreHost O hV hp i pD pA pW pWv hi).corner.DF.unit ≫ κ.cornerIA O hV hp i pD pN =
      σ.classScale • (σ.posUnit O hV i ≫ (σ.shoreN O hV hp pN).unit) := by
  have hk := positionSplit_kunit (d := BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV))
    (σ.shoreHost O hV hp i pD pA pW pWv hi).cA (σ.shoreHost O hV hp i pD pA pW pWv hi).p
    (σ.shoreHost O hV hp i pD pA pW pWv hi).hpA (σ.shoreHost O hV hp i pD pA pW pWv hi).k
    (σ.shoreHost O hV hp i pD pA pW pWv hi).kiso (σ.shoreHost O hV hp i pD pA pW pWv hi).krange
  rw [(σ.shoreHost O hV hp i pD pA pW pWv hi).krange] at hk
  exact cornerRestrict_unit _ _ _ _ _ _ _ hk (κ.cornerJ_unit O hV hp pD pN)

/-! ### The left square of the compressed action (Lemma 15.16) -/

include κ in
/-- **The left square of the compressed action holds** (Lemma 15.16), given the fixed curries of the
positions of the own code (for `p P = P p`). -/
theorem hΓ_holds (hi : O.sort i = e σ.s) (hcpi : σ.HcPi O hV hp i pD pA pW pWv pN hi)
    (hopp : σ.OppFixed O hV hp i pD pA pW pWv hi) : σ.HΓ O hV hp i pD pA pW pWv pN hi hcpi := by
  have he : (σ.shoreEnd O hV hp i pW).EvNorm := σ.shoreEnd_evNorm O hV hp i pW hi
  have pP : UnitCommutes (σ.posUnit O hV i) (σ.shoreProbeObj O hV hp i pD pA pW pWv hi) := by
    obtain ⟨t, ht, ha⟩ := hopp i
    exact (σ.shoreProbe O hV hp i pD pA pW pWv hi).unitCommutes_of_fixed he _ ht ha
  have Dg := (σ.shorePkgs O hV hp i pD pA pW pWv pN hi hcpi).probe.rightOfDagger_dagger
    (σ.shorePkgs O hV hp i pD pA pW pWv pN hi hcpi).N (σ.shorePkgs O hV hp i pD pA pW pWv pN hi hcpi).r
    (σ.shorePkgs O hV hp i pD pA pW pWv pN hi hcpi).r_assoc (σ.shorePkgs O hV hp i pD pA pW pWv pN hi hcpi).r_unit
    (σ.shorePkgs O hV hp i pD pA pW pWv pN hi hcpi).r_dagger (σ.shorePkgs O hV hp i pD pA pW pWv pN hi hcpi).cR
    (σ.shorePkgs O hV hp i pD pA pW pWv pN hi hcpi).coiso (σ.shorePkgs O hV hp i pD pA pW pWv pN hi hcpi).hcpi
  have bu := ((σ.shorePkgs O hV hp i pD pA pW pWv pN hi hcpi).rightData.b_unitary he Dg BimCat.bimDimData
    (σ.shorePkgs O hV hp i pD pA pW pWv pN hi hcpi).free).1
  have hsupp : unitLeft (σ.posUnit O hV i) (σ.shoreProbeObj O hV hp i pD pA pW pWv hi) ▷ σ.calAE O hV hp i pD =
      𝟙 _ :=
    supp_whisker_of_commutes pP (BimCat.unitLeft_cutObj _ _ _ _ _)
  have hinj : ∀ β β' : σ.calAE O hV hp i pD ⊗ σ.calAE O hV hp i pD ⟶
      σ.calAE O hV hp i pD ⊗ σ.shoreProbeObj O hV hp i pD pA pW pWv hi,
      (_ ◁ β) ≫ (α_ _ _ _).inv ≫ (κ.cornerRS O hV hp i pD pW ▷ _) =
        (_ ◁ β') ≫ (α_ _ _ _).inv ≫ (κ.cornerRS O hV hp i pD pW ▷ _) → β = β' :=
    fun β β' h => RightMorita.corner_lift_injective
      (σ.shorePkgs O hV hp i pD pA pW pWv pN hi hcpi).rightData.morita
      (σ.posUnit O hV i) (κ.cornerιp O hV hp i pW) (κ.cornerιp_iso O hV hp i pW) (κ.cornerιp_range O hV hp i pW)
      (σ.cornerιd O hV hp i pW) (BimCat.cutι_iso _ _ _ _ _) (σ.cutι_range' O hV i _)
      (σ.shoreHost O hV hp i pD pA pW pWv hi).corner.DF (κ.cornerIA O hV hp i pD pN)
      (κ.shoreIA_iso O hV hp i pD pN) (κ.shoreIA_range O hV hp i pD pN hi) (κ.shoreIA_left O hV hp i pD pN)
      (κ.shoreIA_right O hV hp i pD pN hi) _ σ.classScale_ne (κ.shoreIA_mul O hV hp i pD pA pW pWv pN hi)
      (κ.shoreIA_unit O hV hp i pD pA pW pWv pN hi) (κ.cornerRS O hV hp i pD pW)
      (κ.cornerRS_restrict O hV hp i pD pW pN) β β' h
  have hres := EndAlgebra.FrobeniusProbe.b_restrict_of_keep
    (σ.shorePkgs O hV hp i pD pA pW pWv pN hi hcpi).rightData
    (σ.shorePkgs O hV hp i pD pA pW pWv pN hi hcpi).seedData (κ.cornerIA O hV hp i pD pN)
    (κ.cornerιp O hV hp i pW) (κ.cornerιp_iso O hV hp i pW) (κ.cornerιp_suppR O hV hp i pW)
    (κ.cornerRS O hV hp i pD pW) (κ.cornerRS_restrict O hV hp i pD pW pN) (κ.cornerCS O hV hp i pD pW)
    (κ.cornerCurry_keep O hV hp i pD pA pW pWv hi) (κ.cornerCS_coiso O hV hp i pD pW)
    (σ.cornerBD O hV hp i pD pA) (κ.cornerCS_square O hV hp i pD pA pW) hinj hsupp
    (κ.shoreIA_range O hV hp i pD pN hi) (κ.shoreIA_left O hV hp i pD pN)
    (κ.shoreIA_right O hV hp i pD pN hi) pP
  have hRL := σ.cornerRL_unitary O hV hp i pD pA pW pWv hi
  have hres' := hres.trans (congrArg (fun x => ((BimCat.adj
    (σ.shorePkgs O hV hp i pD pA pW pWv pN hi hcpi).seedData.gauge ▷ σ.calAE O hV hp i pD) ≫ x ≫
      (σ.calAE O hV hp i pD ◁ (σ.shorePkgs O hV hp i pD pA pW pWv pN hi hcpi).seedData.gauge)) ≫
      (κ.cornerIA O hV hp i pD pN ▷ σ.shoreProbeObj O hV hp i pD pA pW pWv hi))
    (σ.cornerBD_eq O hV hp i pD pA pW pWv hi).symm)
  have hb := EndAlgebra.FrobeniusProbe.b_compress' (σ.shorePkgs O hV hp i pD pA pW pWv pN hi hcpi).seedData
    (σ.shorePkgs O hV hp i pD pA pW pWv pN hi hcpi).rightData (κ.cornerIA O hV hp i pD pN)
    (EndAlgebra.FrobeniusProbe.bAOf (σ.shorePkgs O hV hp i pD pA pW pWv pN hi hcpi).seedData
      (σ.cornerRL O hV hp i pD pA pW pWv hi)) hres' bu
    (EndAlgebra.FrobeniusProbe.bAOf_adj_mul (σ.shorePkgs O hV hp i pD pA pW pWv pN hi hcpi).seedData
      (σ.cornerRL O hV hp i pD pA pW pWv hi) hRL.1)
  have hsq := EndAlgebra.FrobeniusProbe.cornerPass_leftSquare
    (σ.shorePkgs O hV hp i pD pA pW pWv pN hi hcpi).seedData (κ.cornerCurry O hV hp i pD pW pN)
    (σ.cornerRL O hV hp i pD pA pW pWv hi) hRL.2 (κ.cornerCurry_host O hV hp i pD pA pW pWv pN hi)
  have hfin := EndAlgebra.FrobeniusProbe.hΓ_of_corner' (σ.shorePkgs O hV hp i pD pA pW pWv pN hi hcpi).seedData
    (σ.shorePkgs O hV hp i pD pA pW pWv pN hi hcpi).rightData (BimCat.adj (κ.cornerIA O hV hp i pD pN))
    (EndAlgebra.FrobeniusProbe.lamOf (κ.cornerCurry O hV hp i pD pW pN))
    (EndAlgebra.FrobeniusProbe.bAOf (σ.shorePkgs O hV hp i pD pA pW pWv pN hi hcpi).seedData
      (σ.cornerRL O hV hp i pD pA pW pWv hi)) hsq hb
  have hΓe : MoritaWire.gam (σ.shorePkgs O hV hp i pD pA pW pWv pN hi hcpi).N
      (σ.shorePkgs O hV hp i pD pA pW pWv pN hi hcpi).lamW (σ.wireι O hV hp i pW) =
      (BimCat.adj (κ.cornerIA O hV hp i pD pN) ▷ (σ.shoreEnd O hV hp i pW).M) ≫
        EndAlgebra.FrobeniusProbe.lamOf (κ.cornerCurry O hV hp i pD pW pN) :=
    (κ.shoreGam_eq O hV hp i pD pW pN hi).trans
      (congrArg _ (κ.lamOf_cornerCurry O hV hp i pD pW pN).symm)
  show ((σ.shorePkgs O hV hp i pD pA pW pWv pN hi hcpi).probe.P ◁
      MoritaWire.gam (σ.shorePkgs O hV hp i pD pA pW pWv pN hi hcpi).N
        (σ.shorePkgs O hV hp i pD pA pW pWv pN hi hcpi).lamW (σ.wireι O hV hp i pW)) ≫
      (σ.shorePkgs O hV hp i pD pA pW pWv pN hi hcpi).seedData.cornerPass = _
  rw [hΓe]
  exact hfin

/-! ### The projection onto `A` (Lemma 15.16) -/

include pWv in
/-- **The Morita identity at the shore** (Lemma 15.16): on `M = pW`,
`x ⟨ξ, m⟩_N = |c|⁻² _A⟨x, ξ⟩ m`, `_A⟨x, ξ⟩ = j_A^*(x ⊗ ξ)` for the curry `j_A` of the corner action of `p calA`. -/
theorem shore_morita (hi : O.sort i = e σ.s) :
    (α_ _ _ _).hom ≫ ((σ.shoreEnd O hV hp i pW).M ◁ (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint
        (EndAlgebra.jcurry (σ.shoreEnd O hV hp i pW) (σ.shoreCutAct O hV hp i pW pN))) ≫
        σ.shoreCutAct O hV hp i pW pN =
      (chartUnitScale (Fin q) σ.S * star (chartUnitScale (Fin q) σ.S))⁻¹ •
        (((BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint (κ.cornerCurry O hV hp i pD pW pN) ▷
          (σ.shoreEnd O hV hp i pW).M) ≫ κ.cornerLam O hV hp i pD pW pN) := by
  have hev : (σ.shoreEnd O hV hp i pW).ev = (chartUnitScale (Fin q) σ.S)⁻¹ •
      ((BimCat.conjHom (σ.wireι O hV hp i pW) ⊗ₘ σ.wireι O hV hp i pW) ≫
        (carrierData O.res σ.W hV hp pW).letter.dualEv) := by
    rw [Chains.BimCat.dualEv_conj (σ.wireι O hV hp i pW) (BimCat.cutι_iso _ _ _ _ _)]
    rfl
  have hjr := jcurry_cut (d := BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)) (σ.posUnit O hV i)
    (σ.shoreEnd O hV hp i pW) (σ.shoreCutAct O hV hp i pW pN) (σ.wireι O hV hp i pW)
    (BimCat.cutι_iso _ _ _ _ _) (σ.cutι_range' O hV i _) (BimCat.conjHom (σ.wireι O hV hp i pW))
    (carrierData O.res σ.W hV hp pW).letter.dualEv (σ.shoreRW O hV hp pW pN)
    (chartUnitScale (Fin q) σ.S) hev rfl
  have hjA := jA_cut (d := BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)) (σ.posUnit O hV i)
    (σ.shoreEnd O hV hp i pW) (chartUnitScale (Fin q) σ.S)
    (BimCat.cutObj (σ.pos O hV i) (σ.pos_central O hV i) (carrierData O.res σ.W hV hp pW).letter
      (σ.pos_idem O hV i) (σ.pos_star O hV i)).dualCoev rfl
    (carrierData O.res σ.W hV hp pW).letter.dualCoev (σ.wireι O hV hp i pW)
    (BimCat.adj (σ.wireι O hV hp i pW)) (σ.cutι_range' O hV i _) (BimCat.conjHom (σ.wireι O hV hp i pW))
    (cutCoev_incl (R := O.res) (hV := hV) (hp := hp) (P := σ.W) (pP := pW) (z := σ.pos O hV i)
      (hz := σ.pos_central O hV i) (hidem := σ.pos_idem O hV i) (hstar := σ.pos_star O hV i))
    (σ.calAι O hV hp i pD) (σ.cutι_supp O hV i _) (σ.pos_calA O hV hp i pD) (κ.cornerJ O hV hp pD pN)
    (σ.shoreLamW O hV hp pW pN)
  exact morita_cut (d := BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)) (σ.posUnit O hV i)
    (BimCat.centralUnit_idem _ _ (σ.pos_idem O hV i)) (σ.shoreEnd O hV hp i pW) (σ.shoreCutAct O hV hp i pW pN)
    (σ.wireι O hV hp i pW) (BimCat.cutι_iso _ _ _ _ _) (σ.cutι_range' O hV i _)
    (BimCat.conjHom (σ.wireι O hV hp i pW)) (BimCat.conjHom_iso _ (BimCat.cutι_iso _ _ _ _ _))
    (σ.conjWire_supp O hV hp i pW)
    (bim_adj_tensor_adj _ _)
    (chartUnitScale (Fin q) σ.S) σ.scale_ne (σ.shoreRW O hV hp pW pN) rfl
    (σ.wireRInner O hV hp pW pN) hjr (σ.shoreLamW O hV hp pW pN) (σ.wireLCurry O hV hp pW pN)
    (σ.shore_wireImprimitivity O hV hp pW pWv pN) (σ.calAι O hV hp i pD) (σ.cutι_range' O hV i _)
    (κ.cornerJ O hV hp pD pN) (κ.cornerJ_corner O hV hp i pD pN hi)
    (κ.cornerCurry O hV hp i pD pW pN) hjA

include pWv in
/-- **The projection onto `A` is a multiple of the range projection of `j_A`** (Lemma 15.16):
`π = c_R |c|⁻² j_A^* j_A`. -/
theorem shore_piOf_eq (hi : O.sort i = e σ.s) :
    EndAlgebra.piOf (σ.shoreEnd O hV hp i pW) (σ.shoreCutAct O hV hp i pW pN)
        (EndAlgebra.phiOf (σ.shoreEnd O hV hp i pW) (σ.shoreCutAct O hV hp i pW pN) σ.shoreCR) =
      (σ.shoreCR * (chartUnitScale (Fin q) σ.S * star (chartUnitScale (Fin q) σ.S))⁻¹) •
        ((BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint (κ.cornerCurry O hV hp i pD pW pN) ≫
          κ.cornerCurry O hV hp i pD pW pN) :=
  piOf_of_morita (σ.shoreEnd O hV hp i pW) (σ.shoreCutAct O hV hp i pW pN) _ _ _ _
    (κ.shore_morita O hV hp i pD pW pWv pN hi)

include κ in
/-- **The S-host commutes with the projection onto `A`** (Lemma 15.16: the host passage maps
`D ⊗ A` onto `A ⊗ D` by the opened `R_L`): the field `hcpi` of the shore packages. -/
theorem shore_hcpi (hi : O.sort i = e σ.s) : σ.HcPi O hV hp i pD pA pW pWv pN hi := by
  unfold ShoreSide.HcPi
  rw [κ.shore_piOf_eq O hV hp i pD pW pWv pN hi]
  exact commutes_of_hostSquare (d := BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV))
    (κ.cornerCurry O hV hp i pD pW pN) (σ.shoreProbe O hV hp i pD pA pW pWv hi).c
    (σ.cornerRL O hV hp i pD pA pW pWv hi) (σ.cornerRL_unitary O hV hp i pD pA pW pWv hi).2
    (κ.cornerCurry_host O hV hp i pD pA pW pWv pN hi) _

end ShoreSide.Corner

end SymPlGH.Evaluation.Odd
