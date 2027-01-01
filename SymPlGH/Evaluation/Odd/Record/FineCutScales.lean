module

public import SymPlGH.Evaluation.Odd.Record.FineCutCarriers

@[expose] public section

attribute [local simp] Function.swap

/-!
# The scales and the block dimension of the vacuum of a cut (Section 15)

Lemma 15.16 (`μ := s^(1/2) m_C`, `ι := η_C / s^(1/2)`), Lemma 15.17 (the
block dimension `d_B` of the vacuum), Section 15 (the vacuum product
`(s_R s_L)^(1/2) Π_0 m Π_0`).

For a vacuum of a cut on the range of its vacuum projection `Π_0 = Π_vac ⊗ Π_vac`:

* `CutStrands.vacProd_special`: the restricted host product `M = (Π_0 ⊗ Π_0) m_H Π_0` satisfies
  `M^* M = (s_R s_L)⁻¹ Π_0`, from the vacuum law of each strand and the unitary twist;
* `CutVacuumCentre.k_sq`: the scale of the product is fixed up to sign, `k² = s_R s_L`, and `k′² = (s_R s_L)⁻¹`
  (`k′_sq`), when `Π_0 ≠ 0`;
* `CutVacuumCentre.dB_eq`: the block dimension is fixed by the centre column,
  `d_B⁻¹ Π_0 = k⁴ M^* (1 ⊗ Z₀) M` with `Z₀` the separability projection of `M`, the host unit and the self-passage.

At a fine cut the vacuum projection is nonzero, so `k² = s_R s_L` (`FineCut.vacuum_k_sq`, in the form
`(RangeClosure.k s_R⁻¹ · RangeClosure.k s_L⁻¹)²` in `FineCut.vacuum_k_sq_rangeClosure`), and on the carriers
`d_B⁻¹ Π_0 = (s_R s_L)² X₀` with the carrier map `cX₀` built from the five natural matrices (`FineCut.cVacuum_dB`),
which determines `d_B` (`FineCut.vacuum_dB_unique`). The loop projection on the carriers is `s_R s_L` times the loop
projection of the unscaled product and unit (`FineCut.cLoop_eq`), so the comparison code on the carriers depends on the
vacuum only through `s_R`, `s_L` and `d_B`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Even.Record SymPlGH.Evaluation.Symmetric
open scoped Kronecker

section Abstract

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C} {R : PositiveRead D}

namespace CutStrands

variable (K : CutStrands R)

/-- The host product restricted to the vacuum, `(Π_0 ⊗ Π_0) m_H Π_0`. -/
abbrev vacProd : K.hostObj ⊗ K.hostObj ⟶ K.hostObj := (K.vacE ⊗ₘ K.vacE) ≫ K.hostMul ≫ K.vacE

/-- The vacuum projection is idempotent. -/
theorem vacE_idem : K.vacE ≫ K.vacE = K.vacE := by
  rw [tensorHom_comp_tensorHom, K.KR.mul, K.KL.mul]
  simp

/-- **The restricted host product is special up to `(s_R s_L)⁻¹`**: `M^* M = (s_R s_L)⁻¹ Π_0`. -/
theorem vacProd_special :
    D.adjoint K.vacProd ≫ K.vacProd = (((K.KR.s : ℂ))⁻¹ * ((K.KL.s : ℂ))⁻¹) • K.vacE := by
  have hadj : D.adjoint K.vacProd = K.vacE ≫ (D.adjoint K.KR.A.mul ⊗ₘ D.adjoint K.KL.A.mul) ≫
      twist K.KR.A.obj K.KL.A.obj (D.adjoint K.τ) ≫ (K.vacE ⊗ₘ K.vacE) := by
    simp only [vacProd, hostMul, D.adjoint_comp, adjoint_tensorHom', twist_adjoint, K.KR.adj, K.KL.adj,
      Category.assoc]
  have hnat : (K.vacE ⊗ₘ K.vacE) ≫ twist K.KR.A.obj K.KL.A.obj K.τ =
      twist K.KR.A.obj K.KL.A.obj K.τ ≫ ((K.KR.proj K.KR.vac ⊗ₘ K.KR.proj K.KR.vac) ⊗ₘ
        (K.KL.proj K.KL.vac ⊗ₘ K.KL.proj K.KL.vac)) :=
    twist_natural K.τ _ _ _ _ _ _ (K.τ_cov K.KR.vac K.KL.vac)
  have hee : (K.vacE ⊗ₘ K.vacE) ≫ (K.vacE ⊗ₘ K.vacE) = K.vacE ⊗ₘ K.vacE := by
    rw [tensorHom_comp_tensorHom, K.vacE_idem]
  have htw : twist K.KR.A.obj K.KL.A.obj (D.adjoint K.τ) ≫ twist K.KR.A.obj K.KL.A.obj K.τ = 𝟙 _ := by
    rw [twist_comp, K.τ_unitary, twist_id]
  have hR := K.KR.vacuum K.KR.vac
  have hL := K.KL.vacuum K.KL.vac
  calc D.adjoint K.vacProd ≫ K.vacProd
      = K.vacE ≫ (D.adjoint K.KR.A.mul ⊗ₘ D.adjoint K.KL.A.mul) ≫
          (twist K.KR.A.obj K.KL.A.obj (D.adjoint K.τ) ≫ ((K.vacE ⊗ₘ K.vacE) ≫ (K.vacE ⊗ₘ K.vacE)) ≫
            twist K.KR.A.obj K.KL.A.obj K.τ) ≫ (K.KR.A.mul ⊗ₘ K.KL.A.mul) ≫ K.vacE := by
        rw [hadj]; simp only [vacProd, hostMul, Category.assoc]
    _ = K.vacE ≫ (D.adjoint K.KR.A.mul ⊗ₘ D.adjoint K.KL.A.mul) ≫
          ((K.KR.proj K.KR.vac ⊗ₘ K.KR.proj K.KR.vac) ⊗ₘ (K.KL.proj K.KL.vac ⊗ₘ K.KL.proj K.KL.vac)) ≫
          (K.KR.A.mul ⊗ₘ K.KL.A.mul) ≫ K.vacE := by
        rw [hee, hnat, reassoc_of% htw]
    _ = K.vacE ≫ ((((K.KR.s : ℂ))⁻¹ • K.KR.proj K.KR.vac) ⊗ₘ (((K.KL.s : ℂ))⁻¹ • K.KL.proj K.KL.vac)) ≫
          K.vacE := by
        have hm : (D.adjoint K.KR.A.mul ⊗ₘ D.adjoint K.KL.A.mul) ≫
            ((K.KR.proj K.KR.vac ⊗ₘ K.KR.proj K.KR.vac) ⊗ₘ (K.KL.proj K.KL.vac ⊗ₘ K.KL.proj K.KL.vac)) ≫
            (K.KR.A.mul ⊗ₘ K.KL.A.mul) =
            (((K.KR.s : ℂ))⁻¹ • K.KR.proj K.KR.vac) ⊗ₘ (((K.KL.s : ℂ))⁻¹ • K.KL.proj K.KL.vac) := by
          rw [← Category.assoc, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
          simp only [Category.assoc]
          rw [hR, hL]
        rw [reassoc_of% hm]
    _ = _ := by
        rw [smul_tensor_smul, Linear.smul_comp, Linear.comp_smul, K.vacE_idem, K.vacE_idem]

end CutStrands

namespace CutVacuumCentre

variable {K : CutStrands R} {Cr : CutCrossingsCore K} (W : CutVacuumCentre Cr)

/-- The product of the vacuum is `k` times the vacuum product. -/
theorem mul_eq_vacProd : W.V.mul = (W.k : ℂ) • K.vacProd := by
  rw [W.mul_eq, W.e_eq]

/-- The adjoint commutes with scaling by the real scale `k`. -/
theorem adjoint_k_smul {X Y : C} (f : X ⟶ Y) : D.adjoint ((W.k : ℂ) • f) = (W.k : ℂ) • D.adjoint f := by
  rw [LinearMap.map_smulₛₗ, Complex.conj_ofReal]

/-- **The scale of the product of the vacuum is `(s_R s_L)^(1/2)` up to sign**, when the vacuum projection is
nonzero. -/
theorem k_sq (he : W.V.e ≠ 0) : (W.k : ℂ) ^ 2 = (K.KR.s : ℂ) * (K.KL.s : ℂ) := by
  have hs := W.V.special
  rw [W.mul_eq_vacProd, W.adjoint_k_smul, Linear.smul_comp, Linear.comp_smul, smul_smul, K.vacProd_special,
    smul_smul, W.e_eq] at hs
  rw [W.e_eq] at he
  have hR : (K.KR.s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr K.KR.s_pos.ne'
  have hL : (K.KL.s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr K.KL.s_pos.ne'
  have h1 : ((W.k : ℂ) * (W.k : ℂ) * (((K.KR.s : ℂ))⁻¹ * ((K.KL.s : ℂ))⁻¹) - 1) •
      (K.KR.proj K.KR.vac ⊗ₘ K.KL.proj K.KL.vac) = 0 := by
    rw [sub_smul, one_smul]
    exact sub_eq_zero.mpr hs
  have h2 := (smul_eq_zero.mp h1).resolve_right he
  rw [sub_eq_zero] at h2
  field_simp at h2
  rw [sq]
  linear_combination h2

/-- **The scale of the unit of the vacuum is `(s_R s_L)^(-1/2)` up to sign.** -/
theorem k'_sq (he : W.V.e ≠ 0) : W.k' ^ 2 = ((K.KR.s : ℂ) * (K.KL.s : ℂ))⁻¹ := by
  rw [← W.k_sq he, ← inv_pow]
  congr 1
  exact eq_inv_of_mul_eq_one_right W.k_mul

/-- **The block dimension of the vacuum is fixed by the centre column**: `d_B⁻¹ Π_0 = k⁴ M^* (1 ⊗ Z₀) M`, with
`Z₀` the separability projection of the restricted product, the host unit and the self-passage. -/
theorem dB_eq : ((W.V.dB : ℂ))⁻¹ • W.V.e = (W.k : ℂ) ^ 4 • (D.adjoint K.vacProd ≫
    (K.hostObj ◁ sepMorW D K.vacProd ((λ_ (𝟙_ C)).inv ≫ (K.KR.A.unit ⊗ₘ K.KL.A.unit)) W.V.self) ≫ K.vacProd) := by
  have hc := W.V.centre_column
  rw [W.mul_eq_vacProd, W.unit_eq, sepMorW_smul_smul, Complex.conj_ofReal, W.adjoint_k_smul,
    MonoidalLinear.whiskerLeft_smul] at hc
  simp only [Linear.smul_comp, Linear.comp_smul, smul_smul] at hc
  rw [← hc]
  congr 1
  have hk' : W.k' = ((W.k : ℂ))⁻¹ := eq_inv_of_mul_eq_one_right W.k_mul
  have hk0 : (W.k : ℂ) ≠ 0 := left_ne_zero_of_mul_eq_one W.k_mul
  rw [hk']
  field_simp

end CutVacuumCentre

/-- Scalars pass through a composite with a whiskered map in the middle. -/
theorem smul_whiskerCore {A B B' H' Z : C} (f : A ⟶ B ⊗ H') (u : B ⟶ B') (w : B' ⊗ H' ⟶ Z) (a b : ℂ) :
    f ≫ (a • (u ▷ H')) ≫ (b • w) = (a * b) • (f ≫ (u ▷ H') ≫ w) := by
  simp only [Linear.smul_comp, Linear.comp_smul, smul_smul]
  rw [mul_comm]

end Abstract

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

namespace FineCut

variable {d : FineCodeData X CR CL} (c : FineCut d)

/-- The host unit is fixed by the vacuum projection. -/
theorem cHostUnit_vac : c.cHostUnit ≫ c.cVacE = c.cHostUnit := by
  have h1 := c.opens_hostUnit.comp c.opens_vacE
  have hh := Opens.eq c.r_pos h1 c.opens_hostUnit c.vacuum.unit_vac
  exact hh

/-- The host unit is nonzero. -/
theorem cHostUnit_ne_zero : c.cHostUnit ≠ 0 := by
  intro h0
  obtain ⟨x⟩ := d.nonempty true
  obtain ⟨y⟩ := d.nonempty false
  have hm : PassedCarrier.mat c.cHostUnit = ((onesCol (FineProbeLabel S T true)) ⊗ₖ
      (onesCol (FineProbeLabel S T false))) * Coord.permMatrix (Equiv.punitProd Unit).symm := rfl
  rw [h0, Coord.mul_permMatrix] at hm
  have e := congrFun (congrFun hm (x, y)) ()
  have e' : (0 : ℂ) = 1 * 1 := e
  norm_num at e'

/-- The vacuum projection of the host is nonzero on the carriers. -/
theorem cVacE_ne_zero : c.cVacE ≠ 0 := by
  intro h0
  apply c.cHostUnit_ne_zero
  rw [← c.cHostUnit_vac, h0, Limits.comp_zero]

/-- The vacuum projection of the host is nonzero. -/
theorem vacuum_e_ne_zero : c.vacuum.V.e ≠ 0 := by
  intro h0
  apply c.cVacE_ne_zero
  have h1 : c.Op (0 : c.strands.hostObj ⟶ c.strands.hostObj) c.cVacE := by
    have hh := c.opens_vacE
    rw [h0] at hh
    exact hh
  have hh := Opens.eq c.r_pos h1 Opens.zero rfl
  exact hh

/-- **The scale of the product of the vacuum of a fine cut**: `k² = s_R s_L`. -/
theorem vacuum_k_sq : (c.vacuum.k : ℂ) ^ 2 = (c.strands.KR.s : ℂ) * (c.strands.KL.s : ℂ) :=
  c.vacuum.k_sq c.vacuum_e_ne_zero
/-- **The scale of the unit of the vacuum of a fine cut**: `k′² = (s_R s_L)⁻¹`. -/
theorem vacuum_k'_sq : c.vacuum.k' ^ 2 = ((c.strands.KR.s : ℂ) * (c.strands.KL.s : ℂ))⁻¹ :=
  c.vacuum.k'_sq c.vacuum_e_ne_zero


/-! ### The block dimension on the carriers -/

/-- The host product restricted to the vacuum on the carriers. -/
def cVacProd : c.cHost ⊗ c.cHost ⟶ c.cHost := (c.cVacE ⊗ₘ c.cVacE) ≫ c.cHostMul ≫ c.cVacE

/-- The self-passage of the vacuum on the carriers. -/
def cSelf : c.cHost ⊗ c.cHost ⟶ c.cHost ⊗ c.cHost := (c.cVacE ⊗ₘ c.cVacE) ≫ c.cHostCable ≫ (c.cVacE ⊗ₘ c.cVacE)

/-- The separability projection of the restricted product, the host unit and the self-passage, on the carriers. -/
def cZ0 : c.cHost ⟶ c.cHost :=
  (λ_ c.cHost).inv ≫ ((c.cHostUnit ≫ PassedCarrier.adj c.cVacProd) ▷ c.cHost) ≫ (α_ c.cHost c.cHost c.cHost).hom ≫
    (c.cHost ◁ (c.cSelf ≫ c.cVacProd)) ≫ c.cVacProd

/-- The centre column of the unscaled vacuum on the carriers, `M^* (1 ⊗ Z₀) M`. -/
def cX0 : c.cHost ⟶ c.cHost := PassedCarrier.adj c.cVacProd ≫ (c.cHost ◁ c.cZ0) ≫ c.cVacProd

/-- The vacuum product opens to the carrier map `cVacProd`. -/
theorem opens_vacProd : c.Op c.strands.vacProd c.cVacProd := by
  have hh := (c.opens_vacE.tensor c.opens_vacE).comp (c.opens_hostMul.comp c.opens_vacE)
  rw [c.vacuum.e_eq] at hh
  exact hh

/-- The self map of the vacuum opens to the carrier map `cSelf`. -/
theorem opens_self : c.Op c.vacuum.V.self c.cSelf := by
  rw [c.vacuum.self_eq]
  have hh := (c.opens_vacE.tensor c.opens_vacE).comp (c.opens_hostCable.comp (c.opens_vacE.tensor c.opens_vacE))
  exact hh

/-- The separated vacuum product at the units opens to the carrier map `cZ0`. -/
theorem opens_Z0 : c.Op (sepMorW (d.fineDagger c.R c.hV c.hp c.pass) c.strands.vacProd
    ((λ_ (𝟙_ _)).inv ≫ (c.strands.KR.A.unit ⊗ₘ c.strands.KL.A.unit)) c.vacuum.V.self) c.cZ0 := by
  unfold sepMorW
  have h1 := (c.opens_hostUnit.comp c.opens_vacProd.adjoint).whiskerRight c.strands.hostObj
  have h2 := (c.opens_self.comp c.opens_vacProd).whiskerLeft c.strands.hostObj
  have hh := (Opens.leftUnitor_inv c.strands.hostObj).comp (h1.comp ((Opens.associator _ _ _).comp
    (h2.comp c.opens_vacProd)))
  exact hh

/-- The adjoint vacuum product followed by the separated vacuum product at the units opens to the carrier map `cX0`.
-/
theorem opens_X0 : c.Op ((d.fineDagger c.R c.hV c.hp c.pass).adjoint c.strands.vacProd ≫
    (c.strands.hostObj ◁ sepMorW (d.fineDagger c.R c.hV c.hp c.pass) c.strands.vacProd
      ((λ_ (𝟙_ _)).inv ≫ (c.strands.KR.A.unit ⊗ₘ c.strands.KL.A.unit)) c.vacuum.V.self) ≫ c.strands.vacProd)
    c.cX0 := by
  have hh := c.opens_vacProd.adjoint.comp ((c.opens_Z0.whiskerLeft c.strands.hostObj).comp c.opens_vacProd)
  exact hh

/-- **The block dimension of the vacuum of a fine cut on the carriers**: `d_B⁻¹ Π_0 = (s_R s_L)² X₀`. -/
theorem cVacuum_dB : ((c.vacuum.V.dB : ℂ))⁻¹ • c.cVacE =
    ((c.strands.KR.s : ℂ) * (c.strands.KL.s : ℂ)) ^ 2 • c.cX0 := by
  have h1 := c.opens_vacE.smul ((c.vacuum.V.dB : ℂ))⁻¹
  have h2 := c.opens_X0.smul ((c.vacuum.k : ℂ) ^ 4)
  have hh : ((c.vacuum.V.dB : ℂ))⁻¹ • c.cVacE = ((c.vacuum.k : ℂ) ^ 4) • c.cX0 :=
    Opens.eq c.r_pos h1 h2 c.vacuum.dB_eq
  rw [hh, show (c.vacuum.k : ℂ) ^ 4 = ((c.vacuum.k : ℂ) ^ 2) ^ 2 by ring, c.vacuum_k_sq]

/-- **The block dimension of the vacuum of a fine cut is the unique real number with the centre column on the
carriers.** -/
theorem vacuum_dB_unique {δ : ℝ}
    (h : ((δ : ℂ))⁻¹ • c.cVacE = ((c.strands.KR.s : ℂ) * (c.strands.KL.s : ℂ)) ^ 2 • c.cX0) :
    δ = c.vacuum.V.dB := by
  have e : (((δ : ℂ))⁻¹ - ((c.vacuum.V.dB : ℂ))⁻¹) • c.cVacE = 0 := by
    rw [sub_smul, h, c.cVacuum_dB, sub_self]
  have e2 := (smul_eq_zero.mp e).resolve_right c.cVacE_ne_zero
  rw [sub_eq_zero, _root_.inv_inj] at e2
  exact_mod_cast e2

/-! ### The loop projection on the carriers through the unscaled vacuum -/

/-- The loop projection of the unscaled restricted product and host unit on the carriers. -/
def cLoop0 : c.cHost ⟶ c.cHost :=
  (λ_ c.cHost).inv ≫ ((c.cHostUnit ≫ PassedCarrier.adj c.cVacProd) ▷ c.cHost) ≫ (α_ c.cHost c.cHost c.cHost).hom ≫
    (c.cHost ◁ (c.cCutPass ≫ ((𝟙 c.cHost ⊗ₘ c.cVacE) ≫ c.cHostMul))) ≫ ((c.cVacE ⊗ₘ 𝟙 c.cHost) ≫ c.cHostMul)

/-- **The loop projection on the carriers is `s_R s_L` times the loop projection of the unscaled vacuum.** -/
theorem cLoop_eq : c.cLoop = ((c.strands.KR.s : ℂ) * (c.strands.KL.s : ℂ)) • c.cLoop0 := by
  have hk : c.vacuum.k' * (c.vacuum.k : ℂ) = 1 := by rw [mul_comm]; exact c.vacuum.k_mul
  have hv : c.cVMul = (c.vacuum.k : ℂ) • c.cVacProd := rfl
  unfold FineCut.cLoop FineCut.cLoop0 FineCut.cVUnit FineCut.cCutRight FineCut.cCutLeft
  rw [hv, PassedCarrier.adj_smul, Complex.star_def, Complex.conj_ofReal]
  simp only [Linear.smul_comp, Linear.comp_smul, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
    smul_smul]
  have hc := smul_whiskerCore (λ_ c.cHost).inv (c.cHostUnit ≫ PassedCarrier.adj c.cVacProd)
    ((α_ c.cHost c.cHost c.cHost).hom ≫ (c.cHost ◁ (c.cCutPass ≫ ((𝟙 c.cHost ⊗ₘ c.cVacE) ≫ c.cHostMul))) ≫
      ((c.cVacE ⊗ₘ 𝟙 c.cHost) ≫ c.cHostMul)) ((c.vacuum.k : ℂ) * c.vacuum.k') ((c.vacuum.k : ℂ) * c.vacuum.k)
  refine hc.trans ?_
  congr 1
  have hk2 : (c.vacuum.k : ℂ) * c.vacuum.k' = 1 := c.vacuum.k_mul
  rw [← c.vacuum_k_sq]
  linear_combination (c.vacuum.k : ℂ) ^ 2 * hk2

end FineCut

end SymPlGH.Evaluation.Odd.Fine
