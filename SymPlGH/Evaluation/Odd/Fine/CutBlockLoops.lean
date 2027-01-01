module

public import SymPlGH.Evaluation.Odd.Fine.CutHostCable
public import SymPlGH.Evaluation.Odd.Structure.CrossedLoopsRangeBimodules

@[expose] public section

attribute [local simp] Function.swap

/-!
# The loops of the pieces of the host at a cut (Lemma 15.17)

Lemma 15.17 and its proof: for a dagger B-bimodule X, with the unitary passage c of B
through X natural for the actions, unit and product and braided with the self-passage, the crossed
centralizer L(X) is the equalizer of lambda and kappa := rho c, the left and the converted right
actions, and its actual orthogonal projection Pi is the crossed action of the separability cup of B;
the loop projection taken on the whole host makes the projection onto L actual before any
individual cut, for the whole vacuum with its Z controls (`Structure/CrossedLoopsCentre`).

At a cut `K` with crossings `Cr`, with `P` the vacuum projection, `μ` the host product and `c` the host
cable (`Fine/CutHostCable`):

* `CutVacuumCentre Cr`: the vacuum on the range of `P` (`RangeCentre`), its product and unit the host
  product and unit restricted to the vacuum and normalised by `k` and `k'` with `k k' = 1`, its
  self-passage the host cable restricted to the vacuum.
* `CutVacuumCentre.HostCut`: a self-adjoint projection `Q` of the host kept by the vacuum acting on
  either side and passed by the host cable; the grade projections (`hostCut_proj`) and the identity
  (`hostCut_id`) are such.
* `CutVacuumCentre.bimodule`: the range of such a `Q` as a bimodule over the vacuum (`RangeBimodule`),
  the two actions `k (P ⊗ Q) μ` and `k (Q ⊗ P) μ`, the passage `(P ⊗ Q) c`. Its laws come from the
  Frobenius laws and the grades of the host and from the laws of the host cable.
* `piece g`, the grade `g` of the host, and `whole`, the whole host. Their loop projections, matched Z
  controls and descent maps on the host are `RangeBimodule.loopProjH`, `zMatchH` and `descentH`, with the
  identities of Lemma 15.17 for the whole vacuum (`Structure/CrossedLoopsRangeBimodules`); the loop
  projection of `whole` is the projection of the last sentence of Lemma 15.17. Crossed centrality reads
  `(P ⊗ f) μ = (P ⊗ f) c μ` (`bimodule_comp_loopProjH_eq_iff`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory SymPlGH SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Symmetric

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C} {R : PositiveRead D}

attribute [local instance] StrandComponent.positionGroup

section TensorMoves

variable {A A' B B' Z Z' : C}

/-- A right whiskering followed by a tensor product is a tensor product. -/
theorem whiskerRight_comp_tensor (f : A ⟶ B) (p : B ⟶ B') (q : Z ⟶ Z') :
    (f ▷ Z) ≫ (p ⊗ₘ q) = (f ≫ p) ⊗ₘ q := by
  rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]

/-- A left whiskering followed by a tensor product is a tensor product. -/
theorem whiskerLeft_comp_tensor (f : A ⟶ B) (p : Z ⟶ Z') (q : B ⟶ B') :
    (Z ◁ f) ≫ (p ⊗ₘ q) = p ⊗ₘ (f ≫ q) := by
  rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]

/-- A tensor product followed by a right whiskering is a tensor product. -/
theorem tensor_comp_whiskerRight (p : A ⟶ B) (q : Z ⟶ Z') (f : B ⟶ B') :
    (p ⊗ₘ q) ≫ (f ▷ Z') = (p ≫ f) ⊗ₘ q := by
  rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]

/-- A tensor product followed by a left whiskering is a tensor product. -/
theorem tensor_comp_whiskerLeft (p : A ⟶ A') (q : Z ⟶ B) (f : B ⟶ B') :
    (p ⊗ₘ q) ≫ (A' ◁ f) = p ⊗ₘ (q ≫ f) := by
  rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]

end TensorMoves

namespace CutStrands

variable (K : CutStrands R)

/-- The grade projections of the host are idempotent. -/
theorem hostProj_idem (g : K.KR.ι × K.KL.ι) : K.hostProj g ≫ K.hostProj g = K.hostProj g := by
  have h : K.hostProj g ≫ K.hostProj g = if g = g then K.hostProj g else 0 := K.host.orth g g
  simpa using h

/-- The grade projections of the host are self-adjoint. -/
theorem hostProj_adjoint (g : K.KR.ι × K.KL.ι) : D.adjoint (K.hostProj g) = K.hostProj g :=
  K.host.adj g

/-- The host multiplication maps grades `a` and `b` into grade `a + b`. -/
theorem hostProj_fusion (a b : K.KR.ι × K.KL.ι) :
    (K.hostProj a ⊗ₘ K.hostProj b) ≫ K.hostMul ≫ K.hostProj (a + b) =
      (K.hostProj a ⊗ₘ K.hostProj b) ≫ K.hostMul :=
  K.host.fusion a b

/-- The grade zero projection of the host is the tensor of the vacuum projections. -/
theorem hostProj_zero : K.hostProj 0 = K.KR.proj K.KR.vac ⊗ₘ K.KL.proj K.KL.vac := by
  unfold hostProj
  rw [Prod.fst_zero, Prod.snd_zero, K.KR.positionGroup_spec.1, K.KL.positionGroup_spec.1]

/-- The host unit lies in grade zero. -/
theorem hostUnit_proj_zero : ((λ_ (𝟙_ C)).inv ≫ (K.KR.A.unit ⊗ₘ K.KL.A.unit)) ≫ K.hostProj 0 =
    (λ_ (𝟙_ C)).inv ≫ (K.KR.A.unit ⊗ₘ K.KL.A.unit) :=
  K.host.unit_zero

end CutStrands

/-- **The vacuum of a cut on the range of its vacuum projection** (Lemma 15.17): a vacuum
with its centre projection on the host (`RangeCentre`) whose projection is the vacuum projection, whose
product and unit are the host product and unit restricted to the vacuum and normalised by `k` and `k'`
with `k k' = 1`, and whose self-passage is the host cable restricted to the vacuum. -/
structure CutVacuumCentre {K : CutStrands R} (Cr : CutCrossingsCore K) where
  V : RangeCentre D K.hostObj
  k : ℝ
  k' : ℂ
  k_mul : (k : ℂ) * k' = 1
  e_eq : V.e = K.KR.proj K.KR.vac ⊗ₘ K.KL.proj K.KL.vac
  mul_eq : V.mul = (k : ℂ) • ((V.e ⊗ₘ V.e) ≫ K.hostMul ≫ V.e)
  unit_eq : V.unit = k' • ((λ_ (𝟙_ C)).inv ≫ (K.KR.A.unit ⊗ₘ K.KL.A.unit))
  self_eq : V.self = (V.e ⊗ₘ V.e) ≫ Cr.hostCable ≫ (V.e ⊗ₘ V.e)

namespace CutVacuumCentre

variable {K : CutStrands R} {Cr : CutCrossingsCore K} (W : CutVacuumCentre Cr)

/-- The vacuum projection is the grade zero projection of the host. -/
theorem e_proj_zero : W.V.e = K.hostProj 0 := by
  rw [W.e_eq, K.hostProj_zero]

/-- The host unit lies in the vacuum. -/
theorem unit_vac : ((λ_ (𝟙_ C)).inv ≫ (K.KR.A.unit ⊗ₘ K.KL.A.unit)) ≫ W.V.e =
    (λ_ (𝟙_ C)).inv ≫ (K.KR.A.unit ⊗ₘ K.KL.A.unit) := by
  rw [W.e_proj_zero]
  exact K.hostUnit_proj_zero

/-- Multiplying a grade `g` piece by the vacuum on the left stays in grade `g`. -/
theorem vac_mul_proj (g : K.KR.ι × K.KL.ι) :
    (W.V.e ⊗ₘ K.hostProj g) ≫ K.hostMul ≫ K.hostProj g = (W.V.e ⊗ₘ K.hostProj g) ≫ K.hostMul := by
  have h := K.hostProj_fusion 0 g
  rw [zero_add] at h
  rw [W.e_proj_zero]
  exact h

/-- Multiplying a grade `g` piece by the vacuum on the right stays in grade `g`. -/
theorem proj_mul_vac (g : K.KR.ι × K.KL.ι) :
    (K.hostProj g ⊗ₘ W.V.e) ≫ K.hostMul ≫ K.hostProj g = (K.hostProj g ⊗ₘ W.V.e) ≫ K.hostMul := by
  have h := K.hostProj_fusion g 0
  rw [add_zero] at h
  rw [W.e_proj_zero]
  exact h

/-- The vacuum is closed under the host multiplication. -/
theorem vac_mul_vac : (W.V.e ⊗ₘ W.V.e) ≫ K.hostMul ≫ W.V.e = (W.V.e ⊗ₘ W.V.e) ≫ K.hostMul := by
  have h := W.vac_mul_proj 0
  rwa [← W.e_proj_zero] at h

/-- The host cable passes the vacuum projection. -/
theorem cable_passing_vac :
    (W.V.e ▷ K.hostObj) ≫ Cr.hostCable = Cr.hostCable ≫ (K.hostObj ◁ W.V.e) := by
  rw [W.e_eq]
  exact Cr.hostCable_passing_vac

/-- The vacuum passing the piece of grade `g`: `(P ⊗ Π_g) c = c (Π_g ⊗ P)`. -/
theorem vac_proj_cable (g : K.KR.ι × K.KL.ι) :
    (W.V.e ⊗ₘ K.hostProj g) ≫ Cr.hostCable = Cr.hostCable ≫ (K.hostProj g ⊗ₘ W.V.e) := by
  rw [MonoidalCategory.tensorHom_def, Category.assoc, Cr.hostCable_passed_proj, ← Category.assoc,
    W.cable_passing_vac, Category.assoc, MonoidalCategory.whisker_exchange,
    ← MonoidalCategory.tensorHom_def]

/-- The host cable commutes with the vacuum projection on both factors. -/
theorem vac_vac_cable :
    (W.V.e ⊗ₘ W.V.e) ≫ Cr.hostCable = Cr.hostCable ≫ (W.V.e ⊗ₘ W.V.e) := by
  have h := W.vac_proj_cable 0
  rwa [← W.e_proj_zero] at h

/-- The vacuum projection is idempotent. -/
theorem vac_idem : W.V.e ≫ W.V.e = W.V.e := W.V.e_idem

/-- The vacuum projection is self-adjoint. -/
theorem vac_adjoint : D.adjoint W.V.e = W.V.e := W.V.e_adj

/-- The cup of the host restricted to the vacuum on its first leg is restricted on both. -/
theorem cup_vac_left : (((λ_ (𝟙_ C)).inv ≫ (K.KR.A.unit ⊗ₘ K.KL.A.unit)) ≫ D.adjoint K.hostMul) ≫
      (W.V.e ▷ K.hostObj) =
    (((λ_ (𝟙_ C)).inv ≫ (K.KR.A.unit ⊗ₘ K.KL.A.unit)) ≫ D.adjoint K.hostMul) ≫
      (W.V.e ⊗ₘ W.V.e) := by
  have h : K.host.cup ≫ (K.host.proj 0 ▷ K.host.H) = K.host.cup ≫ (K.host.proj 0 ⊗ₘ K.host.proj 0) := by
    rw [← MonoidalCategory.tensorHom_id, ← K.host.sum, CategoryTheory.tensor_sum, Preadditive.comp_sum,
      Finset.sum_eq_single 0]
    · intro a _ ha
      exact K.host.cup_proj_zero (fun h => ha (by simpa using h))
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [W.e_proj_zero]
  exact h

/-- The cup of the host restricted to the vacuum on its second leg is restricted on both. -/
theorem cup_vac_right : (((λ_ (𝟙_ C)).inv ≫ (K.KR.A.unit ⊗ₘ K.KL.A.unit)) ≫ D.adjoint K.hostMul) ≫
      (K.hostObj ◁ W.V.e) =
    (((λ_ (𝟙_ C)).inv ≫ (K.KR.A.unit ⊗ₘ K.KL.A.unit)) ≫ D.adjoint K.hostMul) ≫
      (W.V.e ⊗ₘ W.V.e) := by
  have h := K.host.cup_proj_sym 0
  rw [neg_zero] at h
  rw [W.e_proj_zero]
  exact h.symm

/-- The vacuum acting on the left keeps the grades: `(P ⊗ 1) μ Π_g = (P ⊗ Π_g) μ`. -/
theorem vac_one_mul_proj (g : K.KR.ι × K.KL.ι) :
    (W.V.e ▷ K.hostObj) ≫ K.hostMul ≫ K.hostProj g = (W.V.e ⊗ₘ K.hostProj g) ≫ K.hostMul := by
  have hsum : ∑ b, K.hostProj b = 𝟙 K.hostObj := K.host.sum
  rw [← MonoidalCategory.tensorHom_id, ← hsum, CategoryTheory.tensor_sum, Preadditive.sum_comp,
    Finset.sum_eq_single g]
  · rw [W.vac_mul_proj]
  · intro b _ hb
    have ho : K.hostProj b ≫ K.hostProj g = 0 := by
      have h : K.hostProj b ≫ K.hostProj g = if b = g then K.hostProj b else 0 := K.host.orth b g
      rw [ite_eq_right hb] at h
      exact h
    calc (W.V.e ⊗ₘ K.hostProj b) ≫ K.hostMul ≫ K.hostProj g
        = ((W.V.e ⊗ₘ K.hostProj b) ≫ K.hostMul ≫ K.hostProj b) ≫ K.hostProj g := by
          rw [W.vac_mul_proj, Category.assoc]
      _ = 0 := by
          rw [Category.assoc, Category.assoc, ho, Limits.comp_zero, Limits.comp_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The vacuum acting on the right keeps the grades: `(1 ⊗ P) μ Π_g = (Π_g ⊗ P) μ`. -/
theorem one_vac_mul_proj (g : K.KR.ι × K.KL.ι) :
    (K.hostObj ◁ W.V.e) ≫ K.hostMul ≫ K.hostProj g = (K.hostProj g ⊗ₘ W.V.e) ≫ K.hostMul := by
  have hsum : ∑ b, K.hostProj b = 𝟙 K.hostObj := K.host.sum
  rw [← MonoidalCategory.id_tensorHom, ← hsum, CategoryTheory.sum_tensor, Preadditive.sum_comp,
    Finset.sum_eq_single g]
  · rw [W.proj_mul_vac]
  · intro b _ hb
    have ho : K.hostProj b ≫ K.hostProj g = 0 := by
      have h : K.hostProj b ≫ K.hostProj g = if b = g then K.hostProj b else 0 := K.host.orth b g
      rw [ite_eq_right hb] at h
      exact h
    calc (K.hostProj b ⊗ₘ W.V.e) ≫ K.hostMul ≫ K.hostProj g
        = ((K.hostProj b ⊗ₘ W.V.e) ≫ K.hostMul ≫ K.hostProj b) ≫ K.hostProj g := by
          rw [W.proj_mul_vac, Category.assoc]
      _ = 0 := by
          rw [Category.assoc, Category.assoc, ho, Limits.comp_zero, Limits.comp_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The vacuum multiplication is `k` times the host multiplication cut to the vacuum. -/
theorem vac_mul_eq : W.V.mul = (W.k : ℂ) • ((W.V.e ⊗ₘ W.V.e) ≫ K.hostMul) := by
  rw [W.mul_eq, W.vac_mul_vac]

/-- The scalars `k'` and `k` are inverse. -/
theorem k_mul' : W.k' * (W.k : ℂ) = 1 := by
  rw [mul_comm]; exact W.k_mul

/-- The scalar `k` is real. -/
theorem conj_k : (starRingEnd ℂ) (W.k : ℂ) = W.k := Complex.conj_ofReal _

/-- The cup of the vacuum `η m^*` is the cup of the host restricted to the vacuum. -/
theorem vac_cup : W.V.unit ≫ D.adjoint W.V.mul =
    ((λ_ (𝟙_ C)).inv ≫ (K.KR.A.unit ⊗ₘ K.KL.A.unit)) ≫ D.adjoint K.hostMul ≫ (W.V.e ⊗ₘ W.V.e) := by
  rw [W.unit_eq, W.vac_mul_eq, map_smulₛₗ, W.conj_k, D.adjoint_comp, adjoint_tensorHom',
    W.vac_adjoint, Linear.smul_comp, Linear.comp_smul, smul_smul, W.k_mul', one_smul, Category.assoc]

/-- The self-passage of the vacuum is the host cable followed by the vacuum projections. -/
theorem self_eq_out : W.V.self = Cr.hostCable ≫ (W.V.e ⊗ₘ W.V.e) := by
  rw [W.self_eq, ← Category.assoc, W.vac_vac_cable, Category.assoc, tensorHom_comp_tensorHom,
    W.vac_idem]

/-- The self-passage of the vacuum is the vacuum projections followed by the host cable. -/
theorem self_eq_in : W.V.self = (W.V.e ⊗ₘ W.V.e) ≫ Cr.hostCable := by
  rw [W.self_eq_out, W.vac_vac_cable]

/-! #### Cuts of the host -/

/-- **A cut of the host kept by the vacuum**: a self-adjoint projection `Q` of the host that the vacuum
keeps acting on either side, `(P ⊗ 1) μ Q = (P ⊗ Q) μ` and `(1 ⊗ P) μ Q = (Q ⊗ P) μ`, and that the host
cable passes, `(1 ⊗ Q) c = c (Q ⊗ 1)`: a grade projection (`hostCut_proj`) or the identity
(`hostCut_id`). -/
structure HostCut (Q : K.hostObj ⟶ K.hostObj) : Prop where
  idem : Q ≫ Q = Q
  adj : D.adjoint Q = Q
  vac_left : (W.V.e ▷ K.hostObj) ≫ K.hostMul ≫ Q = (W.V.e ⊗ₘ Q) ≫ K.hostMul
  vac_right : (K.hostObj ◁ W.V.e) ≫ K.hostMul ≫ Q = (Q ⊗ₘ W.V.e) ≫ K.hostMul
  passed : (K.hostObj ◁ Q) ≫ Cr.hostCable = Cr.hostCable ≫ (Q ▷ K.hostObj)

/-- The grade projections are cuts of the host. -/
theorem hostCut_proj (g : K.KR.ι × K.KL.ι) : W.HostCut (K.hostProj g) :=
  ⟨K.hostProj_idem g, K.hostProj_adjoint g, W.vac_one_mul_proj g, W.one_vac_mul_proj g,
    Cr.hostCable_passed_proj g⟩

/-- The identity is a cut of the host. -/
theorem hostCut_id : W.HostCut (𝟙 K.hostObj) :=
  ⟨Category.id_comp _, D.adjoint_id _,
    by rw [Category.comp_id, MonoidalCategory.tensorHom_id],
    by rw [Category.comp_id, MonoidalCategory.id_tensorHom],
    by rw [MonoidalCategory.whiskerLeft_id, MonoidalCategory.id_whiskerRight, Category.id_comp,
      Category.comp_id]⟩

namespace HostCut

variable {W} {Q : K.hostObj ⟶ K.hostObj} (hQ : W.HostCut Q)
include hQ

/-- The vacuum times a host cut `Q` lies in `Q`. -/
theorem vac_mul : (W.V.e ⊗ₘ Q) ≫ K.hostMul ≫ Q = (W.V.e ⊗ₘ Q) ≫ K.hostMul := by
  have h : W.V.e ⊗ₘ Q = (K.hostObj ◁ Q) ≫ (W.V.e ▷ K.hostObj) := MonoidalCategory.tensorHom_def' _ _
  calc (W.V.e ⊗ₘ Q) ≫ K.hostMul ≫ Q
      = (K.hostObj ◁ Q) ≫ (W.V.e ▷ K.hostObj) ≫ K.hostMul ≫ Q := by rw [h, Category.assoc]
    _ = (K.hostObj ◁ Q) ≫ (W.V.e ⊗ₘ Q) ≫ K.hostMul := by rw [hQ.vac_left]
    _ = (W.V.e ⊗ₘ Q) ≫ K.hostMul := by rw [← Category.assoc, whiskerLeft_comp_tensor, hQ.idem]

/-- A host cut `Q` times the vacuum lies in `Q`. -/
theorem mul_vac : (Q ⊗ₘ W.V.e) ≫ K.hostMul ≫ Q = (Q ⊗ₘ W.V.e) ≫ K.hostMul := by
  have h : Q ⊗ₘ W.V.e = (Q ▷ K.hostObj) ≫ (K.hostObj ◁ W.V.e) := MonoidalCategory.tensorHom_def _ _
  calc (Q ⊗ₘ W.V.e) ≫ K.hostMul ≫ Q
      = (Q ▷ K.hostObj) ≫ (K.hostObj ◁ W.V.e) ≫ K.hostMul ≫ Q := by rw [h, Category.assoc]
    _ = (Q ▷ K.hostObj) ≫ (Q ⊗ₘ W.V.e) ≫ K.hostMul := by rw [hQ.vac_right]
    _ = (Q ⊗ₘ W.V.e) ≫ K.hostMul := by rw [← Category.assoc, whiskerRight_comp_tensor, hQ.idem]

/-- The vacuum passing the cut: `(P ⊗ Q) c = c (Q ⊗ P)`. -/
theorem vac_cable : (W.V.e ⊗ₘ Q) ≫ Cr.hostCable = Cr.hostCable ≫ (Q ⊗ₘ W.V.e) := by
  rw [MonoidalCategory.tensorHom_def, Category.assoc, hQ.passed, ← Category.assoc,
    W.cable_passing_vac, Category.assoc, MonoidalCategory.whisker_exchange,
    ← MonoidalCategory.tensorHom_def]

/-- `e ⊗ Q` is idempotent. -/
theorem vac_tensor_idem : (W.V.e ⊗ₘ Q) ≫ (W.V.e ⊗ₘ Q) = W.V.e ⊗ₘ Q := by
  rw [tensorHom_comp_tensorHom, W.vac_idem, hQ.idem]

/-- `Q ⊗ e` is idempotent. -/
theorem tensor_vac_idem : (Q ⊗ₘ W.V.e) ≫ (Q ⊗ₘ W.V.e) = Q ⊗ₘ W.V.e := by
  rw [tensorHom_comp_tensorHom, W.vac_idem, hQ.idem]

/-- The cut on the passed strand moves through the host cable on the last two strands. -/
theorem cable_whiskerLeft (X : K.hostObj ⟶ K.hostObj) :
    (K.hostObj ◁ Cr.hostCable) ≫ (α_ K.hostObj K.hostObj K.hostObj).inv ≫
        ((X ⊗ₘ Q) ▷ K.hostObj) =
      (X ⊗ₘ (K.hostObj ◁ Q)) ≫ (K.hostObj ◁ Cr.hostCable) ≫
        (α_ K.hostObj K.hostObj K.hostObj).inv := by
  rw [← MonoidalCategory.tensorHom_id, ← MonoidalCategory.associator_inv_naturality,
    ← Category.assoc, whiskerLeft_comp_tensor, MonoidalCategory.tensorHom_id,
    ← hQ.passed, ← tensor_comp_whiskerLeft, Category.assoc]

end HostCut

/-! #### The bimodule of a cut -/

/-- The left action on a cut `Q`: `k (P ⊗ Q) μ`. -/
def cutLeft (Q : K.hostObj ⟶ K.hostObj) : K.hostObj ⊗ K.hostObj ⟶ K.hostObj :=
  (W.k : ℂ) • ((W.V.e ⊗ₘ Q) ≫ K.hostMul)

/-- The right action on a cut `Q`: `k (Q ⊗ P) μ`. -/
def cutRight (Q : K.hostObj ⟶ K.hostObj) : K.hostObj ⊗ K.hostObj ⟶ K.hostObj :=
  (W.k : ℂ) • ((Q ⊗ₘ W.V.e) ≫ K.hostMul)

/-- The passage of the vacuum through a cut `Q`: `(P ⊗ Q) c`. -/
def cutPass (Q : K.hostObj ⟶ K.hostObj) : K.hostObj ⊗ K.hostObj ⟶ K.hostObj ⊗ K.hostObj :=
  (W.V.e ⊗ₘ Q) ≫ Cr.hostCable

variable {Q : K.hostObj ⟶ K.hostObj}

/-- The left action on a host cut is supported. -/
theorem cutLeft_supp (hQ : W.HostCut Q) : (W.V.e ⊗ₘ Q) ≫ W.cutLeft Q ≫ Q = W.cutLeft Q := by
  unfold cutLeft
  rw [Linear.smul_comp, Linear.comp_smul, Category.assoc, ← Category.assoc _ (W.V.e ⊗ₘ Q),
    hQ.vac_tensor_idem, hQ.vac_mul]

/-- The right action on a host cut is supported. -/
theorem cutRight_supp (hQ : W.HostCut Q) : (Q ⊗ₘ W.V.e) ≫ W.cutRight Q ≫ Q = W.cutRight Q := by
  unfold cutRight
  rw [Linear.smul_comp, Linear.comp_smul, Category.assoc, ← Category.assoc _ (Q ⊗ₘ W.V.e),
    hQ.tensor_vac_idem, hQ.mul_vac]

/-- The passage of a host cut is the host cable followed by `Q ⊗ e`. -/
theorem cutPass_eq (hQ : W.HostCut Q) : W.cutPass Q = Cr.hostCable ≫ (Q ⊗ₘ W.V.e) :=
  hQ.vac_cable

/-- The passage of a host cut is supported. -/
theorem cutPass_supp (hQ : W.HostCut Q) :
    (W.V.e ⊗ₘ Q) ≫ W.cutPass Q ≫ (Q ⊗ₘ W.V.e) = W.cutPass Q := by
  rw [W.cutPass_eq hQ, Category.assoc, hQ.tensor_vac_idem, ← W.cutPass_eq hQ]
  unfold cutPass
  rw [← Category.assoc, hQ.vac_tensor_idem]

/-! #### The laws of the actions -/

/-- The left action on a host cut is associative. -/
theorem cut_left_assoc (hQ : W.HostCut Q) :
    (W.V.mul ▷ K.hostObj) ≫ W.cutLeft Q =
      (α_ K.hostObj K.hostObj K.hostObj).hom ≫ (K.hostObj ◁ W.cutLeft Q) ≫ W.cutLeft Q := by
  have hL : (((W.V.e ⊗ₘ W.V.e) ≫ K.hostMul) ▷ K.hostObj) ≫ (W.V.e ⊗ₘ Q) ≫ K.hostMul =
      ((W.V.e ⊗ₘ W.V.e) ⊗ₘ Q) ≫ (α_ K.hostObj K.hostObj K.hostObj).hom ≫
        (K.hostObj ◁ K.hostMul) ≫ K.hostMul := by
    rw [← Category.assoc, whiskerRight_comp_tensor, Category.assoc, W.vac_mul_vac,
      ← tensor_comp_whiskerRight, Category.assoc, Cr.hostMul_assoc]
  have hR : (α_ K.hostObj K.hostObj K.hostObj).hom ≫
      (K.hostObj ◁ ((W.V.e ⊗ₘ Q) ≫ K.hostMul)) ≫ (W.V.e ⊗ₘ Q) ≫ K.hostMul =
      ((W.V.e ⊗ₘ W.V.e) ⊗ₘ Q) ≫ (α_ K.hostObj K.hostObj K.hostObj).hom ≫
        (K.hostObj ◁ K.hostMul) ≫ K.hostMul := by
    rw [← Category.assoc (K.hostObj ◁ _), whiskerLeft_comp_tensor, Category.assoc, hQ.vac_mul,
      ← tensor_comp_whiskerLeft, Category.assoc, ← Category.assoc (α_ _ _ _).hom,
      ← MonoidalCategory.associator_naturality, Category.assoc]
  unfold cutLeft
  rw [W.vac_mul_eq]
  simp only [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
    Linear.comp_smul, smul_smul]
  rw [hL, hR]

/-- The left action on a host cut is unital. -/
theorem cut_left_unit :
    (λ_ K.hostObj).inv ≫ (W.V.unit ▷ K.hostObj) ≫ W.cutLeft Q = Q := by
  have core : (λ_ K.hostObj).inv ≫
      (((λ_ (𝟙_ C)).inv ≫ (K.KR.A.unit ⊗ₘ K.KL.A.unit)) ▷ K.hostObj) ≫
        (W.V.e ⊗ₘ Q) ≫ K.hostMul = Q := by
    rw [← Category.assoc (_ ▷ K.hostObj), whiskerRight_comp_tensor, W.unit_vac,
      MonoidalCategory.tensorHom_def', ← Category.assoc, ← Category.assoc,
      ← MonoidalCategory.leftUnitor_inv_naturality, Category.assoc, Category.assoc, Cr.hostUnit_mul,
      Category.comp_id]
  unfold cutLeft
  rw [W.unit_eq]
  simp only [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul, smul_smul]
  rw [core]
  simp [W.k_mul]

/-- The right action on a host cut is associative. -/
theorem cut_right_assoc (hQ : W.HostCut Q) :
    (K.hostObj ◁ W.V.mul) ≫ W.cutRight Q =
      (α_ K.hostObj K.hostObj K.hostObj).inv ≫ (W.cutRight Q ▷ K.hostObj) ≫ W.cutRight Q := by
  have hL : (K.hostObj ◁ ((W.V.e ⊗ₘ W.V.e) ≫ K.hostMul)) ≫ (Q ⊗ₘ W.V.e) ≫ K.hostMul =
      (Q ⊗ₘ (W.V.e ⊗ₘ W.V.e)) ≫ (α_ K.hostObj K.hostObj K.hostObj).inv ≫
        (K.hostMul ▷ K.hostObj) ≫ K.hostMul := by
    rw [← Category.assoc, whiskerLeft_comp_tensor, Category.assoc, W.vac_mul_vac,
      ← tensor_comp_whiskerLeft, Category.assoc, Cr.hostMul_assoc']
  have hR : (α_ K.hostObj K.hostObj K.hostObj).inv ≫
      (((Q ⊗ₘ W.V.e) ≫ K.hostMul) ▷ K.hostObj) ≫ (Q ⊗ₘ W.V.e) ≫ K.hostMul =
      (Q ⊗ₘ (W.V.e ⊗ₘ W.V.e)) ≫ (α_ K.hostObj K.hostObj K.hostObj).inv ≫
        (K.hostMul ▷ K.hostObj) ≫ K.hostMul := by
    rw [← Category.assoc (_ ▷ K.hostObj), whiskerRight_comp_tensor, Category.assoc, hQ.mul_vac,
      ← tensor_comp_whiskerRight, Category.assoc, ← Category.assoc (α_ _ _ _).inv,
      ← MonoidalCategory.associator_inv_naturality, Category.assoc]
  unfold cutRight
  rw [W.vac_mul_eq]
  simp only [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
    Linear.comp_smul, smul_smul]
  rw [hL, hR]

/-- The right action on a host cut is unital. -/
theorem cut_right_unit :
    (ρ_ K.hostObj).inv ≫ (K.hostObj ◁ W.V.unit) ≫ W.cutRight Q = Q := by
  have core : (ρ_ K.hostObj).inv ≫
      (K.hostObj ◁ ((λ_ (𝟙_ C)).inv ≫ (K.KR.A.unit ⊗ₘ K.KL.A.unit))) ≫
        (Q ⊗ₘ W.V.e) ≫ K.hostMul = Q := by
    rw [← Category.assoc (K.hostObj ◁ _), whiskerLeft_comp_tensor, W.unit_vac,
      MonoidalCategory.tensorHom_def, ← Category.assoc, ← Category.assoc,
      ← MonoidalCategory.rightUnitor_inv_naturality, Category.assoc, Category.assoc, Cr.hostMul_unit,
      Category.comp_id]
  unfold cutRight
  rw [W.unit_eq]
  simp only [MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, smul_smul]
  rw [core]
  simp [W.k_mul]

/-- The left and right actions of the vacuum on a host cut commute. -/
theorem cut_commute (hQ : W.HostCut Q) :
    (α_ K.hostObj K.hostObj K.hostObj).inv ≫ (W.cutLeft Q ▷ K.hostObj) ≫ W.cutRight Q =
      (K.hostObj ◁ W.cutRight Q) ≫ W.cutLeft Q := by
  have hL : (α_ K.hostObj K.hostObj K.hostObj).inv ≫
      (((W.V.e ⊗ₘ Q) ≫ K.hostMul) ▷ K.hostObj) ≫ (Q ⊗ₘ W.V.e) ≫ K.hostMul =
      (W.V.e ⊗ₘ (Q ⊗ₘ W.V.e)) ≫ (α_ K.hostObj K.hostObj K.hostObj).inv ≫
        (K.hostMul ▷ K.hostObj) ≫ K.hostMul := by
    rw [← Category.assoc (_ ▷ K.hostObj), whiskerRight_comp_tensor, Category.assoc, hQ.vac_mul,
      ← tensor_comp_whiskerRight, Category.assoc, ← Category.assoc (α_ _ _ _).inv,
      ← MonoidalCategory.associator_inv_naturality, Category.assoc]
  have hR : (K.hostObj ◁ ((Q ⊗ₘ W.V.e) ≫ K.hostMul)) ≫ (W.V.e ⊗ₘ Q) ≫
      K.hostMul = (W.V.e ⊗ₘ (Q ⊗ₘ W.V.e)) ≫ (α_ K.hostObj K.hostObj K.hostObj).inv ≫
        (K.hostMul ▷ K.hostObj) ≫ K.hostMul := by
    rw [← Category.assoc, whiskerLeft_comp_tensor, Category.assoc, hQ.mul_vac,
      ← tensor_comp_whiskerLeft, Category.assoc, Cr.hostMul_assoc']
  unfold cutLeft cutRight
  simp only [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
    Linear.comp_smul, smul_smul]
  rw [hL, hR]

/-! #### The adjoints of the actions -/

/-- The adjoint left action on a host cut is the comultiplied vacuum unit on the first factor
    followed by the associator and the left action. -/
theorem cut_left_adjoint (hQ : W.HostCut Q) :
    D.adjoint (W.cutLeft Q) = (λ_ K.hostObj).inv ≫ ((W.V.unit ≫ D.adjoint W.V.mul) ▷ K.hostObj) ≫
      (α_ K.hostObj K.hostObj K.hostObj).hom ≫ (K.hostObj ◁ W.cutLeft Q) := by
  have core : D.adjoint K.hostMul ≫ (W.V.e ⊗ₘ Q) = (λ_ K.hostObj).inv ≫
      ((((λ_ (𝟙_ C)).inv ≫ (K.KR.A.unit ⊗ₘ K.KL.A.unit)) ≫ D.adjoint K.hostMul ≫
        (W.V.e ⊗ₘ W.V.e)) ▷ K.hostObj) ≫ (α_ K.hostObj K.hostObj K.hostObj).hom ≫
      (K.hostObj ◁ ((W.V.e ⊗ₘ Q) ≫ K.hostMul)) := by
    calc D.adjoint K.hostMul ≫ (W.V.e ⊗ₘ Q)
        = ((λ_ K.hostObj).inv ≫ ((((λ_ (𝟙_ C)).inv ≫ (K.KR.A.unit ⊗ₘ K.KL.A.unit)) ≫
            D.adjoint K.hostMul) ▷ K.hostObj) ≫ (α_ K.hostObj K.hostObj K.hostObj).hom ≫
            (K.hostObj ◁ K.hostMul)) ≫ (W.V.e ⊗ₘ Q) := by
          rw [Cr.hostMul_adjoint_left]
      _ = (λ_ K.hostObj).inv ≫ ((((λ_ (𝟙_ C)).inv ≫ (K.KR.A.unit ⊗ₘ K.KL.A.unit)) ≫
            D.adjoint K.hostMul) ▷ K.hostObj) ≫ (α_ K.hostObj K.hostObj K.hostObj).hom ≫
            ((K.hostObj ◁ K.hostMul) ≫ (W.V.e ▷ K.hostObj)) ≫ (K.hostObj ◁ Q) := by
          rw [MonoidalCategory.tensorHom_def W.V.e Q]; simp only [Category.assoc]
      _ = (λ_ K.hostObj).inv ≫ ((((λ_ (𝟙_ C)).inv ≫ (K.KR.A.unit ⊗ₘ K.KL.A.unit)) ≫
            D.adjoint K.hostMul) ▷ K.hostObj) ≫ (α_ K.hostObj K.hostObj K.hostObj).hom ≫
            ((W.V.e ▷ (K.hostObj ⊗ K.hostObj)) ≫ (K.hostObj ◁ K.hostMul)) ≫
            (K.hostObj ◁ Q) := by
          rw [MonoidalCategory.whisker_exchange]
      _ = 𝟙 _ ⊗≫ (((((λ_ (𝟙_ C)).inv ≫ (K.KR.A.unit ⊗ₘ K.KL.A.unit)) ≫ D.adjoint K.hostMul) ≫
            (W.V.e ▷ K.hostObj)) ▷ K.hostObj) ⊗≫ (K.hostObj ◁ (K.hostMul ≫ Q)) := by
          monoidal
      _ = 𝟙 _ ⊗≫ (((((λ_ (𝟙_ C)).inv ≫ (K.KR.A.unit ⊗ₘ K.KL.A.unit)) ≫ D.adjoint K.hostMul) ≫
            (W.V.e ⊗ₘ W.V.e)) ▷ K.hostObj) ⊗≫ (K.hostObj ◁ (K.hostMul ≫ Q)) := by
          rw [W.cup_vac_left]
      _ = 𝟙 _ ⊗≫ ((((((λ_ (𝟙_ C)).inv ≫ (K.KR.A.unit ⊗ₘ K.KL.A.unit)) ≫ D.adjoint K.hostMul) ≫
            (W.V.e ⊗ₘ W.V.e)) ≫ (K.hostObj ◁ W.V.e)) ▷ K.hostObj) ⊗≫
            (K.hostObj ◁ (K.hostMul ≫ Q)) := by
          rw [Category.assoc (((λ_ (𝟙_ C)).inv ≫ (K.KR.A.unit ⊗ₘ K.KL.A.unit)) ≫
            D.adjoint K.hostMul), tensor_comp_whiskerLeft, W.vac_idem]
      _ = 𝟙 _ ⊗≫ (((((λ_ (𝟙_ C)).inv ≫ (K.KR.A.unit ⊗ₘ K.KL.A.unit)) ≫ D.adjoint K.hostMul) ≫
            (W.V.e ⊗ₘ W.V.e)) ▷ K.hostObj) ⊗≫
            (K.hostObj ◁ ((W.V.e ▷ K.hostObj) ≫ K.hostMul ≫ Q)) := by
          monoidal
      _ = _ := by
          rw [hQ.vac_left]; monoidal
  unfold cutLeft
  rw [W.vac_cup, map_smulₛₗ, W.conj_k, D.adjoint_comp, adjoint_tensorHom', W.vac_adjoint,
    hQ.adj, core, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul, Linear.comp_smul,
    Linear.comp_smul]

/-- The adjoint right action on a host cut is the comultiplied vacuum unit on the second factor
    followed by the inverse associator and the right action. -/
theorem cut_right_adjoint (hQ : W.HostCut Q) :
    D.adjoint (W.cutRight Q) = (ρ_ K.hostObj).inv ≫ (K.hostObj ◁ (W.V.unit ≫ D.adjoint W.V.mul)) ≫
      (α_ K.hostObj K.hostObj K.hostObj).inv ≫ (W.cutRight Q ▷ K.hostObj) := by
  have core : D.adjoint K.hostMul ≫ (Q ⊗ₘ W.V.e) = (ρ_ K.hostObj).inv ≫
      (K.hostObj ◁ (((λ_ (𝟙_ C)).inv ≫ (K.KR.A.unit ⊗ₘ K.KL.A.unit)) ≫ D.adjoint K.hostMul ≫
        (W.V.e ⊗ₘ W.V.e))) ≫ (α_ K.hostObj K.hostObj K.hostObj).inv ≫
      (((Q ⊗ₘ W.V.e) ≫ K.hostMul) ▷ K.hostObj) := by
    calc D.adjoint K.hostMul ≫ (Q ⊗ₘ W.V.e)
        = ((ρ_ K.hostObj).inv ≫ (K.hostObj ◁ (((λ_ (𝟙_ C)).inv ≫ (K.KR.A.unit ⊗ₘ K.KL.A.unit)) ≫
            D.adjoint K.hostMul)) ≫ (α_ K.hostObj K.hostObj K.hostObj).inv ≫
            (K.hostMul ▷ K.hostObj)) ≫ (Q ⊗ₘ W.V.e) := by
          rw [Cr.hostMul_adjoint_right]
      _ = (ρ_ K.hostObj).inv ≫ (K.hostObj ◁ (((λ_ (𝟙_ C)).inv ≫ (K.KR.A.unit ⊗ₘ K.KL.A.unit)) ≫
            D.adjoint K.hostMul)) ≫ (α_ K.hostObj K.hostObj K.hostObj).inv ≫
            ((K.hostMul ▷ K.hostObj) ≫ (K.hostObj ◁ W.V.e)) ≫ (Q ▷ K.hostObj) := by
          rw [MonoidalCategory.tensorHom_def' Q W.V.e]; simp only [Category.assoc]
      _ = (ρ_ K.hostObj).inv ≫ (K.hostObj ◁ (((λ_ (𝟙_ C)).inv ≫ (K.KR.A.unit ⊗ₘ K.KL.A.unit)) ≫
            D.adjoint K.hostMul)) ≫ (α_ K.hostObj K.hostObj K.hostObj).inv ≫
            (((K.hostObj ⊗ K.hostObj) ◁ W.V.e) ≫ (K.hostMul ▷ K.hostObj)) ≫
            (Q ▷ K.hostObj) := by
          rw [← MonoidalCategory.whisker_exchange]
      _ = 𝟙 _ ⊗≫ (K.hostObj ◁ ((((λ_ (𝟙_ C)).inv ≫ (K.KR.A.unit ⊗ₘ K.KL.A.unit)) ≫
            D.adjoint K.hostMul) ≫ (K.hostObj ◁ W.V.e))) ⊗≫ ((K.hostMul ≫ Q) ▷ K.hostObj) := by
          monoidal
      _ = 𝟙 _ ⊗≫ (K.hostObj ◁ ((((λ_ (𝟙_ C)).inv ≫ (K.KR.A.unit ⊗ₘ K.KL.A.unit)) ≫
            D.adjoint K.hostMul) ≫ (W.V.e ⊗ₘ W.V.e))) ⊗≫ ((K.hostMul ≫ Q) ▷ K.hostObj) := by
          rw [W.cup_vac_right]
      _ = 𝟙 _ ⊗≫ (K.hostObj ◁ (((((λ_ (𝟙_ C)).inv ≫ (K.KR.A.unit ⊗ₘ K.KL.A.unit)) ≫
            D.adjoint K.hostMul) ≫ (W.V.e ⊗ₘ W.V.e)) ≫ (W.V.e ▷ K.hostObj))) ⊗≫
            ((K.hostMul ≫ Q) ▷ K.hostObj) := by
          rw [Category.assoc (((λ_ (𝟙_ C)).inv ≫ (K.KR.A.unit ⊗ₘ K.KL.A.unit)) ≫
            D.adjoint K.hostMul), tensor_comp_whiskerRight, W.vac_idem]
      _ = 𝟙 _ ⊗≫ (K.hostObj ◁ ((((λ_ (𝟙_ C)).inv ≫ (K.KR.A.unit ⊗ₘ K.KL.A.unit)) ≫
            D.adjoint K.hostMul) ≫ (W.V.e ⊗ₘ W.V.e))) ⊗≫
            (((K.hostObj ◁ W.V.e) ≫ K.hostMul ≫ Q) ▷ K.hostObj) := by
          monoidal
      _ = _ := by
          rw [hQ.vac_right]; monoidal
  unfold cutRight
  rw [W.vac_cup, map_smulₛₗ, W.conj_k, D.adjoint_comp, adjoint_tensorHom', W.vac_adjoint,
    hQ.adj, core, MonoidalLinear.smul_whiskerRight, Linear.comp_smul, Linear.comp_smul,
    Linear.comp_smul]

/-! #### The passage -/

/-- The passage of a host cut is a partial isometry with source `e ⊗ Q`. -/
theorem cut_pass_unitary (hQ : W.HostCut Q) :
    W.cutPass Q ≫ D.adjoint (W.cutPass Q) = W.V.e ⊗ₘ Q := by
  unfold cutPass
  rw [D.adjoint_comp, adjoint_tensorHom', W.vac_adjoint, hQ.adj, Category.assoc,
    ← Category.assoc Cr.hostCable, Cr.hostCable_unitary', Category.id_comp, hQ.vac_tensor_idem]

/-- The passage of a host cut is a partial isometry with range `Q ⊗ e`. -/
theorem cut_pass_unitary' (hQ : W.HostCut Q) :
    D.adjoint (W.cutPass Q) ≫ W.cutPass Q = Q ⊗ₘ W.V.e := by
  unfold cutPass
  rw [D.adjoint_comp, adjoint_tensorHom', W.vac_adjoint, hQ.adj, Category.assoc,
    ← Category.assoc (W.V.e ⊗ₘ Q), hQ.vac_tensor_idem, hQ.vac_cable, ← Category.assoc,
    Cr.hostCable_unitary, Category.id_comp]

/-- The passage of a host cut moves the unit across. -/
theorem cut_pass_unit :
    (λ_ K.hostObj).inv ≫ (W.V.unit ▷ K.hostObj) ≫ W.cutPass Q =
      Q ≫ (ρ_ K.hostObj).inv ≫ (K.hostObj ◁ W.V.unit) := by
  have core : (λ_ K.hostObj).inv ≫
      (((λ_ (𝟙_ C)).inv ≫ (K.KR.A.unit ⊗ₘ K.KL.A.unit)) ▷ K.hostObj) ≫
        (W.V.e ⊗ₘ Q) ≫ Cr.hostCable =
      Q ≫ (ρ_ K.hostObj).inv ≫
        (K.hostObj ◁ ((λ_ (𝟙_ C)).inv ≫ (K.KR.A.unit ⊗ₘ K.KL.A.unit))) := by
    rw [← Category.assoc (_ ▷ K.hostObj), whiskerRight_comp_tensor, W.unit_vac,
      MonoidalCategory.tensorHom_def', ← Category.assoc, ← Category.assoc,
      ← MonoidalCategory.leftUnitor_inv_naturality, Category.assoc, Category.assoc,
      Cr.hostCable_passing_unit]
  unfold cutPass
  rw [W.unit_eq]
  simp only [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
    Linear.comp_smul]
  rw [core]

/-! #### The passage past three strands -/

/-- The vacuum projection on the passing strand moves through the host cable on the first two
strands. -/
theorem cable_whiskerRight_vac (X : K.hostObj ⟶ K.hostObj) :
    (Cr.hostCable ▷ K.hostObj) ≫ (α_ K.hostObj K.hostObj K.hostObj).hom ≫
        (K.hostObj ◁ (W.V.e ⊗ₘ X)) =
      ((W.V.e ▷ K.hostObj) ⊗ₘ X) ≫ (Cr.hostCable ▷ K.hostObj) ≫
        (α_ K.hostObj K.hostObj K.hostObj).hom := by
  rw [← MonoidalCategory.id_tensorHom, ← MonoidalCategory.associator_naturality, ← Category.assoc,
    whiskerRight_comp_tensor, MonoidalCategory.id_tensorHom, ← W.cable_passing_vac,
    ← tensor_comp_whiskerRight, Category.assoc]

/-- Two vacuum strands passing one strand: the projections move through. -/
theorem cable_pair_proj (X : K.hostObj ⟶ K.hostObj)
    (hX : (W.V.e ⊗ₘ X) ≫ Cr.hostCable = Cr.hostCable ≫ (X ⊗ₘ W.V.e)) :
    ((W.V.e ⊗ₘ W.V.e) ⊗ₘ X) ≫ (α_ K.hostObj K.hostObj K.hostObj).hom ≫
        (K.hostObj ◁ Cr.hostCable) ≫ (α_ K.hostObj K.hostObj K.hostObj).inv ≫
        (Cr.hostCable ▷ K.hostObj) ≫ (α_ K.hostObj K.hostObj K.hostObj).hom =
      (α_ K.hostObj K.hostObj K.hostObj).hom ≫ (K.hostObj ◁ Cr.hostCable) ≫
        (α_ K.hostObj K.hostObj K.hostObj).inv ≫ (Cr.hostCable ▷ K.hostObj) ≫
        (α_ K.hostObj K.hostObj K.hostObj).hom ≫ (X ⊗ₘ (W.V.e ⊗ₘ W.V.e)) := by
  rw [MonoidalCategory.associator_naturality_assoc, ← Category.assoc (W.V.e ⊗ₘ (W.V.e ⊗ₘ X)),
    tensor_comp_whiskerLeft, hX, ← whiskerLeft_comp_tensor, Category.assoc,
    MonoidalCategory.associator_inv_naturality_assoc, ← Category.assoc ((W.V.e ⊗ₘ X) ⊗ₘ W.V.e),
    tensor_comp_whiskerRight, hX, ← whiskerRight_comp_tensor, Category.assoc,
    MonoidalCategory.associator_naturality]

/-- One vacuum strand passing two strands: the projections move through. -/
theorem proj_cable_pair (A B : K.hostObj ⟶ K.hostObj)
    (hA : (W.V.e ⊗ₘ A) ≫ Cr.hostCable = Cr.hostCable ≫ (A ⊗ₘ W.V.e))
    (hB : (W.V.e ⊗ₘ B) ≫ Cr.hostCable = Cr.hostCable ≫ (B ⊗ₘ W.V.e)) :
    (W.V.e ⊗ₘ (A ⊗ₘ B)) ≫ (α_ K.hostObj K.hostObj K.hostObj).inv ≫
        (Cr.hostCable ▷ K.hostObj) ≫ (α_ K.hostObj K.hostObj K.hostObj).hom ≫
        (K.hostObj ◁ Cr.hostCable) ≫ (α_ K.hostObj K.hostObj K.hostObj).inv =
      (α_ K.hostObj K.hostObj K.hostObj).inv ≫ (Cr.hostCable ▷ K.hostObj) ≫
        (α_ K.hostObj K.hostObj K.hostObj).hom ≫ (K.hostObj ◁ Cr.hostCable) ≫
        (α_ K.hostObj K.hostObj K.hostObj).inv ≫ ((A ⊗ₘ B) ⊗ₘ W.V.e) := by
  rw [MonoidalCategory.associator_inv_naturality_assoc, ← Category.assoc ((W.V.e ⊗ₘ A) ⊗ₘ B),
    tensor_comp_whiskerRight, hA, ← whiskerRight_comp_tensor, Category.assoc,
    MonoidalCategory.associator_naturality_assoc, ← Category.assoc (A ⊗ₘ (W.V.e ⊗ₘ B)),
    tensor_comp_whiskerLeft, hB, ← whiskerLeft_comp_tensor, Category.assoc,
    MonoidalCategory.associator_inv_naturality]

/-- Commuting a pair of cables past a host cut. -/
theorem cable_pair_tail (hQ : W.HostCut Q) :
    ((W.V.e ⊗ₘ W.V.e) ⊗ₘ Q) ≫ (α_ K.hostObj K.hostObj K.hostObj).hom ≫
        (K.hostObj ◁ Cr.hostCable) ≫ (α_ K.hostObj K.hostObj K.hostObj).inv ≫
        (Cr.hostCable ▷ K.hostObj) ≫ (α_ K.hostObj K.hostObj K.hostObj).hom ≫
        (K.hostObj ◁ (W.V.e ⊗ₘ W.V.e)) =
      ((W.V.e ⊗ₘ W.V.e) ⊗ₘ Q) ≫ (α_ K.hostObj K.hostObj K.hostObj).hom ≫
        (K.hostObj ◁ Cr.hostCable) ≫ (α_ K.hostObj K.hostObj K.hostObj).inv ≫
        (Cr.hostCable ▷ K.hostObj) ≫ (α_ K.hostObj K.hostObj K.hostObj).hom := by
  rw [reassoc_of% (W.cable_pair_proj Q hQ.vac_cable), W.cable_pair_proj Q hQ.vac_cable,
    tensor_comp_whiskerLeft, tensorHom_comp_tensorHom, W.vac_idem]

/-- Commuting a pair of cables past two passing idempotents. -/
theorem proj_cable_pair_tail (A B : K.hostObj ⟶ K.hostObj) (hA' : A ≫ A = A) (hB' : B ≫ B = B)
    (hA : (W.V.e ⊗ₘ A) ≫ Cr.hostCable = Cr.hostCable ≫ (A ⊗ₘ W.V.e))
    (hB : (W.V.e ⊗ₘ B) ≫ Cr.hostCable = Cr.hostCable ≫ (B ⊗ₘ W.V.e)) :
    (W.V.e ⊗ₘ (A ⊗ₘ B)) ≫ (α_ K.hostObj K.hostObj K.hostObj).inv ≫
        (Cr.hostCable ▷ K.hostObj) ≫ (α_ K.hostObj K.hostObj K.hostObj).hom ≫
        (K.hostObj ◁ Cr.hostCable) ≫ (α_ K.hostObj K.hostObj K.hostObj).inv ≫
        ((A ⊗ₘ B) ▷ K.hostObj) =
      (W.V.e ⊗ₘ (A ⊗ₘ B)) ≫ (α_ K.hostObj K.hostObj K.hostObj).inv ≫
        (Cr.hostCable ▷ K.hostObj) ≫ (α_ K.hostObj K.hostObj K.hostObj).hom ≫
        (K.hostObj ◁ Cr.hostCable) ≫ (α_ K.hostObj K.hostObj K.hostObj).inv := by
  rw [reassoc_of% (W.proj_cable_pair A B hA hB), W.proj_cable_pair A B hA hB,
    tensor_comp_whiskerRight, tensorHom_comp_tensorHom, hA', hB']

/-- The vacuum passes the cut and then a second vacuum strand passes it: the projections move to
the input. -/
theorem cutPass_pair (hQ : W.HostCut Q) :
    (α_ K.hostObj K.hostObj K.hostObj).hom ≫ (K.hostObj ◁ W.cutPass Q) ≫
        (α_ K.hostObj K.hostObj K.hostObj).inv ≫ (W.cutPass Q ▷ K.hostObj) ≫
        (α_ K.hostObj K.hostObj K.hostObj).hom =
      ((W.V.e ⊗ₘ W.V.e) ⊗ₘ Q) ≫ (α_ K.hostObj K.hostObj K.hostObj).hom ≫
        (K.hostObj ◁ Cr.hostCable) ≫ (α_ K.hostObj K.hostObj K.hostObj).inv ≫
        (Cr.hostCable ▷ K.hostObj) ≫ (α_ K.hostObj K.hostObj K.hostObj).hom := by
  have h1 : (K.hostObj ◁ (W.V.e ⊗ₘ Q)) ≫ (W.V.e ⊗ₘ (K.hostObj ◁ Q)) =
      W.V.e ⊗ₘ (W.V.e ⊗ₘ Q) := by
    rw [whiskerLeft_comp_tensor, tensor_comp_whiskerLeft, hQ.idem]
  unfold cutPass
  rw [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.comp_whiskerRight]
  simp only [Category.assoc]
  rw [reassoc_of% (hQ.cable_whiskerLeft W.V.e), reassoc_of% h1,
    ← MonoidalCategory.associator_naturality_assoc]

/-- The self-passage of the vacuum followed by the passage of its second strand through the cut. -/
theorem self_cutPass :
    (α_ K.hostObj K.hostObj K.hostObj).inv ≫ (W.V.self ▷ K.hostObj) ≫
        (α_ K.hostObj K.hostObj K.hostObj).hom ≫ (K.hostObj ◁ W.cutPass Q) ≫
        (α_ K.hostObj K.hostObj K.hostObj).inv =
      (W.V.e ⊗ₘ (W.V.e ⊗ₘ Q)) ≫ (α_ K.hostObj K.hostObj K.hostObj).inv ≫
        (Cr.hostCable ▷ K.hostObj) ≫ (α_ K.hostObj K.hostObj K.hostObj).hom ≫
        (K.hostObj ◁ Cr.hostCable) ≫ (α_ K.hostObj K.hostObj K.hostObj).inv := by
  have h1 : ((W.V.e ⊗ₘ W.V.e) ▷ K.hostObj) ≫ ((W.V.e ▷ K.hostObj) ⊗ₘ Q) =
      (W.V.e ⊗ₘ W.V.e) ⊗ₘ Q := by
    rw [whiskerRight_comp_tensor, tensor_comp_whiskerRight, W.vac_idem]
  rw [W.self_eq_in]
  unfold cutPass
  rw [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.comp_whiskerRight]
  simp only [Category.assoc]
  rw [reassoc_of% (W.cable_whiskerRight_vac Q), reassoc_of% h1,
    ← MonoidalCategory.associator_inv_naturality_assoc]

/-- The passage of the vacuum through the cut followed by the self-passage of the vacuum. -/
theorem cutPass_self :
    (α_ K.hostObj K.hostObj K.hostObj).inv ≫ (W.cutPass Q ▷ K.hostObj) ≫
        (α_ K.hostObj K.hostObj K.hostObj).hom ≫ (K.hostObj ◁ W.V.self) ≫
        (α_ K.hostObj K.hostObj K.hostObj).inv =
      (W.V.e ⊗ₘ (Q ⊗ₘ W.V.e)) ≫ (α_ K.hostObj K.hostObj K.hostObj).inv ≫
        (Cr.hostCable ▷ K.hostObj) ≫ (α_ K.hostObj K.hostObj K.hostObj).hom ≫
        (K.hostObj ◁ Cr.hostCable) ≫ (α_ K.hostObj K.hostObj K.hostObj).inv := by
  have h1 : ((W.V.e ⊗ₘ Q) ▷ K.hostObj) ≫ ((W.V.e ▷ K.hostObj) ⊗ₘ W.V.e) =
      (W.V.e ⊗ₘ Q) ⊗ₘ W.V.e := by
    rw [whiskerRight_comp_tensor, tensor_comp_whiskerRight, W.vac_idem]
  rw [W.self_eq_in]
  unfold cutPass
  rw [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.comp_whiskerRight]
  simp only [Category.assoc]
  rw [reassoc_of% (W.cable_whiskerRight_vac W.V.e), reassoc_of% h1,
    ← MonoidalCategory.associator_inv_naturality_assoc]

/-- The passage of a host cut is natural for the vacuum multiplication. -/
theorem cut_pass_mul (hQ : W.HostCut Q) :
    (W.V.mul ▷ K.hostObj) ≫ W.cutPass Q =
      (α_ K.hostObj K.hostObj K.hostObj).hom ≫ (K.hostObj ◁ W.cutPass Q) ≫
        (α_ K.hostObj K.hostObj K.hostObj).inv ≫ (W.cutPass Q ▷ K.hostObj) ≫
        (α_ K.hostObj K.hostObj K.hostObj).hom ≫ (K.hostObj ◁ W.V.mul) := by
  have lhs : (((W.V.e ⊗ₘ W.V.e) ≫ K.hostMul) ▷ K.hostObj) ≫ (W.V.e ⊗ₘ Q) ≫
      Cr.hostCable = ((W.V.e ⊗ₘ W.V.e) ⊗ₘ Q) ≫ (α_ K.hostObj K.hostObj K.hostObj).hom ≫
        (K.hostObj ◁ Cr.hostCable) ≫ (α_ K.hostObj K.hostObj K.hostObj).inv ≫
        (Cr.hostCable ▷ K.hostObj) ≫ (α_ K.hostObj K.hostObj K.hostObj).hom ≫
        (K.hostObj ◁ K.hostMul) := by
    rw [← Category.assoc (_ ▷ K.hostObj), whiskerRight_comp_tensor, Category.assoc, W.vac_mul_vac,
      ← tensor_comp_whiskerRight, Category.assoc, Cr.hostCable_passing_mul]
  rw [reassoc_of% (W.cutPass_pair hQ), W.vac_mul_eq]
  unfold cutPass
  simp only [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
    Linear.comp_smul]
  rw [lhs, MonoidalCategory.whiskerLeft_comp, reassoc_of% (W.cable_pair_tail hQ)]

/-- The passage of a host cut against the left action. -/
theorem cut_pass_left (hQ : W.HostCut Q) :
    (K.hostObj ◁ W.cutLeft Q) ≫ W.cutPass Q =
      (α_ K.hostObj K.hostObj K.hostObj).inv ≫ (W.V.self ▷ K.hostObj) ≫
        (α_ K.hostObj K.hostObj K.hostObj).hom ≫ (K.hostObj ◁ W.cutPass Q) ≫
        (α_ K.hostObj K.hostObj K.hostObj).inv ≫ (W.cutLeft Q ▷ K.hostObj) := by
  have lhs : (K.hostObj ◁ ((W.V.e ⊗ₘ Q) ≫ K.hostMul)) ≫ (W.V.e ⊗ₘ Q) ≫
      Cr.hostCable = (W.V.e ⊗ₘ (W.V.e ⊗ₘ Q)) ≫ (α_ K.hostObj K.hostObj K.hostObj).inv ≫
        (Cr.hostCable ▷ K.hostObj) ≫ (α_ K.hostObj K.hostObj K.hostObj).hom ≫
        (K.hostObj ◁ Cr.hostCable) ≫ (α_ K.hostObj K.hostObj K.hostObj).inv ≫
        (K.hostMul ▷ K.hostObj) := by
    rw [← Category.assoc (K.hostObj ◁ _), whiskerLeft_comp_tensor, Category.assoc, hQ.vac_mul,
      ← tensor_comp_whiskerLeft, Category.assoc, Cr.hostCable_passed_mul]
  rw [reassoc_of% W.self_cutPass]
  unfold cutLeft cutPass
  simp only [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
    Linear.comp_smul]
  rw [lhs, MonoidalCategory.comp_whiskerRight,
    reassoc_of% (W.proj_cable_pair_tail W.V.e Q W.vac_idem hQ.idem W.vac_vac_cable hQ.vac_cable)]

/-- The passage of a host cut against the right action. -/
theorem cut_pass_right (hQ : W.HostCut Q) :
    (K.hostObj ◁ W.cutRight Q) ≫ W.cutPass Q =
      (α_ K.hostObj K.hostObj K.hostObj).inv ≫ (W.cutPass Q ▷ K.hostObj) ≫
        (α_ K.hostObj K.hostObj K.hostObj).hom ≫ (K.hostObj ◁ W.V.self) ≫
        (α_ K.hostObj K.hostObj K.hostObj).inv ≫ (W.cutRight Q ▷ K.hostObj) := by
  have lhs : (K.hostObj ◁ ((Q ⊗ₘ W.V.e) ≫ K.hostMul)) ≫ (W.V.e ⊗ₘ Q) ≫
      Cr.hostCable = (W.V.e ⊗ₘ (Q ⊗ₘ W.V.e)) ≫ (α_ K.hostObj K.hostObj K.hostObj).inv ≫
        (Cr.hostCable ▷ K.hostObj) ≫ (α_ K.hostObj K.hostObj K.hostObj).hom ≫
        (K.hostObj ◁ Cr.hostCable) ≫ (α_ K.hostObj K.hostObj K.hostObj).inv ≫
        (K.hostMul ▷ K.hostObj) := by
    rw [← Category.assoc (K.hostObj ◁ _), whiskerLeft_comp_tensor, Category.assoc, hQ.mul_vac,
      ← tensor_comp_whiskerLeft, Category.assoc, Cr.hostCable_passed_mul]
  rw [reassoc_of% W.cutPass_self]
  unfold cutRight cutPass
  simp only [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
    Linear.comp_smul]
  rw [lhs, MonoidalCategory.comp_whiskerRight,
    reassoc_of% (W.proj_cable_pair_tail Q W.V.e hQ.idem W.vac_idem hQ.vac_cable W.vac_vac_cable)]

/-- The passage of a host cut satisfies the braid relation with the self-crossing. -/
theorem cut_pass_braid (hQ : W.HostCut Q) :
    (W.V.self ▷ K.hostObj) ≫ (α_ K.hostObj K.hostObj K.hostObj).hom ≫ (K.hostObj ◁ W.cutPass Q) ≫
        (α_ K.hostObj K.hostObj K.hostObj).inv ≫ (W.cutPass Q ▷ K.hostObj) ≫
        (α_ K.hostObj K.hostObj K.hostObj).hom =
      (α_ K.hostObj K.hostObj K.hostObj).hom ≫ (K.hostObj ◁ W.cutPass Q) ≫
        (α_ K.hostObj K.hostObj K.hostObj).inv ≫ (W.cutPass Q ▷ K.hostObj) ≫
        (α_ K.hostObj K.hostObj K.hostObj).hom ≫ (K.hostObj ◁ W.V.self) := by
  have hself : (W.V.self ▷ K.hostObj) ≫ ((W.V.e ⊗ₘ W.V.e) ⊗ₘ Q) =
      ((W.V.e ⊗ₘ W.V.e) ⊗ₘ Q) ≫ (Cr.hostCable ▷ K.hostObj) := by
    rw [W.self_eq_out, whiskerRight_comp_tensor, Category.assoc, tensorHom_comp_tensorHom, W.vac_idem,
      ← W.vac_vac_cable, ← tensor_comp_whiskerRight]
  rw [W.cutPass_pair hQ, reassoc_of% (W.cutPass_pair hQ), reassoc_of% hself, Cr.hostCable_braid,
    W.self_eq_in, MonoidalCategory.whiskerLeft_comp, reassoc_of% (W.cable_pair_tail hQ)]

/-! #### The bimodules -/

/-- **The range of a cut of the host as a bimodule over the vacuum** (Lemma 15.17): the actions
`k (P ⊗ Q) μ` and `k (Q ⊗ P) μ`, the passage `(P ⊗ Q) c` of the vacuum through it. -/
def bimodule (hQ : W.HostCut Q) : RangeBimodule W.V.toRangePassage K.hostObj where
  q := Q
  q_idem := hQ.idem
  q_adj := hQ.adj
  left := W.cutLeft Q
  left_supp := W.cutLeft_supp hQ
  right := W.cutRight Q
  right_supp := W.cutRight_supp hQ
  pass := W.cutPass Q
  pass_supp := W.cutPass_supp hQ
  left_assoc := W.cut_left_assoc hQ
  left_unit := W.cut_left_unit
  right_assoc := W.cut_right_assoc hQ
  right_unit := W.cut_right_unit
  commute := W.cut_commute hQ
  left_adjoint := W.cut_left_adjoint hQ
  right_adjoint := W.cut_right_adjoint hQ
  pass_unitary := W.cut_pass_unitary hQ
  pass_unitary' := W.cut_pass_unitary' hQ
  pass_mul := W.cut_pass_mul hQ
  pass_unit := W.cut_pass_unit
  pass_left := W.cut_pass_left hQ
  pass_right := W.cut_pass_right hQ
  pass_braid := W.cut_pass_braid hQ

/-- The projection of the bimodule of a host cut is the cut. -/
@[simp] theorem bimodule_q (hQ : W.HostCut Q) : (W.bimodule hQ).q = Q := rfl

/-- The left action of the bimodule of a host cut is the left action on the cut. -/
@[simp] theorem bimodule_left (hQ : W.HostCut Q) : (W.bimodule hQ).left = W.cutLeft Q := rfl

/-- The right action of the bimodule of a host cut is the right action on the cut. -/
@[simp] theorem bimodule_right (hQ : W.HostCut Q) : (W.bimodule hQ).right = W.cutRight Q := rfl

/-- The passage of the bimodule of a host cut is the passage of the cut. -/
@[simp] theorem bimodule_pass (hQ : W.HostCut Q) : (W.bimodule hQ).pass = W.cutPass Q := rfl

/-- **The piece of grade `g` of the host** as a bimodule over the vacuum (Lemma 15.17). -/
def piece (g : K.KR.ι × K.KL.ι) : RangeBimodule W.V.toRangePassage K.hostObj :=
  W.bimodule (W.hostCut_proj g)

/-- **The whole host** as a bimodule over the vacuum (the last sentence of Lemma 15.17). -/
def whole : RangeBimodule W.V.toRangePassage K.hostObj :=
  W.bimodule W.hostCut_id

/-- **Crossed centrality in a cut** (Lemma 15.17): a map `f` into the cut `Q` is fixed by the loop
projection of the cut exactly when the vacuum acting on it on the left equals the vacuum passed through
it by the host cable acting on the right. -/
theorem bimodule_comp_loopProjH_eq_iff (hQ : W.HostCut Q) {Z : C} (f : Z ⟶ K.hostObj)
    (hf : f ≫ Q = f) :
    f ≫ (W.bimodule hQ).loopProjH = f ↔
      (W.V.e ⊗ₘ f) ≫ K.hostMul = (W.V.e ⊗ₘ f) ≫ Cr.hostCable ≫ K.hostMul := by
  have h1 : (K.hostObj ◁ f) ≫ (W.V.e ⊗ₘ Q) = W.V.e ⊗ₘ f := by
    rw [whiskerLeft_comp_tensor, hf]
  have h2 : (W.V.e ⊗ₘ f) ≫ Cr.hostCable ≫ (Q ⊗ₘ W.V.e) = (W.V.e ⊗ₘ f) ≫ Cr.hostCable := by
    rw [← hQ.vac_cable, ← h1]
    simp only [Category.assoc]
    rw [← Category.assoc (W.V.e ⊗ₘ Q) (W.V.e ⊗ₘ Q), hQ.vac_tensor_idem]
  have hL : (K.hostObj ◁ f) ≫ W.cutLeft Q = (W.k : ℂ) • ((W.V.e ⊗ₘ f) ≫ K.hostMul) := by
    unfold cutLeft
    rw [Linear.comp_smul, ← Category.assoc, h1]
  have hR : (K.hostObj ◁ f) ≫ W.cutPass Q ≫ W.cutRight Q =
      (W.k : ℂ) • ((W.V.e ⊗ₘ f) ≫ Cr.hostCable ≫ K.hostMul) := by
    unfold cutPass cutRight
    simp only [Linear.comp_smul, Category.assoc]
    rw [← Category.assoc (K.hostObj ◁ f) (W.V.e ⊗ₘ Q), h1, reassoc_of% h2]
  rw [(W.bimodule hQ).comp_loopProjH_eq_iff f hf]
  change (K.hostObj ◁ f) ≫ W.cutLeft Q = (K.hostObj ◁ f) ≫ W.cutPass Q ≫ W.cutRight Q ↔ _
  rw [hL, hR]
  constructor
  · intro h
    have h' := congrArg (fun x => W.k' • x) h
    simpa only [smul_smul, W.k_mul', one_smul] using h'
  · intro h
    rw [h]

end CutVacuumCentre

end SymPlGH.Evaluation.Odd.Fine
