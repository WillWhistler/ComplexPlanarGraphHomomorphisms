module

public import SymPlGH.Evaluation.Odd.Record.Cut.CutJCutLaws
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJGramSplit

/-!
# The count of the Gram of the product on the range `J` with the end cuts (Lemma 15.17)

Lemma 15.17 and its proof (on a diagonal the same computation also uses the two ordinary endpoint
cuts, keeping in the cup for u_h only the middle index i; in the opening, the product vanishes between
distinct pairs (i, j) and carries the summands of grades g and h unitarily onto the summand of grade g + h, so
that on J_(ij) the operator v v^* counts the ways to write a grade of H_i cap H_j as the sum of two grades;
the crossings preserve the grade projections, the Z controls and the crossed-commutant projections).

At a cut with crossings and a vacuum `W`, for block units `p` with the laws of the end cuts (`EndCutUnits`), the end
cut `D` of one host letter and the loop projections `Λ_g` give the cut loops `Λᴰ_g := D Λ_g`, and the range of the
comparison code is `J = Σ_k Λᴰ_k ⊗ Λᴰ_(-k)` (`jCutRange_eq_sum`).

* `vac_endCut`: the end cut fixes the vacuum, so `Λᴰ_0 = Λ_0 = Z` (`loopCut_zero`);
* `loopCut_mul_grade_left`, `loopCut_mul_grade_right`: **the cut loops move the grades of products on either side**,
  by the module laws of the end cut over its range (`endCut_mul_left`, `endCut_mul_right`) and of the loop projections;
* `loopCut_coproduct_ite`, `loopCut_balanced`: on `Λᴰ_k`, `m (Λᴰ_g ⊗ Λᴰ_a) m^*` is the right multiplication by the
  cut support `sᴰ_a = m (Λᴰ_(-a) ⊗ Λᴰ_a) m^* η` when `g + a = k` and zero otherwise, and `m^* m` inserts the cup of
  `L_0` between two cut loops;
* `cutSupport_mul_self`: the cut supports are idempotents after scaling by `d_B k²`;
* `EndCutPasses`: the end cut is natural for both strands and passes the host in the passing slot (Section 15: the
  opened positions pass every passage at the same position);
* `jCutGram_split`: **the Gram of the product on `J` is the sum over the grades `h` of the second pair of the
  commuting idempotents `(d_B k²)² Fᴰ_h`**, `Fᴰ_h = (D ⊗ D) Σ_k (Λ_k ⊗ Λ_(-k)) (R_(sᴰ_(k-h)) ⊗ R_(sᴰ_(-h)))`;
* `jCutGram_count`, `jCutGram_count_adj`: **if the Gram of the product on `J ≠ 0` is `ρ J`, then `(d_B k²)² ρ` is a
  natural number at most the number of grades.**
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory SymPlGH SymPlGH.Decision.Spaces.Pair
open SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Symmetric
open SymPlGH.Decision.Spaces.Pair.DetectorPassage (natural_comp natural_tensorHom)

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C} {R : PositiveRead D}

attribute [local instance] StrandComponent.positionGroup

namespace CutVacuumCentre

variable {K : CutStrands R} {Cr : CutCrossingsCore K} (W : CutVacuumCentre Cr)
  {ι : Type} [Fintype ι] [DecidableEq ι] (p : ι → (𝟙_ C ⟶ K.hostObj))

/-- **The cut loops of grade `g`**: `Λᴰ_g = D Λ_g`, the loop projection of grade `g` after the end cut. -/
def loopCut (g : K.KR.ι × K.KL.ι) : K.hostObj ⟶ K.hostObj := W.endCut p ≫ (W.piece g).loopProjH

/-- **The cut support of grade `a`**: `sᴰ_a = m (Λᴰ_(-a) ⊗ Λᴰ_a) m^* η`. -/
def cutSupport (a : K.KR.ι × K.KL.ι) : 𝟙_ C ⟶ K.hostObj :=
  K.hostCup ≫ (W.loopCut p (-a) ⊗ₘ W.loopCut p a) ≫ K.hostMul

/-- **The passages of the end cut** (Lemma 15.17: the `Z` controls are kept by the crossings; Section 15): the end
cut is natural for both strands, and it passes the host in the passing slot of the host cable. -/
structure EndCutPasses : Prop where
  natural : ∀ q : Bool, (Cr.Xs q).Natural (W.endCut p)
  flips : DetectorPassage.Flips Cr.hostDetector Cr.hostDetector (W.endCut p) K.hostObj

variable {W} {p}

namespace EndCutUnits

variable (hp : W.EndCutUnits p)
include hp

/-- The end cut commutes with the loop projection of every grade. -/
theorem endCut_piece_comm (g : K.KR.ι × K.KL.ι) :
    W.endCut p ≫ (W.piece g).loopProjH = (W.piece g).loopProjH ≫ W.endCut p := by
  rw [W.piece_loopProjH_eq', ← Category.assoc, hp.endCut_loopProjH_comm, Category.assoc,
    hp.endCut_hostProj_comm, Category.assoc]

/-- The loop cut as the loop projection followed by the end cut. -/
theorem loopCut_eq' (g : K.KR.ι × K.KL.ι) : W.loopCut p g = (W.piece g).loopProjH ≫ W.endCut p :=
  hp.endCut_piece_comm g

/-- The loop cuts are idempotent. -/
theorem loopCut_idem (g : K.KR.ι × K.KL.ι) : W.loopCut p g ≫ W.loopCut p g = W.loopCut p g := by
  unfold loopCut
  rw [Category.assoc, ← Category.assoc (W.piece g).loopProjH, ← hp.endCut_piece_comm, Category.assoc,
    (W.piece g).loopProjH_idem, ← Category.assoc, hp.endCut_idem]

/-- The loop cuts are orthogonal. -/
theorem loopCut_orth (k l : K.KR.ι × K.KL.ι) :
    W.loopCut p k ≫ W.loopCut p l = if k = l then W.loopCut p k else 0 := by
  unfold loopCut
  rw [Category.assoc, ← Category.assoc (W.piece k).loopProjH, ← hp.endCut_piece_comm, Category.assoc,
    W.piece_loopProjH_orth, ← Category.assoc, hp.endCut_idem]
  split_ifs <;> simp

/-- The loop cuts are self-adjoint. -/
theorem loopCut_adjoint (g : K.KR.ι × K.KL.ι) : D.adjoint (W.loopCut p g) = W.loopCut p g := by
  unfold loopCut
  rw [D.adjoint_comp, (W.piece g).adjoint_loopProjH, hp.endCut_adjoint, ← hp.endCut_piece_comm]

/-- The loop cut absorbs the end cut on the right. -/
theorem loopCut_endCut (g : K.KR.ι × K.KL.ι) : W.loopCut p g ≫ W.endCut p = W.loopCut p g := by
  rw [hp.loopCut_eq', Category.assoc, hp.endCut_idem]

/-- The loop cut absorbs the loop projection on the right. -/
theorem loopCut_piece (g : K.KR.ι × K.KL.ι) : W.loopCut p g ≫ (W.piece g).loopProjH = W.loopCut p g := by
  unfold loopCut
  rw [Category.assoc, (W.piece g).loopProjH_idem]

/-- The loop cut absorbs the host projection on the right. -/
theorem loopCut_proj (g : K.KR.ι × K.KL.ι) : W.loopCut p g ≫ K.hostProj g = W.loopCut p g := by
  unfold loopCut
  rw [Category.assoc, W.piece_loopProjH_proj]

/-- The loop cut absorbs the host projection on the left. -/
theorem proj_loopCut (g : K.KR.ι × K.KL.ι) : K.hostProj g ≫ W.loopCut p g = W.loopCut p g := by
  unfold loopCut
  rw [← Category.assoc, ← hp.endCut_hostProj_comm, Category.assoc, W.piece_loopProjH_eq,
    ← Category.assoc (K.hostProj g), K.hostProj_idem]

/-! #### The end cut fixes the vacuum -/

end EndCutUnits

/-- The vacuum multiplied on the left by a state: `P L_s = λ⁻¹ (s ⊗ P) μ`. -/
theorem vac_lmul_state (s : 𝟙_ C ⟶ K.hostObj) :
    W.V.e ≫ stateLMul K.hostMul s = (λ_ K.hostObj).inv ≫ (s ⊗ₘ W.V.e) ≫ K.hostMul := by
  unfold stateLMul
  rw [leftUnitor_inv_naturality_assoc, ← tensorHom_def'_assoc]

/-- The vacuum multiplied on the right by a state: `P R_s = ρ⁻¹ (P ⊗ s) μ`. -/
theorem vac_rmul_state (s : 𝟙_ C ⟶ K.hostObj) :
    W.V.e ≫ stateRMul K.hostMul s = (ρ_ K.hostObj).inv ≫ (W.V.e ⊗ₘ s) ≫ K.hostMul := by
  unfold stateRMul
  rw [rightUnitor_inv_naturality_assoc, ← tensorHom_def_assoc]

/-- The multiplication of the vacuum by a state of the vacuum is `k` times the host multiplication on the vacuum. -/
theorem lmulV_eq {s : 𝟙_ C ⟶ K.hostObj} (hs : s ≫ W.V.e = s) :
    stateLMul W.V.mul s = (W.k : ℂ) • (W.V.e ≫ stateLMul K.hostMul s) := by
  rw [W.vac_lmul_state s]
  unfold stateLMul
  rw [W.vac_mul_eq, Linear.comp_smul, Linear.comp_smul, ← Category.assoc (s ▷ K.hostObj), whiskerRight_comp_tensor,
    hs]

/-- Right multiplication by a vacuum state `s` with `s e = s` is `k` times the vacuum projection
    followed by the host right multiplication by `s`. -/
theorem rmulV_eq {s : 𝟙_ C ⟶ K.hostObj} (hs : s ≫ W.V.e = s) :
    stateRMul W.V.mul s = (W.k : ℂ) • (W.V.e ≫ stateRMul K.hostMul s) := by
  rw [W.vac_rmul_state s]
  unfold stateRMul
  rw [W.vac_mul_eq, Linear.comp_smul, Linear.comp_smul, ← Category.assoc (K.hostObj ◁ s), whiskerLeft_comp_tensor,
    hs]

/-- The vacuum multiplied by a state of the vacuum stays in the vacuum. -/
theorem vac_lmul_vac {s : 𝟙_ C ⟶ K.hostObj} (hs : s ≫ W.V.e = s) :
    W.V.e ≫ stateLMul K.hostMul s ≫ W.V.e = W.V.e ≫ stateLMul K.hostMul s := by
  rw [← Category.assoc, W.vac_lmul_state s]
  have e : s ⊗ₘ W.V.e = (s ⊗ₘ W.V.e) ≫ (W.V.e ⊗ₘ W.V.e) := by
    rw [tensorHom_comp_tensorHom, hs, W.vac_idem]
  rw [e]
  simp only [Category.assoc]
  rw [W.vac_mul_vac]

/-- The constant `k` is nonzero. -/
theorem k_ne_zero : (W.k : ℂ) ≠ 0 := fun h0 => by
  have h1 := W.k_mul
  rw [h0, zero_mul] at h1
  exact zero_ne_one h1

namespace EndCutUnits

variable (hp : W.EndCutUnits p)
include hp

/-- The left and the right multiplications by a block unit agree on the vacuum. -/
theorem vac_lmul_eq_rmul (i : ι) :
    W.V.e ≫ stateLMul K.hostMul (W.normUnit p i) = W.V.e ≫ stateRMul K.hostMul (W.normUnit p i) := by
  have h := hp.central i
  rw [W.lmulV_eq (hp.supp i), W.rmulV_eq (hp.supp i)] at h
  have h' := smul_right_injective _ W.k_ne_zero h
  unfold normUnit
  rw [stateLMul_smul, stateRMul_smul, Linear.comp_smul, Linear.comp_smul, h']

/-- **The end cut fixes the vacuum**: `D(b) = Σ_i P_i b P_i = Σ_i P_i b = b` for `b` in the vacuum, the block units
being central there. -/
theorem vac_endCut {Z : C} {f : Z ⟶ K.hostObj} (hf : f ≫ W.V.e = f) : f ≫ W.endCut p = f := by
  have hterm : ∀ i, W.V.e ≫ stateLMul K.hostMul (W.normUnit p i) ≫ stateRMul K.hostMul (W.normUnit p i) =
      W.V.e ≫ stateLMul K.hostMul (W.normUnit p i) := by
    intro i
    have h1 := W.vac_lmul_vac (hp.normUnit_supp i)
    have h2 := (hp.vac_lmul_eq_rmul i).symm
    calc W.V.e ≫ stateLMul K.hostMul (W.normUnit p i) ≫ stateRMul K.hostMul (W.normUnit p i)
        = W.V.e ≫ stateLMul K.hostMul (W.normUnit p i) ≫ W.V.e ≫ stateRMul K.hostMul (W.normUnit p i) := by
          rw [reassoc_of% h1]
      _ = W.V.e ≫ stateLMul K.hostMul (W.normUnit p i) ≫ W.V.e ≫ stateLMul K.hostMul (W.normUnit p i) := by
          rw [h2]
      _ = W.V.e ≫ stateLMul K.hostMul (W.normUnit p i) ≫ stateLMul K.hostMul (W.normUnit p i) := by
          rw [reassoc_of% h1]
      _ = _ := by rw [statePinch_lmul_orth Cr.hostMul_assoc _ hp.normUnit_prod, ite_eq_left rfl]
  have hsum : W.V.e ≫ W.endCut p = W.V.e := by
    rw [endCut_eq_statePinch]
    unfold statePinch
    rw [Preadditive.comp_sum, Finset.sum_congr rfl fun i _ => hterm i, ← Preadditive.comp_sum,
      ← stateLMul_sum, hp.normUnit_sum]
    unfold stateLMul
    rw [Cr.hostUnit_mul, Category.comp_id]
  rw [← hf, Category.assoc, hsum]

/-- **The cut loops of grade zero are the loops of grade zero**: `Λᴰ_0 = Λ_0`. -/
theorem loopCut_zero : W.loopCut p 0 = (W.piece 0).loopProjH := by
  rw [hp.loopCut_eq']
  refine hp.vac_endCut ?_
  rw [W.e_proj_zero, W.piece_loopProjH_proj]

/-! #### The cut loops move the grades -/

/-- **The cut loops of grade `a` move the grade of a product on the left**: `Λᴰ_b(ℓ x) = ℓ Λᴰ_(b - a)(x)` for `ℓ` a
cut loop of grade `a`. -/
theorem loopCut_mul_grade_left (a b : K.KR.ι × K.KL.ι) :
    (W.loopCut p a ▷ K.hostObj) ≫ K.hostMul ≫ W.loopCut p b =
      (W.loopCut p a ▷ K.hostObj) ≫ (K.hostObj ◁ W.loopCut p (b - a)) ≫ K.hostMul := by
  have hm := hp.endCut_mul_left (hp.loopCut_endCut a)
  have hg := W.loopProjH_mul_grade_left a b
  have hl : (W.loopCut p a ▷ K.hostObj) ≫ K.hostMul ≫ (W.piece b).loopProjH =
      (W.loopCut p a ▷ K.hostObj) ≫ (K.hostObj ◁ (W.piece (b - a)).loopProjH) ≫ K.hostMul := by
    unfold loopCut
    simp only [comp_whiskerRight, Category.assoc]
    rw [hg]
  calc (W.loopCut p a ▷ K.hostObj) ≫ K.hostMul ≫ W.loopCut p b
      = (W.loopCut p a ▷ K.hostObj) ≫ K.hostMul ≫ W.endCut p ≫ (W.piece b).loopProjH := rfl
    _ = (K.hostObj ◁ W.endCut p) ≫ (W.loopCut p a ▷ K.hostObj) ≫ K.hostMul ≫ (W.piece b).loopProjH := by
        rw [reassoc_of% hm]
    _ = (K.hostObj ◁ W.endCut p) ≫ (W.loopCut p a ▷ K.hostObj) ≫ (K.hostObj ◁ (W.piece (b - a)).loopProjH) ≫
          K.hostMul := by rw [hl]
    _ = _ := by
        rw [whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc]
        rfl

/-- **The cut loops of grade `a` move the grade of a product on the right**: `Λᴰ_b(x ℓ) = Λᴰ_(b - a)(x) ℓ`. -/
theorem loopCut_mul_grade_right (a b : K.KR.ι × K.KL.ι) :
    (K.hostObj ◁ W.loopCut p a) ≫ K.hostMul ≫ W.loopCut p b =
      (W.loopCut p (b - a) ▷ K.hostObj) ≫ (K.hostObj ◁ W.loopCut p a) ≫ K.hostMul := by
  have hm := hp.endCut_mul_right (hp.loopCut_endCut a)
  have hg := W.loopProjH_mul_grade_right a b
  have hl : (K.hostObj ◁ W.loopCut p a) ≫ K.hostMul ≫ (W.piece b).loopProjH =
      ((W.piece (b - a)).loopProjH ▷ K.hostObj) ≫ (K.hostObj ◁ W.loopCut p a) ≫ K.hostMul := by
    unfold loopCut
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [hg, whisker_exchange_assoc]
  calc (K.hostObj ◁ W.loopCut p a) ≫ K.hostMul ≫ W.loopCut p b
      = (K.hostObj ◁ W.loopCut p a) ≫ K.hostMul ≫ W.endCut p ≫ (W.piece b).loopProjH := rfl
    _ = (W.endCut p ▷ K.hostObj) ≫ (K.hostObj ◁ W.loopCut p a) ≫ K.hostMul ≫ (W.piece b).loopProjH := by
        rw [reassoc_of% hm]
    _ = (W.endCut p ▷ K.hostObj) ≫ ((W.piece (b - a)).loopProjH ▷ K.hostObj) ≫ (K.hostObj ◁ W.loopCut p a) ≫
          K.hostMul := by rw [hl]
    _ = _ := by
        rw [← comp_whiskerRight_assoc]
        rfl

/-! #### The homogeneous products of the cut loops -/

/-- **The homogeneous products of the cut loops are coisometric onto their grade, up to the cut support of the
second factor** (Lemma 15.17, retaining only the middle index `i` in the cup): on `Λᴰ_(g+h)`,
`m (Λᴰ_g ⊗ Λᴰ_h) m^*` is the right multiplication by `sᴰ_h`. -/
theorem loopCut_coproduct (g h : K.KR.ι × K.KL.ι) :
    W.loopCut p (g + h) ≫ D.adjoint K.hostMul ≫ (W.loopCut p g ⊗ₘ W.loopCut p h) ≫ K.hostMul =
      W.loopCut p (g + h) ≫ (ρ_ K.hostObj).inv ≫ (K.hostObj ◁ W.cutSupport p h) ≫ K.hostMul := by
  have e : g - (g + h) = -h := by abel
  have k1 := hp.loopCut_mul_grade_left (g + h) g
  rw [e] at k1
  unfold cutSupport
  conv_lhs => rw [Cr.adjoint_hostMul_right, MonoidalCategory.tensorHom_def (W.loopCut p g) (W.loopCut p h)]
  conv_rhs => rw [MonoidalCategory.tensorHom_def (W.loopCut p (-h)) (W.loopCut p h)]
  simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp]
  rw [MonoidalCategory.rightUnitor_inv_naturality_assoc,
    MonoidalCategory.rightUnitor_inv_naturality_assoc,
    ← MonoidalCategory.whisker_exchange_assoc (f := W.loopCut p (g + h)) (g := K.hostCup),
    ← MonoidalCategory.whisker_exchange_assoc (f := W.loopCut p (g + h)) (g := K.hostCup),
    MonoidalCategory.associator_inv_naturality_left_assoc,
    ← MonoidalCategory.comp_whiskerRight_assoc, ← MonoidalCategory.comp_whiskerRight_assoc,
    Category.assoc, k1]
  simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]
  rw [← MonoidalCategory.whisker_exchange_assoc (f := K.hostMul) (g := W.loopCut p h), Cr.hostMul_assoc]
  monoidal

/-- **The homogeneous coproducts of the cut loops on a grade**: on `Λᴰ_k`, `m (Λᴰ_g ⊗ Λᴰ_a) m^*` is the right
multiplication by `sᴰ_a` when `g + a = k`, and zero otherwise. -/
theorem loopCut_coproduct_ite (k g a : K.KR.ι × K.KL.ι) :
    W.loopCut p k ≫ D.adjoint K.hostMul ≫ (W.loopCut p g ⊗ₘ W.loopCut p a) ≫ K.hostMul =
      if g + a = k then W.loopCut p k ≫ stateRMul K.hostMul (W.cutSupport p a) else 0 := by
  split_ifs with hk
  · subst hk
    exact hp.loopCut_coproduct g a
  · have h0 : K.hostProj k ≫ D.adjoint K.hostMul ≫ (K.hostProj g ⊗ₘ K.hostProj a) = 0 := by
      have e : (K.hostProj g ⊗ₘ K.hostProj a) ≫ K.hostMul ≫ K.hostProj k = 0 := by
        have f := K.hostProj_fusion g a
        calc (K.hostProj g ⊗ₘ K.hostProj a) ≫ K.hostMul ≫ K.hostProj k
            = ((K.hostProj g ⊗ₘ K.hostProj a) ≫ K.hostMul ≫ K.hostProj (g + a)) ≫ K.hostProj k := by
              rw [f, Category.assoc]
          _ = 0 := by
              rw [Category.assoc, Category.assoc, K.hostProj_orth hk, Limits.comp_zero, Limits.comp_zero]
      have e' := congrArg D.adjoint e
      rw [D.adjoint_comp, D.adjoint_comp, adjoint_tensorHom', K.hostProj_adjoint, K.hostProj_adjoint,
        K.hostProj_adjoint, map_zero] at e'
      simpa only [Category.assoc] using e'
    have hk' : W.loopCut p k = W.loopCut p k ≫ K.hostProj k := (hp.loopCut_proj k).symm
    have hga : W.loopCut p g ⊗ₘ W.loopCut p a =
        (K.hostProj g ⊗ₘ K.hostProj a) ≫ (W.loopCut p g ⊗ₘ W.loopCut p a) := by
      rw [tensorHom_comp_tensorHom, hp.proj_loopCut, hp.proj_loopCut]
    rw [hk', hga]
    simp only [Category.assoc]
    rw [reassoc_of% h0, Limits.zero_comp, Limits.comp_zero]

/-- **The homogeneous products of the cut loops are isometric on the product balanced over `L_0`**: on
`Λᴰ_g ⊗ Λᴰ_h`, `m^* m` inserts the cup of `L_0` between the two factors. -/
theorem loopCut_balanced (g h : K.KR.ι × K.KL.ι) :
    (W.loopCut p g ⊗ₘ W.loopCut p h) ≫ K.hostMul ≫ D.adjoint K.hostMul ≫ (W.loopCut p g ⊗ₘ W.loopCut p h) =
      (W.loopCut p g ⊗ₘ W.loopCut p h) ≫
        cupBetween (K.hostCup ≫ ((W.piece 0).loopProjH ⊗ₘ (W.piece 0).loopProjH)) ≫ (K.hostMul ⊗ₘ K.hostMul) := by
  have k1 := hp.loopCut_mul_grade_left g g
  have k2 := hp.loopCut_mul_grade_right h h
  rw [sub_self, hp.loopCut_zero] at k1 k2
  calc (W.loopCut p g ⊗ₘ W.loopCut p h) ≫ K.hostMul ≫ D.adjoint K.hostMul ≫ (W.loopCut p g ⊗ₘ W.loopCut p h)
      = cupBetween K.hostCup ≫
          (((W.loopCut p g ▷ K.hostObj) ≫ K.hostMul ≫ W.loopCut p g) ⊗ₘ
            ((K.hostObj ◁ W.loopCut p h) ≫ K.hostMul ≫ W.loopCut p h)) := by
        rw [reassoc_of% Cr.hostMul_comul, reassoc_of% (cupBetween_natural K.hostCup _ _),
          tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom, Category.assoc, Category.assoc]
    _ = cupBetween K.hostCup ≫
          (((K.hostObj ◁ (W.piece 0).loopProjH) ≫ (W.loopCut p g ▷ K.hostObj) ≫ K.hostMul) ⊗ₘ
          (((W.piece 0).loopProjH ▷ K.hostObj) ≫ (K.hostObj ◁ W.loopCut p h) ≫ K.hostMul)) := by
        rw [k1, k2, MonoidalCategory.whisker_exchange_assoc]
    _ = (cupBetween K.hostCup ≫
          ((K.hostObj ◁ (W.piece 0).loopProjH) ⊗ₘ ((W.piece 0).loopProjH ▷ K.hostObj))) ≫
          ((W.loopCut p g ▷ K.hostObj) ⊗ₘ (K.hostObj ◁ W.loopCut p h)) ≫ (K.hostMul ⊗ₘ K.hostMul) := by
        rw [Category.assoc, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
    _ = _ := by
        rw [← cupBetween_comp, ← reassoc_of% (cupBetween_natural _ (W.loopCut p g) (W.loopCut p h))]

/-! #### The cut supports -/

/-- The product of two cut loops of opposite grades is a loop of grade zero. -/
theorem loopCut_pair_loop (a : K.KR.ι × K.KL.ι) :
    (W.loopCut p (-a) ⊗ₘ W.loopCut p a) ≫ K.hostMul ≫ (W.piece 0).loopProjH =
      (W.loopCut p (-a) ⊗ₘ W.loopCut p a) ≫ K.hostMul := by
  have h := W.loopProjH_mul_grade (-a) a
  rw [neg_add_cancel] at h
  have hw : W.loopCut p (-a) ⊗ₘ W.loopCut p a =
      (W.loopCut p (-a) ⊗ₘ W.loopCut p a) ≫ ((W.piece (-a)).loopProjH ⊗ₘ (W.piece a).loopProjH) := by
    rw [tensorHom_comp_tensorHom, hp.loopCut_piece, hp.loopCut_piece]
  rw [hw]
  simp only [Category.assoc]
  rw [h]

/-- The cut support is a loop of grade zero. -/
theorem cutSupport_loop (a : K.KR.ι × K.KL.ι) :
    W.cutSupport p a ≫ (W.piece 0).loopProjH = W.cutSupport p a := by
  unfold cutSupport
  simp only [Category.assoc]
  rw [hp.loopCut_pair_loop]

/-- The cut support lies in the range of the end cut. -/
theorem cutSupport_endCut (a : K.KR.ι × K.KL.ι) : W.cutSupport p a ≫ W.endCut p = W.cutSupport p a := by
  have hm := hp.endCut_mul_left (hp.loopCut_endCut (-a))
  have hm' : (W.loopCut p (-a) ▷ K.hostObj) ≫ K.hostMul ≫ W.endCut p =
      (K.hostObj ◁ W.endCut p) ≫ (W.loopCut p (-a) ▷ K.hostObj) ≫ K.hostMul := by
    rw [← Category.assoc, hm]
  unfold cutSupport
  rw [MonoidalCategory.tensorHom_def']
  simp only [Category.assoc]
  rw [hm', ← MonoidalCategory.whiskerLeft_comp_assoc, hp.loopCut_endCut]

/-- The right multiplication by a state in the range of the end cut commutes with the end cut. -/
theorem endCut_rmul_comm {s : 𝟙_ C ⟶ K.hostObj} (hs : s ≫ W.endCut p = s) :
    W.endCut p ≫ stateRMul K.hostMul s = stateRMul K.hostMul s ≫ W.endCut p := by
  have hm := hp.endCut_mul_right hs
  have hm' : (K.hostObj ◁ s) ≫ K.hostMul ≫ W.endCut p = (W.endCut p ▷ 𝟙_ C) ≫ (K.hostObj ◁ s) ≫ K.hostMul := by
    rw [← Category.assoc, hm]
  unfold stateRMul
  simp only [Category.assoc]
  rw [hm', rightUnitor_inv_naturality_assoc]

/-- **The cut supports are idempotents after scaling by `d_B k²`.** -/
theorem cutSupport_mul_self (hZ : W.CentreFacts) (a : K.KR.ι × K.KL.ι) :
    W.cutSupport p a ≫ stateRMul K.hostMul (W.cutSupport p a) =
      (((W.V.dB : ℂ) * (W.k : ℂ) ^ 2)⁻¹) • W.cutSupport p a := by
  have X1 : (W.piece 0).loopProjH ≫ stateRMul K.hostMul (W.cutSupport p a) = (W.piece 0).loopProjH ≫
      D.adjoint K.hostMul ≫ (W.loopCut p (-a) ⊗ₘ W.loopCut p a) ≫ K.hostMul := by
    have h := hp.loopCut_coproduct_ite 0 (-a) a
    rw [ite_eq_left (neg_add_cancel a), hp.loopCut_zero] at h
    exact h.symm
  have X2 := hp.loopCut_pair_loop a
  have X3 := hp.loopCut_balanced (-a) a
  have X4 : cupBetween (K.hostCup ≫ ((W.piece 0).loopProjH ⊗ₘ (W.piece 0).loopProjH)) ≫
      (K.hostMul ⊗ₘ K.hostMul) ≫ K.hostMul = (((W.V.dB : ℂ) * (W.k : ℂ) ^ 2)⁻¹) • K.hostMul := by
    have hs : (K.hostCup ≫ ((W.piece 0).loopProjH ⊗ₘ (W.piece 0).loopProjH)) ≫ K.hostMul = W.support 0 := by
      unfold support
      rw [neg_zero, Category.assoc]
    rw [W.cupBetween_mul, hs, W.support_zero hZ, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
      Linear.comp_smul, Cr.hostUnit_mul, MonoidalLinear.whiskerLeft_smul, MonoidalCategory.whiskerLeft_id,
      Linear.smul_comp, Category.id_comp]
  have key : (W.loopCut p (-a) ⊗ₘ W.loopCut p a) ≫ K.hostMul ≫ stateRMul K.hostMul (W.cutSupport p a) =
      (((W.V.dB : ℂ) * (W.k : ℂ) ^ 2)⁻¹) • ((W.loopCut p (-a) ⊗ₘ W.loopCut p a) ≫ K.hostMul) := by
    calc (W.loopCut p (-a) ⊗ₘ W.loopCut p a) ≫ K.hostMul ≫ stateRMul K.hostMul (W.cutSupport p a)
        = (W.loopCut p (-a) ⊗ₘ W.loopCut p a) ≫ K.hostMul ≫ (W.piece 0).loopProjH ≫
            stateRMul K.hostMul (W.cutSupport p a) := by
          rw [reassoc_of% X2]
      _ = (W.loopCut p (-a) ⊗ₘ W.loopCut p a) ≫ K.hostMul ≫ (W.piece 0).loopProjH ≫
            D.adjoint K.hostMul ≫ (W.loopCut p (-a) ⊗ₘ W.loopCut p a) ≫ K.hostMul := by
          rw [X1]
      _ = (W.loopCut p (-a) ⊗ₘ W.loopCut p a) ≫ K.hostMul ≫
            D.adjoint K.hostMul ≫ (W.loopCut p (-a) ⊗ₘ W.loopCut p a) ≫ K.hostMul := by
          rw [reassoc_of% X2]
      _ = (W.loopCut p (-a) ⊗ₘ W.loopCut p a) ≫
            cupBetween (K.hostCup ≫ ((W.piece 0).loopProjH ⊗ₘ (W.piece 0).loopProjH)) ≫
            (K.hostMul ⊗ₘ K.hostMul) ≫ K.hostMul := by
          rw [reassoc_of% X3]
      _ = _ := by rw [X4, Linear.comp_smul]
  have hs1 : W.cutSupport p a = ((λ_ (𝟙_ C)).inv ≫ (K.KR.A.unit ⊗ₘ K.KL.A.unit)) ≫ (W.piece 0).loopProjH ≫
      stateRMul K.hostMul (W.cutSupport p a) := by
    rw [← Category.assoc _ (W.piece 0).loopProjH, W.unit_loop hZ, W.unit_rmul]
  calc W.cutSupport p a ≫ stateRMul K.hostMul (W.cutSupport p a)
      = (((λ_ (𝟙_ C)).inv ≫ (K.KR.A.unit ⊗ₘ K.KL.A.unit)) ≫ (W.piece 0).loopProjH ≫
          stateRMul K.hostMul (W.cutSupport p a)) ≫ stateRMul K.hostMul (W.cutSupport p a) :=
        congrArg (· ≫ stateRMul K.hostMul (W.cutSupport p a)) hs1
    _ = ((λ_ (𝟙_ C)).inv ≫ (K.KR.A.unit ⊗ₘ K.KL.A.unit)) ≫ (W.piece 0).loopProjH ≫ D.adjoint K.hostMul ≫
          (W.loopCut p (-a) ⊗ₘ W.loopCut p a) ≫ K.hostMul ≫ stateRMul K.hostMul (W.cutSupport p a) := by
        rw [X1]; simp only [Category.assoc]
    _ = (((W.V.dB : ℂ) * (W.k : ℂ) ^ 2)⁻¹) • (((λ_ (𝟙_ C)).inv ≫ (K.KR.A.unit ⊗ₘ K.KL.A.unit)) ≫
          (W.piece 0).loopProjH ≫ D.adjoint K.hostMul ≫
          (W.loopCut p (-a) ⊗ₘ W.loopCut p a) ≫ K.hostMul) := by
        rw [key]; simp only [Linear.comp_smul]
    _ = _ := by rw [← X1, ← hs1]

end EndCutUnits

/-! #### The Gram of the product on `J` -/

/-- **The cut support is natural for both strands**, given the passages of the end cut. -/
theorem cutSupport_natural {W : CutVacuumCentre Cr} {p : ι → (𝟙_ C ⟶ K.hostObj)} (hX : W.EndCutPasses p)
    (q : Bool) (a : K.KR.ι × K.KL.ι) : (Cr.Xs q).Natural (W.cutSupport p a) :=
  natural_comp (CutStrands.natural_hostCup Cr q) (natural_comp
    (natural_tensorHom (natural_comp (hX.natural q) (W.natural_piece_loopProjH q (-a)))
      (natural_comp (hX.natural q) (W.natural_piece_loopProjH q a)))
    (Cr.strand_natural_hostMul q))

variable (W p) in
/-- The right multiplications by the cut supports of the grades `k - h` and `-h` on the grades of the range. -/
def cutGramDiag (h : K.KR.ι × K.KL.ι) : K.hostObj ⊗ K.hostObj ⟶ K.hostObj ⊗ K.hostObj :=
  W.gradeDiag (fun k => stateRMul K.hostMul (W.cutSupport p (k - h)))
    (fun _ => stateRMul K.hostMul (W.cutSupport p (-h)))

variable (W p) in
/-- **The part of the Gram of the product on `J` at the grade `h` of the second pair**:
`Fᴰ_h = (D ⊗ D) Σ_k (Λ_k ⊗ Λ_(-k)) (R_(sᴰ_(k-h)) ⊗ R_(sᴰ_(-h)))`. -/
def cutGramPart (h : K.KR.ι × K.KL.ι) : K.hostObj ⊗ K.hostObj ⟶ K.hostObj ⊗ K.hostObj :=
  (W.endCut p ⊗ₘ W.endCut p) ≫ W.cutGramDiag p h

/-- The cut range is the end cut on both factors followed by the uncut range. -/
theorem jCutRange_eq : W.jCutRange p = (W.endCut p ⊗ₘ W.endCut p) ≫ W.jUncutRange := rfl

namespace EndCutUnits

variable (hp : W.EndCutUnits p)
include hp

/-- A diagonal family whose maps commute with the end cut commutes with the end cuts on both letters. -/
theorem endCutPair_gradeDiag_comm (A B : K.KR.ι × K.KL.ι → (K.hostObj ⟶ K.hostObj))
    (hA : ∀ k, W.endCut p ≫ A k = A k ≫ W.endCut p) (hB : ∀ k, W.endCut p ≫ B k = B k ≫ W.endCut p) :
    (W.endCut p ⊗ₘ W.endCut p) ≫ W.gradeDiag A B = W.gradeDiag A B ≫ (W.endCut p ⊗ₘ W.endCut p) := by
  have e1 : ∀ k, W.endCut p ≫ (W.piece k).loopProjH ≫ A k = (W.piece k).loopProjH ≫ A k ≫ W.endCut p := by
    intro k; rw [← Category.assoc, hp.endCut_piece_comm, Category.assoc, hA]
  have e2 : ∀ k, W.endCut p ≫ (W.piece (-k)).loopProjH ≫ B k = (W.piece (-k)).loopProjH ≫ B k ≫ W.endCut p := by
    intro k; rw [← Category.assoc, hp.endCut_piece_comm, Category.assoc, hB]
  unfold gradeDiag
  rw [Preadditive.comp_sum, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [tensorHom_comp_tensorHom, Category.assoc]
  rw [e1, e2]

/-- The cut Gram diagonal at a piece. -/
theorem cutGramDiag_piece (h : K.KR.ι × K.KL.ι) :
    (∀ k, (W.piece k).loopProjH ≫ stateRMul K.hostMul (W.cutSupport p (k - h)) =
      stateRMul K.hostMul (W.cutSupport p (k - h)) ≫ (W.piece k).loopProjH) ∧
    (∀ k, (W.piece (-k)).loopProjH ≫ stateRMul K.hostMul (W.cutSupport p (-h)) =
      stateRMul K.hostMul (W.cutSupport p (-h)) ≫ (W.piece (-k)).loopProjH) :=
  ⟨fun k => W.loopProjH_rmul_comm (hp.cutSupport_loop _) k, fun k => W.loopProjH_rmul_comm (hp.cutSupport_loop _) (-k)⟩

/-- The end cuts commute with the cut Gram diagonal. -/
theorem endCutPair_cutGramDiag_comm (h : K.KR.ι × K.KL.ι) :
    (W.endCut p ⊗ₘ W.endCut p) ≫ W.cutGramDiag p h = W.cutGramDiag p h ≫ (W.endCut p ⊗ₘ W.endCut p) :=
  hp.endCutPair_gradeDiag_comm _ _ (fun _ => hp.endCut_rmul_comm (hp.cutSupport_endCut _))
    (fun _ => hp.endCut_rmul_comm (hp.cutSupport_endCut _))

/-- The cut Gram diagonals commute. -/
theorem cutGramDiag_comm (hZ : W.CentreFacts) (hX : W.EndCutPasses p) (h h' : K.KR.ι × K.KL.ι) :
    W.cutGramDiag p h ≫ W.cutGramDiag p h' = W.cutGramDiag p h' ≫ W.cutGramDiag p h := by
  unfold cutGramDiag
  rw [W.gradeDiag_comp _ _ _ _ (hp.cutGramDiag_piece h).1 (hp.cutGramDiag_piece h).2,
    W.gradeDiag_comp _ _ _ _ (hp.cutGramDiag_piece h').1 (hp.cutGramDiag_piece h').2]
  have hc : ∀ a b, stateRMul K.hostMul (W.cutSupport p a) ≫ stateRMul K.hostMul (W.cutSupport p b) =
      stateRMul K.hostMul (W.cutSupport p b) ≫ stateRMul K.hostMul (W.cutSupport p a) := by
    intro a b
    rw [stateRMul_comp Cr.hostMul_assoc, stateRMul_comp Cr.hostMul_assoc,
      hZ.comm (hp.cutSupport_loop a) (hp.cutSupport_loop b) (fun q => cutSupport_natural hX q b)]
  simp only [hc]

/-- The scaled cut Gram diagonal is idempotent. -/
theorem cutGramDiag_idem (hZ : W.CentreFacts) (h : K.KR.ι × K.KL.ι) :
    ((((W.V.dB : ℂ) * (W.k : ℂ) ^ 2) ^ 2) • W.cutGramDiag p h) ≫
        ((((W.V.dB : ℂ) * (W.k : ℂ) ^ 2) ^ 2) • W.cutGramDiag p h) =
      (((W.V.dB : ℂ) * (W.k : ℂ) ^ 2) ^ 2) • W.cutGramDiag p h := by
  have hb : ((W.V.dB : ℂ) * (W.k : ℂ) ^ 2) ≠ 0 :=
    mul_ne_zero (RangeCentre.dB_ne_zero (B := W.V)) (pow_ne_zero 2 W.k_ne_zero)
  have hs : ∀ a, stateRMul K.hostMul (W.cutSupport p a) ≫ stateRMul K.hostMul (W.cutSupport p a) =
      (((W.V.dB : ℂ) * (W.k : ℂ) ^ 2)⁻¹) • stateRMul K.hostMul (W.cutSupport p a) := by
    intro a
    rw [stateRMul_comp Cr.hostMul_assoc, hp.cutSupport_mul_self hZ, stateRMul_smul]
  have hd : ∀ c : ℂ, W.gradeDiag (fun k => c • stateRMul K.hostMul (W.cutSupport p (k - h)))
      (fun _ => c • stateRMul K.hostMul (W.cutSupport p (-h))) = (c * c) • W.cutGramDiag p h := by
    intro c
    unfold cutGramDiag gradeDiag
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [CutStrands.smul_tensor_smul, Linear.comp_smul]
  rw [Linear.smul_comp, Linear.comp_smul, smul_smul]
  unfold cutGramDiag
  rw [W.gradeDiag_comp _ _ _ _ (hp.cutGramDiag_piece h).1 (hp.cutGramDiag_piece h).2]
  simp only [hs]
  rw [hd, smul_smul]
  first | refine congrArg (fun t => t • _) ?_ | congr 1
  field_simp

/-- The cut Gram diagonal absorbs the uncut range. -/
theorem cutGramDiag_uncut (h : K.KR.ι × K.KL.ι) :
    W.cutGramDiag p h ≫ W.jUncutRange = W.cutGramDiag p h ∧
      W.jUncutRange ≫ W.cutGramDiag p h = W.cutGramDiag p h := by
  have hid : ∀ k, (W.piece k).loopProjH ≫ 𝟙 K.hostObj = 𝟙 K.hostObj ≫ (W.piece k).loopProjH := fun k => by
    rw [Category.comp_id, Category.id_comp]
  refine ⟨?_, ?_⟩
  · unfold cutGramDiag
    rw [W.jUncutRange_eq_gradeDiag, W.gradeDiag_comp _ _ _ _ (hp.cutGramDiag_piece h).1 (hp.cutGramDiag_piece h).2]
    simp only [Category.comp_id]
  · unfold cutGramDiag
    rw [W.jUncutRange_eq_gradeDiag, W.gradeDiag_comp _ _ _ _ hid (fun k => hid (-k))]
    simp only [Category.id_comp]

/-- The parts of the Gram compose through the end cuts. -/
theorem cutGramPart_comp (h h' : K.KR.ι × K.KL.ι) (c c' : ℂ) :
    (c • W.cutGramPart p h) ≫ (c' • W.cutGramPart p h') =
      (W.endCut p ⊗ₘ W.endCut p) ≫ ((c • W.cutGramDiag p h) ≫ (c' • W.cutGramDiag p h')) := by
  unfold cutGramPart
  simp only [Linear.smul_comp, Linear.comp_smul, Category.assoc]
  rw [← Category.assoc (W.cutGramDiag p h), ← hp.endCutPair_cutGramDiag_comm, Category.assoc,
    ← Category.assoc (W.endCut p ⊗ₘ W.endCut p) (W.endCut p ⊗ₘ W.endCut p), tensorHom_comp_tensorHom,
    hp.endCut_idem]

/-- The scaled cut Gram part is idempotent. -/
theorem cutGramPart_idem (hZ : W.CentreFacts) (h : K.KR.ι × K.KL.ι) :
    ((((W.V.dB : ℂ) * (W.k : ℂ) ^ 2) ^ 2) • W.cutGramPart p h) ≫
        ((((W.V.dB : ℂ) * (W.k : ℂ) ^ 2) ^ 2) • W.cutGramPart p h) =
      (((W.V.dB : ℂ) * (W.k : ℂ) ^ 2) ^ 2) • W.cutGramPart p h := by
  rw [hp.cutGramPart_comp, hp.cutGramDiag_idem hZ, cutGramPart, Linear.comp_smul]

/-- The cut Gram parts commute. -/
theorem cutGramPart_comm (hZ : W.CentreFacts) (hX : W.EndCutPasses p) (h h' : K.KR.ι × K.KL.ι) (c : ℂ) :
    (c • W.cutGramPart p h) ≫ (c • W.cutGramPart p h') = (c • W.cutGramPart p h') ≫ (c • W.cutGramPart p h) := by
  rw [hp.cutGramPart_comp, hp.cutGramPart_comp]
  congr 1
  rw [Linear.smul_comp, Linear.comp_smul, Linear.smul_comp, Linear.comp_smul, hp.cutGramDiag_comm hZ hX]

/-- The parts of the Gram lie in the range `J` on both sides. -/
theorem cutGramPart_range (h : K.KR.ι × K.KL.ι) :
    W.cutGramPart p h ≫ W.jCutRange p = W.cutGramPart p h ∧
      W.jCutRange p ≫ W.cutGramPart p h = W.cutGramPart p h := by
  have hDD : (W.endCut p ⊗ₘ W.endCut p) ≫ (W.endCut p ⊗ₘ W.endCut p) = W.endCut p ⊗ₘ W.endCut p := by
    rw [tensorHom_comp_tensorHom, hp.endCut_idem]
  refine ⟨?_, ?_⟩
  · unfold cutGramPart
    rw [jCutRange_eq, Category.assoc, ← Category.assoc (W.cutGramDiag p h), ← hp.endCutPair_cutGramDiag_comm,
      Category.assoc, (hp.cutGramDiag_uncut h).1, ← Category.assoc, hDD]
  · unfold cutGramPart
    rw [jCutRange_eq, Category.assoc, ← Category.assoc W.jUncutRange, ← hp.endCutPair_comm, Category.assoc,
      (hp.cutGramDiag_uncut h).2, ← Category.assoc, hDD]

/-- The part of the Gram as a sum over the grades of the cut loops. -/
theorem cutGramPart_eq (h : K.KR.ι × K.KL.ι) :
    W.cutGramPart p h = ∑ k, (W.loopCut p k ⊗ₘ W.loopCut p (-k)) ≫
      (stateRMul K.hostMul (W.cutSupport p (k - h)) ⊗ₘ stateRMul K.hostMul (W.cutSupport p (-h))) := by
  unfold cutGramPart cutGramDiag gradeDiag
  rw [Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Category.assoc, tensorHom_comp_tensorHom]
  rfl

/-- **The range `J` is the sum over the grades of the cut loops of opposite grades.** -/
theorem jCutRange_eq_sum : W.jCutRange p = ∑ k, W.loopCut p k ⊗ₘ W.loopCut p (-k) := by
  rw [jCutRange_eq, W.jUncutRange_eq_sum, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [tensorHom_comp_tensorHom]
  rfl

/-- **The range `J` of the passing pair keeps the host cable** `hostCable3`. -/
theorem jCutRange_cable3 (hP : Cr.PairsPass) (hX : W.EndCutPasses p) :
    (W.jCutRange p ▷ K.hostObj) ≫ Cr.hostCable3 = Cr.hostCable3 ≫ (K.hostObj ◁ W.jCutRange p) := by
  have hD : ((W.endCut p ⊗ₘ W.endCut p) ▷ K.hostObj) ≫ Cr.hostCable3 =
      Cr.hostCable3 ≫ (K.hostObj ◁ (W.endCut p ⊗ₘ W.endCut p)) :=
    DetectorPassage.Flips.cable hX.flips hX.flips
  rw [jCutRange_eq, comp_whiskerRight, Category.assoc, W.jUncutRange_cable3 hP, ← Category.assoc, hD,
    Category.assoc, ← MonoidalCategory.whiskerLeft_comp]

/-- **The cut loops of the passed host are natural for `hostCable3`.** -/
theorem loopCut_passed3 (hX : W.EndCutPasses p) (h : K.KR.ι × K.KL.ι) :
    ((K.hostObj ⊗ K.hostObj) ◁ W.loopCut p h) ≫ Cr.hostCable3 =
      Cr.hostCable3 ≫ (W.loopCut p h ▷ (K.hostObj ⊗ K.hostObj)) := by
  have hD : ((K.hostObj ⊗ K.hostObj) ◁ W.endCut p) ≫ Cr.hostCable3 =
      Cr.hostCable3 ≫ (W.endCut p ▷ (K.hostObj ⊗ K.hostObj)) :=
    DetectorPassage.cable_natural (Cr.hostDetector_natural fun q => hX.natural q)
      (Cr.hostDetector_natural fun q => hX.natural q)
  unfold loopCut
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, W.piece_passed3, ← Category.assoc, hD, Category.assoc,
    ← comp_whiskerRight]

/-- **The rerouting of `J` and a grade of the second pair**: the letters carry `Λᴰ_h`, `Λᴰ_a`, `Λᴰ_(-a)`,
`Λᴰ_(-h)`, summed over `a`. -/
theorem jCutRange_pairRoute (hP : Cr.PairsPass) (hX : W.EndCutPasses p) (h : K.KR.ι × K.KL.ι) :
    (W.jCutRange p ⊗ₘ (W.loopCut p h ⊗ₘ W.loopCut p (-h))) ≫ Cr.pairRoute =
      Cr.pairRoute ≫ ∑ a, ((W.loopCut p h ⊗ₘ W.loopCut p a) ⊗ₘ (W.loopCut p (-a) ⊗ₘ W.loopCut p (-h))) := by
  have hc : (W.jCutRange p ⊗ₘ W.loopCut p h) ≫ Cr.hostCable3 =
      Cr.hostCable3 ≫ (W.loopCut p h ⊗ₘ W.jCutRange p) := by
    rw [MonoidalCategory.tensorHom_def', Category.assoc, hp.jCutRange_cable3 hP hX, ← Category.assoc,
      hp.loopCut_passed3 hX, Category.assoc, ← MonoidalCategory.tensorHom_def]
  rw [Cr.pairRoute_natural _ _ _ _ _ hc, hp.jCutRange_eq_sum, K.routeOut_sum]
  refine congrArg (Cr.pairRoute ≫ ·) (Finset.sum_congr rfl fun a _ => ?_)
  exact K.routeOut_tensor _ _ _ _

/-- **The Gram of the product on a grade of the second pair of `J` splits into the two letters.** -/
theorem pairMulRaw_gram_cut (hP : Cr.PairsPass) (hX : W.EndCutPasses p) (h : K.KR.ι × K.KL.ι) :
    D.adjoint Cr.pairMulRaw ≫ (W.jCutRange p ⊗ₘ (W.loopCut p h ⊗ₘ W.loopCut p (-h))) ≫ Cr.pairMulRaw =
      ∑ a, ((D.adjoint K.hostMul ≫ (W.loopCut p h ⊗ₘ W.loopCut p a) ≫ K.hostMul) ⊗ₘ
        (D.adjoint K.hostMul ≫ (W.loopCut p (-a) ⊗ₘ W.loopCut p (-h)) ≫ K.hostMul)) := by
  rw [Cr.pairMulRaw_eq, D.adjoint_comp, adjoint_tensorHom', Category.assoc,
    reassoc_of% (hp.jCutRange_pairRoute hP hX h), reassoc_of% W.pairRoute_iso, Preadditive.sum_comp,
    Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom, Category.assoc, Category.assoc]

/-- **The Gram of the product on `J` splits by the grade of the second pair** (Lemma 15.17):
`J (2)^* (J ⊗ J) (2) = Σ_h Fᴰ_h`. -/
theorem jCutGram_split (hP : Cr.PairsPass) (hX : W.EndCutPasses p) :
    W.jCutRange p ≫ D.adjoint Cr.pairMulRaw ≫ (W.jCutRange p ⊗ₘ W.jCutRange p) ≫ Cr.pairMulRaw =
      ∑ h, W.cutGramPart p h := by
  rw [show W.jCutRange p ⊗ₘ W.jCutRange p = ∑ h, W.jCutRange p ⊗ₘ
      (W.loopCut p h ⊗ₘ W.loopCut p (-h)) by
    rw [← CategoryTheory.tensor_sum, ← hp.jCutRange_eq_sum]]
  rw [Preadditive.sum_comp, Preadditive.comp_sum, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [hp.pairMulRaw_gram_cut hP hX h, hp.jCutRange_eq_sum, Preadditive.sum_comp, hp.cutGramPart_eq]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Preadditive.comp_sum, Finset.sum_eq_single (k - h)]
  · rw [tensorHom_comp_tensorHom, hp.loopCut_coproduct_ite, hp.loopCut_coproduct_ite,
      ite_eq_left (by abel), ite_eq_left (by abel), ← tensorHom_comp_tensorHom]
  · intro a _ ha
    rw [tensorHom_comp_tensorHom, hp.loopCut_coproduct_ite,
      ite_eq_right (fun e => ha (by rw [← e]; abel)), MonoidalPreadditive.zero_tensor]
  · intro hn; exact absurd (Finset.mem_univ _) hn

/-- **The Gram of the product on `J` counts** (Lemma 15.17: `v v^*` on `J_(ij)` is the number of ways of writing a
grade of `H_i ∩ H_j` as a sum of two): when the Gram of the product on the range `J ≠ 0` is `ρ J`, the Gram
`(d_B k²)² ρ` of the scaled product is a natural number at most the number of grades. -/
theorem jCutGram_count (hZ : W.CentreFacts) (hP : Cr.PairsPass) (hX : W.EndCutPasses p) (hJ0 : W.jCutRange p ≠ 0)
    {ρ : ℂ} (hgram : W.jCutRange p ≫ D.adjoint Cr.pairMulRaw ≫ (W.jCutRange p ⊗ₘ W.jCutRange p) ≫
      Cr.pairMulRaw ≫ W.jCutRange p = ρ • W.jCutRange p) :
    ∃ n : ℕ, n ≤ Fintype.card (K.KR.ι × K.KL.ι) ∧ (((W.V.dB : ℂ) * (W.k : ℂ) ^ 2) ^ 2) * ρ = n := by
  set c : ℂ := ((W.V.dB : ℂ) * (W.k : ℂ) ^ 2) ^ 2
  let e := (Fintype.equivFin (K.KR.ι × K.KL.ι)).symm
  have hsum : W.jCutRange p ≫ D.adjoint Cr.pairMulRaw ≫ (W.jCutRange p ⊗ₘ W.jCutRange p) ≫ Cr.pairMulRaw ≫
      W.jCutRange p = ∑ h, W.cutGramPart p h := by
    calc W.jCutRange p ≫ D.adjoint Cr.pairMulRaw ≫ (W.jCutRange p ⊗ₘ W.jCutRange p) ≫ Cr.pairMulRaw ≫
          W.jCutRange p
        = (W.jCutRange p ≫ D.adjoint Cr.pairMulRaw ≫ (W.jCutRange p ⊗ₘ W.jCutRange p) ≫ Cr.pairMulRaw) ≫
            W.jCutRange p := by simp only [Category.assoc]
      _ = ∑ h, W.cutGramPart p h := by
          rw [hp.jCutGram_split hP hX, Preadditive.sum_comp]
          exact Finset.sum_congr rfl fun h _ => (hp.cutGramPart_range h).1
  refine comp_count (W.jCutRange p) hp.jCutRange_idem hJ0 (fun i => c • W.cutGramPart p (e i))
    (fun i => hp.cutGramPart_idem hZ (e i)) (fun i j => hp.cutGramPart_comm hZ hX (e i) (e j) c) (fun i => ?_)
    (c * ρ) ?_
  · rw [Linear.smul_comp, Linear.comp_smul, (hp.cutGramPart_range (e i)).1, (hp.cutGramPart_range (e i)).2]
  · rw [Preadditive.comp_sum]
    simp only [Linear.comp_smul, (hp.cutGramPart_range _).2]
    rw [← Finset.smul_sum, e.sum_comp (fun h => W.cutGramPart p h), ← hsum, hgram, smul_smul]

/-- **The Gram of the product on `J` counts**, the Gram written as `v^* v` for the product `v` between the
range projections. -/
theorem jCutGram_count_adj (hZ : W.CentreFacts) (hP : Cr.PairsPass) (hX : W.EndCutPasses p)
    (hJ0 : W.jCutRange p ≠ 0) {ρ : ℂ}
    (hgram : D.adjoint ((W.jCutRange p ⊗ₘ W.jCutRange p) ≫ Cr.pairMulRaw ≫ W.jCutRange p) ≫
      (W.jCutRange p ⊗ₘ W.jCutRange p) ≫ Cr.pairMulRaw ≫ W.jCutRange p = ρ • W.jCutRange p) :
    ∃ n : ℕ, n ≤ Fintype.card (K.KR.ι × K.KL.ι) ∧ (((W.V.dB : ℂ) * (W.k : ℂ) ^ 2) ^ 2) * ρ = n := by
  refine hp.jCutGram_count hZ hP hX hJ0 ?_
  rw [← hgram, D.adjoint_comp, D.adjoint_comp, adjoint_tensorHom', hp.jCutRange_adjoint]
  simp only [Category.assoc]
  rw [tensorHom_comp_tensorHom_assoc, hp.jCutRange_idem]

end EndCutUnits


end CutVacuumCentre

end SymPlGH.Evaluation.Odd.Fine
