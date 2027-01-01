module

public import SymPlGH.Evaluation.Odd.Record.Cut.CutJEndCutOf
public import SymPlGH.Evaluation.Odd.Record.Cut.CutJPartialTrace

/-!
# The laws of an end cut from its maps (Lemma 15.17)

Lemma 15.17 (the ordinary end cuts select the diagonal part: multiplication on either
side by a block unit preserves loops by the two module laws. Thus on opened copies these are commuting
orthogonal projections; the grade projections, the `Z` controls and the crossed-commutant projections are kept by the
crossings), Lemma 15.17 (the Frobenius identity and the positive partial trace), Lemma 15.17 (the end cut through the
passage of the vacuum is not a sum of literal units).

At a cut with crossings and a vacuum `W`, an endomorphism `D` of the host letter has **the maps of an end cut**
(`CutVacuumCentre.EndCutMaps`) when it is a self-adjoint idempotent, a module map on both sides over its range,
commuting with the grades and the loop projection of the whole host, fixing the vacuum, natural for both strands and
passing the host in the passing slot of the host cable. No block unit enters. With the cut loops `Λᴰ_g = D Λ_g` and
the cut supports `sᴰ_a = m (Λᴰ_(-a) ⊗ Λᴰ_a) m^* η`:

* `EndCutMaps.jCutGram_split`, `EndCutMaps.jCutGram_count_adj`: the Gram of the product on `J = (D ⊗ D) J′` is a sum
  of commuting idempotents, and a scalar Gram counts;
* `EndCutMaps.jCutRange_pairMul_supp`, `EndCutMaps.jCutRangeMul_frobenius`: the product on `J`;
* `EndCutMaps.jCutRange_partialTrace_gram`: the partial trace of `J` is the Gram on the pair of units;
* `EndCutMaps.endCutLaws`: **the maps of an end cut give its laws** (`EndCutLaws`).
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

/-- **The maps of an end cut** (Lemma 15.17): a self-adjoint idempotent of the host letter, a module map on either side
over its range, commuting with the grade projections and with the loop projection of the whole host, fixing the
vacuum, natural for both strands, and passing the host in the passing slot of the host cable. -/
structure EndCutMaps (Dw : K.hostObj ⟶ K.hostObj) : Prop where
  idem : Dw ≫ Dw = Dw
  adjoint : D.adjoint Dw = Dw
  mul_left : ∀ {Z : C} {ℓ : Z ⟶ K.hostObj}, ℓ ≫ Dw = ℓ →
    ((ℓ ▷ K.hostObj) ≫ K.hostMul) ≫ Dw = (Z ◁ Dw) ≫ (ℓ ▷ K.hostObj) ≫ K.hostMul
  mul_right : ∀ {Z : C} {ℓ : Z ⟶ K.hostObj}, ℓ ≫ Dw = ℓ →
    ((K.hostObj ◁ ℓ) ≫ K.hostMul) ≫ Dw = (Dw ▷ Z) ≫ (K.hostObj ◁ ℓ) ≫ K.hostMul
  hostProj_comm : ∀ g : K.KR.ι × K.KL.ι, Dw ≫ K.hostProj g = K.hostProj g ≫ Dw
  loopProjH_comm : Dw ≫ W.whole.loopProjH = W.whole.loopProjH ≫ Dw
  vac : W.V.e ≫ Dw = W.V.e
  natural : ∀ q : Bool, (Cr.Xs q).Natural Dw
  flips : DetectorPassage.Flips Cr.hostDetector Cr.hostDetector Dw K.hostObj

/-- **The cut loops of grade `g`** of an end cut `D`: `Λᴰ_g = D Λ_g`. -/
def loopCutW (Dw : K.hostObj ⟶ K.hostObj) (g : K.KR.ι × K.KL.ι) : K.hostObj ⟶ K.hostObj :=
  Dw ≫ (W.piece g).loopProjH

/-- **The cut support of grade `a`** of an end cut `D`: `sᴰ_a = m (Λᴰ_(-a) ⊗ Λᴰ_a) m^* η`. -/
def cutSupportW (Dw : K.hostObj ⟶ K.hostObj) (a : K.KR.ι × K.KL.ι) : 𝟙_ C ⟶ K.hostObj :=
  K.hostCup ≫ (W.loopCutW Dw (-a) ⊗ₘ W.loopCutW Dw a) ≫ K.hostMul

/-- The right multiplications by the cut supports of the grades `k - h` and `-h` on the grades of the range. -/
def cutGramDiagW (Dw : K.hostObj ⟶ K.hostObj) (h : K.KR.ι × K.KL.ι) :
    K.hostObj ⊗ K.hostObj ⟶ K.hostObj ⊗ K.hostObj :=
  W.gradeDiag (fun k => stateRMul K.hostMul (W.cutSupportW Dw (k - h)))
    (fun _ => stateRMul K.hostMul (W.cutSupportW Dw (-h)))

/-- **The part of the Gram of the product on `J` at the grade `h` of the second pair**:
`Fᴰ_h = (D ⊗ D) Σ_k (Λ_k ⊗ Λ_(-k)) (R_(sᴰ_(k-h)) ⊗ R_(sᴰ_(-h)))`. -/
def cutGramPartW (Dw : K.hostObj ⟶ K.hostObj) (h : K.KR.ι × K.KL.ι) :
    K.hostObj ⊗ K.hostObj ⟶ K.hostObj ⊗ K.hostObj :=
  (Dw ⊗ₘ Dw) ≫ W.cutGramDiagW Dw h

variable {W} {Dw : K.hostObj ⟶ K.hostObj}

/-- The cut range is `Dw` on both factors followed by the uncut range. -/
theorem jCutRangeW_eq : W.jCutRangeW Dw = (Dw ⊗ₘ Dw) ≫ W.jUncutRange := rfl

namespace EndCutMaps

variable (hm : W.EndCutMaps Dw)
include hm

/-- **An end cut fixes the vacuum.** -/
theorem vac_endCut {Z : C} {f : Z ⟶ K.hostObj} (hf : f ≫ W.V.e = f) : f ≫ Dw = f := by
  rw [← hf, Category.assoc, hm.vac]

/-- The end cuts on both letters commute with the total-zero projection. -/
theorem endCutPair_totalZero_comm : (Dw ⊗ₘ Dw) ≫ K.totalZero = K.totalZero ≫ (Dw ⊗ₘ Dw) := by
  unfold CutStrands.totalZero
  rw [Preadditive.comp_sum, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, hm.hostProj_comm, hm.hostProj_comm]

/-- The end cuts on both letters fix the pair of host units. -/
theorem unitPair_endCutPair : K.unitPair ≫ (Dw ⊗ₘ Dw) = K.unitPair := by
  have hu : K.hostUnitPt ≫ Dw = K.hostUnitPt := by
    refine hm.vac_endCut ?_
    rw [W.e_proj_zero]
    exact K.hostUnit_proj_zero
  rw [ptensor_comp, hu]

/-- The end cuts on both letters commute with the range before the end cuts. -/
theorem endCutPair_comm : (Dw ⊗ₘ Dw) ≫ W.jUncutRange = W.jUncutRange ≫ (Dw ⊗ₘ Dw) := by
  unfold jUncutRange
  rw [← Category.assoc, tensorHom_comp_tensorHom, hm.loopProjH_comm, ← tensorHom_comp_tensorHom,
    Category.assoc, hm.endCutPair_totalZero_comm, Category.assoc]

/-- **The range `J` is idempotent.** -/
theorem jCutRange_idem : W.jCutRangeW Dw ≫ W.jCutRangeW Dw = W.jCutRangeW Dw := by
  unfold jCutRangeW
  rw [Category.assoc, ← Category.assoc W.jUncutRange, ← hm.endCutPair_comm, Category.assoc, W.jUncutRange_idem,
    ← Category.assoc, tensorHom_comp_tensorHom, hm.idem]

/-- **The range `J` is self-adjoint.** -/
theorem jCutRange_adjoint : D.adjoint (W.jCutRangeW Dw) = W.jCutRangeW Dw := by
  unfold jCutRangeW
  rw [D.adjoint_comp, W.jUncutRange_adjoint, adjoint_tensorHom', hm.adjoint, ← hm.endCutPair_comm]


/-- The end cut commutes with the loop projection of every grade. -/
theorem endCut_piece_comm (g : K.KR.ι × K.KL.ι) :
    Dw ≫ (W.piece g).loopProjH = (W.piece g).loopProjH ≫ Dw := by
  rw [W.piece_loopProjH_eq', ← Category.assoc, hm.loopProjH_comm, Category.assoc,
    hm.hostProj_comm, Category.assoc]

/-- The loop cut as the loop projection followed by the end cut. -/
theorem loopCut_eq' (g : K.KR.ι × K.KL.ι) : W.loopCutW Dw g = (W.piece g).loopProjH ≫ Dw :=
  hm.endCut_piece_comm g

/-- The loop cuts are idempotent. -/
theorem loopCut_idem (g : K.KR.ι × K.KL.ι) : W.loopCutW Dw g ≫ W.loopCutW Dw g = W.loopCutW Dw g := by
  unfold loopCutW
  rw [Category.assoc, ← Category.assoc (W.piece g).loopProjH, ← hm.endCut_piece_comm, Category.assoc,
    (W.piece g).loopProjH_idem, ← Category.assoc, hm.idem]

/-- The loop cuts are orthogonal. -/
theorem loopCut_orth (k l : K.KR.ι × K.KL.ι) :
    W.loopCutW Dw k ≫ W.loopCutW Dw l = if k = l then W.loopCutW Dw k else 0 := by
  unfold loopCutW
  rw [Category.assoc, ← Category.assoc (W.piece k).loopProjH, ← hm.endCut_piece_comm, Category.assoc,
    W.piece_loopProjH_orth, ← Category.assoc, hm.idem]
  split_ifs <;> simp

/-- The loop cuts are self-adjoint. -/
theorem loopCut_adjoint (g : K.KR.ι × K.KL.ι) : D.adjoint (W.loopCutW Dw g) = W.loopCutW Dw g := by
  unfold loopCutW
  rw [D.adjoint_comp, (W.piece g).adjoint_loopProjH, hm.adjoint, ← hm.endCut_piece_comm]

/-- The loop cut absorbs the end cut on the right. -/
theorem loopCut_endCut (g : K.KR.ι × K.KL.ι) : W.loopCutW Dw g ≫ Dw = W.loopCutW Dw g := by
  rw [hm.loopCut_eq', Category.assoc, hm.idem]

/-- The loop cut absorbs the loop projection on the right. -/
theorem loopCut_piece (g : K.KR.ι × K.KL.ι) : W.loopCutW Dw g ≫ (W.piece g).loopProjH = W.loopCutW Dw g := by
  unfold loopCutW
  rw [Category.assoc, (W.piece g).loopProjH_idem]

/-- The loop cut absorbs the host projection on the right. -/
theorem loopCut_proj (g : K.KR.ι × K.KL.ι) : W.loopCutW Dw g ≫ K.hostProj g = W.loopCutW Dw g := by
  unfold loopCutW
  rw [Category.assoc, W.piece_loopProjH_proj]

/-- The loop cut absorbs the host projection on the left. -/
theorem proj_loopCut (g : K.KR.ι × K.KL.ι) : K.hostProj g ≫ W.loopCutW Dw g = W.loopCutW Dw g := by
  unfold loopCutW
  rw [← Category.assoc, ← hm.hostProj_comm, Category.assoc, W.piece_loopProjH_eq,
    ← Category.assoc (K.hostProj g), K.hostProj_idem]

/-! #### The end cut fixes the vacuum -/

/-- **The cut loops of grade zero are the loops of grade zero**: `Λᴰ_0 = Λ_0`. -/
theorem loopCut_zero : W.loopCutW Dw 0 = (W.piece 0).loopProjH := by
  rw [hm.loopCut_eq']
  refine hm.vac_endCut ?_
  rw [W.e_proj_zero, W.piece_loopProjH_proj]

/-! #### The cut loops move the grades -/

/-- **The cut loops of grade `a` move the grade of a product on the left**: `Λᴰ_b(ℓ x) = ℓ Λᴰ_(b - a)(x)` for `ℓ` a
cut loop of grade `a`. -/
theorem loopCut_mul_grade_left (a b : K.KR.ι × K.KL.ι) :
    (W.loopCutW Dw a ▷ K.hostObj) ≫ K.hostMul ≫ W.loopCutW Dw b =
      (W.loopCutW Dw a ▷ K.hostObj) ≫ (K.hostObj ◁ W.loopCutW Dw (b - a)) ≫ K.hostMul := by
  have hmul := hm.mul_left (hm.loopCut_endCut a)
  have hg := W.loopProjH_mul_grade_left a b
  have hl : (W.loopCutW Dw a ▷ K.hostObj) ≫ K.hostMul ≫ (W.piece b).loopProjH =
      (W.loopCutW Dw a ▷ K.hostObj) ≫ (K.hostObj ◁ (W.piece (b - a)).loopProjH) ≫ K.hostMul := by
    unfold loopCutW
    simp only [comp_whiskerRight, Category.assoc]
    rw [hg]
  calc (W.loopCutW Dw a ▷ K.hostObj) ≫ K.hostMul ≫ W.loopCutW Dw b
      = (W.loopCutW Dw a ▷ K.hostObj) ≫ K.hostMul ≫ Dw ≫ (W.piece b).loopProjH := rfl
    _ = (K.hostObj ◁ Dw) ≫ (W.loopCutW Dw a ▷ K.hostObj) ≫ K.hostMul ≫ (W.piece b).loopProjH := by
        rw [reassoc_of% hmul]
    _ = (K.hostObj ◁ Dw) ≫ (W.loopCutW Dw a ▷ K.hostObj) ≫ (K.hostObj ◁ (W.piece (b - a)).loopProjH) ≫
          K.hostMul := by rw [hl]
    _ = _ := by
        rw [whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc]
        rfl

/-- **The cut loops of grade `a` move the grade of a product on the right**: `Λᴰ_b(x ℓ) = Λᴰ_(b - a)(x) ℓ`. -/
theorem loopCut_mul_grade_right (a b : K.KR.ι × K.KL.ι) :
    (K.hostObj ◁ W.loopCutW Dw a) ≫ K.hostMul ≫ W.loopCutW Dw b =
      (W.loopCutW Dw (b - a) ▷ K.hostObj) ≫ (K.hostObj ◁ W.loopCutW Dw a) ≫ K.hostMul := by
  have hmul := hm.mul_right (hm.loopCut_endCut a)
  have hg := W.loopProjH_mul_grade_right a b
  have hl : (K.hostObj ◁ W.loopCutW Dw a) ≫ K.hostMul ≫ (W.piece b).loopProjH =
      ((W.piece (b - a)).loopProjH ▷ K.hostObj) ≫ (K.hostObj ◁ W.loopCutW Dw a) ≫ K.hostMul := by
    unfold loopCutW
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [hg, whisker_exchange_assoc]
  calc (K.hostObj ◁ W.loopCutW Dw a) ≫ K.hostMul ≫ W.loopCutW Dw b
      = (K.hostObj ◁ W.loopCutW Dw a) ≫ K.hostMul ≫ Dw ≫ (W.piece b).loopProjH := rfl
    _ = (Dw ▷ K.hostObj) ≫ (K.hostObj ◁ W.loopCutW Dw a) ≫ K.hostMul ≫ (W.piece b).loopProjH := by
        rw [reassoc_of% hmul]
    _ = (Dw ▷ K.hostObj) ≫ ((W.piece (b - a)).loopProjH ▷ K.hostObj) ≫ (K.hostObj ◁ W.loopCutW Dw a) ≫
          K.hostMul := by rw [hl]
    _ = _ := by
        rw [← comp_whiskerRight_assoc]
        rfl

/-! #### The homogeneous products of the cut loops -/

/-- **The homogeneous products of the cut loops are coisometric onto their grade, up to the cut support of the
second factor** (Lemma 15.17, retaining only the middle index `i` in the cup): on `Λᴰ_(g+h)`,
`m (Λᴰ_g ⊗ Λᴰ_h) m^*` is the right multiplication by `sᴰ_h`. -/
theorem loopCut_coproduct (g h : K.KR.ι × K.KL.ι) :
    W.loopCutW Dw (g + h) ≫ D.adjoint K.hostMul ≫ (W.loopCutW Dw g ⊗ₘ W.loopCutW Dw h) ≫ K.hostMul =
      W.loopCutW Dw (g + h) ≫ (ρ_ K.hostObj).inv ≫ (K.hostObj ◁ W.cutSupportW Dw h) ≫ K.hostMul := by
  have e : g - (g + h) = -h := by abel
  have k1 := hm.loopCut_mul_grade_left (g + h) g
  rw [e] at k1
  unfold cutSupportW
  conv_lhs => rw [Cr.adjoint_hostMul_right, MonoidalCategory.tensorHom_def (W.loopCutW Dw g) (W.loopCutW Dw h)]
  conv_rhs => rw [MonoidalCategory.tensorHom_def (W.loopCutW Dw (-h)) (W.loopCutW Dw h)]
  simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp]
  rw [MonoidalCategory.rightUnitor_inv_naturality_assoc,
    MonoidalCategory.rightUnitor_inv_naturality_assoc,
    ← MonoidalCategory.whisker_exchange_assoc (f := W.loopCutW Dw (g + h)) (g := K.hostCup),
    ← MonoidalCategory.whisker_exchange_assoc (f := W.loopCutW Dw (g + h)) (g := K.hostCup),
    MonoidalCategory.associator_inv_naturality_left_assoc,
    ← MonoidalCategory.comp_whiskerRight_assoc, ← MonoidalCategory.comp_whiskerRight_assoc,
    Category.assoc, k1]
  simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]
  rw [← MonoidalCategory.whisker_exchange_assoc (f := K.hostMul) (g := W.loopCutW Dw h), Cr.hostMul_assoc]
  monoidal

/-- **The homogeneous coproducts of the cut loops on a grade**: on `Λᴰ_k`, `m (Λᴰ_g ⊗ Λᴰ_a) m^*` is the right
multiplication by `sᴰ_a` when `g + a = k`, and zero otherwise. -/
theorem loopCut_coproduct_ite (k g a : K.KR.ι × K.KL.ι) :
    W.loopCutW Dw k ≫ D.adjoint K.hostMul ≫ (W.loopCutW Dw g ⊗ₘ W.loopCutW Dw a) ≫ K.hostMul =
      if g + a = k then W.loopCutW Dw k ≫ stateRMul K.hostMul (W.cutSupportW Dw a) else 0 := by
  split_ifs with hk
  · subst hk
    exact hm.loopCut_coproduct g a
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
    have hk' : W.loopCutW Dw k = W.loopCutW Dw k ≫ K.hostProj k := (hm.loopCut_proj k).symm
    have hga : W.loopCutW Dw g ⊗ₘ W.loopCutW Dw a =
        (K.hostProj g ⊗ₘ K.hostProj a) ≫ (W.loopCutW Dw g ⊗ₘ W.loopCutW Dw a) := by
      rw [tensorHom_comp_tensorHom, hm.proj_loopCut, hm.proj_loopCut]
    rw [hk', hga]
    simp only [Category.assoc]
    rw [reassoc_of% h0, Limits.zero_comp, Limits.comp_zero]

/-- **The homogeneous products of the cut loops are isometric on the product balanced over `L_0`**: on
`Λᴰ_g ⊗ Λᴰ_h`, `m^* m` inserts the cup of `L_0` between the two factors. -/
theorem loopCut_balanced (g h : K.KR.ι × K.KL.ι) :
    (W.loopCutW Dw g ⊗ₘ W.loopCutW Dw h) ≫ K.hostMul ≫ D.adjoint K.hostMul ≫ (W.loopCutW Dw g ⊗ₘ W.loopCutW Dw h) =
      (W.loopCutW Dw g ⊗ₘ W.loopCutW Dw h) ≫
        cupBetween (K.hostCup ≫ ((W.piece 0).loopProjH ⊗ₘ (W.piece 0).loopProjH)) ≫ (K.hostMul ⊗ₘ K.hostMul) := by
  have k1 := hm.loopCut_mul_grade_left g g
  have k2 := hm.loopCut_mul_grade_right h h
  rw [sub_self, hm.loopCut_zero] at k1 k2
  calc (W.loopCutW Dw g ⊗ₘ W.loopCutW Dw h) ≫ K.hostMul ≫ D.adjoint K.hostMul ≫ (W.loopCutW Dw g ⊗ₘ W.loopCutW Dw h)
      = cupBetween K.hostCup ≫
          (((W.loopCutW Dw g ▷ K.hostObj) ≫ K.hostMul ≫ W.loopCutW Dw g) ⊗ₘ
            ((K.hostObj ◁ W.loopCutW Dw h) ≫ K.hostMul ≫ W.loopCutW Dw h)) := by
        rw [reassoc_of% Cr.hostMul_comul, reassoc_of% (cupBetween_natural K.hostCup _ _),
          tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom, Category.assoc, Category.assoc]
    _ = cupBetween K.hostCup ≫
          (((K.hostObj ◁ (W.piece 0).loopProjH) ≫ (W.loopCutW Dw g ▷ K.hostObj) ≫ K.hostMul) ⊗ₘ
          (((W.piece 0).loopProjH ▷ K.hostObj) ≫ (K.hostObj ◁ W.loopCutW Dw h) ≫ K.hostMul)) := by
        rw [k1, k2, MonoidalCategory.whisker_exchange_assoc]
    _ = (cupBetween K.hostCup ≫
          ((K.hostObj ◁ (W.piece 0).loopProjH) ⊗ₘ ((W.piece 0).loopProjH ▷ K.hostObj))) ≫
          ((W.loopCutW Dw g ▷ K.hostObj) ⊗ₘ (K.hostObj ◁ W.loopCutW Dw h)) ≫ (K.hostMul ⊗ₘ K.hostMul) := by
        rw [Category.assoc, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
    _ = _ := by
        rw [← cupBetween_comp, ← reassoc_of% (cupBetween_natural _ (W.loopCutW Dw g) (W.loopCutW Dw h))]

/-! #### The cut supports -/

/-- The product of two cut loops of opposite grades is a loop of grade zero. -/
theorem loopCut_pair_loop (a : K.KR.ι × K.KL.ι) :
    (W.loopCutW Dw (-a) ⊗ₘ W.loopCutW Dw a) ≫ K.hostMul ≫ (W.piece 0).loopProjH =
      (W.loopCutW Dw (-a) ⊗ₘ W.loopCutW Dw a) ≫ K.hostMul := by
  have h := W.loopProjH_mul_grade (-a) a
  rw [neg_add_cancel] at h
  have hw : W.loopCutW Dw (-a) ⊗ₘ W.loopCutW Dw a =
      (W.loopCutW Dw (-a) ⊗ₘ W.loopCutW Dw a) ≫ ((W.piece (-a)).loopProjH ⊗ₘ (W.piece a).loopProjH) := by
    rw [tensorHom_comp_tensorHom, hm.loopCut_piece, hm.loopCut_piece]
  rw [hw]
  simp only [Category.assoc]
  rw [h]

/-- The cut support is a loop of grade zero. -/
theorem cutSupport_loop (a : K.KR.ι × K.KL.ι) :
    W.cutSupportW Dw a ≫ (W.piece 0).loopProjH = W.cutSupportW Dw a := by
  unfold cutSupportW
  simp only [Category.assoc]
  rw [hm.loopCut_pair_loop]

/-- The cut support lies in the range of the end cut. -/
theorem cutSupport_endCut (a : K.KR.ι × K.KL.ι) : W.cutSupportW Dw a ≫ Dw = W.cutSupportW Dw a := by
  have hmul := hm.mul_left (hm.loopCut_endCut (-a))
  have hmul' : (W.loopCutW Dw (-a) ▷ K.hostObj) ≫ K.hostMul ≫ Dw =
      (K.hostObj ◁ Dw) ≫ (W.loopCutW Dw (-a) ▷ K.hostObj) ≫ K.hostMul := by
    rw [← Category.assoc, hmul]
  unfold cutSupportW
  rw [MonoidalCategory.tensorHom_def']
  simp only [Category.assoc]
  rw [hmul', ← MonoidalCategory.whiskerLeft_comp_assoc, hm.loopCut_endCut]

/-- The right multiplication by a state in the range of the end cut commutes with the end cut. -/
theorem endCut_rmul_comm {s : 𝟙_ C ⟶ K.hostObj} (hs : s ≫ Dw = s) :
    Dw ≫ stateRMul K.hostMul s = stateRMul K.hostMul s ≫ Dw := by
  have hmul := hm.mul_right hs
  have hmul' : (K.hostObj ◁ s) ≫ K.hostMul ≫ Dw = (Dw ▷ 𝟙_ C) ≫ (K.hostObj ◁ s) ≫ K.hostMul := by
    rw [← Category.assoc, hmul]
  unfold stateRMul
  simp only [Category.assoc]
  rw [hmul', rightUnitor_inv_naturality_assoc]

/-- **The cut supports are idempotents after scaling by `d_B k²`.** -/
theorem cutSupport_mul_self (hZ : W.CentreFacts) (a : K.KR.ι × K.KL.ι) :
    W.cutSupportW Dw a ≫ stateRMul K.hostMul (W.cutSupportW Dw a) =
      (((W.V.dB : ℂ) * (W.k : ℂ) ^ 2)⁻¹) • W.cutSupportW Dw a := by
  have X1 : (W.piece 0).loopProjH ≫ stateRMul K.hostMul (W.cutSupportW Dw a) = (W.piece 0).loopProjH ≫
      D.adjoint K.hostMul ≫ (W.loopCutW Dw (-a) ⊗ₘ W.loopCutW Dw a) ≫ K.hostMul := by
    have h := hm.loopCut_coproduct_ite 0 (-a) a
    rw [ite_eq_left (neg_add_cancel a), hm.loopCut_zero] at h
    exact h.symm
  have X2 := hm.loopCut_pair_loop a
  have X3 := hm.loopCut_balanced (-a) a
  have X4 : cupBetween (K.hostCup ≫ ((W.piece 0).loopProjH ⊗ₘ (W.piece 0).loopProjH)) ≫
      (K.hostMul ⊗ₘ K.hostMul) ≫ K.hostMul = (((W.V.dB : ℂ) * (W.k : ℂ) ^ 2)⁻¹) • K.hostMul := by
    have hs : (K.hostCup ≫ ((W.piece 0).loopProjH ⊗ₘ (W.piece 0).loopProjH)) ≫ K.hostMul = W.support 0 := by
      unfold support
      rw [neg_zero, Category.assoc]
    rw [W.cupBetween_mul, hs, W.support_zero hZ, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
      Linear.comp_smul, Cr.hostUnit_mul, MonoidalLinear.whiskerLeft_smul, MonoidalCategory.whiskerLeft_id,
      Linear.smul_comp, Category.id_comp]
  have key : (W.loopCutW Dw (-a) ⊗ₘ W.loopCutW Dw a) ≫ K.hostMul ≫ stateRMul K.hostMul (W.cutSupportW Dw a) =
      (((W.V.dB : ℂ) * (W.k : ℂ) ^ 2)⁻¹) • ((W.loopCutW Dw (-a) ⊗ₘ W.loopCutW Dw a) ≫ K.hostMul) := by
    calc (W.loopCutW Dw (-a) ⊗ₘ W.loopCutW Dw a) ≫ K.hostMul ≫ stateRMul K.hostMul (W.cutSupportW Dw a)
        = (W.loopCutW Dw (-a) ⊗ₘ W.loopCutW Dw a) ≫ K.hostMul ≫ (W.piece 0).loopProjH ≫
            stateRMul K.hostMul (W.cutSupportW Dw a) := by
          rw [reassoc_of% X2]
      _ = (W.loopCutW Dw (-a) ⊗ₘ W.loopCutW Dw a) ≫ K.hostMul ≫ (W.piece 0).loopProjH ≫
            D.adjoint K.hostMul ≫ (W.loopCutW Dw (-a) ⊗ₘ W.loopCutW Dw a) ≫ K.hostMul := by
          rw [X1]
      _ = (W.loopCutW Dw (-a) ⊗ₘ W.loopCutW Dw a) ≫ K.hostMul ≫
            D.adjoint K.hostMul ≫ (W.loopCutW Dw (-a) ⊗ₘ W.loopCutW Dw a) ≫ K.hostMul := by
          rw [reassoc_of% X2]
      _ = (W.loopCutW Dw (-a) ⊗ₘ W.loopCutW Dw a) ≫
            cupBetween (K.hostCup ≫ ((W.piece 0).loopProjH ⊗ₘ (W.piece 0).loopProjH)) ≫
            (K.hostMul ⊗ₘ K.hostMul) ≫ K.hostMul := by
          rw [reassoc_of% X3]
      _ = _ := by rw [X4, Linear.comp_smul]
  have hs1 : W.cutSupportW Dw a = ((λ_ (𝟙_ C)).inv ≫ (K.KR.A.unit ⊗ₘ K.KL.A.unit)) ≫ (W.piece 0).loopProjH ≫
      stateRMul K.hostMul (W.cutSupportW Dw a) := by
    rw [← Category.assoc _ (W.piece 0).loopProjH, W.unit_loop hZ, W.unit_rmul]
  calc W.cutSupportW Dw a ≫ stateRMul K.hostMul (W.cutSupportW Dw a)
      = (((λ_ (𝟙_ C)).inv ≫ (K.KR.A.unit ⊗ₘ K.KL.A.unit)) ≫ (W.piece 0).loopProjH ≫
          stateRMul K.hostMul (W.cutSupportW Dw a)) ≫ stateRMul K.hostMul (W.cutSupportW Dw a) :=
        congrArg (· ≫ stateRMul K.hostMul (W.cutSupportW Dw a)) hs1
    _ = ((λ_ (𝟙_ C)).inv ≫ (K.KR.A.unit ⊗ₘ K.KL.A.unit)) ≫ (W.piece 0).loopProjH ≫ D.adjoint K.hostMul ≫
          (W.loopCutW Dw (-a) ⊗ₘ W.loopCutW Dw a) ≫ K.hostMul ≫ stateRMul K.hostMul (W.cutSupportW Dw a) := by
        rw [X1]; simp only [Category.assoc]
    _ = (((W.V.dB : ℂ) * (W.k : ℂ) ^ 2)⁻¹) • (((λ_ (𝟙_ C)).inv ≫ (K.KR.A.unit ⊗ₘ K.KL.A.unit)) ≫
          (W.piece 0).loopProjH ≫ D.adjoint K.hostMul ≫
          (W.loopCutW Dw (-a) ⊗ₘ W.loopCutW Dw a) ≫ K.hostMul) := by
        rw [key]; simp only [Linear.comp_smul]
    _ = _ := by rw [← X1, ← hs1]

/-- **The cut support is natural for both strands.** -/
theorem cutSupport_natural (q : Bool) (a : K.KR.ι × K.KL.ι) : (Cr.Xs q).Natural (W.cutSupportW Dw a) :=
  natural_comp (CutStrands.natural_hostCup Cr q) (natural_comp
    (natural_tensorHom (natural_comp (hm.natural q) (W.natural_piece_loopProjH q (-a)))
      (natural_comp (hm.natural q) (W.natural_piece_loopProjH q a)))
    (Cr.strand_natural_hostMul q))


/-- A diagonal family whose maps commute with the end cut commutes with the end cuts on both letters. -/
theorem endCutPair_gradeDiag_comm (A B : K.KR.ι × K.KL.ι → (K.hostObj ⟶ K.hostObj))
    (hA : ∀ k, Dw ≫ A k = A k ≫ Dw) (hB : ∀ k, Dw ≫ B k = B k ≫ Dw) :
    (Dw ⊗ₘ Dw) ≫ W.gradeDiag A B = W.gradeDiag A B ≫ (Dw ⊗ₘ Dw) := by
  have e1 : ∀ k, Dw ≫ (W.piece k).loopProjH ≫ A k = (W.piece k).loopProjH ≫ A k ≫ Dw := by
    intro k; rw [← Category.assoc, hm.endCut_piece_comm, Category.assoc, hA]
  have e2 : ∀ k, Dw ≫ (W.piece (-k)).loopProjH ≫ B k = (W.piece (-k)).loopProjH ≫ B k ≫ Dw := by
    intro k; rw [← Category.assoc, hm.endCut_piece_comm, Category.assoc, hB]
  unfold gradeDiag
  rw [Preadditive.comp_sum, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [tensorHom_comp_tensorHom, Category.assoc]
  rw [e1, e2]

/-- The cut Gram diagonal at a piece. -/
theorem cutGramDiag_piece (h : K.KR.ι × K.KL.ι) :
    (∀ k, (W.piece k).loopProjH ≫ stateRMul K.hostMul (W.cutSupportW Dw (k - h)) =
      stateRMul K.hostMul (W.cutSupportW Dw (k - h)) ≫ (W.piece k).loopProjH) ∧
    (∀ k, (W.piece (-k)).loopProjH ≫ stateRMul K.hostMul (W.cutSupportW Dw (-h)) =
      stateRMul K.hostMul (W.cutSupportW Dw (-h)) ≫ (W.piece (-k)).loopProjH) :=
  ⟨fun k => W.loopProjH_rmul_comm (hm.cutSupport_loop _) k, fun k => W.loopProjH_rmul_comm (hm.cutSupport_loop _) (-k)⟩

/-- The end cuts commute with the cut Gram diagonal. -/
theorem endCutPair_cutGramDiag_comm (h : K.KR.ι × K.KL.ι) :
    (Dw ⊗ₘ Dw) ≫ W.cutGramDiagW Dw h = W.cutGramDiagW Dw h ≫ (Dw ⊗ₘ Dw) :=
  hm.endCutPair_gradeDiag_comm _ _ (fun _ => hm.endCut_rmul_comm (hm.cutSupport_endCut _))
    (fun _ => hm.endCut_rmul_comm (hm.cutSupport_endCut _))

/-- The cut Gram diagonals commute. -/
theorem cutGramDiag_comm (hZ : W.CentreFacts) (h h' : K.KR.ι × K.KL.ι) :
    W.cutGramDiagW Dw h ≫ W.cutGramDiagW Dw h' = W.cutGramDiagW Dw h' ≫ W.cutGramDiagW Dw h := by
  unfold cutGramDiagW
  rw [W.gradeDiag_comp _ _ _ _ (hm.cutGramDiag_piece h).1 (hm.cutGramDiag_piece h).2,
    W.gradeDiag_comp _ _ _ _ (hm.cutGramDiag_piece h').1 (hm.cutGramDiag_piece h').2]
  have hc : ∀ a b, stateRMul K.hostMul (W.cutSupportW Dw a) ≫ stateRMul K.hostMul (W.cutSupportW Dw b) =
      stateRMul K.hostMul (W.cutSupportW Dw b) ≫ stateRMul K.hostMul (W.cutSupportW Dw a) := by
    intro a b
    rw [stateRMul_comp Cr.hostMul_assoc, stateRMul_comp Cr.hostMul_assoc,
      hZ.comm (hm.cutSupport_loop a) (hm.cutSupport_loop b) (fun q => hm.cutSupport_natural q b)]
  simp only [hc]

/-- The scaled cut Gram diagonal is idempotent. -/
theorem cutGramDiag_idem (hZ : W.CentreFacts) (h : K.KR.ι × K.KL.ι) :
    ((((W.V.dB : ℂ) * (W.k : ℂ) ^ 2) ^ 2) • W.cutGramDiagW Dw h) ≫
        ((((W.V.dB : ℂ) * (W.k : ℂ) ^ 2) ^ 2) • W.cutGramDiagW Dw h) =
      (((W.V.dB : ℂ) * (W.k : ℂ) ^ 2) ^ 2) • W.cutGramDiagW Dw h := by
  have hb : ((W.V.dB : ℂ) * (W.k : ℂ) ^ 2) ≠ 0 :=
    mul_ne_zero (RangeCentre.dB_ne_zero (B := W.V)) (pow_ne_zero 2 W.k_ne_zero)
  have hs : ∀ a, stateRMul K.hostMul (W.cutSupportW Dw a) ≫ stateRMul K.hostMul (W.cutSupportW Dw a) =
      (((W.V.dB : ℂ) * (W.k : ℂ) ^ 2)⁻¹) • stateRMul K.hostMul (W.cutSupportW Dw a) := by
    intro a
    rw [stateRMul_comp Cr.hostMul_assoc, hm.cutSupport_mul_self hZ, stateRMul_smul]
  have hd : ∀ c : ℂ, W.gradeDiag (fun k => c • stateRMul K.hostMul (W.cutSupportW Dw (k - h)))
      (fun _ => c • stateRMul K.hostMul (W.cutSupportW Dw (-h))) = (c * c) • W.cutGramDiagW Dw h := by
    intro c
    unfold cutGramDiagW gradeDiag
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [CutStrands.smul_tensor_smul, Linear.comp_smul]
  rw [Linear.smul_comp, Linear.comp_smul, smul_smul]
  unfold cutGramDiagW
  rw [W.gradeDiag_comp _ _ _ _ (hm.cutGramDiag_piece h).1 (hm.cutGramDiag_piece h).2]
  simp only [hs]
  rw [hd, smul_smul]
  first | refine congrArg (fun t => t • _) ?_ | congr 1
  field_simp

/-- The cut Gram diagonal absorbs the uncut range. -/
theorem cutGramDiag_uncut (h : K.KR.ι × K.KL.ι) :
    W.cutGramDiagW Dw h ≫ W.jUncutRange = W.cutGramDiagW Dw h ∧
      W.jUncutRange ≫ W.cutGramDiagW Dw h = W.cutGramDiagW Dw h := by
  have hid : ∀ k, (W.piece k).loopProjH ≫ 𝟙 K.hostObj = 𝟙 K.hostObj ≫ (W.piece k).loopProjH := fun k => by
    rw [Category.comp_id, Category.id_comp]
  refine ⟨?_, ?_⟩
  · unfold cutGramDiagW
    rw [W.jUncutRange_eq_gradeDiag, W.gradeDiag_comp _ _ _ _ (hm.cutGramDiag_piece h).1 (hm.cutGramDiag_piece h).2]
    simp only [Category.comp_id]
  · unfold cutGramDiagW
    rw [W.jUncutRange_eq_gradeDiag, W.gradeDiag_comp _ _ _ _ hid (fun k => hid (-k))]
    simp only [Category.id_comp]

/-- The parts of the Gram compose through the end cuts. -/
theorem cutGramPart_comp (h h' : K.KR.ι × K.KL.ι) (c c' : ℂ) :
    (c • W.cutGramPartW Dw h) ≫ (c' • W.cutGramPartW Dw h') =
      (Dw ⊗ₘ Dw) ≫ ((c • W.cutGramDiagW Dw h) ≫ (c' • W.cutGramDiagW Dw h')) := by
  unfold cutGramPartW
  simp only [Linear.smul_comp, Linear.comp_smul, Category.assoc]
  rw [← Category.assoc (W.cutGramDiagW Dw h), ← hm.endCutPair_cutGramDiag_comm, Category.assoc,
    ← Category.assoc (Dw ⊗ₘ Dw) (Dw ⊗ₘ Dw), tensorHom_comp_tensorHom,
    hm.idem]

/-- The scaled cut Gram part is idempotent. -/
theorem cutGramPart_idem (hZ : W.CentreFacts) (h : K.KR.ι × K.KL.ι) :
    ((((W.V.dB : ℂ) * (W.k : ℂ) ^ 2) ^ 2) • W.cutGramPartW Dw h) ≫
        ((((W.V.dB : ℂ) * (W.k : ℂ) ^ 2) ^ 2) • W.cutGramPartW Dw h) =
      (((W.V.dB : ℂ) * (W.k : ℂ) ^ 2) ^ 2) • W.cutGramPartW Dw h := by
  rw [hm.cutGramPart_comp, hm.cutGramDiag_idem hZ, cutGramPartW, Linear.comp_smul]

/-- The cut Gram parts commute. -/
theorem cutGramPart_comm (hZ : W.CentreFacts) (h h' : K.KR.ι × K.KL.ι) (c : ℂ) :
    (c • W.cutGramPartW Dw h) ≫ (c • W.cutGramPartW Dw h') =
      (c • W.cutGramPartW Dw h') ≫ (c • W.cutGramPartW Dw h) := by
  rw [hm.cutGramPart_comp, hm.cutGramPart_comp]
  congr 1
  rw [Linear.smul_comp, Linear.comp_smul, Linear.smul_comp, Linear.comp_smul, hm.cutGramDiag_comm hZ]

/-- The parts of the Gram lie in the range `J` on both sides. -/
theorem cutGramPart_range (h : K.KR.ι × K.KL.ι) :
    W.cutGramPartW Dw h ≫ W.jCutRangeW Dw = W.cutGramPartW Dw h ∧
      W.jCutRangeW Dw ≫ W.cutGramPartW Dw h = W.cutGramPartW Dw h := by
  have hDD : (Dw ⊗ₘ Dw) ≫ (Dw ⊗ₘ Dw) = Dw ⊗ₘ Dw := by
    rw [tensorHom_comp_tensorHom, hm.idem]
  refine ⟨?_, ?_⟩
  · unfold cutGramPartW
    rw [jCutRangeW_eq, Category.assoc, ← Category.assoc (W.cutGramDiagW Dw h), ← hm.endCutPair_cutGramDiag_comm,
      Category.assoc, (hm.cutGramDiag_uncut h).1, ← Category.assoc, hDD]
  · unfold cutGramPartW
    rw [jCutRangeW_eq, Category.assoc, ← Category.assoc W.jUncutRange, ← hm.endCutPair_comm, Category.assoc,
      (hm.cutGramDiag_uncut h).2, ← Category.assoc, hDD]

/-- The part of the Gram as a sum over the grades of the cut loops. -/
theorem cutGramPart_eq (h : K.KR.ι × K.KL.ι) :
    W.cutGramPartW Dw h = ∑ k, (W.loopCutW Dw k ⊗ₘ W.loopCutW Dw (-k)) ≫
      (stateRMul K.hostMul (W.cutSupportW Dw (k - h)) ⊗ₘ stateRMul K.hostMul (W.cutSupportW Dw (-h))) := by
  unfold cutGramPartW cutGramDiagW gradeDiag
  rw [Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Category.assoc, tensorHom_comp_tensorHom]
  rfl

/-- **The range `J` is the sum over the grades of the cut loops of opposite grades.** -/
theorem jCutRange_eq_sum : W.jCutRangeW Dw = ∑ k, W.loopCutW Dw k ⊗ₘ W.loopCutW Dw (-k) := by
  rw [jCutRangeW_eq, W.jUncutRange_eq_sum, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [tensorHom_comp_tensorHom]
  rfl

/-- **The range `J` of the passing pair keeps the host cable** `hostCable3`. -/
theorem jCutRange_cable3 (hP : Cr.PairsPass) :
    (W.jCutRangeW Dw ▷ K.hostObj) ≫ Cr.hostCable3 = Cr.hostCable3 ≫ (K.hostObj ◁ W.jCutRangeW Dw) := by
  have hD : ((Dw ⊗ₘ Dw) ▷ K.hostObj) ≫ Cr.hostCable3 =
      Cr.hostCable3 ≫ (K.hostObj ◁ (Dw ⊗ₘ Dw)) :=
    DetectorPassage.Flips.cable hm.flips hm.flips
  rw [jCutRangeW_eq, comp_whiskerRight, Category.assoc, W.jUncutRange_cable3 hP, ← Category.assoc, hD,
    Category.assoc, ← MonoidalCategory.whiskerLeft_comp]

/-- **The cut loops of the passed host are natural for `hostCable3`.** -/
theorem loopCut_passed3 (h : K.KR.ι × K.KL.ι) :
    ((K.hostObj ⊗ K.hostObj) ◁ W.loopCutW Dw h) ≫ Cr.hostCable3 =
      Cr.hostCable3 ≫ (W.loopCutW Dw h ▷ (K.hostObj ⊗ K.hostObj)) := by
  have hD : ((K.hostObj ⊗ K.hostObj) ◁ Dw) ≫ Cr.hostCable3 =
      Cr.hostCable3 ≫ (Dw ▷ (K.hostObj ⊗ K.hostObj)) :=
    DetectorPassage.cable_natural (Cr.hostDetector_natural fun q => hm.natural q)
      (Cr.hostDetector_natural fun q => hm.natural q)
  unfold loopCutW
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, W.piece_passed3, ← Category.assoc, hD, Category.assoc,
    ← comp_whiskerRight]

/-- **The rerouting of `J` and a grade of the second pair**: the letters carry `Λᴰ_h`, `Λᴰ_a`, `Λᴰ_(-a)`,
`Λᴰ_(-h)`, summed over `a`. -/
theorem jCutRange_pairRoute (hP : Cr.PairsPass) (h : K.KR.ι × K.KL.ι) :
    (W.jCutRangeW Dw ⊗ₘ (W.loopCutW Dw h ⊗ₘ W.loopCutW Dw (-h))) ≫ Cr.pairRoute =
      Cr.pairRoute ≫ ∑ a, ((W.loopCutW Dw h ⊗ₘ W.loopCutW Dw a) ⊗ₘ (W.loopCutW Dw (-a) ⊗ₘ W.loopCutW Dw (-h))) := by
  have hc : (W.jCutRangeW Dw ⊗ₘ W.loopCutW Dw h) ≫ Cr.hostCable3 =
      Cr.hostCable3 ≫ (W.loopCutW Dw h ⊗ₘ W.jCutRangeW Dw) := by
    rw [MonoidalCategory.tensorHom_def', Category.assoc, hm.jCutRange_cable3 hP, ← Category.assoc,
      hm.loopCut_passed3, Category.assoc, ← MonoidalCategory.tensorHom_def]
  rw [Cr.pairRoute_natural _ _ _ _ _ hc, hm.jCutRange_eq_sum, K.routeOut_sum]
  refine congrArg (Cr.pairRoute ≫ ·) (Finset.sum_congr rfl fun a _ => ?_)
  exact K.routeOut_tensor _ _ _ _

/-- **The Gram of the product on a grade of the second pair of `J` splits into the two letters.** -/
theorem pairMulRaw_gram_cut (hP : Cr.PairsPass) (h : K.KR.ι × K.KL.ι) :
    D.adjoint Cr.pairMulRaw ≫ (W.jCutRangeW Dw ⊗ₘ (W.loopCutW Dw h ⊗ₘ W.loopCutW Dw (-h))) ≫ Cr.pairMulRaw =
      ∑ a, ((D.adjoint K.hostMul ≫ (W.loopCutW Dw h ⊗ₘ W.loopCutW Dw a) ≫ K.hostMul) ⊗ₘ
        (D.adjoint K.hostMul ≫ (W.loopCutW Dw (-a) ⊗ₘ W.loopCutW Dw (-h)) ≫ K.hostMul)) := by
  rw [Cr.pairMulRaw_eq, D.adjoint_comp, adjoint_tensorHom', Category.assoc,
    reassoc_of% (hm.jCutRange_pairRoute hP h), reassoc_of% W.pairRoute_iso, Preadditive.sum_comp,
    Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom, Category.assoc, Category.assoc]

/-- **The Gram of the product on `J` splits by the grade of the second pair** (Lemma 15.17):
`J (2)^* (J ⊗ J) (2) = Σ_h Fᴰ_h`. -/
theorem jCutGram_split (hP : Cr.PairsPass) :
    W.jCutRangeW Dw ≫ D.adjoint Cr.pairMulRaw ≫ (W.jCutRangeW Dw ⊗ₘ W.jCutRangeW Dw) ≫ Cr.pairMulRaw =
      ∑ h, W.cutGramPartW Dw h := by
  rw [show W.jCutRangeW Dw ⊗ₘ W.jCutRangeW Dw = ∑ h, W.jCutRangeW Dw ⊗ₘ
      (W.loopCutW Dw h ⊗ₘ W.loopCutW Dw (-h)) by
    rw [← CategoryTheory.tensor_sum, ← hm.jCutRange_eq_sum]]
  rw [Preadditive.sum_comp, Preadditive.comp_sum, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [hm.pairMulRaw_gram_cut hP h, hm.jCutRange_eq_sum, Preadditive.sum_comp, hm.cutGramPart_eq]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Preadditive.comp_sum, Finset.sum_eq_single (k - h)]
  · rw [tensorHom_comp_tensorHom, hm.loopCut_coproduct_ite, hm.loopCut_coproduct_ite,
      ite_eq_left (by abel), ite_eq_left (by abel), ← tensorHom_comp_tensorHom]
  · intro a _ ha
    rw [tensorHom_comp_tensorHom, hm.loopCut_coproduct_ite,
      ite_eq_right (fun e => ha (by rw [← e]; abel)), MonoidalPreadditive.zero_tensor]
  · intro hn; exact absurd (Finset.mem_univ _) hn

/-- **The Gram of the product on `J` counts** (Lemma 15.17: `v v^*` on `J_(ij)` is the number of ways of writing a
grade of `H_i ∩ H_j` as a sum of two): when the Gram of the product on the range `J ≠ 0` is `ρ J`, the Gram
`(d_B k²)² ρ` of the scaled product is a natural number at most the number of grades. -/
theorem jCutGram_count (hZ : W.CentreFacts) (hP : Cr.PairsPass) (hJ0 : W.jCutRangeW Dw ≠ 0)
    {ρ : ℂ} (hgram : W.jCutRangeW Dw ≫ D.adjoint Cr.pairMulRaw ≫ (W.jCutRangeW Dw ⊗ₘ W.jCutRangeW Dw) ≫
      Cr.pairMulRaw ≫ W.jCutRangeW Dw = ρ • W.jCutRangeW Dw) :
    ∃ n : ℕ, n ≤ Fintype.card (K.KR.ι × K.KL.ι) ∧ (((W.V.dB : ℂ) * (W.k : ℂ) ^ 2) ^ 2) * ρ = n := by
  set c : ℂ := ((W.V.dB : ℂ) * (W.k : ℂ) ^ 2) ^ 2
  let e := (Fintype.equivFin (K.KR.ι × K.KL.ι)).symm
  have hsum : W.jCutRangeW Dw ≫ D.adjoint Cr.pairMulRaw ≫ (W.jCutRangeW Dw ⊗ₘ W.jCutRangeW Dw) ≫ Cr.pairMulRaw ≫
      W.jCutRangeW Dw = ∑ h, W.cutGramPartW Dw h := by
    calc W.jCutRangeW Dw ≫ D.adjoint Cr.pairMulRaw ≫ (W.jCutRangeW Dw ⊗ₘ W.jCutRangeW Dw) ≫ Cr.pairMulRaw ≫
          W.jCutRangeW Dw
        = (W.jCutRangeW Dw ≫ D.adjoint Cr.pairMulRaw ≫ (W.jCutRangeW Dw ⊗ₘ W.jCutRangeW Dw) ≫ Cr.pairMulRaw) ≫
            W.jCutRangeW Dw := by simp only [Category.assoc]
      _ = ∑ h, W.cutGramPartW Dw h := by
          rw [hm.jCutGram_split hP, Preadditive.sum_comp]
          exact Finset.sum_congr rfl fun h _ => (hm.cutGramPart_range h).1
  refine comp_count (W.jCutRangeW Dw) hm.jCutRange_idem hJ0 (fun i => c • W.cutGramPartW Dw (e i))
    (fun i => hm.cutGramPart_idem hZ (e i)) (fun i j => hm.cutGramPart_comm hZ (e i) (e j) c) (fun i => ?_)
    (c * ρ) ?_
  · rw [Linear.smul_comp, Linear.comp_smul, (hm.cutGramPart_range (e i)).1, (hm.cutGramPart_range (e i)).2]
  · rw [Preadditive.comp_sum]
    simp only [Linear.comp_smul, (hm.cutGramPart_range _).2]
    rw [← Finset.smul_sum, e.sum_comp (fun h => W.cutGramPartW Dw h), ← hsum, hgram, smul_smul]

/-- **The Gram of the product on `J` counts**, the Gram written as `v^* v` for the product `v` between the
range projections. -/
theorem jCutGram_count_adj (hZ : W.CentreFacts) (hP : Cr.PairsPass)
    (hJ0 : W.jCutRangeW Dw ≠ 0) {ρ : ℂ}
    (hgram : D.adjoint ((W.jCutRangeW Dw ⊗ₘ W.jCutRangeW Dw) ≫ Cr.pairMulRaw ≫ W.jCutRangeW Dw) ≫
      (W.jCutRangeW Dw ⊗ₘ W.jCutRangeW Dw) ≫ Cr.pairMulRaw ≫ W.jCutRangeW Dw = ρ • W.jCutRangeW Dw) :
    ∃ n : ℕ, n ≤ Fintype.card (K.KR.ι × K.KL.ι) ∧ (((W.V.dB : ℂ) * (W.k : ℂ) ^ 2) ^ 2) * ρ = n := by
  refine hm.jCutGram_count hZ hP hJ0 ?_
  rw [← hgram, D.adjoint_comp, D.adjoint_comp, adjoint_tensorHom', hm.jCutRange_adjoint]
  simp only [Category.assoc]
  rw [tensorHom_comp_tensorHom_assoc, hm.jCutRange_idem]


/-- The end cuts of the passing pair keep the host cable. -/
theorem endCutPair_cable3 :
    ((Dw ⊗ₘ Dw) ▷ K.hostObj) ≫ Cr.hostCable3 =
      Cr.hostCable3 ≫ (K.hostObj ◁ (Dw ⊗ₘ Dw)) :=
  DetectorPassage.Flips.cable hm.flips hm.flips

/-- The end cut of the passed host is natural for the host cable. -/
theorem endCut_passed3 :
    ((K.hostObj ⊗ K.hostObj) ◁ Dw) ≫ Cr.hostCable3 =
      Cr.hostCable3 ≫ (Dw ▷ (K.hostObj ⊗ K.hostObj)) :=
  DetectorPassage.cable_natural (Cr.hostDetector_natural fun q => hm.natural q)
    (Cr.hostDetector_natural fun q => hm.natural q)

/-- The end cuts of four letters pass the rerouting of the product. -/
theorem endCuts_route :
    ((Dw ⊗ₘ Dw) ⊗ₘ (Dw ⊗ₘ Dw)) ≫ Cr.pairRoute =
      Cr.pairRoute ≫ ((Dw ⊗ₘ Dw) ⊗ₘ (Dw ⊗ₘ Dw)) := by
  have h : ((Dw ⊗ₘ Dw) ⊗ₘ Dw) ≫ Cr.hostCable3 =
      Cr.hostCable3 ≫ (Dw ⊗ₘ (Dw ⊗ₘ Dw)) := by
    rw [MonoidalCategory.tensorHom_def, Category.assoc, hm.endCut_passed3, ← Category.assoc,
      hm.endCutPair_cable3, Category.assoc, ← MonoidalCategory.tensorHom_def']
  rw [Cr.pairRoute_natural _ _ _ _ _ h, K.routeOut_tensor]

/-- **The end cuts of two host letters are a left module map for the product** with any pair:
`((D ⊗ D) ⊗ 1) (2) (D ⊗ D) = ((D ⊗ D) ⊗ (D ⊗ D)) (2)`. -/
theorem endCuts_pairMul_left :
    ((Dw ⊗ₘ Dw) ⊗ₘ 𝟙 (K.hostObj ⊗ K.hostObj)) ≫ Cr.pairMulRaw ≫ (Dw ⊗ₘ Dw) =
      ((Dw ⊗ₘ Dw) ⊗ₘ (Dw ⊗ₘ Dw)) ≫ Cr.pairMulRaw := by
  have hcab : ((Dw ⊗ₘ Dw) ⊗ₘ 𝟙 K.hostObj) ≫ Cr.hostCable3 =
      Cr.hostCable3 ≫ (𝟙 K.hostObj ⊗ₘ (Dw ⊗ₘ Dw)) := by
    rw [MonoidalCategory.tensorHom_id, MonoidalCategory.id_tensorHom, hm.endCutPair_cable3]
  have hR : ((𝟙 K.hostObj ⊗ₘ Dw) ≫ K.hostMul) ≫ Dw = (Dw ⊗ₘ Dw) ≫ K.hostMul := by
    rw [MonoidalCategory.id_tensorHom, hm.mul_right hm.idem, ← Category.assoc,
      ← MonoidalCategory.tensorHom_def]
  have hL : ((Dw ⊗ₘ 𝟙 K.hostObj) ≫ K.hostMul) ≫ Dw = (Dw ⊗ₘ Dw) ≫ K.hostMul := by
    rw [MonoidalCategory.tensorHom_id, hm.mul_left hm.idem, ← Category.assoc,
      ← MonoidalCategory.tensorHom_def']
  have hnat := Cr.pairRoute_natural _ _ _ (𝟙 K.hostObj) _ hcab
  rw [K.routeOut_tensor] at hnat
  calc ((Dw ⊗ₘ Dw) ⊗ₘ 𝟙 (K.hostObj ⊗ K.hostObj)) ≫ Cr.pairMulRaw ≫ (Dw ⊗ₘ Dw)
      = (((Dw ⊗ₘ Dw) ⊗ₘ (𝟙 K.hostObj ⊗ₘ 𝟙 K.hostObj)) ≫ Cr.pairRoute) ≫
          (K.hostMul ⊗ₘ K.hostMul) ≫ (Dw ⊗ₘ Dw) := by
        rw [MonoidalCategory.id_tensorHom_id, Cr.pairMulRaw_eq]
        simp only [Category.assoc]
    _ = Cr.pairRoute ≫ (((𝟙 K.hostObj ⊗ₘ Dw) ⊗ₘ (Dw ⊗ₘ 𝟙 K.hostObj)) ≫
          (K.hostMul ⊗ₘ K.hostMul)) ≫ (Dw ⊗ₘ Dw) := by
        rw [hnat]
        simp only [Category.assoc]
    _ = Cr.pairRoute ≫ (((Dw ⊗ₘ Dw) ⊗ₘ (Dw ⊗ₘ Dw)) ≫
          (K.hostMul ⊗ₘ K.hostMul)) := by
        rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, hR, hL, ← tensorHom_comp_tensorHom]
    _ = ((Dw ⊗ₘ Dw) ⊗ₘ (Dw ⊗ₘ Dw)) ≫ Cr.pairMulRaw := by
        rw [Cr.pairMulRaw_eq, ← Category.assoc, ← hm.endCuts_route, Category.assoc]

/-- **The range `J` is a left module for the product** (Lemma 15.17): `(J ⊗ 1) (2) J = (J ⊗ J) (2)`. -/
theorem jCutRange_pairMul_left (hP : Cr.PairsPass) :
    (W.jCutRangeW Dw ⊗ₘ 𝟙 (K.hostObj ⊗ K.hostObj)) ≫ Cr.pairMulRaw ≫ W.jCutRangeW Dw =
      (W.jCutRangeW Dw ⊗ₘ W.jCutRangeW Dw) ≫ Cr.pairMulRaw := by
  have hJ : W.jCutRangeW Dw = W.jUncutRange ≫ (Dw ⊗ₘ Dw) := by
    rw [jCutRangeW_eq, hm.endCutPair_comm]
  have A : W.jCutRangeW Dw ⊗ₘ 𝟙 (K.hostObj ⊗ K.hostObj) =
      ((Dw ⊗ₘ Dw) ⊗ₘ 𝟙 (K.hostObj ⊗ K.hostObj)) ≫
        (W.jUncutRange ⊗ₘ 𝟙 (K.hostObj ⊗ K.hostObj)) := by
    rw [tensorHom_comp_tensorHom, Category.comp_id]
    rfl
  have hM := W.jUncutRange_pairMul_left hP
  have hC : ((Dw ⊗ₘ Dw) ⊗ₘ 𝟙 (K.hostObj ⊗ K.hostObj)) ≫ (W.jUncutRange ⊗ₘ W.jUncutRange) =
      (W.jUncutRange ⊗ₘ W.jUncutRange) ≫ ((Dw ⊗ₘ Dw) ⊗ₘ 𝟙 (K.hostObj ⊗ K.hostObj)) := by
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id,
      hm.endCutPair_comm]
  have E := hm.endCuts_pairMul_left
  calc (W.jCutRangeW Dw ⊗ₘ 𝟙 (K.hostObj ⊗ K.hostObj)) ≫ Cr.pairMulRaw ≫ W.jCutRangeW Dw
      = ((Dw ⊗ₘ Dw) ⊗ₘ 𝟙 (K.hostObj ⊗ K.hostObj)) ≫
          ((W.jUncutRange ⊗ₘ 𝟙 (K.hostObj ⊗ K.hostObj)) ≫ Cr.pairMulRaw ≫ W.jUncutRange) ≫
            (Dw ⊗ₘ Dw) := by
        rw [A, hJ]
        simp only [Category.assoc]
    _ = ((Dw ⊗ₘ Dw) ⊗ₘ 𝟙 (K.hostObj ⊗ K.hostObj)) ≫ (W.jUncutRange ⊗ₘ W.jUncutRange) ≫
          Cr.pairMulRaw ≫ (Dw ⊗ₘ Dw) := by
        rw [hM]
        simp only [Category.assoc]
    _ = (W.jUncutRange ⊗ₘ W.jUncutRange) ≫ ((Dw ⊗ₘ Dw) ⊗ₘ 𝟙 (K.hostObj ⊗ K.hostObj)) ≫
          Cr.pairMulRaw ≫ (Dw ⊗ₘ Dw) := by
        rw [reassoc_of% hC]
    _ = (W.jUncutRange ⊗ₘ W.jUncutRange) ≫ ((Dw ⊗ₘ Dw) ⊗ₘ (Dw ⊗ₘ Dw)) ≫
          Cr.pairMulRaw := by
        rw [E]
    _ = (W.jCutRangeW Dw ⊗ₘ W.jCutRangeW Dw) ≫ Cr.pairMulRaw := by
        rw [← Category.assoc, tensorHom_comp_tensorHom, ← hJ]

/-- **The product on `J` is supported on `J`.** -/
theorem jCutRange_pairMul_supp (hP : Cr.PairsPass) :
    (W.jCutRangeW Dw ⊗ₘ W.jCutRangeW Dw) ≫ Cr.pairMulRaw ≫ W.jCutRangeW Dw =
      (W.jCutRangeW Dw ⊗ₘ W.jCutRangeW Dw) ≫ Cr.pairMulRaw := by
  have e : W.jCutRangeW Dw ⊗ₘ W.jCutRangeW Dw =
      (𝟙 (K.hostObj ⊗ K.hostObj) ⊗ₘ W.jCutRangeW Dw) ≫ (W.jCutRangeW Dw ⊗ₘ 𝟙 (K.hostObj ⊗ K.hostObj)) := by
    rw [tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
  conv_lhs => rw [e]
  rw [Category.assoc, hm.jCutRange_pairMul_left hP, ← Category.assoc, tensorHom_comp_tensorHom,
    Category.id_comp, hm.jCutRange_idem]

/-- **The product on `J` satisfies the Frobenius identity** (Lemma 15.17). -/
theorem jCutRangeMul_frobenius (hP : Cr.PairsPass) :
    (W.jCutRangeW Dw ⊗ₘ D.adjoint ((W.jCutRangeW Dw ⊗ₘ W.jCutRangeW Dw) ≫ Cr.pairMulRaw ≫ W.jCutRangeW Dw)) ≫
        ((W.jCutRangeW Dw ⊗ₘ (W.jCutRangeW Dw ⊗ₘ W.jCutRangeW Dw)) ≫
          (α_ (K.hostObj ⊗ K.hostObj) (K.hostObj ⊗ K.hostObj) (K.hostObj ⊗ K.hostObj)).inv) ≫
        (((W.jCutRangeW Dw ⊗ₘ W.jCutRangeW Dw) ≫ Cr.pairMulRaw ≫ W.jCutRangeW Dw) ⊗ₘ W.jCutRangeW Dw) =
      ((W.jCutRangeW Dw ⊗ₘ W.jCutRangeW Dw) ≫ Cr.pairMulRaw ≫ W.jCutRangeW Dw) ≫
        D.adjoint ((W.jCutRangeW Dw ⊗ₘ W.jCutRangeW Dw) ≫ Cr.pairMulRaw ≫ W.jCutRangeW Dw) := by
  rw [Cr.pairMulRaw_eq_pairMul]
  exact FrobeniusAlgebra.closedRange_frobenius Cr.braidedHost.pairAlgebra hm.jCutRange_idem hm.jCutRange_adjoint
    (by have h := hm.jCutRange_pairMul_left hP; rwa [Cr.pairMulRaw_eq_pairMul] at h)

/-- **The pair of host units lies in `J`**: the end cut fixes the vacuum, which holds the host unit. -/
theorem unitPair_jCutRange : K.unitPair ≫ W.jCutRangeW Dw = K.unitPair := by
  have hu : K.hostUnitPt ≫ Dw = K.hostUnitPt := by
    refine hm.vac_endCut ?_
    rw [W.e_proj_zero]
    exact K.hostUnit_proj_zero
  rw [jCutRangeW_eq, ← Category.assoc, ptensor_comp, hu]
  exact W.unitPair_jUncutRange

/-- **The range `J` is nonzero when the pair of host units is.** -/
theorem jCutRange_ne_zero (h : K.unitPair ≠ 0) : W.jCutRangeW Dw ≠ 0 := fun h0 => by
  have e := hm.unitPair_jCutRange
  rw [h0, Limits.comp_zero] at e
  exact h e.symm


/-- **The host unit on the cut loops**: it lies in the cut loops of grade zero and is killed by the others. -/
theorem hostUnit_loopCut (k : K.KR.ι × K.KL.ι) :
    K.hostUnitPt ≫ W.loopCutW Dw k = if k = 0 then K.hostUnitPt else 0 := by
  have hu : K.hostUnitPt ≫ Dw = K.hostUnitPt := by
    refine hm.vac_endCut ?_
    rw [W.e_proj_zero]
    exact K.hostUnit_proj_zero
  have hl : K.hostUnitPt ≫ W.whole.loopProjH = K.hostUnitPt := W.hostUnit_loopProjH
  unfold loopCutW
  rw [← Category.assoc, hu, W.piece_loopProjH_eq', ← Category.assoc, hl]
  exact K.hostUnit_proj k

/-- **The one-letter partial trace of a cut loop on the second leg of the host cup is the cut support**:
`m (1 ⊗ Λᴰ_k) η m^* = sᴰ_k`. -/
theorem hostCup_loopCut_right (k : K.KR.ι × K.KL.ι) :
    K.hostCup ≫ (K.hostObj ◁ W.loopCutW Dw k) ≫ K.hostMul = W.cutSupportW Dw k := by
  have hu0 : K.hostUnitPt ≫ W.loopCutW Dw 0 = K.hostUnitPt := by rw [hm.hostUnit_loopCut, ite_eq_left rfl]
  have hr := congrArg D.adjoint (hm.loopCut_mul_grade_right k 0)
  simp only [D.adjoint_comp, D.adjoint_whiskerLeft, D.adjoint_whiskerRight, hm.loopCut_adjoint, zero_sub,
    Category.assoc] at hr
  have e : K.hostCup = K.hostUnitPt ≫ D.adjoint K.hostMul := rfl
  unfold cutSupportW
  rw [MonoidalCategory.tensorHom_def' (W.loopCutW Dw (-k)) (W.loopCutW Dw k), e]
  calc (K.hostUnitPt ≫ D.adjoint K.hostMul) ≫ (K.hostObj ◁ W.loopCutW Dw k) ≫ K.hostMul
      = K.hostUnitPt ≫ (W.loopCutW Dw 0 ≫ D.adjoint K.hostMul ≫ (K.hostObj ◁ W.loopCutW Dw k)) ≫ K.hostMul := by
        conv_lhs => rw [← hu0]
        simp only [Category.assoc]
    _ = _ := by rw [hr]; simp only [Category.assoc]

/-- **The one-letter partial trace of a cut loop on the first leg of the host cup is the cut support of the opposite
grade**: `m (Λᴰ_(-k) ⊗ 1) η m^* = sᴰ_k`. -/
theorem hostCup_loopCut_left (k : K.KR.ι × K.KL.ι) :
    K.hostCup ≫ (W.loopCutW Dw (-k) ▷ K.hostObj) ≫ K.hostMul = W.cutSupportW Dw k := by
  have hu0 : K.hostUnitPt ≫ W.loopCutW Dw 0 = K.hostUnitPt := by rw [hm.hostUnit_loopCut, ite_eq_left rfl]
  have hl := congrArg D.adjoint (hm.loopCut_mul_grade_left (-k) 0)
  simp only [D.adjoint_comp, D.adjoint_whiskerLeft, D.adjoint_whiskerRight, hm.loopCut_adjoint, zero_sub, neg_neg,
    Category.assoc] at hl
  have e : K.hostCup = K.hostUnitPt ≫ D.adjoint K.hostMul := rfl
  unfold cutSupportW
  rw [MonoidalCategory.tensorHom_def' (W.loopCutW Dw (-k)) (W.loopCutW Dw k), e]
  calc (K.hostUnitPt ≫ D.adjoint K.hostMul) ≫ (W.loopCutW Dw (-k) ▷ K.hostObj) ≫ K.hostMul
      = K.hostUnitPt ≫ (W.loopCutW Dw 0 ≫ D.adjoint K.hostMul ≫ (W.loopCutW Dw (-k) ▷ K.hostObj)) ≫ K.hostMul := by
        conv_lhs => rw [← hu0]
        simp only [Category.assoc]
    _ = _ := by rw [hl]; simp only [Category.assoc]

/-- **The partial trace of `J` through two host cups is `Σ_k sᴰ_k ⊗ sᴰ_k`.** -/
theorem jCutRange_partialTrace_sum :
    pairPartialTrace K.hostCup K.hostMul (W.jCutRangeW Dw) =
      ∑ k, ptensor (W.cutSupportW Dw k) (W.cutSupportW Dw k) := by
  rw [hm.jCutRange_eq_sum, pairPartialTrace_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [pairPartialTrace_tensor, hm.hostCup_loopCut_right, hm.hostCup_loopCut_left]
  rfl

/-- The pair of host units on a grade of `J`. -/
theorem unitPair_loopCutPair (k : K.KR.ι × K.KL.ι) :
    K.unitPair ≫ (W.loopCutW Dw k ⊗ₘ W.loopCutW Dw (-k)) = if k = 0 then K.unitPair else 0 := by
  rw [ptensor_comp, hm.hostUnit_loopCut, hm.hostUnit_loopCut]
  by_cases e : k = 0
  · subst e; simp
  · rw [ite_eq_right e, ite_eq_right e, ite_eq_right (neg_ne_zero.mpr e)]
    unfold ptensor
    rw [MonoidalCategory.tensorHom_def, MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp,
      Limits.comp_zero]

/-- **The Gram of the product on `J`, applied to the pair of host units, is `Σ_k sᴰ_k ⊗ sᴰ_k`.** -/
theorem unitPair_jCutGram (hP : Cr.PairsPass) :
    K.unitPair ≫ W.jCutRangeW Dw ≫ D.adjoint Cr.pairMulRaw ≫ (W.jCutRangeW Dw ⊗ₘ W.jCutRangeW Dw) ≫ Cr.pairMulRaw =
      ∑ k, ptensor (W.cutSupportW Dw k) (W.cutSupportW Dw k) := by
  rw [hm.jCutGram_split hP, Preadditive.comp_sum]
  rw [← Equiv.sum_comp (Equiv.neg (K.KR.ι × K.KL.ι)) (fun k => ptensor (W.cutSupportW Dw k) (W.cutSupportW Dw k))]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [hm.cutGramPart_eq, Preadditive.comp_sum, Finset.sum_eq_single 0]
  · have hu : ∀ s : 𝟙_ C ⟶ K.hostObj, K.hostUnitPt ≫ stateRMul K.hostMul s = s := fun s => W.unit_rmul s
    rw [← Category.assoc, hm.unitPair_loopCutPair, ite_eq_left rfl, ptensor_comp, hu, hu, zero_sub]
    rfl
  · intro k _ hk
    rw [← Category.assoc, hm.unitPair_loopCutPair, ite_eq_right hk, Limits.zero_comp]
  · intro hn; exact absurd (Finset.mem_univ _) hn

/-- **The partial trace of `J` through two host cups is the Gram of the product on `J` applied to the pair of
host units** (Lemma 15.17). -/
theorem jCutRange_partialTrace (hP : Cr.PairsPass) :
    pairPartialTrace K.hostCup K.hostMul (W.jCutRangeW Dw) =
      K.unitPair ≫ W.jCutRangeW Dw ≫ D.adjoint Cr.pairMulRaw ≫ (W.jCutRangeW Dw ⊗ₘ W.jCutRangeW Dw) ≫
        Cr.pairMulRaw := by
  rw [hm.jCutRange_partialTrace_sum, hm.unitPair_jCutGram hP]

/-- The cut supports lie in `J` in pairs. -/
theorem cutSupportPair_jCutRange (a : K.KR.ι × K.KL.ι) :
    ptensor (W.cutSupportW Dw a) (W.cutSupportW Dw a) ≫ W.jCutRangeW Dw =
      ptensor (W.cutSupportW Dw a) (W.cutSupportW Dw a) := by
  have h0 : W.cutSupportW Dw a ≫ W.loopCutW Dw 0 = W.cutSupportW Dw a := by
    rw [hm.loopCut_zero]; exact hm.cutSupport_loop a
  have hk : ∀ k, W.cutSupportW Dw a ≫ W.loopCutW Dw k = if k = 0 then W.cutSupportW Dw a else 0 := by
    intro k
    rw [← h0, Category.assoc, hm.loopCut_orth]
    by_cases e : k = 0
    · subst e; simp
    · rw [ite_eq_right (Ne.symm e), ite_eq_right e, Limits.comp_zero]
  rw [hm.jCutRange_eq_sum, Preadditive.comp_sum, Finset.sum_eq_single 0]
  · rw [ptensor_comp, neg_zero, h0]
  · intro k _ e
    rw [ptensor_comp, hk k, ite_eq_right e]
    unfold ptensor
    rw [MonoidalCategory.tensorHom_def, MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp, Limits.comp_zero]
  · intro hn; exact absurd (Finset.mem_univ _) hn

/-- **The partial trace of `J` through two host cups is `ρ` times the pair of host units when the Gram of the product
(2) on `J` is `ρ J`** (Lemma 15.17: with `v v^* = n I` the partial trace is a scalar on the unit). -/
theorem jCutRange_partialTrace_of_gram (hP : Cr.PairsPass) {ρ : ℂ}
    (hgram : D.adjoint ((W.jCutRangeW Dw ⊗ₘ W.jCutRangeW Dw) ≫ Cr.pairMulRaw ≫ W.jCutRangeW Dw) ≫
      (W.jCutRangeW Dw ⊗ₘ W.jCutRangeW Dw) ≫ Cr.pairMulRaw ≫ W.jCutRangeW Dw = ρ • W.jCutRangeW Dw) :
    pairPartialTrace K.hostCup K.hostMul (W.jCutRangeW Dw) = ρ • K.unitPair := by
  have hz : pairPartialTrace K.hostCup K.hostMul (W.jCutRangeW Dw) ≫ W.jCutRangeW Dw =
      pairPartialTrace K.hostCup K.hostMul (W.jCutRangeW Dw) := by
    rw [hm.jCutRange_partialTrace_sum, Preadditive.sum_comp]
    exact Finset.sum_congr rfl fun a _ => hm.cutSupportPair_jCutRange a
  have hg := congrArg (K.unitPair ≫ ·) hgram
  simp only [D.adjoint_comp, adjoint_tensorHom', hm.jCutRange_adjoint, Category.assoc, Linear.comp_smul,
    hm.unitPair_jCutRange] at hg
  rw [tensorHom_comp_tensorHom_assoc, hm.jCutRange_idem] at hg
  rw [← hz, hm.jCutRange_partialTrace hP]
  simp only [Category.assoc]
  rw [← hg, ← Category.assoc K.unitPair, hm.unitPair_jCutRange]

/-- **The partial trace of `J` through two host cups is the Gram `v^* v` of `v = (J ⊗ J) (2) J` on the pair of host
units** (Lemma 15.17). -/
theorem jCutRange_partialTrace_gram (hP : Cr.PairsPass) :
    pairPartialTrace K.hostCup K.hostMul (W.jCutRangeW Dw) =
      K.unitPair ≫ D.adjoint ((W.jCutRangeW Dw ⊗ₘ W.jCutRangeW Dw) ≫ Cr.pairMulRaw ≫ W.jCutRangeW Dw) ≫
        (W.jCutRangeW Dw ⊗ₘ W.jCutRangeW Dw) ≫ Cr.pairMulRaw ≫ W.jCutRangeW Dw := by
  have hz : pairPartialTrace K.hostCup K.hostMul (W.jCutRangeW Dw) ≫ W.jCutRangeW Dw =
      pairPartialTrace K.hostCup K.hostMul (W.jCutRangeW Dw) := by
    rw [hm.jCutRange_partialTrace_sum, Preadditive.sum_comp]
    exact Finset.sum_congr rfl fun a _ => hm.cutSupportPair_jCutRange a
  have hJJ : (W.jCutRangeW Dw ⊗ₘ W.jCutRangeW Dw) ≫ (W.jCutRangeW Dw ⊗ₘ W.jCutRangeW Dw) =
      W.jCutRangeW Dw ⊗ₘ W.jCutRangeW Dw := by
    rw [tensorHom_comp_tensorHom, hm.jCutRange_idem]
  rw [D.adjoint_comp, D.adjoint_comp, adjoint_tensorHom', hm.jCutRange_adjoint, ← hz,
    hm.jCutRange_partialTrace hP]
  simp only [Category.assoc]
  rw [reassoc_of% hJJ]

/-- **The maps of an end cut give its laws** (Lemma 15.17), when the pairs pass, the centre facts hold and the pair
of host units is nonzero. -/
theorem endCutLaws (hZ : W.CentreFacts) (hP : Cr.PairsPass) (hu : K.unitPair ≠ 0) : W.EndCutLaws Dw where
  idem := hm.idem
  adjoint := hm.adjoint
  pair_comm := hm.endCutPair_comm
  totalZero_comm := hm.endCutPair_totalZero_comm
  unitPair := hm.unitPair_endCutPair
  range_idem := hm.jCutRange_idem
  range_adjoint := hm.jCutRange_adjoint
  mul_supp := hm.jCutRange_pairMul_supp hP
  frobenius := hm.jCutRangeMul_frobenius hP
  partialTrace := hm.jCutRange_partialTrace_gram hP
  gram_count _ h := hm.jCutGram_count_adj hZ hP (hm.jCutRange_ne_zero hu) h

end EndCutMaps

end CutVacuumCentre

end SymPlGH.Evaluation.Odd.Fine
