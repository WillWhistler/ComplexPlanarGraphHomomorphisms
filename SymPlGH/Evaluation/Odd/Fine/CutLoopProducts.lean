module

public import SymPlGH.Evaluation.Odd.Fine.CutLoopProjection

/-!
# The loop products of the host at a cut (Lemma 15.17)

Lemma 15.17, for the whole vacuum with its Z controls.

At a cut with the vacuum `W : CutVacuumCentre Cr`, `Λ` is the loop projection of the whole host and
`Λ_g` that of the grade `g` (`Fine/CutLoopProjection`); `μ` is the host product and `η m^*` the host cup
(`CutStrands.hostCup`).

* Grades move under products (`CutStrands.proj_mul_proj`, `CutStrands.mul_proj_proj`), and so do the
  loop projections of the grades: `Λ_b(ℓ x) = ℓ Λ_(b - a)(x)` and `Λ_b(x ℓ) = Λ_(b - a)(x) ℓ` for `ℓ` of
  grade `a` (`loopProjH_mul_grade_left`, `loopProjH_mul_grade_right`); `L_g L_h ⊆ L_(g+h)`
  (`loopProjH_mul_grade`).
* The homogeneous products, form (A). On `L_(g+h)`, `m (Λ_g ⊗ Λ_h) m^*` is the right
  multiplication by the support `m (Λ_(-h) ⊗ Λ_h) m^* η` of `L_h` (`loopProjH_coproduct`). On `L_g ⊗ L_h`,
  `m^* m` inserts the cup of `L_0`, `(Λ_0 ⊗ Λ_0) m^* η`, between the two factors (`loopProjH_balanced`,
  with `cupBetween`): the product is isometric on the product balanced over `L_0`. With
  `ν := d_B^(1/2) k μ` both identities carry the scalar `d_B k²`. The support is the unit where every block
  of the vacuum meets `L_h`; it is cut down where the positions do not move with the grades.
-/

@[expose] public section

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

section CupBetween

/-- A cup `t` inserted between two strands: `x ⊗ y ↦ (x ⊗ t₁) ⊗ (t₂ ⊗ y)`. -/
def cupBetween {X : C} (t : 𝟙_ C ⟶ X ⊗ X) : X ⊗ X ⟶ (X ⊗ X) ⊗ (X ⊗ X) :=
  (X ◁ ((λ_ X).inv ≫ (t ▷ X) ≫ (α_ X X X).hom)) ≫ (α_ X X (X ⊗ X)).inv

/-- Inserting a cup between two strands is natural. -/
theorem cupBetween_natural {X : C} (t : 𝟙_ C ⟶ X ⊗ X) (f g : X ⟶ X) :
    (f ⊗ₘ g) ≫ cupBetween t = cupBetween t ≫ ((f ▷ X) ⊗ₘ (X ◁ g)) := by
  unfold cupBetween
  rw [MonoidalCategory.tensorHom_def' f g, MonoidalCategory.tensorHom_def' (f ▷ X) (X ◁ g)]
  simp only [Category.assoc]
  rw [← MonoidalCategory.whisker_exchange_assoc (f := f), ← MonoidalCategory.whiskerLeft_comp_assoc,
    MonoidalCategory.leftUnitor_inv_naturality_assoc,
    MonoidalCategory.whisker_exchange_assoc (f := t) (g := g),
    MonoidalCategory.associator_naturality_right]
  monoidal

/-- Inserting a cup modified by `a ⊗ b` is the cup followed by `a` and `b` on the inner strands. -/
theorem cupBetween_comp {X : C} (t : 𝟙_ C ⟶ X ⊗ X) (a b : X ⟶ X) :
    cupBetween (t ≫ (a ⊗ₘ b)) = cupBetween t ≫ ((X ◁ a) ⊗ₘ (b ▷ X)) := by
  unfold cupBetween
  rw [MonoidalCategory.tensorHom_def a b, MonoidalCategory.tensorHom_def (X ◁ a) (b ▷ X)]
  monoidal

end CupBetween

namespace CutStrands

variable (K : CutStrands R)

/-- Grade projections of the host at distinct grades are orthogonal. -/
theorem hostProj_orth {a b : K.KR.ι × K.KL.ι} (h : a ≠ b) : K.hostProj a ≫ K.hostProj b = 0 := by
  have h' : K.hostProj a ≫ K.hostProj b = if a = b then K.hostProj a else 0 := K.host.orth a b
  rw [ite_eq_right h] at h'
  exact h'

/-- **A grade on the left moves the grade of a product**: `(Π_a ⊗ 1) μ Π_b = (Π_a ⊗ Π_(b - a)) μ`. -/
theorem proj_mul_proj (a b : K.KR.ι × K.KL.ι) :
    (K.hostProj a ▷ K.hostObj) ≫ K.hostMul ≫ K.hostProj b =
      (K.hostProj a ⊗ₘ K.hostProj (b - a)) ≫ K.hostMul := by
  have hsum : ∑ c, K.hostProj c = 𝟙 K.hostObj := K.host.sum
  rw [← MonoidalCategory.tensorHom_id, ← hsum, CategoryTheory.tensor_sum, Preadditive.sum_comp,
    Finset.sum_eq_single (b - a)]
  · have h := K.hostProj_fusion a (b - a)
    have e : a + (b - a) = b := by abel
    rwa [e] at h
  · intro c _ hc
    have hne : a + c ≠ b := fun h => hc (by rw [← h]; abel)
    calc (K.hostProj a ⊗ₘ K.hostProj c) ≫ K.hostMul ≫ K.hostProj b
        = ((K.hostProj a ⊗ₘ K.hostProj c) ≫ K.hostMul ≫ K.hostProj (a + c)) ≫ K.hostProj b := by
          rw [K.hostProj_fusion, Category.assoc]
      _ = 0 := by
          rw [Category.assoc, Category.assoc, K.hostProj_orth hne, Limits.comp_zero,
            Limits.comp_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **A grade on the right moves the grade of a product**: `(1 ⊗ Π_a) μ Π_b = (Π_(b - a) ⊗ Π_a) μ`. -/
theorem mul_proj_proj (a b : K.KR.ι × K.KL.ι) :
    (K.hostObj ◁ K.hostProj a) ≫ K.hostMul ≫ K.hostProj b =
      (K.hostProj (b - a) ⊗ₘ K.hostProj a) ≫ K.hostMul := by
  have hsum : ∑ c, K.hostProj c = 𝟙 K.hostObj := K.host.sum
  rw [← MonoidalCategory.id_tensorHom, ← hsum, CategoryTheory.sum_tensor, Preadditive.sum_comp,
    Finset.sum_eq_single (b - a)]
  · have h := K.hostProj_fusion (b - a) a
    have e : b - a + a = b := by abel
    rwa [e] at h
  · intro c _ hc
    have hne : c + a ≠ b := fun h => hc (by rw [← h]; abel)
    calc (K.hostProj c ⊗ₘ K.hostProj a) ≫ K.hostMul ≫ K.hostProj b
        = ((K.hostProj c ⊗ₘ K.hostProj a) ≫ K.hostMul ≫ K.hostProj (c + a)) ≫ K.hostProj b := by
          rw [K.hostProj_fusion, Category.assoc]
      _ = 0 := by
          rw [Category.assoc, Category.assoc, K.hostProj_orth hne, Limits.comp_zero,
            Limits.comp_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The cup of the host, `η m^*`. -/
def hostCup : 𝟙_ C ⟶ K.hostObj ⊗ K.hostObj :=
  ((λ_ (𝟙_ C)).inv ≫ (K.KR.A.unit ⊗ₘ K.KL.A.unit)) ≫ D.adjoint K.hostMul

end CutStrands

namespace CutCrossingsCore

variable {K : CutStrands R} (Cr : CutCrossingsCore K)

include Cr in
/-- The adjoint host multiplication, written through the host cup on the right. -/
theorem adjoint_hostMul_right : D.adjoint K.hostMul = (ρ_ K.hostObj).inv ≫
    (K.hostObj ◁ K.hostCup) ≫ (α_ K.hostObj K.hostObj K.hostObj).inv ≫ (K.hostMul ▷ K.hostObj) :=
  Cr.hostMul_adjoint_right.symm

include Cr in
/-- The adjoint host multiplication, written through the host cup on the left. -/
theorem adjoint_hostMul_left : D.adjoint K.hostMul = (λ_ K.hostObj).inv ≫
    (K.hostCup ▷ K.hostObj) ≫ (α_ K.hostObj K.hostObj K.hostObj).hom ≫ (K.hostObj ◁ K.hostMul) :=
  Cr.hostMul_adjoint_left.symm

include Cr in
/-- The Frobenius law of the host: `m m^* = (m ⊗ m)(1 ⊗ η m^* ⊗ 1)`. -/
theorem hostMul_comul : K.hostMul ≫ D.adjoint K.hostMul =
    cupBetween K.hostCup ≫ (K.hostMul ⊗ₘ K.hostMul) := by
  have hf : (K.hostObj ◁ D.adjoint K.hostMul) ≫ (α_ K.hostObj K.hostObj K.hostObj).inv ≫
      (K.hostMul ▷ K.hostObj) = K.hostMul ≫ D.adjoint K.hostMul := Cr.hostAlgebra.frobenius
  rw [← hf, Cr.adjoint_hostMul_left]
  unfold cupBetween
  rw [MonoidalCategory.tensorHom_def' K.hostMul K.hostMul]
  monoidal

end CutCrossingsCore

namespace CutVacuumCentre

variable {K : CutStrands R} {Cr : CutCrossingsCore K} (W : CutVacuumCentre Cr)

/-! #### The loop projections of the grades -/

/-- The loop projection of the piece at grade `g` is the whole loop projection cut to grade `g`. -/
theorem piece_loopProjH_eq' (g : K.KR.ι × K.KL.ι) :
    (W.piece g).loopProjH = W.whole.loopProjH ≫ K.hostProj g := by
  rw [W.piece_loopProjH_eq, W.whole_loopProjH_comm (W.hostCut_proj g)]

/-- The loop projection of the piece at grade `g` lies in grade `g`. -/
theorem piece_loopProjH_proj (g : K.KR.ι × K.KL.ι) :
    (W.piece g).loopProjH ≫ K.hostProj g = (W.piece g).loopProjH := by
  rw [W.piece_loopProjH_eq', Category.assoc, K.hostProj_idem]

/-- The loop projection of each piece lies under the whole loop projection. -/
theorem piece_loopProjH_whole (g : K.KR.ι × K.KL.ι) :
    (W.piece g).loopProjH ≫ W.whole.loopProjH = (W.piece g).loopProjH := by
  rw [W.piece_loopProjH_eq, Category.assoc, W.whole.loopProjH_idem]

/-- On the loop projection of each piece, the host multiplication with the vacuum is crossed by the
    host cable. -/
theorem piece_crossed (g : K.KR.ι × K.KL.ι) :
    (W.V.e ⊗ₘ (W.piece g).loopProjH) ≫ K.hostMul =
      (W.V.e ⊗ₘ (W.piece g).loopProjH) ≫ Cr.hostCable ≫ K.hostMul :=
  (W.bimodule_comp_loopProjH_eq_iff W.hostCut_id (W.piece g).loopProjH (Category.comp_id _)).mp
    (W.piece_loopProjH_whole g)

/-- **The loops of grade `a` move the grade of a product on the left**:
`Λ_b(ℓ x) = ℓ Λ_(b - a)(x)` for `ℓ` of grade `a`. -/
theorem loopProjH_mul_grade_left (a b : K.KR.ι × K.KL.ι) :
    ((W.piece a).loopProjH ▷ K.hostObj) ≫ K.hostMul ≫ (W.piece b).loopProjH =
      ((W.piece a).loopProjH ▷ K.hostObj) ≫ (K.hostObj ◁ (W.piece (b - a)).loopProjH) ≫
        K.hostMul := by
  have hm := W.loopProjH_mul_left (W.piece a).loopProjH (W.piece_loopProjH_whole a)
  calc ((W.piece a).loopProjH ▷ K.hostObj) ≫ K.hostMul ≫ (W.piece b).loopProjH
      = (((W.piece a).loopProjH ▷ K.hostObj) ≫ K.hostMul ≫ W.whole.loopProjH) ≫
          K.hostProj b := by
        rw [W.piece_loopProjH_eq' b]; simp only [Category.assoc]
    _ = (K.hostObj ◁ W.whole.loopProjH) ≫ ((W.piece a).loopProjH ▷ K.hostObj) ≫
          (K.hostProj a ▷ K.hostObj) ≫ K.hostMul ≫ K.hostProj b := by
        rw [← Category.assoc ((W.piece a).loopProjH ▷ K.hostObj), hm, Category.assoc,
          Category.assoc, ← MonoidalCategory.comp_whiskerRight_assoc, W.piece_loopProjH_proj]
    _ = (K.hostObj ◁ W.whole.loopProjH) ≫ ((W.piece a).loopProjH ▷ K.hostObj) ≫
          (K.hostObj ◁ K.hostProj (b - a)) ≫ K.hostMul := by
        rw [K.proj_mul_proj, MonoidalCategory.tensorHom_def, Category.assoc,
          ← MonoidalCategory.comp_whiskerRight_assoc, W.piece_loopProjH_proj]
    _ = _ := by
        rw [MonoidalCategory.whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
          ← W.piece_loopProjH_eq']

/-- **The loops of grade `a` move the grade of a product on the right**:
`Λ_b(x ℓ) = Λ_(b - a)(x) ℓ` for `ℓ` of grade `a`. -/
theorem loopProjH_mul_grade_right (a b : K.KR.ι × K.KL.ι) :
    (K.hostObj ◁ (W.piece a).loopProjH) ≫ K.hostMul ≫ (W.piece b).loopProjH =
      ((W.piece (b - a)).loopProjH ▷ K.hostObj) ≫ (K.hostObj ◁ (W.piece a).loopProjH) ≫
        K.hostMul := by
  have hm := W.loopProjH_mul_right (W.piece a).loopProjH (W.piece_crossed a)
  calc (K.hostObj ◁ (W.piece a).loopProjH) ≫ K.hostMul ≫ (W.piece b).loopProjH
      = ((K.hostObj ◁ (W.piece a).loopProjH) ≫ K.hostMul ≫ W.whole.loopProjH) ≫
          K.hostProj b := by
        rw [W.piece_loopProjH_eq' b]; simp only [Category.assoc]
    _ = (W.whole.loopProjH ▷ K.hostObj) ≫ (K.hostObj ◁ (W.piece a).loopProjH) ≫
          (K.hostObj ◁ K.hostProj a) ≫ K.hostMul ≫ K.hostProj b := by
        rw [← Category.assoc (K.hostObj ◁ (W.piece a).loopProjH), hm, Category.assoc,
          Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, W.piece_loopProjH_proj]
    _ = (W.whole.loopProjH ▷ K.hostObj) ≫ (K.hostObj ◁ (W.piece a).loopProjH) ≫
          (K.hostProj (b - a) ▷ K.hostObj) ≫ K.hostMul := by
        rw [K.mul_proj_proj, MonoidalCategory.tensorHom_def', Category.assoc,
          ← MonoidalCategory.whiskerLeft_comp_assoc, W.piece_loopProjH_proj]
    _ = _ := by
        rw [MonoidalCategory.whisker_exchange_assoc, ← MonoidalCategory.comp_whiskerRight_assoc,
          ← W.piece_loopProjH_eq']

/-! #### The homogeneous products -/

/-- **The loops of grades `g` and `h` multiply into the loops of grade `g + h`**. -/
theorem loopProjH_mul_grade (g h : K.KR.ι × K.KL.ι) :
    ((W.piece g).loopProjH ⊗ₘ (W.piece h).loopProjH) ≫ K.hostMul ≫ (W.piece (g + h)).loopProjH =
      ((W.piece g).loopProjH ⊗ₘ (W.piece h).loopProjH) ≫ K.hostMul := by
  have hw : ((W.piece g).loopProjH ⊗ₘ (W.piece h).loopProjH) ≫
      (W.whole.loopProjH ⊗ₘ W.whole.loopProjH) = (W.piece g).loopProjH ⊗ₘ (W.piece h).loopProjH := by
    rw [tensorHom_comp_tensorHom, W.piece_loopProjH_whole, W.piece_loopProjH_whole]
  have hp : ((W.piece g).loopProjH ⊗ₘ (W.piece h).loopProjH) ≫
      (K.hostProj g ⊗ₘ K.hostProj h) = (W.piece g).loopProjH ⊗ₘ (W.piece h).loopProjH := by
    rw [tensorHom_comp_tensorHom, W.piece_loopProjH_proj, W.piece_loopProjH_proj]
  have hL : ((W.piece g).loopProjH ⊗ₘ (W.piece h).loopProjH) ≫ K.hostMul ≫ W.whole.loopProjH =
      ((W.piece g).loopProjH ⊗ₘ (W.piece h).loopProjH) ≫ K.hostMul := by
    calc ((W.piece g).loopProjH ⊗ₘ (W.piece h).loopProjH) ≫ K.hostMul ≫ W.whole.loopProjH
        = ((W.piece g).loopProjH ⊗ₘ (W.piece h).loopProjH) ≫
            (W.whole.loopProjH ⊗ₘ W.whole.loopProjH) ≫ K.hostMul ≫ W.whole.loopProjH := by
          rw [reassoc_of% hw]
      _ = ((W.piece g).loopProjH ⊗ₘ (W.piece h).loopProjH) ≫
            (W.whole.loopProjH ⊗ₘ W.whole.loopProjH) ≫ K.hostMul := by
          rw [W.loopProjH_mul]
      _ = _ := by rw [reassoc_of% hw]
  have hP : ((W.piece g).loopProjH ⊗ₘ (W.piece h).loopProjH) ≫ K.hostMul ≫ K.hostProj (g + h) =
      ((W.piece g).loopProjH ⊗ₘ (W.piece h).loopProjH) ≫ K.hostMul := by
    calc ((W.piece g).loopProjH ⊗ₘ (W.piece h).loopProjH) ≫ K.hostMul ≫ K.hostProj (g + h)
        = ((W.piece g).loopProjH ⊗ₘ (W.piece h).loopProjH) ≫ (K.hostProj g ⊗ₘ K.hostProj h) ≫
            K.hostMul ≫ K.hostProj (g + h) := by
          rw [reassoc_of% hp]
      _ = ((W.piece g).loopProjH ⊗ₘ (W.piece h).loopProjH) ≫ (K.hostProj g ⊗ₘ K.hostProj h) ≫
            K.hostMul := by
          rw [K.hostProj_fusion]
      _ = _ := by rw [reassoc_of% hp]
  rw [W.piece_loopProjH_eq' (g + h), reassoc_of% hL, hP]

/-- **The homogeneous products are coisometric onto their grade, up to the support of the second
factor** (Lemma 15.17): on `L_(g+h)`, `m (Λ_g ⊗ Λ_h) m^*` is the right multiplication by
`m (Λ_(-h) ⊗ Λ_h) m^* η`. -/
theorem loopProjH_coproduct (g h : K.KR.ι × K.KL.ι) :
    (W.piece (g + h)).loopProjH ≫ D.adjoint K.hostMul ≫
        ((W.piece g).loopProjH ⊗ₘ (W.piece h).loopProjH) ≫ K.hostMul =
      (W.piece (g + h)).loopProjH ≫ (ρ_ K.hostObj).inv ≫
        (K.hostObj ◁ (K.hostCup ≫ ((W.piece (-h)).loopProjH ⊗ₘ (W.piece h).loopProjH) ≫
          K.hostMul)) ≫ K.hostMul := by
  have e : g - (g + h) = -h := by abel
  have k1 := W.loopProjH_mul_grade_left (g + h) g
  rw [e] at k1
  conv_lhs => rw [Cr.adjoint_hostMul_right,
    MonoidalCategory.tensorHom_def (W.piece g).loopProjH (W.piece h).loopProjH]
  conv_rhs => rw [MonoidalCategory.tensorHom_def (W.piece (-h)).loopProjH (W.piece h).loopProjH]
  simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp]
  rw [MonoidalCategory.rightUnitor_inv_naturality_assoc,
    MonoidalCategory.rightUnitor_inv_naturality_assoc,
    ← MonoidalCategory.whisker_exchange_assoc (f := (W.piece (g + h)).loopProjH)
      (g := K.hostCup),
    ← MonoidalCategory.whisker_exchange_assoc (f := (W.piece (g + h)).loopProjH)
      (g := K.hostCup),
    MonoidalCategory.associator_inv_naturality_left_assoc,
    ← MonoidalCategory.comp_whiskerRight_assoc, ← MonoidalCategory.comp_whiskerRight_assoc,
    Category.assoc, k1]
  simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]
  rw [← MonoidalCategory.whisker_exchange_assoc (f := K.hostMul) (g := (W.piece h).loopProjH),
    Cr.hostMul_assoc]
  monoidal

/-- **The homogeneous products are isometric on the product balanced over `L_0`** (Lemma 15.17):
on `L_g ⊗ L_h`, `m^* m` inserts the cup of `L_0` between the two factors. -/
theorem loopProjH_balanced (g h : K.KR.ι × K.KL.ι) :
    ((W.piece g).loopProjH ⊗ₘ (W.piece h).loopProjH) ≫ K.hostMul ≫ D.adjoint K.hostMul ≫
        ((W.piece g).loopProjH ⊗ₘ (W.piece h).loopProjH) =
      ((W.piece g).loopProjH ⊗ₘ (W.piece h).loopProjH) ≫
        cupBetween (K.hostCup ≫ ((W.piece 0).loopProjH ⊗ₘ (W.piece 0).loopProjH)) ≫
        (K.hostMul ⊗ₘ K.hostMul) := by
  have k1 := W.loopProjH_mul_grade_left g g
  have k2 := W.loopProjH_mul_grade_right h h
  rw [sub_self] at k1 k2
  calc ((W.piece g).loopProjH ⊗ₘ (W.piece h).loopProjH) ≫ K.hostMul ≫ D.adjoint K.hostMul ≫
        ((W.piece g).loopProjH ⊗ₘ (W.piece h).loopProjH)
      = cupBetween K.hostCup ≫
          ((((W.piece g).loopProjH ▷ K.hostObj) ≫ K.hostMul ≫ (W.piece g).loopProjH) ⊗ₘ
            ((K.hostObj ◁ (W.piece h).loopProjH) ≫ K.hostMul ≫ (W.piece h).loopProjH)) := by
        rw [reassoc_of% Cr.hostMul_comul, reassoc_of% (cupBetween_natural K.hostCup _ _),
          tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom, Category.assoc,
          Category.assoc]
    _ = cupBetween K.hostCup ≫
          (((K.hostObj ◁ (W.piece 0).loopProjH) ≫ ((W.piece g).loopProjH ▷ K.hostObj) ≫
            K.hostMul) ⊗ₘ
          (((W.piece 0).loopProjH ▷ K.hostObj) ≫ (K.hostObj ◁ (W.piece h).loopProjH) ≫
            K.hostMul)) := by
        rw [k1, k2, MonoidalCategory.whisker_exchange_assoc]
    _ = (cupBetween K.hostCup ≫
          ((K.hostObj ◁ (W.piece 0).loopProjH) ⊗ₘ ((W.piece 0).loopProjH ▷ K.hostObj))) ≫
          (((W.piece g).loopProjH ▷ K.hostObj) ⊗ₘ (K.hostObj ◁ (W.piece h).loopProjH)) ≫
          (K.hostMul ⊗ₘ K.hostMul) := by
        rw [Category.assoc, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
    _ = _ := by
        rw [← cupBetween_comp, ← reassoc_of% (cupBetween_natural _ (W.piece g).loopProjH
          (W.piece h).loopProjH)]

end CutVacuumCentre

end SymPlGH.Evaluation.Odd.Fine
