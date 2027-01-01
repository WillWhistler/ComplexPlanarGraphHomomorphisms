module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellCornerRead

/-!
# The reading at the last two slots of a map cut by a closed arrow on both sides (Section 15)

Section 15 (at the matching cut `e`: `S := eF_A(V)`, `Sᵛ = F_A(V)ᵛ e`), Section 15 (`e = l p` the
image of the copied points; the
host at `e` is the cut opening of `C_0` over `eK⁺`), Lemma 13.19 (the multiplication by a point indicator is a
central orthogonal projection), Lemma 13.25 (the tensor rules).

For an actual closed arrow `q` reading at the last two slots as the indicator of a point `x₀` of the frame:

* `pairRead_lact_pointProj`: the left action of `q` on any word reads as the indicator of `x₀`;
* `pairRead_mul_pointProj_comm`: every actual map commutes in its reading with that indicator (the left action of a
  closed arrow is natural);
* `pairRead_padCut`: **the map `a g a'` cut on the left and on the right by `q`** reads as the reading of the right
  action, the indicator of `x₀`, and the left and right tensor rules of `g`;
* `pairRead_padCut_lSupp`, `pairRead_padCut_rSupp`, `pointBlock_pairRead_padCut`: the cut map lives over `x₀` on both
  sides, and its block over `x₀` is `uᴴ u` times the block over `x₀` of the left tensor rule of `g` past `a`, tensored
  with the identity of `a'`, `u` the block at `(x₀, x₀)` of the passage of the frame past the target word.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces
open SymPlGH.Decision.Spaces.Pair (lact ract lact_natural ract_natural)
open scoped Kronecker

/-! ### Matrices commuting with a point indicator -/

section Mats

variable {X : Type} [Fintype X] [DecidableEq X] {x₀ : X} {A B : Type} [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B]

/-- A matrix intertwining the point indicators takes the coordinates over the point only to coordinates over it. -/
theorem rowCut_of_mul_pointProj {f : Matrix (X × A) (X × B) ℂ}
    (h : f * pointProj x₀ B = pointProj x₀ A * f) : RowCut x₀ f := by
  intro a x b hx
  have e := congrFun (congrFun h (x₀, a)) (x, b)
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.diagonal_apply,
    Matrix.one_apply] at e
  simp [hx, Finset.sum_ite_eq', Finset.sum_ite_eq] at e
  exact e.symm

/-- The point projection tensored on the right by `Z` is the point projection of `A × Z`. -/
theorem pointProj_rtensorMat (Z : Type) [Fintype Z] [DecidableEq Z] :
    rtensorMat (pointProj x₀ A) Z = pointProj x₀ (A × Z) := by
  ext ⟨x, a, z⟩ ⟨x', a', z'⟩
  simp only [rtensorMat, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.diagonal_apply, Matrix.one_apply,
    Prod.mk.injEq]
  by_cases h1 : x = x' <;> by_cases h2 : x = x₀ <;> by_cases h3 : a = a' <;> by_cases h4 : z = z' <;> simp_all

/-- The point projection conjugated by the left unitor is the point projection of `Z`. -/
theorem leftUnitor_pointProj (Z : Type) [Fintype Z] [DecidableEq Z] :
    ((1 : Matrix X X ℂ) ⊗ₖ (Carrier.leftUnitorMat Z : Matrix Z (Unit × Z) ℂ)) *
        rtensorMat (pointProj x₀ Unit) Z *
      ((1 : Matrix X X ℂ) ⊗ₖ (Carrier.leftUnitorMat Z : Matrix Z (Unit × Z) ℂ))ᴴ = pointProj x₀ Z := by
  rw [pointProj_rtensorMat]
  ext ⟨x, z⟩ ⟨x', z'⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply,
    Carrier.leftUnitorMat, Matrix.of_apply, Matrix.diagonal_apply, Matrix.one_apply, Prod.mk.injEq]
  simp only [Fintype.univ_unit, Finset.sum_singleton]
  by_cases h1 : x = x' <;> by_cases h2 : x = x₀ <;> by_cases h4 : z = z' <;>
    simp_all [Finset.sum_ite_eq, eq_comm]

end Mats

/-! ### The reading of maps cut by a closed arrow -/

section Reading

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} {R : F.SlotResolution sort k} {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  {hV : CornerData R.refAlg V} {hp : V * Vᴴ ∈ R.refAlg}
  {L : Type} {Y : L → Type} [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)] {P : ∀ a, F.Carrier (Y a)}
  {pass : ∀ w : Word L, PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass (wordCar P w) sort R.ι) (V * Vᴴ)}
  {B : FrameBank (sort := sort) (Y := Y) P}

/-- The left action of an actual closed arrow is actual. -/
theorem lact_mem_pairOpened {q : @Quiver.Hom (ReadWords.Words (letterRead R hV hp P pass)) _ .empty .empty}
    (hq : q ∈ (pairOpenedAct R hV hp P pass B).actual) (w : Word L) :
    lact (K := ReadWords.Words (letterRead R hV hp P pass)) q w ∈ (pairOpenedAct R hV hp P pass B).actual := by
  have hli : (@MonoidalCategoryStruct.leftUnitor (ReadWords.Words (letterRead R hV hp P pass)) _ _ w).inv ∈
      (pairOpenedAct R hV hp P pass B).actual := by
    have h := (pairOpenedAct R hV hp P pass B).adjoint_mem ((pairOpenedAct R hV hp P pass B).leftUnitor_mem w)
    rwa [(ReadWords.dagger (letterRead R hV hp P pass) BimCat.bimMonoidalDagger).adjoint_leftUnitor] at h
  exact (pairOpenedAct R hV hp P pass B).comp_mem hli ((pairOpenedAct R hV hp P pass B).comp_mem
    ((pairOpenedAct R hV hp P pass B).whiskerRight_mem w hq) ((pairOpenedAct R hV hp P pass B).leftUnitor_mem w))

/-- The right action of an actual closed arrow is actual. -/
theorem ract_mem_pairOpened {q : @Quiver.Hom (ReadWords.Words (letterRead R hV hp P pass)) _ .empty .empty}
    (hq : q ∈ (pairOpenedAct R hV hp P pass B).actual) (w : Word L) :
    ract (K := ReadWords.Words (letterRead R hV hp P pass)) q w ∈ (pairOpenedAct R hV hp P pass B).actual := by
  have hri : (@MonoidalCategoryStruct.rightUnitor (ReadWords.Words (letterRead R hV hp P pass)) _ _ w).inv ∈
      (pairOpenedAct R hV hp P pass B).actual := by
    have h := (pairOpenedAct R hV hp P pass B).adjoint_mem ((pairOpenedAct R hV hp P pass B).rightUnitor_mem w)
    rwa [(ReadWords.dagger (letterRead R hV hp P pass) BimCat.bimMonoidalDagger).adjoint_rightUnitor] at h
  exact (pairOpenedAct R hV hp P pass B).comp_mem hri ((pairOpenedAct R hV hp P pass B).comp_mem
    ((pairOpenedAct R hV hp P pass B).whiskerLeft_mem w hq) ((pairOpenedAct R hV hp P pass B).rightUnitor_mem w))

variable (hcard : ∀ s, F.slotCount sort s ≤ Fintype.card (F.X s)) (hA : lastTwo sort 0 ≠ lastTwo sort 1)
  (h_vv : V * Vᴴ = 1)

include hcard hA h_vv

/-- **The left action of a closed arrow reading as a point indicator reads as the point indicator** on every word. -/
theorem pairRead_lact_pointProj {x₀ : F.Tup (lastTwo sort)}
    {q : @Quiver.Hom (ReadWords.Words (letterRead R hV hp P pass)) _ .empty .empty}
    (hq : q ∈ (pairOpenedAct R hV hp P pass B).actual) (hqe : pairRead R hV hp P pass B q = pointProj x₀ Unit)
    (w : Word L) :
    pairRead R hV hp P pass B (lact (K := ReadWords.Words (letterRead R hV hp P pass)) q w) =
      pointProj x₀ (wordTy Y w) := by
  have hli : (@MonoidalCategoryStruct.leftUnitor (ReadWords.Words (letterRead R hV hp P pass)) _ _ w).inv ∈
      (pairOpenedAct R hV hp P pass B).actual := by
    have h := (pairOpenedAct R hV hp P pass B).adjoint_mem ((pairOpenedAct R hV hp P pass B).leftUnitor_mem w)
    rwa [(ReadWords.dagger (letterRead R hV hp P pass) BimCat.bimMonoidalDagger).adjoint_leftUnitor] at h
  have hwr := (pairOpenedAct R hV hp P pass B).whiskerRight_mem w hq
  have hl := (pairOpenedAct R hV hp P pass B).leftUnitor_mem w
  unfold SymPlGH.Decision.Spaces.Pair.lact
  rw [pairRead_comp hcard hA h_vv hli ((pairOpenedAct R hV hp P pass B).comp_mem hwr hl),
    pairRead_comp hcard hA h_vv hwr hl, pairRead_whiskerRight hcard hA h_vv hq,
    pairRead_leftUnitor_inv hcard hA h_vv, pairRead_leftUnitor hcard hA h_vv, hqe]
  exact leftUnitor_pointProj _

/-- **Every actual map commutes in its reading with the point indicator** of a closed arrow reading as it. -/
theorem pairRead_mul_pointProj_comm {x₀ : F.Tup (lastTwo sort)}
    {q : @Quiver.Hom (ReadWords.Words (letterRead R hV hp P pass)) _ .empty .empty}
    (hq : q ∈ (pairOpenedAct R hV hp P pass B).actual) (hqe : pairRead R hV hp P pass B q = pointProj x₀ Unit)
    {u v : Word L} {f : @Quiver.Hom (ReadWords.Words (letterRead R hV hp P pass)) _ u v}
    (hf : f ∈ (pairOpenedAct R hV hp P pass B).actual) :
    pairRead R hV hp P pass B f * pointProj x₀ (wordTy Y u) =
      pointProj x₀ (wordTy Y v) * pairRead R hV hp P pass B f := by
  have e := congrArg (pairRead R hV hp P pass B) (lact_natural q f)
  rw [pairRead_comp hcard hA h_vv (lact_mem_pairOpened hq u) hf,
    pairRead_comp hcard hA h_vv hf (lact_mem_pairOpened hq v), pairRead_lact_pointProj hcard hA h_vv hq hqe,
    pairRead_lact_pointProj hcard hA h_vv hq hqe] at e
  exact e

section Cut

variable {x₀ : F.Tup (lastTwo sort)} {q : @Quiver.Hom (ReadWords.Words (letterRead R hV hp P pass)) _ .empty .empty}
  (hq : q ∈ (pairOpenedAct R hV hp P pass B).actual) (hqe : pairRead R hV hp P pass B q = pointProj x₀ Unit)
  (a a' : Word L) {u v : Word L} {g : @Quiver.Hom (ReadWords.Words (letterRead R hV hp P pass)) _ u v}
  (hg : g ∈ (pairOpenedAct R hV hp P pass B).actual)

include hq hqe hg

/-- The whiskered map `a g a'` reads through the left tensor rule past `a` and the right tensor rule past `a'`. -/
theorem pairRead_whiskerLR :
    pairRead R hV hp P pass B
        (@MonoidalCategoryStruct.whiskerRight (ReadWords.Words (letterRead R hV hp P pass)) _ _ _ _
          (@MonoidalCategoryStruct.whiskerLeft (ReadWords.Words (letterRead R hV hp P pass)) _ _ a u v g) a') =
      rtensorMat (ltensorMat (F.framePassage (wordCar P a) (lastTwo sort)) (pairRead R hV hp P pass B g))
        (wordTy Y a') :=
  (pairRead_whiskerRight hcard hA h_vv ((pairOpenedAct R hV hp P pass B).whiskerLeft_mem a hg) a').trans
    (congrArg (fun m => rtensorMat m (wordTy Y a')) (pairRead_whiskerLeft hcard hA h_vv hg a))

/-- **The reading of a map cut on both sides by a closed arrow reading as a point indicator** (Section 15: the pads
`S = eW`, `Sᵛ = Wᵛe`): `a g a'` followed by the left and the right action of `q` reads as the right action, the
indicator of the point, and the reading of `a g a'`. -/
theorem pairRead_padCut :
    pairRead R hV hp P pass B
        (@MonoidalCategoryStruct.whiskerRight (ReadWords.Words (letterRead R hV hp P pass)) _ _ _ _
            (@MonoidalCategoryStruct.whiskerLeft (ReadWords.Words (letterRead R hV hp P pass)) _ _ a u v g) a' ≫
          lact (K := ReadWords.Words (letterRead R hV hp P pass)) q (.tensor (.tensor a v) a') ≫
            ract (K := ReadWords.Words (letterRead R hV hp P pass)) q (.tensor (.tensor a v) a')) =
      pairRead R hV hp P pass B (ract (K := ReadWords.Words (letterRead R hV hp P pass)) q
          (.tensor (.tensor a v) a')) * pointProj x₀ (wordTy Y (.tensor (.tensor a v) a')) *
        pairRead R hV hp P pass B
          (@MonoidalCategoryStruct.whiskerRight (ReadWords.Words (letterRead R hV hp P pass)) _ _ _ _
            (@MonoidalCategoryStruct.whiskerLeft (ReadWords.Words (letterRead R hV hp P pass)) _ _ a u v g) a') := by
  have hwr := (pairOpenedAct R hV hp P pass B).whiskerRight_mem a'
    ((pairOpenedAct R hV hp P pass B).whiskerLeft_mem a hg)
  have hl := lact_mem_pairOpened hq (.tensor (.tensor a v) a')
  have hr := ract_mem_pairOpened hq (.tensor (.tensor a v) a')
  rw [pairRead_comp hcard hA h_vv hwr ((pairOpenedAct R hV hp P pass B).comp_mem hl hr),
    pairRead_comp hcard hA h_vv hl hr, pairRead_lact_pointProj hcard hA h_vv hq hqe]

/-- The cut map vanishes off the rows over the point. -/
theorem pairRead_padCut_lSupp :
    LSupp x₀ (pairRead R hV hp P pass B
        (@MonoidalCategoryStruct.whiskerRight (ReadWords.Words (letterRead R hV hp P pass)) _ _ _ _
            (@MonoidalCategoryStruct.whiskerLeft (ReadWords.Words (letterRead R hV hp P pass)) _ _ a u v g) a' ≫
          lact (K := ReadWords.Words (letterRead R hV hp P pass)) q (.tensor (.tensor a v) a') ≫
            ract (K := ReadWords.Words (letterRead R hV hp P pass)) q (.tensor (.tensor a v) a'))) := by
  rw [pairRead_padCut hcard hA h_vv hq hqe a a' hg,
    pairRead_mul_pointProj_comm hcard hA h_vv hq hqe (ract_mem_pairOpened hq _), Matrix.mul_assoc]
  exact LSupp.mul_right lSupp_pointProj _

/-- The cut map vanishes off the columns over the point. -/
theorem pairRead_padCut_rSupp :
    RSupp x₀ (pairRead R hV hp P pass B
        (@MonoidalCategoryStruct.whiskerRight (ReadWords.Words (letterRead R hV hp P pass)) _ _ _ _
            (@MonoidalCategoryStruct.whiskerLeft (ReadWords.Words (letterRead R hV hp P pass)) _ _ a u v g) a' ≫
          lact (K := ReadWords.Words (letterRead R hV hp P pass)) q (.tensor (.tensor a v) a') ≫
            ract (K := ReadWords.Words (letterRead R hV hp P pass)) q (.tensor (.tensor a v) a'))) := by
  have hwr := (pairOpenedAct R hV hp P pass B).whiskerRight_mem a'
    ((pairOpenedAct R hV hp P pass B).whiskerLeft_mem a hg)
  rw [pairRead_padCut hcard hA h_vv hq hqe a a' hg, Matrix.mul_assoc,
    ← pairRead_mul_pointProj_comm hcard hA h_vv hq hqe hwr, ← Matrix.mul_assoc]
  exact RSupp.mul_left _ rSupp_pointProj

/-- **The block over the point of the cut map**: `uᴴ u`, `u` the block at the point of the passage of the frame past
the target word, times the block of the left tensor rule of `g` past `a`, tensored with the identity of `a'`. -/
theorem pointBlock_pairRead_padCut :
    pointBlock x₀ (pairRead R hV hp P pass B
        (@MonoidalCategoryStruct.whiskerRight (ReadWords.Words (letterRead R hV hp P pass)) _ _ _ _
            (@MonoidalCategoryStruct.whiskerLeft (ReadWords.Words (letterRead R hV hp P pass)) _ _ a u v g) a' ≫
          lact (K := ReadWords.Words (letterRead R hV hp P pass)) q (.tensor (.tensor a v) a') ≫
            ract (K := ReadWords.Words (letterRead R hV hp P pass)) q (.tensor (.tensor a v) a'))) =
      HMul.hMul (β := Matrix (wordTy Y (.tensor (.tensor a v) a')) (wordTy Y (.tensor (.tensor a u) a')) ℂ)
        ((passageBlock (F.framePassage (wordCar P (.tensor (.tensor a v) a')) (lastTwo sort)) x₀ x₀)ᴴ *
          passageBlock (F.framePassage (wordCar P (.tensor (.tensor a v) a')) (lastTwo sort)) x₀ x₀)
        (pointBlock x₀ (ltensorMat (F.framePassage (wordCar P a) (lastTwo sort)) (pairRead R hV hp P pass B g)) ⊗ₖ
          (1 : Matrix (wordTy Y a') (wordTy Y a') ℂ)) := by
  have hrc : RowCut x₀ (pairRead R hV hp P pass B (ract (K := ReadWords.Words (letterRead R hV hp P pass)) q
      (.tensor (.tensor a v) a'))) :=
    rowCut_of_mul_pointProj (pairRead_mul_pointProj_comm hcard hA h_vv hq hqe (ract_mem_pairOpened hq _))
  have hqr : RSupp x₀ (pairRead R hV hp P pass B q) := by rw [hqe]; exact rSupp_pointProj
  have hql : LSupp x₀ (pairRead R hV hp P pass B q) := by rw [hqe]; exact lSupp_pointProj
  have hqb : pointBlock x₀ (pairRead R hV hp P pass B q) = 1 := by rw [hqe]; exact pointBlock_pointProj
  have hb : pointBlock x₀ (pairRead R hV hp P pass B
      (@MonoidalCategoryStruct.whiskerRight (ReadWords.Words (letterRead R hV hp P pass)) _ _ _ _
        (@MonoidalCategoryStruct.whiskerLeft (ReadWords.Words (letterRead R hV hp P pass)) _ _ a u v g) a')) =
      pointBlock x₀ (ltensorMat (F.framePassage (wordCar P a) (lastTwo sort)) (pairRead R hV hp P pass B g)) ⊗ₖ
        (1 : Matrix (wordTy Y a') (wordTy Y a') ℂ) :=
    (congrArg (pointBlock x₀) (pairRead_whiskerLR hcard hA h_vv hq hqe a a' hg)).trans (pointBlock_rtensorMat _)
  rw [pairRead_padCut hcard hA h_vv hq hqe a a' hg, Matrix.mul_assoc, pointBlock_mul_of_rowCut hrc,
    pointBlock_pairRead_ract hcard hA h_vv hq hql hqr hqb,
    pointBlock_mul_of_rowCut (RSupp.row_cut rSupp_pointProj), pointBlock_pointProj, Matrix.one_mul, hb]
  rfl

end Cut

end Reading

/-! ### The transport of a padded map through isometries with cut ranges -/

section Monoidal

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-- **A padded map transported through isometries whose range projections are the left action of `o` on the left pad
and the right action of `o` on the right pad** is the transported map whiskered by the pads, then cut by the left and
the right action of `o` (Section 15: `S = eW`, `Sᵛ = Wᵛe`). -/
theorem padTransport_eq {S A H A' U U' T T' : C} (jS : S ⟶ A) (jH : H ⟶ A') (Ju : U ⟶ U') (Jw : T ⟶ T')
    (φ : U ⟶ T) (o : 𝟙_ C ⟶ 𝟙_ C) (hS : d.adjoint jS ≫ jS = lact o A) (hH : d.adjoint jH ≫ jH = ract o A') :
    d.adjoint ((jS ⊗ₘ Ju) ⊗ₘ jH) ≫ ((S ◁ φ) ▷ H) ≫ ((jS ⊗ₘ Jw) ⊗ₘ jH) =
      ((A ◁ (d.adjoint Ju ≫ φ ≫ Jw)) ▷ A') ≫ lact o ((A ⊗ T') ⊗ A') ≫ ract o ((A ⊗ T') ⊗ A') := by
  rw [ReadWords.adjoint_tensorHom', ReadWords.adjoint_tensorHom', SymPlGH.Decision.Spaces.Pair.lact_tensor,
    SymPlGH.Decision.Spaces.Pair.lact_tensor, SymPlGH.Decision.Spaces.Pair.ract_tensor, ← hS, ← hH]
  simp only [← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]

end Monoidal

end SymPlGH.Evaluation.Odd.Record
