module

public import SymPlGH.Paper.Section14StepsWeightWireFrame

@[expose] public section

attribute [local simp] Function.swap

/-!
# The passage of the other colour through a wire read off a channel on the matrices (Section 14.6,
Lemma 14.17 (f))

A channel is a property of a realisable map on the matrices of the colour wire. For such a map `S` on `V ⊗ V^∨`
and passages `f₁`, `f₂` of a wire `𝕐` through `V`:

* `matrices_passage_bankC` : the map that inserts the cup `s` of `𝕐` between `V` and `V^∨`, passes `𝕐` back through
  `V` by `f₁^*` and `𝕐^∨` through `V^∨` by the mate of `f₁`, applies `S`, passes the two back by `f₂` and the adjoint
  of the mate of `f₂`, and closes `𝕐 ⊗ 𝕐^∨` by the cap, is realisable on the matrices of `V`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option quotPrecheck false

namespace SymPlGH.Paper.StepsMatricesRoute

open Matrix SymPlGH.CopyPartition SymPlGH.TwoSorted MarkedRectangularOperator SymPlGH.Paper.StepsFiveWire
  SymPlGH.Paper.StepsEntranceBoxes SymPlGH.Paper.StepsChannel SymPlGH.Paper.StepsWireSystem
open scoped Kronecker ComplexConjugate

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R}

local notation "emb" => D.presentation.field.complexEmbedding

variable {X : Type} [Fintype X] [DecidableEq X] {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **The passage of the other colour around a realisable map on the matrices is realisable.** -/
theorem matrices_passage_bankC {side : Bool} {colour : Fin q ↪ Fin q ⊕ Fin q}
    (c : CheckerboardEncoderControl D.residuePalette side colour emb) [Nonempty Y] (V : ChargedWire D X)
    (Vr : ChargedWire D Y) {f₁ f₂ : Matrix (X × Y) (Y × X) ℂ} (h₁ : RealisablePassageC Vr V f₁)
    (h₂ : RealisablePassageC Vr V f₂) {S : Matrix (X × X) (X × X) ℂ}
    (hS : RealisableC (prodC V V.dual) (prodC V V.dual) S) :
    RealisableC (prodC V V.dual) (prodC V V.dual) (Matrix.of fun (o i : X × X) =>
      ∑ y, ∑ m, ∑ a', ∑ b', ∑ m', ∑ c', ∑ e', ∑ yh,
        passageBlock f₂ y m o.1 a' * star (passageBlock f₂ y m' o.2 b') *
          (S (a', b') (c', e') * (star (passageBlock f₁ yh m i.1 c') * passageBlock f₁ yh m' i.2 e'))) := by
  -- the pieces
  have cup := Vr.cupS_holds
  have I1 : RealisableC V.dual (prodC (prodC Vr Vr.dual) V.dual) _ :=
    StepsWeightChannel.insertLeft_current V.dual.unit cup
  have T1 := RealisableC.prod (realisableC_id V) I1
  have h₁a : RealisableC (prodC V Vr) (prodC Vr V) f₁ᴴ :=
    D.residuePalette.currentCodeMapBank_adjoint c.mirror c.edge c.left c.right c.conjugate c.compatible h₁
  have m₁ : RealisableC (prodC Vr.dual V.dual) (prodC V.dual Vr.dual) (mateMat f₁) := realisablePassageC_mate h₁
  have m₂ : RealisableC (prodC Vr.dual V.dual) (prodC V.dual Vr.dual) (mateMat f₂) := realisablePassageC_mate h₂
  have m₂a : RealisableC (prodC V.dual Vr.dual) (prodC Vr.dual V.dual) (mateMat f₂)ᴴ :=
    D.residuePalette.currentCodeMapBank_adjoint c.mirror c.edge c.left c.right c.conjugate c.compatible m₂
  have h₂' : RealisableC (prodC Vr V) (prodC V Vr) f₂ := h₂
  have cap := D.residuePalette.currentCodeMapBank_adjoint c.mirror c.edge c.left c.right c.conjugate c.compatible
    Vr.cupS_holds
  -- stage A: the cup between the legs
  have TA : RealisableC (prodC V V.dual) (prodC (prodC V Vr) (prodC Vr.dual V.dual))
      (Matrix.of fun (o : (X × Y) × (Y × X)) (i : X × X) =>
        if o.1.1 = i.1 ∧ o.1.2 = o.2.1 ∧ o.2.2 = i.2 then (1 : ℂ) else 0) := by
    have h := RealisableC.comp (RealisableC.comp T1 (RealisableC.prod (realisableC_id V)
      (realisableC_assocR Vr Vr.dual V.dual))) (realisableC_assocL V Vr (prodC Vr.dual V.dual))
    convert h using 1
    ext ⟨⟨x, y⟩, ⟨y', z⟩⟩ ⟨c', e⟩
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.kronecker_apply, perm, Matrix.submatrix_apply,
      Matrix.one_apply, Fintype.sum_prod_type, Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, id,
      coordinateCupColumn]
    simp [Prod.mk.injEq, ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq', eq_comm]
  -- stage B: the colour passes back through `V` and `V^∨`
  have TB : RealisableC (prodC V V.dual) (prodC (prodC Vr V) (prodC V.dual Vr.dual))
      (Matrix.of fun (o : (Y × X) × (X × Y)) (i : X × X) =>
        ∑ yh, star (f₁ (i.1, yh) (o.1.1, o.1.2)) * f₁ (i.2, yh) (o.2.2, o.2.1)) := by
    have h := RealisableC.comp TA (RealisableC.prod h₁a m₁)
    convert h using 1
    ext ⟨⟨m, c'⟩, ⟨e', mb⟩⟩ ⟨c0, e⟩
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.kronecker_apply, Fintype.sum_prod_type,
      conjTranspose_apply, mateMat, Matrix.submatrix_apply, transpose_apply, Equiv.prodComm_apply, Prod.swap_prod_mk]
    simp [ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq']
  -- stage C: the map on the matrices between the two strands
  have TC1 : RealisableC (prodC V V.dual) (prodC Vr (prodC (prodC V V.dual) Vr.dual))
      (Matrix.of fun (o : Y × ((X × X) × Y)) (i : X × X) =>
        ∑ yh, star (f₁ (i.1, yh) (o.1, o.2.1.1)) * f₁ (i.2, yh) (o.2.2, o.2.1.2)) := by
    have h := RealisableC.comp (RealisableC.comp TB (realisableC_assocR Vr V (prodC V.dual Vr.dual)))
      (RealisableC.prod (realisableC_id Vr) (realisableC_assocL V V.dual Vr.dual))
    convert h using 1
    ext ⟨m, ⟨a', b'⟩, mb⟩ ⟨c0, e⟩
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.kronecker_apply, perm, Matrix.submatrix_apply,
      Matrix.one_apply, Fintype.sum_prod_type, Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, id]
    simp [ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq']
  have TC : RealisableC (prodC V V.dual) (prodC Vr (prodC (prodC V V.dual) Vr.dual))
      (Matrix.of fun (o : Y × ((X × X) × Y)) (i : X × X) => ∑ c', ∑ e', S o.2.1 (c', e') *
        ∑ yh, star (f₁ (i.1, yh) (o.1, c')) * f₁ (i.2, yh) (o.2.2, e')) := by
    have h := RealisableC.comp TC1 (RealisableC.prod (realisableC_id Vr) (RealisableC.prod hS (realisableC_id Vr.dual)))
    convert h using 1
    ext ⟨m, ⟨a', b'⟩, mb⟩ ⟨c0, e⟩
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.kronecker_apply, Matrix.one_apply, Fintype.sum_prod_type]
    simp only [mul_ite, ite_mul, one_mul, mul_one, zero_mul, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    rw [Finset.sum_eq_single m (fun b _ hb => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
      simp [Ne.symm hb]) (by simp)]
    simp
  -- stage D: the colour passes forward through `V` and `V^∨`
  set Ce : Y → X → X → Y → X × X → ℂ := fun m a' b' mb i => ∑ c', ∑ e', S (a', b') (c', e') *
    ∑ yh, star (f₁ (i.1, yh) (m, c')) * f₁ (i.2, yh) (mb, e') with hCe
  have TD1 : RealisableC (prodC V V.dual) (prodC (prodC Vr V) (prodC V.dual Vr.dual))
      (Matrix.of fun (o : (Y × X) × (X × Y)) (i : X × X) => Ce o.1.1 o.1.2 o.2.1 o.2.2 i) := by
    have h := RealisableC.comp (RealisableC.comp TC (RealisableC.prod (realisableC_id Vr)
      (realisableC_assocR V V.dual Vr.dual))) (realisableC_assocL Vr V (prodC V.dual Vr.dual))
    convert h using 1
    ext ⟨⟨m, a'⟩, ⟨b', mb⟩⟩ ⟨c0, e⟩
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.kronecker_apply, perm, Matrix.submatrix_apply,
      Matrix.one_apply, Fintype.sum_prod_type, Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, id, hCe]
    simp [ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq']
  have TD : RealisableC (prodC V V.dual) (prodC (prodC V Vr) (prodC Vr.dual V.dual))
      (Matrix.of fun (o : (X × Y) × (Y × X)) (i : X × X) => ∑ m, ∑ a', ∑ b', ∑ mb,
        f₂ (o.1.1, o.1.2) (m, a') * star (f₂ (o.2.2, o.2.1) (mb, b')) * Ce m a' b' mb i) := by
    have h := RealisableC.comp TD1 (RealisableC.prod h₂' m₂a)
    convert h using 1
    ext ⟨⟨a, y⟩, ⟨yb, b⟩⟩ ⟨c0, e⟩
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.kronecker_apply, Fintype.sum_prod_type,
      conjTranspose_apply, mateMat, Matrix.submatrix_apply, transpose_apply, Equiv.prodComm_apply,
      Prod.swap_prod_mk]
  -- stage E: the cap
  set De : X → Y → Y → X → X × X → ℂ := fun a y yb b i => ∑ m, ∑ a', ∑ b', ∑ mb,
    f₂ (a, y) (m, a') * star (f₂ (b, yb) (mb, b')) * Ce m a' b' mb i with hDe
  have TE1 : RealisableC (prodC V V.dual) (prodC V (prodC (prodC Vr Vr.dual) V.dual))
      (Matrix.of fun (o : X × ((Y × Y) × X)) (i : X × X) => De o.1 o.2.1.1 o.2.1.2 o.2.2 i) := by
    have h := RealisableC.comp (RealisableC.comp TD (realisableC_assocR V Vr (prodC Vr.dual V.dual)))
      (RealisableC.prod (realisableC_id V) (realisableC_assocL Vr Vr.dual V.dual))
    convert h using 1
    ext ⟨a, ⟨y, yb⟩, b⟩ ⟨c0, e⟩
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.kronecker_apply, perm, Matrix.submatrix_apply,
      Matrix.one_apply, Fintype.sum_prod_type, Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, id, hDe]
    simp [ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq']
  have Q0 := D.residuePalette.currentCodeMapBank_parallel cap V.dual.unit
  have Q1 := D.residuePalette.currentCodeMapBank_recastCuts Q0 rfl (show V.dual.len = 0 + V.dual.len by omega)
    rfl ?_ rfl ?_ (Equiv.refl _) (Equiv.punitProd X).symm (v' := V.dual.word) (q' := V.dual.cur)
    (B' := V.dual.chart) (u' := (prodC (prodC Vr Vr.dual) V.dual).word) (p' := (prodC (prodC Vr Vr.dual) V.dual).cur)
    (A' := (prodC (prodC Vr Vr.dual) V.dual).chart) rfl ?_
  · have Q2 : RealisableC (prodC V (prodC (prodC Vr Vr.dual) V.dual)) (prodC V V.dual) _ :=
      D.residuePalette.currentCodeMapBank_parallel V.unit Q1
    have Y := RealisableC.comp TE1 Q2
    convert Y using 1
    ext ⟨a, b⟩ ⟨c0, e⟩
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.submatrix_apply, Matrix.kronecker_apply,
      Fintype.sum_prod_type, Matrix.one_apply, conjTranspose_apply, coordinateCupColumn,
      Equiv.refl_apply, Equiv.punitProd_symm_apply, id]
    symm
    rw [Finset.sum_eq_single a (fun b _ hb => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
      Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hb]) (by simp)]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_eq_single y (fun b _ hb => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hb]) (by simp)]
    rw [Finset.sum_eq_single b (fun b' _ hb => by simp [Ne.symm hb]) (by simp)]
    simp only [if_true, star_one, one_mul, mul_one, hDe, hCe, Finset.mul_sum]
    rfl
  · funext i
    simp only [Function.comp_apply]
    rw [show Fin.cast (show V.dual.len = 0 + V.dual.len by omega) i = Fin.natAdd 0 i from Fin.ext (by simp),
      Fin.append_right]
  · funext i
    simp only [Function.comp_apply]
    rw [show Fin.cast (show V.dual.len = 0 + V.dual.len by omega) i = Fin.natAdd 0 i from Fin.ext (by simp),
      Fin.append_right]
  · ext pins x
    rw [Matrix.submatrix_apply]
    simp only [Equiv.punitProd_symm_apply]
    rw [oPC_apply]
    simp only [emptyPacketChart, Matrix.of_apply, one_mul]
    congr 1
    funext k
    simp only [Function.comp_apply]
    congr 1
    exact Fin.ext (by simp)

end SymPlGH.Paper.StepsMatricesRoute
