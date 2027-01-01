module

public import SymPlGH.Paper.Section14StepsEntranceRealisable
public import SymPlGH.Paper.Section14StepsWeightChannel

@[expose] public section

attribute [local simp] Function.swap

/-!
# Channels with a charged auxiliary wire (Section 14.6, Lemma 14.17, `Channels and displacement wires')

A channel of the print has an auxiliary wire closed on one side of the colour wire; the wire may carry a current.

* `sop_realisableC` : for a realisable Stinespring isometry `V → V ⊗ K` of a family `H`, with `K` a charged wire,
  the matrix `sop H` of `X ↦ ∑_k H_k X H_k^*` is realisable on the matrices of `V`: the isometry beside its
  turned conjugate, the auxiliary wire closed by the cap.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option quotPrecheck false

namespace SymPlGH.Paper.StepsChargedChannel

open Matrix SymPlGH.CopyPartition SymPlGH.TwoSorted MarkedRectangularOperator SymPlGH.Paper.StepsFiveWire
  SymPlGH.Paper.StepsEntranceBoxes SymPlGH.Paper.StepsChannel SymPlGH.Paper.StepsWireSystem
open scoped Kronecker ComplexConjugate

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R}

local notation "emb" => D.presentation.field.complexEmbedding

/-- **The matrix of a map with a charged realisable Stinespring isometry is realisable on the matrices.** -/
theorem sop_realisableC {side : Bool} {colour : Fin q ↪ Fin q ⊕ Fin q}
    (c : CheckerboardEncoderControl D.residuePalette side colour emb) {ι L : Type} [Fintype ι] [DecidableEq ι]
    [Fintype L] [DecidableEq L] [Nonempty L] (V : ChargedWire D ι) (K : ChargedWire D L) (H : L → Matrix ι ι ℂ)
    (hS : RealisableC V (prodC V K) (stinespring H)) :
    RealisableC V.matrices V.matrices (sop H) := by
  have a := D.residuePalette.currentCodeMapBank_adjoint c.mirror c.edge c.left c.right c.conjugate c.compatible hS
  have t : RealisableC V.dual (prodC V K).dual ((stinespring H)ᴴ)ᵀ :=
    D.residuePalette.currentCodeMapBank_dualTranspose a
  have Sb : RealisableC V.dual (prodC K.dual V.dual) (Matrix.of fun (o : L × ι) z => star (H o.1 o.2 z)) := by
    have h := RealisableC.comp t (realisableC_prodDual V K)
    convert h using 1
    ext ⟨k, x⟩ z
    rw [Matrix.mul_apply, Fintype.sum_eq_single (x, k)]
    · simp [stinespring, Matrix.one_apply]
    · intro o ho
      simp only [Matrix.submatrix_apply, Matrix.one_apply, id, Equiv.prodComm_apply]
      have hne : (x, k) ≠ o := fun e => ho (by rw [← e])
      simp [hne]
  have X1 := RealisableC.prod hS Sb
  have X3 : RealisableC (prodC V V.dual) (prodC V (prodC (prodC K K.dual) V.dual))
      (Matrix.of fun (o : ι × ((L × L) × ι)) (i : ι × ι) => H o.2.1.1 o.1 i.1 * star (H o.2.1.2 o.2.2 i.2)) := by
    have h := RealisableC.comp (RealisableC.comp X1 (realisableC_assocR V K (prodC K.dual V.dual)))
      (RealisableC.prod (realisableC_id V) (realisableC_assocL K K.dual V.dual))
    convert h using 1
    ext ⟨x, ⟨k, k'⟩, z⟩ ⟨i1, i2⟩
    simp only [Matrix.mul_apply, Matrix.kronecker_apply, perm, Matrix.submatrix_apply, Matrix.one_apply,
      Matrix.of_apply, id, Fintype.sum_prod_type]
    simp [stinespring, Matrix.one_apply, Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, ite_and]
  have cap := D.residuePalette.currentCodeMapBank_adjoint c.mirror c.edge c.left c.right c.conjugate c.compatible
    K.cupS_holds
  have Q0 := D.residuePalette.currentCodeMapBank_parallel cap V.dual.unit
  have Q1 := D.residuePalette.currentCodeMapBank_recastCuts Q0 rfl (show V.dual.len = 0 + V.dual.len by omega)
    rfl ?_ rfl ?_ (Equiv.refl _) (Equiv.punitProd ι).symm (v' := V.dual.word) (q' := V.dual.cur)
    (B' := V.dual.chart) (u' := (prodC (prodC K K.dual) V.dual).word) (p' := (prodC (prodC K K.dual) V.dual).cur)
    (A' := (prodC (prodC K K.dual) V.dual).chart) rfl ?_
  · have Q2 : RealisableC (prodC V (prodC (prodC K K.dual) V.dual)) V.matrices _ :=
      D.residuePalette.currentCodeMapBank_parallel V.unit Q1
    have Y := RealisableC.comp X3 Q2
    unfold RealisableC at Y ⊢
    convert Y using 1
    · rfl
    ext ⟨p, p'⟩ ⟨x, x'⟩
    simp only [sop, Matrix.mul_apply, Matrix.of_apply, Matrix.submatrix_apply, Matrix.kronecker_apply,
      Fintype.sum_prod_type, Matrix.one_apply, conjTranspose_apply, coordinateCupColumn,
      Equiv.refl_apply, Equiv.punitProd_symm_apply, id]
    symm
    rw [Finset.sum_eq_single p (fun b _ hb => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
      Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hb]) (by simp)]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_eq_single y (fun b _ hb => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hb]) (by simp)]
    rw [Finset.sum_eq_single p' (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    simp [Complex.star_def]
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

section Passage

variable {X : Type} [Fintype X] [DecidableEq X] {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **The Stinespring isometry of the sandwiched family is realisable**, with charged wires: the cup `s` of `𝕐`
after `V`, the passage `f₁^*`, the Stinespring isometry of `H` with its charged auxiliary wire `K`, and the
passage `f₂`. -/
theorem stinespring_passage_bankC [Nonempty Y] (V : ChargedWire D X) (Vr : ChargedWire D Y)
    {f₁ f₂ : Matrix (X × Y) (Y × X) ℂ} (h₁ : RealisableC (prodC V Vr) (prodC Vr V) f₁ᴴ)
    (h₂ : RealisableC (prodC Vr V) (prodC V Vr) f₂) {Mk : Type} [Fintype Mk] [DecidableEq Mk]
    {H : Mk → Matrix X X ℂ} (K : ChargedWire D Mk) (hS : RealisableC V (prodC V K) (stinespring H)) :
    RealisableC V (prodC V (prodC Vr (prodC K Vr.dual)))
      (stinespring (fun p : Y × (Mk × Y) => ∑ y', passageBlock f₂ p.1 y' * H p.2.1 * (passageBlock f₁ p.2.2 y')ᴴ)) := by
  have cup := Vr.cupS_holds
  have S1 : RealisableC V (prodC V (prodC Vr Vr.dual)) _ := StepsWeightChannel.insertRight_current V.unit cup
  have T1 : RealisableC V (prodC (prodC V Vr) Vr.dual)
      (Matrix.of fun (o : (X × Y) × Y) (x : X) => if o.1.1 = x ∧ o.1.2 = o.2 then (1 : ℂ) else 0) := by
    have h := RealisableC.comp S1 (realisableC_assocL V Vr Vr.dual)
    convert h using 1
    ext ⟨⟨x0, y0⟩, y1⟩ x
    rw [Matrix.mul_apply, Fintype.sum_eq_single (x0, (y0, y1))]
    · simp [perm, Matrix.one_apply, coordinateCupColumn, ite_and]
    · intro o ho
      have hne : (x0, (y0, y1)) ≠ o := fun e => ho e.symm
      simp [perm, Matrix.one_apply, Equiv.prodAssoc_apply, hne]
  have T2 : RealisableC V (prodC (prodC Vr V) Vr.dual)
      (Matrix.of fun (o : (Y × X) × Y) (x : X) => star (f₁ (x, o.2) o.1)) := by
    have h := RealisableC.comp T1 (RealisableC.prod h₁ (realisableC_id Vr.dual))
    convert h using 1
    ext ⟨⟨y', b⟩, yh⟩ x
    simp only [Matrix.mul_apply, Matrix.kronecker_apply, Matrix.of_apply, Matrix.one_apply, conjTranspose_apply,
      Fintype.sum_prod_type]
    simp only [mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, ite_and]
    simp [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.sum_ite_irrel]
  have T3 : RealisableC V (prodC (prodC (prodC Vr V) K) Vr.dual)
      (Matrix.of fun (o : ((Y × X) × Mk) × Y) (x : X) => ∑ b, H o.1.2 o.1.1.2 b * star (f₁ (x, o.2) (o.1.1.1, b))) := by
    have h := RealisableC.comp T2 (RealisableC.prod (RealisableC.comp (RealisableC.prod (realisableC_id Vr) hS)
      (realisableC_assocL Vr V K)) (realisableC_id Vr.dual))
    convert h using 1
    ext ⟨⟨⟨y', a⟩, k⟩, yh⟩ x
    simp only [Matrix.mul_apply, Matrix.kronecker_apply, Matrix.of_apply, Matrix.one_apply, perm,
      Matrix.submatrix_apply, stinespring, Fintype.sum_prod_type, Equiv.prodAssoc_apply]
    simp [ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq']
  have T4 : RealisableC V (prodC (prodC (prodC V Vr) K) Vr.dual)
      (Matrix.of fun (o : ((X × Y) × Mk) × Y) (x : X) =>
        ∑ y', ∑ a, ∑ b, f₂ o.1.1 (y', a) * H o.1.2 a b * star (f₁ (x, o.2) (y', b))) := by
    have h := RealisableC.comp T3 (RealisableC.prod (RealisableC.prod h₂ (realisableC_id K)) (realisableC_id Vr.dual))
    convert h using 1
    ext ⟨⟨⟨x', y⟩, k⟩, yh⟩ x
    simp only [Matrix.mul_apply, Matrix.kronecker_apply, Matrix.of_apply, Matrix.one_apply, Fintype.sum_prod_type]
    simp [Finset.mul_sum, mul_assoc]
  have T5 := RealisableC.comp (RealisableC.comp T4 (realisableC_assocR (prodC V Vr) K Vr.dual))
    (realisableC_assocR V Vr (prodC K Vr.dual))
  convert T5 using 1
  ext ⟨x', y, k, yh⟩ x
  simp only [stinespring, Matrix.of_apply, Matrix.sum_apply, Matrix.mul_apply, perm, Matrix.submatrix_apply,
    Fintype.sum_prod_type, Matrix.one_apply, Equiv.prodAssoc_symm_apply, id, conjTranspose_apply, passageBlock]
  simp only [Prod.mk.injEq, ite_and, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul]
  simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero]
  simp only [Finset.sum_mul]
  refine Finset.sum_congr rfl fun y' _ => ?_
  rw [Finset.sum_comm]

end Passage

section Choi

/-- **The conjugated Choi matrix of a map with a charged realisable Stinespring isometry is realisable** on
`V^∨ ⊗ V`: the isometry with its input turned by the cup, times its adjoint. -/
theorem choi_conj_realisableC {side : Bool} {colour : Fin q ↪ Fin q ⊕ Fin q}
    (c : CheckerboardEncoderControl D.residuePalette side colour emb) {ι L : Type} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] [Fintype L] [DecidableEq L] (V : ChargedWire D ι) (K : ChargedWire D L) (H : L → Matrix ι ι ℂ)
    (hS : RealisableC V (prodC V K) (stinespring H)) :
    RealisableC (prodC V.dual V) (prodC V.dual V) ((StepsChannelBridge.choi H).map star) := by
  have cup0 := V.dual.cupS_holds
  have cup : (coordinateCupColumn : Matrix (ι × ι) Unit ℂ) ∈ D.residuePalette.currentCodeMapBank Fin.elim0
      (prodC V.dual V).word Fin.elim0 (prodC V.dual V).cur emptyPacketChart (prodC V.dual V).chart := by
    have h := D.residuePalette.currentCodeMapBank_series (by
        rw [V.dual.matrices.iso]
        ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]) cup0
      (RealisableC.prod (realisableC_id V.dual) (realisableC_dualDual V))
    rw [one_kronecker_one, Matrix.one_mul] at h
    exact h
  have P1 := D.residuePalette.currentCodeMapBank_parallel cup K.unit
  have P2 := D.residuePalette.currentCodeMapBank_assocOutputRight P1
  have Sa := D.residuePalette.currentCodeMapBank_adjoint c.mirror c.edge c.left c.right c.conjugate c.compatible hS
  have Q := D.residuePalette.currentCodeMapBank_parallel V.dual.unit Sa
  have T := D.residuePalette.currentCodeMapBank_series
    (by rw [orderedProductChart_isometry _ _ V.dual.iso (orderedProductChart_isometry _ _ V.iso K.iso)]
        ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]) P2 Q
  have Ta := D.residuePalette.currentCodeMapBank_adjoint c.mirror c.edge c.left c.right c.conjugate c.compatible T
  have TT := D.residuePalette.currentCodeMapBank_series
    (by rw [orderedProductChart_isometry _ _ StepsDisplacementFrame.emptyChart_iso K.iso]
        ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]) Ta T
  unfold RealisableC
  convert TT using 1
  · rfl
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp only [Matrix.mul_apply, Matrix.kronecker_apply, Matrix.submatrix_apply, Matrix.one_apply,
    conjTranspose_apply, coordinateCupColumn, Matrix.of_apply, Fintype.sum_prod_type, stinespring,
    Matrix.map_apply, StepsChannelBridge.choi, Equiv.prodAssoc_symm_apply, id]
  simp only [mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Fintype.sum_unique, star_sum, star_mul', star_star]

end Choi

end SymPlGH.Paper.StepsChargedChannel
