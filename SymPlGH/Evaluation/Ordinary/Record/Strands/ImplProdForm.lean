module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.MatrixUnitImplementers
public import SymPlGH.Evaluation.Ordinary.Record.Strands.ImplKeyedProd

/-!
# The product form of a block through two implementers

See Lemmas 17.20 and 17.27. `E_ij ⊗ u ↦ W E_ji V^* ⊗ T u`.

Two families acting on two independent slots of the rows compose entrywise as a double sum over the moved indices
(`IdxShift.act_act_apply`). A matrix `G` whose rows are live in both slots is recovered from its reduction
`K := SCo.act (Vi ∘ eΦ⁻¹) * (SRo.act (Wi ∘ eΨ⁻¹) * G)` by the implementers (`IdxShift.act_inv_apply`,
`act_reduce_apply`). When the nonzero
entries of `K` match the two row slots with two slots of the columns, the double sum has one term, and at a block pair
fixed on the coordinates the entry of `G` is the product of an entry of `W`, an entry of `V` and an entry of `K`
(`implProd_of_reduce`): the hypothesis `hG` of `keyed_of_implProd`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open Matrix
open scoped BigOperators

variable {O I Blk : Type} {B : ℕ} [Fintype O] [Fintype I] [DecidableEq O] [DecidableEq I] [Fintype Blk]
  [DecidableEq Blk]

omit [Fintype I] [DecidableEq I] in
/-- **A family and a right inverse acting on one slot** give back the matrix at a live coordinate. -/
theorem IdxShift.act_inv_apply (S : IdxShift O Blk B) (A A' : Blk → Matrix (Fin B) (Fin B) ℂ)
    (hA : ∀ j, A j * A' j = 1) (H : Matrix O I ℂ) (o : O) (x : I) (hl : S.live o = true) :
    (S.act A * (S.act A' * H)) o x = H o x := by
  rw [IdxShift.act_mul_apply, ite_eq_left hl]
  have h1 : ∀ s, (S.act A' * H) (S.set o s) x = ∑ v, A' (S.blk o) s v * H (S.set o v) x := fun s => by
    rw [IdxShift.act_mul_apply, ite_eq_left ((S.live_set o s).trans hl), S.blk_set, S.idx_set _ _ hl]
    simp only [S.set_set]
  simp only [h1, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [← mul_assoc, ← Finset.sum_mul]
  have h2 : ∀ v, (∑ s, A (S.blk o) (S.idx o) s * A' (S.blk o) s v) = if S.idx o = v then 1 else 0 := fun v => by
    have := congrFun (congrFun (hA (S.blk o)) (S.idx o)) v
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    exact this
  simp only [h2, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [S.set_idx]

omit [Fintype I] [DecidableEq I] in
/-- **A matrix is recovered from its reduction by two implementers** (Lemma 17.20): at a coordinate live in both
row slots, the entry of `G` is the double sum of the implementers against the reduction. -/
theorem act_reduce_apply (SRo SCo : IdxShift O Blk B) (hInd : IdxShift.Indep SRo SCo) (JΨ JΦ : UnitImpl Blk B)
    (G : Matrix O I ℂ) (o : O) (x : I) (hR : SRo.live o = true) (hC : SCo.live o = true) :
    G o x = ∑ s, ∑ t, JΨ.W (JΨ.blk.symm (SRo.blk o)) (SRo.idx o) s * JΦ.W (JΦ.blk.symm (SCo.blk o)) (SCo.idx o) t *
      (SCo.act (fun j => JΦ.Wi (JΦ.blk.symm j)) * (SRo.act (fun j => JΨ.Wi (JΨ.blk.symm j)) * G))
        (SCo.set (SRo.set o s) t) x := by
  rw [← IdxShift.act_inv_apply SRo (fun j => JΨ.W (JΨ.blk.symm j)) (fun j => JΨ.Wi (JΨ.blk.symm j))
    (fun j => JΨ.mul_inv _) G o x hR, IdxShift.act_mul_apply, ite_eq_left hR]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hCs : SCo.live (SRo.set o s) = true := (hInd.live_set' o s).trans hC
  rw [← IdxShift.act_inv_apply SCo (fun j => JΦ.W (JΦ.blk.symm j)) (fun j => JΦ.Wi (JΦ.blk.symm j))
    (fun j => JΦ.mul_inv _) (SRo.act (fun j => JΨ.Wi (JΨ.blk.symm j)) * G) (SRo.set o s) x hCs,
    IdxShift.act_mul_apply, ite_eq_left hCs, hInd.blk_set', hInd.idx_set', Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => by ring

omit [Fintype I] [DecidableEq I] in
/-- **The product form of a block through two implementers** (Lemma 17.27): at a
coordinate in `OkO`, live in both row slots and at the blocks `βR`, `βC`, when the nonzero entries of the reduction
match the row slots of the output with the slots `SRi`, `SCi` of the input (`hKm`), the entry of `G` is the entry of
`W` at the two row indices times the entry of `V` at the two column indices times the reduction at the moved
coordinate. -/
theorem implProd_of_reduce (SRo SCo : IdxShift O Blk B) (SRi SCi : IdxShift I Blk B) (hInd : IdxShift.Indep SRo SCo)
    (JΨ JΦ : UnitImpl Blk B) (G : Matrix O I ℂ) (OkO : O → Prop)
    (hlive : ∀ o, OkO o → SRo.live o = true ∧ SCo.live o = true) (βR βC : Blk)
    (hβ : ∀ o, OkO o → SRo.blk o = βR ∧ SCo.blk o = βC)
    (hKm : ∀ o x,
      (SCo.act (fun j => JΦ.Wi (JΦ.blk.symm j)) * (SRo.act (fun j => JΨ.Wi (JΨ.blk.symm j)) * G)) o x ≠ 0 →
      SRo.idx o = SRi.idx x ∧ SCo.idx o = SCi.idx x)
    (o : O) (x : I) (ho : OkO o) :
    G o x = JΨ.W (JΨ.blk.symm βR) (SRo.idx o) (SRi.idx x) * JΦ.W (JΦ.blk.symm βC) (SCo.idx o) (SCi.idx x) *
      (SCo.act (fun j => JΦ.Wi (JΦ.blk.symm j)) * (SRo.act (fun j => JΨ.Wi (JΨ.blk.symm j)) * G))
        (implDown SRo SCo SRi SCi o x) x := by
  obtain ⟨hR, hC⟩ := hlive o ho
  obtain ⟨hbR, hbC⟩ := hβ o ho
  rw [act_reduce_apply SRo SCo hInd JΨ JΦ G o x hR hC, hbR, hbC]
  set K := SCo.act (fun j => JΦ.Wi (JΦ.blk.symm j)) * (SRo.act (fun j => JΨ.Wi (JΨ.blk.symm j)) * G)
  have hidxR : ∀ s t, SRo.idx (SCo.set (SRo.set o s) t) = s := fun s t => by
    rw [hInd.idx_set]; exact SRo.idx_set _ _ hR
  have hidxC : ∀ s t, SCo.idx (SCo.set (SRo.set o s) t) = t := fun s t =>
    SCo.idx_set _ _ ((hInd.live_set' o s).trans hC)
  rw [Finset.sum_eq_single (SRi.idx x) (fun s _ hs => Finset.sum_eq_zero fun t _ => by
      have h0 : K (SCo.set (SRo.set o s) t) x = 0 := by
        by_contra hne
        exact hs ((hidxR s t).symm.trans (hKm _ x hne).1)
      rw [h0, mul_zero]) (by simp),
    Finset.sum_eq_single (SCi.idx x) (fun t _ ht => by
      have h0 : K (SCo.set (SRo.set o (SRi.idx x)) t) x = 0 := by
        by_contra hne
        exact ht ((hidxC _ t).symm.trans (hKm _ x hne).2)
      rw [h0, mul_zero]) (by simp)]
  congr 2
  unfold implDown
  exact (hInd.comm o (SRi.idx x) (SCi.idx x)).symm

end SymPlGH.Evaluation.Ordinary.TypedRecord
