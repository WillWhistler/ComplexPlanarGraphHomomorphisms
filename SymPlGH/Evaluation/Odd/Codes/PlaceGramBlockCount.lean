module

public import SymPlGH.Evaluation.Odd.Codes.PlaceGramColumns

/-!
# The Gram scalar from the closure and a block count (Lemma 15.17)

Lemma 15.17 (a special code is `⊕_a M_(n_a)`),
Lemma 15.17.

For columns `g` closing the head traces (`Σ_x g_(h x) tr(A_xᴴ F) = k tr(R_hᴴ F)`, `A_x = Σ_h g_(h x) R_h`), the
synthesis is `Σ_x tr(A_xᴴ F) A_x = k c F` (`closure_synthesis`). For a count family `B_a` (orthogonal projections under
`F` summing to `F`, the actions of the block points of the centre corner) on which the synthesis acts by scalars,
`B_a (Σ_x tr(A_xᴴ F) A_x) = s_a B_a`, with `tr B_a = conj(s_a) ε_a` (the trace of the action is proportional to the
counit on each block), the block count `(Σ_(a live) ε_a) k b = tr F` gives the Gram `b P` (`gram_of_blockCount`). A
scalar Gram `b P` with a nonzero head gives a `OneColumnWitness` (`witness_of_gram`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix
open scoped ComplexOrder

variable {H Y : Type} [Fintype H] [DecidableEq H] [Fintype Y] [DecidableEq Y] {X : Type} [Fintype X]

/-- **The synthesis of the head by closing columns** (Lemma 15.17). -/
theorem closure_synthesis (R : H → Matrix Y Y ℂ) (e : H → ℂ) (F : Matrix Y Y ℂ) {c k : ℂ}
    (hg : famGram R = c • kerProj (famGramCols R)) (hf : F = ∑ h, e h • R h) (g : Matrix H X ℂ)
    (hcl : ∀ h, ∑ x, g h x * ((colAct R g x)ᴴ * F).trace = k * ((R h)ᴴ * F).trace) :
    ∑ x, ((colAct R g x)ᴴ * F).trace • colAct R g x = (k * c) • F := by
  have hs := synthesize_head R e F hg hf
  calc ∑ x, ((colAct R g x)ᴴ * F).trace • colAct R g x
      = ∑ h, (∑ x, g h x * ((colAct R g x)ᴴ * F).trace) • R h := by
        simp only [colAct, Finset.smul_sum, smul_smul, Finset.sum_smul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun x _ => by rw [mul_comm]
    _ = k • ∑ h, ((R h)ᴴ * F).trace • R h := by
        rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun h _ => by rw [hcl h, smul_smul]
    _ = (k * c) • F := by rw [hs, smul_smul]

/-- **The Gram from the closure and a block count** (Lemma 15.17), with the block counits. -/
theorem gram_of_blockCount (R : H → Matrix Y Y ℂ) (e : H → ℂ) (F : Matrix Y Y ℂ) {c k b : ℂ}
    (hg : famGram R = c • kerProj (famGramCols R)) (hf : F = ∑ h, e h • R h) (g : Matrix H X ℂ)
    (hcl : ∀ h, ∑ x, g h x * ((colAct R g x)ᴴ * F).trace = k * ((R h)ᴴ * F).trace)
    (hkr : star k = k) (hbr : star b = b)
    {Bk : Type} [Fintype Bk] [DecidableEq Bk] (B : Bk → Matrix Y Y ℂ) (s ε : Bk → ℂ)
    (hBF : ∀ a, B a * F = B a)
    (hblock : ∀ a, B a * ∑ x, ((colAct R g x)ᴴ * F).trace • colAct R g x = s a • B a)
    (htrB : ∀ a, (B a).trace = star (s a) * ε a) (hsum : ∑ a, B a = F)
    (hcount : (∑ a ∈ Finset.univ.filter (fun a => B a ≠ 0), ε a) * (k * b) = F.trace) (hT : F.trace ≠ 0) :
    famGram R = b • kerProj (famGramCols R) := by
  have hsyn := closure_synthesis R e F hg hf g hcl
  have hs : ∀ a, B a ≠ 0 → s a = k * c := by
    intro a ha
    have h1 := hblock a
    rw [hsyn, Matrix.mul_smul, hBF a] at h1
    have h0 : (s a - k * c) • B a = 0 := by rw [sub_smul, ← h1, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right ha)
  have htF : F.trace = (∑ a ∈ Finset.univ.filter (fun a => B a ≠ 0), ε a) * (k * star c) := by
    rw [(congrArg Matrix.trace hsum).symm, Matrix.trace_sum,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a => B a ≠ 0)]
    have h0 : ∑ a ∈ Finset.univ.filter (fun a => ¬ B a ≠ 0), (B a).trace = 0 :=
      Finset.sum_eq_zero fun a ha => by
        rw [Finset.mem_filter, not_not] at ha; rw [ha.2, Matrix.trace_zero]
    rw [h0, add_zero, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [htrB a, hs a (Finset.mem_filter.mp ha).2, star_mul', hkr]
    ring
  set N := ∑ a ∈ Finset.univ.filter (fun a => B a ≠ 0), ε a with hN
  have hNk : N * k ≠ 0 := by
    intro h0; apply hT; rw [← hcount, ← mul_assoc, h0, zero_mul]
  have hcb : star c = b := by
    apply mul_left_cancel₀ hNk
    calc N * k * star c = F.trace := by rw [htF]; ring
      _ = N * k * b := by rw [← hcount]; ring
  have hc : c = b := by rw [← star_star c, hcb, hbr]
  rw [hg, hc]

omit [Fintype Y] in
/-- Projecting the coefficients off the kernel of the Gram columns leaves the combination
    unchanged. -/
theorem sum_kerProj_colAct (R : H → Matrix Y Y ℂ) [Fintype Y] (e : H → ℂ) :
    ∑ h, (kerProj (famGramCols R) *ᵥ e) h • R h = ∑ h, e h • R h := by
  have hp : ∀ h, ∑ g, kerProj (famGramCols R) g h • R g = R h := by
    apply sum_kerProj_smul
    intro v hv
    ext i j
    rw [← famGramCols_mulVec, hv]
    rfl
  simp only [Matrix.mulVec, dotProduct, Finset.sum_smul, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [← hp h, Finset.smul_sum]
  exact Finset.sum_congr rfl fun g _ => by rw [smul_smul, mul_comm]

/-- **A scalar Gram with a nonzero head gives a one-column witness** (the single column `P e`). -/
theorem witness_of_gram (R : H → Matrix Y Y ℂ) (e : H → ℂ) (F : Matrix Y Y ℂ) {b : ℂ}
    (hg : famGram R = b • kerProj (famGramCols R)) (hf : F = ∑ h, e h • R h) (hF : F ≠ 0) :
    Nonempty (OneColumnWitness R F b) := by
  have hcol : ∑ h, (kerProj (famGramCols R) *ᵥ e) h • R h = F := by rw [sum_kerProj_colAct, hf]
  have hn : (Fᴴ * F).trace ≠ 0 := by
    intro h0
    apply hF
    have := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp h0
    exact this
  refine ⟨{
    I := Unit
    f := fun h _ => (kerProj (famGramCols R) *ᵥ e) h
    v := fun _ => b
    j := ()
    k := 1
    U := Fᴴ
    hk := one_ne_zero
    hn := hn
    hspan := ?_
    hiso := ?_
    hw := by simp }⟩
  · intro h
    simp only [Finset.univ_unique, Finset.sum_singleton, one_mul]
    have e1 : ((R h)ᴴ * F).trace = ∑ g, e g * famGram R h g := by
      rw [hf, Matrix.mul_sum, Matrix.trace_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
      rfl
    rw [e1, hg]
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun g _ => ?_
    ring
  · intro i
    have e2 := trace_mul_colAct R (fun h (_ : Unit) => (kerProj (famGramCols R) *ᵥ e) h) Fᴴ i
    have e3 : colAct R (fun h (_ : Unit) => (kerProj (famGramCols R) *ᵥ e) h) i = F := hcol
    rw [e3] at e2
    rw [← e2]
    simp

end SymPlGH.Evaluation.Odd.Codes
