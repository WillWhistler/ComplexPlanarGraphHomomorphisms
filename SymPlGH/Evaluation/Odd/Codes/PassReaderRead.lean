module

public import SymPlGH.Evaluation.Odd.Record.PinMovedPass
public import SymPlGH.Even.Record.ActionReaderCoaction
public import SymPlGH.Evaluation.Odd.Codes.ConjAct

/-!
# Reader naturality of the pin reading of a pinned map (Lemmas 15.17 and 13.19)

Lemma 15.17 (the centre acts on the head letter through its opened word), Section 15 (old naturality),
Lemma 13.19 (maps of carriers natural for the codes; the counit of a carrier with row sums).

A matrix `N` from `Z ⊗ Y` to `Y` natural for one code passing `Z` and then `Y` on its source and `Y` on its target
gives a reader `x ↦ N(·, (x, ·))` natural for the passage through `Y` with line the passage through `Z`
(`passReaderNatural_of_onePassHom`). For a pin-diagonal map `M` from the pinned word `A · (V Y)` to `A · Y` natural for
a code whose passage through the pins has the carrier row sums, the pin reading `(p, v) ↦ M((p, ·), (p, (v, ·)))` is
a reader natural for the passage through `Y`, its line the passage through the pins and then `V`
(`pinRead_passReaderNatural`): the pin of the target is forgotten by the counit. Reader naturality is kept by scalars
(`PassReaderNatural.smul`), by reading the line on new coordinates (`PassReaderNatural.reindex_line`), and, for a
letter whose blocks are those of another letter conjugated by a unitary `W`, by the conjugate action `w ↦ Wᴴ A_w W`
(`PassReaderNatural.conjAct`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record
open scoped Kronecker

variable {A V Y Z Z' U : Type} [Fintype A] [DecidableEq A] [Fintype V] [DecidableEq V] [Fintype Y] [DecidableEq Y]
  [Fintype Z] [DecidableEq Z] [Fintype Z'] [DecidableEq Z'] [Fintype U] [DecidableEq U]

/-- **A map natural for a code passing the line and the letter is a natural reader** (Lemma 13.19): from
`C (1 ⊗ N) = N (Lz ∘ C)` blockwise, the slices `x ↦ N(·, (x, ·))` are natural for `C` with line `Lz`. -/
theorem passReaderNatural_of_onePassHom {C : Matrix (Y × U) (U × Y) ℂ} {Lz : Matrix (Z × U) (U × Z) ℂ}
    {N : Matrix Y (Z × Y) ℂ} (h : OnePassHom (successiveCarrierPassage Lz C) C N) :
    PassReaderNatural C Lz (fun x => Matrix.of fun y' y => N y' (x, y)) := by
  intro a c x
  ext y' y
  have e := congrFun (congrFun (h a c) y') (x, y)
  rw [passageBlock_successiveCarrierPassage] at e
  change (passageBlock C a c * N) y' (x, y) = _
  rw [e]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.kroneckerMap_apply,
    Matrix.of_apply, Fintype.sum_prod_type, Finset.mul_sum]
  conv_lhs => enter [2, x₁]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun y'' _ => ?_
  ring

/-- The counit of the pins after a pin-diagonal map, with the source regrouped, reads at the diagonal pin. -/
theorem counitRead_apply (M : Matrix (A × Y) (A × (V × Y)) ℂ) (hd : ∀ p p' y z, p ≠ p' → M (p, y) (p', z) = 0)
    (y' : Y) (p : A) (v : V) (y : Y) :
    (CodeFamily.Carrier.leftUnitorMat Y * ((CodeFamily.Carrier.onesRow A ⊗ₖ (1 : Matrix Y Y ℂ)) *
      (M * (CodeFamily.Carrier.assocMat A V Y)ᴴ))) y' ((p, v), y) = M (p, y') (p, (v, y)) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single ((), y')]
  · rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [CodeFamily.Carrier.leftUnitorMat, of_apply, ite_true, one_mul, kroneckerMap_apply,
      CodeFamily.Carrier.onesRow, Matrix.one_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ]
    simp only [mul_assocMat_adj_apply]
    rw [Finset.sum_eq_single p]
    · intro s _ hs
      exact hd s p y' (v, y) hs
    · intro hn; exact absurd (Finset.mem_univ p) hn
  · rintro ⟨⟨⟩, b⟩ _ hb
    have : b ≠ y' := fun e => hb (by rw [e])
    simp [CodeFamily.Carrier.leftUnitorMat, this]
  · intro hn; exact absurd (Finset.mem_univ _) hn

/-- **The pin reading of a pin-diagonal map natural for a code is a natural reader**
(Lemmas 15.17 and 13.19): for `M` from `A · (V Y)` to `A · Y`, natural for a code passing the pins
and the words, zero off the diagonal of
the pins, and the passage of the code through the pins with the carrier row sums, the reading
`(p, v) ↦ M((p, ·), (p, (v, ·)))` is natural for the passage through `Y` with line the passage through the pins and
then `V`. -/
theorem pinRead_passReaderNatural {Pn : Matrix (A × U) (U × A) ℂ} {Ck : Matrix (V × U) (U × V) ℂ}
    {C : Matrix (Y × U) (U × Y) ℂ} {M : Matrix (A × Y) (A × (V × Y)) ℂ}
    (hM : OnePassHom (successiveCarrierPassage Pn (successiveCarrierPassage Ck C)) (successiveCarrierPassage Pn C) M)
    (hU : CarrierRowUnit Pn) (hd : ∀ p p' y z, p ≠ p' → M (p, y) (p', z) = 0) :
    PassReaderNatural C (successiveCarrierPassage Pn Ck)
      (fun x => Matrix.of fun y' y => M (x.1, y') (x.1, (x.2, y))) := by
  have hN := (((OnePassHom.assoc_adj Pn Ck C).comp hM).comp ((OnePassHom.counit hU).kron (OnePassHom.id C))).comp
    (OnePassHom.unitor C)
  have h := passReaderNatural_of_onePassHom hN
  have e : (fun x : A × V => Matrix.of fun y' y =>
      (CodeFamily.Carrier.leftUnitorMat Y * ((CodeFamily.Carrier.onesRow A ⊗ₖ (1 : Matrix Y Y ℂ)) *
        (M * (CodeFamily.Carrier.assocMat A V Y)ᴴ))) y' (x, y)) =
      fun x => Matrix.of fun y' y => M (x.1, y') (x.1, (x.2, y)) := by
    funext x
    ext y' y
    exact counitRead_apply M hd y' x.1 x.2 y
  rw [e] at h
  exact h

/-- **Reader naturality is kept by a scalar.** -/
theorem PassReaderNatural.smul {pass : Matrix (Y × U) (U × Y) ℂ} {line : Matrix (Z × U) (U × Z) ℂ}
    {ρ : Z → Matrix Y Y ℂ} (h : PassReaderNatural pass line ρ) (k : ℂ) :
    PassReaderNatural pass line (fun x => k • ρ x) := by
  intro a c x
  rw [Matrix.mul_smul, h a c x, Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun x' _ => ?_
  rw [Matrix.smul_mul, smul_comm]

/-- **Reader naturality on new coordinates of the line.** -/
theorem PassReaderNatural.reindex_line {pass : Matrix (Y × U) (U × Y) ℂ} {line : Matrix (Z × U) (U × Z) ℂ}
    {ρ : Z → Matrix Y Y ℂ} (h : PassReaderNatural pass line ρ) (e : Z' ≃ Z) :
    PassReaderNatural pass (reindexCarrierPassage e line) (fun x => ρ (e x)) := by
  intro a c x
  rw [h a c (e x)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Equiv.sum_comp e]
  rfl

/-- **Reader naturality on new coordinates of the letter.** -/
theorem PassReaderNatural.reindex_letter {Y' : Type} [Fintype Y'] [DecidableEq Y'] {pass : Matrix (Y × U) (U × Y) ℂ}
    {line : Matrix (Z × U) (U × Z) ℂ} {ρ : Z → Matrix Y Y ℂ} (h : PassReaderNatural pass line ρ) (e : Y' ≃ Y) :
    PassReaderNatural (reindexCarrierPassage e pass) line (fun x => (ρ x).submatrix e e) := by
  intro a c x
  rw [passageBlock_reindexCarrier, Matrix.submatrix_mul_equiv, h a c x]
  ext y' y
  simp only [Matrix.submatrix_apply, Matrix.sum_apply, Matrix.smul_apply, passageBlock_reindexCarrier]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun x' _ => ?_
  rw [Matrix.submatrix_mul_equiv]
  rfl

/-- **Reader naturality depends on the passage only through its blocks.** -/
theorem PassReaderNatural.congr_pass {pass pass' : Matrix (Y × U) (U × Y) ℂ} {line : Matrix (Z × U) (U × Z) ℂ}
    {ρ : Z → Matrix Y Y ℂ} (h : PassReaderNatural pass line ρ)
    (hp : ∀ a c, passageBlock pass' a c = passageBlock pass a c) :
    PassReaderNatural pass' line ρ := by
  intro a c x
  rw [hp a c, h a c x]
  simp only [hp]

/-- **The conjugate action is natural for the conjugate letter**: when the blocks of the passage
`P'` are those of `P` conjugated by a coisometry `W`, `Wᴴ (·) W`, the conjugate action `w ↦ Wᴴ A_w W` of an action
natural for `P` is natural for `P'`, with the same line. -/
theorem PassReaderNatural.conjAct {P P' : Matrix (Y × U) (U × Y) ℂ} {line : Matrix (Z × U) (U × Z) ℂ}
    {ρ : Z → Matrix Y Y ℂ} (h : PassReaderNatural P line ρ) {W : Matrix Y Y ℂ} (hW : W * Wᴴ = 1)
    (hP : ∀ a c, passageBlock P' a c = Wᴴ * passageBlock P a c * W) :
    PassReaderNatural P' line (Codes.conjAct W ρ) := by
  intro a c x
  have hc : passageBlock P' a c * Codes.conjAct W ρ x = Wᴴ * (passageBlock P a c * ρ x) * W := by
    rw [hP a c]
    unfold Codes.conjAct
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc W Wᴴ, hW, Matrix.one_mul]
  rw [hc, h a c x, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun x' _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, hP a b]
  unfold Codes.conjAct
  congr 1
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc W Wᴴ, hW, Matrix.one_mul]

end SymPlGH.Evaluation.Odd.Codes
