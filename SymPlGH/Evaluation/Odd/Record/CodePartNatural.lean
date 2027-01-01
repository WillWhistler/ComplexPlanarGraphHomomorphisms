module

public import SymPlGH.Evaluation.Odd.Record.Copy.CopyCutCodeSplit
public import SymPlGH.Core.SuccessivePassageInterchange

/-!
# The code part of the cut is natural for the later pairs (Lemmas 15.17 and 13.19)

Lemma 15.17 (the merges made one pair at a time; the later pairs cross the first code),
Lemma 13.19 (an opened map is a morphism when it is natural for the passages of the codes).

* `codePart_entry_box`: an entry of the code part, the later pairs passing back through the lift and the word of the
  code around the relative passage of the code (`box`);
* `codePart_blockAdj_apply`, `codePart_mulBlockAdj_apply`: blocks of the passages back of the pairs, applied;
* `codePart_natural_apply`: **if the relative passage of the code is natural for the passages back of the pairs, the
  passage back of the pairs through the pair after the code part is the relative passage after the pairs pass back
  through the code**, the passage through the lift cancelling.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.CopyPartition SymPlGH.OrderedCoordinateMatrix
open scoped Kronecker

variable {X P Zr ZT Wt Wr Ht : Type} [Fintype X] [DecidableEq X] [Fintype P] [DecidableEq P] [Fintype Zr]
  [DecidableEq Zr] [Fintype ZT] [DecidableEq ZT] [Fintype Wt] [DecidableEq Wt] [Fintype Wr] [DecidableEq Wr]
  [Fintype Ht] [DecidableEq Ht]

/-- Four finite sums, the last two first. -/
theorem codePart_sum4 {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] (F : A → B → C → D → ℂ) :
    ∑ a : A, ∑ b : B, ∑ c : C, ∑ d : D, F a b c d = ∑ c : C, ∑ d : D, ∑ a : A, ∑ b : B, F a b c d := by
  have e1 : ∑ a : A, ∑ b : B, ∑ c : C, ∑ d : D, F a b c d = ∑ q : A × B × C × D, F q.1 q.2.1 q.2.2.1 q.2.2.2 := by
    simp only [Fintype.sum_prod_type]
  have e2 : ∑ c : C, ∑ d : D, ∑ a : A, ∑ b : B, F a b c d = ∑ q : C × D × A × B, F q.2.2.1 q.2.2.2 q.1 q.2.1 := by
    simp only [Fintype.sum_prod_type]
  rw [e1, e2]
  exact Fintype.sum_equiv
    { toFun := fun q => (q.2.2.1, q.2.2.2, q.1, q.2.1)
      invFun := fun q => (q.2.2.1, q.2.2.2, q.1, q.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ (fun _ => rfl)

/-- Five finite sums, the last three first. -/
theorem codePart_sum5 {A B C D E : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E]
    (F : A → B → C → D → E → ℂ) :
    ∑ a : A, ∑ b : B, ∑ c : C, ∑ d : D, ∑ e : E, F a b c d e =
      ∑ c : C, ∑ d : D, ∑ e : E, ∑ a : A, ∑ b : B, F a b c d e := by
  have e1 : ∑ a : A, ∑ b : B, ∑ c : C, ∑ d : D, ∑ e : E, F a b c d e =
      ∑ q : A × B × C × D × E, F q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 := by
    simp only [Fintype.sum_prod_type]
  have e2 : ∑ c : C, ∑ d : D, ∑ e : E, ∑ a : A, ∑ b : B, F a b c d e =
      ∑ q : C × D × E × A × B, F q.2.2.2.1 q.2.2.2.2 q.1 q.2.1 q.2.2.1 := by
    simp only [Fintype.sum_prod_type]
  rw [e1, e2]
  exact Fintype.sum_equiv
    { toFun := fun q => (q.2.2.1, q.2.2.2.1, q.2.2.2.2, q.1, q.2.1)
      invFun := fun q => (q.2.2.2.1, q.2.2.2.2, q.1, q.2.1, q.2.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ (fun _ => rfl)

/-- An entry of the code part of the cut. -/
theorem codePart_entry_box (c : P × Zr ≃ ZT) (pn : Matrix (X × Zr) (Zr × X) ℂ)
    (sw : Matrix (Wt × Zr) (Zr × Wt) ℂ) (Oh : Matrix ((P × X) × Wt) ((P × Wt) × X) ℂ) (Λ : Matrix (P × Wt) Ht ℂ)
    (f : ZT) (xx : X) (w : Wt) (wr : Wr) (h : Ht) (g : Zr) (y₁ : X) (y₂ : Wr) :
    (relCodeSplitRHS (Wr := Wr) c pn sw Oh *
        ((1 : Matrix (P × Wt) (P × Wt) ℂ) ⊗ₖ
          (pn ⊗ₖ (1 : Matrix Wr Wr ℂ)).submatrix (Equiv.prodAssoc X Zr Wr).symm id) *
        (Λ ⊗ₖ (1 : Matrix ((Zr × X) × Wr) ((Zr × X) × Wr) ℂ))) ((f, xx), (w, wr)) (h, (g, y₁), y₂) =
      (if wr = y₂ then 1 else 0) * ∑ x₁ : X, ∑ z₁ : Zr, (∑ x₂ : X, ∑ w₂ : Wt, ∑ z₂ : Zr,
        star (pn (x₂, z₂) ((c.symm f).2, xx)) * star (sw (w₂, z₁) (z₂, w)) *
          (Oh * (Λ ⊗ₖ (1 : Matrix X X ℂ))) (((c.symm f).1, x₂), w₂) (h, x₁)) * pn (x₁, z₁) (g, y₁) := by
  rw [Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_apply]
  simp only [Fintype.sum_prod_type, relCodeSplitRHS, Matrix.of_apply, kroneckerMap_apply, submatrix_apply,
    Equiv.prodAssoc_symm_apply, id, Matrix.mul_apply, Matrix.one_apply]
  have hv : ∀ (A B C : ℂ), ∑ v : Wr, ((if wr = v then 1 else 0) * A) * (B * (C * if v = y₂ then 1 else 0)) =
      (if wr = y₂ then 1 else 0) * (A * (B * C)) := by
    intro A B C
    rw [Finset.sum_eq_single wr (fun v _ hv => by simp [Ne.symm hv]) (by simp)]
    simp only [ite_true]
    split_ifs <;> ring
  have hx : ∀ (F : X → ℂ) (B : ℂ) (x : X), ∑ x₆ : X, F x₆ * (B * if x₆ = x then 1 else 0) = F x * B := by
    intro F B x
    rw [Finset.sum_eq_single x (fun v _ hv => by simp [hv]) (by simp)]
    simp
  simp only [hv, hx]
  rw [codePart_sum4]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun z₁ _ => ?_
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [codePart_sum5]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

/-- Four finite sums, the last first. -/
theorem codePart_sum4' {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] (F : A → B → C → D → ℂ) :
    ∑ a : A, ∑ b : B, ∑ c : C, ∑ d : D, F a b c d = ∑ d : D, ∑ a : A, ∑ b : B, ∑ c : C, F a b c d := by
  have e1 : ∑ a : A, ∑ b : B, ∑ c : C, ∑ d : D, F a b c d = ∑ q : A × B × C × D, F q.1 q.2.1 q.2.2.1 q.2.2.2 := by
    simp only [Fintype.sum_prod_type]
  have e2 : ∑ d : D, ∑ a : A, ∑ b : B, ∑ c : C, F a b c d = ∑ q : D × A × B × C, F q.2.1 q.2.2.1 q.2.2.2 q.1 := by
    simp only [Fintype.sum_prod_type]
  rw [e1, e2]
  exact Fintype.sum_equiv
    { toFun := fun q => (q.2.2.2, q.1, q.2.1, q.2.2.1)
      invFun := fun q => (q.2.1, q.2.2.1, q.2.2.2, q.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ (fun _ => rfl)

/-- **A block of the passage back of the pairs through a pair, a strand and a word, applied to a matrix.** -/
theorem codePart_blockAdj_apply {K : Type} (T : Matrix (P × Zr) (Zr × P) ℂ) (pn : Matrix (X × Zr) (Zr × X) ℂ)
    (sw : Matrix (Wt × Zr) (Zr × Wt) ℂ) (B : Matrix ((P × X) × Wt) K ℂ) (G z₁ : Zr) (U : P) (xx : X) (w : Wt)
    (k : K) :
    ((passageBlock (successiveCarrierPassage (successiveCarrierPassage T pn) sw) z₁ G)ᴴ * B) ((U, xx), w) k =
      ∑ f₀ : P, ∑ F : Zr, star (T (f₀, F) (G, U)) * ∑ x₂ : X, ∑ w₂ : Wt, ∑ z₂ : Zr,
        star (pn (x₂, z₂) (F, xx)) * star (sw (w₂, z₁) (z₂, w)) * B ((f₀, x₂), w₂) k := by
  rw [Matrix.mul_apply]
  simp only [conjTranspose_apply, passageBlock, successiveCarrierPassage_apply, Fintype.sum_prod_type, star_sum,
    star_mul', Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun f₀ _ => ?_
  rw [codePart_sum4']
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => ?_
  ring

/-- **A matrix after a block of the passage back of the pairs through a code and a strand.** -/
theorem codePart_mulBlockAdj_apply {R : Type} (ζ : Matrix (Ht × Zr) (Zr × Ht) ℂ) (pn : Matrix (X × Zr) (Zr × X) ℂ)
    (B : Matrix R (Ht × X) ℂ) (z₁ G : Zr) (r : R) (h : Ht) (x₁ : X) :
    (B * (passageBlock (successiveCarrierPassage ζ pn) z₁ G)ᴴ) r (h, x₁) =
      ∑ h' : Ht, ∑ x' : X, B r (h', x') * ∑ h₀ : Zr, star (ζ (h, h₀) (G, h')) * star (pn (x₁, z₁) (h₀, x')) := by
  rw [Matrix.mul_apply]
  simp only [conjTranspose_apply, passageBlock, successiveCarrierPassage_apply, Fintype.sum_prod_type, star_sum,
    star_mul']

/-- **The code part is natural for the pairs** (Lemma 15.17): if the relative passage of the code (`box`) is natural
for the passages back of the pairs, from the code and the lift to the pair, the lift and the word of the code, then the
passage back of the pairs through the pair after the code part is the relative passage after the pairs pass back
through the code. -/
theorem codePart_natural_apply (c : P × Zr ≃ ZT) (pn : Matrix (X × Zr) (Zr × X) ℂ)
    (sw : Matrix (Wt × Zr) (Zr × Wt) ℂ) (Oh : Matrix ((P × X) × Wt) ((P × Wt) × X) ℂ) (Λ : Matrix (P × Wt) Ht ℂ)
    (T : Matrix (P × Zr) (Zr × P) ℂ) (ζ : Matrix (Ht × Zr) (Zr × Ht) ℂ) (hpn : pnᴴ * pn = 1)
    (hbox : ∀ a b : Zr, (passageBlock (successiveCarrierPassage (successiveCarrierPassage T pn) sw) a b)ᴴ *
        (Oh * (Λ ⊗ₖ (1 : Matrix X X ℂ))) =
      (Oh * (Λ ⊗ₖ (1 : Matrix X X ℂ))) * (passageBlock (successiveCarrierPassage ζ pn) a b)ᴴ)
    (G : Zr) (U : P) (r : X × (Wt × Wr)) (h : Ht) (g : Zr) (y : X × Wr) :
    ∑ f : ZT, star (T (c.symm f) (G, U)) *
        (relCodeSplitRHS (Wr := Wr) c pn sw Oh *
          ((1 : Matrix (P × Wt) (P × Wt) ℂ) ⊗ₖ
            (pn ⊗ₖ (1 : Matrix Wr Wr ℂ)).submatrix (Equiv.prodAssoc X Zr Wr).symm id) *
          (Λ ⊗ₖ (1 : Matrix ((Zr × X) × Wr) ((Zr × X) × Wr) ℂ))) ((f, r.1), r.2) (h, (g, y.1), y.2) =
      ∑ h' : Ht, (if r.2.2 = y.2 then (Oh * (Λ ⊗ₖ (1 : Matrix X X ℂ))) ((U, r.1), r.2.1) (h', y.1) else 0) *
        star (ζ (h, g) (G, h')) := by
  obtain ⟨xx, w, wr⟩ := r
  obtain ⟨y₁, y₂⟩ := y
  simp only [codePart_entry_box]
  rw [← c.sum_comp]
  simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]
  have e1 : ∀ (a : P → Zr → ℂ) (S : P → Zr → X → Zr → ℂ),
      ∑ f₀ : P, ∑ F : Zr, a f₀ F * ((if wr = y₂ then 1 else 0) * ∑ x₁ : X, ∑ z₁ : Zr, S f₀ F x₁ z₁ *
        pn (x₁, z₁) (g, y₁)) =
      (if wr = y₂ then 1 else 0) * ∑ x₁ : X, ∑ z₁ : Zr, (∑ f₀ : P, ∑ F : Zr, a f₀ F * S f₀ F x₁ z₁) *
        pn (x₁, z₁) (g, y₁) := by
    intro a S
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [codePart_sum4]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => ?_
    ring
  rw [e1]
  simp only [← codePart_blockAdj_apply, hbox, codePart_mulBlockAdj_apply]
  have hP : ∀ (h₀ : Zr) (x' : X), ∑ x₁ : X, ∑ z₁ : Zr, star (pn (x₁, z₁) (h₀, x')) * pn (x₁, z₁) (g, y₁) =
      if h₀ = g ∧ x' = y₁ then 1 else 0 := by
    intro h₀ x'
    have e := congrFun (congrFun hpn (h₀, x')) (g, y₁)
    rw [Matrix.mul_apply, Fintype.sum_prod_type] at e
    simp only [conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq] at e
    exact e
  have e2 : ∀ x₁ z₁, (∑ h' : Ht, ∑ x' : X, (Oh * (Λ ⊗ₖ (1 : Matrix X X ℂ))) ((U, xx), w) (h', x') *
      ∑ h₀ : Zr, star (ζ (h, h₀) (G, h')) * star (pn (x₁, z₁) (h₀, x'))) * pn (x₁, z₁) (g, y₁) =
      ∑ h' : Ht, ∑ x' : X, ∑ h₀ : Zr, (Oh * (Λ ⊗ₖ (1 : Matrix X X ℂ))) ((U, xx), w) (h', x') *
        star (ζ (h, h₀) (G, h')) * (star (pn (x₁, z₁) (h₀, x')) * pn (x₁, z₁) (g, y₁)) := by
    intro x₁ z₁
    simp only [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    ring
  simp only [e2]
  rw [codePart_sum5]
  simp only [← Finset.mul_sum, hP, mul_ite, mul_one, mul_zero, ite_and]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => ?_
  split_ifs <;> ring

end SymPlGH.Evaluation.Odd.Record
