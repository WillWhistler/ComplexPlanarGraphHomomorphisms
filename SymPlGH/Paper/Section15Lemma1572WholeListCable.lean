module

public import SymPlGH.Evaluation.Odd.Codes.FrobCarrierCable

/-!
# Lemma 15.72(iii), the projection rule with the larger numbering: cables intertwined slot by slot

A passage `P` of a wire `U` through a carrier `Y` and a passage `Q` of a wire `Z` through a carrier `Y'` are
**intertwined** by `j : U → Z` and `k : Y → Y'` when `Q (j ⊗ k) = (k ⊗ j) P`. Over a word of wires, the cable (the
passages of the letters one after the other) of a family intertwined letter by letter by the `j_s` and one `k` is
intertwined by the tensor product of the `j_s` and `k` (paragraph *The projection rule with the larger numbering* of
Lemma 15.67: the realisations of the bundles carry the passage of the lists of the family through a bundle to the
passage of the realised lift through the realised string).

* `CableIntertw`, `intertw_iff_blocks`: the relation, and its form on the blocks of the passages;
* `intertw_successive`: **the successive passage of two intertwined passages is intertwined**;
* `wordKronOf`, `wordCableOf`, `wordCableOf_intertw`: **over a word**;
* `Carrier.cable_eq_wordCableOf`: the cable of a carrier of a family of codes is `wordCableOf` of its passages.

Paper: Lemma 15.67 (the projection rule with the larger numbering); Lemma 13.19 (the cable of a carrier).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd
open SymPlGH.Evaluation.Odd.Codes (FrobCodeFamily)
open scoped Matrix Kronecker

section Pair

variable {Y Y' U Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y'] [Fintype U] [DecidableEq U]
  [Fintype Z] [DecidableEq Z]

/-- **`P` and `Q` are intertwined by `j` and `k`**: `Q (j ⊗ k) = (k ⊗ j) P`. -/
def CableIntertw (P : Matrix (Y × U) (U × Y) ℂ) (Q : Matrix (Y' × Z) (Z × Y') ℂ) (j : Matrix Z U ℂ) (k : Matrix Y' Y ℂ) :
    Prop :=
  Q * (j ⊗ₖ k) = (k ⊗ₖ j) * P

theorem intertw_iff_blocks (P : Matrix (Y × U) (U × Y) ℂ) (Q : Matrix (Y' × Z) (Z × Y') ℂ) (j : Matrix Z U ℂ)
    (k : Matrix Y' Y ℂ) :
    CableIntertw P Q j k ↔ ∀ z u, ∑ z', j z' u • (passageBlock Q z z' * k) = ∑ u', j z u' • (k * passageBlock P u' u) := by
  unfold CableIntertw
  constructor
  · intro h z u
    ext y' y
    have e := congrFun (congrFun h (y', z)) (u, y)
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply] at e
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, passageBlock, Finset.mul_sum]
    calc ∑ z', ∑ y'', j z' u * (Q (y', z) (z', y'') * k y'' y)
        = ∑ z', ∑ y'', Q (y', z) (z', y'') * (j z' u * k y'' y) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ y1, ∑ u', k y' y1 * j z u' * P (y1, u') (u, y) := e
      _ = _ := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  · intro h
    ext ⟨y', z⟩ ⟨u, y⟩
    have e := congrFun (congrFun (h z u) y') y
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, passageBlock,
      Finset.mul_sum] at e
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply]
    calc ∑ z', ∑ y'', Q (y', z) (z', y'') * (j z' u * k y'' y)
        = ∑ z', ∑ y'', j z' u * (Q (y', z) (z', y'') * k y'' y) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ u', ∑ y1, j z u' * (k y' y1 * P (y1, u') (u, y)) := e
      _ = _ := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem intertw_successive {U₂ Z₂ : Type} [Fintype U₂] [DecidableEq U₂] [Fintype Z₂] [DecidableEq Z₂]
    {P₁ : Matrix (Y × U) (U × Y) ℂ} {Q₁ : Matrix (Y' × Z) (Z × Y') ℂ} {j₁ : Matrix Z U ℂ}
    {P₂ : Matrix (Y × U₂) (U₂ × Y) ℂ} {Q₂ : Matrix (Y' × Z₂) (Z₂ × Y') ℂ} {j₂ : Matrix Z₂ U₂ ℂ} {k : Matrix Y' Y ℂ}
    (h₁ : CableIntertw P₁ Q₁ j₁ k) (h₂ : CableIntertw P₂ Q₂ j₂ k) :
    CableIntertw (successiveCablePassage P₁ P₂) (successiveCablePassage Q₁ Q₂) (j₁ ⊗ₖ j₂) k := by
  rw [intertw_iff_blocks] at h₁ h₂ ⊢
  rintro ⟨z₁, z₂⟩ ⟨u₁, u₂⟩
  simp only [passageBlock_successiveCablePassage, Fintype.sum_prod_type, Matrix.kroneckerMap_apply]
  set A := fun a => passageBlock Q₁ z₁ a
  set Bq := fun b => passageBlock Q₂ z₂ b
  set C := fun w => passageBlock P₁ w u₁
  set Dp := fun v => passageBlock P₂ v u₂
  have e1 : ∑ a, ∑ b, (j₁ a u₁ * j₂ b u₂) • (A a * Bq b * k) =
      ∑ a, ∑ v, (j₁ a u₁ * j₂ z₂ v) • (A a * k * Dp v) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    have e := congrArg (fun X => j₁ a u₁ • (A a * X)) (h₂ z₂ u₂)
    simp only [Matrix.mul_sum, Finset.smul_sum, Matrix.mul_smul, smul_smul, ← Matrix.mul_assoc] at e
    exact e
  have e2 : ∑ a, ∑ v, (j₁ a u₁ * j₂ z₂ v) • (A a * k * Dp v) =
      ∑ v, ∑ w, (j₁ z₁ w * j₂ z₂ v) • (k * C w * Dp v) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    have e := congrArg (fun X => j₂ z₂ v • (X * Dp v)) (h₁ z₁ u₁)
    simp only [Matrix.sum_mul, Finset.smul_sum, Matrix.smul_mul, smul_smul] at e
    rw [Finset.sum_congr rfl fun a _ => by rw [mul_comm], e]
    exact Finset.sum_congr rfl fun w _ => by rw [mul_comm]
  rw [e1, e2, Finset.sum_comm]
  exact Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun v _ => by rw [Matrix.mul_assoc]

end Pair

section Word

variable {σ : Type} {U Z : σ → Type} [∀ s, Fintype (U s)] [∀ s, DecidableEq (U s)] [∀ s, Fintype (Z s)]
  [∀ s, DecidableEq (Z s)] {Y Y' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']

/-- **The tensor product of the letter maps over a word.** -/
def wordKronOf (j : ∀ s, Matrix (Z s) (U s) ℂ) : ∀ w : List σ,
    Matrix (Codes.wordOf Z w) (Codes.wordOf U w) ℂ
  | [] => Matrix.of fun _ _ => 1
  | s :: w => j s ⊗ₖ wordKronOf j w

/-- **The cable of a family of passages over a word**: the passages of its letters one after the other. -/
def wordCableOf (P : ∀ s, Matrix (Y × U s) (U s × Y) ℂ) : ∀ w : List σ,
    Matrix (Y × Codes.wordOf U w) (Codes.wordOf U w × Y) ℂ
  | [] => unitCarrierPassage (H := Y)
  | s :: w => successiveCablePassage (P s) (wordCableOf P w)

/-- **Cables intertwined letter by letter are intertwined** (Lemma 15.67): if `Q_s (j_s ⊗ k) = (k ⊗ j_s) P_s` for
every letter, then over every word the cables are intertwined by `⊗_s j_s` and `k`. -/
theorem wordCableOf_intertw (P : ∀ s, Matrix (Y × U s) (U s × Y) ℂ) (Q : ∀ s, Matrix (Y' × Z s) (Z s × Y') ℂ)
    (j : ∀ s, Matrix (Z s) (U s) ℂ) (k : Matrix Y' Y ℂ) (h : ∀ s, CableIntertw (P s) (Q s) (j s) k) :
    ∀ w : List σ, CableIntertw (wordCableOf P w) (wordCableOf Q w) (wordKronOf j w) k
  | [] => by
    unfold CableIntertw
    ext ⟨y', ⟨⟩⟩ ⟨⟨⟩, y⟩
    show ((unitCarrierPassage (H := Y') : Matrix (Y' × Unit) (Unit × Y') ℂ) *
        ((Matrix.of fun _ _ => (1 : ℂ) : Matrix Unit Unit ℂ) ⊗ₖ k)) (y', ()) ((), y) =
      ((k ⊗ₖ (Matrix.of fun _ _ => (1 : ℂ) : Matrix Unit Unit ℂ)) * unitCarrierPassage (H := Y)) (y', ()) ((), y)
    simp [unitCarrierPassage, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
  | s :: w => intertw_successive (h s) (wordCableOf_intertw P Q j k h w)

end Word

/-- **The cable of a carrier of a family of codes is the cable of its passages.** -/
theorem Carrier.cable_eq_wordCableOf {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {Y : Type}
    [Fintype Y] [DecidableEq Y] (V : F.Carrier Y) :
    ∀ w : List σ, V.cable w = wordCableOf (U := fun s => (F.code s).H) V.pass w
  | [] => rfl
  | s :: w => by rw [FrobCodeFamily.Carrier.cable_cons, Carrier.cable_eq_wordCableOf V w]; rfl

end SymPlGH.Paper.Section15Steps
