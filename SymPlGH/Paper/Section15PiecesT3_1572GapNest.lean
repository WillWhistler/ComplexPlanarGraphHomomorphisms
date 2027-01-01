module

public import SymPlGH.Paper.Section15PiecesT3_1572GapAlg

/-!
# Lemma 15.76 ((T3) insertion): operators placed after two wires, one after the other

* `afterWord_apply`: the coordinates of `afterWord`;
* `afterWord_nest`: operators placed after `Y₂` and then after `Y₁` are placed after `Y₁ ⊗ Y₂` at once, through
  the passage `passComp c₁ c₂` of `𝒩` and the blocks `∑ PB₁ ⊗ PB₂` of the passage of the word;
* `afterWord_submatrix`, `afterWord_reindexPassage`, `afterWord_passNil`: reindexing.

Paper: Lemma 15.76, the proof.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix
open scoped Matrix Kronecker

section Nest

variable {k : ℕ} {W : Type} [Fintype W] [DecidableEq W] {T T' : Type} [Fintype T] [DecidableEq T] [Fintype T']
  [DecidableEq T']

theorem afterWord_apply {Y : Type} [Fintype Y] [DecidableEq Y] (c : Matrix (Y × Fin k) (Fin k × Y) ℂ)
    (PB : W → W → Matrix Y Y ℂ) (h : W) (K : W → Matrix (Fin k × T') (Fin k × T) ℂ) (a a' : Fin k) (y y' : Y)
    (t' : T') (t : T) :
    afterWord c PB h K ((a, y), t') ((a', y'), t) =
      ∑ y₂, ∑ b', ∑ y₁, ∑ b, ∑ w, star (c (y₁, b) (a, y)) * (PB h w y₁ y₂ * K w (b, t') (b', t)) *
        c (y₂, b') (a', y') := by
  unfold afterWord
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.submatrix_apply,
    Equiv.prodAssoc_apply, Matrix.one_apply, Matrix.conjTranspose_apply, Matrix.sum_apply]
  simp only [mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_const_zero, Finset.sum_ite_irrel]
  simp only [Finset.sum_mul, Finset.mul_sum]

theorem afterWord_submatrix {Y : Type} [Fintype Y] [DecidableEq Y] (c : Matrix (Y × Fin k) (Fin k × Y) ℂ)
    {U U' : Type} [Fintype U] [DecidableEq U] [Fintype U'] [DecidableEq U'] (PB : W → W → Matrix Y Y ℂ) (h : W)
    (K : W → Matrix (Fin k × T') (Fin k × T) ℂ) (g' : U' → T') (g : U → T) :
    afterWord c PB h (fun w => (K w).submatrix (Prod.map id g') (Prod.map id g)) =
      (afterWord c PB h K).submatrix (Prod.map id g') (Prod.map id g) := by
  ext ⟨⟨a, y⟩, u'⟩ ⟨⟨a', y'⟩, u⟩
  simp only [afterWord_apply, Matrix.submatrix_apply, Prod.map_apply, id]

theorem afterWord_reindexPassage {Y Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
    (c : Matrix (Y × Fin k) (Fin k × Y) ℂ) (e : Z ≃ Y) (PB : W → W → Matrix Y Y ℂ) (h : W)
    (K : W → Matrix (Fin k × T') (Fin k × T) ℂ) :
    afterWord (c.submatrix (Prod.map e id) (Prod.map id e)) (fun w w' => (PB w w').submatrix e e) h K =
      (afterWord c PB h K).submatrix (Prod.map (Prod.map id e) id) (Prod.map (Prod.map id e) id) := by
  ext ⟨⟨a, y⟩, t'⟩ ⟨⟨a', y'⟩, t⟩
  simp only [afterWord_apply, Matrix.submatrix_apply, Prod.map_apply, id]
  exact Fintype.sum_equiv e _ _ (fun y₂ => Finset.sum_congr rfl fun b' _ =>
    Fintype.sum_equiv e _ _ (fun y₁ => rfl))

theorem afterWord_passNil (PB : W → W → Matrix Unit Unit ℂ) (hPB : ∀ w w', PB w w' = if w = w' then 1 else 0)
    (h : W) (K : W → Matrix (Fin k × T') (Fin k × T) ℂ) :
    (afterWord (passNil (k := k)) PB h K).submatrix (fun p => ((p.1, ()), p.2)) (fun p => ((p.1, ()), p.2)) =
      K h := by
  ext ⟨a, t'⟩ ⟨a', t⟩
  have hone : ∀ x : W, (if h = x then (1 : Matrix Unit Unit ℂ) else 0) () () = if h = x then 1 else 0 :=
    fun x => by split_ifs <;> rfl
  simp only [Matrix.submatrix_apply, afterWord_apply, passNil, Matrix.of_apply, hPB]
  simp [hone]

theorem afterWord_nest {Y₁ Y₂ : Type} [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂] [DecidableEq Y₂]
    (c₁ : Matrix (Y₁ × Fin k) (Fin k × Y₁) ℂ) (c₂ : Matrix (Y₂ × Fin k) (Fin k × Y₂) ℂ)
    (PB₁ : W → W → Matrix Y₁ Y₁ ℂ) (PB₂ : W → W → Matrix Y₂ Y₂ ℂ) (h : W)
    (K : W → Matrix (Fin k × T') (Fin k × T) ℂ) :
    afterWord c₁ PB₁ h (fun w => (afterWord c₂ PB₂ w K).submatrix (Equiv.prodAssoc _ _ _).symm
        (Equiv.prodAssoc _ _ _).symm) =
      (afterWord (passComp c₁ c₂) (fun w w'' => ∑ w', PB₁ w w' ⊗ₖ PB₂ w' w'') h K).submatrix
        (fun p => ((p.1.1, (p.1.2, p.2.1)), p.2.2)) (fun p => ((p.1.1, (p.1.2, p.2.1)), p.2.2)) := by
  ext ⟨⟨a, y⟩, ⟨z, t'⟩⟩ ⟨⟨a', y'⟩, ⟨z', t⟩⟩
  simp only [Matrix.submatrix_apply, Equiv.prodAssoc_symm_apply, afterWord_apply, passComp, Matrix.of_apply,
    Fintype.sum_prod_type, star_sum, star_mul', Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun y₂ _ => ?_
  simp only [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv
    ⟨fun p => (p.2.2.2.2.1, p.2.2.2.2.2.1, p.2.1, p.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.2, p.1,
        p.2.2.2.1, p.2.2.1),
      fun p => (p.2.2.2.2.2.2.1, p.2.2.1, p.2.2.2.2.2.2.2.2, p.2.2.2.2.2.2.2.1, p.1, p.2.1, p.2.2.2.1, p.2.2.2.2.1,
        p.2.2.2.2.2.1),
      fun _ => rfl, fun _ => rfl⟩ _ _ (fun _ => by simp only [Equiv.coe_fn_mk]; ring)

end Nest

end SymPlGH.Paper.Section15Steps
