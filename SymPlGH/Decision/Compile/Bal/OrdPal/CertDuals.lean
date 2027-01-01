module

public import SymPlGH.Decision.Compile.Bal.OrdPal.LitCat

/-!
# Coordinate duals of a letter with a weighted coordinate cup

See Section 43. In the word category of all matrices, a letter of `q` colours with
the weighted coordinate cup `Σ_c w_c e_c ⊗ e_c`, `|w_c| = 1`, is self-dual: the adjoint of the cup is a
cap satisfying the snake identity (`snake_cupFlat`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OrdPal

open CategoryTheory MonoidalCategory SymPlGH.Decision.Compile SymPlGH.Decision.Diagram

variable {Col : Type} [Fintype Col] [DecidableEq Col] [ColNum Col] [Nonempty Col]

local notation "q" => Fintype.card Col

/-- The weighted coordinate cup on colour lists. -/
def cupL (w : Col → ℂ) (y _x : List Col) : ℂ :=
  match y with
  | [c, d] => if c = d then w c else 0
  | _ => 0

variable {L : Type} {nL : L → ℕ}

/-- For unimodular weights `w`, the flat cup at a letter of dimension `q` satisfies the snake
    identity. -/
theorem snake_cupFlat (a : L) (ha : nL a = q) (w : Col → ℂ) (hw : ∀ c, star (w c) * w c = 1) :
    (λ_ (letterOn L nL a)).inv ≫
      (ofFMOn (flat (C := Col) 2 0 (cupL w)) : 𝟙_ _ ⟶ letterOn L nL a ⊗ letterOn L nL a) ▷ letterOn L nL a ≫
      (α_ _ _ _).hom ≫
      letterOn L nL a ◁ (ofFMOn (fadj (q ^ 2) (q ^ 0) (flat (C := Col) 2 0 (cupL w))) :
        letterOn L nL a ⊗ letterOn L nL a ⟶ 𝟙_ _) ≫
      (ρ_ (letterOn L nL a)).hom = 𝟙 _ := by
  apply toFM_injective
  have hs : osize (letterOn L nL a) = q ^ 1 := by rw [pow_one]; exact ha
  simp only [toFM_comp, toFM_whiskerRight, toFM_whiskerLeft, toFM_ofFMOn, toFM_leftUnitor_inv,
    toFM_associator_hom, toFM_rightUnitor_hom, toFM_id, osize_tensor, osize_unit, hs]
  have e2 : q ^ 1 * q ^ 1 = q ^ 2 := by ring
  have e3 : q ^ 1 * q ^ 2 = q ^ 3 := by ring
  have e3' : q ^ 2 * q ^ 1 = q ^ 3 := by ring
  simp only [one_mul, mul_one, e2, e3, e3']
  rw [fadj_flat, fbox_of_boxed ((boxed_flat 0 2 _).mono (pow_zero _) rfl),
    fbox_of_boxed ((boxed_flat 2 0 _).mono rfl (pow_zero _))]
  rw [show fkron (q ^ 1) (q ^ 1) 1 (q ^ 2) = fkron (q ^ 1) (q ^ 1) (q ^ 0) (q ^ 2) by rw [pow_zero],
    show fkron (q ^ 2) 1 (q ^ 1) (q ^ 1) = fkron (q ^ 2) (q ^ 0) (q ^ 1) (q ^ 1) by rw [pow_zero]]
  have hK : Boxed (q ^ 1) (q ^ 3) (fkron (q ^ 1) (q ^ 1) (q ^ 0) (q ^ 2) (fid (q ^ 1))
      (flat (C := Col) 0 2 fun y x => star (cupL w x y))) := (boxed_fkron _ _ _ _ _ _).mono (by ring) (by ring)
  rw [fmul_fid_left hK, fmul_fid_right hK]
  rw [fid_flat, fkron_flat, fkron_flat]
  rw [fmul_flat, fmul_flat]
  refine flat_congr fun y x hy hx => ?_
  obtain ⟨c, rfl⟩ : ∃ c, y = [c] := by
    match y, hy with
    | [c], _ => exact ⟨c, rfl⟩
  obtain ⟨d, rfl⟩ : ∃ d, x = [d] := by
    match x, hx with
    | [d], _ => exact ⟨d, rfl⟩
  simp only [lsum_succ, lsum_zero, List.take, List.drop, List.cons.injEq, and_true, cupL]
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_zero, mul_one, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  by_cases h : c = d
  · subst h; simpa using hw c
  · simp [h]

end SymPlGH.Decision.Compile.Bal.OrdPal
