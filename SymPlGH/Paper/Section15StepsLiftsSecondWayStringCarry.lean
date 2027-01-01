module

public import SymPlGH.Paper.Section15StepsLiftsSecondWaySeed
public import SymPlGH.Paper.Section15StepsLiftsRuleStrings

@[expose] public section

attribute [local simp] Function.swap

/-!
# Section 15.11, Lemma 15.48 ((10d)): passages of strings carried by a map

A map `F` that carries the passages `c^Z_b` of the fine wires through one wire to the passages `c_b` through another,
`c_b (1 ⊗ F) = (F ⊗ 1) c^Z_b`, carries the passages of every string letter by letter, when the blocks of the
passages are self-adjoint (so that the passages of the dual letters are carried as well).

* `block_of_intertwine`, `intertwine_of_block`: the relation read block by block.
* `stringPass_intertwine`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Generic

variable {Z Z₀ D : Type} [Fintype Z] [DecidableEq Z] [Fintype Z₀] [DecidableEq Z₀] [Fintype D] [DecidableEq D]

/-- The relation `K (1 ⊗ X) = (X ⊗ 1) K₀` from its blocks. -/
theorem intertwine_of_block (K : Matrix (Z × D) (D × Z) ℂ) (K₀ : Matrix (Z₀ × D) (D × Z₀) ℂ) (X : Matrix Z Z₀ ℂ)
    (h : ∀ a x, passageBlock K a x * X = X * passageBlock K₀ a x) :
    K * ((1 : Matrix D D ℂ) ⊗ₖ X) = (X ⊗ₖ (1 : Matrix D D ℂ)) * K₀ := by
  ext ⟨z, a⟩ ⟨x, z₀⟩
  have e := congrFun (congrFun (h a x) z) z₀
  simp only [passageBlock, Matrix.mul_apply] at e
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, mul_ite, ite_mul,
    mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_ite_irrel, Finset.sum_const_zero]
  exact e

end Generic

section Strings

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} (d : FineCodeData X CR CL)
  {T₁ T₂ : Type} [Fintype T₁] [DecidableEq T₁] [Fintype T₂] [DecidableEq T₂]

/-- **The passages of every string are carried by `F`**, block by block, when those of the fine wires are and
their blocks are self-adjoint. -/
theorem stringPass_block_intertwine (c₂ : ∀ b : Bool, Matrix (T₂ × fineWire d b) (fineWire d b × T₂) ℂ)
    (c₁ : ∀ b : Bool, Matrix (T₁ × fineWire d b) (fineWire d b × T₁) ℂ) (F : Matrix T₂ T₁ ℂ)
    (h : ∀ b a x, passageBlock (c₂ b) a x * F = F * passageBlock (c₁ b) a x)
    (h₂ : ∀ b a x, (passageBlock (c₂ b) a x)ᴴ = passageBlock (c₂ b) a x)
    (h₁ : ∀ b a x, (passageBlock (c₁ b) a x)ᴴ = passageBlock (c₁ b) a x) :
    ∀ (L : List FineLetter) (a x : stringWire d L),
      passageBlock (stringPass d c₂ L) a x * F = F * passageBlock (stringPass d c₁ L) a x
  | [], a, x => by
      have e : ∀ {Tw : Type} [Fintype Tw] [DecidableEq Tw] (c : ∀ b : Bool, Matrix (Tw × fineWire d b) (fineWire d b × Tw) ℂ),
          passageBlock (stringPass d c []) a x = 1 := by
        intro Tw _ _ c
        ext u v
        simp [passageBlock, stringPass, Matrix.one_apply]
      rw [e, e, Matrix.one_mul, Matrix.mul_one]
  | l :: L, a, x => by
      have hl : passageBlock (letterPass d c₂ l) a.1 x.1 * F = F * passageBlock (letterPass d c₁ l) a.1 x.1 := by
        unfold letterPass
        split_ifs
        · rw [passageBlock_letterPassDual, passageBlock_letterPassDual, h₂, h₁]; exact h _ _ _
        · exact h _ _ _
      have ih := stringPass_block_intertwine c₂ c₁ F h h₂ h₁ L a.2 x.2
      show passageBlock (successiveCablePassage (letterPass d c₂ l) (stringPass d c₂ L)) (a.1, a.2) (x.1, x.2) * F =
        F * passageBlock (successiveCablePassage (letterPass d c₁ l) (stringPass d c₁ L)) (a.1, a.2) (x.1, x.2)
      rw [passageBlock_successiveCablePassage, passageBlock_successiveCablePassage, Matrix.mul_assoc, ih,
        ← Matrix.mul_assoc, hl, Matrix.mul_assoc]

/-- **The passages of every string are carried by `F`.** -/
theorem stringPass_intertwine (c₂ : ∀ b : Bool, Matrix (T₂ × fineWire d b) (fineWire d b × T₂) ℂ)
    (c₁ : ∀ b : Bool, Matrix (T₁ × fineWire d b) (fineWire d b × T₁) ℂ) (F : Matrix T₂ T₁ ℂ)
    (h : ∀ b, c₂ b * ((1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ F) =
      (F ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ)) * c₁ b)
    (h₂ : ∀ b a x, (passageBlock (c₂ b) a x)ᴴ = passageBlock (c₂ b) a x)
    (h₁ : ∀ b a x, (passageBlock (c₁ b) a x)ᴴ = passageBlock (c₁ b) a x) (L : List FineLetter) :
    stringPass d c₂ L * ((1 : Matrix (stringWire d L) (stringWire d L) ℂ) ⊗ₖ F) =
      (F ⊗ₖ (1 : Matrix (stringWire d L) (stringWire d L) ℂ)) * stringPass d c₁ L :=
  intertwine_of_block _ _ _ (stringPass_block_intertwine d c₂ c₁ F
    (fun b a x => block_intertwine _ _ _ (h b) a x) h₂ h₁ L)

end Strings

end SymPlGH.Paper.Section15Steps
