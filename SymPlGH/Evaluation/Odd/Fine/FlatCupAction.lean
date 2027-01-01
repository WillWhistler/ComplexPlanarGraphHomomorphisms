module

public import SymPlGH.Evaluation.Odd.Record.LineBends
public import SymPlGH.Decision.Compile.Bal.OddCol.FlatEnc
public import SymPlGH.Decision.Compile.Bal.OddCol.FlatBend

/-!
# A cup acting through a bimodule, read flat (Lemma 15.17)

See the proof of Lemma 15.17.

In the category of bimodules over the reference, a map `y ↦ t₁ · g(t₂ ⊗ y)` formed with a cup `t : 1 ⟶ H ⊗ H`, a
map `g : H ⊗ Y ⟶ Y` and an action `L : H ⊗ Y ⟶ Y` reads on a vector `y` as the sum over the Kronecker coordinates
of the flat cup `Eb (t · 1)` (`BimCat.flat_cup_action`):
`mat (λ⁻¹ ≫ (t ▷ Y) ≫ α ≫ (H ◁ g) ≫ L) y = Σ_(i,j) c_(i,j) L[e_i ⋆ g[e_j ⋆ y]]`, with `[a ⋆ b]` the balanced class.
The ingredients: the inverse left unitor puts a vector beside the unit of the reference
(`mat_leftUnitor_inv_mulVec`), a vector of a balanced product is the sum of the balanced classes of its Kronecker
coordinates (`balancedVec_decomp`), and the associator reassociates balanced classes (`mat_associator_balancedVec`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Chains.BimCat

open CategoryTheory MonoidalCategory Matrix SymPlGH.Evaluation.Odd.Record SymPlGH.Decision.Compile.Bal.OddCol
open scoped Kronecker

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

/-- **The inverse of the left unitor** takes a vector to its class beside the unit of the reference. -/
theorem mat_leftUnitor_inv_mulVec (M : BimCat F) (w : M.bim.ι → ℂ) :
    mat (λ_ M).inv *ᵥ w = (Eb (𝟙_ (BimCat F)) M)ᴴ *ᵥ fun p => unitVec F p.1 * w p.2 := by
  have hhom : mat (λ_ M).hom *ᵥ ((Eb (𝟙_ (BimCat F)) M)ᴴ *ᵥ fun p => unitVec F p.1 * w p.2) = w := by
    change (actL M * Eb (unitObj F) M) *ᵥ ((Eb (unitObj F) M)ᴴ *ᵥ fun p => unitVec F p.1 * w p.2) = w
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Eb_range]
    change (actL M * F.regular.balancing M.bim F.toSeparability) *ᵥ _ = w
    rw [← actL_adj_mul, ← Matrix.mul_assoc, actL_mul_adj, Matrix.one_mul, actL_mulVec_unit]
  have hinv : mat (λ_ M).inv * mat (λ_ M).hom = 1 := by
    rw [← mat_comp, Iso.hom_inv_id, mat_id]
  calc mat (λ_ M).inv *ᵥ w = mat (λ_ M).inv *ᵥ (mat (λ_ M).hom *ᵥ
        ((Eb (𝟙_ (BimCat F)) M)ᴴ *ᵥ fun p => unitVec F p.1 * w p.2)) := by rw [hhom]
    _ = _ := by rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]

/-- **A vector of a balanced product is the sum of the balanced classes of its Kronecker coordinates.** -/
theorem balancedVec_decomp (M N : BimCat F) (s : (M ⊗ N).bim.ι → ℂ) :
    s = ∑ p : M.bim.ι × N.bim.ι, (Eb M N *ᵥ s) p •
      balancedVec (Pi.single p.1 (1 : ℂ)) (Pi.single p.2 (1 : ℂ)) := by
  unfold balancedVec
  simp only [← Matrix.mulVec_smul, ← Matrix.mulVec_sum]
  have e : (∑ p : M.bim.ι × N.bim.ι, (Eb M N *ᵥ s) p • fun q : M.bim.ι × N.bim.ι =>
      (Pi.single p.1 (1 : ℂ) : M.bim.ι → ℂ) q.1 * (Pi.single p.2 (1 : ℂ) : N.bim.ι → ℂ) q.2) = Eb M N *ᵥ s := by
    funext q
    rw [Finset.sum_apply, Finset.sum_eq_single q]
    · simp
    · intro p _ hp
      simp only [Pi.smul_apply, smul_eq_mul]
      by_cases h1 : p.1 = q.1
      · have h2 : p.2 ≠ q.2 := fun h2 => hp (Prod.ext h1 h2)
        simp [Pi.single_apply, Ne.symm h2]
      · simp [Pi.single_apply, Ne.symm h1]
    · intro h; exact absurd (Finset.mem_univ q) h
  change s = (bc M N).Eᴴ *ᵥ _
  rw [e, Matrix.mulVec_mulVec]
  change s = ((Eb M N)ᴴ * Eb M N) *ᵥ s
  rw [Eb_iso, Matrix.one_mulVec]

/-- **The associator reassociates balanced classes.** -/
theorem mat_associator_balancedVec (A B C : BimCat F) (a : A.bim.ι → ℂ) (b : B.bim.ι → ℂ) (c : C.bim.ι → ℂ) :
    mat (α_ A B C).hom *ᵥ balancedVec (balancedVec a b) c = balancedVec a (balancedVec b c) := by
  have h := mat_associator_hom_mulVec A B C (fun x => a x.1.1 * b x.1.2 * c x.2)
  have l : balancedVec (balancedVec a b) c = (Eb (A ⊗ B) C)ᴴ *ᵥ
      (((Eb A B)ᴴ ⊗ₖ (1 : Matrix C.bim.ι C.bim.ι ℂ)) *ᵥ fun x => a x.1.1 * b x.1.2 * c x.2) := by
    have k := kronecker_mulVec_prod ((Eb A B)ᴴ) (1 : Matrix C.bim.ι C.bim.ι ℂ)
      (fun p : A.bim.ι × B.bim.ι => a p.1 * b p.2) c
    rw [Matrix.one_mulVec] at k
    rw [k]
    rfl
  have r : balancedVec a (balancedVec b c) = (Eb A (B ⊗ C))ᴴ *ᵥ
      (((1 : Matrix A.bim.ι A.bim.ι ℂ) ⊗ₖ (Eb B C)ᴴ) *ᵥ fun x => a x.1 * b x.2.1 * c x.2.2) := by
    have k := kronecker_mulVec_prod (1 : Matrix A.bim.ι A.bim.ι ℂ) ((Eb B C)ᴴ) a
      (fun p : B.bim.ι × C.bim.ι => b p.1 * c p.2)
    rw [Matrix.one_mulVec] at k
    have e : (fun x : A.bim.ι × (B.bim.ι × C.bim.ι) => a x.1 * b x.2.1 * c x.2.2) =
        fun x => a x.1 * (fun p : B.bim.ι × C.bim.ι => b p.1 * c p.2) x.2 :=
      funext fun x => mul_assoc _ _ _
    rw [e, k]
    rfl
  rw [l]
  exact h.trans r.symm

theorem mat_whiskerRight_balancedVec {M M' : BimCat F} (f : M ⟶ M') (N : BimCat F) (v : M.bim.ι → ℂ)
    (w : N.bim.ι → ℂ) : mat (f ▷ N) *ᵥ balancedVec v w = balancedVec (mat f *ᵥ v) w := by
  rw [← MonoidalCategory.tensorHom_id, SymPlGH.Decision.Compile.Bal.OddCol.mat_tensorHom_balancedVec, mat_id,
    Matrix.one_mulVec]

/-- **A cup acting through a bimodule, read flat** (Lemma 15.17): the map `y ↦ t₁ · g(t₂ ⊗ y)` on a vector is the sum
over the Kronecker coordinates `c = Eb (t · 1)` of the flat cup. -/
theorem flat_cup_action {H Y : BimCat F} (t : 𝟙_ (BimCat F) ⟶ H ⊗ H) (g : H ⊗ Y ⟶ Y) (L : H ⊗ Y ⟶ Y)
    (y : Y.bim.ι → ℂ) :
    mat ((λ_ Y).inv ≫ (t ▷ Y) ≫ (α_ H H Y).hom ≫ (H ◁ g) ≫ L) *ᵥ y =
      ∑ p : H.bim.ι × H.bim.ι, (Eb H H *ᵥ (mat t *ᵥ unitVec F)) p •
        (mat L *ᵥ balancedVec (Pi.single p.1 (1 : ℂ)) (mat g *ᵥ balancedVec (Pi.single p.2 (1 : ℂ)) y)) := by
  simp only [mat_comp_mulVec]
  rw [mat_leftUnitor_inv_mulVec]
  change mat L *ᵥ (mat (H ◁ g) *ᵥ (mat (α_ H H Y).hom *ᵥ (mat (t ▷ Y) *ᵥ balancedVec (unitVec F) y))) = _
  rw [mat_whiskerRight_balancedVec]
  conv_lhs => rw [balancedVec_decomp H H (mat t *ᵥ unitVec F)]
  rw [balancedVec_sum_left]
  simp only [balancedVec_smul_left, Matrix.mulVec_sum, Matrix.mulVec_smul, mat_associator_balancedVec,
    SymPlGH.Decision.Compile.Bal.OddCol.mat_whiskerLeft_balancedVec]

end SymPlGH.Evaluation.Odd.Chains.BimCat
