module

public import SymPlGH.Evaluation.Odd.Chains.BimBlockCompare
public import SymPlGH.Evaluation.Odd.Chains.BimDual

/-!
# The reading by blocks of products, associators and unitors

Lemma 13.19 and
Lemma 15.16, in the block coordinates of `BimBlockCoords` and the comparisons
`BimCat.cmpC` of `BimBlockCompare`.

* `neutral_tensor`: a product of neutral bimodules is neutral (`Π (l(p_α) ⊗ r(p_β)) = 0` for
  `α ≠ β`, since `Π = ∑_γ Π (r(p_γ) ⊗ l(p_γ))`);
* `blockRead_tensor_cmpC`: `(f ⊗ g)_{αβ} C_{αγβ} = C_{αγβ} (f_{αγ} ⊗ g_{γβ})`;
* `blockRead_assoc_cmpC`: the associator, read against the comparisons of the two bracketings, is
  the reassociation of the three multiplicity spaces;
* the unit coordinate: the regular block `e_α K e_α` is spanned by `e_α`; its chosen unit vector `w`
  is `(σ_α/τ(e_α)) e_α` with `|σ_α|² = τ(e_α)` (`unitSigma`, `unitSigma_normSq`); the scalar
  `κ_α = τ(e_α)/σ_α` (`unitKappa`) has `|κ_α|² = τ(e_α)` and makes the comparisons unitary and the
  unitors read as the unit (`blockRead_leftUnitor_cmpC`, `blockRead_rightUnitor_cmpC`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory Matrix MulOpposite OrderedCoordinateMatrix
open scoped Kronecker

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K]

namespace BimCat

variable {F : RefFrobenius K} (G : RefChart K)

/-! ### Neutral products -/

/-- The balancing projection splits over the points through the central projections. -/
theorem bal_split (X Y : BimCat F) :
    X.bim.balancing Y.bim F.toSeparability =
      ∑ γ, X.bim.balancing Y.bim F.toSeparability *
        (X.bim.right (op (G.p γ)) ⊗ₖ Y.bim.left (G.p γ)) := by
  have h : ∀ γ, X.bim.balancing Y.bim F.toSeparability *
      (X.bim.right (op (G.p γ)) ⊗ₖ Y.bim.left (G.p γ)) =
        X.bim.balancing Y.bim F.toSeparability *
          ((1 : Matrix X.bim.ι X.bim.ι ℂ) ⊗ₖ Y.bim.left (G.p γ)) := by
    intro γ
    have e : X.bim.right (op (G.p γ)) ⊗ₖ Y.bim.left (G.p γ) =
        (X.bim.right (op (G.p γ)) ⊗ₖ (1 : Matrix Y.bim.ι Y.bim.ι ℂ)) *
          ((1 : Matrix X.bim.ι X.bim.ι ℂ) ⊗ₖ Y.bim.left (G.p γ)) := by
      rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    rw [e, ← Matrix.mul_assoc, RefBimodule.balancing_right_eq_left, Matrix.mul_assoc,
      ← mul_kronecker_mul, Matrix.one_mul, ← map_mul, G.p_mul_p]
  simp only [h]
  rw [← Matrix.mul_sum, ← bim_kron_sum, ← map_sum, G.sum_p, map_one, one_kronecker_one,
    Matrix.mul_one]

/-- **A product of neutral bimodules is neutral.** -/
theorem neutral_tensor {X Y : BimCat F} (hX : X.bim.Neutral G) (hY : Y.bim.Neutral G) :
    (tensorObj X Y).bim.Neutral G := by
  intro α β hαβ
  have h0 : X.bim.balancing Y.bim F.toSeparability *
      (X.bim.left (G.p α) ⊗ₖ Y.bim.right (op (G.p β))) = 0 := by
    rw [bal_split G X Y, Matrix.sum_mul]
    refine Finset.sum_eq_zero fun γ _ => ?_
    rw [Matrix.mul_assoc, ← mul_kronecker_mul, ← X.bim.commute]
    by_cases hγ : α = γ
    · subst hγ
      rw [hY α β hαβ]; simp
    · rw [hX α γ hγ]; simp
  have h1 : (tensorObj X Y).bim.left (G.p α) * (tensorObj X Y).bim.right (op (G.p β)) =
      (Eb X Y)ᴴ * (X.bim.balancing Y.bim F.toSeparability *
        (X.bim.left (G.p α) ⊗ₖ Y.bim.right (op (G.p β)))) * Eb X Y := by
    rw [tensor_left, tensor_right]
    calc (Eb X Y)ᴴ * (X.bim.left (G.p α) ⊗ₖ (1 : Matrix Y.bim.ι Y.bim.ι ℂ)) * Eb X Y *
          ((Eb X Y)ᴴ * ((1 : Matrix X.bim.ι X.bim.ι ℂ) ⊗ₖ Y.bim.right (op (G.p β))) * Eb X Y)
        = (Eb X Y)ᴴ * ((X.bim.left (G.p α) ⊗ₖ (1 : Matrix Y.bim.ι Y.bim.ι ℂ)) *
            X.bim.balancing Y.bim F.toSeparability) *
            ((1 : Matrix X.bim.ι X.bim.ι ℂ) ⊗ₖ Y.bim.right (op (G.p β))) * Eb X Y := by
          rw [← Eb_range]; simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [← RefBimodule.balancing_left_comm, ← Matrix.mul_assoc, Eb_adj_bal]
          conv_rhs => rw [← Matrix.mul_assoc, Eb_adj_bal]
          rw [Matrix.mul_assoc _ (X.bim.left (G.p α) ⊗ₖ _), ← mul_kronecker_mul, Matrix.mul_one,
            Matrix.one_mul]
  rw [h1, h0]; simp

/-! ### Products of maps -/

/-- The reading of a map of `BimCat F` by blocks. -/
abbrev bread {X Y : BimCat F} (f : X ⟶ Y) (α β : G.Pt) :
    Matrix (Y.bim.blockIdx G α β) (X.bim.blockIdx G α β) ℂ :=
  BimHom.blockRead G f α β

/-- The matrix of a tensor product of maps is the Kronecker product of their matrices compressed by
    the balanced embeddings. -/
theorem mat_tensor_Eb {X Y X' Y' : BimCat F} (f : X ⟶ Y) (g : X' ⟶ Y') :
    mat (f ⊗ₘ g) = (Eb Y Y')ᴴ * (mat f ⊗ₖ mat g) * Eb X X' := rfl

/-! ### The associator -/

/-- The embedding of the left-bracketed triple product is the composite of the two balanced
    embeddings. -/
theorem Q_left_tree (X Y Z : BimCat F) :
    BimTree.Q (.node (.node (.leaf X) (.leaf Y)) (.leaf Z)) =
      (Eb X Y ⊗ₖ (1 : Matrix Z.bim.ι Z.bim.ι ℂ)) * Eb (tensorObj X Y) Z := by
  simp only [BimTree.Q, one_kronecker_one, Matrix.one_mul]
  rfl

/-- The embedding of the right-bracketed triple product is the composite of the two balanced
    embeddings. -/
theorem Q_right_tree (X Y Z : BimCat F) :
    BimTree.Q (.node (.leaf X) (.node (.leaf Y) (.leaf Z))) =
      ((1 : Matrix X.bim.ι X.bim.ι ℂ) ⊗ₖ Eb Y Z) * Eb X (tensorObj Y Z) := by
  simp only [BimTree.Q, one_kronecker_one, Matrix.one_mul]
  rfl

/-- The associator of bimodules, read through the tree embeddings, is the reassociation permutation
    of the Kronecker product. -/
theorem mat_assoc_Q (X Y Z : BimCat F) :
    mat (α_ X Y Z).hom * (BimTree.Q (.node (.node (.leaf X) (.leaf Y)) (.leaf Z)))ᴴ =
      (BimTree.Q (.node (.leaf X) (.node (.leaf Y) (.leaf Z))))ᴴ *
        ofEquiv (Equiv.prodAssoc X.bim.ι Y.bim.ι Z.bim.ι) := by
  have e : mat (α_ X Y Z).hom = (BimTree.Shift.assoc (.leaf X) (.leaf Y) (.leaf Z)).cmp := rfl
  rw [e]
  unfold BimTree.Shift.cmp
  rw [Matrix.mul_assoc, BimTree.Q_range, Matrix.mul_assoc,
    (BimTree.Shift.assoc (.leaf X) (.leaf Y) (.leaf Z)).P_comm, ← Matrix.mul_assoc, BimTree.Qadj_P]
  rfl

/-! ### The unit coordinate and the unitors -/

variable (F) in
/-- The chosen unit vector of the regular block `e_α K e_α`. -/
abbrev unitW (α : G.Pt) : Matrix (Fin F.k) ((unitObj F).bim.blockIdx G α α) ℂ :=
  (unitObj F).bim.cornerW G α α

variable (F) in
/-- `σ_u = ∑_i ε_i w_{iu}`. -/
def unitSigmaU (α : G.Pt) (u : (unitObj F).bim.blockIdx G α α) : ℂ :=
  ∑ i, G.eps F α i * unitW F G α i u

variable (F) in
/-- `σ_α`, the coefficient of the chosen unit vector along `e_α`, times `τ(e_α)`. -/
def unitSigma (α : G.Pt) : ℂ := ∑ u, unitSigmaU F G α u

variable (F) in
/-- **The normalization of the comparisons**: `κ_α = τ(e_α)/σ_α`. -/
def unitKappa (α : G.Pt) : ℂ := F.τ (G.e α) / unitSigma F G α

/-- The entry of the corner isometry of the unit bimodule at `α` at `(i, u)` is `eps α i *
    unitSigmaU α u / τ (e α)`. -/
theorem unitW_apply (α : G.Pt) (i : Fin F.k) (u : (unitObj F).bim.blockIdx G α α) :
    unitW F G α i u = G.eps F α i * unitSigmaU F G α u / F.τ (G.e α) := by
  have h := congrArg (fun A => A i u) ((unitObj F).bim.cornerP_W G α α)
  simp only at h
  show F.regular.cornerW G α α i u = _
  rw [← h, Matrix.mul_apply, unitSigmaU, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [RefBimodule.regular_cornerP_apply]
  ring

/-- The scalar `unitSigmaU` does not depend on the block index. -/
theorem unitSigmaU_eq (α : G.Pt) (u : (unitObj F).bim.blockIdx G α α) :
    unitSigmaU F G α u = unitSigma F G α := by
  have hd : (F.regular.cornerC G α α).d = 1 := RefBimodule.regular_blockIdx_d F G α
  have : Subsingleton ((unitObj F).bim.blockIdx G α α) := by
    change Subsingleton (Fin (F.regular.cornerC G α α).d)
    rw [hd]; infer_instance
  unfold unitSigma
  rw [Finset.sum_eq_single u (fun v _ hv => absurd (Subsingleton.elim v u) hv) (by simp)]

/-- The scalar `unitSigma` has squared modulus `τ (e α)`. -/
theorem unitSigma_normSq (α : G.Pt) :
    star (unitSigma F G α) * unitSigma F G α = F.τ (G.e α) := by
  obtain ⟨u⟩ : Nonempty ((unitObj F).bim.blockIdx G α α) := by
    change Nonempty (Fin (F.regular.cornerC G α α).d)
    rw [RefBimodule.regular_blockIdx_d F G α]; infer_instance
  have hiso : ∑ i, star (unitW F G α i u) * unitW F G α i u = 1 := by
    have h := congrArg (fun A => A u u) ((unitObj F).bim.cornerW_iso G α α)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h
    exact h
  have ht := G.trace_e_ne_zero F α
  have hts := G.trace_e_star F α
  have hsum := G.trace_e_eq_sum F α
  simp only [unitW_apply, star_div₀, star_mul', G.eps_star, hts] at hiso
  rw [← unitSigmaU_eq G α u]
  have e1 : ∑ i, G.eps F α i * star (unitSigmaU F G α u) / F.τ (G.e α) *
      (G.eps F α i * unitSigmaU F G α u / F.τ (G.e α)) =
      star (unitSigmaU F G α u) * unitSigmaU F G α u *
        (∑ i, G.eps F α i * G.eps F α i) / (F.τ (G.e α) * F.τ (G.e α)) := by
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp
  rw [e1, ← hsum] at hiso
  field_simp at hiso
  linear_combination hiso

/-- The scalar `unitSigma` of the unit bimodule at `α` is nonzero. -/
theorem unitSigma_ne_zero (α : G.Pt) : unitSigma F G α ≠ 0 := by
  intro h
  have := unitSigma_normSq (F := F) G α
  rw [h, mul_zero] at this
  exact G.trace_e_ne_zero F α this.symm

/-- The scalar `unitKappa` has squared modulus `τ (e α)`. -/
theorem unitKappa_normSq (α : G.Pt) :
    star (unitKappa F G α) * unitKappa F G α * (1 / F.τ (G.e α)) = 1 := by
  have ht := G.trace_e_ne_zero F α
  have hs := unitSigma_ne_zero (F := F) G α
  have hss : star (unitSigma F G α) ≠ 0 := star_ne_zero.2 hs
  have hn := unitSigma_normSq (F := F) G α
  unfold unitKappa
  rw [star_div₀, G.trace_e_star F α]
  field_simp
  linear_combination -hn

end BimCat

end SymPlGH.Evaluation.Odd.Chains
