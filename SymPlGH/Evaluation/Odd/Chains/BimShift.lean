module

public import SymPlGH.Evaluation.Odd.Chains.BimTrees
public import SymPlGH.Core.MixedMatrixWord

/-!
# Comparing two bracketings

See Section 43.
A reindexing `σ` of the letter coordinates of two bracketings that carries the flat projection
and the outer actions of one to those of the other (`BimTree.Shift`) gives the comparison
`Q_{w'}^* σ Q_w` between the iterated balanced products (`Shift.cmp`): an intertwiner of the
outer actions, unitary, and comparisons compose along composed reindexings (`cmp_comp`).
Whiskering a comparison by a balanced product is the comparison of the whiskered reindexing
(`cmp_whiskerRight`, `cmp_whiskerLeft`). The reassociation of three bracketings is a shift
(`assocShift`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory Matrix MulOpposite OrderedCoordinateMatrix
open scoped Kronecker

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

section Perm

variable {a a' b b' c c' : Type*} [Fintype a] [Fintype a'] [Fintype b] [Fintype b'] [Fintype c]
  [Fintype c'] [DecidableEq a] [DecidableEq a'] [DecidableEq b] [DecidableEq b'] [DecidableEq c]
  [DecidableEq c']

/-- The reassociation permutation commutes past Kronecker products. -/
theorem bim_ofEquiv_assoc_kron (A : Matrix a a' ℂ) (B : Matrix b b' ℂ) (C : Matrix c c' ℂ) :
    ofEquiv (Equiv.prodAssoc a b c) * ((A ⊗ₖ B) ⊗ₖ C) =
      (A ⊗ₖ (B ⊗ₖ C)) * ofEquiv (Equiv.prodAssoc a' b' c') := by
  rw [ofEquiv_mul, mul_ofEquiv]
  ext ⟨x, y, z⟩ ⟨⟨u, v⟩, w⟩
  exact mul_assoc _ _ _

/-- The permutation matrix of `σ × id` is the Kronecker product with the identity. -/
theorem bim_ofEquiv_prod_refl (σ : a ≃ a') :
    ofEquiv (σ.prodCongr (Equiv.refl b)) = ofEquiv σ ⊗ₖ (1 : Matrix b b ℂ) := by
  rw [← ofEquiv_prod, ofEquiv_refl]

/-- The permutation matrix of `id × σ` is the Kronecker product with the identity. -/
theorem bim_ofEquiv_refl_prod (σ : b ≃ b') :
    ofEquiv ((Equiv.refl a).prodCongr σ) = (1 : Matrix a a ℂ) ⊗ₖ ofEquiv σ := by
  rw [← ofEquiv_prod, ofEquiv_refl]

variable {x x' y : Type*} [Fintype x] [Fintype x'] [Fintype y] [DecidableEq x] [DecidableEq y]
  {r r' : ℕ}

/-- Matrix step for the comparison of a reindexing whiskered on the right, for an isometric right
    factor. -/
theorem bim_whiskerR_step (A : Matrix a x ℂ) (A' : Matrix a' x' ℂ) (B : Matrix b y ℂ)
    (E : Matrix (x × y) (Fin r) ℂ) (E' : Matrix (x' × y) (Fin r') ℂ) (S : Matrix a' a ℂ)
    (hB : Bᴴ * B = 1) :
    ((A' ⊗ₖ B) * E')ᴴ * (S ⊗ₖ (1 : Matrix b b ℂ)) * ((A ⊗ₖ B) * E) =
      E'ᴴ * ((A'ᴴ * S * A) ⊗ₖ (1 : Matrix y y ℂ)) * E := by
  calc ((A' ⊗ₖ B) * E')ᴴ * (S ⊗ₖ (1 : Matrix b b ℂ)) * ((A ⊗ₖ B) * E)
      = E'ᴴ * ((A'ᴴ ⊗ₖ Bᴴ) * (S ⊗ₖ (1 : Matrix b b ℂ)) * (A ⊗ₖ B)) * E := by
        rw [conjTranspose_mul, conjTranspose_kronecker]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, hB]

/-- Matrix step for the comparison of a reindexing whiskered on the left, for an isometric left
    factor. -/
theorem bim_whiskerL_step (A : Matrix a x ℂ) (B : Matrix b y ℂ) (B' : Matrix b' x' ℂ)
    (E : Matrix (x × y) (Fin r) ℂ) (E' : Matrix (x × x') (Fin r') ℂ) (S : Matrix b' b ℂ)
    (hA : Aᴴ * A = 1) :
    ((A ⊗ₖ B') * E')ᴴ * ((1 : Matrix a a ℂ) ⊗ₖ S) * ((A ⊗ₖ B) * E) =
      E'ᴴ * ((1 : Matrix x x ℂ) ⊗ₖ (B'ᴴ * S * B)) * E := by
  calc ((A ⊗ₖ B') * E')ᴴ * ((1 : Matrix a a ℂ) ⊗ₖ S) * ((A ⊗ₖ B) * E)
      = E'ᴴ * ((Aᴴ ⊗ₖ B'ᴴ) * ((1 : Matrix a a ℂ) ⊗ₖ S) * (A ⊗ₖ B)) * E := by
        rw [conjTranspose_mul, conjTranspose_kronecker]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, hA]

/-- The Kronecker product distributes over a finite sum in the first factor. -/
theorem bim_sum_kron {ι : Type*} (s : Finset ι) (f : ι → Matrix a a' ℂ) (B : Matrix b b' ℂ) :
    (∑ i ∈ s, f i) ⊗ₖ B = ∑ i ∈ s, (f i ⊗ₖ B) := by
  ext ⟨p, q⟩ ⟨p', q'⟩
  simp [Matrix.sum_apply, Finset.sum_mul]

/-- The Kronecker product distributes over a finite sum in the second factor. -/
theorem bim_kron_sum {ι : Type*} (s : Finset ι) (A : Matrix a a' ℂ) (f : ι → Matrix b b' ℂ) :
    A ⊗ₖ (∑ i ∈ s, f i) = ∑ i ∈ s, (A ⊗ₖ f i) := by
  ext ⟨p, q⟩ ⟨p', q'⟩
  simp [Matrix.sum_apply, Finset.mul_sum]

section Factor

variable {z z' z'' : Type*} [Fintype z] [Fintype z'] [Fintype z''] [DecidableEq z]
  [DecidableEq z'] [DecidableEq z''] {r1 r2 : ℕ}

/-- Factoring a left-nested embedding through a triple Kronecker product. -/
theorem bim_factorL (A : Matrix a x ℂ) (B : Matrix b y ℂ) (C : Matrix c z ℂ)
    (E1 : Matrix (x × y) (Fin r1) ℂ) (E2 : Matrix (Fin r1 × z) (Fin r2) ℂ) :
    (((A ⊗ₖ B) * E1) ⊗ₖ C) * E2 =
      ((A ⊗ₖ B) ⊗ₖ C) *
        (((((1 : Matrix x x ℂ) ⊗ₖ (1 : Matrix y y ℂ)) * E1) ⊗ₖ (1 : Matrix z z ℂ)) * E2) := by
  rw [one_kronecker_one, Matrix.one_mul, ← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.mul_one]

/-- Factoring a right-nested embedding through a triple Kronecker product. -/
theorem bim_factorR (A : Matrix a x ℂ) (B : Matrix b y ℂ) (C : Matrix c z ℂ)
    (E1 : Matrix (y × z) (Fin r1) ℂ) (E2 : Matrix (x × Fin r1) (Fin r2) ℂ) :
    (A ⊗ₖ ((B ⊗ₖ C) * E1)) * E2 =
      (A ⊗ₖ (B ⊗ₖ C)) * (((1 : Matrix x x ℂ) ⊗ₖ (((1 : Matrix y y ℂ) ⊗ₖ (1 : Matrix z z ℂ)) * E1)) * E2) := by
  rw [one_kronecker_one, Matrix.one_mul, ← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.mul_one]

/-- Matrix step for the comparison of the associator, for isometric factors. -/
theorem bim_assoc_cmp_step {r3 r4 : ℕ} (A : Matrix a x ℂ) (B : Matrix b y ℂ) (C : Matrix c z ℂ)
    (QL0 : Matrix ((x × y) × z) (Fin r3) ℂ) (QR0 : Matrix (x × (y × z)) (Fin r4) ℂ)
    (hA : Aᴴ * A = 1) (hB : Bᴴ * B = 1) (hC : Cᴴ * C = 1) :
    ((A ⊗ₖ (B ⊗ₖ C)) * QR0)ᴴ * ofEquiv (Equiv.prodAssoc a b c) * (((A ⊗ₖ B) ⊗ₖ C) * QL0) =
      QR0ᴴ * ofEquiv (Equiv.prodAssoc x y z) * QL0 := by
  rw [← Matrix.mul_assoc _ ((A ⊗ₖ B) ⊗ₖ C), Matrix.mul_assoc _ (ofEquiv _), bim_ofEquiv_assoc_kron,
    conjTranspose_mul]
  calc QR0ᴴ * (A ⊗ₖ (B ⊗ₖ C))ᴴ * ((A ⊗ₖ (B ⊗ₖ C)) * ofEquiv (Equiv.prodAssoc x y z)) * QL0
      = QR0ᴴ * ((A ⊗ₖ (B ⊗ₖ C))ᴴ * (A ⊗ₖ (B ⊗ₖ C))) * ofEquiv (Equiv.prodAssoc x y z) * QL0 := by
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [conjTranspose_kronecker, conjTranspose_kronecker, ← mul_kronecker_mul,
          ← mul_kronecker_mul, hA, hB, hC, one_kronecker_one, one_kronecker_one, Matrix.mul_one]

end Factor

end Perm

namespace BimTree

open BimCat

/-- **A shift between two bracketings**: a reindexing of the letter coordinates carrying the
flat projection and the outer actions of one bracketing to those of the other. -/
structure Shift (w w' : BimTree F) where
  σ : Ix w ≃ Ix w'
  P_comm : ofEquiv σ * P w = P w' * ofEquiv σ
  L_comm : ∀ a, ofEquiv σ * L w a = L w' a * ofEquiv σ
  R_comm : ∀ b, ofEquiv σ * R w b = R w' b * ofEquiv σ

/-- The adjoint of the tree embedding intertwines the flat left action with the left action of the
    tree product. -/
theorem Q_adj_left (w : BimTree F) (a : K) : (Q w)ᴴ * L w a = (obj w).bim.left a * (Q w)ᴴ := by
  have h := congrArg conjTranspose (Q_left w (star a))
  rw [conjTranspose_mul, conjTranspose_mul, ← RefBimodule.left_star, L_star,
    conjTranspose_conjTranspose, star_star] at h
  exact h.symm

/-- The adjoint of the tree embedding intertwines the flat right action with the right action of
    the tree product. -/
theorem Q_adj_right (w : BimTree F) (b : Kᵐᵒᵖ) : (Q w)ᴴ * R w b = (obj w).bim.right b * (Q w)ᴴ := by
  have h := congrArg conjTranspose (Q_right w (op (star (unop b))))
  rw [conjTranspose_mul, conjTranspose_mul, RefBimodule.right_star, R_star,
    conjTranspose_conjTranspose, conjTranspose_conjTranspose, op_unop] at h
  exact h.symm

/-- The flat projection of a tree fixes its embedding. -/
theorem P_Q (w : BimTree F) : P w * Q w = Q w := by
  rw [← Q_range, Matrix.mul_assoc, Q_iso, Matrix.mul_one]

/-- The adjoint of the tree embedding absorbs the flat projection. -/
theorem Qadj_P (w : BimTree F) : (Q w)ᴴ * P w = (Q w)ᴴ := by
  rw [← Q_range, ← Matrix.mul_assoc, Q_iso, Matrix.one_mul]

namespace Shift

variable {w w' w'' : BimTree F}

/-- **The comparison** of two bracketings along a shift. -/
def cmp (S : Shift w w') : Matrix (obj w').bim.ι (obj w).bim.ι ℂ :=
  (Q w')ᴴ * ofEquiv S.σ * Q w

/-- Shifts compose. -/
def trans (S : Shift w w') (S' : Shift w' w'') : Shift w w'' where
  σ := S.σ.trans S'.σ
  P_comm := by
    rw [← ofEquiv_trans, Matrix.mul_assoc, S.P_comm, ← Matrix.mul_assoc, S'.P_comm,
      Matrix.mul_assoc]
  L_comm a := by
    rw [← ofEquiv_trans, Matrix.mul_assoc, S.L_comm, ← Matrix.mul_assoc, S'.L_comm,
      Matrix.mul_assoc]
  R_comm b := by
    rw [← ofEquiv_trans, Matrix.mul_assoc, S.R_comm, ← Matrix.mul_assoc, S'.R_comm,
      Matrix.mul_assoc]

/-- The comparison of a composite reindexing is the product of the comparisons. -/
theorem cmp_comp (S : Shift w w') (S' : Shift w' w'') : S'.cmp * S.cmp = (S.trans S').cmp := by
  unfold cmp trans
  calc (Q w'')ᴴ * ofEquiv S'.σ * Q w' * ((Q w')ᴴ * ofEquiv S.σ * Q w)
      = (Q w'')ᴴ * ofEquiv S'.σ * ((Q w' * (Q w')ᴴ) * ofEquiv S.σ) * Q w := by
        simp only [Matrix.mul_assoc]
    _ = (Q w'')ᴴ * ofEquiv S'.σ * ofEquiv S.σ * (P w * Q w) := by
        rw [Q_range, ← S.P_comm]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [P_Q, Matrix.mul_assoc _ (ofEquiv S'.σ), ofEquiv_trans]

/-- The comparison of a reindexing intertwines the left actions. -/
theorem cmp_left (S : Shift w w') (a : K) :
    S.cmp * (obj w).bim.left a = (obj w').bim.left a * S.cmp := by
  unfold cmp
  rw [Matrix.mul_assoc, Q_left, ← Matrix.mul_assoc, Matrix.mul_assoc _ (ofEquiv S.σ), S.L_comm,
    ← Matrix.mul_assoc, Q_adj_left]
  simp only [Matrix.mul_assoc]

/-- The comparison of a reindexing intertwines the right actions. -/
theorem cmp_right (S : Shift w w') (b : Kᵐᵒᵖ) :
    S.cmp * (obj w).bim.right b = (obj w').bim.right b * S.cmp := by
  unfold cmp
  rw [Matrix.mul_assoc, Q_right, ← Matrix.mul_assoc, Matrix.mul_assoc _ (ofEquiv S.σ), S.R_comm,
    ← Matrix.mul_assoc, Q_adj_right]
  simp only [Matrix.mul_assoc]

/-- The comparison as a map of bimodules. -/
def hom (S : Shift w w') : obj w ⟶ obj w' := ⟨S.cmp, S.cmp_left, S.cmp_right⟩

/-- The comparison of a reindexing is an isometry. -/
theorem cmp_adj_cmp (S : Shift w w') : (S.cmp)ᴴ * S.cmp = 1 := by
  unfold cmp
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, ofEquiv_adj]
  calc (Q w)ᴴ * (ofEquiv S.σ.symm * Q w') * ((Q w')ᴴ * ofEquiv S.σ * Q w)
      = (Q w)ᴴ * ofEquiv S.σ.symm * ((Q w' * (Q w')ᴴ) * ofEquiv S.σ) * Q w := by
        simp only [Matrix.mul_assoc]
    _ = (Q w)ᴴ * (ofEquiv S.σ.symm * ofEquiv S.σ) * (P w * Q w) := by
        rw [Q_range, ← S.P_comm]; simp only [Matrix.mul_assoc]
    _ = 1 := by
        rw [P_Q, ofEquiv_trans, Equiv.self_trans_symm, ofEquiv_refl, Matrix.mul_one, Q_iso]

/-- **Whiskering a shift on the right** by a bracketing. -/
def whiskerRight (S : Shift w w') (v : BimTree F) : Shift (node w v) (node w' v) where
  σ := S.σ.prodCongr (Equiv.refl _)
  P_comm := by
    rw [bim_ofEquiv_prod_refl]
    simp only [P, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      ← Matrix.mul_assoc, S.R_comm, Matrix.mul_assoc, S.P_comm, Matrix.mul_assoc]
  L_comm a := by
    rw [bim_ofEquiv_prod_refl]
    simp only [L]
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, S.L_comm]
  R_comm b := by
    rw [bim_ofEquiv_prod_refl]
    simp only [R]
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul]

/-- **Whiskering a shift on the left** by a bracketing. -/
def whiskerLeft (u : BimTree F) (S : Shift w w') : Shift (node u w) (node u w') where
  σ := (Equiv.refl _).prodCongr S.σ
  P_comm := by
    rw [bim_ofEquiv_refl_prod]
    simp only [P, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      ← Matrix.mul_assoc, S.L_comm, Matrix.mul_assoc, S.P_comm, Matrix.mul_assoc]
  L_comm a := by
    rw [bim_ofEquiv_refl_prod]
    simp only [L]
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul]
  R_comm b := by
    rw [bim_ofEquiv_refl_prod]
    simp only [R]
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, S.R_comm]

/-- The comparison of a reindexing whiskered on the right by `v` is the Kronecker product with the
    identity of `v`, compressed by the balanced embeddings. -/
theorem cmp_whiskerRight (S : Shift w w') (v : BimTree F) :
    (S.whiskerRight v).cmp =
      (bc (obj w') (obj v)).Eᴴ * (S.cmp ⊗ₖ (1 : Matrix (obj v).bim.ι (obj v).bim.ι ℂ)) *
        (bc (obj w) (obj v)).E := by
  unfold cmp whiskerRight
  rw [bim_ofEquiv_prod_refl]
  exact bim_whiskerR_step (Q w) (Q w') (Q v) _ _ _ (Q_iso v)

/-- The comparison of a reindexing whiskered on the left by `u` is the Kronecker product with the
    identity of `u`, compressed by the balanced embeddings. -/
theorem cmp_whiskerLeft (u : BimTree F) (S : Shift w w') :
    (S.whiskerLeft u).cmp =
      (bc (obj u) (obj w')).Eᴴ * ((1 : Matrix (obj u).bim.ι (obj u).bim.ι ℂ) ⊗ₖ S.cmp) *
        (bc (obj u) (obj w)).E := by
  unfold cmp whiskerLeft
  rw [bim_ofEquiv_refl_prod]
  exact bim_whiskerL_step (Q u) (Q w) (Q w') _ _ _ (Q_iso u)

/-- **The reassociation of three bracketings is a shift.** -/
def assoc (u v t : BimTree F) : Shift (node (node u v) t) (node u (node v t)) where
  σ := Equiv.prodAssoc (Ix u) (Ix v) (Ix t)
  P_comm := by
    simp only [P, R, L]
    simp only [Matrix.mul_sum, Matrix.sum_mul, bim_sum_kron, bim_kron_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_kronecker_mul, Matrix.one_mul, bim_ofEquiv_assoc_kron, ← mul_kronecker_mul,
      Matrix.one_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc (L v _), L_R_comm]
  L_comm a := by
    simp only [L]
    rw [bim_ofEquiv_assoc_kron, one_kronecker_one]
  R_comm b := by
    simp only [R]
    have h := bim_ofEquiv_assoc_kron (1 : Matrix (Ix u) (Ix u) ℂ) (1 : Matrix (Ix v) (Ix v) ℂ) (R t b)
    rwa [one_kronecker_one] at h

/-- **The reassociation of bracketings is the reassociation of their products** (the
associator of the balanced product depends only on the three factors). -/
theorem cmp_assoc (u v t : BimTree F) :
    (assoc u v t).cmp = (assoc (leaf (obj u)) (leaf (obj v)) (leaf (obj t))).cmp := by
  have hL : Q (node (node u v) t) = ((Q u ⊗ₖ Q v) ⊗ₖ Q t) *
      Q (node (node (leaf (obj u)) (leaf (obj v))) (leaf (obj t))) :=
    bim_factorL (Q u) (Q v) (Q t) _ _
  have hR : Q (node u (node v t)) = (Q u ⊗ₖ (Q v ⊗ₖ Q t)) *
      Q (node (leaf (obj u)) (node (leaf (obj v)) (leaf (obj t)))) :=
    bim_factorR (Q u) (Q v) (Q t) _ _
  unfold cmp assoc
  rw [hL, hR]
  exact bim_assoc_cmp_step (Q u) (Q v) (Q t) _ _ (Q_iso u) (Q_iso v) (Q_iso t)

end Shift

end BimTree

end SymPlGH.Evaluation.Odd.Chains
