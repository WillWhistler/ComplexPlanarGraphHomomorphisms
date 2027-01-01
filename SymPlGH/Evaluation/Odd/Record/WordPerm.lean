module

public import SymPlGH.Evaluation.Odd.Overlap.Collection

/-!
# Graded place permutations of a word of sites

Lemma 15.24 (the Koszul sign of a permutation preserving a homogeneous basis tuple; a permutation of equal `H`
factors acts by conjugation with the graded place permutation, checked on an adjacent exchange of homogeneous
endomorphisms).

The letters carry a graded family of finite index types `X t` with degrees `deg t`: the matrix units
of the sites (`X = SiteIdx S`, degree `siteParity`) or the basis indices of the spin spaces (`X t =
Fin (spin t)`, degree the parity). A word of length `n` is a function `w : Fin n → Fin m`; its
coordinates are the functions `x : (i : Fin n) → X (w i)` (`PosIdx`). A permutation `σ` of the positions moves the
factor at position `i` to position `σ i`: it sends the coordinate `x` of `w` to the coordinate
`σ • x = x ∘ σ⁻¹` of the word `w ∘ σ⁻¹`, with the Koszul sign `(-1)^{∑ |x_a| |x_b|}` over the pairs
`a < b` whose order `σ` reverses (`permMat`). The signs form a cocycle (`koszulExp_mul`), so
`permMat` is multiplicative (`permMat_mul`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix Equiv
open SymPlGH.Evaluation.Odd.Overlap
open scoped BigOperators

variable {m : ℕ} (X : Fin m → Type) [∀ t, Fintype (X t)] [∀ t, DecidableEq (X t)]
  (deg : ∀ t, X t → ZMod 2) {n : ℕ}

/-- The coordinates of a word of sites given as a function of the positions. -/
abbrev PosIdx (w : Fin n → Fin m) := (i : Fin n) → X (w i)

/-- The coordinate `σ • x = x ∘ σ⁻¹` of the permuted word `w'` (`w' i = w (σ⁻¹ i)`). -/
def permIdx (w w' : Fin n → Fin m) (σ : Perm (Fin n)) (hw : ∀ i, w' i = w (σ⁻¹ i))
    (x : PosIdx X w) : PosIdx X w' :=
  fun i => cast (congrArg (X) (hw i).symm) (x (σ⁻¹ i))

omit [∀ t, Fintype (X t)] [∀ t, DecidableEq (X t)] in
/-- Casting keeps the degree. -/
theorem deg_cast {t t' : Fin m} (e : t = t') (a : X t) :
    deg t' (cast (congrArg X e) a) = deg t a := by
  subst e
  rfl

/-- The Koszul exponent of moving the factors of `x` by `σ`: the sum of `|x_a| |x_b|` over the pairs
`a < b` with `σ b < σ a`. -/
def koszulExp (w : Fin n → Fin m) (σ : Perm (Fin n)) (x : PosIdx X w) : ZMod 2 :=
  ∑ a, ∑ b, if a < b ∧ σ b < σ a then deg _ (x a) * deg _ (x b) else 0

/-- **The graded place permutation** `w → w'`, `w' = w ∘ σ⁻¹`. -/
def permMat (w w' : Fin n → Fin m) (σ : Perm (Fin n)) (hw : ∀ i, w' i = w (σ⁻¹ i)) :
    Matrix (PosIdx X w') (PosIdx X w) ℂ :=
  Matrix.of fun y x => if y = permIdx X w w' σ hw x then sgn ℂ (koszulExp X deg w σ x) else 0

/-- The sign is multiplicative. -/
theorem sgn_add (a b : ZMod 2) : sgn ℂ (a + b) = sgn ℂ a * sgn ℂ b := by
  have hcases (t : ZMod 2) : t = 0 ∨ t = 1 := by
    fin_cases t
    · exact Or.inl rfl
    · exact Or.inr rfl
  have h : (1 : ZMod 2) + 1 = 0 := by decide
  rcases hcases a with rfl | rfl <;> rcases hcases b with rfl | rfl <;> simp [sgn, h]

/-- A sum over ordered pairs of a symmetric function against a kernel that is antisymmetric
modulo 2 and zero on the diagonal vanishes. -/
theorem sum_pairs_eq_zero (h f : Fin n → Fin n → ZMod 2) (hsymm : ∀ a b, f a b = f b a)
    (hdiag : ∀ a, h a a = 0) (hanti : ∀ a b, a ≠ b → h a b + h b a = 0) :
    ∑ a, ∑ b, h a b * f a b = 0 := by
  have split : ∀ a b, h a b * f a b =
      (if a < b then h a b * f a b else 0) + (if b < a then h a b * f a b else 0) := by
    intro a b
    rcases lt_trichotomy a b with hab | rfl | hab
    · simp [hab, not_lt.mpr hab.le]
    · simp [hdiag]
    · simp [hab, not_lt.mpr hab.le]
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => split a b]
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun a b => if b < a then h a b * f a b else 0), ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun b _ => ?_
  by_cases hab : a < b
  · simp only [hab, ite_true]
    rw [hsymm b a, ← add_mul, hanti a b hab.ne, zero_mul]
  · simp [hab]

omit [∀ t, Fintype (X t)] [∀ t, DecidableEq (X t)] in
/-- **The Koszul cocycle**: moving by `σ` and then by `τ` is moving by `τ * σ`. -/
theorem koszulExp_mul (w w' : Fin n → Fin m) (σ τ : Perm (Fin n))
    (hw : ∀ i, w' i = w (σ⁻¹ i)) (x : PosIdx X w) :
    koszulExp X deg w (τ * σ) x =
      koszulExp X deg w σ x + koszulExp X deg w' τ (permIdx X w w' σ hw x) := by
  set f : Fin n → Fin n → ZMod 2 := fun a b => deg _ (x a) * deg _ (x b) with hf
  have e2 : koszulExp X deg w' τ (permIdx X w w' σ hw x) =
      ∑ a, ∑ b, if σ a < σ b ∧ τ (σ b) < τ (σ a) then f a b else 0 := by
    set d : Fin n → ZMod 2 := fun i => deg _ (x i) with hd
    have hp : ∀ i, deg _ (permIdx X w w' σ hw x i) = d (σ⁻¹ i) := fun i =>
      deg_cast X deg (hw i).symm _
    unfold koszulExp
    simp only [hp]
    rw [← Equiv.sum_comp σ]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Equiv.sum_comp σ]
    simp only [Perm.inv_def, Equiv.symm_apply_apply]
    simp only [hf, hd]
  have e1 : koszulExp X deg w (τ * σ) x =
      ∑ a, ∑ b, if a < b ∧ τ (σ b) < τ (σ a) then f a b else 0 := rfl
  have e0 : koszulExp X deg w σ x = ∑ a, ∑ b, if a < b ∧ σ b < σ a then f a b else 0 := rfl
  have key := sum_pairs_eq_zero
    (fun a b => (if a < b ∧ τ (σ b) < τ (σ a) then 1 else 0) +
      (if a < b ∧ σ b < σ a then 1 else 0) + (if σ a < σ b ∧ τ (σ b) < τ (σ a) then 1 else 0)) f
    (fun a b => by simp only [hf]; ring) (fun a => by simp)
    (fun a b hab => by
      have hs : σ a ≠ σ b := fun h => hab (σ.injective h)
      have ht : τ (σ a) ≠ τ (σ b) := fun h => hs (τ.injective h)
      have h2 : (1 : ZMod 2) + 1 = 0 := by decide
      rcases lt_or_gt_of_ne hab with h₁ | h₁ <;> rcases lt_or_gt_of_ne hs with h₂ | h₂ <;>
        rcases lt_or_gt_of_ne ht with h₃ | h₃ <;>
        simp [h₁, h₂, h₃, not_lt.mpr h₁.le, not_lt.mpr h₂.le, not_lt.mpr h₃.le, h2])
  simp only [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul] at key
  rw [e1, e0, e2]
  rw [add_assoc] at key
  rw [eq_neg_of_add_eq_zero_left key, ZMod.neg_eq_self_mod_two]

omit [∀ t, Fintype (X t)] in
/-- The entries of the signed permutation matrix are the Koszul signs. -/
theorem permMat_apply (w w' : Fin n → Fin m) (σ : Perm (Fin n))
    (hw : ∀ i, w' i = w (σ⁻¹ i)) (y : PosIdx X w') (x : PosIdx X w) :
    permMat X deg w w' σ hw y x =
      if y = permIdx X w w' σ hw x then sgn ℂ (koszulExp X deg w σ x) else 0 := rfl

omit [∀ t, Fintype (X t)] [∀ t, DecidableEq (X t)] in
/-- The permutation indices compose. -/
theorem permIdx_mul (w w' w'' : Fin n → Fin m) (σ τ : Perm (Fin n))
    (h₁ : ∀ i, w' i = w (σ⁻¹ i)) (h₂ : ∀ i, w'' i = w' (τ⁻¹ i)) (x : PosIdx X w) :
    permIdx X w' w'' τ h₂ (permIdx X w w' σ h₁ x) =
      permIdx X w w'' (τ * σ) (fun i => (h₂ i).trans (h₁ _)) x := by
  funext i
  simp only [permIdx, cast_cast]
  rfl

/-- **Graded place permutations are multiplicative.** -/
theorem permMat_mul (w w' w'' : Fin n → Fin m) (σ τ : Perm (Fin n))
    (h₁ : ∀ i, w' i = w (σ⁻¹ i)) (h₂ : ∀ i, w'' i = w' (τ⁻¹ i)) :
    permMat X deg w' w'' τ h₂ * permMat X deg w w' σ h₁ =
      permMat X deg w w'' (τ * σ) (fun i => (h₂ i).trans (h₁ _)) := by
  ext y x
  rw [Matrix.mul_apply, Finset.sum_eq_single (permIdx X w w' σ h₁ x)]
  · simp only [permMat_apply, ite_true, permIdx_mul, koszulExp_mul X deg w w' σ τ h₁, sgn_add]
    split_ifs <;> ring
  · intro z _ hz
    simp [permMat_apply, hz]
  · simp

end SymPlGH.Evaluation.Odd.Record
