module

public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.SlotAlgebra
public import SymPlGH.Decision.Spaces.Pair.UnitaryMatrices

/-!
# The site identifications on a word of sites

Theorem 15.22.

For a site split `Z` and a word `w` of sites, the vectors of the word go to the factor word by
`V w = ⊗_p W_{w_p}^*` (`transportMat`), read through the splitting of index tuples of a
concatenated word (`appEquiv`).

* `transportMat_unitary`: `V` is unitary.
* `transportMat_conj`: `V (embedH w p e x) V^*` is `x ↦ W^* x W` placed on the slots of the site at
  `p`, with the `e`-th power of the grading on the slots of the earlier sites (`liftC`).
* `liftC_embedH`: placed so, a graded embedding at the slot `j` of the site is the graded embedding
  at the position `p · width + j` of the factor word.
* `transport_eq_mat`: the coordinates of the refinement are the entries of `V`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace Structure

namespace SlotAlg

open Matrix
open scoped Kronecker
open PlanarCounting.Statement (ExactFieldPresentation)
open GradedDensity (SpinIdx idxList tot)
open ShiftClock (gradPow gradPow_mul gradPow_zero)

variable {S : SiteAlphabet}

/-! ### Concatenated words -/

/-- The index tuple of a concatenated word, split in two. -/
def splitIdx : ∀ (u₁ u₂ : List (Fin S.types)), SpinIdx S (u₁ ++ u₂) → SpinIdx S u₁ × SpinIdx S u₂
  | [], _, y => ((), y)
  | _ :: u₁, u₂, y => ((y.1, (splitIdx u₁ u₂ y.2).1), (splitIdx u₁ u₂ y.2).2)

/-- Two index tuples joined. -/
def joinIdx : ∀ (u₁ u₂ : List (Fin S.types)), SpinIdx S u₁ → SpinIdx S u₂ → SpinIdx S (u₁ ++ u₂)
  | [], _, _, b => b
  | _ :: u₁, u₂, a, b => (a.1, joinIdx u₁ u₂ a.2 b)

/-- Splitting a joined index returns the parts. -/
theorem splitIdx_joinIdx : ∀ (u₁ u₂ : List (Fin S.types)) (a : SpinIdx S u₁) (b : SpinIdx S u₂),
    splitIdx u₁ u₂ (joinIdx u₁ u₂ a b) = (a, b)
  | [], _, _, _ => rfl
  | _ :: u₁, u₂, a, b => by
    simp only [splitIdx, joinIdx, splitIdx_joinIdx u₁ u₂ a.2 b]

/-- Joining the split of an index returns it. -/
theorem joinIdx_splitIdx : ∀ (u₁ u₂ : List (Fin S.types)) (y : SpinIdx S (u₁ ++ u₂)),
    joinIdx u₁ u₂ (splitIdx u₁ u₂ y).1 (splitIdx u₁ u₂ y).2 = y
  | [], _, _ => rfl
  | _ :: u₁, u₂, y => by
    show (y.1, joinIdx u₁ u₂ (splitIdx u₁ u₂ y.2).1 (splitIdx u₁ u₂ y.2).2) = y
    rw [joinIdx_splitIdx u₁ u₂ y.2]
    rfl

/-- The splitting of index tuples as an equivalence. -/
def appEquiv (u₁ u₂ : List (Fin S.types)) : SpinIdx S (u₁ ++ u₂) ≃ SpinIdx S u₁ × SpinIdx S u₂ where
  toFun := splitIdx u₁ u₂
  invFun p := joinIdx u₁ u₂ p.1 p.2
  left_inv y := joinIdx_splitIdx u₁ u₂ y
  right_inv p := by simp [splitIdx_joinIdx]

/-- The entries of an index of a concatenated word are those of its two parts. -/
theorem idxList_splitIdx : ∀ (u₁ u₂ : List (Fin S.types)) (y : SpinIdx S (u₁ ++ u₂)),
    idxList y = idxList (splitIdx u₁ u₂ y).1 ++ idxList (splitIdx u₁ u₂ y).2
  | [], _, _ => rfl
  | _ :: u₁, u₂, y => by
    simp only [splitIdx, idxList, List.cons_append, idxList_splitIdx u₁ u₂ y.2]

/-- The total parity of an index is the sum of the total parities of its parts. -/
theorem tot_splitIdx : ∀ (u₁ u₂ : List (Fin S.types)) (y : SpinIdx S (u₁ ++ u₂)),
    tot y = tot (splitIdx u₁ u₂ y).1 + tot (splitIdx u₁ u₂ y).2
  | [], _, _ => by simp [splitIdx, tot]
  | _ :: u₁, u₂, y => by
    simp only [splitIdx, tot, tot_splitIdx u₁ u₂ y.2, add_assoc]

/-- The index list of a spin index has the length of the word. -/
theorem length_idxList : ∀ {u : List (Fin S.types)} (a : SpinIdx S u), (idxList a).length = u.length
  | [], _ => rfl
  | _ :: _, a => by simp [idxList, length_idxList a.2]

/-- The index list map is injective. -/
theorem idxList_injective : ∀ {u : List (Fin S.types)} {a b : SpinIdx S u}, idxList a = idxList b → a = b
  | [], _, _, _ => rfl
  | _ :: _, _, _, h => by
    simp only [idxList, List.cons.injEq] at h
    exact Prod.ext (Fin.ext h.1) (idxList_injective h.2)

/-- The `e`-th power of the grading of a word. -/
def gradW (u : List (Fin S.types)) (e : ZMod 2) : Matrix (SpinIdx S u) (SpinIdx S u) ℂ :=
  diagonal fun a => Algebra.Super.sgn (e * tot a)

/-- The grading power of the empty word is the identity. -/
theorem gradW_nil (e : ZMod 2) : gradW ([] : List (Fin S.types)) e = 1 := by
  ext a b; simp [gradW, tot, Algebra.Super.sgn_zero, Matrix.one_apply]

/-- The grading power of `f :: u` is the Kronecker product of the grading powers. -/
theorem gradW_cons (f : Fin S.types) (u : List (Fin S.types)) (e : ZMod 2) :
    gradW (f :: u) e = gradPow f e ⊗ₖ gradW u e := by
  ext ⟨a, a'⟩ ⟨b, b'⟩
  rw [kronecker_apply]
  simp only [gradW, gradPow, diagonal_apply, tot]
  by_cases h1 : a = b
  · by_cases h2 : a' = b'
    · subst h1; subst h2; simp [mul_add, Algebra.Super.sgn_add]
    · simp [h2]
  · simp [h1]

/-- On a concatenation, a graded embedding in the first part. -/
theorem embedH_append_left (e : ZMod 2) (y : ℕ → ℕ → ℂ) :
    ∀ (u₁ u₂ : List (Fin S.types)) (j : ℕ), j < u₁.length →
      embedH (u₁ ++ u₂) j e y =
        (embedH u₁ j e y ⊗ₖ (1 : Matrix (SpinIdx S u₂) (SpinIdx S u₂) ℂ)).submatrix
          (appEquiv u₁ u₂) (appEquiv u₁ u₂)
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | f :: u₁, u₂, 0, _ => by
    ext ⟨a, a'⟩ ⟨b, b'⟩
    simp only [submatrix_apply, kronecker_apply, appEquiv, Equiv.coe_fn_mk, splitIdx]
    change embedH (f :: (u₁ ++ u₂)) 0 e y (a, a') (b, b') = _
    rw [embedH_cons_zero', embedH_cons_zero', kronecker_apply, kronecker_apply, Matrix.one_apply,
      Matrix.one_apply, Matrix.one_apply]
    have hiff : a' = b' ↔ (splitIdx u₁ u₂ a').1 = (splitIdx u₁ u₂ b').1 ∧
        (splitIdx u₁ u₂ a').2 = (splitIdx u₁ u₂ b').2 := by
      constructor
      · rintro rfl; exact ⟨rfl, rfl⟩
      · rintro ⟨h1, h2⟩
        rw [← joinIdx_splitIdx u₁ u₂ a', ← joinIdx_splitIdx u₁ u₂ b', h1, h2]
    have key : (if a' = b' then (1 : ℂ) else 0) =
        (if (splitIdx u₁ u₂ a').1 = (splitIdx u₁ u₂ b').1 then 1 else 0) *
          (if (splitIdx u₁ u₂ a').2 = (splitIdx u₁ u₂ b').2 then 1 else 0) := by
      by_cases h1 : (splitIdx u₁ u₂ a').1 = (splitIdx u₁ u₂ b').1 <;>
        by_cases h2 : (splitIdx u₁ u₂ a').2 = (splitIdx u₁ u₂ b').2 <;> simp [h1, h2, hiff]
    rw [key]; ring
  | f :: u₁, u₂, j + 1, hj => by
    ext ⟨a, a'⟩ ⟨b, b'⟩
    simp only [submatrix_apply, kronecker_apply, appEquiv, Equiv.coe_fn_mk, splitIdx]
    change embedH (f :: (u₁ ++ u₂)) (j + 1) e y (a, a') (b, b') = _
    rw [embedH_cons_succ', embedH_cons_succ', kronecker_apply, kronecker_apply,
      embedH_append_left e y u₁ u₂ j (by simpa using hj)]
    simp only [submatrix_apply, kroneckerMap_apply, appEquiv, Equiv.coe_fn_mk]
    ring

/-- On a concatenation, a graded embedding in the second part carries the grading of the first. -/
theorem embedH_append_right (e : ZMod 2) (y : ℕ → ℕ → ℂ) :
    ∀ (u₁ u₂ : List (Fin S.types)) (j : ℕ),
      embedH (u₁ ++ u₂) (u₁.length + j) e y =
        (gradW u₁ e ⊗ₖ embedH u₂ j e y).submatrix (appEquiv u₁ u₂) (appEquiv u₁ u₂)
  | [], u₂, j => by
    ext a b
    simp only [submatrix_apply, kronecker_apply, appEquiv, Equiv.coe_fn_mk, splitIdx, gradW_nil,
      one_apply_eq, one_mul, List.length_nil, zero_add]
    rfl
  | f :: u₁, u₂, j => by
    ext ⟨a, a'⟩ ⟨b, b'⟩
    simp only [submatrix_apply, kronecker_apply, appEquiv, Equiv.coe_fn_mk, splitIdx]
    have hl : (f :: u₁).length + j = (u₁.length + j) + 1 := by simp; omega
    change embedH (f :: (u₁ ++ u₂)) ((f :: u₁).length + j) e y (a, a') (b, b') = _
    rw [hl, embedH_cons_succ', kronecker_apply, embedH_append_right e y u₁ u₂ j, gradW_cons,
      kronecker_apply]
    simp only [submatrix_apply, kroneckerMap_apply, appEquiv, Equiv.coe_fn_mk]
    ring

/-! ### The transport matrix of a site split -/

/-- Conjugation by a row-reindexed matrix is the reindexed conjugation. -/
theorem conj_submatrix {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq X]
    [DecidableEq Y] (σ : X ≃ Y) (K : Matrix Y Z ℂ) (A : Matrix Z Z ℂ) :
    K.submatrix σ id * A * (K.submatrix σ id)ᴴ = (K * A * Kᴴ).submatrix σ σ := by
  ext a b
  simp only [submatrix_apply, Matrix.mul_apply, conjTranspose_apply, id]

/-- A row-reindexed unitary is unitary. -/
theorem unitary_submatrix {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq X]
    [DecidableEq Y] [DecidableEq Z] (σ : X ≃ Y) (K : Matrix Y Z ℂ) (h1 : Kᴴ * K = 1)
    (h2 : K * Kᴴ = 1) :
    (K.submatrix σ id)ᴴ * K.submatrix σ id = 1 ∧ K.submatrix σ id * (K.submatrix σ id)ᴴ = 1 :=
  SymPlGH.Decision.Spaces.Pair.unitary_submatrix ⟨h1, h2⟩ σ

variable {L : ExactFieldPresentation} {conj : L.K →+* L.K} {C : ActualCollection L S conj}
  {F : ∀ t, SiteFactorization C t}

/-- The slot word of a site of a site split. -/
abbrev fac (Z : SiteSplit C F) (t : Fin S.types) : List (Fin Z.S'.types) := List.ofFn (Z.factor t)

/-- The factor word of a word of sites. -/
def fw (Z : SiteSplit C F) : List (Fin S.types) → List (Fin Z.S'.types)
  | [] => []
  | t :: w => fac Z t ++ fw Z w

/-- The factor word is the factor word of the refinement. -/
theorem fw_eq (Z : SiteSplit C F) : ∀ w : List (Fin S.types), fw Z w = Z.refinement.factorWord w
  | [] => rfl
  | t :: w => by
    rw [fw, fw_eq Z w]
    simp [Refinement.factorWord, Refinement.factors, SiteSplit.refinement]

/-- The splitting of the index tuples of the factor word of `t :: w`. -/
def consEquiv (Z : SiteSplit C F) (t : Fin S.types) (w : List (Fin S.types)) :
    SpinIdx Z.S' (fw Z (t :: w)) ≃ SpinIdx Z.S' (fac Z t) × SpinIdx Z.S' (fw Z w) :=
  appEquiv (fac Z t) (fw Z w)

/-- The factor list of a site has length `width`. -/
theorem length_fac (Z : SiteSplit C F) (t : Fin S.types) : (fac Z t).length = Z.width := by
  simp [fac]

/-- A graded embedding in the first letter of a factor word is the embedding in that letter
    tensored with the identity. -/
theorem embedH_fw_left (Z : SiteSplit C F) (t : Fin S.types) (w : List (Fin S.types)) (e : ZMod 2)
    (y : ℕ → ℕ → ℂ) (j : ℕ) (hj : j < Z.width) :
    embedH (fw Z (t :: w)) j e y =
      (embedH (fac Z t) j e y ⊗ₖ (1 : Matrix (SpinIdx Z.S' (fw Z w)) (SpinIdx Z.S' (fw Z w)) ℂ)).submatrix
        (consEquiv Z t w) (consEquiv Z t w) :=
  embedH_append_left e y (fac Z t) (fw Z w) j (by rw [length_fac]; exact hj)

/-- A graded embedding in a later letter of a factor word is the grading power of the first letter
    tensored with the embedding. -/
theorem embedH_fw_right (Z : SiteSplit C F) (t : Fin S.types) (w : List (Fin S.types)) (e : ZMod 2)
    (y : ℕ → ℕ → ℂ) (j : ℕ) :
    embedH (fw Z (t :: w)) (Z.width + j) e y =
      (gradW (fac Z t) e ⊗ₖ embedH (fw Z w) j e y).submatrix (consEquiv Z t w) (consEquiv Z t w) := by
  have := embedH_append_right e y (fac Z t) (fw Z w) j
  rw [length_fac] at this
  exact this

/-- **The transport of vectors** from a word of sites to its factor word: `⊗_p W_{w_p}^*`. -/
def transportMat (Z : SiteSplit C F) : ∀ w : List (Fin S.types),
    Matrix (SpinIdx Z.S' (fw Z w)) (SpinIdx S w) ℂ
  | [] => fun _ _ => 1
  | t :: w => ((Z.W t)ᴴ ⊗ₖ transportMat Z w).submatrix (consEquiv Z t w) id

/-- **The transport matrix is unitary.** -/
theorem transportMat_unitary (Z : SiteSplit C F) : ∀ w : List (Fin S.types),
    (transportMat Z w)ᴴ * transportMat Z w = 1 ∧ transportMat Z w * (transportMat Z w)ᴴ = 1
  | [] => by
    have u1 : Unique (SpinIdx Z.S' (fw Z [])) := ⟨⟨()⟩, fun _ => rfl⟩
    have u2 : Unique (SpinIdx S []) := ⟨⟨()⟩, fun _ => rfl⟩
    constructor
    · ext a b
      rw [Subsingleton.elim a b, one_apply_eq]
      show ∑ y : SpinIdx Z.S' (fw Z []), star (1 : ℂ) * 1 = 1
      simp
    · ext a b
      rw [Subsingleton.elim a b, one_apply_eq]
      show ∑ y : SpinIdx S [], (1 : ℂ) * star 1 = 1
      simp
  | t :: w => by
    obtain ⟨h1, h2⟩ := transportMat_unitary Z w
    refine unitary_submatrix (consEquiv Z t w) _ ?_ ?_
    · rw [conjTranspose_kronecker, ← mul_kronecker_mul, conjTranspose_conjTranspose, h1,
        (Z.unitary t).2, one_kronecker_one]
    · rw [conjTranspose_kronecker, ← mul_kronecker_mul, conjTranspose_conjTranspose, h2,
        (Z.unitary t).1, one_kronecker_one]

/-- The grading of a site carried by the identification: the grading of its slots. -/
theorem W_conj_gradPow (Z : SiteSplit C F) (t : Fin S.types) (e : ZMod 2) :
    (Z.W t)ᴴ * gradPow t e * Z.W t = gradW (fac Z t) e := by
  have key : (Z.W t)ᴴ * gradPow t e = gradW (fac Z t) e * (Z.W t)ᴴ := by
    ext y a
    simp only [Matrix.mul_apply, conjTranspose_apply, gradPow, gradW, diagonal_apply, mul_ite, mul_zero,
      ite_mul, zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    by_cases h : Z.W t a y = 0
    · simp [h]
    · rw [Z.even t a y h]; ring
  rw [key, Matrix.mul_assoc, (Z.unitary t).1, Matrix.mul_one]

/-- **The transport of a graded embedding at a site**: if `W^* x W` is the graded embedding at the
slot `j` of the site, the transported operator is the graded embedding at the position
`p · width + j` of the factor word. -/
theorem transportMat_conj (Z : SiteSplit C F) (e : ZMod 2) (y : ℕ → ℕ → ℂ) (j : ℕ)
    (hj : j < Z.width) :
    ∀ (w : List (Fin S.types)) (p : ℕ) (hp : p < w.length) (x : SiteMat S w[p]),
      (Z.W w[p])ᴴ * x * Z.W w[p] = embedH (fac Z w[p]) j e y →
      transportMat Z w * embedH w p e (natMat x) * (transportMat Z w)ᴴ =
        embedH (fw Z w) (p * Z.width + j) e y
  | [], _, hp, _, _ => absurd hp (Nat.not_lt_zero _)
  | t :: w, 0, _, x, h => by
    revert x
    change ∀ x : SiteMat S t, (Z.W t)ᴴ * x * Z.W t = embedH (fac Z t) j e y →
      transportMat Z (t :: w) * embedH (t :: w) 0 e (natMat x) * (transportMat Z (t :: w))ᴴ =
        embedH (fw Z (t :: w)) (0 * Z.width + j) e y
    intro x h'
    have h0 : embedH (t :: w) 0 e (natMat x) = x ⊗ₖ (1 : Matrix (SpinIdx S w) (SpinIdx S w) ℂ) :=
      ShiftClock.embedH_cons_zero t w e x
    rw [h0]
    refine (conj_submatrix (consEquiv Z t w) _ _).trans ?_
    rw [zero_mul, zero_add, embedH_fw_left Z t w e y j hj, conjTranspose_kronecker,
      ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, (transportMat_unitary Z w).2,
      conjTranspose_conjTranspose, h']
  | t :: w, p + 1, hp, x, h => by
    have ih := transportMat_conj Z e y j hj w p (Nat.lt_of_succ_lt_succ hp) x h
    rw [ShiftClock.embedH_cons_succ]
    refine (conj_submatrix (consEquiv Z t w) _ _).trans ?_
    rw [show (p + 1) * Z.width + j = Z.width + (p * Z.width + j) by ring,
      embedH_fw_right Z t w e y, conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul,
      conjTranspose_conjTranspose, W_conj_gradPow, ih]

/-! ### The coordinates of the refinement -/

/-- The isomorphism of the refinement at a spin index is the conjugate entry of `W`. -/
theorem iso_idxList (Z : SiteSplit C F) (t : Fin S.types) (a : Fin (S.spin t))
    (b : SpinIdx Z.S' (fac Z t)) :
    Z.refinement.iso t a (idxList b) = star (Z.W t a b) := by
  simp only [SiteSplit.refinement]
  rw [Finset.sum_eq_single b]
  · simp
  · intro b' _ hb'
    simp only [ite_eq_right_iff]
    intro h
    exact absurd (idxList_injective h) hb'
  · simp

/-- **The coordinates of the refinement are the entries of the transport matrix.** -/
theorem transport_eq_mat (Z : SiteSplit C F) : ∀ (w : List (Fin S.types)) (a : SpinIdx S w)
    (y : SpinIdx Z.S' (fw Z w)),
    Z.refinement.transport w (idxList a) (idxList y) = transportMat Z w y a
  | [], a, y => by simp [Refinement.transport, transportMat, idxList]
  | t :: w, a, y => by
    have hy : idxList (w := fw Z (t :: w)) y =
        idxList (splitIdx (fac Z t) (fw Z w) y).1 ++ idxList (splitIdx (fac Z t) (fw Z w) y).2 :=
      idxList_splitIdx (fac Z t) (fw Z w) y
    have hl := length_idxList (splitIdx (fac Z t) (fw Z w) y).1
    rw [length_fac] at hl
    have hw : Z.refinement.width = Z.width := rfl
    change Z.refinement.transport (t :: w) (a.1.val :: idxList a.2) (idxList y) = _
    simp only [Refinement.transport, a.1.isLt, ↓reduceDIte]
    rw [hy, hw, List.take_left' hl, List.drop_left' hl, transport_eq_mat Z w a.2, iso_idxList]
    rfl

end SlotAlg

end Structure

end SymPlGH.Evaluation.Odd.Overlap
