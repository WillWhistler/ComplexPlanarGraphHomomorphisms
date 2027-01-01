module

public import SymPlGH.Hardness.Ordinary.ChartAssemblyProof

@[expose] public section

attribute [local simp] Function.swap

/-!
# Words of residual matrices on `F`-labels (Section 38)

See Lemma 38.5. Identities for words of matrices
(`wordProd`): words of sums of scaled matrices are sums over words
(`wordProd_sum_smul`), words of transposes are transposed reversed words
(`wordProd_transpose`), and words commute with ring maps (`wordProd_map`).
The residual matrix `R_a` placed on `F`-labels from the outer label `i(a)` to
`j(a)` (`rTil`) has words whose trace is the residual trace of the word on
matching words and zero otherwise (`trace_wordProd_rTil`).
-/

noncomputable section

namespace SymPlGH.Hardness.Ordinary

open SymPlGH.Assembly PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open CompilerFactorization
open scoped BigOperators Matrix Classical

section Words

variable {ι n R : Type} [Fintype n] [DecidableEq n] [CommRing R]

/-- The word product of `a :: x` is `T a` times the word product of `x`. -/
theorem wordProd_fin_cons (T : ι → Matrix n n R) : ∀ (k : ℕ) (a : ι) (x : Fin k → ι),
    wordProd T (k + 1) (Fin.cons a x) = T a * wordProd T k x
  | 0, a, x => by simp [wordProd]
  | k + 1, a, x => by
    have e : (fun t : Fin (k + 1) => (Fin.cons a x : Fin (k + 2) → ι) (Fin.castSucc t)) =
        Fin.cons a (fun t => x (Fin.castSucc t)) := by
      funext t
      refine Fin.cases ?_ (fun i => ?_) t
      · rfl
      · simp [Fin.cons_succ]
    have hl : (Fin.cons a x : Fin (k + 2) → ι) (Fin.last (k + 1)) = x (Fin.last k) := by
      rw [show (Fin.last (k + 1)) = (Fin.last k).succ from rfl, Fin.cons_succ]
    show wordProd T (k + 1) (fun t => (Fin.cons a x : Fin (k + 2) → ι) (Fin.castSucc t)) *
      T ((Fin.cons a x : Fin (k + 2) → ι) (Fin.last (k + 1))) = _
    rw [e, hl, wordProd_fin_cons T k a, Matrix.mul_assoc]
    rfl

/-- The word product of a reindexed family is the word product of the reindexed word. -/
theorem wordProd_comp {ι' : Type} (T : ι → Matrix n n R) (f : ι' → ι) :
    ∀ (k : ℕ) (w : Fin k → ι'), wordProd (fun a => T (f a)) k w = wordProd T k (fun i => f (w i))
  | 0, _ => rfl
  | k + 1, w => by
    simp only [wordProd]
    rw [wordProd_comp T f k]

/-- **Words of transposes** are the transposes of the reversed words. -/
theorem wordProd_transpose (T : ι → Matrix n n R) :
    ∀ (k : ℕ) (w : Fin k → ι), wordProd (fun a => (T a).transpose) k w =
      (wordProd T k (fun i => w (Fin.rev i))).transpose
  | 0, _ => by simp [wordProd]
  | k + 1, w => by
    have e : (fun i : Fin (k + 1) => w (Fin.rev i)) =
        Fin.cons (w (Fin.last k)) (fun i : Fin k => w (Fin.rev i).castSucc) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · simp only [Fin.cons_succ]
        congr 1
        ext
        simp [Fin.val_rev]
    rw [e, wordProd_fin_cons, Matrix.transpose_mul]
    simp only [wordProd]
    rw [wordProd_transpose T k]

/-- A ring homomorphism commutes with word products of matrices. -/
theorem wordProd_map {L : Type} [CommRing L] (φ : R →+* L) (T : ι → Matrix n n R) :
    ∀ (k : ℕ) (w : Fin k → ι), wordProd (fun a => (T a).map φ) k w = (wordProd T k w).map φ
  | 0, _ => by simp [wordProd]
  | k + 1, w => by
    simp only [wordProd]
    rw [wordProd_map φ T k, Matrix.map_mul]

/-- **Words of sums of scaled matrices** are sums over words. -/
theorem wordProd_sum_smul {β κ : Type} [Fintype κ] (c : κ → β → R) (T : κ → Matrix n n R) :
    ∀ (k : ℕ) (blk : Fin k → β),
      wordProd (fun b => ∑ i, c i b • T i) k blk =
        ∑ w : Fin k → κ, (∏ j, c (w j) (blk j)) • wordProd T k w
  | 0, blk => by simp [wordProd]
  | k + 1, blk => by
    simp only [wordProd]
    rw [wordProd_sum_smul c T k, Finset.sum_mul_sum]
    symm
    rw [← (Fin.snocEquiv fun _ => κ).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun a _ => ?_
    simp only [Fin.snocEquiv, Equiv.coe_fn_mk, Fin.snoc_castSucc, Fin.snoc_last, Fin.prod_univ_castSucc,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    first | refine congrArg (fun t => t • _) ?_ | congr 1
    exact mul_comm _ _

end Words

section Embedding

variable {K : Type} [Field K] {h s : ℕ}

/-- The inclusion of the residual labels at the outer label `i` into the `F`-labels. -/
def fEmb (i : Fin h) : Matrix (Fin h × Fin s) (Fin s) K := fun x p => if x = (i, p) then 1 else 0

/-- The `F`-embeddings satisfy `(fEmb i)ᵀ · fEmb j = 1` for `i = j` and `0` otherwise. -/
theorem fEmb_gram (i j : Fin h) :
    (fEmb (K := K) (s := s) i).transpose * fEmb (K := K) (s := s) j = if i = j then 1 else 0 := by
  ext p p'
  simp only [Matrix.mul_apply, Matrix.transpose_apply, fEmb, ite_mul, one_mul, zero_mul]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Prod.mk.injEq]
  by_cases hij : i = j <;> by_cases hp : p = p' <;> simp [hij, hp, Matrix.one_apply]

end Embedding

section Residual

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}
  {C : SeparatedChart P L X} {M : Matrix (Fin L.order) (Fin L.order) P.field.K}
  (F : CompilerFactorization C M)

/-- The residual matrix of a tag on `F`-labels, from `i(a)` to `j(a)`. -/
def rTil (a : F.Tag) : Matrix (Fin C.h × Fin C.s) (Fin C.h × Fin C.s) F.K' :=
  fEmb (K := F.K') (s := C.s) (F.outLabel a) * F.R a *
    (fEmb (K := F.K') (s := C.s) (F.inLabel a)).transpose

/-- The matching factors along a word, without the closing one, as `0` or `1`. -/
def chainOne (k : ℕ) (w : Fin (k + 1) → F.Tag) : F.K' :=
  ∏ t : Fin k, if F.inLabel (w t.castSucc) = F.outLabel (w t.succ) then 1 else 0

/-- The word product of the lifted residual matrices is the F-embedding of the residual word
    product. -/
theorem wordProd_rTil : ∀ (k : ℕ) (w : Fin (k + 1) → F.Tag), wordProd (rTil F) (k + 1) w =
    fEmb (K := F.K') (s := C.s) (F.outLabel (w 0)) * (chainOne F k w • wordProd F.R (k + 1) w) *
      (fEmb (K := F.K') (s := C.s) (F.inLabel (w (Fin.last k)))).transpose
  | 0, w => by
    simp [wordProd, chainOne, rTil]
  | k + 1, w => by
    rw [wordProd, wordProd_rTil k (fun t => w t.castSucc)]
    simp only [wordProd, rTil, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (fEmb (K := F.K') (s := C.s) (F.inLabel (w (Fin.last k).castSucc))).transpose,
      fEmb_gram (F.inLabel (w (Fin.last k).castSucc)) (F.outLabel (w (Fin.last (k + 1))))]
    have hc : chainOne F (k + 1) w = chainOne F k (fun t => w t.castSucc) *
        (if F.inLabel (w (Fin.last k).castSucc) = F.outLabel (w (Fin.last (k + 1))) then 1 else 0) := by
      simp only [chainOne]
      rw [Fin.prod_univ_castSucc]
      rfl
    rw [hc]
    by_cases hm : F.inLabel (w (Fin.last k).castSucc) = F.outLabel (w (Fin.last (k + 1)))
    · simp only [hm, ↓reduceIte, mul_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        Matrix.mul_assoc, Fin.castSucc_zero]
    · simp [hm]

/-- A tag word is matching exactly when consecutive tags agree on their in and out labels
    cyclically. -/
theorem matching_iff (k : ℕ) (w : Fin (k + 1) → F.Tag) :
    F.Matching w ↔ F.inLabel (w (Fin.last k)) = F.outLabel (w 0) ∧
      ∀ t : Fin k, F.inLabel (w t.castSucc) = F.outLabel (w t.succ) := by
  constructor
  · intro hm
    refine ⟨hm _ _ (by simp), fun t => hm _ _ ?_⟩
    simp only [Fin.val_castSucc, Fin.val_succ]
    rw [Nat.mod_eq_of_lt (by omega)]
  · rintro ⟨h1, h2⟩ t t' ht
    by_cases hlast : t.val = k
    · have : t = Fin.last k := Fin.ext hlast
      subst this
      have : t' = 0 := Fin.ext (by rw [ht]; simp)
      subst this
      exact h1
    · have hlt : t.val < k := lt_of_le_of_ne (Nat.lt_succ_iff.mp t.isLt) hlast
      have e1 : t = (⟨t.val, hlt⟩ : Fin k).castSucc := Fin.ext rfl
      have e2 : t' = (⟨t.val, hlt⟩ : Fin k).succ := Fin.ext (by
        rw [ht, Fin.val_succ, Nat.mod_eq_of_lt (by omega)])
      rw [e1, e2]
      exact h2 _

/-- **The trace of a word of residual matrices on `F`-labels.** -/
theorem trace_wordProd_rTil (k : ℕ) (w : Fin (k + 1) → F.Tag) :
    Matrix.trace (wordProd (rTil F) (k + 1) w) =
      if F.Matching w then Matrix.trace (wordProd F.R (k + 1) w) else 0 := by
  rw [wordProd_rTil, Matrix.trace_mul_comm, ← Matrix.mul_assoc, fEmb_gram, matching_iff]
  by_cases h1 : F.inLabel (w (Fin.last k)) = F.outLabel (w 0)
  · by_cases h2 : ∀ t : Fin k, F.inLabel (w t.castSucc) = F.outLabel (w t.succ)
    · have hc : chainOne F k w = 1 := Finset.prod_eq_one fun t _ => by simp [h2 t]
      simp [h1, h2, hc]
    · push Not at h2
      obtain ⟨t, ht⟩ := h2
      have hc : chainOne F k w = 0 := Finset.prod_eq_zero (Finset.mem_univ t) (by simp [ht])
      simp only [h1, ↓reduceIte, Matrix.one_mul, hc, zero_smul, Matrix.trace_zero]
      rw [ite_eq_right_iff.mpr]
      intro h; exact absurd (h.2 t) ht
  · simp [h1]

end Residual

end SymPlGH.Hardness.Ordinary
