module

public import SymPlGH.Evaluation.Frames.CompressedPassage

/-!
# The genuine cup of a letter is natural for the compressed passages of a carrier and its mate

Theorem 14.1, Lemma 13.19 (the passage of the reference through a
carrier is the cable of the code passages, restricted to the regular range).

Let `C'` be the mate of a carrier `C` of a code family: its blocks are the transposes of those of
`C`, with input and output exchanged. Then the passage of the compressed frame through the word
`Y ⊗ Y^v`, applied to the genuine cup `Σ_y e_y ⊗ e_y`, is the cup tensored with the identity of the
reference (`sum_compPass_mate`):

    Σ_{y, t} c_C((y₁, t), (u, y)) c_{C'}((y₂, v), (t, y)) = [y₁ = y₂] [u = v].

The cable of the mate is the entrywise conjugate of the cable of `C` with tuples exchanged
(`cableBlocks_mate`), the cable is unitary in columns (`cableBlocks_unitary_col`), and the regular
range commutes with the cable.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Frames

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Opened
open scoped Matrix Kronecker

section CableColumns

variable {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **Unitarity of a cable of magic arrays, adjoint first**: `∑_c B(a, c)ᴴ B(b, c) = [a = b]`. -/
theorem cableBlocks_unitary_adj : ∀ {k : ℕ} {D : Fin k → Type} [∀ i, Fintype (D i)]
    [∀ i, DecidableEq (D i)] (P : ∀ i, Matrix (Y × D i) (D i × Y) ℂ),
    (∀ i, CheckerboardBlockProjections (P i)) →
    ∀ a b, ∑ c, (cableBlocks P a c)ᴴ * cableBlocks P b c = if a = b then 1 else 0
  | 0, D, _, _, P, _, a, b => by
    have uniq : ∀ c : ∀ i : Fin 0, D i, c = a := fun c => funext fun i => i.elim0
    simp [cableBlocks, uniq b]
  | k + 1, D, _, _, P, h, a, b => by
    have ih := cableBlocks_unitary_adj (fun i => P i.succ) (fun i => h i.succ)
      (fun i : Fin k => a i.succ) (fun i : Fin k => b i.succ)
    rw [← (Fin.consEquiv D).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, cableBlocks_succ, Fin.cons_zero, Fin.cons_succ,
      Matrix.conjTranspose_mul, (h 0).hermitian _ _ |>.eq]
    have split : a = b ↔ a 0 = b 0 ∧ (fun i : Fin k => a i.succ) = fun i : Fin k => b i.succ := by
      constructor
      · rintro rfl; exact ⟨rfl, rfl⟩
      · rintro ⟨h0, ht⟩
        funext i
        refine Fin.cases h0 (fun j => ?_) i
        exact congrFun ht j
    have step : ∀ (c₀ : D 0) (c' : ∀ i : Fin k, D i.succ),
        (cableBlocks (fun i => P i.succ) (fun i : Fin k => a i.succ) c')ᴴ * passageBlock (P 0) (a 0) c₀ *
          (passageBlock (P 0) (b 0) c₀ * cableBlocks (fun i => P i.succ) (fun i : Fin k => b i.succ) c') =
        if a 0 = b 0 then (cableBlocks (fun i => P i.succ) (fun i : Fin k => a i.succ) c')ᴴ *
          passageBlock (P 0) (a 0) c₀ * cableBlocks (fun i => P i.succ) (fun i : Fin k => b i.succ) c'
        else 0 := by
      intro c₀ c'
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (passageBlock (P 0) (a 0) c₀), (h 0).columnProduct]
      split_ifs <;> simp
    simp only [step]
    by_cases h0 : a 0 = b 0
    · simp only [h0, ite_true]
      rw [Finset.sum_comm]
      have e : ∀ c' : (∀ i : Fin k, D i.succ), ∑ c₀ : D 0,
          (cableBlocks (fun i => P i.succ) (fun i : Fin k => a i.succ) c')ᴴ * passageBlock (P 0) (b 0) c₀ *
            cableBlocks (fun i => P i.succ) (fun i : Fin k => b i.succ) c' =
          (cableBlocks (fun i => P i.succ) (fun i : Fin k => a i.succ) c')ᴴ *
            cableBlocks (fun i => P i.succ) (fun i : Fin k => b i.succ) c' := by
        intro c'
        rw [← Finset.sum_mul, ← Finset.mul_sum, (h 0).rowSum, Matrix.mul_one]
      simp only [e, ih]
      by_cases ht : (fun i : Fin k => a i.succ) = fun i : Fin k => b i.succ
      · simp [ht, split, h0]
      · simp [ht, split]
    · simp [h0, split]

/-- **The cable of the mate** is the conjugate of the cable with the tuples exchanged, read through
the identification `e` of the coordinates of the dual letter. -/
theorem cableBlocks_mate {Y' : Type} [Fintype Y'] [DecidableEq Y'] (e : Y' ≃ Y) :
    ∀ {k : ℕ} {D : Fin k → Type} [∀ i, Fintype (D i)]
    [∀ i, DecidableEq (D i)] (P : ∀ i, Matrix (Y × D i) (D i × Y) ℂ) (P' : ∀ i, Matrix (Y' × D i) (D i × Y') ℂ),
    (∀ i, CheckerboardBlockProjections (P i)) →
    (∀ i j l, passageBlock (P' i) j l = ((passageBlock (P i) l j)ᵀ).submatrix e e) →
    ∀ a c, cableBlocks P' a c = (((cableBlocks P c a)ᴴ)ᵀ).submatrix e e
  | 0, D, _, _, P, P', _, _, a, c => by
    ext y z
    simp [cableBlocks, Matrix.one_apply]
  | k + 1, D, _, _, P, P', h, mate, a, c => by
    have ih := cableBlocks_mate e (fun i => P i.succ) (fun i => P' i.succ) (fun i => h i.succ)
      (fun i => mate i.succ) (fun i : Fin k => a i.succ) (fun i : Fin k => c i.succ)
    rw [cableBlocks_succ, cableBlocks_succ, ih, mate 0, Matrix.conjTranspose_mul,
      Matrix.transpose_mul, (h 0).hermitian _ _ |>.eq, ← Matrix.submatrix_mul_equiv _ _ _ e]

end CableColumns

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ)
  {Y : Type} [Fintype Y] [DecidableEq Y]

/-- The compressed passage through the mate is the conjugate of the compressed passage, with the
coordinates of the reference exchanged, read through the identification `e` of the dual letter. -/
theorem compPass_mate_entry {Y' : Type} [Fintype Y'] [DecidableEq Y'] (e : Y' ≃ Y) (C : F.Carrier Y)
    (C' : F.Carrier Y')
    (mate : ∀ s j l, passageBlock (C'.pass s) j l = ((passageBlock (C.pass s) l j)ᵀ).submatrix e e)
    {N : ℕ} (sort : Fin N → σ) {k : ℕ} (ι : Matrix (F.Tup sort) (Fin k) ℂ) (y₂ : Y') (v t : Fin k) (y : Y') :
    F.compPass C' sort ι (y₂, v) (t, y) = starRingEnd ℂ (F.compPass C sort ι (e y₂, t) (v, e y)) := by
  rw [F.compPass_apply, F.compPass_apply]
  have hm : ∀ a c, cableBlocks (fun i => C'.pass (sort i)) a c y₂ y =
      starRingEnd ℂ (cableBlocks (fun i => C.pass (sort i)) c a (e y₂) (e y)) := by
    intro a c
    rw [cableBlocks_mate e (fun i => C.pass (sort i)) (fun i => C'.pass (sort i))
      (fun i => C.magic (sort i)) (fun i j l => mate (sort i) j l) a c]
    simp [Matrix.transpose_apply, Matrix.conjTranspose_apply]
  simp only [hm, map_sum, map_mul, RCLike.star_def, Complex.conj_conj]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- A fourfold finite sum can be reordered from `a, b, c, d` to `c, d, b, a`. -/
theorem sum4_perm {A B C D M : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [AddCommMonoid M]
    (f : A → B → C → D → M) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ c, ∑ d, ∑ b, ∑ a, f a b c d := by
  have h1 : ∀ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ c, ∑ d, ∑ b, f a b c d := by
    intro a
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_comm
  simp only [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun d _ => Finset.sum_comm

end SymPlGH.Evaluation.Frames
