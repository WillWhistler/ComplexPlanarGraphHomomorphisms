module

public import SymPlGH.Evaluation.Odd.Structure.OuterAdjoinedPassage
public import SymPlGH.Evaluation.Odd.Record.CodePartNatural

/-!
# The merges are natural for a carrier crossing the pairs (Lemmas 15.17 and 13.19)

The merges are made one pair at a time (Lemma 15.17), and the passages through a
carrier are natural for the products and units (Lemma 13.19).

* `sum5_reorder`: five finite sums, reordered;
* `merge_cross_algebra` (function algebra): from `(mᴴ ⊗ 1) succ(Π, S)ᴴ = Πᴴ (1 ⊗ mᴴ)` with `Π` unitary, **the pairs
  crossing the carrier back, then merged, are the carrier crossing the merged frame after the merge, conjugated by the
  carrier crossing the old frame**;
* `mergeCoordOn_cross_apply`: the same for the merges in the coordinates and the passage of a carrier through the frame
  with the pairs (`adjoinedPass_merge`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
open scoped Kronecker

/-- Five finite sums, reordered. -/
alias sum5_reorder := SymPlGH.Evaluation.Odd.Record.codePart_sum5

/-- If `Piᴴ * Pi = 1` and the cable relation `h1` holds, the sum over `G` of `star (m (b, G) a₁) *
    star (S (h, g) (G, h'))` is the sum over `a₂`, `b'`, `h''` of `star (Pi (h'', a₂) (a₁, h')) *
    star (m (b', g) a₂) * Pi (h'', b') (b, h)`. -/
theorem merge_cross_algebra {Y K Z : Type} [Fintype Y] [DecidableEq Y] [Fintype K] [DecidableEq K] [Fintype Z]
    [DecidableEq Z] (Pi : Matrix (Y × K) (K × Y) ℂ) (S : Matrix (Y × Z) (Z × Y) ℂ) (m : Matrix (K × Z) K ℂ)
    (hPi : Piᴴ * Pi = 1)
    (h1 : (mᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * (successiveCablePassage Pi S)ᴴ = Piᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ mᴴ))
    (b a₁ : K) (h' h : Y) (g : Z) :
    ∑ G : Z, star (m (b, G) a₁) * star (S (h, g) (G, h')) =
      ∑ a₂ : K, ∑ b' : K, ∑ h'' : Y, star (Pi (h'', a₂) (a₁, h')) * star (m (b', g) a₂) * Pi (h'', b') (b, h) := by
  have hL : ∀ y k, ((mᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * (successiveCablePassage Pi S)ᴴ) (a₁, h') (y, (k, g)) =
      ∑ k' : K, ∑ G : Z, ∑ x : Y, star (m (k', G) a₁) * (star (Pi (y, k) (k', x)) * star (S (x, g) (G, h'))) := by
    intro y k
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k' _ => Finset.sum_congr rfl fun G _ => ?_
    rw [Finset.sum_eq_single h' (fun y' _ hy => by
      simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hy)]) (by simp)]
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, ite_true, mul_one, Matrix.conjTranspose_apply,
      successiveCablePassage, passageBlock, Matrix.mul_apply, star_sum, star_mul', Finset.mul_sum]
  have hR : ∀ y k, (Piᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ mᴴ)) (a₁, h') (y, (k, g)) =
      ∑ a₂ : K, star (Pi (y, a₂) (a₁, h')) * star (m (k, g) a₂) := by
    intro y k
    rw [Matrix.mul_apply, Fintype.sum_prod_type,
      Finset.sum_eq_single y (fun y' _ hy => Finset.sum_eq_zero fun a₂ _ => by simp [Matrix.one_apply_ne hy])
        (by simp)]
    simp [Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply]
  have hP : ∀ (k' : K) (x : Y), ∑ y : Y, ∑ k : K, star (Pi (y, k) (k', x)) * Pi (y, k) (b, h) =
      if k' = b ∧ x = h then 1 else 0 := by
    intro k' x
    have e := congrFun (congrFun hPi (k', x)) (b, h)
    rw [Matrix.mul_apply, Fintype.sum_prod_type] at e
    simp only [Matrix.conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq] at e
    exact e
  have key : ∑ y : Y, ∑ k : K, ((mᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * (successiveCablePassage Pi S)ᴴ) (a₁, h') (y, (k, g)) *
      Pi (y, k) (b, h) = ∑ y : Y, ∑ k : K, (Piᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ mᴴ)) (a₁, h') (y, (k, g)) *
      Pi (y, k) (b, h) := by rw [h1]
  simp only [hL, hR] at key
  have lhs : ∑ y : Y, ∑ k : K, (∑ k' : K, ∑ G : Z, ∑ x : Y, star (m (k', G) a₁) *
      (star (Pi (y, k) (k', x)) * star (S (x, g) (G, h')))) * Pi (y, k) (b, h) =
      ∑ G : Z, star (m (b, G) a₁) * star (S (h, g) (G, h')) := by
    have e1 : ∀ y k, (∑ k' : K, ∑ G : Z, ∑ x : Y, star (m (k', G) a₁) *
        (star (Pi (y, k) (k', x)) * star (S (x, g) (G, h')))) * Pi (y, k) (b, h) =
        ∑ k' : K, ∑ G : Z, ∑ x : Y, star (m (k', G) a₁) * star (S (x, g) (G, h')) *
          (star (Pi (y, k) (k', x)) * Pi (y, k) (b, h)) := by
      intro y k
      simp only [Finset.sum_mul]
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
      ring
    simp only [e1]
    rw [sum5_reorder]
    simp only [← Finset.mul_sum, hP, mul_ite, mul_one, mul_zero, ite_and]
    rw [Finset.sum_eq_single b (fun k' _ hk => by simp [hk]) (by simp)]
    refine Finset.sum_congr rfl fun G _ => ?_
    simp
  have rhs : ∑ y : Y, ∑ k : K, (∑ a₂ : K, star (Pi (y, a₂) (a₁, h')) * star (m (k, g) a₂)) * Pi (y, k) (b, h) =
      ∑ a₂ : K, ∑ b' : K, ∑ h'' : Y, star (Pi (h'', a₂) (a₁, h')) * star (m (b', g) a₂) * Pi (h'', b') (b, h) := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    calc ∑ k : K, ∑ y : Y, ∑ a₂ : K, star (Pi (y, a₂) (a₁, h')) * star (m (k, g) a₂) * Pi (y, k) (b, h)
        = ∑ k : K, ∑ a₂ : K, ∑ y : Y, star (Pi (y, a₂) (a₁, h')) * star (m (k, g) a₂) * Pi (y, k) (b, h) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [← lhs, key, rhs]

section Cross

variable (F : CodeFamily Bool) (O : OuterOpening F) {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y)

/-- **The merges are natural for a carrier crossing the pairs**: the pairs crossing back the carrier `Y`, then merged
at `c`, are the carrier crossing the old frame back after the merge, conjugated by the carrier crossing the old
frame. -/
theorem mergeCoordOn_cross_apply (p : ℕ) (c : Fin p → PositionPair F O) (b a₁ : Fin O.k) (h' h : Y)
    (g : Fin p → F.X false × F.X true) :
    ∑ G : Fin p → F.X false × F.X true, star (mergeCoordOn F O p c (b, G) a₁) *
        star (Codes.slotPairsPass P p (h, g) (G, h')) =
      ∑ a₂ : Fin O.k, ∑ b' : Fin O.k, ∑ h'' : Y, star (F.compPass P O.sort O.res.ι (h'', a₂) (a₁, h')) *
        star (mergeCoordOn F O p c (b', g) a₂) * F.compPass P O.sort O.res.ι (h'', b') (b, h) := by
  have hm := congrArg Matrix.conjTranspose (adjoinedPass_merge F O P p c)
  rw [adjoinedPass_eq_successive, conjTranspose_mul, conjTranspose_mul, conjTranspose_kronecker,
    conjTranspose_kronecker, conjTranspose_one] at hm
  exact merge_cross_algebra _ _ _ (compPass_old_unitary F O P).1 hm b a₁ h' h g

end Cross

end SymPlGH.Evaluation.Odd
