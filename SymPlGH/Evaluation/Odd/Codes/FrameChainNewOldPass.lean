module

public import SymPlGH.Evaluation.Odd.Codes.FrameChainOldPass
public import SymPlGH.Evaluation.Odd.Codes.FrobCoproductPass

/-!
# The new codes pass the earlier slots of a column through the last two slots (Theorem 13.16,
Lemma 13.19 and Section 15)

Section 13 (every code passes the unit of a COPY code), Lemma 15.17 (the crossings of the
new codes with the old codes are the inverses of the old passages).

A new code crosses an old code by the inverse of the passage of the old code through it; the unit of the old code
passes literally, so the rows of the blocks sum to the identity (`sum_mix_block`). Hence the new codes pass the earlier
slots of a column through the labels of the last two slots literally (`tupCol_hom_new`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Codes

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

namespace FrameChain

open SymPlGH.Evaluation.Frames FrobCodeFamily CopyFrame

variable {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
  (F : CodeFamily σ) (G : FrobCodeFamily τ) (M : FrobMixedCrossing F.toFrob G)
  {Y : Type} [Fintype Y] [DecidableEq Y] {H : Type}

/-- **A new code passes the unit of an old code**: the rows of the blocks of its crossing with the old code sum to the
identity of the code. -/
theorem sum_mix_block (t : τ) (c : σ) (j b : (G.code t).H) (u : F.X c) :
    ∑ u₀, passageBlock ((F.toFrob.sum G M).T (Sum.inr t) (Sum.inl c)) j b u u₀ = if j = b then 1 else 0 := by
  set A := M.mix c t
  have hU : A * ((F.toFrob.code c).η ⊗ₖ (1 : Matrix (G.code t).H (G.code t).H ℂ)) =
      ((1 : Matrix (G.code t).H (G.code t).H ℂ) ⊗ₖ (F.toFrob.code c).η) * unitCarrierPassage (H := (G.code t).H) :=
    (M.laws c t).unit
  have hiso : Aᴴ * A = 1 := (M.laws c t).iso
  have hU2 : Aᴴ * ((1 : Matrix (G.code t).H (G.code t).H ℂ) ⊗ₖ (F.toFrob.code c).η) =
      ((F.toFrob.code c).η ⊗ₖ (1 : Matrix (G.code t).H (G.code t).H ℂ)) *
        (unitCarrierPassage (H := (G.code t).H))ᴴ := by
    have e : Aᴴ * ((1 : Matrix (G.code t).H (G.code t).H ℂ) ⊗ₖ (F.toFrob.code c).η) *
        (unitCarrierPassage (H := (G.code t).H) * (unitCarrierPassage (H := (G.code t).H))ᴴ) =
        ((F.toFrob.code c).η ⊗ₖ (1 : Matrix (G.code t).H (G.code t).H ℂ)) *
          (unitCarrierPassage (H := (G.code t).H))ᴴ := by
      rw [← Matrix.mul_assoc, Matrix.mul_assoc Aᴴ, ← hU, ← Matrix.mul_assoc, hiso, Matrix.one_mul]
    rwa [unitCarrierPassage_mul_conjTranspose, Matrix.mul_one] at e
  have e := congrFun (congrFun hU2 (u, j)) (b, ())
  have hη : ∀ x y, (F.toFrob.code c).η x y = 1 := fun _ _ => rfl
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, hη,
    unitCarrierPassage, conjTranspose_apply, submatrix_apply, mul_one, one_mul, ite_mul, zero_mul, mul_ite,
    mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, star_one, star_zero] at e
  show ∑ u₀, Aᴴ (u, j) (b, u₀) = _
  have h2 : (F.toFrob.code c).η u PUnit.unit = 1 := rfl
  simp only [h2] at e
  simpa [eq_comm] using e

/-- Summing the mixed passage blocks against a constant gives the diagonal indicator. -/
theorem sum_mix_block_mul (t : τ) (c : σ) (j b : (G.code t).H) (u : F.X c) (x : ℂ) :
    ∑ u₀, passageBlock ((F.toFrob.sum G M).T (Sum.inr t) (Sum.inl c)) j b u u₀ * x = if j = b then x else 0 := by
  rw [← Finset.sum_mul, sum_mix_block F G M t c j b u]
  split_ifs <;> simp


/-- **The new codes pass the earlier slots of a column through the last two slots literally** (Section 13, the units
of the COPY codes pass): a passage condition of the new codes for the column on the old word of the last two slots
beside a carrier holds on the whole old word. -/
theorem tupCol_hom_new (W : (F.toFrob.sum G M).Carrier Y) (t : τ) : ∀ {n : ℕ} (sort : Fin (n + 2) → σ)
    (r : Matrix (F.Tup (Fine.lastTwo sort) × Y) ((F.toFrob.sum G M).code (Sum.inr t)).H ℂ),
    (∀ (t' : τ) (a b : (G.code t').H), passageBlock ((((F.toFrob.sum G M).codeWordCarrier
        (oldWord τ (Fine.lastTwo sort))).tensor W).pass (Sum.inr t')) a b * tupCol F G M (Fine.lastTwo sort) r =
      tupCol F G M (Fine.lastTwo sort) r * passageBlock ((F.toFrob.sum G M).T (Sum.inr t') (Sum.inr t)) a b) →
    ∀ (t' : τ) (a b : (G.code t').H),
      passageBlock ((((F.toFrob.sum G M).codeWordCarrier (oldWord τ sort)).tensor W).pass
        (Sum.inr t')) a b * tupCol F G M sort r =
      tupCol F G M sort r * passageBlock ((F.toFrob.sum G M).T (Sum.inr t') (Sum.inr t)) a b
  | 0, _, _, hbase => hbase
  | n + 1, sort, r, hbase => by
    intro t' a b
    have ih := tupCol_hom_new W t (n := n) (Fine.slotTail sort) r hbase t' a b
    ext ⟨⟨u, p'⟩, y⟩ h
    have e := congrFun (congrFun ih (p', y)) h
    rw [Matrix.mul_apply] at e ⊢
    refine Eq.trans ?_ e
    set Aw := ((F.toFrob.sum G M).codeWordCarrier (oldWord τ (Fine.slotTail sort))) with hAw
    have hb1 : ∀ (u₀ : F.X (sort 0)) (p₀ : (F.toFrob.sum G M).word (oldWord τ (Fine.slotTail sort))) (y₀ : Y),
        passageBlock ((((F.toFrob.sum G M).codeWordCarrier (oldWord τ sort)).tensor W).pass (Sum.inr t')) a b
          ((u, p'), y) ((u₀, p₀), y₀) =
        ∑ k, (∑ j, passageBlock ((F.toFrob.sum G M).T (Sum.inr t') (Sum.inl (sort 0))) j b u u₀ *
          passageBlock (Aw.pass (Sum.inr t')) k j p' p₀) *
          passageBlock (W.pass (Sum.inr t')) a k y y₀ := by
      intro u₀ p₀ y₀
      erw [Carrier.tensor_pass_block_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      erw [Carrier.tensor_pass_block_apply]
      rfl
    have hb2 : ∀ (p₀ : (F.toFrob.sum G M).word (oldWord τ (Fine.slotTail sort))) (y₀ : Y),
        passageBlock ((Aw.tensor W).pass (Sum.inr t')) a b (p', y) (p₀, y₀) =
          ∑ k, passageBlock (Aw.pass (Sum.inr t')) k b p' p₀ * passageBlock (W.pass (Sum.inr t')) a k y y₀ :=
      fun p₀ y₀ => Carrier.tensor_pass_block_apply _ _ _ _ _ _ _ _ _
    have htc : ∀ (u₀ : F.X (sort 0)) (p₀ : (F.toFrob.sum G M).word (oldWord τ (Fine.slotTail sort))) (y₀ : Y),
        tupCol F G M sort r ((u₀, p₀), y₀) h = tupCol F G M (Fine.slotTail sort) r (p₀, y₀) h := fun _ _ _ => rfl
    calc ∑ x : (F.toFrob.sum G M).word (oldWord τ sort) × Y,
          passageBlock ((((F.toFrob.sum G M).codeWordCarrier (oldWord τ sort)).tensor W).pass (Sum.inr t')) a b
            ((u, p'), y) x * tupCol F G M sort r x h
        = ∑ u₀ : F.X (sort 0), ∑ p₀, ∑ y₀,
            passageBlock ((((F.toFrob.sum G M).codeWordCarrier (oldWord τ sort)).tensor W).pass (Sum.inr t')) a b
              ((u, p'), y) ((u₀, p₀), y₀) * tupCol F G M sort r ((u₀, p₀), y₀) h := by
          rw [Fintype.sum_prod_type]
          exact Fintype.sum_prod_type _
      _ = ∑ p₀, ∑ y₀, ∑ k, passageBlock (Aw.pass (Sum.inr t')) k b p' p₀ * passageBlock (W.pass (Sum.inr t')) a k y y₀ *
            tupCol F G M (Fine.slotTail sort) r (p₀, y₀) h := by
          simp only [hb1, htc]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p₀ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y₀ _ => ?_
          simp only [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_comm]
          refine (Finset.sum_eq_single b (fun j _ hj => by
            rw [← Finset.sum_mul, ← Finset.sum_mul]
            erw [sum_mix_block_mul F G M t' (sort 0) j b u]
            simp [hj]) (fun h => absurd (Finset.mem_univ _) h)).trans ?_
          rw [← Finset.sum_mul, ← Finset.sum_mul]
          erw [sum_mix_block_mul F G M t' (sort 0) b b u]
          simp
      _ = _ := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun p₀ _ => Finset.sum_congr rfl fun y₀ _ => ?_
          rw [hb2, Finset.sum_mul]

end FrameChain

end SymPlGH.Evaluation.Odd.Codes
