module

public import SymPlGH.Evaluation.Odd.Codes.WordOldPass
public import SymPlGH.Evaluation.Odd.Fine.PairOpenedSlots

/-!
# The passages of the old codes on columns of the last two slots (Theorem 13.16, Lemma 13.19 and Section 15)

Section 13 (the crossings are natural for the code diagrams; every code passes the unit of a COPY
code), Lemma 13.19 (the passage of a code through a tensor of carriers is the successive passage) and Lemma 15.17.

* `Carrier.tensor_pass_block_apply`: the blocks of the passage through a tensor of carriers;
* `codeWordCarrier_block_diag`, `codeWordCarrier_tensor_block_diag`: a code diagram of a word commutes with the
  blocks of the passage of every code through the word, also beside a carrier (`codeWordCable_natural` at a word
  of one letter);
* `FrameChain.tupCol`: a column on the points of the old word beside a carrier, through the labels of the last two
  slots; `FrameChain.tupCol_hom`: the old codes pass the earlier slots of such a column literally (the units of the
  COPY codes pass, `CodeFamily.unitFlip`), so a passage condition at the last two slots holds on the whole old word.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Codes

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

namespace FrobCodeFamily

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {X Y : Type} [Fintype X] [DecidableEq X]
  [Fintype Y] [DecidableEq Y]

/-- **The blocks of the passage of a code through a tensor of carriers.** -/
theorem Carrier.tensor_pass_block_apply (V : F.Carrier X) (V' : F.Carrier Y) (s : σ) (o i : (F.code s).H) (x x' : X)
    (y y' : Y) :
    passageBlock ((V.tensor V').pass s) o i (x, y) (x', y') =
      ∑ h, passageBlock (V.pass s) h i x x' * passageBlock (V'.pass s) o h y y' := by
  rw [Carrier.tensor_pass, passageBlock_successiveCarrierPassage, Matrix.sum_apply]
  rfl

variable (F)

/-- **A code diagram of a word commutes with the blocks of the passage of every code through the word**, for codes
on their whole spaces. -/
theorem codeWordCarrier_block_diag (hc : ∀ s, (F.code s).P = 1) (w : List σ) (D : (⟨w⟩ : F.Diag) ⟶ ⟨w⟩) (s : σ)
    (a b : (F.code s).H) :
    passageBlock ((F.codeWordCarrier w).pass s) a b * mat D = mat D * passageBlock ((F.codeWordCarrier w).pass s) a b
    := by
  have e := F.codeWordCable_natural hc [s] D
  have hb := (matrixCarrierNaturality_iff_block _ _ _).mp e ((a, ()) : F.word [s]) ((b, ()) : F.word [s])
  have h1 : passageBlock ((F.codeWordCarrier w).cable []) () () = 1 := Carrier.cable_nil_block _ _ _
  have h2 : passageBlock ((F.codeWordCarrier w).cable [s]) ((a, ()) : F.word [s]) ((b, ()) : F.word [s]) =
      passageBlock ((F.codeWordCarrier w).pass s) a b :=
    (Carrier.cable_cons_block (F.codeWordCarrier w) s [] a b () ()).trans (by rw [h1, Matrix.mul_one])
  rw [h2] at hb
  exact hb

/-- **A code diagram of a word beside a carrier commutes with the blocks of the passage of every code**, for codes on
their whole spaces. -/
theorem codeWordCarrier_tensor_block_diag (hc : ∀ s, (F.code s).P = 1) (w : List σ) (D : (⟨w⟩ : F.Diag) ⟶ ⟨w⟩)
    (W : F.Carrier Y) (s : σ) (a b : (F.code s).H) :
    passageBlock (((F.codeWordCarrier w).tensor W).pass s) a b * (mat D ⊗ₖ (1 : Matrix Y Y ℂ)) =
      (mat D ⊗ₖ (1 : Matrix Y Y ℂ)) * passageBlock (((F.codeWordCarrier w).tensor W).pass s) a b := by
  rw [Carrier.tensor_pass, passageBlock_successiveCarrierPassage, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
    F.codeWordCarrier_block_diag hc w D s h b]

end FrobCodeFamily

namespace FrameChain

open SymPlGH.Evaluation.Frames FrobCodeFamily CopyFrame

variable {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
  (F : CodeFamily σ) (G : FrobCodeFamily τ) (M : FrobMixedCrossing F.toFrob G)
  {Y : Type} [Fintype Y] [DecidableEq Y] {H : Type}

/-- **A column on the points of the old word beside a carrier through the labels of the last two slots.** -/
def tupCol {n : ℕ} (sort : Fin (n + 2) → σ) (r : Matrix (F.Tup (Fine.lastTwo sort) × Y) H ℂ) :
    Matrix ((F.toFrob.sum G M).word (oldWord τ sort) × Y) H ℂ :=
  Matrix.of fun py h => r (Fine.cellTup F sort (tupWord F G M sort py.1), py.2) h

/-- Every old code passes the unit of an old code: the rows of its blocks sum to the identity of the points. -/
theorem sum_cross_block (s c : σ) (a b : F.X s) (u : F.X c) :
    ∑ u₀, passageBlock (F.cross s c) a b u u₀ = if a = b then 1 else 0 := by
  have e := congrFun (F.unitFlip s c a b) u
  simp only [Matrix.mulVec, dotProduct, mul_one] at e
  rw [e]
  split_ifs <;> rfl

/-- **The old codes pass the earlier slots of a column through the last two slots literally** (Section 13, the units
of the COPY codes pass): a passage condition of the old codes for the column on the old word of the last two slots
beside a carrier holds on the whole old word. -/
theorem tupCol_hom (W : (F.toFrob.sum G M).Carrier Y) (t : τ) : ∀ {n : ℕ} (sort : Fin (n + 2) → σ)
    (r : Matrix (F.Tup (Fine.lastTwo sort) × Y) ((F.toFrob.sum G M).code (Sum.inr t)).H ℂ),
    (∀ (s : σ) (a b : F.X s), passageBlock ((((F.toFrob.sum G M).codeWordCarrier
        (oldWord τ (Fine.lastTwo sort))).tensor W).pass (Sum.inl s)) a b * tupCol F G M (Fine.lastTwo sort) r =
      tupCol F G M (Fine.lastTwo sort) r * passageBlock ((F.toFrob.sum G M).T (Sum.inl s) (Sum.inr t)) a b) →
    ∀ (s : σ) (a b : F.X s), passageBlock ((((F.toFrob.sum G M).codeWordCarrier (oldWord τ sort)).tensor W).pass
        (Sum.inl s)) a b * tupCol F G M sort r =
      tupCol F G M sort r * passageBlock ((F.toFrob.sum G M).T (Sum.inl s) (Sum.inr t)) a b
  | 0, _, _, hbase => hbase
  | n + 1, sort, r, hbase => by
    intro s a b
    have ih := tupCol_hom W t (n := n) (Fine.slotTail sort) r hbase s a b
    ext ⟨⟨u, p'⟩, y⟩ h
    have e := congrFun (congrFun ih (p', y)) h
    rw [Matrix.mul_apply] at e ⊢
    refine Eq.trans ?_ e
    set Aw := ((F.toFrob.sum G M).codeWordCarrier (oldWord τ (Fine.slotTail sort))) with hAw
    have hb1 : ∀ (u₀ : F.X (sort 0)) (p₀ : (F.toFrob.sum G M).word (oldWord τ (Fine.slotTail sort))) (y₀ : Y),
        passageBlock ((((F.toFrob.sum G M).codeWordCarrier (oldWord τ sort)).tensor W).pass (Sum.inl s)) a b
          ((u, p'), y) ((u₀, p₀), y₀) =
        ∑ k, (∑ j, passageBlock (F.cross s (sort 0)) j b u u₀ * passageBlock (Aw.pass (Sum.inl s)) k j p' p₀) *
          passageBlock (W.pass (Sum.inl s)) a k y y₀ := by
      intro u₀ p₀ y₀
      erw [Carrier.tensor_pass_block_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      erw [Carrier.tensor_pass_block_apply]
      rfl
    have hb2 : ∀ (p₀ : (F.toFrob.sum G M).word (oldWord τ (Fine.slotTail sort))) (y₀ : Y),
        passageBlock ((Aw.tensor W).pass (Sum.inl s)) a b (p', y) (p₀, y₀) =
          ∑ k, passageBlock (Aw.pass (Sum.inl s)) k b p' p₀ * passageBlock (W.pass (Sum.inl s)) a k y y₀ :=
      fun p₀ y₀ => Carrier.tensor_pass_block_apply _ _ _ _ _ _ _ _ _
    have htc : ∀ (u₀ : F.X (sort 0)) (p₀ : (F.toFrob.sum G M).word (oldWord τ (Fine.slotTail sort))) (y₀ : Y),
        tupCol F G M sort r ((u₀, p₀), y₀) h = tupCol F G M (Fine.slotTail sort) r (p₀, y₀) h := fun _ _ _ => rfl
    calc ∑ x : (F.toFrob.sum G M).word (oldWord τ sort) × Y,
          passageBlock ((((F.toFrob.sum G M).codeWordCarrier (oldWord τ sort)).tensor W).pass (Sum.inl s)) a b
            ((u, p'), y) x * tupCol F G M sort r x h
        = ∑ u₀ : F.X (sort 0), ∑ p₀, ∑ y₀,
            passageBlock ((((F.toFrob.sum G M).codeWordCarrier (oldWord τ sort)).tensor W).pass (Sum.inl s)) a b
              ((u, p'), y) ((u₀, p₀), y₀) * tupCol F G M sort r ((u₀, p₀), y₀) h := by
          rw [Fintype.sum_prod_type]
          exact Fintype.sum_prod_type _
      _ = ∑ p₀, ∑ y₀, ∑ k, passageBlock (Aw.pass (Sum.inl s)) k b p' p₀ * passageBlock (W.pass (Sum.inl s)) a k y y₀ *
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
          rw [Finset.sum_eq_single b (fun j _ hj => by
            simp only [← Finset.sum_mul]
            erw [sum_cross_block F s (sort 0) j b u]
            simp [hj]) (by simp)]
          simp only [← Finset.sum_mul]
          erw [sum_cross_block F s (sort 0) b b u]
          simp
      _ = _ := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun p₀ _ => Finset.sum_congr rfl fun y₀ _ => ?_
          rw [hb2, Finset.sum_mul]

end FrameChain

end SymPlGH.Evaluation.Odd.Codes
