module

public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedBundlePattern
public import SymPlGH.Evaluation.Odd.Structure.OuterAdjoinedTailRight
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedMergeNatural

/-!
# The frame passage of elements constant on appended slots (Lemmas 13.19 and 15.17)

Lemma 13.19 (the passage through a word is the successive passage through its letters), Lemma 15.17.

* `strand_framePassage_appendedConst`: **the frame passage moves an element constant on the appended slots as the frame
  passage of the first slots moves it**: the appended slots pass the unit;
* `strand_framePassage_adjoinedTailConst`: the same for the elements of the frame with `pB + pD` pairs that do not
  depend on the last pairs;
* `framePassage_elem_tailPattern`: **the pattern of the first pairs passes the frame passage of the frame with all the
  pairs literally**;
* `FrameChain.PassCarried.mul_of`: two elements passing as their images, whose product has the product of the images
  as its image, have a product passing as its image.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd SymPlGH.CopyPartition
open SymPlGH.Evaluation.Odd.Opened
open scoped Kronecker

section Append

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ) {Y : Type} [Fintype Y] [DecidableEq Y]
  (P : F.Carrier Y)

/-- **The frame passage moves an element constant on the appended slots as the frame passage of the first slots moves
it** (Lemma 13.19): the cable through the appended slots is the cable through the first slots times the cable through
the appended ones, whose row sums are the identity. -/
theorem strand_framePassage_appendedConst {Pn : ℕ} (t : Fin Pn → σ) {N : ℕ} (s : Fin N → σ) (v : F.Tup s → ℂ)
    (y₁ y₃ : Y) :
    strandBlock (F.framePassage P (CodeFamily.appendSort t s)) y₁ y₃ *ᵥ F.appendedConst t s v =
      F.appendedConst t s (strandBlock (F.framePassage P s) y₁ y₃ *ᵥ v) := by
  funext z
  obtain ⟨⟨zs, zt⟩, rfl⟩ := (F.tupJoinEquiv t s).surjective z
  have hrow := cableBlocks_rowSum (fun i => P.pass (t i)) (fun i => (P.magic (t i)).rowSum) zt
  simp only [Matrix.mulVec, dotProduct, strandBlock, CodeFamily.appendedConst]
  change ∑ x, cableBlocks (fun i => P.pass (CodeFamily.appendSort t s i)) (F.tupJoin t s zs zt) x y₁ y₃ *
      v (F.tupSplit t s x).1 = ∑ x, cableBlocks (fun i => P.pass (s i)) (F.tupSplit t s (F.tupJoin t s zs zt)).1 x
        y₁ y₃ * v x
  rw [F.tupSplit_tupJoin, ← (F.tupJoinEquiv t s).sum_comp, Fintype.sum_prod_type]
  simp only [CodeFamily.tupJoinEquiv, Equiv.coe_fn_mk, F.tupSplit_tupJoin, F.cableBlocks_appendSort]
  refine Finset.sum_congr rfl fun xs _ => ?_
  have hB : ∀ y₂, ∑ xt, cableBlocks (fun i => P.pass (t i)) zt xt y₂ y₃ = if y₂ = y₃ then 1 else 0 := fun y₂ => by
    have e := congrFun (congrFun hrow y₂) y₃
    simpa [Matrix.sum_apply, Matrix.one_apply] using e
  rw [← Finset.sum_mul]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
  simp only [Matrix.mul_apply]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, hB, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

end Append

section Tail

variable (F : CodeFamily Bool) (O : OuterOpening F) {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y)

/-- **The frame passage of the frame with `pB + pD` pairs moves an element that does not depend on the last pairs as
the frame passage of the frame with `pB` pairs moves it.** -/
theorem strand_framePassage_adjoinedTailConst {p pB pD : ℕ} (hp : p = pB + pD) (v : F.Tup (adjoinedSort F O pB) → ℂ)
    (y₁ y₃ : Y) :
    strandBlock (F.framePassage P (adjoinedSort F O p)) y₁ y₃ *ᵥ adjoinedTailConst F O hp v =
      adjoinedTailConst F O hp (strandBlock (F.framePassage P (adjoinedSort F O pB)) y₁ y₃ *ᵥ v) := by
  set R := F.tupRenumber (adjoinedSort_add_len F O hp) (adjoinedSort_add_apply F O hp)
  have hA := strand_framePassage_appendedConst F P (pairSorts pD) (adjoinedSort F O pB) v y₁ y₃
  funext z
  have e := congrFun hA (R z)
  simp only [Matrix.mulVec, dotProduct, strandBlock] at e ⊢
  change ∑ x, cableBlocks (fun i => P.pass (adjoinedSort F O p i)) z x y₁ y₃ *
      v (F.tupSplit (pairSorts pD) (adjoinedSort F O pB) (R x)).1 =
    ∑ x, cableBlocks (fun i => P.pass (adjoinedSort F O pB i)) (F.tupSplit (pairSorts pD) (adjoinedSort F O pB) (R z)).1
      x y₁ y₃ * v x
  change ∑ x, cableBlocks (fun i => P.pass (CodeFamily.appendSort (pairSorts pD) (adjoinedSort F O pB) i)) (R z) x
      y₁ y₃ * v (F.tupSplit (pairSorts pD) (adjoinedSort F O pB) x).1 =
    ∑ x, cableBlocks (fun i => P.pass (adjoinedSort F O pB i))
      (F.tupSplit (pairSorts pD) (adjoinedSort F O pB) (R z)).1 x y₁ y₃ * v x at e
  rw [← e, ← R.sum_comp]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [F.cableBlocks_tupRenumber (fun r => P.pass r) (adjoinedSort_add_len F O hp) (adjoinedSort_add_apply F O hp)]

/-- **The pattern of the first pairs passes the frame passage of the frame with all the pairs literally**: it does not
depend on the last pairs and passes the frame passage of the frame with the first pairs literally. -/
theorem framePassage_elem_tailPattern {p pB pD : ℕ} (hp : p = pB + pD) (c : Fin pB → PositionPair F O) (y₁ y₃ : Y) :
    strandBlock (F.framePassage P (adjoinedSort F O p)) y₁ y₃ *ᵥ adjoinedTailConst F O hp (allPairsValue F O pB c) =
      if y₁ = y₃ then adjoinedTailConst F O hp (allPairsValue F O pB c) else 0 := by
  rw [strand_framePassage_adjoinedTailConst, FrameChain.framePassage_elem_pattern]
  split_ifs <;> rfl

end Tail

namespace FrameChain

section PassMul

variable {T H Yc : Type} [Fintype T] [Fintype H] [DecidableEq H] [Fintype Yc] [DecidableEq Yc]
  {prod : (T → ℂ) → (T → ℂ) → (T → ℂ)} {BA : Yc → Yc → Matrix T T ℂ} {φ : (T → ℂ) →ₗ[ℂ] Matrix H H ℂ}
  {BW : Yc → Yc → Matrix H H ℂ}

/-- **Two passing elements whose product has the product of the images as image pass as a product**, when the product
of the moved elements has the product of their images as image, the passage of the source obeying the product law. -/
theorem PassCarried.mul_of {a b : T → ℂ} (hab : φ (prod a b) = φ a * φ b)
    (hmul : ∀ y₁ y₄ y₃, φ (prod (BA y₁ y₄ *ᵥ a) (BA y₄ y₃ *ᵥ b)) = φ (BA y₁ y₄ *ᵥ a) * φ (BA y₄ y₃ *ᵥ b))
    (hprod : ∀ y₁ y₃, BA y₁ y₃ *ᵥ prod a b = ∑ y₄, prod (BA y₁ y₄ *ᵥ a) (BA y₄ y₃ *ᵥ b))
    (ha : PassCarried BA φ BW a) (hb : PassCarried BA φ BW b) : PassCarried BA φ BW (prod a b) := by
  unfold PassCarried at hb
  intro y₁ y₂
  rw [hab, ← Matrix.mul_assoc, ha, Finset.sum_mul]
  simp only [Matrix.mul_assoc, hb, Matrix.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y₄ _ => ?_
  rw [hprod, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y₃ _ => ?_
  rw [hmul, Matrix.mul_assoc]

end PassMul

end FrameChain

end SymPlGH.Evaluation.Odd.Codes
