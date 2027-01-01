module

public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedPairCarried
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedPresentLeft
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedTailPassage
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedTailInduction

/-!
# The elements of the frame that do not depend on the pairs of the single copies (Section 15)

Lemmas 13.19 and 15.17.

When the points of the new codes are numbered with the points of the bundle codes `B` first (`pB` of them) and the
relative units satisfy `RelLeft` at the bundle codes only (`RelLeftOn … B`), `RelMix` and `RelCross`, every element
`adjoinedTailConst hp v` of the frame that does not depend on the last `pD` pairs:

* `presentCarried_adjoinedTailConst`: is carried by the presentation;
* `adjoinedLift_comm_adjoinedTailConst`: commutes with the lift of a full-power representative;
* `presentLeft_adjoinedTailConst`: has its left multiplication carried to an operator commuting with the right
  multiplications;
* `present_carried_image_tail`, `presentImage_mul_tail`: is carried to its image, multiplicatively;
* `passCarried_adjoinedTailConst`: passes as its image.

With the points of rank `0` numbered first (`Coords.newEnum`), the bundle codes being those of rank `0`:

* `leftMulM_bundle_commute_adjoinedRange`: the pattern of the bundle pairs commutes with the range of the
  coordinates of the frame;
* `merge_natural_bundle`: **the passage of the regular frame is natural for the compression of the range of the merge
  of the bundle pairs at `c_B` beside the identity on the points of the other pairs** (`bundleMergeRange`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames FrobCodeFamily CopyFrame
open SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd
open scoped Matrix Kronecker

namespace FrameChain

variable (F : CodeFamily Bool) {τ : Type} [Fintype τ] [DecidableEq τ] (G : FrobCodeFamily τ)
  (M : FrobMixedCrossing F.toFrob G) (C : (F.toFrob.sum G M).Coords) (O : OuterOpening F)
  {L : Type} {Yl : L → Type} [∀ a, Fintype (Yl a)] [∀ a, DecidableEq (Yl a)] (Pcar : ∀ a, F.Carrier (Yl a))
  {I : τ → Type} [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)] (emb : ∀ t, Matrix (I t) (G.code t).H ℂ)
  (lw : τ → Word L) (eI : ∀ t, I t ≃ (F.X false × F.X true) × Fine.wordTy Yl (lw t))
  (rel : ∀ t, Matrix (G.code t).H (F.X false × F.X true) ℂ)

/-- **The left multiplications by the elements that do not depend on the pairs of the single copies are carried by the
presentation** to operators commuting with the right multiplications (Section 15). -/
theorem presentLeft_adjoinedTailConst {B : τ → Prop} (hRL : RelLeftOn F G emb lw eI rel B)
    (hRC : RelCross F G Pcar emb lw eI rel) (hRM : RelMix F G M rel) {pB pD : ℕ}
    (hp : Fintype.card (Σ t, C.X (Sum.inr t)) = pB + pD)
    (hB : ∀ jj : Fin (Fintype.card (Σ t, C.X (Sum.inr t))), (jj : ℕ) < pB → B (newPoint F G M C jj).1)
    (v : F.Tup (adjoinedSort F O pB) → ℂ) :
    PresentLeft F G M C O Pcar emb lw eI (adjoinedTailConst F O hp v) := by
  refine adjoinedTail_induction F O hp (PresentLeft F G M C O Pcar emb lw eI) (fun k a => ?_)
    presentLeft_unit (fun _ _ => PresentLeft.add) (fun c _ => PresentLeft.smul c)
    (fun _ _ => PresentLeft.mul) v
  rw [adjoinedTailConst_slotPoint]
  by_cases hk : (k : ℕ) < O.n + 2
  · exact presentLeft_old F G M C O Pcar emb lw eI _ hk _
  · obtain ⟨j, ζ, hj, hζ⟩ := slotPoint_pair F O (Fintype.card (Σ t, C.X (Sum.inr t)))
      ⟨k.val, by have := k.isLt; omega⟩ hk
      (cast (congrArg F.X (adjoinedSort_add_eq F O hp k)) a)
    rw [hζ]
    have hjB : (j : ℕ) < pB := by
      have := k.isLt
      simp only at hj
      omega
    exact presentLeft_pairElem F G M C O Pcar emb lw eI (fun t => (G.code t).P * rel t)
      (relLeftOn_proj hRL) (relCross_proj hRC) (relMix_proj hRM)
      (fun t => show (G.code t).P * ((G.code t).P * rel t) = (G.code t).P * rel t by
        rw [← Matrix.mul_assoc, (G.code t).idem]) j (hB j hjB) ζ


variable {Y : Type} [Fintype Y] [DecidableEq Y] {k' : ℕ} (R'' : C.FrameResolution k')
  {c : Matrix (Y × C.frameCode.H) (C.frameCode.H × Y) ℂ} {Jp : Matrix (Fin k' × Y) (Fin k' × Y) ℂ}
  {Gm : Matrix (C.frameCode.H × Y) (C.frameCode.H × Y) ℂ}

/-- **The elements that do not depend on the pairs of the single copies are carried by the presentation.** -/
theorem presentCarried_adjoinedTailConst (hG : Record.FullPowerRep C.fullMul c R''.ι Jp Gm)
    {B : τ → Prop} (hRL : RelLeftOn F G emb lw eI rel B) (hRC : RelCross F G Pcar emb lw eI rel)
    (hRM : RelMix F G M rel) {pB pD : ℕ} (hp : Fintype.card (Σ t, C.X (Sum.inr t)) = pB + pD)
    (hB : ∀ jj : Fin (Fintype.card (Σ t, C.X (Sum.inr t))), (jj : ℕ) < pB → B (newPoint F G M C jj).1)
    (v : F.Tup (adjoinedSort F O pB) → ℂ) :
    PresentCarried F G M C O Pcar emb lw eI Gm (adjoinedTailConst F O hp v) := by
  refine adjoinedTail_induction F O hp (PresentCarried F G M C O Pcar emb lw eI Gm) (fun k a => ?_)
    (presentCarried_unit hG) (fun _ _ => PresentCarried.add) (fun c _ => PresentCarried.smul c)
    (fun _ _ => PresentCarried.mul) v
  rw [adjoinedTailConst_slotPoint]
  by_cases hk : (k : ℕ) < O.n + 2
  · exact presentCarried_old F G M C O Pcar emb lw eI R'' hG _ hk _
  · obtain ⟨j, ζ, hj, hζ⟩ := slotPoint_pair F O (Fintype.card (Σ t, C.X (Sum.inr t)))
      ⟨k.val, by have := k.isLt; omega⟩ hk
      (cast (congrArg F.X (adjoinedSort_add_eq F O hp k)) a)
    rw [hζ]
    have hjB : (j : ℕ) < pB := by
      have := k.isLt
      simp only at hj
      omega
    exact presentCarried_pairElem F G M C O Pcar emb lw eI (fun t => (G.code t).P * rel t) R'' hG
      (relLeftOn_proj hRL) (relCross_proj hRC) (relMix_proj hRM)
      (fun t => show (G.code t).P * ((G.code t).P * rel t) = (G.code t).P * rel t by
        rw [← Matrix.mul_assoc, (G.code t).idem]) j (hB j hjB) ζ

/-- **The lift commutes with the left multiplications by the elements that do not depend on the pairs of the single
copies.** -/
theorem adjoinedLift_comm_adjoinedTailConst (hemb : ∀ t, (emb t)ᴴ * emb t = 1)
    (hG : Record.FullPowerRep C.fullMul c R''.ι Jp Gm)
    {B : τ → Prop} (hRL : RelLeftOn F G emb lw eI rel B) (hRC : RelCross F G Pcar emb lw eI rel)
    (hRM : RelMix F G M rel) {pB pD : ℕ} (hp : Fintype.card (Σ t, C.X (Sum.inr t)) = pB + pD)
    (hB : ∀ jj : Fin (Fintype.card (Σ t, C.X (Sum.inr t))), (jj : ℕ) < pB → B (newPoint F G M C jj).1)
    (v : F.Tup (adjoinedSort F O pB) → ℂ) :
    ((leftMulM (F.frameMul (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t))))) (adjoinedTailConst F O hp v) ⊗ₖ
        (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)) ⊗ₖ
        (1 : Matrix Y Y ℂ)) * adjoinedLift F G M C O Pcar emb lw eI Gm =
      adjoinedLift F G M C O Pcar emb lw eI Gm *
        ((leftMulM (F.frameMul (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t))))) (adjoinedTailConst F O hp v) ⊗ₖ
        (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)) ⊗ₖ
        (1 : Matrix Y Y ℂ)) := by
  obtain ⟨v', hv'⟩ := leftMulM_frameMul_adjoint F G M (adjoinedSort F O pB) v
  obtain ⟨X, h1, hP, hGX⟩ := presentCarried_adjoinedTailConst F G M C O Pcar emb lw eI rel R'' hG hRL hRC hRM hp hB v
  obtain ⟨X', h1', hP', -⟩ := presentCarried_adjoinedTailConst F G M C O Pcar emb lw eI rel R'' hG hRL hRC hRM hp hB v'
  have hadj : (leftMulM (F.frameMul (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))))
      (adjoinedTailConst F O hp v))ᴴ =
      leftMulM (F.frameMul (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t))))) (adjoinedTailConst F O hp v') := by
    rw [leftMulM_adjoinedTailConst, leftMulM_adjoinedTailConst, conjTranspose_submatrix, conjTranspose_kronecker,
      conjTranspose_one, hv']
  have h2 : (leftMulM (F.frameMul (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))))
      (adjoinedTailConst F O hp v) ⊗ₖ
      (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ))ᴴ *
      presentFrame F G M C O Pcar emb lw eI = presentFrame F G M C O Pcar emb lw eI * X' := by
    rw [conjTranspose_kronecker, conjTranspose_one, hadj]
    exact h1'
  unfold adjoinedLift
  exact comm_of_intertwine (presentFrame F G M C O Pcar emb lw eI) (frameDiagMat C (𝟙 _)) X X' _ Gm
    (adjoinedPresent_iso F G M C O Pcar emb lw eI hemb) hP hP' h1 h2 hGX

end FrameChain

namespace FrameChain

section TailPass

variable {F : CodeFamily Bool} {τ : Type} [Fintype τ] [DecidableEq τ] {G : FrobCodeFamily τ}
  {M : FrobMixedCrossing F.toFrob G} {C : (F.toFrob.sum G M).Coords} {O : OuterOpening F}
  {L : Type} {Yl : L → Type} [∀ a, Fintype (Yl a)] [∀ a, DecidableEq (Yl a)] {Pcar : ∀ a, F.Carrier (Yl a)}
  {I : τ → Type} [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)] {emb : ∀ t, Matrix (I t) (G.code t).H ℂ}
  {lw : τ → Word L} {eI : ∀ t, I t ≃ (F.X false × F.X true) × Fine.wordTy Yl (lw t)}
  {rel : ∀ t, Matrix (G.code t).H (F.X false × F.X true) ℂ}
  {Yc : Type} [Fintype Yc] [DecidableEq Yc] (W : (F.toFrob.sum G M).Carrier Yc) (Wc : F.Carrier Yc)

/-- **An element that does not depend on the pairs of the single copies is carried to its image.** -/
theorem present_carried_image_tail (hemb : ∀ t, (emb t)ᴴ * emb t = 1) {B : τ → Prop}
    (hRL : RelLeftOn F G emb lw eI rel B) (hRM : RelMix F G M rel) (hRC : RelCross F G Pcar emb lw eI rel)
    {pB pD : ℕ} (hp : Fintype.card (Σ t, C.X (Sum.inr t)) = pB + pD)
    (hB : ∀ jj : Fin (Fintype.card (Σ t, C.X (Sum.inr t))), (jj : ℕ) < pB → B (newPoint F G M C jj).1)
    (v : F.Tup (adjoinedSort F O pB) → ℂ) :
    (leftMulM (F.frameMul (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t))))) (adjoinedTailConst F O hp v) ⊗ₖ
        (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)) *
        adjoinedPresent F G M C O Pcar emb lw eI =
      adjoinedPresent F G M C O Pcar emb lw eI *
        presentImage F G M C O Pcar emb lw eI (adjoinedTailConst F O hp v) := by
  obtain ⟨kR, ⟨R⟩⟩ := C.exists_frameResolution
  have hG := fullPowerRep_range C.fullMul R.ι R.iso R.fullMul_mul_one_kronecker_range
    R.fullMul_mul_range_kronecker_one
  obtain ⟨X, h1, h2, -⟩ := presentCarried_adjoinedTailConst F G M C O Pcar emb lw eI rel R hG hRL hRC hRM hp hB v
  let X' : Matrix ((F.toFrob.sum G M).word C.frameWord) ((F.toFrob.sum G M).word C.frameWord) ℂ :=
    Matrix.of fun a b => X a b
  have h1' : (leftMulM (F.frameMul (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))))
        (adjoinedTailConst F O hp v) ⊗ₖ
        (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)) *
        adjoinedPresent F G M C O Pcar emb lw eI = adjoinedPresent F G M C O Pcar emb lw eI * X' := h1
  have h2' : (F.toFrob.sum G M).wordProj C.frameWord * X' = X' := h2
  have hX : presentImage F G M C O Pcar emb lw eI (adjoinedTailConst F O hp v) = X' := by
    simp only [presentImage, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Matrix.mul_assoc, h1', ← Matrix.mul_assoc, adjoinedPresent_iso F G M C O Pcar emb lw eI hemb, h2']
  rw [hX]
  exact h1'

/-- The image of a product with an element that does not depend on the pairs of the single copies is the product of
the images. -/
theorem presentImage_mul_tail (hemb : ∀ t, (emb t)ᴴ * emb t = 1) {B : τ → Prop}
    (hRL : RelLeftOn F G emb lw eI rel B) (hRM : RelMix F G M rel) (hRC : RelCross F G Pcar emb lw eI rel)
    {pB pD : ℕ} (hp : Fintype.card (Σ t, C.X (Sum.inr t)) = pB + pD)
    (hB : ∀ jj : Fin (Fintype.card (Σ t, C.X (Sum.inr t))), (jj : ℕ) < pB → B (newPoint F G M C jj).1)
    (a : F.Tup (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))) → ℂ)
    (v : F.Tup (adjoinedSort F O pB) → ℂ) :
    presentImage F G M C O Pcar emb lw eI (F.frameProd _ a (adjoinedTailConst F O hp v)) =
      presentImage F G M C O Pcar emb lw eI a *
        presentImage F G M C O Pcar emb lw eI (adjoinedTailConst F O hp v) := by
  have hb := present_carried_image_tail (C := C) (O := O) (Pcar := Pcar) (lw := lw) (eI := eI) hemb hRL hRM hRC hp
    hB v
  simp only [presentImage, LinearMap.coe_mk, AddHom.coe_mk] at hb ⊢
  rw [leftMulM_frameProd, show (leftMulM (F.frameMul _) a *
      leftMulM (F.frameMul _) (adjoinedTailConst F O hp v)) ⊗ₖ
      (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ) =
      (leftMulM (F.frameMul _) a ⊗ₖ (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw))
        (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)) *
        (leftMulM (F.frameMul _) (adjoinedTailConst F O hp v) ⊗ₖ
        (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)) by
      rw [← mul_kronecker_mul, Matrix.mul_one]]
  rw [Matrix.mul_assoc _ (_ * _), Matrix.mul_assoc _ _ (adjoinedPresent F G M C O Pcar emb lw eI), hb]
  simp only [Matrix.mul_assoc]

/-- **An element that does not depend on the pairs of the single copies passes as its image**
(Lemmas 13.19 and 15.17): the points at the old slots and at the first pairs do, the property is
closed under sums and scalars,
and under products through the product law of both passages, the moved elements again not depending on the last
pairs (`strand_framePassage_adjoinedTailConst`). -/
theorem passCarried_adjoinedTailConst (hemb : ∀ t, (emb t)ᴴ * emb t = 1) {B : τ → Prop}
    (hRL : RelLeftOn F G emb lw eI rel B) (hRM : RelMix F G M rel) (hRC : RelCross F G Pcar emb lw eI rel)
    (hW : ∀ s, W.pass (Sum.inl s) = Wc.pass s)
    (hY : ∀ t, MatrixPassNatural (slotPairPass Wc) (W.pass (Sum.inr t)) (rel t))
    {pB pD : ℕ} (hp : Fintype.card (Σ t, C.X (Sum.inr t)) = pB + pD)
    (hB : ∀ jj : Fin (Fintype.card (Σ t, C.X (Sum.inr t))), (jj : ℕ) < pB → B (newPoint F G M C jj).1)
    (v : F.Tup (adjoinedSort F O pB) → ℂ) :
    PassCarried (strandBlock (F.framePassage Wc (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t))))))
      (presentImage F G M C O Pcar emb lw eI) (strandBlock (W.cable C.frameWord)) (adjoinedTailConst F O hp v) := by
  refine frame_induction F (adjoinedSort F O pB)
    (fun v => PassCarried (strandBlock (F.framePassage Wc (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t))))))
      (presentImage F G M C O Pcar emb lw eI) (strandBlock (W.cable C.frameWord)) (adjoinedTailConst F O hp v))
    (fun k a => ?_) ?_ (fun v w hv hw => hv.add hw) (fun c v hv => hv.smul c) (fun v w hv hw => ?_) v
  · rw [adjoinedTailConst_slotPoint]
    by_cases hk : (k : ℕ) < O.n + 2
    · exact passCarried_old W Wc hemb hW _ hk _
    · refine passCarried_pair W Wc hemb hRL hRM hRC hY _ hk (fun jj hjj => hB jj ?_) _
      have := k.isLt
      simp only at hjj hk
      omega
  · refine passCarried_of_literal (fun y₁ y₃ => framePassage_elem_unit F Wc _ y₁ y₃) fun y₁ y₂ => ?_
    rw [adjoinedTailConst_frameUnit, presentImage_unit hemb]
    exact (matrixPassNatural_iff_strand _ _ _).mp (W.cable_natural (isDiagram_wordProj _ C.frameWord)) y₁ y₂
  · show PassCarried _ _ _ (adjoinedTailConst F O hp (F.frameProd (adjoinedSort F O pB) v w))
    rw [adjoinedTailConst_frameProd]
    refine PassCarried.mul_of (presentImage_mul_tail hemb hRL hRM hRC hp hB _ w) (fun y₁ y₄ y₃ => ?_)
      (fun y₁ y₃ => framePassage_elem_prod F Wc _ y₁ y₃ _ _) hv hw
    rw [strand_framePassage_adjoinedTailConst F O Wc hp w y₄ y₃]
    exact presentImage_mul_tail hemb hRL hRM hRC hp hB _ _

end TailPass

end FrameChain

section BundleRange

variable (F : CodeFamily Bool) (O : OuterOpening F) {J : Type} [Fintype J] [DecidableEq J] (P : J → Prop)
  [DecidablePred P]

/-- **The range of the merge of the bundle pairs at `c_B`, beside the identity on the points of the other pairs**,
on the functions on all the pairs. -/
def bundleMergeRange (cB : {a // P a} → PositionPair F O) :
    Matrix (Fin O.k × (J → F.X false × F.X true)) (Fin O.k × (J → F.X false × F.X true)) ℂ :=
  ((mergeCoord F O {a // P a} (Fintype.equivFin _) cB * (mergeCoord F O {a // P a} (Fintype.equivFin _) cB)ᴴ) ⊗ₖ
    (1 : Matrix ({a // ¬ P a} → F.X false × F.X true) ({a // ¬ P a} → F.X false × F.X true) ℂ)).submatrix
    (sortedColEquiv P (F.X false × F.X true) O.k) (sortedColEquiv P (F.X false × F.X true) O.k)

/-- **The pattern of the bundle pairs commutes with the range of the coordinates of the frame.** -/
theorem leftMulM_bundle_commute_adjoinedRange (cB : {a // P a} → PositionPair F O) :
    leftMulM (F.frameMul (adjoinedSort F O (Fintype.card J)))
        (adjoinedTailConst F O (card_sorted_add P).symm
          (allPairsValue F O (Fintype.card {a // P a}) (cB ∘ (Fintype.equivFin {a // P a}).symm))) *
        (adjoinedIota F O J (sortedEnum P) * (adjoinedIota F O J (sortedEnum P))ᴴ) =
      adjoinedIota F O J (sortedEnum P) * (adjoinedIota F O J (sortedEnum P))ᴴ *
        leftMulM (F.frameMul (adjoinedSort F O (Fintype.card J)))
          (adjoinedTailConst F O (card_sorted_add P).symm
            (allPairsValue F O (Fintype.card {a // P a}) (cB ∘ (Fintype.equivFin {a // P a}).symm))) := by
  set α := (adjoinedSplit F O (card_sorted_add P).symm).trans ((Equiv.refl _).prodCongr (sortedTailEquiv F P))
  set σ := sortedColEquiv P (F.X false × F.X true) O.k
  have hL : leftMulM (F.frameMul (adjoinedSort F O (Fintype.card J)))
      (adjoinedTailConst F O (card_sorted_add P).symm
        (allPairsValue F O (Fintype.card {a // P a}) (cB ∘ (Fintype.equivFin {a // P a}).symm))) =
      (leftMulM (F.frameMul (adjoinedSort F O (Fintype.card {a // P a})))
        (allPairsValue F O (Fintype.card {a // P a}) (cB ∘ (Fintype.equivFin {a // P a}).symm)) ⊗ₖ
        (1 : Matrix ({a // ¬ P a} → F.X false × F.X true) ({a // ¬ P a} → F.X false × F.X true) ℂ)).submatrix α α := by
    rw [leftMulM_adjoinedTailConst, kron_one_submatrix_trans]
  have hR : adjoinedIota F O J (sortedEnum P) * (adjoinedIota F O J (sortedEnum P))ᴴ =
      ((adjoinedIota F O {a // P a} (Fintype.equivFin _) * (adjoinedIota F O {a // P a} (Fintype.equivFin _))ᴴ) ⊗ₖ
        (1 : Matrix ({a // ¬ P a} → F.X false × F.X true) ({a // ¬ P a} → F.X false × F.X true) ℂ)).submatrix α α := by
    rw [adjoinedIota_sorted, conjTranspose_submatrix, conjTranspose_kronecker, conjTranspose_one,
      ← Matrix.submatrix_mul _ _ _ (⇑σ) _ σ.bijective, ← mul_kronecker_mul, Matrix.mul_one]
  have hc := leftMulM_allPairs_commute_adjoinedRange F O {a // P a} (Fintype.equivFin _) cB
    (allPairs_central F O _ _)
  rw [hL, hR, ← Matrix.submatrix_mul _ _ _ (⇑α) _ α.bijective, ← Matrix.submatrix_mul _ _ _ (⇑α) _ α.bijective,
    ← mul_kronecker_mul, ← mul_kronecker_mul, hc]

end BundleRange

namespace FrameChain

section BundleMerge

variable {F : CodeFamily Bool} {τ : Type} [Fintype τ] [DecidableEq τ] {G : FrobCodeFamily τ}
  {M : FrobMixedCrossing F.toFrob G} {C : (F.toFrob.sum G M).Coords} {O : OuterOpening F}
  {L : Type} {Yl : L → Type} [∀ a, Fintype (Yl a)] [∀ a, DecidableEq (Yl a)] {Pcar : ∀ a, F.Carrier (Yl a)}
  {I : τ → Type} [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)] {emb : ∀ t, Matrix (I t) (G.code t).H ℂ}
  {lw : τ → Word L} {eI : ∀ t, I t ≃ (F.X false × F.X true) × Fine.wordTy Yl (lw t)}
  {rel : ∀ t, Matrix (G.code t).H (F.X false × F.X true) ℂ}
  {Yc : Type} [Fintype Yc] [DecidableEq Yc] (W : (F.toFrob.sum G M).Carrier Yc) (Wc : F.Carrier Yc)

/-- The points numbered first are those of rank `0`. -/
theorem newPoint_rankZero (jj : Fin (Fintype.card (Σ t, C.X (Sum.inr t))))
    (h : (jj : ℕ) < Fintype.card {a // C.RankZero a}) : C.rank (Sum.inr (newPoint F G M C jj).1) = 0 := by
  have e : C.newEnum (newPoint F G M C jj) = jj := C.newEnum.apply_symm_apply jj
  exact (C.newEnum_lt_iff (newPoint F G M C jj)).mp (by rw [e]; exact h)

/-- **The passage of the regular frame is natural for the compressed range of the merge of the bundle pairs**
(Section 15): `c_W` is natural for `i_Rᴴ (Π^B_(c_B) ⊗ 1) i_R`, with `RelLeft` only at the bundle codes
(those of rank `0`). -/
theorem merge_natural_bundle {k' : ℕ} (R'' : C.FrameResolution k') (hemb : ∀ t, (emb t)ᴴ * emb t = 1)
    (hRL : RelLeftOn F G emb lw eI rel (fun t => C.rank (Sum.inr t) = 0)) (hRM : RelMix F G M rel)
    (hRC : RelCross F G Pcar emb lw eI rel) (hW : ∀ s, W.pass (Sum.inl s) = Wc.pass s)
    (hY : ∀ t, MatrixPassNatural (slotPairPass Wc) (W.pass (Sum.inr t)) (rel t))
    (cB : {a // C.RankZero a} → PositionPair F O) :
    MatrixPassNatural (R''.carrierPass W) (R''.carrierPass W)
      ((adjoinedPresentReg F G M C O Pcar emb lw eI R'')ᴴ *
        (bundleMergeRange F O C.RankZero cB ⊗ₖ
        (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)) *
        adjoinedPresentReg F G M C O Pcar emb lw eI R'') := by
  have hlit := framePassage_elem_tailPattern F O Wc (card_sorted_add C.RankZero).symm
    (cB ∘ (Fintype.equivFin {a // C.RankZero a}).symm)
  have hnat : MatrixPassNatural (W.cable C.frameWord) (W.cable C.frameWord)
      (presentImage F G M C O Pcar emb lw eI (adjoinedTailConst F O (card_sorted_add C.RankZero).symm
        (allPairsValue F O (Fintype.card {a // C.RankZero a}) (cB ∘ (Fintype.equivFin {a // C.RankZero a}).symm)))) :=
    (matrixPassNatural_iff_strand _ _ _).mpr fun y y' =>
      (passCarried_adjoinedTailConst W Wc hemb hRL hRM hRC hW hY (card_sorted_add C.RankZero).symm
        (fun jj h => newPoint_rankZero jj h) _).comm_of_literal hlit y y'
  have hU : MatrixPassNatural (W.cable C.frameWord) (W.cable C.frameWord)
      (Jw F G M C R'' * (Jw F G M C R'')ᴴ) := R''.framePass_range W
  have h := passCompress_natural (Jw_iso F G M C R'') (Jw_iso F G M C R'') hU hU hnat
  have heq := compress_merge_eq (adjoinedIota F O (Σ t, C.X (Sum.inr t)) C.newEnum) (adjoinedPresent F G M C O Pcar
      emb lw eI)
    (Jw F G M C R'') _ _ (mat (oldRegDiag F G M C O))
    (mergeCoord_bundle_range F O C.RankZero cB) (adjoinedIota_iso F O _ _)
    (leftMulM_bundle_commute_adjoinedRange F O C.RankZero cB)
    (adjoinedPresent_oldReg F G M C O Pcar emb lw eI) (oldRegDiag_mul_Jw F G M C O R'')
  exact (congrArg (fun X => MatrixPassNatural (R''.carrierPass W) (R''.carrierPass W) X) heq).mpr h

end BundleMerge

end FrameChain

end SymPlGH.Evaluation.Odd.Codes
