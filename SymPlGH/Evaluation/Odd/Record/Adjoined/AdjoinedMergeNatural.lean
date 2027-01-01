module

public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedCopyPass
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedRightPairs
public import SymPlGH.Evaluation.Odd.Structure.OuterAdjoinedPassage

/-!
# The passage of the regular frame is natural for the merge copies of the presentation (Lemmas 15.17 and 13.19)

Lemma 15.17 and its proof: the relative unit a : A → X_ is included by the extra-map argument
of Lemma 13.19, the passage equation holding on the common slot; in F_R(X_) the A-action splits by the
copies of F_R(A); Section 15 and Lemma 13.19 (moving γ_i(d) from the left to the right of Y by c_Y equals
passing d through Y and merging it into that same slot there).

For a carrier `W` of the old and the new codes whose old codes pass as a carrier `Wc` of the old codes and whose new
codes pass the relative units as the pairs pass `Wc` (`RelPassY`):

* `PassCarried`, `PassCarried.add`, `.smul`, `.mul`, `passCarried_of_literal`, `PassCarried.comm_of_literal`: an
  element whose image passes as the element, in the blocks of the strand; closed under the operations, and the image
  of an element passing literally commutes with the blocks;
* `framePassage_elem_prod`, `framePassage_elem_unit`, `framePassage_elem_slotPoint`: the frame passage moves products
  as products, the unit literally, and a point at a slot by the blocks of its code;
* `framePassage_natural_pattern`, `framePassage_elem_pattern`: **the pattern of all the pairs passes the frame passage
  literally** (the fused cable is natural for the merges and their adjoints);
* `cable_strand_placeMul`: **the left multiplication by a vector at a place passes a carrier as its vector passes the
  code of the place**;
* `presentFrame_old`, `presentFrame_pair`: the points at the old slots and the functions of the pairs are carried by
  the presentation to left multiplications at places of the frame word;
* `presentImage`, `present_carried_image`, `presentImage_mul`, `presentImage_unit`: the image `iᴴ (L_y ⊗ 1) i` of an
  element, carried by the presentation and multiplicative;
* `passCarried_old`, `passCarried_pair`, `passCarried_all`: **every element of the adjoined frame passes as its image**;
* `compress_merge_eq`, `merge_natural_presentReg`: **the passage of the regular frame through `W` is natural for
  `D_c = i_Rᴴ (m_c m_cᴴ ⊗ 1) i_R`** (the relative units merged with the old slots at `c`);
* `presentReg_copyPass_of_rel`: hence a passage carrying the passage of the regular frame along `i_R` carries it along
  every copy `i_c = (m_c ⊗ 1)ᴴ i_R` (`presentReg_copyPass`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Matrix

open Matrix

namespace SymPlGH.Evaluation.Odd.Codes.FrameChain

section PassCarried

variable {T H Yc : Type} [Fintype T] [Fintype H] [DecidableEq H] [Fintype Yc] [DecidableEq Yc]
  (prod : (T → ℂ) → (T → ℂ) → (T → ℂ)) (BA : Yc → Yc → Matrix T T ℂ) (φ : (T → ℂ) →ₗ[ℂ] Matrix H H ℂ)
  (BW : Yc → Yc → Matrix H H ℂ)

/-- **An element whose image passes as the element**: the blocks of the passage of the strand through the target move
the image of the element as the blocks of the passage through the source move the element. -/
def PassCarried (a : T → ℂ) : Prop :=
  ∀ y₁ y₂, BW y₁ y₂ * φ a = ∑ y₃, φ (BA y₁ y₃ *ᵥ a) * BW y₃ y₂

variable {prod BA φ BW}

/-- Points carried by the passage are closed under addition. -/
theorem PassCarried.add {a b : T → ℂ} (ha : PassCarried BA φ BW a) (hb : PassCarried BA φ BW b) :
    PassCarried BA φ BW (a + b) := by
  intro y₁ y₂
  rw [map_add, Matrix.mul_add, ha, hb, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y₃ _ => ?_
  rw [Matrix.mulVec_add, map_add, Matrix.add_mul]

/-- Points carried by the passage are closed under scalar multiplication. -/
theorem PassCarried.smul {a : T → ℂ} (c : ℂ) (ha : PassCarried BA φ BW a) : PassCarried BA φ BW (c • a) := by
  intro y₁ y₂
  rw [map_smul, Matrix.mul_smul, ha, Finset.smul_sum]
  refine Finset.sum_congr rfl fun y₃ _ => ?_
  rw [Matrix.mulVec_smul, map_smul, Matrix.smul_mul]

/-- **Passing images multiply** when the image is multiplicative and both passages obey the product law. -/
theorem PassCarried.mul (hmul : ∀ a b, φ (prod a b) = φ a * φ b)
    (hprod : ∀ y₁ y₃ a b, BA y₁ y₃ *ᵥ prod a b = ∑ y₄, prod (BA y₁ y₄ *ᵥ a) (BA y₄ y₃ *ᵥ b))
    {a b : T → ℂ} (ha : PassCarried BA φ BW a) (hb : PassCarried BA φ BW b) :
    PassCarried BA φ BW (prod a b) := by
  unfold PassCarried at hb
  intro y₁ y₂
  rw [hmul, ← Matrix.mul_assoc, ha, Finset.sum_mul]
  simp only [Matrix.mul_assoc, hb, Matrix.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y₄ _ => ?_
  rw [hprod, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y₃ _ => ?_
  rw [hmul, Matrix.mul_assoc]

/-- The unit passes when it passes literally and its image commutes with the blocks. -/
theorem passCarried_of_literal {a : T → ℂ} (hlit : ∀ y₁ y₃, BA y₁ y₃ *ᵥ a = if y₁ = y₃ then a else 0)
    (hc : ∀ y₁ y₂, BW y₁ y₂ * φ a = φ a * BW y₁ y₂) : PassCarried BA φ BW a := by
  intro y₁ y₂
  rw [hc]
  simp only [hlit, apply_ite φ, map_zero, ite_mul, Matrix.zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte]

/-- **The image of an element passing literally commutes with the blocks.** -/
theorem PassCarried.comm_of_literal {a : T → ℂ} (ha : PassCarried BA φ BW a)
    (hlit : ∀ y₁ y₃, BA y₁ y₃ *ᵥ a = if y₁ = y₃ then a else 0) (y₁ y₂ : Yc) :
    BW y₁ y₂ * φ a = φ a * BW y₁ y₂ := by
  rw [ha]
  simp only [hlit, apply_ite φ, map_zero, ite_mul, Matrix.zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte]

end PassCarried

end SymPlGH.Evaluation.Odd.Codes.FrameChain

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Opened
open scoped Matrix Kronecker

namespace FrameChain

section ElemPass

variable {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **A point at one slot passing a cable, by rows**: summing the cable over the input labels with the given point at
the slot leaves the block of the slot. -/
theorem sum_cableBlocks_slot_row : ∀ {N : ℕ} {D : Fin N → Type} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
    (P : ∀ i, Matrix (Y × D i) (D i × Y) ℂ), (∀ i a, ∑ c, passageBlock (P i) a c = 1) →
    ∀ (k : Fin N) (a : D k) (t : ∀ i, D i),
      ∑ b : (∀ i, D i), (if b k = a then (1 : ℂ) else 0) • cableBlocks P t b = passageBlock (P k) (t k) a
  | 0, _, _, _, _, _, k, _, _ => k.elim0
  | N + 1, D, _, _, P, h, k, a, t => by
    rw [← (Fin.consEquiv D).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, cableBlocks_succ]
    rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨k', rfl⟩
    · simp only [Fin.cons_zero, Fin.cons_succ, ite_smul, one_smul, zero_smul, Finset.sum_ite_irrel,
        Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [← Matrix.mul_sum, cableBlocks_rowSum (fun i => P i.succ) (fun i => h i.succ), Matrix.mul_one]
    · have ih := sum_cableBlocks_slot_row (fun i => P i.succ) (fun i => h i.succ) k' a (fun i => t i.succ)
      simp only [Fin.cons_succ, Fin.cons_zero]
      calc ∑ x : D 0, ∑ y : (∀ i : Fin N, D i.succ), (if y k' = a then (1 : ℂ) else 0) •
            (passageBlock (P 0) (t 0) x * cableBlocks (fun i => P i.succ) (fun i => t i.succ) y)
          = ∑ x : D 0, passageBlock (P 0) (t 0) x * ∑ y : (∀ i : Fin N, D i.succ),
              (if y k' = a then (1 : ℂ) else 0) • cableBlocks (fun i => P i.succ) (fun i => t i.succ) y := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Matrix.mul_sum]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [Matrix.mul_smul]
        _ = passageBlock (P k'.succ) (t k'.succ) a := by
            rw [ih, ← Finset.sum_mul, h 0 (t 0), Matrix.one_mul]

/-- A permutation of five sums. -/
theorem sum_perm_five {A B C D E : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E]
    (f : A → B → C → D → E → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b c d e = ∑ c, ∑ e, ∑ d, ∑ a, ∑ b, f a b c d e := by
  simp only [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv
    { toFun := fun p => (p.2.2.1, p.2.2.2.2, p.2.2.2.1, p.1, p.2.1)
      invFun := fun q => (q.2.2.2.1, q.2.2.2.2, q.1, q.2.2.1, q.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ (fun _ => rfl)

variable (F : CodeFamily Bool) (P : F.Carrier Y) {N : ℕ} (sort : Fin N → Bool)

/-- **The frame passage moves the product of two elements as the product of the moved elements** (Lemma 13.19). -/
theorem framePassage_elem_prod (y₁ y₃ : Y) (a b : F.Tup sort → ℂ) :
    strandBlock (F.framePassage P sort) y₁ y₃ *ᵥ F.frameProd sort a b =
      ∑ y₄, F.frameProd sort (strandBlock (F.framePassage P sort) y₁ y₄ *ᵥ a)
        (strandBlock (F.framePassage P sort) y₄ y₃ *ᵥ b) := by
  funext v
  have law := fun x y'' => framePassage_productLaw F sort P y₁ v x y'' y₃
  simp only [Matrix.mulVec, dotProduct, strandBlock, CodeFamily.frameProd, Finset.sum_apply]
  calc ∑ t, F.framePassage P sort (y₁, v) (t, y₃) * ∑ x, ∑ y, F.frameMul sort t (x, y) * a x * b y
      = ∑ x, ∑ y'', (∑ t, F.framePassage P sort (y₁, v) (t, y₃) * F.frameMul sort t (x, y'')) * a x * b y'' := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun t _ => ?_
        ring
    _ = ∑ x, ∑ y'', (∑ y₄, ∑ s, ∑ t, F.framePassage P sort (y₄, s) (y'', y₃) *
          F.framePassage P sort (y₁, t) (x, y₄) * F.frameMul sort v (t, s)) * a x * b y'' := by
        simp only [law]
    _ = ∑ y₄, ∑ x, ∑ y, F.frameMul sort v (x, y) * (∑ x_1, F.framePassage P sort (y₁, x) (x_1, y₄) * a x_1) *
          ∑ x, F.framePassage P sort (y₄, y) (x, y₃) * b x := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [sum_perm_five]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
        ring

/-- **The unit of the frame passes the frame passage literally.** -/
theorem framePassage_elem_unit (y₁ y₃ : Y) :
    strandBlock (F.framePassage P sort) y₁ y₃ *ᵥ F.frameUnit sort =
      if y₁ = y₃ then F.frameUnit sort else 0 := by
  funext t
  have h := congrFun (congrFun (cableBlocks_rowSum (fun i => P.pass (sort i))
    (fun i => (P.magic (sort i)).rowSum) t) y₁) y₃
  simp only [Matrix.sum_apply, Matrix.one_apply] at h
  simp only [Matrix.mulVec, dotProduct, strandBlock, CodeFamily.frameUnit, mul_one]
  change ∑ s, cableBlocks (fun i => P.pass (sort i)) t s y₁ y₃ = _
  rw [h]
  split_ifs <;> simp [CodeFamily.frameUnit]

/-- **A point at one slot passes the frame passage at its slot**, by the blocks of the passage of its code. -/
theorem framePassage_elem_slotPoint (y₁ y₃ : Y) (k : Fin N) (a : F.X (sort k)) :
    strandBlock (F.framePassage P sort) y₁ y₃ *ᵥ slotPoint F sort k a =
      ∑ a', passageBlock (P.pass (sort k)) a' a y₁ y₃ • slotPoint F sort k a' := by
  funext t
  have h := congrFun (congrFun (sum_cableBlocks_slot_row (fun i => P.pass (sort i))
    (fun i => (P.magic (sort i)).rowSum) k a t) y₁) y₃
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at h
  simp only [Matrix.mulVec, dotProduct, strandBlock, slotPoint, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero]
  change ∑ s, (if s k = a then cableBlocks (fun i => P.pass (sort i)) t s y₁ y₃ else 0) = _
  rw [Finset.sum_eq_single (t k) (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp only [↓reduceIte]
  rw [← h]
  refine Finset.sum_congr rfl fun s _ => ?_
  split_ifs <;> simp

end ElemPass

section Pattern

variable (F : CodeFamily Bool) (O : OuterOpening F) {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y)

/-- **The frame passage of the frame with `p` pairs is natural for the pattern of all the pairs** (Section 13): the
fused cable is natural for the merges and their adjoints, and the pattern is the range of the merges. -/
theorem framePassage_natural_pattern (p : ℕ) (c : Fin p → PositionPair F O) :
    MatrixPassNatural (F.framePassage P (adjoinedSort F O p)) (F.framePassage P (adjoinedSort F O p))
      ((F.sectorMat (adjoinedSort F O p))ᴴ * allPairsPattern F O p c * F.sectorMat (adjoinedSort F O p)) := by
  have full := F.card_pt_of_full O.sort O.full
  have hu := fun n => orderedCablePassage_unitary _ (F.fusedPass_magic P).unitary.1
    (F.fusedPass_magic P).unitary.2 n
  have hM := fusedCable_pairMerges F O P p c
  have hMa := MatrixPassNatural.adjoint hM (hu (O.n + 2)).2 (hu (O.n + 2 * p + 2)).1
  have hPat := hM.mul hMa
  rw [pairMerges_mul_adjoint F.fR F.fR_square F.fR_braid F.fR_adjoint F.fR_fix F.fR_natural full p _] at hPat
  have hU : MatrixPassNatural (F.fusedCable P (O.n + 2 * p)) (F.fusedCable P (O.n + 2 * p))
      (F.sectorMat (adjoinedSort F O p) * (F.sectorMat (adjoinedSort F O p))ᴴ) := by
    rw [F.sectorMat_range]
    exact F.fusedCable_sector P (adjoinedSort F O p)
  have h := passCompress_natural (F.sectorMat_iso (adjoinedSort F O p)) (F.sectorMat_iso (adjoinedSort F O p)) hU hU
    hPat
  rw [F.framePassage_eq_fused P (adjoinedSort F O p)]
  exact h

/-- **The pattern of all the pairs passes the frame passage literally.** -/
theorem framePassage_elem_pattern (p : ℕ) (c : Fin p → PositionPair F O) (y₁ y₃ : Y) :
    strandBlock (F.framePassage P (adjoinedSort F O p)) y₁ y₃ *ᵥ allPairsValue F O p c =
      if y₁ = y₃ then allPairsValue F O p c else 0 := by
  have h := (matrixPassNatural_iff_strand _ _ _).mp (framePassage_natural_pattern F O P p c) y₁ y₃
  unfold allPairsValue
  rw [Matrix.mulVec_mulVec, h, ← Matrix.mulVec_mulVec, framePassage_elem_unit]
  split_ifs <;> simp

end Pattern

end FrameChain

end SymPlGH.Evaluation.Odd.Codes

namespace SymPlGH.Evaluation.Odd.Codes

open CategoryTheory Matrix SymPlGH.CopyPartition
open scoped Matrix Kronecker

namespace FrobCodeFamily

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : FrobCodeFamily σ) {Y : Type} [Fintype Y] [DecidableEq Y]

end FrobCodeFamily

section Head

variable {Y Hc Wt : Type} [Fintype Y] [DecidableEq Y] [Fintype Hc] [DecidableEq Hc] [Fintype Wt] [DecidableEq Wt]

/-- A vector in front of a word, beside the identity of the word. -/
def headCol (ξ : Hc → ℂ) : Matrix (Hc × Wt) Wt ℂ := Matrix.of fun m v => if m.2 = v then ξ m.1 else 0

/-- `A ⊗ B` applied to a head column is the head column of `A ξ`, followed by `B`. -/
theorem kron_mul_headCol (A : Matrix Hc Hc ℂ) (B : Matrix Wt Wt ℂ) (ξ : Hc → ℂ) :
    (A ⊗ₖ B) * headCol (Wt := Wt) ξ = headCol (Wt := Wt) (A *ᵥ ξ) * B := by
  ext ⟨a, z⟩ v
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.kroneckerMap_apply, headCol, Matrix.of_apply, Matrix.mulVec, dotProduct, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a' _ => ?_
  ring

/-- **A vector in front passes the successive passage as it passes the first letter.** -/
theorem strand_successive_headCol (L : Matrix (Y × Hc) (Hc × Y) ℂ) (R : Matrix (Y × Wt) (Wt × Y) ℂ) (ξ : Hc → ℂ)
    (y₁ y₂ : Y) :
    strandBlock (successiveCablePassage L R) y₁ y₂ * headCol ξ =
      ∑ y₃, headCol (strandBlock L y₁ y₃ *ᵥ ξ) * strandBlock R y₃ y₂ := by
  rw [strandBlock_successiveCablePassage]
  exact (Matrix.sum_mul _ _ _).trans (Finset.sum_congr rfl fun y₃ _ => kron_mul_headCol _ _ _)

end Head

namespace FrobCodeFamily

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : FrobCodeFamily σ) {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **The left multiplication by a vector at a place passes a carrier as its vector passes the code of the place**,
by the blocks of the strand (Lemma 13.19: moving `γ_i(d)` through the carrier is passing `d` and merging it there). -/
theorem cable_strand_placeMul (V : F.Carrier Y) (w : List σ) (p : Fin w.length) (c : σ) (h : w.get p = c)
    (ξ : (F.code c).H → ℂ) (y₁ y₂ : Y) :
    strandBlock (V.cable w) y₁ y₂ * F.placeMul w p c h ξ =
      ∑ y₃, F.placeMul w p c h (strandBlock (V.pass c) y₁ y₃ *ᵥ ξ) * strandBlock (V.cable w) y₃ y₂ := by
  have hn := (matrixPassNatural_iff_strand _ _ _).mp (V.cable_natural (mat_isDiagram (F.leftAt w p c h))) y₁ y₂
  have key : strandBlock (V.cable (c :: w)) y₁ y₂ * F.frontCol c w ξ =
      ∑ y₃, F.frontCol c w (strandBlock (V.pass c) y₁ y₃ *ᵥ ξ) * strandBlock (V.cable w) y₃ y₂ :=
    strand_successive_headCol (V.pass c) (V.cable w) ξ y₁ y₂
  unfold placeMul
  rw [← Matrix.mul_assoc, hn, Matrix.mul_assoc, key, Matrix.mul_sum]
  simp only [Matrix.mul_assoc]

end FrobCodeFamily

end SymPlGH.Evaluation.Odd.Codes

namespace SymPlGH.Evaluation.Odd.Codes

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames FrobCodeFamily CopyFrame
open SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd
open SymPlGH.OrderedCoordinateMatrix (ofEquiv ofEquiv_mul mul_ofEquiv)
open scoped Matrix Kronecker

namespace FrameChain

section Gen

variable (F : CodeFamily Bool) {τ : Type} [Fintype τ] [DecidableEq τ] (G : FrobCodeFamily τ)
  (M : FrobMixedCrossing F.toFrob G) (C : (F.toFrob.sum G M).Coords) (O : OuterOpening F)
  {L : Type} {Yl : L → Type} [∀ a, Fintype (Yl a)] [∀ a, DecidableEq (Yl a)] (Pcar : ∀ a, F.Carrier (Yl a))
  {I : τ → Type} [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)] (emb : ∀ t, Matrix (I t) (G.code t).H ℂ)
  (lw : τ → Word L) (eI : ∀ t, I t ≃ (F.X false × F.X true) × Fine.wordTy Yl (lw t))
  (rel : ∀ t, Matrix (G.code t).H (F.X false × F.X true) ℂ)

/-- **The point at an old slot is carried by the presentation to the left multiplication by the point at the place of
the slot.** -/
theorem presentFrame_old (k : Fin (O.n + 2 * Fintype.card (Σ t, C.X (Sum.inr t)) + 2)) (hk : (k : ℕ) < O.n + 2)
    (hku : (k : ℕ) < (oldWord τ O.sort ++ newWord F G M C).length)
    (hfw : C.frameWord.get ((placesOld F G M C O).symm ⟨k, hku⟩) =
      Sum.inl (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t))) k))
    (a : F.X (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t))) k)) :
    (leftMulM (F.frameMul (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))))
        (slotPoint F (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))) k a) ⊗ₖ
        (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)) *
        adjoinedPresent F G M C O Pcar emb lw eI =
      adjoinedPresent F G M C O Pcar emb lw eI * (F.toFrob.sum G M).placeMul C.frameWord
        ((placesOld F G M C O).symm ⟨k, hku⟩) _ hfw (pointInd (oldPoint F G M _ a)) := by
  have hu : (k : ℕ) < (oldWord τ O.sort).length := by
    rw [sortWord_length]
    exact hk
  have hc : (oldWord τ O.sort).get ⟨k, hu⟩ = Sum.inl (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t))) k) :=
    (sortWord_get (fun j => (Sum.inl (O.sort j) : Bool ⊕ τ)) ⟨k, hk⟩).trans
      (congrArg Sum.inl (adjoinedSort_old F O _ k hk k.isLt).symm)
  have hcu : (oldWord τ O.sort ++ newWord F G M C).get ⟨k, hku⟩ =
      Sum.inl (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t))) k) := by
    rw [List.get_eq_getElem, List.getElem_append_left hu]
    exact hc
  rw [leftMulM_adjoined_old F G M O _ _ k hu hc a]
  unfold adjoinedPresent
  refine (kron_submatrix_mul _ _ _).trans (Eq.trans ?_ (submatrix_id_mul_right _ _ _).symm)
  congr 1
  rw [adjoinedPresentProd_eq_pre, ← Matrix.mul_assoc, presentPre_old_comm]
  rw [Matrix.mul_assoc, ← permDiag_old_comm F G M C O k hu hku _ hc hcu hfw]
  exact (Matrix.mul_assoc _ _ _).symm

/-- **A function of a pair is carried by the presentation to the left multiplication at the place of the new point of
the pair by the image of the function.** -/
theorem presentFrame_pair {B : τ → Prop} (hRL : RelLeftOn F G emb lw eI rel B)
    (hRC : RelCross F G Pcar emb lw eI rel) (hRM : RelMix F G M rel) (hP : ∀ t, (G.code t).P * rel t = rel t)
    (jj : Fin (Fintype.card (Σ t, C.X (Sum.inr t)))) (hB : B (newPoint F G M C jj).1) (ζ : F.X false × F.X true → ℂ)
    (hq : (jj : ℕ) + (oldWord τ O.sort).length < (oldWord τ O.sort ++ newWord F G M C).length)
    (hfw : C.frameWord.get ((placesOld F G M C O).symm ⟨jj + (oldWord τ O.sort).length, hq⟩) =
      Sum.inr (newPoint F G M C jj).1) :
    (leftMulM (F.frameMul (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))))
        (fun z => ζ ((adjoinedTupEquiv F O (Fintype.card (Σ t, C.X (Sum.inr t))) z).2 jj)) ⊗ₖ
        (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)) *
        adjoinedPresent F G M C O Pcar emb lw eI =
      adjoinedPresent F G M C O Pcar emb lw eI * (F.toFrob.sum G M).placeMul C.frameWord
        ((placesOld F G M C O).symm ⟨jj + (oldWord τ O.sort).length, hq⟩) (Sum.inr (newPoint F G M C jj).1) hfw
        (fun a => (rel (newPoint F G M C jj).1 *ᵥ ζ) ((newCodePt F G M (newPoint F G M C jj).1).symm a)) := by
  have hjn : (jj : ℕ) < (newWord F G M C).length := by
    rw [List.length_ofFn]
    exact jj.isLt
  have hn : (newWord F G M C).get ⟨jj, hjn⟩ = Sum.inr (newPoint F G M C jj).1 := by
    rw [List.get_ofFn]
    rfl
  have h : (oldWord τ O.sort ++ newWord F G M C).get ⟨jj + (oldWord τ O.sort).length, hq⟩ =
      Sum.inr (newPoint F G M C jj).1 := (get_append_add _ _ _ hq hjn).trans hn
  rw [eq_submatrix_symm_submatrix (leftMulM (F.frameMul (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))))
    (fun z => ζ ((adjoinedTupEquiv F O (Fintype.card (Σ t, C.X (Sum.inr t))) z).2 jj)))
    (adjoinedTupEquivOf F O (Σ t, C.X (Sum.inr t)) C.newEnum)]
  unfold adjoinedPresent
  refine (kron_submatrix_mul _ _ _).trans (Eq.trans ?_ (submatrix_id_mul_right _ _ _).symm)
  congr 1
  exact adjoinedPresentProd_pairElem F G M C O Pcar emb lw eI rel hRL hRC hRM hP jj hB ζ hq h hfw

end Gen

section Vec

variable {Y U : Type} [Fintype Y] [DecidableEq Y] [Fintype U] [DecidableEq U]

/-- **A point passing a strand**: the blocks at the point, spread over the points. -/
theorem strand_pointInd (P : Matrix (Y × U) (U × Y) ℂ) (y₁ y₃ : Y) (a : U) :
    strandBlock P y₁ y₃ *ᵥ pointInd a = ∑ a', passageBlock P a' a y₁ y₃ • pointInd a' := by
  funext x
  simp only [Matrix.mulVec, dotProduct, strandBlock, pointInd, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_ite_eq]
  rfl

variable (F : CodeFamily Bool) (Pc : F.Carrier Y)

/-- The blocks of the passage of a pair summed over the input pairs with a given half: the blocks of the code of the
half, the row sums of the other half being the identity. -/
theorem slotPairPass_halfSum_row (b : Bool) (a : F.X b) (p : F.X false × F.X true) :
    ∑ p', (if pairHalf F b p' = a then (1 : ℂ) else 0) • passageBlock (slotPairPass Pc) p p' =
      passageBlock (Pc.pass b) (pairHalf F b p) a := by
  obtain ⟨x, y⟩ := p
  cases b
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single a (fun x' _ hx => by simp [pairHalf, hx]) (by simp)]
    simp only [pairHalf, slotPairPass, passageBlock_successiveCablePassage, ↓reduceIte, one_smul]
    rw [← Finset.mul_sum, (Pc.magic true).rowSum, Matrix.mul_one]
  · rw [Fintype.sum_prod_type]
    have e : ∀ x' : F.X false, ∑ y' : F.X true, (if pairHalf F true (x', y') = a then (1 : ℂ) else 0) •
        passageBlock (slotPairPass Pc) (x, y) (x', y') =
          passageBlock (Pc.pass false) x x' * passageBlock (Pc.pass true) y a := by
      intro x'
      rw [Finset.sum_eq_single a (fun y' _ hy => by simp [pairHalf, hy]) (by simp)]
      simp only [pairHalf, slotPairPass, passageBlock_successiveCablePassage, ↓reduceIte, one_smul]
    rw [Finset.sum_congr rfl fun x' _ => e x', ← Finset.sum_mul, (Pc.magic false).rowSum, Matrix.one_mul]
    rfl

/-- **A half of a pair passing the pair passage**: the blocks of the code of the half, spread over the points. -/
theorem strand_halfInd (b : Bool) (a : F.X b) (y₁ y₃ : Y) :
    strandBlock (slotPairPass Pc) y₁ y₃ *ᵥ halfInd F b a =
      ∑ a', passageBlock (Pc.pass b) a' a y₁ y₃ • halfInd F b a' := by
  funext p
  have h := congrFun (congrFun (slotPairPass_halfSum_row F Pc b a p) y₁) y₃
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, ite_mul, one_mul, zero_mul] at h
  simp only [Matrix.mulVec, dotProduct, strandBlock, halfInd_self, mul_ite, mul_one, mul_zero, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (pairHalf F b p) (fun a' _ ha => by simp [Ne.symm ha]) (by simp)]
  simp only [↓reduceIte]
  rw [← h]
  rfl

end Vec

/-- **The left multiplication at a place is linear in its vector.** -/
theorem placeMul_sum_smul {ρ : Type} [Fintype ρ] [DecidableEq ρ] (Φ : FrobCodeFamily ρ) (w : List ρ)
    (p : Fin w.length) (c : ρ) (h : w.get p = c) {Q : Type} [Fintype Q] (ζ : Q → ℂ) (ξ : Q → (Φ.code c).H → ℂ) :
    Φ.placeMul w p c h (∑ q, ζ q • ξ q) = ∑ q, ζ q • Φ.placeMul w p c h (ξ q) := by
  ext x z
  simp only [Φ.placeMul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_apply,
    Pi.smul_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun a _ => ?_
  ring

end FrameChain

end SymPlGH.Evaluation.Odd.Codes

namespace SymPlGH.Evaluation.Odd.Codes

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames FrobCodeFamily CopyFrame
open SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd
open scoped Matrix Kronecker

namespace FrameChain

section MergeAlgebra

variable {T T' W Hh K : Type} [Fintype T] [DecidableEq T] [Fintype T'] [DecidableEq T'] [Fintype W] [DecidableEq W]
  [Fintype Hh] [DecidableEq Hh] [Fintype K] [DecidableEq K]

/-- **The compression of a merge range by the presentation on the regular part**, in the abstract: the range is the
compression of a left multiplication `L` commuting with the range of `ι′`, the presentation carries that range to `Dg`,
which fixes the coordinates `ι`. -/
theorem compress_merge_eq (ι' : Matrix T T' ℂ) (i : Matrix (T × W) Hh ℂ) (ι : Matrix Hh K ℂ) (L : Matrix T T ℂ)
    (Pm : Matrix T' T' ℂ) (Dg : Matrix Hh Hh ℂ) (hPm : Pm = ι'ᴴ * L * ι') (hiso : ι'ᴴ * ι' = 1)
    (hcomm : L * (ι' * ι'ᴴ) = ι' * ι'ᴴ * L) (hDg : ((ι' * ι'ᴴ) ⊗ₖ (1 : Matrix W W ℂ)) * i = i * Dg)
    (hDι : Dg * ι = ι) :
    ((ι'ᴴ ⊗ₖ (1 : Matrix W W ℂ)) * i * ι)ᴴ * (Pm ⊗ₖ (1 : Matrix W W ℂ)) * ((ι'ᴴ ⊗ₖ (1 : Matrix W W ℂ)) * i * ι) =
      ιᴴ * (iᴴ * (L ⊗ₖ (1 : Matrix W W ℂ)) * i) * ι := by
  have hk : (ι'ᴴ ⊗ₖ (1 : Matrix W W ℂ))ᴴ * (Pm ⊗ₖ (1 : Matrix W W ℂ)) * (ι'ᴴ ⊗ₖ (1 : Matrix W W ℂ)) =
      (L ⊗ₖ (1 : Matrix W W ℂ)) * ((ι' * ι'ᴴ) ⊗ₖ (1 : Matrix W W ℂ)) := by
    rw [conjTranspose_kronecker, conjTranspose_conjTranspose, conjTranspose_one, ← mul_kronecker_mul,
      ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one, hPm]
    congr 1
    calc ι' * (ι'ᴴ * L * ι') * ι'ᴴ = ι' * ι'ᴴ * L * (ι' * ι'ᴴ) := by simp only [Matrix.mul_assoc]
      _ = L * (ι' * ι'ᴴ) * (ι' * ι'ᴴ) := by rw [← hcomm]
      _ = L * (ι' * ι'ᴴ) := by
        rw [Matrix.mul_assoc L, Matrix.mul_assoc ι', ← Matrix.mul_assoc ι'ᴴ, hiso, Matrix.one_mul]
  rw [conjTranspose_mul, conjTranspose_mul, ← Matrix.mul_assoc ιᴴ]
  calc ιᴴ * iᴴ * (ι'ᴴ ⊗ₖ (1 : Matrix W W ℂ))ᴴ * (Pm ⊗ₖ (1 : Matrix W W ℂ)) *
        ((ι'ᴴ ⊗ₖ (1 : Matrix W W ℂ)) * i * ι)
      = ιᴴ * iᴴ * ((ι'ᴴ ⊗ₖ (1 : Matrix W W ℂ))ᴴ * (Pm ⊗ₖ (1 : Matrix W W ℂ)) *
          (ι'ᴴ ⊗ₖ (1 : Matrix W W ℂ))) * i * ι := by simp only [Matrix.mul_assoc]
    _ = ιᴴ * (iᴴ * (L ⊗ₖ (1 : Matrix W W ℂ)) * i) * ι := by
        rw [hk]
        calc ιᴴ * iᴴ * ((L ⊗ₖ (1 : Matrix W W ℂ)) * ((ι' * ι'ᴴ) ⊗ₖ (1 : Matrix W W ℂ))) * i * ι
            = ιᴴ * iᴴ * (L ⊗ₖ (1 : Matrix W W ℂ)) * (((ι' * ι'ᴴ) ⊗ₖ (1 : Matrix W W ℂ)) * i) * ι := by
              simp only [Matrix.mul_assoc]
          _ = ιᴴ * (iᴴ * (L ⊗ₖ (1 : Matrix W W ℂ)) * i) * ι := by
              rw [hDg]
              simp only [Matrix.mul_assoc]
              rw [hDι]

end MergeAlgebra

end FrameChain

end SymPlGH.Evaluation.Odd.Codes

namespace SymPlGH.Evaluation.Odd.Codes

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames FrobCodeFamily CopyFrame
open SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd
open scoped Matrix Kronecker

namespace FrameChain

section MergeNatural

variable (F : CodeFamily Bool) {τ : Type} [Fintype τ] [DecidableEq τ] (G : FrobCodeFamily τ)
  (M : FrobMixedCrossing F.toFrob G) (C : (F.toFrob.sum G M).Coords) (O : OuterOpening F)
  {L : Type} {Yl : L → Type} [∀ a, Fintype (Yl a)] [∀ a, DecidableEq (Yl a)] (Pcar : ∀ a, F.Carrier (Yl a))
  {I : τ → Type} [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)] (emb : ∀ t, Matrix (I t) (G.code t).H ℂ)
  (lw : τ → Word L) (eI : ∀ t, I t ≃ (F.X false × F.X true) × Fine.wordTy Yl (lw t))
  (rel : ∀ t, Matrix (G.code t).H (F.X false × F.X true) ℂ) {k' : ℕ} (R'' : C.FrameResolution k')

/-- **The image of an element of the adjoined frame on the frame word**: its left multiplication beside the cell word,
compressed by the presentation. -/
def presentImage :
    (F.Tup (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))) → ℂ) →ₗ[ℂ]
      Matrix ((F.toFrob.sum G M).word C.frameWord) ((F.toFrob.sum G M).word C.frameWord) ℂ where
  toFun y := (adjoinedPresent F G M C O Pcar emb lw eI)ᴴ *
    (leftMulM (F.frameMul (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t))))) y ⊗ₖ
      (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)) *
    adjoinedPresent F G M C O Pcar emb lw eI
  map_add' y y' := by
    rw [leftMulM_add, add_kronecker, Matrix.mul_add, Matrix.add_mul]
  map_smul' c y := by
    rw [leftMulM_smul, smul_kronecker, Matrix.mul_smul, Matrix.smul_mul]
    rfl

variable {F G M C O Pcar emb lw eI rel}

end MergeNatural

end FrameChain

end SymPlGH.Evaluation.Odd.Codes

namespace SymPlGH.Evaluation.Odd.Codes

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames FrobCodeFamily CopyFrame
open SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd
open scoped Matrix Kronecker

namespace FrameChain

section MergePass

variable {F : CodeFamily Bool} {τ : Type} [Fintype τ] [DecidableEq τ] {G : FrobCodeFamily τ}
  {M : FrobMixedCrossing F.toFrob G} {C : (F.toFrob.sum G M).Coords} {O : OuterOpening F}
  {L : Type} {Yl : L → Type} [∀ a, Fintype (Yl a)] [∀ a, DecidableEq (Yl a)] {Pcar : ∀ a, F.Carrier (Yl a)}
  {I : τ → Type} [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)] {emb : ∀ t, Matrix (I t) (G.code t).H ℂ}
  {lw : τ → Word L} {eI : ∀ t, I t ≃ (F.X false × F.X true) × Fine.wordTy Yl (lw t)}
  {rel : ∀ t, Matrix (G.code t).H (F.X false × F.X true) ℂ}
  {Yc : Type} [Fintype Yc] [DecidableEq Yc] (W : (F.toFrob.sum G M).Carrier Yc) (Wc : F.Carrier Yc)

/-- The image of the unit is the identity of the frame word. -/
theorem presentImage_unit (hemb : ∀ t, (emb t)ᴴ * emb t = 1) :
    presentImage F G M C O Pcar emb lw eI (F.frameUnit _) = (F.toFrob.sum G M).wordProj C.frameWord := by
  simp only [presentImage, LinearMap.coe_mk, AddHom.coe_mk]
  rw [leftMulM_frameUnit, one_kronecker_one, Matrix.mul_one, adjoinedPresent_iso F G M C O Pcar emb lw eI hemb]

/-- **A point at an old slot passes as its image**: the image is the left multiplication at the place of the slot,
which passes the carrier by the passage of its code, the old code passing as in the carrier of the old codes. -/
theorem passCarried_old (hemb : ∀ t, (emb t)ᴴ * emb t = 1) (hW : ∀ s, W.pass (Sum.inl s) = Wc.pass s)
    (k : Fin (O.n + 2 * Fintype.card (Σ t, C.X (Sum.inr t)) + 2)) (hk : (k : ℕ) < O.n + 2)
    (a : F.X (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t))) k)) :
    PassCarried (strandBlock (F.framePassage Wc (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t))))))
      (presentImage F G M C O Pcar emb lw eI) (strandBlock (W.cable C.frameWord))
      (slotPoint F (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))) k a) := by
  have hku : (k : ℕ) < (oldWord τ O.sort ++ newWord F G M C).length := by
    rw [List.length_append, sortWord_length]
    omega
  have hu : (k : ℕ) < (oldWord τ O.sort).length := by
    rw [sortWord_length]
    exact hk
  have hcu : (oldWord τ O.sort ++ newWord F G M C).get ⟨k, hku⟩ =
      Sum.inl (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t))) k) := by
    rw [List.get_eq_getElem, List.getElem_append_left hu]
    exact (sortWord_get (fun j => (Sum.inl (O.sort j) : Bool ⊕ τ)) ⟨k, hk⟩).trans
      (congrArg Sum.inl (adjoinedSort_old F O _ k hk k.isLt).symm)
  have hfw : C.frameWord.get ((placesOld F G M C O).symm ⟨k, hku⟩) =
      Sum.inl (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t))) k) :=
    (placesOld_symm_get F G M C O ⟨k, hku⟩).trans hcu
  have himg : ∀ a', presentImage F G M C O Pcar emb lw eI
      (slotPoint F (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))) k a') =
      (F.toFrob.sum G M).placeMul C.frameWord ((placesOld F G M C O).symm ⟨k, hku⟩) _ hfw
        (pointInd (oldPoint F G M _ a')) := by
    intro a'
    simp only [presentImage, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Matrix.mul_assoc, presentFrame_old F G M C O Pcar emb lw eI k hk hku hfw a', ← Matrix.mul_assoc,
      adjoinedPresent_iso F G M C O Pcar emb lw eI hemb, wordProj_mul_placeMul]
  intro y₁ y₂
  rw [himg a, cable_strand_placeMul]
  refine Finset.sum_congr rfl fun y₃ _ => ?_
  rw [framePassage_elem_slotPoint, map_sum]
  simp only [map_smul, himg]
  rw [hW, ← placeMul_sum_smul]
  congr 2
  exact strand_pointInd _ _ _ _

omit [DecidableEq τ] in
/-- **A vector moved by a map natural for two passages**: the map carries the moved vector to the moved image. -/
theorem strand_rel_vec {H Pp Q : Type} [Fintype H] [DecidableEq H] [Fintype Pp] [DecidableEq Pp] [Fintype Q]
    (Vt : Matrix (Yc × H) (H × Yc) ℂ) (SP : Matrix (Yc × Pp) (Pp × Yc) ℂ) (R : Matrix H Pp ℂ)
    (hn : MatrixPassNatural SP Vt R) (ξ : Pp → ℂ) (c : Q → ℂ) (ζ : Q → Pp → ℂ) {y₁ y₃ : Yc}
    (hξ : strandBlock SP y₁ y₃ *ᵥ ξ = ∑ q, c q • ζ q) :
    strandBlock Vt y₁ y₃ *ᵥ (R *ᵥ ξ) = ∑ q, c q • (R *ᵥ ζ q) := by
  rw [Matrix.mulVec_mulVec, (matrixPassNatural_iff_strand _ _ _).mp hn, ← Matrix.mulVec_mulVec, hξ,
    Matrix.mulVec_sum]
  simp only [Matrix.mulVec_smul]

/-- A half of a pair passing the pair passage, the sort of the point given separately. -/
theorem strand_halfInd' (b s : Bool) (hs : b = s) (a : F.X s) (y₁ y₃ : Yc) :
    strandBlock (slotPairPass Wc) y₁ y₃ *ᵥ halfInd F b a =
      ∑ a', passageBlock (Wc.pass s) a' a y₁ y₃ • halfInd F b a' := by
  subst hs
  exact strand_halfInd F Wc b a y₁ y₃

/-- **A point at a slot of a pair passes as its image**: the image is the left multiplication at the place of the new
point of the pair by the image of the point under the relative unit, which passes the carrier as the pair passes the
carrier of the old codes (`RelPassY`). -/
theorem passCarried_pair (hemb : ∀ t, (emb t)ᴴ * emb t = 1) {B : τ → Prop} (hRL : RelLeftOn F G emb lw eI rel B)
    (hRM : RelMix F G M rel) (hRC : RelCross F G Pcar emb lw eI rel)
    (hY : ∀ t, MatrixPassNatural (slotPairPass Wc) (W.pass (Sum.inr t)) (rel t))
    (k : Fin (O.n + 2 * Fintype.card (Σ t, C.X (Sum.inr t)) + 2)) (hk : ¬ (k : ℕ) < O.n + 2)
    (hB : ∀ jj : Fin (Fintype.card (Σ t, C.X (Sum.inr t))), (jj : ℕ) = ((k : ℕ) - (O.n + 2)) / 2 →
      B (newPoint F G M C jj).1)
    (a : F.X (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t))) k)) :
    PassCarried (strandBlock (F.framePassage Wc (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t))))))
      (presentImage F G M C O Pcar emb lw eI) (strandBlock (W.cable C.frameWord))
      (slotPoint F (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))) k a) := by
  obtain ⟨jj, b, hjk, hb, he⟩ := slot_pairHalf_index F O _ k hk
  have hslot : ∀ h, slotPoint F (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))) k h =
      fun z => halfInd F b h ((adjoinedTupEquiv F O (Fintype.card (Σ t, C.X (Sum.inr t))) z).2 jj) := by
    intro h
    funext z
    simp only [slotPoint, halfInd, he z, Sigma.mk.inj_iff, heq_iff_eq, true_and]
  have hjn : (jj : ℕ) < (newWord F G M C).length := by
    rw [List.length_ofFn]
    exact jj.isLt
  have hq : (jj : ℕ) + (oldWord τ O.sort).length < (oldWord τ O.sort ++ newWord F G M C).length := by
    rw [List.length_append]
    omega
  have hn : (newWord F G M C).get ⟨jj, hjn⟩ = Sum.inr (newPoint F G M C jj).1 := by
    rw [List.get_ofFn]
    rfl
  have hfw : C.frameWord.get ((placesOld F G M C O).symm ⟨jj + (oldWord τ O.sort).length, hq⟩) =
      Sum.inr (newPoint F G M C jj).1 :=
    (placesOld_symm_get F G M C O _).trans ((get_append_add _ _ _ hq hjn).trans hn)
  set t := (newPoint F G M C jj).1
  have hP : ∀ t, (G.code t).P * ((G.code t).P * rel t) = (G.code t).P * rel t := fun t => by
    rw [← Matrix.mul_assoc, (G.code t).idem]
  have himg : ∀ h, presentImage F G M C O Pcar emb lw eI
      (slotPoint F (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))) k h) =
      (F.toFrob.sum G M).placeMul C.frameWord ((placesOld F G M C O).symm ⟨jj + (oldWord τ O.sort).length, hq⟩)
        (Sum.inr t) hfw (fun x => (((G.code t).P * rel t) *ᵥ halfInd F b h) ((newCodePt F G M t).symm x)) := by
    intro h
    simp only [presentImage, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hslot h, Matrix.mul_assoc, presentFrame_pair F G M C O Pcar emb lw eI (fun t => (G.code t).P * rel t)
      (relLeftOn_proj hRL) (relCross_proj hRC) (relMix_proj hRM) hP jj (hB jj hjk) (halfInd F b h) hq hfw,
      ← Matrix.mul_assoc, adjoinedPresent_iso F G M C O Pcar emb lw eI hemb, wordProj_mul_placeMul]
  have hYP : MatrixPassNatural (slotPairPass Wc) (W.pass (Sum.inr t)) ((G.code t).P * rel t) :=
    MatrixPassNatural.mul (show MatrixPassNatural (W.pass (Sum.inr t)) (W.pass (Sum.inr t)) (G.code t).P from
      (W.laws (Sum.inr t)).support) (hY t)
  intro y₁ y₂
  rw [himg a, cable_strand_placeMul]
  refine Finset.sum_congr rfl fun y₃ _ => ?_
  rw [framePassage_elem_slotPoint, map_sum]
  simp only [map_smul, himg]
  rw [← placeMul_sum_smul]
  congr 2
  exact strand_rel_vec _ _ _ hYP _ _ _ (strand_halfInd' Wc b _ hb a y₁ y₃)

end MergePass

end FrameChain

end SymPlGH.Evaluation.Odd.Codes
