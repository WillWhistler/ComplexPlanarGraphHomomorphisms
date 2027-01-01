module

public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedRightSlots
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedRightOld
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedRightFrame
/-!
# The points at the slots of the pairs, carried from the right, and the right actions of the lift (Section 15)

Lemma 15.17 (the right K′-action through the inverse passage of K′ through the cell word and the
word `Y`; the representative commutes with the right action of the frame through the passage of the frame through the
carrier of `Y`), Lemma 15.17 (the images of the pairs), Lemma 13.19.

* `FrameChain.pairHalf`, `FrameChain.halfInd`: the half of a pair at a sort, and the indicator of a point there;
* `FrameChain.relPassY_block`: the image of the pair passing the carrier of the frame code through a new code, read
  at a half of the pair: the blocks of the passage of the code of the half (unitarity and the column sums of the
  other half);
* `FrameChain.rightCarried_pair`: the points at the slots of the pairs are carried from the right;
* `FrameChain.rightCarried_slotPoint`: every slot point is carried from the right;
* `FrameChain.adjoinedLift_comm_rightThrough_of_relations`: the lift commutes with the right actions of the adjoined
  frame through the cell word and the extra word.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Codes

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames FrobCodeFamily CopyFrame
open SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Opened
open scoped Matrix Kronecker

namespace FrameChain

section Halves

variable (F : CodeFamily Bool)

/-- **The half of a pair at a sort.** -/
def pairHalf : (b : Bool) → F.X false × F.X true → F.X b
  | false, p => p.1
  | true, p => p.2

/-- **The indicator of a point at the half of a pair at a sort**, the point labelled by its sort. -/
def halfInd (b : Bool) {s : Bool} (a : F.X s) (p : F.X false × F.X true) : ℂ :=
  if (⟨b, pairHalf F b p⟩ : Σ c, F.X c) = ⟨s, a⟩ then 1 else 0

/-- The half indicator of a point `a` of sort `b` at a pair `p` is `1` when the `b`-half of `p` is `a`, and `0`
otherwise. -/
theorem halfInd_self (b : Bool) (a : F.X b) (p : F.X false × F.X true) :
    halfInd F b a p = if pairHalf F b p = a then 1 else 0 := by
  simp only [halfInd, Sigma.mk.inj_iff, heq_iff_eq, true_and]

variable {Y : Type} [Fintype Y] [DecidableEq Y] (Pc : F.Carrier Y)

/-- The blocks of the passage of a pair summed over the pairs with a given first point. -/
theorem slotPairPass_halfSum_false (a : F.X false) (p' : F.X false × F.X true) :
    ∑ p : F.X false × F.X true, (if p.1 = a then (1 : ℂ) else 0) • passageBlock (slotPairPass Pc) p p' =
      passageBlock (Pc.pass false) a p'.1 := by
  obtain ⟨x', y'⟩ := p'
  rw [Fintype.sum_prod_type, Finset.sum_eq_single a (fun x _ hx => by simp [hx]) (by simp)]
  simp only [slotPairPass, passageBlock_successiveCablePassage, eq_self_iff_true, ↓reduceIte, one_smul]
  rw [← Finset.mul_sum, (Pc.magic true).columnSum, Matrix.mul_one]

/-- The blocks of the passage of a pair summed over the pairs with a given second point. -/
theorem slotPairPass_halfSum_true (a : F.X true) (p' : F.X false × F.X true) :
    ∑ p : F.X false × F.X true, (if p.2 = a then (1 : ℂ) else 0) • passageBlock (slotPairPass Pc) p p' =
      passageBlock (Pc.pass true) a p'.2 := by
  obtain ⟨x', y'⟩ := p'
  rw [Fintype.sum_prod_type]
  have e : ∀ x : F.X false, ∑ y : F.X true, (if (x, y).2 = a then (1 : ℂ) else 0) •
      passageBlock (slotPairPass Pc) (x, y) (x', y') =
        passageBlock (Pc.pass false) x x' * passageBlock (Pc.pass true) a y' := by
    intro x
    rw [Finset.sum_eq_single a (fun y _ hy => by simp [hy]) (by simp)]
    simp only [slotPairPass, passageBlock_successiveCablePassage, eq_self_iff_true, ↓reduceIte, one_smul]
  rw [Finset.sum_congr rfl fun x _ => e x, ← Finset.sum_mul, (Pc.magic false).columnSum, Matrix.one_mul]

/-- **The blocks of the passage of a pair, summed over the pairs with a given half**, are the blocks of the code of
the half: the column sums of the other half are the identity. -/
theorem slotPairPass_halfSum (b : Bool) (a : F.X b) (p' : F.X false × F.X true) :
    ∑ p, (if pairHalf F b p = a then (1 : ℂ) else 0) • passageBlock (slotPairPass Pc) p p' =
      passageBlock (Pc.pass b) a (pairHalf F b p') := by
  cases b
  · exact slotPairPass_halfSum_false F Pc a p'
  · exact slotPairPass_halfSum_true F Pc a p'

variable {H : Type} [Fintype H] [DecidableEq H]

/-- **The image of the pair passing a carrier through a code, read at a half of the pair** (Lemma 15.17, the pairs
passing the word `Y`): if `V_t (rel ⊗ 1) = (1 ⊗ rel) (P_false ⋆ P_true)` with `V_t` unitary, then at every point `g'`
of the code, the blocks of the passage of the code of the half at the images of the points of the half are the blocks
of `V_t` at the image of the point `a`. -/
theorem relPassY_block (Vt : Matrix (Y × H) (H × Y) ℂ) (rel : Matrix H (F.X false × F.X true) ℂ)
    (hn : MatrixPassNatural (slotPairPass Pc) Vt rel) (hVt : Vtᴴ * Vt = 1) (b s : Bool) (hs : b = s) (a : F.X s)
    (g' : H) :
    ∑ h : F.X s, (rel *ᵥ halfInd F b h) g' • (passageBlock (Pc.pass s) a h)ᴴ =
      ∑ g, (rel *ᵥ halfInd F b a) g • (passageBlock Vt g g')ᴴ := by
  subst hs
  have hinv := inverse_natural_of_natural hn hVt (slotPairPass_unitary Pc).2
  have hpair : ∀ (p : F.X false × F.X true) (y y' : Y),
      ∑ g, rel g p * star (Vt (y', g) (g', y)) =
        ∑ p', rel g' p' * star (slotPairPass Pc (y', p) (p', y)) := by
    intro p y y'
    have h := congrFun (congrFun hinv (g', y)) (y', p)
    rw [mul_one_kron_entry, kron_one_mul_entry] at h
    simp only [conjTranspose_apply] at h
    rw [← h]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hcol : ∀ (p' : F.X false × F.X true) (y y' : Y),
      ∑ p, (if pairHalf F b p = a then (1 : ℂ) else 0) * star (slotPairPass Pc (y', p) (p', y)) =
        star (Pc.pass b (y', a) (pairHalf F b p', y)) := by
    intro p' y y'
    have h := congrArg star (congrFun (congrFun (slotPairPass_halfSum F Pc b a p') y') y)
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, star_sum, star_mul', passageBlock] at h
    rw [← h]
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs <;> simp
  ext y y'
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, conjTranspose_apply, passageBlock, Matrix.mulVec,
    dotProduct, halfInd_self]
  calc ∑ h, (∑ p, rel g' p * (if pairHalf F b p = h then (1 : ℂ) else 0)) * star (Pc.pass b (y', a) (h, y))
      = ∑ p, rel g' p * star (Pc.pass b (y', a) (pairHalf F b p, y)) := by
        simp only [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_eq_single (pairHalf F b p) (fun h _ hh => by simp [Ne.symm hh]) (by simp)]
        simp
    _ = ∑ p', rel g' p' * ∑ p, (if pairHalf F b p = a then (1 : ℂ) else 0) *
          star (slotPairPass Pc (y', p) (p', y)) := by
        simp only [hcol]
    _ = ∑ p, (if pairHalf F b p = a then (1 : ℂ) else 0) * ∑ g, rel g p * star (Vt (y', g) (g', y)) := by
        simp only [hpair, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
        ring
    _ = ∑ g, (∑ p, rel g p * (if pairHalf F b p = a then (1 : ℂ) else 0)) * star (Vt (y', g) (g', y)) := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
        ring

end Halves

section PlaceExpand

variable {σ : Type} [Fintype σ] [DecidableEq σ] (Φ : FrobCodeFamily σ)

/-- **The right multiplication at a place is linear in the vector**: the sum over the points of the code. -/
theorem placeMulR_expand (w : List σ) (p : Fin w.length) (c : σ) (h : w.get p = c) (ξ : (Φ.code c).H → ℂ) :
    Φ.placeMulR w p c h ξ = ∑ e, ξ e • Φ.placeMulR w p c h (pointInd e) := by
  ext z v
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, placeMulR_apply, pointInd, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

end PlaceExpand

section KronExpand

variable {ι κ A B : Type} [Fintype ι] [Fintype κ] [Fintype A] [Fintype B]

/-- A sum of Kronecker products whose first factors expand in a common family. -/
theorem sum_kron_expand (R : κ → Matrix A A ℂ) (c : ι → κ → ℂ) (Z : ι → Matrix B B ℂ) :
    ∑ i, (∑ e, c i e • R e) ⊗ₖ Z i = ∑ e, R e ⊗ₖ ∑ i, c i e • Z i := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp only [Matrix.sum_apply, kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end KronExpand

section RightPairs

variable (F : CodeFamily Bool) {τ : Type} [Fintype τ] [DecidableEq τ] (G : FrobCodeFamily τ)
  (M : FrobMixedCrossing F.toFrob G) (C : (F.toFrob.sum G M).Coords) (O : OuterOpening F)
  {L : Type} {Yl : L → Type} [∀ a, Fintype (Yl a)] [∀ a, DecidableEq (Yl a)] (Pcar : ∀ a, F.Carrier (Yl a))
  {I : τ → Type} [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)] (emb : ∀ t, Matrix (I t) (G.code t).H ℂ)
  (lw : τ → Word L) (eI : ∀ t, I t ≃ (F.X false × F.X true) × Fine.wordTy Yl (lw t))
  (rel : ∀ t, Matrix (G.code t).H (F.X false × F.X true) ℂ) (Wl : Word L)

/-- **The sorts of the slots of a pair** of the frame with pairs adjoined: `false`, then `true`. -/
theorem adjoinedSort_pair : ∀ (n : ℕ) (j : Fin n),
    adjoinedSort F O n ⟨O.n + 2 + 2 * j, by omega⟩ = false ∧ adjoinedSort F O n ⟨O.n + 2 + 2 * j + 1, by omega⟩ = true
  | 0, j => j.elim0
  | n + 1, j => by
    obtain ⟨j', rfl⟩ | rfl := j.eq_castSucc_or_eq_last
    · obtain ⟨h1, h2⟩ := adjoinedSort_pair n j'
      refine ⟨Eq.trans ?_ h1, Eq.trans ?_ h2⟩
      · exact Fin.append_left (adjoinedSort F O n) ![false, true] ⟨O.n + 2 + 2 * j', by omega⟩
      · exact Fin.append_left (adjoinedSort F O n) ![false, true] ⟨O.n + 2 + 2 * j' + 1, by omega⟩
    · refine ⟨Eq.trans ?_ (Fin.append_right (adjoinedSort F O n) ![false, true] 0),
        Eq.trans ?_ (Fin.append_right (adjoinedSort F O n) ![false, true] 1)⟩
      · exact congrArg (adjoinedSort F O (n + 1))
          (Fin.ext (by simp only [Fin.val_natAdd, Fin.val_last, Fin.val_zero]; omega))
      · exact congrArg (adjoinedSort F O (n + 1))
          (Fin.ext (by simp only [Fin.val_natAdd, Fin.val_last, Fin.val_one]; omega))

/-- **A slot of a pair, with the number of its pair**: the pair of the slot `k` is the pair numbered
`(k - (n₀ + 2)) / 2`, `n₀ + 2` the number of old slots. -/
theorem slot_pairHalf_index (n : ℕ) (k : Fin (O.n + 2 * n + 2)) (hk : ¬ (k : ℕ) < O.n + 2) :
    ∃ (j : Fin n) (b : Bool), (j : ℕ) = ((k : ℕ) - (O.n + 2)) / 2 ∧ b = adjoinedSort F O n k ∧
      ∀ z : F.Tup (adjoinedSort F O n),
        (⟨b, pairHalf F b ((adjoinedTupEquiv F O n z).2 j)⟩ : Σ c, F.X c) = ⟨adjoinedSort F O n k, z k⟩ := by
  have hkn := k.isLt
  obtain ⟨j, hjv⟩ : ∃ j : Fin n, (j : ℕ) = ((k : ℕ) - (O.n + 2)) / 2 := ⟨⟨((k : ℕ) - (O.n + 2)) / 2, by omega⟩, rfl⟩
  have hj : (k : ℕ) = O.n + 2 + 2 * j ∨ (k : ℕ) = O.n + 2 + 2 * j + 1 := by
    omega
  rcases hj with hj | hj
  · have hk' : k = ⟨O.n + 2 + 2 * j, by omega⟩ := Fin.ext hj
    refine ⟨j, false, hjv, ?_, fun z => ?_⟩
    · rw [hk']
      exact (adjoinedSort_pair F O n j).1.symm
    · rw [hk']
      exact (adjoinedTupEquiv_pair F O n z j).1
  · have hk' : k = ⟨O.n + 2 + 2 * j + 1, by omega⟩ := Fin.ext hj
    refine ⟨j, true, hjv, ?_, fun z => ?_⟩
    · rw [hk']
      exact (adjoinedSort_pair F O n j).2.symm
    · rw [hk']
      exact (adjoinedTupEquiv_pair F O n z j).2

variable {k' : ℕ} {R'' : C.FrameResolution k'} {V : (F.toFrob.sum G M).Carrier (Fine.wordTy Yl Wl)}
  {Jp : Matrix (Fin k' × Fine.wordTy Yl Wl) (Fin k' × Fine.wordTy Yl Wl) ℂ}
  {Gm : Matrix (C.frameCode.H × Fine.wordTy Yl Wl) (C.frameCode.H × Fine.wordTy Yl Wl) ℂ}

/-- **A point at a slot of a half of a pair, carried from the right** (Lemma 15.17, right half, pairs): if the points
of the slot, acting through the cell word, are carried by the presentation to the right multiplications at a place of
the frame word by the images of the indicators of the half, and the image of the pair passes the carrier of the frame
code through the code of the place as the pair passes the carrier of the word (`RelPassY`), then the point is carried
from the right; the carried operator is the right action of the frame code through the passage of the frame at the
image of the point at the place, after the identity of the frame word. -/
theorem rightCarried_half (hG : Record.FullPowerRep C.fullMul (C.framePass V) R''.ι Jp Gm)
    (hY : RelPassY F G M Pcar rel Wl V)
    (k : Fin (O.n + 2 * Fintype.card (Σ t, C.X (Sum.inr t)) + 2)) (b : Bool)
    (hb : b = adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t))) k) (t : τ) (pl : Fin C.frameWord.length)
    (hfw : C.frameWord.get pl = Sum.inr t)
    (hcell : ∀ h : F.X (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t))) k),
      rightActM (F.frameMul (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))))
          (F.framePassage (Fine.wordCar Pcar (newCellWord F G M C lw))
            (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))))ᴴ
          (slotPoint F (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))) k h) *
        adjoinedPresent F G M C O Pcar (fun t => emb t * (G.code t).P) lw eI =
      adjoinedPresent F G M C O Pcar (fun t => emb t * (G.code t).P) lw eI *
        (F.toFrob.sum G M).placeMulR C.frameWord pl (Sum.inr t) hfw
          (fun x => (rel t *ᵥ halfInd F b h) ((newCodePt F G M t).symm x)))
    (a : F.X (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t))) k)) :
    RightCarried F G M C O Pcar (fun t => emb t * (G.code t).P) lw eI Wl Gm
      (slotPoint F (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))) k a) := by
  have hZ : (∑ h, (F.toFrob.sum G M).placeMulR C.frameWord pl (Sum.inr t) hfw
        (fun x => (rel t *ᵥ halfInd F b h) ((newCodePt F G M t).symm x)) ⊗ₖ
        (passageBlock ((Fine.wordCar Pcar Wl).pass (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t))) k))
          a h)ᴴ : Matrix (C.frameCode.H × Fine.wordTy Yl Wl) (C.frameCode.H × Fine.wordTy Yl Wl) ℂ) =
      (C.framePass V)ᴴ * ((1 : Matrix (Fine.wordTy Yl Wl) (Fine.wordTy Yl Wl) ℂ) ⊗ₖ rightMulM C.fullMul
        (C.insertMat pl (Sum.inr t) hfw *ᵥ fun x => (rel t *ᵥ halfInd F b a) ((newCodePt F G M t).symm x))) *
        C.framePass V * (frameDiagMat C (𝟙 _) ⊗ₖ (1 : Matrix (Fine.wordTy Yl Wl) (Fine.wordTy Yl Wl) ℂ)) := by
    rw [Coords.framePass_conj_insert, Matrix.sum_mul]
    refine (Finset.sum_congr rfl fun h _ => congrArg (fun A => A ⊗ₖ
      (passageBlock ((Fine.wordCar Pcar Wl).pass (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t))) k))
        a h)ᴴ) (placeMulR_expand (F.toFrob.sum G M) C.frameWord pl (Sum.inr t) hfw _)).trans ?_
    refine (sum_kron_expand _ _ _).trans (Finset.sum_congr rfl fun e' _ => ?_)
    rw [← mul_kronecker_mul, Matrix.mul_one]
    have hv : (fun b' => ∑ e, mat ((F.toFrob.sum G M).insertAt C.frameWord pl _ hfw) b'
        ((wordHeadEquiv _ _ []).symm (e, ())) * pointInd e' e) = fun b' => C.insertMat pl _ hfw b' e' := by
      funext b'
      simp only [pointInd, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rfl
    have hbl := relPassY_block F (Fine.wordCar Pcar Wl) (V.pass (Sum.inr t)) (rel t) (hY t) (V.laws _).iso b
      (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t))) k) hb a e'
    rw [(F.toFrob.sum G M).placeMulR_eq_rightMulM, hv]
    refine congrArg₂ (fun A B => A ⊗ₖ B) rfl ?_
    exact hbl
  refine ⟨∑ h, (F.toFrob.sum G M).placeMulR C.frameWord pl (Sum.inr t) hfw
        (fun x => (rel t *ᵥ halfInd F b h) ((newCodePt F G M t).symm x)) ⊗ₖ
        (passageBlock ((Fine.wordCar Pcar Wl).pass (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t))) k))
          a h)ᴴ, ?_, ?_, ?_⟩
  · rw [rightFull_slotPoint, Matrix.sum_mul, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    refine ((mul_kronecker_mul _ _ _ _).symm.trans ?_).trans (mul_kronecker_mul _ _ _ _)
    rw [Matrix.mul_one, Matrix.one_mul]
    refine congrArg (fun T => T ⊗ₖ _) ?_
    rw [← rightActM_slotPoint]
    exact hcell h
  · rw [Matrix.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    refine (mul_kronecker_mul _ _ _ _).symm.trans ?_
    rw [Matrix.one_mul]
    exact congrArg (fun T => T ⊗ₖ _) ((F.toFrob.sum G M).wordProj_mul_placeMulR _ _ _ _ _)
  · rw [hZ, Matrix.mul_assoc, frameProj_comm_rep F G M C R'' hG, ← Matrix.mul_assoc, hG.right,
      Matrix.mul_assoc]

end RightPairs

end FrameChain

end SymPlGH.Evaluation.Odd.Codes
