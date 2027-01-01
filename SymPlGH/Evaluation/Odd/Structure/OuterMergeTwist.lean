module

public import SymPlGH.Evaluation.Odd.Structure.OuterMergeSwapPass
public import SymPlGH.Evaluation.Odd.Structure.OuterMergeReorder
public import SymPlGH.Evaluation.Odd.Structure.OuterMergeZero

/-!
# The step merges reordered by the passage of the pairs (Lemmas 15.17 and 13.19)

Lemma 15.17 (with several independent pairs the merges are made one pair at a time, in any
order), Lemma 13.19 (opened points; the passage through a word is the successive passage through its
letters).

* `mergeCoordOn_apply_succ`, `mergeCoordOn_two_apply`: the merges entrywise, one step merge `stepOne` at a time;
* `stepOne_two_swap`: **two step merges made in the other order differ by the passage of one pair through the other**,
  `slotPairPass (pairCarrier F)`;
* `chainMerge_stepOne`: the chain of the step merges is the merge in the coordinates;
* `chainTwist_eq_slotPairsPass`: the twist built from these passages is the passage `slotPairsPass` of the later pairs
  through the first;
* `mergeCoordOn_reorder`: **the merges of `p + 1` pairs are the passage of the later pairs through the first, then the
  merges of the later pairs, then the step merge of the first pair**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open Matrix SymPlGH.Evaluation.Frames SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker

variable (F : CodeFamily Bool) (O : OuterOpening F)

/-- **The merges of `p + 1` pairs entrywise**: the copy of the slots of the first position pair into the first pair,
then the merges of the later pairs. -/
theorem mergeCoordOn_apply_succ (p : ℕ) (c : Fin (p + 1) → PositionPair F O) (a : Fin O.k)
    (f : Fin (p + 1) → F.X false × F.X true) (b : Fin O.k) :
    mergeCoordOn F O (p + 1) c (a, f) b =
      ∑ a₁ : Fin O.k, stepOne F O (c 0) (a, f 0) a₁ * mergeCoordOn F O p (fun j => c j.succ) (a₁, Fin.tail f) b := by
  rw [mergeCoordOn_succ, Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a₁ _ => ?_
  simp only [stepCoord_apply_spectators, ite_mul, zero_mul, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ite_true, mul_one]

/-- **The merges of two pairs entrywise**: two step merges. -/
theorem mergeCoordOn_two_apply (c : Fin 2 → PositionPair F O) (a : Fin O.k) (f : Fin 2 → F.X false × F.X true)
    (b : Fin O.k) :
    mergeCoordOn F O 2 c (a, f) b = ∑ a₁ : Fin O.k, stepOne F O (c 0) (a, f 0) a₁ * stepOne F O (c 1) (a₁, f 1) b := by
  rw [mergeCoordOn_apply_succ]
  refine Finset.sum_congr rfl fun a₁ _ => ?_
  refine congrArg (HMul.hMul _) ?_
  rw [mergeCoordOn_apply_succ]
  simp only [mergeCoordOn_zero_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rfl

/-- The points of two pairs as pairs of points. -/
def twoPairsEquiv {P : Type} : P × P ≃ (Fin 2 → P) where
  toFun q := ![q.1, q.2]
  invFun g := (g 0, g 1)
  left_inv _ := rfl
  right_inv g := by
    funext i
    fin_cases i <;> rfl

/-- The finite sums over the points of two pairs. -/
theorem sum_twoPairs {P : Type} [Fintype P] (G : (Fin 2 → P) → ℂ) : ∑ g, G g = ∑ g₀, ∑ g₁, G ![g₀, g₁] := by
  rw [← twoPairsEquiv.sum_comp, Fintype.sum_prod_type]
  rfl

/-- **Two step merges made in the other order differ by the passage of one pair through the other**
(Lemma 15.17: the merges are made one pair at a time, in either order): the copies of the slots of `y`, then of `x`,
are the copies of `x`, then of `y`, followed by the passage `slotPairPass (pairCarrier F)` of the pair `v'` through
the pair carrier, the pair `u'` passing back as `u`. -/
theorem stepOne_two_swap (x y : PositionPair F O) (a : Fin O.k) (u v : F.X false × F.X true) (b : Fin O.k) :
    ∑ a₁ : Fin O.k, stepOne F O x (a, u) a₁ * stepOne F O y (a₁, v) b =
      ∑ u' : F.X false × F.X true, ∑ v' : F.X false × F.X true,
        Codes.slotPairPass (Codes.FrameChain.pairCarrier F) (u, v) (v', u') *
          ∑ a₁ : Fin O.k, stepOne F O y (a, v') a₁ * stepOne F O x (a₁, u') b := by
  have hL : ∑ a₁ : Fin O.k, stepOne F O x (a, u) a₁ * stepOne F O y (a₁, v) b =
      mergeCoordOn F O 2 ![x, y] (a, ![u, v]) b := (mergeCoordOn_two_apply F O ![x, y] a ![u, v] b).symm
  have hR : ∀ u' v' : F.X false × F.X true, ∑ a₁ : Fin O.k, stepOne F O y (a, v') a₁ * stepOne F O x (a₁, u') b =
      mergeCoordOn F O 2 ![y, x] (a, ![v', u']) b := fun u' v' =>
    (mergeCoordOn_two_apply F O ![y, x] a ![v', u'] b).symm
  have hS' : mergeCoordOn F O 2 ![x, y] = ((fusedAdjoinedIota F O 2)ᴴ * F.fρ (O.n + 2 * 2) (pairBlockSwap O.n) *
      fusedAdjoinedIota F O 2) * mergeCoordOn F O 2 ![y, x] := mergeCoordOn_two_swap F O ![x, y]
  have hE := congrFun (congrFun hS' (a, ![u, v])) b
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single a (fun a' _ ha' => Finset.sum_eq_zero fun g _ => by
    rw [fusedAdjoinedIota_pairBlockSwap_apply, ite_eq_right (Ne.symm ha'), zero_mul, zero_mul]) (by simp)] at hE
  simp only [fusedAdjoinedIota_pairBlockSwap_apply, ↓reduceIte, one_mul] at hE
  simp only [hR]
  rw [hL, hE, sum_twoPairs, Finset.sum_comm]
  all_goals rfl

/-- **The chain of the step merges is the merge in the coordinates.** -/
theorem chainMerge_stepOne (p : ℕ) (c : Fin p → PositionPair F O) (a : Fin O.k)
    (f : Fin p → F.X false × F.X true) (b : Fin O.k) :
    chainMerge (stepOne F O) p c (a, f) b = mergeCoordOn F O p c (a, f) b := by
  induction p generalizing a b with
  | zero =>
    rw [mergeCoordOn_zero_apply]
    rfl
  | succ p ih =>
    refine (chainMerge_succ (stepOne F O) p c a f b).trans ?_
    rw [mergeCoordOn_apply_succ]
    refine Finset.sum_congr rfl fun a₁ _ => ?_
    rw [ih]
    rfl

/-- **The twist of the reordered step merges is the passage of the later pairs through the first**: built from the
passages `slotPairPass (pairCarrier F)` of two pairs, it is `slotPairsPass (pairCarrier F)`. -/
theorem chainTwist_eq_slotPairsPass : ∀ (p : ℕ) (c : Fin (p + 1) → PositionPair F O)
    (q q' : (F.X false × F.X true) × (Fin p → F.X false × F.X true)),
    chainTwist (fun (_ _ : PositionPair F O) (r r' : (F.X false × F.X true) × (F.X false × F.X true)) =>
        Codes.slotPairPass (Codes.FrameChain.pairCarrier F) (r.1, r.2) (r'.2, r'.1)) p c q q' =
      Codes.slotPairsPass (Codes.FrameChain.pairCarrier F) p (q.1, q.2) (q'.2, q'.1)
  | 0, c, q, q' => rfl
  | p + 1, c, q, q' => by
    rw [chainTwist]
    simp only [chainTwist_eq_slotPairsPass p]
    rfl

/-- **The merges of `p + 1` pairs with the first pair merged last**: the passage `slotPairsPass (pairCarrier F)` of
the later pairs through the first, the merges of the later pairs, then the step merge of the first pair
(Lemma 15.17: the merges are made one pair at a time, in any order). -/
theorem mergeCoordOn_reorder (p : ℕ) (c : Fin (p + 1) → PositionPair F O) (a : Fin O.k)
    (f : Fin (p + 1) → F.X false × F.X true) (b : Fin O.k) :
    mergeCoordOn F O (p + 1) c (a, f) b =
      ∑ U : F.X false × F.X true, ∑ G : Fin p → F.X false × F.X true,
        Codes.slotPairsPass (Codes.FrameChain.pairCarrier F) p (f 0, Fin.tail f) (G, U) *
          ∑ a₁ : Fin O.k, mergeCoordOn F O p (Fin.tail c) (a, G) a₁ * stepOne F O (c 0) (a₁, U) b := by
  rw [← chainMerge_stepOne]
  have h := chainMerge_reorder (stepOne F O)
    (fun (_ _ : PositionPair F O) (r r' : (F.X false × F.X true) × (F.X false × F.X true)) =>
      Codes.slotPairPass (Codes.FrameChain.pairCarrier F) (r.1, r.2) (r'.2, r'.1))
    (fun x y a u v b => stepOne_two_swap F O x y a u v b) p c a f b
  rw [h]
  simp only [chainTwist_eq_slotPairsPass, chainMerge_stepOne]

end SymPlGH.Evaluation.Odd
