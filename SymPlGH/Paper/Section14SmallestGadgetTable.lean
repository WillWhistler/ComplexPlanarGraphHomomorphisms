module

public import SymPlGH.Paper.Section14SmallestGadget

/-!
# The tables of the channel of the weight and of its adjoint

The gadgets of `Section14SmallestGadget` as operators on the colour wire of a shore, with the input
`(c, d)` and the output `(a, b)` (`channelOperator`, `channelOperatorStar`), and their tables: at the
colours `(a, b)`, `(c, d)` of the shore, both are `32 [a + c = b + d, a + c even]`
(`table_channelOperator`, `table_channelOperatorStar`). The value of a gadget factors into the sum
over `k` (the matrix `V_y` at `a, c`), the sum over `y` and the sum over `k'` (the conjugate matrix
at `b, d`), the three sums of `Section14SmallestGadgetPhases`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Examples14

open SymPlGH.TwoSorted SymPlGH.Paper.EvenWeights SymPlGH.Paper.OrderEight
open SymPlGH.TwoSorted.MarkedRectangularOperator (neutralChannelWord)

/-! ### The operators -/

theorem neutralChannelWord_eq (side : Bool) (i : Fin 2) : neutralChannelWord side i = side := by
  fin_cases i <;> rfl

/-- The gadget with the terminals on the left shore as an operator from `(c, d)` to `(a, b)`. -/
def operatorL (count : Fin codeL.edges.length → ℕ) (marks : Fin 3 → ℕ) (legal : LegalCounts count marks) :
    MarkedRectangularOperator evenWeightsPalette (neutralChannelWord false) (neutralChannelWord false)
      (fun _ => 0) (fun _ => 0) where
  gadget := gadgetL count marks legal
  entry i := by
    rw [neutralChannelWord_eq, add_zero]
    exact gadgetL_current count marks legal _
  exit i := by
    rw [neutralChannelWord_eq, sub_zero]
    exact gadgetL_current count marks legal _

/-- The gadget with the terminals on the right shore as an operator from `(c, d)` to `(a, b)`. -/
def operatorR (count : Fin codeR.edges.length → ℕ) (marks : Fin 3 → ℕ) (legal : LegalCountsR count marks) :
    MarkedRectangularOperator evenWeightsPalette (neutralChannelWord true) (neutralChannelWord true)
      (fun _ => 0) (fun _ => 0) where
  gadget := gadgetR count marks legal
  entry i := by
    rw [neutralChannelWord_eq, add_zero]
    exact gadgetR_current count marks legal _
  exit i := by
    rw [neutralChannelWord_eq, sub_zero]
    exact gadgetR_current count marks legal _

/-- **The channel of the weight** `Φ(Y) = (1/4) Σ_y V_y Y V_y^*` as a native operator on the colour
wire of the shore `side`. -/
def channelOperator : (side : Bool) →
    MarkedRectangularOperator evenWeightsPalette (neutralChannelWord side) (neutralChannelWord side)
      (fun _ => 0) (fun _ => 0)
  | false => operatorL phiCount phiMarks phi_legal
  | true => operatorR phiCount phiMarks phi_legalR

/-- **The adjoint channel** `Φ^*(Y) = (1/4) Σ_y V_y^* Y V_y` as a native operator on the colour wire
of the shore `side`. -/
def channelOperatorStar : (side : Bool) →
    MarkedRectangularOperator evenWeightsPalette (neutralChannelWord side) (neutralChannelWord side)
      (fun _ => 0) (fun _ => 0)
  | false => operatorL phiStarCount phiStarMarks phiStar_legal
  | true => operatorR phiStarCount phiStarMarks phiStar_legalR

/-! ### The values of the gadgets -/

/-- The left ends of the eight edges, terminals on the left shore. -/
def srcL : Fin 8 → Fin 4 := ![2, 1, 2, 1, 3, 0, 3, 0]

/-- The right ends of the eight edges, terminals on the left shore. -/
def dstL : Fin 8 → Fin 3 := ![0, 0, 1, 1, 2, 2, 1, 1]

theorem srcL_spec (e : Fin codeL.edges.length) (h : (codeL.edges.get e).1 < 4) :
    (⟨(codeL.edges.get e).1, h⟩ : Fin 4) = srcL e := by
  revert h; revert e; decide

theorem dstL_spec (e : Fin codeL.edges.length) (h : (codeL.edges.get e).2 < 3) :
    (⟨(codeL.edges.get e).2, h⟩ : Fin 3) = dstL e := by
  revert h; revert e; decide

theorem srcR_spec (e : Fin codeR.edges.length) (h : (codeR.edges.get e).1 < 3) :
    (⟨(codeR.edges.get e).1, h⟩ : Fin 3) = dstL e := by
  revert h; revert e; decide

theorem dstR_spec (e : Fin codeR.edges.length) (h : (codeR.edges.get e).2 < 4) :
    (⟨(codeR.edges.get e).2, h⟩ : Fin 4) = srcL e := by
  revert h; revert e; decide

theorem leftPins_eq {k : ℕ} {word : Fin k → Bool}
    (G : ResidueBoundaryGadget evenWeightsPalette word) {lp : Fin k → Fin G.input.graph.val.leftVertices}
    (hlp : ∀ j, G.ports j = .inl (lp j)) (onto : Function.Surjective lp) (w : Fin k → Fin 4)
    (x : Fin G.input.graph.val.leftVertices → Fin 4) (hx : ∀ j, x (lp j) = w j) :
    (fun v => (portState G.ports (fun j => (.inl (w j) : Fin 4 ⊕ Fin 4)) (.inl v)).bind leftState) =
      fun v => some (x v) := by
  funext v
  obtain ⟨j, rfl⟩ := onto v
  rw [hx]
  exact leftPinOf_port G hlp w j

theorem rightPins_eq {k : ℕ} {word : Fin k → Bool}
    (G : ResidueBoundaryGadget evenWeightsPalette word) {rp : Fin k → Fin G.input.graph.val.rightVertices}
    (hrp : ∀ j, G.ports j = .inr (rp j)) (onto : Function.Surjective rp) (w : Fin k → Fin 4)
    (x : Fin G.input.graph.val.rightVertices → Fin 4) (hx : ∀ j, x (rp j) = w j) :
    (fun v => (portState G.ports (fun j => (.inr (w j) : Fin 4 ⊕ Fin 4)) (.inr v)).bind rightState) =
      fun v => some (x v) := by
  funext v
  obtain ⟨j, rfl⟩ := onto v
  rw [hx]
  exact rightPinOf_port G hrp w j

/-- The value of the gadget with the terminals on the left shore at the colours `w` of the
terminals: a sum over the colours of `k, y, k'`. -/
theorem tensor_gadgetL (count : Fin codeL.edges.length → ℕ) (marks : Fin 3 → ℕ)
    (legal : LegalCounts count marks) (w : Fin 4 → ZMod 4) :
    (gadgetL count marks legal).tensor (fun j => .inl (w j)) =
      ∑ right : Fin 3 → ZMod 4,
        (∏ e : Fin 8, gaussPhase (w (srcL e)) (right (dstL e)) ^ count e) *
          ∏ v : Fin 3, squarePhase (right v) ^ marks v := by
  unfold ResidueBoundaryGadget.tensor
  rw [ite_eq_left (fun i => (channelContour_eq false i).symm ▸ rfl)]
  rw [leftPins_eq (gadgetL count marks legal) (lp := id) (fun _ => rfl) Function.surjective_id w w
    (fun _ => rfl)]
  have hr : (fun v => (portState (gadgetL count marks legal).ports (fun j => (.inl (w j) : Fin 4 ⊕ Fin 4))
      (.inr v)).bind rightState) = fun _ => none := funext (rightPin_none (gadgetL count marks legal) w)
  rw [hr]
  refine (pinnedValue_replicate_leftPinned (P := evenWeightsPresentation)
    ⟨planeL, fun _ => [], fun j => List.replicate (marks j) theFieldR⟩ count (fun _ => rfl) w).trans ?_
  refine Finset.sum_congr rfl fun right _ => ?_
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun e _ => ?_) (Finset.prod_congr rfl fun v _ => ?_)
  · exact congrArg₂ (fun x y => gaussPhase x y ^ count e) (congrArg w (srcL_spec e _))
      (congrArg right (dstL_spec e _))
  · rw [List.map_replicate, List.prod_replicate]
    rfl

/-- The value of the gadget with the terminals on the right shore at the colours `w` of the
terminals. -/
theorem tensor_gadgetR (count : Fin codeR.edges.length → ℕ) (marks : Fin 3 → ℕ)
    (legal : LegalCountsR count marks) (w : Fin 4 → ZMod 4) :
    (gadgetR count marks legal).tensor (fun j => .inr (w j)) =
      ∑ left : Fin 3 → ZMod 4,
        (∏ e : Fin 8, gaussPhase (left (dstL e)) (w (srcL e)) ^ count e) *
          ∏ v : Fin 3, squarePhase (left v) ^ marks v := by
  unfold ResidueBoundaryGadget.tensor
  rw [ite_eq_left (fun i => (channelContour_eq true i).symm ▸ rfl)]
  rw [rightPins_eq (gadgetR count marks legal) (rp := id) (fun _ => rfl) Function.surjective_id w w
    (fun _ => rfl)]
  have hl : (fun v => (portState (gadgetR count marks legal).ports (fun j => (.inr (w j) : Fin 4 ⊕ Fin 4))
      (.inl v)).bind leftState) = fun _ => none := funext (leftPin_none (gadgetR count marks legal) w)
  rw [hl]
  refine (pinnedValue_replicate_rightPinned (P := evenWeightsPresentation)
    ⟨planeR, fun j => List.replicate (marks j) theField, fun _ => []⟩ count (fun _ => rfl) w).trans ?_
  refine Finset.sum_congr rfl fun left _ => ?_
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun e _ => ?_) (Finset.prod_congr rfl fun v _ => ?_)
  · exact congrArg₂ (fun x y => gaussPhase x y ^ count e) (congrArg left (srcR_spec e _))
      (congrArg w (dstR_spec e _))
  · rw [List.map_replicate, List.prod_replicate]
    rfl

/-! ### The factorisation of the values -/

theorem ip_pow_four (u : ZMod 4) : ip u ^ 4 = 1 := by
  unfold ip
  rw [← pow_mul, mul_comm, pow_mul, gaussI_pow_four, one_pow]

theorem ip_pow (u : ZMod 4) (n : ℕ) : ip u ^ n = ip (((n % 4 : ℕ) : ZMod 4) * u) := by
  rw [pow_eq_pow_mod n (ip_pow_four u), ip_nsmul]

theorem sum_three_mul (f g h : ZMod 4 → GaussianRat) :
    ∑ r : Fin 3 → ZMod 4, f (r 0) * g (r 1) * h (r 2) = (∑ k, f k) * (∑ k, g k) * ∑ k, h k := by
  rw [show (∑ k, f k) * (∑ k, g k) * ∑ k, h k = ∏ i : Fin 3, ∑ k : ZMod 4, (![f, g, h] i) k by
    rw [Fin.prod_univ_three]; rfl, Fintype.prod_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Fin.prod_univ_three]
  rfl

theorem sum_ip_gaussSumOne (s : ZMod 4) :
    ∑ k : ZMod 4, ip (3 * s * k + k * k) = gaussIntToRat (gaussSumOne s) := sum_ip_eq _

theorem sum_ip_gaussSumThree (t : ZMod 4) :
    ∑ k : ZMod 4, ip (t * k + 3 * (k * k)) = gaussIntToRat (gaussSumThree t) := sum_ip_eq _

theorem sum_ip_charSum (u : ZMod 4) :
    ∑ y : ZMod 4, ip (u * y) = gaussIntToRat (charSum u) := sum_ip_eq _

/-- **The value of the channel gadget**: at the terminal colours `d, c, a, b` it is
`32 [a + c = b + d, a + c even]`. -/
theorem tensor_phiL (w : Fin 4 → ZMod 4) :
    (gadgetL phiCount phiMarks phi_legal).tensor (fun j => .inl (w j)) =
      ((32 * phiInd (w 2 + w 1) (w 3 + w 0) : ℕ) : GaussianRat) := by
  refine (tensor_gadgetL _ _ _ w).trans ?_
  have summand : ∀ right : Fin 3 → ZMod 4,
      (∏ e : Fin 8, gaussPhase (w (srcL e)) (right (dstL e)) ^ phiCount e) *
          ∏ v : Fin 3, squarePhase (right v) ^ phiMarks v =
        ip (3 * (w 2 + w 1) * right 0 + right 0 * right 0) *
          ip ((w 2 + w 1 + 3 * (w 3 + w 0)) * right 1) *
          ip ((w 3 + w 0) * right 2 + 3 * (right 2 * right 2)) := by
    intro right
    rw [Fin.prod_univ_eight, Fin.prod_univ_three]
    simp only [gaussPhase_eq_ip, squarePhase_eq_ip, ip_pow, srcL, dstL, phiCount, phiMarks,
      Matrix.cons_val, Nat.reduceMod, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, zero_mul,
      ip_zero, mul_one, one_mul]
    simp only [← ip_add]
    congr 1
    ring
  simp only [summand]
  rw [sum_three_mul (fun k => ip (3 * (w 2 + w 1) * k + k * k))
    (fun y => ip ((w 2 + w 1 + 3 * (w 3 + w 0)) * y)) (fun k => ip ((w 3 + w 0) * k + 3 * (k * k))),
    sum_ip_gaussSumOne, sum_ip_charSum, sum_ip_gaussSumThree, ← map_mul, ← map_mul]
  have h4 : (4 : ZMod 4) = 0 := rfl
  rw [show w 2 + w 1 + 3 * (w 3 + w 0) = (w 2 + w 1) - (w 3 + w 0) by
      linear_combination (w 3 + w 0) * h4,
    phiSum_closed, map_natCast]

/-- **The value of the adjoint channel gadget**: also `32 [a + c = b + d, a + c even]`. -/
theorem tensor_phiStarL (w : Fin 4 → ZMod 4) :
    (gadgetL phiStarCount phiStarMarks phiStar_legal).tensor (fun j => .inl (w j)) =
      ((32 * phiInd (w 2 + w 1) (w 3 + w 0) : ℕ) : GaussianRat) := by
  refine (tensor_gadgetL _ _ _ w).trans ?_
  have summand : ∀ right : Fin 3 → ZMod 4,
      (∏ e : Fin 8, gaussPhase (w (srcL e)) (right (dstL e)) ^ phiStarCount e) *
          ∏ v : Fin 3, squarePhase (right v) ^ phiStarMarks v =
        ip ((w 2 + w 1) * right 0 + 3 * (right 0 * right 0)) *
          ip ((3 * (w 2 + w 1) + (w 3 + w 0)) * right 1) *
          ip (3 * (w 3 + w 0) * right 2 + right 2 * right 2) := by
    intro right
    rw [Fin.prod_univ_eight, Fin.prod_univ_three]
    simp only [gaussPhase_eq_ip, squarePhase_eq_ip, ip_pow, srcL, dstL, phiStarCount, phiStarMarks,
      Matrix.cons_val, Nat.reduceMod, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, zero_mul,
      ip_zero, mul_one, one_mul]
    simp only [← ip_add]
    congr 1
    ring
  simp only [summand]
  rw [sum_three_mul (fun k => ip ((w 2 + w 1) * k + 3 * (k * k)))
    (fun y => ip ((3 * (w 2 + w 1) + (w 3 + w 0)) * y)) (fun k => ip (3 * (w 3 + w 0) * k + k * k)),
    sum_ip_gaussSumThree, sum_ip_charSum, sum_ip_gaussSumOne, ← map_mul, ← map_mul]
  have h4 : (4 : ZMod 4) = 0 := rfl
  rw [show 3 * (w 2 + w 1) + (w 3 + w 0) = (w 3 + w 0) - (w 2 + w 1) by
      linear_combination (w 2 + w 1) * h4,
    phiStarSum_closed, map_natCast]

/-- The value of the channel gadget with the terminals on the right shore. -/
theorem tensor_phiR (w : Fin 4 → ZMod 4) :
    (gadgetR phiCount phiMarks phi_legalR).tensor (fun j => .inr (w j)) =
      ((32 * phiInd (w 2 + w 1) (w 3 + w 0) : ℕ) : GaussianRat) := by
  refine (tensor_gadgetR _ _ _ w).trans ?_
  have summand : ∀ left : Fin 3 → ZMod 4,
      (∏ e : Fin 8, gaussPhase (left (dstL e)) (w (srcL e)) ^ phiCount e) *
          ∏ v : Fin 3, squarePhase (left v) ^ phiMarks v =
        ip (3 * (w 2 + w 1) * left 0 + left 0 * left 0) *
          ip ((w 2 + w 1 + 3 * (w 3 + w 0)) * left 1) *
          ip ((w 3 + w 0) * left 2 + 3 * (left 2 * left 2)) := by
    intro left
    rw [Fin.prod_univ_eight, Fin.prod_univ_three]
    simp only [gaussPhase_eq_ip, squarePhase_eq_ip, ip_pow, srcL, dstL, phiCount, phiMarks,
      Matrix.cons_val, Nat.reduceMod, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, zero_mul,
      ip_zero, mul_one, one_mul]
    simp only [← ip_add]
    congr 1
    ring
  simp only [summand]
  rw [sum_three_mul (fun k => ip (3 * (w 2 + w 1) * k + k * k))
    (fun y => ip ((w 2 + w 1 + 3 * (w 3 + w 0)) * y)) (fun k => ip ((w 3 + w 0) * k + 3 * (k * k))),
    sum_ip_gaussSumOne, sum_ip_charSum, sum_ip_gaussSumThree, ← map_mul, ← map_mul]
  have h4 : (4 : ZMod 4) = 0 := rfl
  rw [show w 2 + w 1 + 3 * (w 3 + w 0) = (w 2 + w 1) - (w 3 + w 0) by
      linear_combination (w 3 + w 0) * h4,
    phiSum_closed, map_natCast]

/-- The value of the adjoint channel gadget with the terminals on the right shore. -/
theorem tensor_phiStarR (w : Fin 4 → ZMod 4) :
    (gadgetR phiStarCount phiStarMarks phiStar_legalR).tensor (fun j => .inr (w j)) =
      ((32 * phiInd (w 2 + w 1) (w 3 + w 0) : ℕ) : GaussianRat) := by
  refine (tensor_gadgetR _ _ _ w).trans ?_
  have summand : ∀ left : Fin 3 → ZMod 4,
      (∏ e : Fin 8, gaussPhase (left (dstL e)) (w (srcL e)) ^ phiStarCount e) *
          ∏ v : Fin 3, squarePhase (left v) ^ phiStarMarks v =
        ip ((w 2 + w 1) * left 0 + 3 * (left 0 * left 0)) *
          ip ((3 * (w 2 + w 1) + (w 3 + w 0)) * left 1) *
          ip (3 * (w 3 + w 0) * left 2 + left 2 * left 2) := by
    intro left
    rw [Fin.prod_univ_eight, Fin.prod_univ_three]
    simp only [gaussPhase_eq_ip, squarePhase_eq_ip, ip_pow, srcL, dstL, phiStarCount, phiStarMarks,
      Matrix.cons_val, Nat.reduceMod, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, zero_mul,
      ip_zero, mul_one, one_mul]
    simp only [← ip_add]
    congr 1
    ring
  simp only [summand]
  rw [sum_three_mul (fun k => ip ((w 2 + w 1) * k + 3 * (k * k)))
    (fun y => ip ((3 * (w 2 + w 1) + (w 3 + w 0)) * y)) (fun k => ip (3 * (w 3 + w 0) * k + k * k)),
    sum_ip_gaussSumThree, sum_ip_charSum, sum_ip_gaussSumOne, ← map_mul, ← map_mul]
  have h4 : (4 : ZMod 4) = 0 := rfl
  rw [show 3 * (w 2 + w 1) + (w 3 + w 0) = (w 3 + w 0) - (w 2 + w 1) by
      linear_combination (w 2 + w 1) * h4,
    phiStarSum_closed, map_natCast]

/-! ### The tables -/

/-- A colour of the shore `side`. -/
def sideColour : Bool → ZMod 4 → Fin 4 ⊕ Fin 4
  | false, x => .inl x
  | true, x => .inr x

theorem shoreSide_sideColour (side : Bool) (x : ZMod 4) : shoreSide (sideColour side x) = side := by
  cases side <;> rfl

theorem contour_sideColour (side : Bool) (a b c d : ZMod 4) :
    operatorContour ![sideColour side c, sideColour side d] ![sideColour side a, sideColour side b] =
      fun j => sideColour side (![d, c, a, b] j) := by
  funext j
  fin_cases j <;> rfl

/-- **The table of the channel of the weight** on the colour wire of either shore: at the output
`(a, b)` and the input `(c, d)` it is `32 [a + c = b + d, a + c even]`. -/
theorem table_channelOperator (side : Bool) (a b c d : ZMod 4) :
    (channelOperator side).table ![sideColour side a, sideColour side b]
        ![sideColour side c, sideColour side d] =
      ((32 * phiInd (a + c) (b + d) : ℕ) : GaussianRat) := by
  change (channelOperator side).gadget.tensor (operatorContour _ _) = _
  rw [contour_sideColour]
  cases side
  · exact tensor_phiL ![d, c, a, b]
  · exact tensor_phiR ![d, c, a, b]

/-- **The table of the adjoint channel** on the colour wire of either shore: also
`32 [a + c = b + d, a + c even]`. -/
theorem table_channelOperatorStar (side : Bool) (a b c d : ZMod 4) :
    (channelOperatorStar side).table ![sideColour side a, sideColour side b]
        ![sideColour side c, sideColour side d] =
      ((32 * phiInd (a + c) (b + d) : ℕ) : GaussianRat) := by
  change (channelOperatorStar side).gadget.tensor (operatorContour _ _) = _
  rw [contour_sideColour]
  cases side
  · exact tensor_phiStarL ![d, c, a, b]
  · exact tensor_phiStarR ![d, c, a, b]

end SymPlGH.Paper.Examples14
