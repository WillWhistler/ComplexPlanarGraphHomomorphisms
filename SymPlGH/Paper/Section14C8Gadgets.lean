module

public import SymPlGH.Paper.Section14C8Channel
public import SymPlGH.Paper.Section14LeafF8Gadgets

/-!
# The channel of the weight of `C₈` and its adjoint as native plane gadgets

For a presentation whose block reads `C₈` in `ℂ` and a residue palette of order dividing `2` on each shore (the
weight `1` at the even degree classes and `0` at the odd ones), Step 5 of the proof of Lemma 14.13 with `a = 3`,
`b = 1` gives the matrices `V_y(x,z) = T(x,z) C₈(x,y) C₈(z,y)`, `T(x,z) = ⅛ Σ_k C₈(x,k)³ C₈(z,k)³`, the entries of `C₈`
being fourth roots of unity. The channel `Φ(Y) = ⅛ Σ_y V_y Y V_y^*` has on the colour wire of the left shore the matrix
`Φ((a,b),(c,d)) = ⅛ Σ_y V_y(a,c) conj V_y(b,d)`, the value of two four-cycles sharing the vertex `y` (the graph
`Examples14.codeL` of the smallest instance): on the colours `a, c` through `k` with the multiplicities `3, 3` and
through `y` with `1, 1`, and on the colours `b, d` through `k'` with `1, 1` and through `y` with `3, 3`
(`chanCount`). The adjoint `Φ^*(Y) = ⅛ Σ_y V_y^* Y V_y` is the same graph with the multiplicities exchanged
(`chanStarCount`). Every inner vertex has an even degree and every terminal the degree `4`.

* `table_chanOperator`: the table of the channel gadget at the output `(a,b)` and the input `(c,d)` is
  `Σ_y (8V_y)(a,c) conj (8V_y)(b,d)`;
* `table_chanStarOperator`: that of the adjoint is `Σ_y conj (8V_y)(c,a) (8V_y)(d,b)`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.ExamplesC8

open SymPlGH.TwoSorted SymPlGH.Paper.Examples14 SymPlGH.Paper.LeafF8
open SymPlGH.TwoSorted.MarkedRectangularOperator (neutralChannelWord)

/-! ### Identities in the Gaussian integers -/

theorem c8_star : ∀ x y : Fin 8, star (c8 x y) = c8 x y ^ 3 := by
  decide +kernel

theorem T8_eq_sum : ∀ a c : Fin 8, ∑ k : Fin 8, c8 a k ^ 3 * c8 c k ^ 3 = T8 a c := by
  decide +kernel

theorem star_T8_eq_sum : ∀ b d : Fin 8, ∑ k : Fin 8, c8 b k * c8 d k = star (T8 b d) := by
  decide +kernel

theorem Vw_entry : ∀ y a c : Fin 8, T8 a c * star (c8 a y) ^ 3 * c8 c y = T8 a c * (c8 a y * c8 c y) := by
  decide +kernel

theorem Vw_apply' (y a c : Fin 8) : Vw y a c = T8 a c * (c8 a y * c8 c y) := Vw_entry y a c

theorem star_Vw_apply (y b d : Fin 8) : star (Vw y b d) = star (T8 b d) * (c8 b y ^ 3 * c8 d y ^ 3) := by
  rw [Vw_apply', star_mul, star_mul, c8_star, c8_star]
  ring

/-- **The value of the channel gadget**: the three sums over `k`, `y`, `k'` give `Σ_y (8V_y)(a,c) conj (8V_y)(b,d)`. -/
theorem chan_value (a b c d : Fin 8) :
    (∑ k : Fin 8, c8 a k ^ 3 * c8 c k ^ 3) * (∑ y : Fin 8, c8 a y * c8 c y * (c8 b y ^ 3 * c8 d y ^ 3)) *
        (∑ k : Fin 8, c8 b k * c8 d k) = ∑ y : Fin 8, Vw y a c * star (Vw y b d) := by
  rw [T8_eq_sum, star_T8_eq_sum]
  simp only [star_Vw_apply]
  simp only [Vw_apply', Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  ring

/-- **The value of the adjoint gadget**: `Σ_y conj (8V_y)(c,a) (8V_y)(d,b)`. -/
theorem chanStar_value (a b c d : Fin 8) :
    (∑ k : Fin 8, c8 a k * c8 c k) * (∑ y : Fin 8, c8 a y ^ 3 * c8 c y ^ 3 * (c8 b y * c8 d y)) *
        (∑ k : Fin 8, c8 b k ^ 3 * c8 d k ^ 3) = ∑ y : Fin 8, star (Vw y c a) * Vw y d b := by
  rw [show (∑ k : Fin 8, c8 a k * c8 c k) = ∑ k : Fin 8, c8 c k * c8 a k from
      Finset.sum_congr rfl fun k _ => mul_comm _ _,
    show (∑ k : Fin 8, c8 b k ^ 3 * c8 d k ^ 3) = ∑ k : Fin 8, c8 d k ^ 3 * c8 b k ^ 3 from
      Finset.sum_congr rfl fun k _ => mul_comm _ _, T8_eq_sum, star_T8_eq_sum]
  simp only [star_Vw_apply]
  simp only [Vw_apply', Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  ring

/-! ### The gadgets -/

/-- The multiplicities of the channel of the weight on the edges `ak, ck, ay, cy, bk', dk', by, dy`. -/
def chanCount : Fin 8 → ℕ := ![3, 3, 1, 1, 1, 1, 3, 3]

/-- The multiplicities of the adjoint channel. -/
def chanStarCount : Fin 8 → ℕ := ![1, 1, 3, 3, 3, 3, 1, 1]

/-- The degree laws of a choice of multiplicities: the inner vertices have even degrees, the terminals the degree
`4`. -/
structure ChanLegal (count : Fin 8 → ℕ) : Prop where
  right_even : ∀ v : Fin 3,
    Even (∑ e ∈ Finset.univ.filter (fun e : Fin codeL.edges.length => (codeL.edges.get e).2 = v.val), count e)
  left_four : ∀ v : Fin 4,
    (∑ e ∈ Finset.univ.filter (fun e : Fin codeL.edges.length => (codeL.edges.get e).1 = v.val), count e) = 4

theorem chanCount_legal : ChanLegal chanCount := ⟨by decide, by decide⟩

theorem chanStarCount_legal : ChanLegal chanStarCount := ⟨by decide, by decide⟩

section Gadget

variable {P : Presentation 8 8} (R : ResiduePalette P) (hL : R.leftOrder ∣ 2) (hR : R.rightOrder ∣ 2)
  (count : Fin 8 → ℕ) (legal : ChanLegal count)

/-- The two four-cycles with the terminals on the left shore, unmarked, with the multiplicities `count`. -/
def chanInput : FieldedInput P :=
  FieldedInput.replicateEdgeOccurrences ⟨planeL, fun _ => [], fun _ => []⟩ count

include hR legal in
/-- The gadget of the two four-cycles. -/
def chanGadget : ResidueBoundaryGadget R (channelContour false) where
  input := chanInput count (P := P)
  ports := portsL
  typed i := (channelContour_eq false i).symm
  ordered := planeL_ordered.replicateEdgeOccurrences planeL count
  legal := by
    refine ⟨fun v hv => absurd ⟨v, rfl⟩ hv, fun (v : Fin 3) _ => ?_⟩
    have d := GraphCode.rightDegree_replicateEdgeOccurrences codeL count v
    change (([] : List (Fin P.rightFields.length)).map R.right_grade).sum % R.rightOrder =
      (codeL.replicateEdgeOccurrences count).rightDegree v % R.rightOrder
    rw [d, mod_eq_zero_of_even hR (legal.right_even v)]
    simp

include hL in
theorem chanGadget_current (i : Fin (2 + 2)) :
    R.CurrentNeutral false ((chanGadget R hR count legal).portCurrent i) := by
  unfold ResidueBoundaryGadget.portCurrent ResiduePalette.vertexCurrent ResiduePalette.currentAt
    ResiduePalette.CurrentNeutral
  have d : (codeL.replicateEdgeOccurrences count).leftDegree (i : Fin 4) = 4 :=
    (GraphCode.leftDegree_replicateEdgeOccurrences codeL count i).trans (legal.left_four i)
  change ((((codeL.replicateEdgeOccurrences count).leftDegree (i : Fin 4) : ℕ) : ZMod R.leftOrder) -
    (([] : List (Fin P.leftFields.length)).map R.left_grade).sum) = 0
  rw [d, natCast_eq_zero_of_even hL (by decide)]
  simp

/-- The gadget of the two four-cycles as a native operator on the left colour wire, from `(c, d)` to `(a, b)`. -/
def chanOperatorOf :
    MarkedRectangularOperator R (neutralChannelWord false) (neutralChannelWord false) (fun _ => 0) (fun _ => 0) where
  gadget := chanGadget R hR count legal
  entry i := by
    rw [neutralChannelWord_eq, add_zero]
    exact chanGadget_current R hL hR count legal _
  exit i := by
    rw [neutralChannelWord_eq, sub_zero]
    exact chanGadget_current R hL hR count legal _

theorem tensor_chanGadget (w : Fin 4 → Fin 8) :
    (chanGadget R hR count legal).tensor (fun j => .inl (w j)) =
      ∑ right : Fin 3 → Fin 8, ∏ e : Fin 8, P.block (w (srcL e)) (right (dstL e)) ^ count e := by
  unfold ResidueBoundaryGadget.tensor
  rw [ite_eq_left (fun i => (channelContour_eq false i).symm ▸ rfl)]
  have hl : (fun v => (portState (chanGadget R hR count legal).ports (fun j => (.inl (w j) : Fin 8 ⊕ Fin 8))
      (.inl v)).bind leftState) = fun v => some (w v) := by
    funext v
    exact portState_inl_port (chanGadget R hR count legal) (lp := id) (fun _ => rfl) w v
  have hr : (fun v => (portState (chanGadget R hR count legal).ports (fun j => (.inl (w j) : Fin 8 ⊕ Fin 8))
      (.inr v)).bind rightState) = fun _ => none := funext (portState_inr_none (chanGadget R hR count legal) w)
  rw [hl, hr]
  refine (pinnedValue_replicate_leftPinned (P := P)
    ⟨planeL, fun _ => [], fun _ => []⟩ count (fun _ => rfl) w).trans ?_
  refine Finset.sum_congr rfl fun right _ => ?_
  simp only [List.map_nil, List.prod_nil, Finset.prod_const_one, mul_one]
  refine Finset.prod_congr rfl fun e _ => ?_
  exact congrArg₂ (fun x y => P.block x y ^ count e) (congrArg w (srcL_spec e _))
    (congrArg right (dstL_spec e _))

end Gadget

section Value

variable {P : Presentation 8 8} {R : ResiduePalette P} {hL : R.leftOrder ∣ 2} {hR : R.rightOrder ∣ 2}
  (embed : P.field.K →+* ℂ) (hblock : ∀ x y : Fin 8, embed (P.block x y) = (c8 x y : ℂ))

include hblock in
theorem embed_tensor_chanGadget (count : Fin 8 → ℕ) (legal : ChanLegal count) (w : Fin 4 → Fin 8) :
    embed ((chanGadget R hR count legal).tensor (fun j => .inl (w j))) =
      ((∑ right : Fin 3 → Fin 8, ∏ e : Fin 8, c8 (w (srcL e)) (right (dstL e)) ^ count e : GaussianInt) : ℂ) := by
  rw [tensor_chanGadget, map_sum, map_sum]
  refine Finset.sum_congr rfl fun right _ => ?_
  rw [map_prod, map_prod]
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [map_pow, map_pow, hblock]

theorem sum_chan (w : Fin 4 → Fin 8) :
    ∑ right : Fin 3 → Fin 8, ∏ e : Fin 8, c8 (w (srcL e)) (right (dstL e)) ^ chanCount e =
      ∑ y : Fin 8, Vw y (w 2) (w 1) * star (Vw y (w 3) (w 0)) := by
  rw [← chan_value]
  rw [← sum_three_mul' (fun k : Fin 8 => c8 (w 2) k ^ 3 * c8 (w 1) k ^ 3)
    (fun y : Fin 8 => c8 (w 2) y * c8 (w 1) y * (c8 (w 3) y ^ 3 * c8 (w 0) y ^ 3))
    (fun k : Fin 8 => c8 (w 3) k * c8 (w 0) k)]
  refine Finset.sum_congr rfl fun right _ => ?_
  rw [Fin.prod_univ_eight]
  simp only [srcL, dstL, chanCount, Matrix.cons_val]
  ring

theorem sum_chanStar (w : Fin 4 → Fin 8) :
    ∑ right : Fin 3 → Fin 8, ∏ e : Fin 8, c8 (w (srcL e)) (right (dstL e)) ^ chanStarCount e =
      ∑ y : Fin 8, star (Vw y (w 1) (w 2)) * Vw y (w 0) (w 3) := by
  rw [← chanStar_value]
  rw [← sum_three_mul' (fun k : Fin 8 => c8 (w 2) k * c8 (w 1) k)
    (fun y : Fin 8 => c8 (w 2) y ^ 3 * c8 (w 1) y ^ 3 * (c8 (w 3) y * c8 (w 0) y))
    (fun k : Fin 8 => c8 (w 3) k ^ 3 * c8 (w 0) k ^ 3)]
  refine Finset.sum_congr rfl fun right _ => ?_
  rw [Fin.prod_univ_eight]
  simp only [srcL, dstL, chanStarCount, Matrix.cons_val]
  ring

end Value

variable {P : Presentation 8 8} (R : ResiduePalette P) (hL : R.leftOrder ∣ 2) (hR : R.rightOrder ∣ 2)

/-- **The channel `Φ` of the weight** as a native operator on the left colour wire. -/
def chanOperator := chanOperatorOf R hL hR chanCount chanCount_legal

/-- **The adjoint channel `Φ^*`** as a native operator on the left colour wire. -/
def chanStarOperator := chanOperatorOf R hL hR chanStarCount chanStarCount_legal

variable (embed : P.field.K →+* ℂ) (hblock : ∀ x y : Fin 8, embed (P.block x y) = (c8 x y : ℂ))

theorem operatorContour_four (a b c d : Fin 8) :
    (operatorContour ![(.inl c : Fin 8 ⊕ Fin 8), .inl d] ![.inl a, .inl b]) = fun j => .inl (![d, c, a, b] j) := by
  funext j; fin_cases j <;> rfl

include hblock in
/-- **The table of the channel of the weight**: at the output `(a, b)` and the input `(c, d)` of left colours it reads
`Σ_y (8V_y)(a,c) conj (8V_y)(b,d)`, which is `512 Φ((a,b),(c,d))`. -/
theorem table_chanOperator (a b c d : Fin 8) :
    embed ((chanOperator R hL hR).table ![.inl a, .inl b] ![.inl c, .inl d]) =
      ((∑ y : Fin 8, Vw y a c * star (Vw y b d) : GaussianInt) : ℂ) := by
  change embed ((chanGadget R hR chanCount chanCount_legal).tensor
    (operatorContour ![.inl c, .inl d] ![.inl a, .inl b])) = _
  rw [operatorContour_four, embed_tensor_chanGadget embed hblock, sum_chan]
  rfl

include hblock in
/-- **The table of the adjoint channel**: at the output `(a, b)` and the input `(c, d)` it reads
`Σ_y conj (8V_y)(c,a) (8V_y)(d,b)`, which is `512 Φ^*((a,b),(c,d))`. -/
theorem table_chanStarOperator (a b c d : Fin 8) :
    embed ((chanStarOperator R hL hR).table ![.inl a, .inl b] ![.inl c, .inl d]) =
      ((∑ y : Fin 8, star (Vw y c a) * Vw y d b : GaussianInt) : ℂ) := by
  change embed ((chanGadget R hR chanStarCount chanStarCount_legal).tensor
    (operatorContour ![.inl c, .inl d] ![.inl a, .inl b])) = _
  rw [operatorContour_four, embed_tensor_chanGadget embed hblock, sum_chanStar]
  rfl

end SymPlGH.Paper.ExamplesC8
