module

public import SymPlGH.Paper.Section14SmallestGadgetTable
public import SymPlGH.Paper.Section14LeafF8Strands

/-!
# Two native plane gadgets on the left colour wire of `F₈`

For a presentation whose block reads `ζ^{xy}` in `ℂ` (the Fourier matrix `F₈`, `ζ = exp(2πi/8)`) and a residue
palette of order dividing `2` on each shore (the weight is `1` at even degree classes and `0` at odd ones), two
unmarked plane gadgets with their four terminals on the left shore:

* **The channel of the weight** (Section 14, "The weights": Step 5 of the proof of Lemma 14.13 with `a = 3`,
  `b = 1` gives `V_y = T` for every `y`, the permutation matrix of `x ↦ 3x`): the two four-cycles of the smallest
  instance (`Examples14.codeL`) with the multiplicities `3, 7, 5, 1, 5, 1, 3, 7` and no marks. At the output
  `(a, b)` and the input `(c, d)` its table is `512 [c = 3a] [d = 3b]` (`table_weightOperator`), the tensor of
  `Y ↦ T Y Tᴴ`.
* **The expectation of the sides** (Section 14, "The algebras of the sides"): the terminals `z, z', x', x` in this
  order on the outer face; a right vertex `w` joined to `x, z, x', z'` by `7, 1, 1, 7` edges, a right vertex `y`
  joined to `x, z` by `1, 7` edges, a right vertex `y'` joined to `x', z'` by `7, 1` edges, and each of `y, y'`
  joined by two edges to each of four further left vertices. Its value is `2²⁹ [z - x = z' - x' ∈ {0, 2, 4, 6}]`
  (`tensor_sideGadget`); as an operator from `(c, d) = (z', z)` to `(a, b) = (x', x)` its table is
  `2²⁹ [c - a = d - b, c - a even]` (`table_sideOperator`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.LeafF8

open SymPlGH.TwoSorted SymPlGH.Paper.Examples14
open SymPlGH.TwoSorted.MarkedRectangularOperator (neutralChannelWord)

/-! ### Exponents -/

/-- A colour of `F₈` read as a number of `ℤ/8`. -/
abbrev zc (x : Fin 8) : ZMod 8 := x

theorem cast_val_mul (x y : Fin 8) : (((x.val * y.val : ℕ)) : ZMod 8) = zc x * zc y := by
  rw [Nat.cast_mul]
  congr 1
  · exact ZMod.natCast_zmod_val (zc x)
  · exact ZMod.natCast_zmod_val (zc y)

theorem natCast_val_eq (x : Fin 8) : ((x.val : ℕ) : ZMod 8) = zc x := ZMod.natCast_zmod_val (zc x)

theorem e_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 8) : e (∑ i ∈ s, f i) = ∏ i ∈ s, e (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [e_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, e_add, ih]

theorem sum_three_mul' {M : Type*} [CommSemiring M] {α : Type*} [Fintype α] (f g h : α → M) :
    ∑ r : Fin 3 → α, f (r 0) * g (r 1) * h (r 2) = (∑ k, f k) * (∑ k, g k) * ∑ k, h k := by
  rw [show (∑ k, f k) * (∑ k, g k) * ∑ k, h k = ∏ i : Fin 3, ∑ k : α, (![f, g, h] i) k by
    rw [Fin.prod_univ_three]; rfl, Fintype.prod_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Fin.prod_univ_three]
  rfl

theorem sum_e_mul' (k : ZMod 8) : ∑ x : ZMod 8, e (x * k) = if k = 0 then 8 else 0 := by
  rw [← sum_e_mul k]
  exact Finset.sum_congr rfl fun x _ => by rw [mul_comm]

theorem sum_e_zc (k : ZMod 8) : ∑ x : Fin 8, e (zc x * k) = if k = 0 then 8 else 0 := sum_e_mul' k

/-! ### Pins of an unmarked gadget with left terminals -/

section Pins

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {k : ℕ} {word : Fin k → Bool}

theorem portState_inl_port (G : ResidueBoundaryGadget R word) {lp : Fin k → Fin G.input.graph.val.leftVertices}
    (hlp : ∀ j, G.ports j = .inl (lp j)) (a : Fin k → Fin l) (j : Fin k) :
    (portState G.ports (fun j => (.inl (a j) : Fin l ⊕ Fin r)) (.inl (lp j))).bind leftState = some (a j) := by
  unfold portState
  have hex : ∃ i, G.ports i = .inl (lp j) := ⟨j, hlp j⟩
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  have : Classical.choose hex = j := G.ports.injective ((Classical.choose_spec hex).trans (hlp j).symm)
  rw [this]
  rfl

theorem portState_inl_off (G : ResidueBoundaryGadget R word) {lp : Fin k → Fin G.input.graph.val.leftVertices}
    (hlp : ∀ j, G.ports j = .inl (lp j)) (a : Fin k → Fin l) (v : Fin G.input.graph.val.leftVertices)
    (hv : v ∉ Set.range lp) :
    (portState G.ports (fun j => (.inl (a j) : Fin l ⊕ Fin r)) (.inl v)).bind leftState = none := by
  unfold portState
  have hno : ¬ ∃ i, G.ports i = .inl v := by
    rintro ⟨i, hi⟩
    rw [hlp] at hi
    exact hv ⟨i, Sum.inl.inj hi⟩
  rw [dite_eq_right_of_eq_false (eq_false hno)]
  rfl

theorem portState_inr_none (G : ResidueBoundaryGadget R word) (a : Fin k → Fin l)
    (c : Fin G.input.graph.val.rightVertices) :
    (portState G.ports (fun j => (.inl (a j) : Fin l ⊕ Fin r)) (.inr c)).bind rightState = none := by
  unfold portState
  split_ifs <;> rfl

end Pins

theorem mod_eq_zero_of_even {o n : ℕ} (ho : o ∣ 2) (hn : Even n) : n % o = 0 :=
  Nat.mod_eq_zero_of_dvd (ho.trans (even_iff_two_dvd.mp hn))

theorem natCast_eq_zero_of_even {o n : ℕ} (ho : o ∣ 2) (hn : Even n) : ((n : ℕ) : ZMod o) = 0 :=
  (ZMod.natCast_eq_zero_iff n o).mpr (ho.trans (even_iff_two_dvd.mp hn))

/-! ### The channel of the weight: `Y ↦ T Y Tᴴ` -/

section Weight

variable {P : Presentation 8 8} (R : ResiduePalette P) (hL : R.leftOrder ∣ 2) (hR : R.rightOrder ∣ 2)

/-- The two four-cycles with the terminals on the left shore, the multiplicities `3, 7, 5, 1, 5, 1, 3, 7` and no
marks. -/
def weightInput : FieldedInput P :=
  FieldedInput.replicateEdgeOccurrences ⟨planeL, fun _ => [], fun _ => []⟩ phiCount

theorem weight_rightDegree_even : ∀ v : Fin 3,
    Even (∑ e ∈ Finset.univ.filter (fun e : Fin codeL.edges.length => (codeL.edges.get e).2 = v.val), phiCount e) := by
  decide

theorem weight_leftDegree : ∀ v : Fin 4,
    (∑ e ∈ Finset.univ.filter (fun e : Fin codeL.edges.length => (codeL.edges.get e).1 = v.val), phiCount e) = 8 := by
  decide

include hR in
/-- The channel gadget of the weight. -/
def weightGadget : ResidueBoundaryGadget R (channelContour false) where
  input := weightInput (P := P)
  ports := portsL
  typed i := (channelContour_eq false i).symm
  ordered := planeL_ordered.replicateEdgeOccurrences planeL phiCount
  legal := by
    refine ⟨fun v hv => absurd ⟨v, rfl⟩ hv, fun (v : Fin 3) _ => ?_⟩
    have d := GraphCode.rightDegree_replicateEdgeOccurrences codeL phiCount v
    change (([] : List (Fin P.rightFields.length)).map R.right_grade).sum % R.rightOrder =
      (codeL.replicateEdgeOccurrences phiCount).rightDegree v % R.rightOrder
    rw [d, mod_eq_zero_of_even hR (weight_rightDegree_even v)]
    simp

include hL in
theorem weightGadget_current (i : Fin (2 + 2)) :
    R.CurrentNeutral false ((weightGadget R hR).portCurrent i) := by
  unfold ResidueBoundaryGadget.portCurrent ResiduePalette.vertexCurrent ResiduePalette.currentAt
    ResiduePalette.CurrentNeutral
  have d : (codeL.replicateEdgeOccurrences phiCount).leftDegree (i : Fin 4) = 8 :=
    (GraphCode.leftDegree_replicateEdgeOccurrences codeL phiCount i).trans (weight_leftDegree i)
  change ((((codeL.replicateEdgeOccurrences phiCount).leftDegree (i : Fin 4) : ℕ) : ZMod R.leftOrder) -
    (([] : List (Fin P.leftFields.length)).map R.left_grade).sum) = 0
  rw [d, natCast_eq_zero_of_even hL (by decide)]
  simp

/-- **The channel of the weight** `Y ↦ T Y Tᴴ` as a native operator on the left colour wire, from `(c, d)` to
`(a, b)`. -/
def weightOperator :
    MarkedRectangularOperator R (neutralChannelWord false) (neutralChannelWord false) (fun _ => 0) (fun _ => 0) where
  gadget := weightGadget R hR
  entry i := by
    rw [neutralChannelWord_eq, add_zero]
    exact weightGadget_current R hL hR _
  exit i := by
    rw [neutralChannelWord_eq, sub_zero]
    exact weightGadget_current R hL hR _

theorem tensor_weightGadget (w : Fin 4 → Fin 8) :
    (weightGadget R hR).tensor (fun j => .inl (w j)) =
      ∑ right : Fin 3 → Fin 8, ∏ e : Fin 8, P.block (w (srcL e)) (right (dstL e)) ^ phiCount e := by
  unfold ResidueBoundaryGadget.tensor
  rw [ite_eq_left (fun i => (channelContour_eq false i).symm ▸ rfl)]
  have hl : (fun v => (portState (weightGadget R hR).ports (fun j => (.inl (w j) : Fin 8 ⊕ Fin 8))
      (.inl v)).bind leftState) = fun v => some (w v) := by
    funext v
    exact portState_inl_port (weightGadget R hR) (lp := id) (fun _ => rfl) w v
  have hr : (fun v => (portState (weightGadget R hR).ports (fun j => (.inl (w j) : Fin 8 ⊕ Fin 8))
      (.inr v)).bind rightState) = fun _ => none := funext (portState_inr_none (weightGadget R hR) w)
  rw [hl, hr]
  refine (pinnedValue_replicate_leftPinned (P := P)
    ⟨planeL, fun _ => [], fun _ => []⟩ phiCount (fun _ => rfl) w).trans ?_
  refine Finset.sum_congr rfl fun right _ => ?_
  simp only [List.map_nil, List.prod_nil, Finset.prod_const_one, mul_one]
  refine Finset.prod_congr rfl fun e _ => ?_
  exact congrArg₂ (fun x y => P.block x y ^ phiCount e) (congrArg w (srcL_spec e _))
    (congrArg right (dstL_spec e _))

variable {R hL hR}

/-- `[c = 3a] [d = 3b]`. -/
def weightInd (a b c d : ZMod 8) : ℂ := if c = 3 * a ∧ d = 3 * b then 1 else 0

variable (embed : P.field.K →+* ℂ) (fourier : ∀ x y : Fin 8, embed (P.block x y) = e (x.val * y.val))

include fourier in
/-- **The value of the channel gadget of the weight**: at the terminal colours `d, c, a, b` it is
`512 [c = 3a] [d = 3b]`. -/
theorem embed_tensor_weightGadget (w : Fin 4 → Fin 8) :
    embed ((weightGadget R hR).tensor (fun j => .inl (w j))) =
      512 * weightInd (zc (w 2)) (zc (w 3)) (zc (w 1)) (zc (w 0)) := by
  rw [tensor_weightGadget, map_sum]
  have summand : ∀ right : Fin 3 → Fin 8,
      embed (∏ e : Fin 8, P.block (w (srcL e)) (right (dstL e)) ^ phiCount e) =
        e (zc (right 0) * (3 * zc (w 2) + 7 * zc (w 1))) *
          e (zc (right 1) * (5 * zc (w 2) + zc (w 1) + 3 * zc (w 3) + 7 * zc (w 0))) *
          e (zc (right 2) * (5 * zc (w 3) + zc (w 0))) := by
    intro right
    rw [map_prod, Fin.prod_univ_eight]
    simp only [map_pow, fourier, natCast_val_eq, e_pow, srcL, dstL, phiCount, Matrix.cons_val, ← e_add]
    congr 1
    push_cast
    ring
  simp only [summand]
  rw [sum_three_mul' (fun k : Fin 8 => e (zc k * (3 * zc (w 2) + 7 * zc (w 1))))
    (fun y : Fin 8 => e (zc y * (5 * zc (w 2) + zc (w 1) + 3 * zc (w 3) + 7 * zc (w 0))))
    (fun k : Fin 8 => e (zc k * (5 * zc (w 3) + zc (w 0)))),
    sum_e_zc, sum_e_zc, sum_e_zc]
  unfold weightInd
  have key1 : ∀ x y : ZMod 8, 3 * x + 7 * y = 0 ↔ y = 3 * x := by decide
  have key3 : ∀ x y : ZMod 8, 5 * x + y = 0 ↔ y = 3 * x := by decide
  have key2 : ∀ x y : ZMod 8, 5 * x + 3 * x + 3 * y + 7 * (3 * y) = 0 := by decide
  simp only [key1, key3]
  by_cases h1 : zc (w 1) = 3 * zc (w 2)
  · by_cases h0 : zc (w 0) = 3 * zc (w 3)
    · rw [h1, h0, key2]
      norm_num
    · simp [h0]
  · simp [h1]

variable (R hL hR) in
include fourier in
/-- **The table of the channel of the weight**: at the output `(a, b)` and the input `(c, d)` of left colours it reads
`512 [c = 3a] [d = 3b]` in `ℂ`. -/
theorem table_weightOperator (a b c d : Fin 8) :
    embed ((weightOperator R hL hR).table ![.inl a, .inl b] ![.inl c, .inl d]) =
      512 * weightInd (zc a) (zc b) (zc c) (zc d) := by
  change embed ((weightGadget R hR).tensor (operatorContour ![.inl c, .inl d] ![.inl a, .inl b])) = _
  rw [show (operatorContour ![(.inl c : Fin 8 ⊕ Fin 8), .inl d] ![.inl a, .inl b]) =
      fun j => .inl (![d, c, a, b] j) by funext j; fin_cases j <;> rfl]
  exact embed_tensor_weightGadget embed fourier ![d, c, a, b]

end Weight

/-! ### The expectation of the sides -/

/-- The graph of the expectation of the sides: left vertices `z, z', x', x` (`0, 1, 2, 3`, the terminals) and eight
further vertices (`4, …, 7` on `y`, `8, …, 11` on `y'`); right vertices `w, y, y'` (`0, 1, 2`). -/
def sideCode : GraphCode where
  leftVertices := 12
  rightVertices := 3
  edges := [(3, 0), (0, 0), (2, 0), (1, 0), (3, 1), (0, 1), (2, 2), (1, 2),
    (4, 1), (5, 1), (6, 1), (7, 1), (8, 2), (9, 2), (10, 2), (11, 2)]

theorem sideCode_valid : sideCode.Valid := by
  intro e
  fin_cases e <;> decide

/-- The multiplicities: `w` to `x, z, x', z'` by `7, 1, 1, 7`; `y` to `x, z` by `1, 7`; `y'` to `x', z'` by `7, 1`;
two edges to each further vertex. -/
def sideCount : Fin 16 → ℕ := ![7, 1, 1, 7, 1, 7, 7, 1, 2, 2, 2, 2, 2, 2, 2, 2]

/-- The positions on the axis: `z, z', x', x` at `0, 10, 20, 30`, `w, y, y'` at `25, 31, 15`, the further vertices of
`y` at `32, …, 35` and those of `y'` at `16, …, 19`. -/
def posS : ShoreVertices sideCode → ℕ :=
  Sum.elim (fun i => ![0, 10, 20, 30, 32, 33, 34, 35, 16, 17, 18, 19] i) (fun j => ![25, 31, 15] j)

theorem posS_injective : Function.Injective posS := by decide

theorem posS_ends : ∀ e, arcStart sideCode sideCode_valid posS e ≠ arcEnd sideCode sideCode_valid posS e := by
  decide

theorem posS_laminar : ArcsLaminar sideCode sideCode_valid posS := by
  unfold ArcsLaminar
  decide

/-- The plane graph of the expectation of the sides. -/
def planeS : PlaneInput := arcPlane posS_injective posS_ends posS_laminar

/-- The four terminals `z, z', x', x`. -/
def portsS : Fin 4 ↪ ShoreVertices planeS.val :=
  ⟨fun i => .inl (Fin.castAdd 8 i), fun _ _ h => Fin.castAdd_injective _ _ (Sum.inl_injective h)⟩

theorem planeS_ordered : planeS.HasOrderedBoundary portsS :=
  hasOrderedBoundary_of_arcs posS_injective posS_ends posS_laminar portsS (by
    intro i j h
    revert i j
    decide)

section Side

variable {P : Presentation 8 8} (R : ResiduePalette P) (hL : R.leftOrder ∣ 2) (hR : R.rightOrder ∣ 2)

/-- The unmarked input of the expectation of the sides. -/
def sideInput : FieldedInput P :=
  FieldedInput.replicateEdgeOccurrences ⟨planeS, fun _ => [], fun _ => []⟩ sideCount

theorem side_rightDegree_even : ∀ v : Fin 3,
    Even (∑ e ∈ Finset.univ.filter (fun e : Fin sideCode.edges.length => (sideCode.edges.get e).2 = v.val),
      sideCount e) := by
  decide

theorem side_leftDegree_even : ∀ v : Fin 12,
    Even (∑ e ∈ Finset.univ.filter (fun e : Fin sideCode.edges.length => (sideCode.edges.get e).1 = v.val),
      sideCount e) := by
  decide

theorem side_leftDegree : ∀ v : Fin 4,
    (∑ e ∈ Finset.univ.filter (fun e : Fin sideCode.edges.length => (sideCode.edges.get e).1 = v.val),
      sideCount e) = 8 := by
  decide

include hL hR in
/-- The gadget of the expectation of the sides. -/
def sideGadget : ResidueBoundaryGadget R (channelContour false) where
  input := sideInput (P := P)
  ports := portsS
  typed i := (channelContour_eq false i).symm
  ordered := planeS_ordered.replicateEdgeOccurrences planeS sideCount
  legal := by
    refine ⟨fun (v : Fin 12) _ => ?_, fun (v : Fin 3) _ => ?_⟩
    · have d := GraphCode.leftDegree_replicateEdgeOccurrences sideCode sideCount v
      change (([] : List (Fin P.leftFields.length)).map R.left_grade).sum % R.leftOrder =
        (sideCode.replicateEdgeOccurrences sideCount).leftDegree v % R.leftOrder
      rw [d, mod_eq_zero_of_even hL (side_leftDegree_even v)]
      simp
    · have d := GraphCode.rightDegree_replicateEdgeOccurrences sideCode sideCount v
      change (([] : List (Fin P.rightFields.length)).map R.right_grade).sum % R.rightOrder =
        (sideCode.replicateEdgeOccurrences sideCount).rightDegree v % R.rightOrder
      rw [d, mod_eq_zero_of_even hR (side_rightDegree_even v)]
      simp

theorem sideGadget_current (i : Fin (2 + 2)) :
    R.CurrentNeutral false ((sideGadget R hL hR).portCurrent i) := by
  unfold ResidueBoundaryGadget.portCurrent ResiduePalette.vertexCurrent ResiduePalette.currentAt
    ResiduePalette.CurrentNeutral
  have d : (sideCode.replicateEdgeOccurrences sideCount).leftDegree (Fin.castAdd 8 (i : Fin 4)) = 8 :=
    (GraphCode.leftDegree_replicateEdgeOccurrences sideCode sideCount _).trans (side_leftDegree i)
  change ((((sideCode.replicateEdgeOccurrences sideCount).leftDegree (Fin.castAdd 8 (i : Fin 4)) : ℕ) :
    ZMod R.leftOrder) - (([] : List (Fin P.leftFields.length)).map R.left_grade).sum) = 0
  rw [d, natCast_eq_zero_of_even hL (by decide)]
  simp

/-- **The expectation of the sides** as a native operator on the left colour wire, from `(c, d) = (z', z)` to
`(a, b) = (x', x)`. -/
def sideOperator :
    MarkedRectangularOperator R (neutralChannelWord false) (neutralChannelWord false) (fun _ => 0) (fun _ => 0) where
  gadget := sideGadget R hL hR
  entry i := by
    rw [neutralChannelWord_eq, add_zero]
    exact sideGadget_current R hL hR _
  exit i := by
    rw [neutralChannelWord_eq, sub_zero]
    exact sideGadget_current R hL hR _

theorem sideOperator_gadget : (sideOperator R hL hR).gadget = sideGadget R hL hR := rfl

/-- The left ends of the sixteen edges. -/
def srcS : Fin 16 → Fin 12 := ![3, 0, 2, 1, 3, 0, 2, 1, 4, 5, 6, 7, 8, 9, 10, 11]

/-- The right ends of the sixteen edges. -/
def dstS : Fin 16 → Fin 3 := ![0, 0, 0, 0, 1, 1, 2, 2, 1, 1, 1, 1, 2, 2, 2, 2]

theorem srcS_spec (e : Fin sideCode.edges.length) (h : (sideCode.edges.get e).1 < 12) :
    (⟨(sideCode.edges.get e).1, h⟩ : Fin 12) = srcS e := by
  revert h; revert e; decide

theorem dstS_spec (e : Fin sideCode.edges.length) (h : (sideCode.edges.get e).2 < 3) :
    (⟨(sideCode.edges.get e).2, h⟩ : Fin 3) = dstS e := by
  revert h; revert e; decide

theorem sum_append {M : Type*} [AddCommMonoid M] (F : (Fin 12 → Fin 8) → M) :
    ∑ left, F left = ∑ t : Fin 4 → Fin 8, ∑ u : Fin 8 → Fin 8, F (Fin.append t u) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.appendEquiv 4 8) _ _ (fun _ => rfl)).symm

/-- **The value of the gadget of the expectation of the sides** as a sum over the colours of the further vertices
and of `w, y, y'`. -/
theorem tensor_sideGadget_sum (w : Fin 4 → Fin 8) :
    (sideGadget R hL hR).tensor (fun j => .inl (w j)) =
      ∑ u : Fin 8 → Fin 8, ∑ right : Fin 3 → Fin 8,
        ∏ e : Fin 16, P.block (Fin.append w u (srcS e)) (right (dstS e)) ^ sideCount e := by
  unfold ResidueBoundaryGadget.tensor
  rw [ite_eq_left (fun i => (channelContour_eq false i).symm ▸ rfl)]
  have hr : (fun v => (portState (sideGadget R hL hR).ports (fun j => (.inl (w j) : Fin 8 ⊕ Fin 8))
      (.inr v)).bind rightState) = fun _ => none := funext (portState_inr_none (sideGadget R hL hR) w)
  rw [hr]
  set pins := fun v => (portState (sideGadget R hL hR).ports (fun j => (.inl (w j) : Fin 8 ⊕ Fin 8))
      (.inl v)).bind leftState with hpins
  have pin_at (i : Fin 4) : pins (Fin.castAdd 8 i) = some (w i) :=
    portState_inl_port (sideGadget R hL hR) (lp := Fin.castAdd 8) (fun _ => rfl) w i
  have pin_off (j : Fin 8) : pins (Fin.natAdd 4 j) = none := by
    refine portState_inl_off (sideGadget R hL hR) (lp := Fin.castAdd 8) (fun _ => rfl) w _ ?_
    rintro ⟨i, hi⟩
    have := congrArg Fin.val hi
    simp only [Fin.val_castAdd, Fin.val_natAdd] at this
    omega
  unfold FieldedInput.pinnedValue
  refine (weightedEdgeTableValue_replicateEdgeOccurrences planeS sideCount P.block _ _).trans ?_
  unfold weightedEdgeTableValue
  refine (sum_append (M := P.field.K) _).trans ?_
  rw [Finset.sum_eq_single w]
  · refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun right _ => ?_
    change _ * (∏ v : Fin (4 + 8), pinnedMarkWeight P.leftFields.get [] (pins v) (Fin.append w u v)) *
      (∏ v : Fin 3, pinnedMarkWeight P.rightFields.get [] none (right v)) = _
    rw [Fin.prod_univ_add]
    simp only [pin_at, pin_off, Fin.append_left, Fin.append_right, pinnedMarkWeight_some, pinnedMarkWeight_none,
      ite_true, List.map_nil, List.prod_nil, Finset.prod_const_one, mul_one]
    refine Finset.prod_congr rfl fun e _ => ?_
    exact congrArg₂ (fun x y => P.block x y ^ sideCount e) (congrArg (Fin.append w u) (srcS_spec e _))
      (congrArg right (dstS_spec e _))
  · intro t _ ne
    apply Finset.sum_eq_zero
    intro u _
    apply Finset.sum_eq_zero
    intro right _
    obtain ⟨i, hi⟩ : ∃ i, t i ≠ w i := by
      by_contra! all
      exact ne (funext all)
    change _ * (∏ v : Fin (4 + 8), pinnedMarkWeight P.leftFields.get [] (pins v) (Fin.append t u v)) * _ = 0
    rw [Fin.prod_univ_add, Finset.prod_eq_zero (i := i) (Finset.mem_univ _)
      (by rw [pin_at, Fin.append_left, pinnedMarkWeight_some, ite_eq_right_iff]; exact fun h => absurd h hi)]
    simp
  · simp

/-- The terminal ends of the first eight edges. -/
def tsrc : Fin 8 → Fin 4 := ![3, 0, 2, 1, 3, 0, 2, 1]

/-- The right ends of the first eight edges. -/
def tdst : Fin 8 → Fin 3 := ![0, 0, 0, 0, 1, 1, 2, 2]

/-- The multiplicities of the first eight edges. -/
def tcnt : Fin 8 → ℕ := ![7, 1, 1, 7, 1, 7, 7, 1]

/-- The right ends of the edges at the further vertices. -/
def fdst : Fin 8 → Fin 3 := ![1, 1, 1, 1, 2, 2, 2, 2]

theorem srcS_castAdd : ∀ i : Fin 8, srcS (Fin.castAdd 8 i) = Fin.castAdd 8 (tsrc i) := by decide
theorem dstS_castAdd : ∀ i : Fin 8, dstS (Fin.castAdd 8 i) = tdst i := by decide
theorem sideCount_castAdd : ∀ i : Fin 8, sideCount (Fin.castAdd 8 i) = tcnt i := by decide
theorem srcS_natAdd : ∀ j : Fin 8, srcS (Fin.natAdd 8 j) = Fin.natAdd 4 j := by decide
theorem dstS_natAdd : ∀ j : Fin 8, dstS (Fin.natAdd 8 j) = fdst j := by decide
theorem sideCount_natAdd : ∀ j : Fin 8, sideCount (Fin.natAdd 8 j) = 2 := by decide

theorem prod_side_split (w : Fin 4 → Fin 8) (u : Fin 8 → Fin 8) (right : Fin 3 → Fin 8) :
    ∏ e : Fin 16, P.block (Fin.append w u (srcS e)) (right (dstS e)) ^ sideCount e =
      (∏ i : Fin 8, P.block (w (tsrc i)) (right (tdst i)) ^ tcnt i) *
        ∏ j : Fin 8, P.block (u j) (right (fdst j)) ^ 2 := by
  refine (Fin.prod_univ_add (a := 8) (b := 8) _).trans ?_
  simp only [srcS_castAdd, dstS_castAdd, sideCount_castAdd, srcS_natAdd, dstS_natAdd, sideCount_natAdd,
    Fin.append_left, Fin.append_right]

end Side

theorem e_four_mul_ite (L : ZMod 8) : e (4 * L) = if 4 * L = 0 then 1 else -1 := by
  rcases (by revert L; decide : ∀ L : ZMod 8, 4 * L = 0 ∨ 4 * L = 4) L with h | h
  · rw [h, e_zero, ite_eq_left rfl]
  · rw [h, e_four, ite_eq_right (by decide)]

/-- The sum over a right vertex with four further vertices: `∑_y ζ^{yL} (8 [2y = 0])⁴ = 8⁴ · 2 [4L = 0]`. -/
theorem sum_further (L : ZMod 8) :
    ∑ r : Fin 8, e (zc r * L) * (if 2 * zc r = 0 then (8 : ℂ) else 0) ^ 4 = 4096 * (if 4 * L = 0 then 2 else 0) := by
  have split : ∀ r : ZMod 8, e (r * L) * (if 2 * r = 0 then (8 : ℂ) else 0) ^ 4 =
      if 2 * r = 0 then 4096 * e (r * L) else 0 := by
    intro r
    split_ifs <;> norm_num [mul_comm]
  change ∑ r : ZMod 8, e (r * L) * (if 2 * r = 0 then (8 : ℂ) else 0) ^ 4 = _
  simp only [split]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero,
    show Finset.univ.filter (fun r : ZMod 8 => 2 * r = 0) = {0, 4} by decide,
    Finset.sum_pair (by decide), zero_mul, e_zero, e_four_mul_ite]
  split_ifs <;> norm_num

/-- `[c - a = d - b, c - a even]`. -/
def sideInd (a b c d : ZMod 8) : ℂ := if c - a = d - b ∧ 4 * (c - a) = 0 then 1 else 0

theorem side_conditions (a b c d : ZMod 8) :
    (7 * b + d + a + 7 * c = 0 ∧ 4 * (b + 7 * d) = 0 ∧ 4 * (7 * a + c) = 0) ↔
      (c - a = d - b ∧ 4 * (c - a) = 0) := by
  have h8 : (8 : ZMod 8) = 0 := rfl
  constructor
  · rintro ⟨h0, -, h2⟩
    exact ⟨by linear_combination (-1 : ZMod 8) * h0 + (b + c) * h8, by linear_combination h2 - 4 * a * h8⟩
  · rintro ⟨hs, ht⟩
    exact ⟨by linear_combination (-1 : ZMod 8) * hs + (b + c) * h8,
      by linear_combination 4 * hs - ht + 4 * d * h8, by linear_combination ht + 4 * a * h8⟩

section SideValue

variable {P : Presentation 8 8} {R : ResiduePalette P} {hL : R.leftOrder ∣ 2} {hR : R.rightOrder ∣ 2}
  (embed : P.field.K →+* ℂ) (fourier : ∀ x y : Fin 8, embed (P.block x y) = e (x.val * y.val))

include fourier in
/-- **The value of the gadget of the expectation of the sides**: at the terminal colours `z, z', x', x` it is
`2²⁹ [z - x = z' - x' ∈ {0, 2, 4, 6}]`. -/
theorem embed_tensor_sideGadget (w : Fin 4 → Fin 8) :
    embed ((sideGadget R hL hR).tensor (fun j => .inl (w j))) =
      536870912 * sideInd (zc (w 2)) (zc (w 3)) (zc (w 1)) (zc (w 0)) := by
  rw [tensor_sideGadget_sum, map_sum]
  simp only [map_sum, prod_side_split, map_mul, map_prod, map_pow, fourier, natCast_val_eq, e_pow]
  have first : ∀ right : Fin 3 → Fin 8, ∏ i : Fin 8, e (((tcnt i : ℕ) : ZMod 8) * (zc (w (tsrc i)) * zc (right (tdst i)))) =
      e (zc (right 0) * (7 * zc (w 3) + zc (w 0) + zc (w 2) + 7 * zc (w 1))) *
        e (zc (right 1) * (zc (w 3) + 7 * zc (w 0))) * e (zc (right 2) * (7 * zc (w 2) + zc (w 1))) := by
    intro right
    rw [Fin.prod_univ_eight]
    simp only [tsrc, tdst, tcnt, Matrix.cons_val, ← e_add]
    congr 1
    push_cast
    ring
  simp only [first]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  have further : ∀ right : Fin 3 → Fin 8,
      ∑ u : Fin 8 → Fin 8, ∏ j : Fin 8, e (((2 : ℕ) : ZMod 8) * (zc (u j) * zc (right (fdst j)))) =
        (if 2 * zc (right 1) = 0 then (8 : ℂ) else 0) ^ 4 * (if 2 * zc (right 2) = 0 then (8 : ℂ) else 0) ^ 4 := by
    intro right
    rw [← Fintype.prod_sum (fun j (x : Fin 8) => e (((2 : ℕ) : ZMod 8) * (zc x * zc (right (fdst j)))))]
    have each : ∀ j : Fin 8, ∑ x : Fin 8, e (((2 : ℕ) : ZMod 8) * (zc x * zc (right (fdst j)))) =
        if 2 * zc (right (fdst j)) = 0 then 8 else 0 := by
      intro j
      rw [← sum_e_zc]
      exact Finset.sum_congr rfl fun x _ => by push_cast; ring_nf
    simp only [each]
    simp only [Fin.prod_univ_eight, fdst, Matrix.cons_val]
    ring
  simp only [further]
  have regroup : ∀ right : Fin 3 → Fin 8,
      e (zc (right 0) * (7 * zc (w 3) + zc (w 0) + zc (w 2) + 7 * zc (w 1))) *
        e (zc (right 1) * (zc (w 3) + 7 * zc (w 0))) * e (zc (right 2) * (7 * zc (w 2) + zc (w 1))) *
        ((if 2 * zc (right 1) = 0 then (8 : ℂ) else 0) ^ 4 * (if 2 * zc (right 2) = 0 then (8 : ℂ) else 0) ^ 4) =
      e (zc (right 0) * (7 * zc (w 3) + zc (w 0) + zc (w 2) + 7 * zc (w 1))) *
        (e (zc (right 1) * (zc (w 3) + 7 * zc (w 0))) * (if 2 * zc (right 1) = 0 then (8 : ℂ) else 0) ^ 4) *
        (e (zc (right 2) * (7 * zc (w 2) + zc (w 1))) * (if 2 * zc (right 2) = 0 then (8 : ℂ) else 0) ^ 4) := by
    intro right; ring
  simp only [regroup]
  rw [sum_three_mul' (fun r : Fin 8 => e (zc r * (7 * zc (w 3) + zc (w 0) + zc (w 2) + 7 * zc (w 1))))
    (fun r : Fin 8 => e (zc r * (zc (w 3) + 7 * zc (w 0))) * (if 2 * zc r = 0 then (8 : ℂ) else 0) ^ 4)
    (fun r : Fin 8 => e (zc r * (7 * zc (w 2) + zc (w 1))) * (if 2 * zc r = 0 then (8 : ℂ) else 0) ^ 4),
    sum_e_zc, sum_further, sum_further]
  unfold sideInd
  simp only [← side_conditions]
  by_cases h0 : 7 * zc (w 3) + zc (w 0) + zc (w 2) + 7 * zc (w 1) = 0 <;>
    by_cases h1 : 4 * (zc (w 3) + 7 * zc (w 0)) = 0 <;> by_cases h2 : 4 * (7 * zc (w 2) + zc (w 1)) = 0 <;>
    simp [h0, h1, h2] <;> norm_num

variable (R hL hR) in
include fourier in
/-- **The table of the expectation of the sides**: at the output `(a, b)` and the input `(c, d)` of left colours it
reads `2²⁹ [c - a = d - b, c - a even]` in `ℂ`. -/
theorem table_sideOperator (a b c d : Fin 8) :
    embed ((sideOperator R hL hR).table ![.inl a, .inl b] ![.inl c, .inl d]) =
      536870912 * sideInd (zc a) (zc b) (zc c) (zc d) := by
  rw [MarkedRectangularOperator.table, Matrix.of_apply, sideOperator_gadget,
    show (operatorContour ![(.inl c : Fin 8 ⊕ Fin 8), .inl d] ![.inl a, .inl b]) =
      fun j => .inl (![d, c, a, b] j) by funext j; fin_cases j <;> rfl,
    embed_tensor_sideGadget embed fourier]
  rfl

end SideValue


end SymPlGH.Paper.LeafF8
