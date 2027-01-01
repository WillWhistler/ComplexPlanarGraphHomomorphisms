module

public import SymPlGH.Evaluation.Odd.Typed.ThetaFrame
public import SymPlGH.Problem.Marked.MarkedRectangularOperator
public import SymPlGH.Problem.TwoSorted.TwoSortedPeriodicBundle
public import SymPlGH.Problem.Native.NativePhysicalHostChart
public import SymPlGH.Problem.Marked.MarkedOrderedReindex
public import SymPlGH.Problem.CycleKernelAlgebra

/-!
# The theta wires

Lemma 15.6: the identity of a typed letter `V_(s,u)` is an
actual map. In the residue palette a strand is realized up to a nonzero scalar by the theta
gadget: two ports on the shore `s` joined by `m` internally disjoint paths of length two,
each with one edge at the input port and `h - 1` parallel edges at the output port, where `h`
is a period of the block. A centre has degree `h`, so it obeys the residue law; the input
port has degree `m` and the output port degree `m (h - 1)`, so the gadget is a marked
operator at the current `-m`. Its tensor is `(Σ_k B(x,k) B(y,k)^{h-1})^m`, which is
`q^m δ_{xy}` for a block whose complex reading is Hadamard with entries of order dividing
`h`. Choosing `m ≡ -u` gives a strand at every current `u`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Typed

open SymPlGH.TwoSorted PlanarCounting.Statement
open scoped BigOperators

/-- The edges of a theta code numbered by their centre and their port. -/
def thetaEdges {m : ℕ} {g : SymPlGH.TwoSorted.GraphCode} (len : g.edges.length = m * 2) :
    Fin m × Fin 2 ≃ Fin g.edges.length :=
  finProdFinEquiv.trans (finCongr len.symm)

/-- The theta edge indexed by `(k, a)` has position `a + 2k` in the edge list. -/
theorem thetaEdges_val {m : ℕ} {g : SymPlGH.TwoSorted.GraphCode} (len : g.edges.length = m * 2)
    (x : Fin m × Fin 2) : (thetaEdges len x).val = x.2.val + 2 * x.1.val := by
  simp [thetaEdges, finProdFinEquiv]

/-- The position of the theta edge `(k, a)` is `a` modulo two. -/
theorem thetaEdges_mod {m : ℕ} {g : SymPlGH.TwoSorted.GraphCode} (len : g.edges.length = m * 2)
    (x : Fin m × Fin 2) : (thetaEdges len x).val % 2 = x.2.val := by
  rw [thetaEdges_val]
  have := x.2.isLt
  omega

/-- The position of the theta edge `(k, a)` divided by two is `k`. -/
theorem thetaEdges_div {m : ℕ} {g : SymPlGH.TwoSorted.GraphCode} (len : g.edges.length = m * 2)
    (x : Fin m × Fin 2) : (thetaEdges len x).val / 2 = x.1.val := by
  rw [thetaEdges_val]
  have := x.2.isLt
  omega

/-- A product over the edges of a theta code, path by path. -/
theorem prod_thetaEdges {M : Type*} [CommMonoid M] {m : ℕ} {g : SymPlGH.TwoSorted.GraphCode}
    (len : g.edges.length = m * 2) (f : Fin g.edges.length → M) :
    ∏ e, f e = ∏ i : Fin m, ∏ s : Fin 2, f (thetaEdges len (i, s)) := by
  exact (Fintype.prod_equiv (thetaEdges len) (fun x => f (thetaEdges len x)) f (fun _ => rfl)).symm.trans
    (Fintype.prod_prod_type _)

/-- The copy count of a theta edge: one edge at the input port, `h - 1` at the output. -/
def thetaCount (h : ℕ) {g : SymPlGH.TwoSorted.GraphCode} (e : Fin g.edges.length) : ℕ :=
  if e.val % 2 = 0 then 1 else h - 1

/-- Summing a function of the copy count over the edges at one centre. -/
theorem sum_centre {m h : ℕ} (hpos : 0 < h) {g : SymPlGH.TwoSorted.GraphCode}
    (len : g.edges.length = m * 2) (k : Fin m) :
    ∑ e ∈ Finset.univ.filter (fun e : Fin g.edges.length => e.val / 2 = k.val), thetaCount h e = h := by
  rw [Finset.sum_filter, ← (thetaEdges len).sum_comp, Fintype.sum_prod_type]
  simp only [thetaEdges_div, thetaCount, thetaEdges_mod, Fin.sum_univ_two, Fin.val_zero, Fin.val_one]
  simp only [Fin.val_eq_val, Finset.sum_add_distrib]
  simp
  omega

/-- Summing the copy count over the edges at one port. -/
theorem sum_port {m h : ℕ} {g : SymPlGH.TwoSorted.GraphCode}
    (len : g.edges.length = m * 2) (a : Fin 2) :
    ∑ e ∈ Finset.univ.filter (fun e : Fin g.edges.length => e.val % 2 = a.val), thetaCount h e =
      m * (if a.val = 0 then 1 else h - 1) := by
  rw [Finset.sum_filter, ← (thetaEdges len).sum_comp, Fintype.sum_prod_type]
  simp only [thetaEdges_mod, thetaCount]
  fin_cases a <;> simp

variable {q : ℕ} {P : Presentation q q} (R : ResiduePalette P)

/-- The left theta graph: `m` paths, one edge at the input port, `h - 1` at the output port. -/
def leftThetaPlane (m h : ℕ) : PlaneInput :=
  (leftThetaFrame m).replicateEdgeOccurrences (thetaCount h)

/-- The right theta graph. -/
def rightThetaPlane (m h : ℕ) : PlaneInput :=
  (rightThetaFrame m).replicateEdgeOccurrences (thetaCount h)

/-- In the left theta plane graph every right vertex has degree `h`. -/
theorem leftThetaPlane_rightDegree {m h : ℕ} (hpos : 0 < h) (k : Fin m) :
    (leftThetaPlane m h).val.rightDegree k = h := by
  change ((leftThetaCode m).replicateEdgeOccurrences (thetaCount h)).rightDegree k = h
  rw [GraphCode.rightDegree_replicateEdgeOccurrences]
  convert sum_centre hpos (leftThetaCode_length m) k using 3
  rw [leftThetaCode_get]

/-- In the right theta plane graph every left vertex has degree `h`. -/
theorem rightThetaPlane_leftDegree {m h : ℕ} (hpos : 0 < h) (k : Fin m) :
    (rightThetaPlane m h).val.leftDegree k = h := by
  change ((rightThetaCode m).replicateEdgeOccurrences (thetaCount h)).leftDegree k = h
  rw [GraphCode.leftDegree_replicateEdgeOccurrences]
  convert sum_centre hpos (rightThetaCode_length m) k using 3
  rw [rightThetaCode_get]

/-- In the left theta plane graph the two port vertices have degrees `m` and `m(h-1)`. -/
theorem leftThetaPlane_leftDegree {m h : ℕ} (a : Fin 2) :
    (leftThetaPlane m h).val.leftDegree a = m * (if a.val = 0 then 1 else h - 1) := by
  change ((leftThetaCode m).replicateEdgeOccurrences (thetaCount h)).leftDegree a = _
  rw [GraphCode.leftDegree_replicateEdgeOccurrences]
  convert sum_port (h := h) (leftThetaCode_length m) a using 3
  rw [leftThetaCode_get]

/-- In the right theta plane graph the two port vertices have degrees `m` and `m(h-1)`. -/
theorem rightThetaPlane_rightDegree {m h : ℕ} (a : Fin 2) :
    (rightThetaPlane m h).val.rightDegree a = m * (if a.val = 0 then 1 else h - 1) := by
  change ((rightThetaCode m).replicateEdgeOccurrences (thetaCount h)).rightDegree a = _
  rw [GraphCode.rightDegree_replicateEdgeOccurrences]
  convert sum_port (h := h) (rightThetaCode_length m) a using 3
  rw [rightThetaCode_get]

/-- The left theta gadget, with its two ports in order. -/
def leftThetaGadget (m h : ℕ) (hpos : 0 < h) (rightDiv : R.rightOrder ∣ h) :
    ResidueBoundaryGadget R (fun _ : Fin 2 => false) where
  input := noFieldsInput P (leftThetaPlane m h)
  ports := leftThetaPorts m
  typed := fun _ => rfl
  ordered := (leftThetaFrame_ordered m).replicateEdgeOccurrences (leftThetaFrame m) (thetaCount h)
  legal := by
    constructor
    · intro v off
      exact (off ⟨v, rfl⟩).elim
    · intro v _
      change 0 % R.rightOrder = (leftThetaPlane m h).val.rightDegree v % R.rightOrder
      rw [leftThetaPlane_rightDegree (m := m) hpos v, Nat.zero_mod, Nat.mod_eq_zero_of_dvd rightDiv]

/-- The right theta gadget, with its two ports in order. -/
def rightThetaGadget (m h : ℕ) (hpos : 0 < h) (leftDiv : R.leftOrder ∣ h) :
    ResidueBoundaryGadget R (fun _ : Fin 2 => true) where
  input := noFieldsInput P (rightThetaPlane m h)
  ports := rightThetaPorts m
  typed := fun _ => rfl
  ordered := (rightThetaFrame_ordered m).replicateEdgeOccurrences (rightThetaFrame m) (thetaCount h)
  legal := by
    constructor
    · intro v _
      change 0 % R.leftOrder = (rightThetaPlane m h).val.leftDegree v % R.leftOrder
      rw [rightThetaPlane_leftDegree (m := m) hpos v, Nat.zero_mod, Nat.mod_eq_zero_of_dvd leftDiv]
    · intro v off
      exact (off ⟨v, rfl⟩).elim

/-- The left port currents of the left theta gadget are the port degrees read modulo the left
    order. -/
theorem leftThetaGadget_portCurrent (m h : ℕ) (hpos : 0 < h) (rightDiv : R.rightOrder ∣ h) (a : Fin 2) :
    ((leftThetaGadget R m h hpos rightDiv).portCurrent a).1 =
      ((m * (if a.val = 0 then 1 else h - 1) : ℕ) : ZMod R.leftOrder) := by
  change ((leftThetaPlane m h).val.leftDegree a : ZMod R.leftOrder) - (([] : List (Fin P.leftFields.length)).map R.left_grade).sum = _
  rw [leftThetaPlane_leftDegree]
  simp

/-- The right port currents of the right theta gadget are the port degrees read modulo the right
    order. -/
theorem rightThetaGadget_portCurrent (m h : ℕ) (hpos : 0 < h) (leftDiv : R.leftOrder ∣ h) (a : Fin 2) :
    ((rightThetaGadget R m h hpos leftDiv).portCurrent a).2 =
      ((m * (if a.val = 0 then 1 else h - 1) : ℕ) : ZMod R.rightOrder) := by
  change ((rightThetaPlane m h).val.rightDegree a : ZMod R.rightOrder) - (([] : List (Fin P.rightFields.length)).map R.right_grade).sum = _
  rw [rightThetaPlane_rightDegree]
  simp

/-- The left theta frame with `m` paths has `2m` edges. -/
theorem leftThetaFrame_length (m : ℕ) : (leftThetaFrame m).val.edges.length = m * 2 :=
  leftThetaCode_length m

/-- The right theta frame with `m` paths has `2m` edges. -/
theorem rightThetaFrame_length (m : ℕ) : (rightThetaFrame m).val.edges.length = m * 2 :=
  rightThetaCode_length m

/-- The edge at position `e` of the left theta frame joins port `e mod 2` to centre `e / 2`. -/
theorem leftThetaFrame_get (m : ℕ) (e : Fin (leftThetaFrame m).val.edges.length) :
    (leftThetaFrame m).val.edges.get e = (e.val % 2, e.val / 2) := leftThetaCode_get m e

/-- The edge at position `e` of the right theta frame joins centre `e / 2` to port `e mod 2`. -/
theorem rightThetaFrame_get (m : ℕ) (e : Fin (rightThetaFrame m).val.edges.length) :
    (rightThetaFrame m).val.edges.get e = (e.val / 2, e.val % 2) := rightThetaCode_get m e

/-- The edge product of the left theta frame, path by path. -/
theorem leftTheta_edgeProduct {K : Type*} [CommSemiring K] (m h : ℕ) (B : Fin q → Fin q → K)
    (L : Fin 2 → Fin q) (Rt : Fin m → Fin q) :
    (∏ e : Fin (leftThetaFrame m).val.edges.length,
      B (L ⟨((leftThetaFrame m).val.edges.get e).1, ((Classical.choose (leftThetaFrame m).property) e).1⟩)
        (Rt ⟨((leftThetaFrame m).val.edges.get e).2, ((Classical.choose (leftThetaFrame m).property) e).2⟩)
          ^ thetaCount h e) =
      ∏ i : Fin m, (B (L 0) (Rt i) * B (L 1) (Rt i) ^ (h - 1)) := by
  refine (prod_thetaEdges (g := (leftThetaFrame m).val) (leftThetaFrame_length m) _).trans ?_
  apply Finset.prod_congr rfl
  intro i _
  rw [Fin.prod_univ_two]
  have port (s : Fin 2) : (⟨((leftThetaFrame m).val.edges.get (thetaEdges (g := (leftThetaFrame m).val) (leftThetaFrame_length m) (i, s))).1,
      ((Classical.choose (leftThetaFrame m).property) _).1⟩ : Fin 2) = s := by
    apply Fin.ext
    change ((leftThetaFrame m).val.edges.get _).1 = s.val
    rw [leftThetaFrame_get, thetaEdges_mod]
  have centre (s : Fin 2) : (⟨((leftThetaFrame m).val.edges.get (thetaEdges (g := (leftThetaFrame m).val) (leftThetaFrame_length m) (i, s))).2,
      ((Classical.choose (leftThetaFrame m).property) _).2⟩ : Fin m) = i := by
    apply Fin.ext
    change ((leftThetaFrame m).val.edges.get _).2 = i.val
    rw [leftThetaFrame_get, thetaEdges_div]
  have count (s : Fin 2) : thetaCount h (thetaEdges (g := (leftThetaFrame m).val) (leftThetaFrame_length m) (i, s)) =
      if s.val = 0 then 1 else h - 1 := by
    unfold thetaCount
    rw [thetaEdges_mod]
  rw [port, port, centre, centre, count, count]
  simp

/-- The edge product of the right theta frame, path by path. -/
theorem rightTheta_edgeProduct {K : Type*} [CommSemiring K] (m h : ℕ) (B : Fin q → Fin q → K)
    (L : Fin m → Fin q) (Rt : Fin 2 → Fin q) :
    (∏ e : Fin (rightThetaFrame m).val.edges.length,
      B (L ⟨((rightThetaFrame m).val.edges.get e).1, ((Classical.choose (rightThetaFrame m).property) e).1⟩)
        (Rt ⟨((rightThetaFrame m).val.edges.get e).2, ((Classical.choose (rightThetaFrame m).property) e).2⟩)
          ^ thetaCount h e) =
      ∏ i : Fin m, (B (L i) (Rt 0) * B (L i) (Rt 1) ^ (h - 1)) := by
  refine (prod_thetaEdges (g := (rightThetaFrame m).val) (rightThetaFrame_length m) _).trans ?_
  apply Finset.prod_congr rfl
  intro i _
  rw [Fin.prod_univ_two]
  have port (s : Fin 2) : (⟨((rightThetaFrame m).val.edges.get (thetaEdges (g := (rightThetaFrame m).val) (rightThetaFrame_length m) (i, s))).2,
      ((Classical.choose (rightThetaFrame m).property) _).2⟩ : Fin 2) = s := by
    apply Fin.ext
    change ((rightThetaFrame m).val.edges.get _).2 = s.val
    rw [rightThetaFrame_get, thetaEdges_mod]
  have centre (s : Fin 2) : (⟨((rightThetaFrame m).val.edges.get (thetaEdges (g := (rightThetaFrame m).val) (rightThetaFrame_length m) (i, s))).1,
      ((Classical.choose (rightThetaFrame m).property) _).1⟩ : Fin m) = i := by
    apply Fin.ext
    change ((rightThetaFrame m).val.edges.get _).1 = i.val
    rw [rightThetaFrame_get, thetaEdges_div]
  have count (s : Fin 2) : thetaCount h (thetaEdges (g := (rightThetaFrame m).val) (rightThetaFrame_length m) (i, s)) =
      if s.val = 0 then 1 else h - 1 := by
    unfold thetaCount
    rw [thetaEdges_mod]
  rw [port, port, centre, centre, count, count]
  simp

/-- The tensor of the left theta gadget at left colours. -/
theorem leftThetaGadget_tensor (m h : ℕ) (hpos : 0 < h) (rightDiv : R.rightOrder ∣ h)
    (col : Fin 2 → Fin q) :
    (leftThetaGadget R m h hpos rightDiv).tensor (fun i => Sum.inl (col i)) =
      (∑ k, P.block (col 0) k * P.block (col 1) k ^ (h - 1)) ^ m := by
  classical
  refine (ResidueBoundaryGadget.tensor_inl_eq_of_ports _ (Equiv.refl _) (fun _ => rfl) col).trans ?_
  show (noFieldsInput P (leftThetaPlane m h)).pinnedValue (fun i : Fin 2 => some (col i)) (fun _ => none) = _
  refine (noFieldsInput_pinnedValue_eq_weightedEdgeTableValue P (leftThetaPlane m h) _ _).trans ?_
  refine (weightedEdgeTableValue_replicateEdgeOccurrences (leftThetaFrame m) (thetaCount h) P.block _ _).trans ?_
  unfold weightedEdgeTableValue
  simp only [Finset.prod_const_one, mul_one]
  show (∑ L : Fin 2 → Fin q, ∑ Rt : Fin m → Fin q,
      (∏ e : Fin (leftThetaFrame m).val.edges.length,
        P.block (L ⟨((leftThetaFrame m).val.edges.get e).1, ((Classical.choose (leftThetaFrame m).property) e).1⟩)
          (Rt ⟨((leftThetaFrame m).val.edges.get e).2, ((Classical.choose (leftThetaFrame m).property) e).2⟩)
            ^ thetaCount h e) * ∏ v : Fin 2, if L v = col v then (1 : P.field.K) else 0) = _
  simp_rw [leftTheta_edgeProduct (m := m) (h := h) P.block]
  rw [Finset.sum_eq_single col]
  · simp only [ite_true, Finset.prod_const_one, mul_one]
    rw [← Fintype.prod_sum (fun (_ : Fin m) k => P.block (col 0) k * P.block (col 1) k ^ (h - 1)),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · intro L _ ne
    obtain ⟨v, hv⟩ : ∃ v, L v ≠ col v := by
      by_contra all
      push Not at all
      exact ne (funext all)
    apply Finset.sum_eq_zero
    intro Rt _
    rw [Finset.prod_eq_zero (Finset.mem_univ v) (by simp [hv]), mul_zero]
  · intro absent
    exact (absent (Finset.mem_univ _)).elim

/-- At right colours the right theta gadget pins its two right ports. -/
theorem rightThetaGadget_tensor_pins (m h : ℕ) (hpos : 0 < h) (leftDiv : R.leftOrder ∣ h)
    (col : Fin 2 → Fin q) :
    (rightThetaGadget R m h hpos leftDiv).tensor (fun i => Sum.inr (col i)) =
      (noFieldsInput P (rightThetaPlane m h)).pinnedValue (fun _ => none) (fun v : Fin 2 => some (col v)) := by
  classical
  unfold ResidueBoundaryGadget.tensor
  have good : ∀ i : Fin 2, shoreSide (Sum.inr (α := Fin q) (col i)) = (fun _ : Fin 2 => true) i :=
    fun _ => rfl
  rw [ite_eq_left good]
  change (noFieldsInput P (rightThetaPlane m h)).pinnedValue _ _ = _
  congr 1
  · funext v
    have miss : ¬ ∃ i, (rightThetaPorts m) i = Sum.inl v := by
      rintro ⟨i, hit⟩
      cases hit
    change (portState (rightThetaPorts m) _ (Sum.inl v)).bind leftState = none
    unfold portState
    split_ifs with hh
    · exact (miss hh).elim
    · rfl
  · funext v
    have hit : ∃ i, (rightThetaPorts m) i = Sum.inr v := ⟨v, rfl⟩
    change (portState (rightThetaPorts m) _ (Sum.inr v)).bind rightState = some (col v)
    unfold portState
    split_ifs with hh
    · simp only [Option.bind_some, rightState]
      exact congrArg (fun i => some (col i)) (Sum.inr.inj (Classical.choose_spec hh))
    · exact (hh hit).elim

/-- The tensor of the right theta gadget at right colours. -/
theorem rightThetaGadget_tensor (m h : ℕ) (hpos : 0 < h) (leftDiv : R.leftOrder ∣ h)
    (col : Fin 2 → Fin q) :
    (rightThetaGadget R m h hpos leftDiv).tensor (fun i => Sum.inr (col i)) =
      (∑ k, P.block k (col 0) * P.block k (col 1) ^ (h - 1)) ^ m := by
  classical
  rw [rightThetaGadget_tensor_pins]
  refine (noFieldsInput_pinnedValue_eq_weightedEdgeTableValue P (rightThetaPlane m h) _ _).trans ?_
  refine (weightedEdgeTableValue_replicateEdgeOccurrences (rightThetaFrame m) (thetaCount h) P.block _ _).trans ?_
  unfold weightedEdgeTableValue
  simp only [Finset.prod_const_one, mul_one]
  show (∑ L : Fin m → Fin q, ∑ Rt : Fin 2 → Fin q,
      (∏ e : Fin (rightThetaFrame m).val.edges.length,
        P.block (L ⟨((rightThetaFrame m).val.edges.get e).1, ((Classical.choose (rightThetaFrame m).property) e).1⟩)
          (Rt ⟨((rightThetaFrame m).val.edges.get e).2, ((Classical.choose (rightThetaFrame m).property) e).2⟩)
            ^ thetaCount h e) * ∏ v : Fin 2, if Rt v = col v then (1 : P.field.K) else 0) = _
  simp_rw [rightTheta_edgeProduct (m := m) (h := h) P.block]
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single col]
  · simp only [ite_true, Finset.prod_const_one, mul_one]
    rw [← Fintype.prod_sum (fun (_ : Fin m) k => P.block k (col 0) * P.block k (col 1) ^ (h - 1)),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · intro Rt _ ne
    obtain ⟨v, hv⟩ : ∃ v, Rt v ≠ col v := by
      by_contra all
      push Not at all
      exact ne (funext all)
    apply Finset.sum_eq_zero
    intro L _
    rw [Finset.prod_eq_zero (Finset.mem_univ v) (by simp [hv]), mul_zero]
  · intro absent
    exact (absent (Finset.mem_univ _)).elim

/-- A rectangular table vanishes off the typed words at both cuts. -/
theorem table_eq_zero_of_untyped {a b : ℕ} {u : Fin a → Bool} {v : Fin b → Bool}
    {p : Fin a → R.PortCurrent} {p' : Fin b → R.PortCurrent}
    (G : MarkedRectangularOperator R u v p p') (x : Fin a → Fin q ⊕ Fin q) (y : Fin b → Fin q ⊕ Fin q)
    (wrong : ¬ ((∀ j, shoreSide (x j) = u j) ∧ ∀ j, shoreSide (y j) = v j)) : G.table y x = 0 := by
  unfold MarkedRectangularOperator.table ResidueBoundaryGadget.tensor
  rw [Matrix.of_apply, ite_eq_right]
  intro fits
  apply wrong
  constructor
  · intro j
    simpa only [operatorContour, Fin.append_left, Function.comp_apply, Fin.rev_rev]
      using fits (Fin.castAdd b j.rev)
  · intro j
    simpa only [operatorContour, Fin.append_right] using fits (Fin.natAdd a j)

private theorem contour_const (side : Bool) :
    (fun _ : Fin 2 => side) = operatorContour (fun _ : Fin 1 => side) (fun _ : Fin 1 => side) := by
  funext i
  fin_cases i <;> rfl

/-- The colour of a shore. -/
def shoreColour (side : Bool) (x : Fin q) : Fin q ⊕ Fin q := if side then .inr x else .inl x

/-- The number of paths of the theta wire at a current: a positive representative of `-u`. -/
def thetaPaths (n : ℕ) (u : ZMod n) : ℕ := (-u).val + n

/-- The number of theta paths for the current `u`, read modulo `n`, is `-u`. -/
theorem thetaPaths_cast (n : ℕ) [NeZero n] (u : ZMod n) : ((thetaPaths n u : ℕ) : ZMod n) = -u := by
  simp [thetaPaths]

/-- **The strand of a typed letter is actual up to a nonzero scalar** (for Lemma 15.17):
at every shore and every current there is a marked operator from the letter to itself whose
complex table is `q^m` times the identity on the shore's colours. -/
theorem exists_thetaWire (emb : P.field.K →+* ℂ) (h : ℕ) (hpos : 0 < h)
    (leftDiv : R.leftOrder ∣ h) (rightDiv : R.rightOrder ∣ h)
    (hadamard : Matrix.IsHadamard (fun x y => emb (P.block x y)))
    (torsion : ∀ x y, emb (P.block x y) ^ h = 1)
    (side : Bool) (u : R.PortCurrent) :
    ∃ (G : MarkedRectangularOperator R (fun _ : Fin 1 => side) (fun _ : Fin 1 => side)
        (fun _ => u) (fun _ => u)) (m : ℕ), 0 < m ∧
      ∀ (y x : Fin 1 → Fin q ⊕ Fin q), emb (G.table y x) =
        if (∀ j, shoreSide (y j) = side) ∧ y = x then (q : ℂ) ^ m else 0 := by
  have conjPow (x y : Fin q) : emb (P.block x y) ^ (h - 1) = star (emb (P.block x y)) :=
    (SymPlGH.GHStatement.finiteOrderPhase_conjugate_eq_power _ h hpos (torsion x y)).symm
  have rowSum (a b : Fin q) :
      ∑ k, emb (P.block a k) * star (emb (P.block b k)) = if a = b then (q : ℂ) else 0 := by
    have := congrFun (congrFun hadamard.mul_conjTranspose a) b
    simp only [Matrix.smul_apply, Matrix.one_apply,
      Fintype.card_fin, smul_eq_mul, mul_ite, mul_one, mul_zero] at this
    exact this
  have colSum (a b : Fin q) :
      ∑ k, emb (P.block k a) * star (emb (P.block k b)) = if a = b then (q : ℂ) else 0 := by
    have key : (∑ k, star (emb (P.block k b)) * emb (P.block k a)) = if b = a then (q : ℂ) else 0 := by
      have := congrFun (congrFun hadamard.conjTranspose_mul b) a
      simp only [Matrix.smul_apply, Matrix.one_apply, Fintype.card_fin, smul_eq_mul, mul_ite, mul_one,
        mul_zero] at this
      exact this
    calc ∑ k, emb (P.block k a) * star (emb (P.block k b))
        = ∑ k, star (emb (P.block k b)) * emb (P.block k a) :=
          Finset.sum_congr rfl (fun k _ => mul_comm _ _)
      _ = if b = a then (q : ℂ) else 0 := key
      _ = if a = b then (q : ℂ) else 0 := by simp only [eq_comm]
  have leftPos : NeZero R.leftOrder :=
    ⟨fun zero => by rw [zero] at leftDiv; exact hpos.ne' (Nat.eq_zero_of_zero_dvd leftDiv)⟩
  have rightPos : NeZero R.rightOrder :=
    ⟨fun zero => by rw [zero] at rightDiv; exact hpos.ne' (Nat.eq_zero_of_zero_dvd rightDiv)⟩
  have periodZeroL : ((h : ℕ) : ZMod R.leftOrder) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr leftDiv
  have periodZeroR : ((h : ℕ) : ZMod R.rightOrder) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr rightDiv
  have hsub : ((h - 1 : ℕ) : ZMod R.leftOrder) = -1 := by
    rw [Nat.cast_sub (Nat.one_le_of_lt hpos), periodZeroL, Nat.cast_one, zero_sub]
  have hsubR : ((h - 1 : ℕ) : ZMod R.rightOrder) = -1 := by
    rw [Nat.cast_sub (Nat.one_le_of_lt hpos), periodZeroR, Nat.cast_one, zero_sub]
  cases side
  · -- the left shore
    let m := thetaPaths R.leftOrder u.1
    have mPos : 0 < m := Nat.add_pos_right _ (Nat.pos_of_ne_zero (NeZero.ne _))
    let G := leftThetaGadget R m h hpos rightDiv
    refine ⟨{ gadget := contour_const false ▸ G, entry := ?_, exit := ?_ }, m, mPos, ?_⟩
    · intro j
      fin_cases j
      rw [ResidueBoundaryGadget.castMarkedWord_current]
      have := leftThetaGadget_portCurrent R m h hpos rightDiv 0
      simp only [ResiduePalette.CurrentNeutral, Bool.false_eq_true, ↓reduceIte]
      change (G.portCurrent 0 + u).1 = 0
      rw [Prod.fst_add, this]
      simp [m, thetaPaths_cast]
    · intro j
      fin_cases j
      rw [ResidueBoundaryGadget.castMarkedWord_current]
      have := leftThetaGadget_portCurrent R m h hpos rightDiv 1
      simp only [ResiduePalette.CurrentNeutral, Bool.false_eq_true, ↓reduceIte]
      change (G.portCurrent 1 - u).1 = 0
      rw [Prod.fst_sub, this]
      simp only [Fin.val_one, one_ne_zero, ↓reduceIte, Nat.cast_mul, hsub, m, thetaPaths_cast]
      ring
    · intro y x
      by_cases typed : (∀ j, shoreSide (y j) = false) ∧ ∀ j, shoreSide (x j) = false
      · obtain ⟨ty, tx⟩ := typed
        obtain ⟨b, hb⟩ : ∃ b, y 0 = .inl b := by
          rcases hy : y 0 with b | b
          · exact ⟨b, rfl⟩
          · have := ty 0; rw [hy] at this; cases this
        obtain ⟨a, ha⟩ : ∃ a, x 0 = .inl a := by
          rcases hx : x 0 with a | a
          · exact ⟨a, rfl⟩
          · have := tx 0; rw [hx] at this; cases this
        have yeq : y = fun _ => .inl b := funext fun j => by rw [Fin.eq_zero j, hb]
        have xeq : x = fun _ => .inl a := funext fun j => by rw [Fin.eq_zero j, ha]
        subst yeq xeq
        show emb ((contour_const false ▸ G : ResidueBoundaryGadget R _).tensor
          (operatorContour (fun _ : Fin 1 => (Sum.inl a : Fin q ⊕ Fin q)) (fun _ => Sum.inl b))) = _
        rw [ResidueBoundaryGadget.castMarkedWord_tensor]
        have pins : operatorContour (fun _ : Fin 1 => (Sum.inl a : Fin q ⊕ Fin q)) (fun _ => .inl b) =
            fun i : Fin (1 + 1) => (Sum.inl (![a, b] i) : Fin q ⊕ Fin q) := by
          funext i
          fin_cases i <;> rfl
        rw [pins, leftThetaGadget_tensor, map_pow, map_sum]
        simp only [map_mul, map_pow, conjPow, Matrix.cons_val_zero, Matrix.cons_val_one,
          rowSum]
        by_cases same : a = b
        · subst same
          simp [shoreSide]
        · have ne : (fun _ : Fin 1 => (Sum.inl b : Fin q ⊕ Fin q)) ≠ fun _ => .inl a := by
            intro hh
            exact same (Sum.inl.inj (congrFun hh 0)).symm
          simp [same, ne, zero_pow mPos.ne']
      · rw [table_eq_zero_of_untyped R _ x y (fun hh => typed ⟨hh.2, hh.1⟩), map_zero]
        symm
        rw [ite_eq_right]
        rintro ⟨ty, rfl⟩
        exact typed ⟨ty, ty⟩
  · -- the right shore
    let m := thetaPaths R.rightOrder u.2
    have mPos : 0 < m := Nat.add_pos_right _ (Nat.pos_of_ne_zero (NeZero.ne _))
    let G := rightThetaGadget R m h hpos leftDiv
    refine ⟨{ gadget := contour_const true ▸ G, entry := ?_, exit := ?_ }, m, mPos, ?_⟩
    · intro j
      fin_cases j
      rw [ResidueBoundaryGadget.castMarkedWord_current]
      have := rightThetaGadget_portCurrent R m h hpos leftDiv 0
      simp only [ResiduePalette.CurrentNeutral, ↓reduceIte]
      change (G.portCurrent 0 + u).2 = 0
      rw [Prod.snd_add, this]
      simp [m, thetaPaths_cast]
    · intro j
      fin_cases j
      rw [ResidueBoundaryGadget.castMarkedWord_current]
      have := rightThetaGadget_portCurrent R m h hpos leftDiv 1
      simp only [ResiduePalette.CurrentNeutral, ↓reduceIte]
      change (G.portCurrent 1 - u).2 = 0
      rw [Prod.snd_sub, this]
      simp only [Fin.val_one, one_ne_zero, ↓reduceIte, Nat.cast_mul, hsubR, m, thetaPaths_cast]
      ring
    · intro y x
      by_cases typed : (∀ j, shoreSide (y j) = true) ∧ ∀ j, shoreSide (x j) = true
      · obtain ⟨ty, tx⟩ := typed
        obtain ⟨b, hb⟩ : ∃ b, y 0 = .inr b := by
          rcases hy : y 0 with b | b
          · have := ty 0; rw [hy] at this; cases this
          · exact ⟨b, rfl⟩
        obtain ⟨a, ha⟩ : ∃ a, x 0 = .inr a := by
          rcases hx : x 0 with a | a
          · have := tx 0; rw [hx] at this; cases this
          · exact ⟨a, rfl⟩
        have yeq : y = fun _ => .inr b := funext fun j => by rw [Fin.eq_zero j, hb]
        have xeq : x = fun _ => .inr a := funext fun j => by rw [Fin.eq_zero j, ha]
        subst yeq xeq
        show emb ((contour_const true ▸ G : ResidueBoundaryGadget R _).tensor
          (operatorContour (fun _ : Fin 1 => (Sum.inr a : Fin q ⊕ Fin q)) (fun _ => Sum.inr b))) = _
        rw [ResidueBoundaryGadget.castMarkedWord_tensor]
        have pins : operatorContour (fun _ : Fin 1 => (Sum.inr a : Fin q ⊕ Fin q)) (fun _ => .inr b) =
            fun i : Fin (1 + 1) => (Sum.inr (![a, b] i) : Fin q ⊕ Fin q) := by
          funext i
          fin_cases i <;> rfl
        rw [pins, rightThetaGadget_tensor, map_pow, map_sum]
        simp only [map_mul, map_pow, conjPow, Matrix.cons_val_zero, Matrix.cons_val_one,
          colSum]
        by_cases same : a = b
        · subst same
          simp [shoreSide]
        · have ne : (fun _ : Fin 1 => (Sum.inr b : Fin q ⊕ Fin q)) ≠ fun _ => .inr a := by
            intro hh
            exact same (Sum.inr.inj (congrFun hh 0)).symm
          simp [same, ne, zero_pow mPos.ne']
      · rw [table_eq_zero_of_untyped R _ x y (fun hh => typed ⟨hh.2, hh.1⟩), map_zero]
        symm
        rw [ite_eq_right]
        rintro ⟨ty, rfl⟩
        exact typed ⟨ty, ty⟩

end SymPlGH.Evaluation.Odd.Typed
