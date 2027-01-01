module

public import SymPlGH.Paper.EvenWeightsFinite

/-!
# Even weights, part (b), as printed (Lemma 13.7(b))

The matrix `C = (i^{xy})` on `ℤ/4` with sides, of period `8`, with no weight other than the zero
function at the odd degree classes and with weights at the even classes that depend on the colour
modulo `2` only and are of the form (Q) (`IsQuadraticMark`, the zero function included)
(`EvenWeightsPrinted`). A weight is the product of the fields of a vertex; its degree class is the
sum of their grades.

* `parityProperty_printed_left`, `parityProperty_printed_right`: if the colours modulo `2` at which a
  realisable tensor at legs of the colour wire of a side is not zero separate any two legs, the
  tensor is unchanged when `2` is added to the colour of a leg. A gadget with a vertex of odd
  degree class has the zero function there, and the value zero.
* `finite_printed`: finite type at the four-leg neutral contour, from the form (Q).
* `lemma_13_7_b`: the algebra `𝒜` of the colour wire of a side lies in the span of the identity
  and of the translation by `2`; there are at most two labels, and if there are two, `P₀` is the
  sum of the averaging projections of `{0, 2}` and of `{1, 3}` and `P₁ = 1 - P₀`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.EvenWeights

open SymPlGH.TwoSorted PlanarCounting.Statement SymPlGH.Paper SymPlGH.Paper.QuadraticPhase
open scoped BigOperators Classical

/-- **The hypotheses of Lemma 13.7(b)** on a native presentation of `C = (i^{xy})` on `ℤ/4` with
sides: period `8` on both shores; the weight of every list of fields of odd degree class is the zero
function; the weight of every list of fields of even degree class depends on the colour modulo `2`
only and is of the form (Q), which includes the zero function. -/
structure EvenWeightsPrinted (P : Presentation 4 4) (R : ResiduePalette P)
    (embed : P.field.K →+* ℂ) : Prop where
  block : ∀ x y, embed (P.block x y) = phase x y
  leftOrder : R.leftOrder = 8
  rightOrder : R.rightOrder = 8
  leftOdd : ∀ marks : List (Fin P.leftFields.length), Odd (marks.map R.left_grade).sum →
    markWeight embed P.leftFields.get marks = 0
  rightOdd : ∀ marks : List (Fin P.rightFields.length), Odd (marks.map R.right_grade).sum →
    markWeight embed P.rightFields.get marks = 0
  leftEven : ∀ marks : List (Fin P.leftFields.length), Even (marks.map R.left_grade).sum →
    (∀ x, markWeight embed P.leftFields.get marks (x + 2) = markWeight embed P.leftFields.get marks x) ∧
      IsQuadraticMark (markWeight embed P.leftFields.get marks)
  rightEven : ∀ marks : List (Fin P.rightFields.length), Even (marks.map R.right_grade).sum →
    (∀ x, markWeight embed P.rightFields.get marks (x + 2) =
      markWeight embed P.rightFields.get marks x) ∧
      IsQuadraticMark (markWeight embed P.rightFields.get marks)

variable {P : Presentation 4 4} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}

theorem markWeight_single {n : ℕ} (read : Fin n → Fin 4 → P.field.K) (i : Fin n) :
    markWeight embed read [i] = fun x => embed (read i x) := by
  funext x
  simp [markWeight]

/-- Every single field is of the form (Q). -/
theorem isQuadraticMark_field {n : ℕ} (read : Fin n → Fin 4 → P.field.K) (grade : Fin n → ℕ)
    (hodd : ∀ marks : List (Fin n), Odd (marks.map grade).sum → markWeight embed read marks = 0)
    (heven : ∀ marks : List (Fin n), Even (marks.map grade).sum →
      IsQuadraticMark (markWeight embed read marks)) (i : Fin n) :
    IsQuadraticMark (fun x : ZMod 4 => embed (read i x)) := by
  have e := markWeight_single (embed := embed) read i
  rcases Nat.even_or_odd (grade i) with h | h
  · have q := heven [i] (by simpa using h)
    rw [e] at q
    exact q
  · have q := hodd [i] (by simpa using h)
    rw [e] at q
    exact Or.inl q

/-- **Finite type at the four-leg neutral contour** under the hypotheses of Lemma 13.7(b): every
field is of the form (Q) (Lemma 11.3(ii)). -/
theorem finite_printed (hd : EvenWeightsPrinted P R embed) (side : Bool) :
    (ResidueBoundaryGadget.rays R (operatorContour
      (MarkedRectangularOperator.neutralChannelWord side)
      (MarkedRectangularOperator.neutralChannelWord side))).Finite :=
  finite_rays_of_isQuadraticMark hd.block
    (isQuadraticMark_field _ R.left_grade hd.leftOdd fun m h => (hd.leftEven m h).2)
    (isQuadraticMark_field _ R.right_grade hd.rightOdd fun m h => (hd.rightEven m h).2) side

theorem even_eight : Even 8 := ⟨4, rfl⟩

/-- A product with a zero factor at a row vanishes. -/
theorem gadgetSum_eq_zero_row {L Rr F : Type} [Fintype L] [DecidableEq L] [Fintype Rr] [DecidableEq Rr] [Fintype F]
    (row : F → L) (col : F → Rr) (m : L → ZMod 4 → ℂ) (w : Rr → ZMod 4 → ℂ)
    (pin : L → Option (ZMod 4)) (v : L) (hv : m v = 0) : gadgetSum row col m w pin = 0 := by
  unfold gadgetSum
  refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
  rw [Finset.prod_eq_zero (Finset.mem_univ v) (by simp [pinWeight, hv])]
  simp

/-- A product with a zero factor at a column vanishes. -/
theorem gadgetSum_eq_zero_col {L Rr F : Type} [Fintype L] [DecidableEq L] [Fintype Rr] [DecidableEq Rr] [Fintype F]
    (row : F → L) (col : F → Rr) (m : L → ZMod 4 → ℂ) (w : Rr → ZMod 4 → ℂ)
    (pin : L → Option (ZMod 4)) (c : Rr) (hc : w c = 0) : gadgetSum row col m w pin = 0 := by
  unfold gadgetSum
  refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
  rw [Finset.prod_eq_zero (Finset.mem_univ c) (by simp [hc])]
  simp

theorem parityProperty_of_zero {k : ℕ} {f : (Fin k → ZMod 4) → ℂ} (hf : ∀ a, f a = 0) :
    ParityProperty (Equiv.refl (ZMod 4)) f :=
  fun _ u _ => (hf _).trans (hf u).symm

variable {k : ℕ} {word : Fin k → Bool} (G : ResidueBoundaryGadget R word)

/-- With period `8` and every vertex of even degree class, every vertex of a native gadget whose
ports are all neutral on one shore has even degree. -/
theorem even_shoreDegree_printed (hd : EvenWeightsPrinted P R embed) (side : Bool)
    (hword : ∀ i, word i = side) (neutral : ∀ i, R.CurrentNeutral side (G.portCurrent i))
    (hl : ∀ v, Even ((G.input.leftMarks v).map R.left_grade).sum)
    (hr : ∀ c, Even ((G.input.rightMarks c).map R.right_grade).sum)
    (v : ShoreVertices G.input.graph.val) : Even (shoreDegree G.input.graph.val v) := by
  have lo : Even R.leftOrder := hd.leftOrder ▸ even_eight
  have ro : Even R.rightOrder := hd.rightOrder ▸ even_eight
  by_cases hv : v ∈ Set.range G.ports
  · obtain ⟨i, rfl⟩ := hv
    have hn := neutral i
    have typed := G.typed i
    rw [hword] at typed
    unfold ResidueBoundaryGadget.portCurrent ResiduePalette.vertexCurrent ResiduePalette.currentAt
      ResiduePalette.CurrentNeutral at hn
    generalize G.ports i = w at hn typed
    cases side
    · rcases w with w | w
      · simp only [Bool.false_eq_true, ite_false, Sum.elim_inl] at hn
        exact even_of_cast_sub_eq_zero lo (hl w) (by exact_mod_cast hn)
      · exact absurd typed (by simp [shoreSide])
    · rcases w with w | w
      · exact absurd typed (by simp [shoreSide])
      · simp only [ite_true, Sum.elim_inr] at hn
        exact even_of_cast_sub_eq_zero ro (hr w) (by exact_mod_cast hn)
  · rcases v with w | w
    · exact even_of_mod_eq lo (hl w) (G.legal.1 w hv)
    · exact even_of_mod_eq ro (hr w) (G.legal.2 w hv)

/-- **Lemma 13.7(b), first assertion, on the left shore**: if the colours modulo `2` at which a
realisable tensor at legs of the colour wire of the left side is not zero separate any two legs,
the tensor is unchanged when `2` is added to the colour of a leg. -/
theorem parityProperty_printed_left (hd : EvenWeightsPrinted P R embed) (hword : ∀ i, word i = false)
    (neutral : ∀ i, R.CurrentNeutral false (G.portCurrent i)) :
    ParityProperty (Equiv.refl (ZMod 4)) fun a : Fin k → ZMod 4 => embed (G.tensor fun j => .inl (a j)) := by
  have hl : ∀ j, ∃ v, G.ports j = .inl v := by
    intro j
    have t := G.typed j
    rw [hword] at t
    generalize G.ports j = w at t
    rcases w with v | v
    · exact ⟨v, rfl⟩
    · exact absurd t (by simp [shoreSide])
  choose lp hlp using hl
  have eq : (fun a : Fin k → ZMod 4 => embed (G.tensor fun j => .inl (a j))) =
      fun a => gadgetSum (rowOf G.input.graph.val (Classical.choose G.input.graph.property))
        (colOf G.input.graph.val (Classical.choose G.input.graph.property))
        (fun v => markWeight embed P.leftFields.get (G.input.leftMarks v))
        (fun c => markWeight embed P.rightFields.get (G.input.rightMarks c)) (leftPinOf G a) :=
    funext fun a => embed_tensor_left G hword hd.block a
  by_cases hrow : ∀ v, Even ((G.input.leftMarks v).map R.left_grade).sum
  swap
  · obtain ⟨v, hv⟩ := not_forall.mp hrow
    refine parityProperty_of_zero fun a => ?_
    rw [embed_tensor_left G hword hd.block a]
    exact gadgetSum_eq_zero_row (rowOf G.input.graph.val (Classical.choose G.input.graph.property))
      (colOf G.input.graph.val (Classical.choose G.input.graph.property))
      (fun v => markWeight embed P.leftFields.get (G.input.leftMarks v))
      (fun c => markWeight embed P.rightFields.get (G.input.rightMarks c)) (leftPinOf G a) v
      (hd.leftOdd _ (Nat.not_even_iff_odd.mp hv))
  by_cases hcol : ∀ c, Even ((G.input.rightMarks c).map R.right_grade).sum
  swap
  · obtain ⟨c, hc⟩ := not_forall.mp hcol
    refine parityProperty_of_zero fun a => ?_
    rw [embed_tensor_left G hword hd.block a]
    exact gadgetSum_eq_zero_col (rowOf G.input.graph.val (Classical.choose G.input.graph.property))
      (colOf G.input.graph.val (Classical.choose G.input.graph.property))
      (fun v => markWeight embed P.leftFields.get (G.input.leftMarks v))
      (fun c => markWeight embed P.rightFields.get (G.input.rightMarks c)) (leftPinOf G a) c
      (hd.rightOdd _ (Nat.not_even_iff_odd.mp hc))
  rw [eq]
  have heven := even_shoreDegree_printed G hd false hword neutral hrow hcol
  exact parityProperty_gadgetSum (row := rowOf G.input.graph.val (Classical.choose G.input.graph.property))
    (col := colOf G.input.graph.val (Classical.choose G.input.graph.property)) lp (leftPinOf G)
    (fun a j => leftPinOf_port G hlp a j) (fun a v hv => leftPinOf_off G hlp a v hv)
    (m := fun v => markWeight embed P.leftFields.get (G.input.leftMarks v))
    (fun v x => (hd.leftEven _ (hrow v)).1 x)
    (w := fun c => markWeight embed P.rightFields.get (G.input.rightMarks c))
    (fun c y => (hd.rightEven _ (hcol c)).1 y)
    (fun c => by
      have hc := heven (.inr c)
      simp only [shoreDegree, Sum.elim_inr, GraphCode.rightDegree] at hc
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      have : (Finset.univ.filter fun f => colOf G.input.graph.val
          (Classical.choose G.input.graph.property) f = c) =
          Finset.univ.filter fun e : Fin G.input.graph.val.edges.length =>
            (G.input.graph.val.edges.get e).2 = c.val := by
        ext f; simp [colOf, Fin.ext_iff]
      rw [this]
      exact (ZMod.natCast_eq_zero_iff_even).mpr hc)
    (rowAdmissible_trace_mul G.input.graph G.ports G.ordered lp hlp heven)

/-- **Lemma 13.7(b), first assertion, on the right shore.** -/
theorem parityProperty_printed_right (hd : EvenWeightsPrinted P R embed) (hword : ∀ i, word i = true)
    (neutral : ∀ i, R.CurrentNeutral true (G.portCurrent i)) :
    ParityProperty (Equiv.refl (ZMod 4)) fun a : Fin k → ZMod 4 => embed (G.tensor fun j => .inr (a j)) := by
  have hr : ∀ j, ∃ c, G.ports j = .inr c := by
    intro j
    have t := G.typed j
    rw [hword] at t
    generalize G.ports j = w at t
    rcases w with v | v
    · exact absurd t (by simp [shoreSide])
    · exact ⟨v, rfl⟩
  choose rp hrp using hr
  have eq : (fun a : Fin k → ZMod 4 => embed (G.tensor fun j => .inr (a j))) =
      fun a => gadgetSum (colOf G.input.graph.val (Classical.choose G.input.graph.property))
        (rowOf G.input.graph.val (Classical.choose G.input.graph.property))
        (fun c => markWeight embed P.rightFields.get (G.input.rightMarks c))
        (fun v => markWeight embed P.leftFields.get (G.input.leftMarks v)) (rightPinOf G a) :=
    funext fun a => embed_tensor_right G hword hd.block a
  by_cases hrow : ∀ v, Even ((G.input.leftMarks v).map R.left_grade).sum
  swap
  · obtain ⟨v, hv⟩ := not_forall.mp hrow
    refine parityProperty_of_zero fun a => ?_
    rw [embed_tensor_right G hword hd.block a]
    exact gadgetSum_eq_zero_col (colOf G.input.graph.val (Classical.choose G.input.graph.property))
      (rowOf G.input.graph.val (Classical.choose G.input.graph.property))
      (fun c => markWeight embed P.rightFields.get (G.input.rightMarks c))
      (fun v => markWeight embed P.leftFields.get (G.input.leftMarks v)) (rightPinOf G a) v
      (hd.leftOdd _ (Nat.not_even_iff_odd.mp hv))
  by_cases hcol : ∀ c, Even ((G.input.rightMarks c).map R.right_grade).sum
  swap
  · obtain ⟨c, hc⟩ := not_forall.mp hcol
    refine parityProperty_of_zero fun a => ?_
    rw [embed_tensor_right G hword hd.block a]
    exact gadgetSum_eq_zero_row (colOf G.input.graph.val (Classical.choose G.input.graph.property))
      (rowOf G.input.graph.val (Classical.choose G.input.graph.property))
      (fun c => markWeight embed P.rightFields.get (G.input.rightMarks c))
      (fun v => markWeight embed P.leftFields.get (G.input.leftMarks v)) (rightPinOf G a) c
      (hd.rightOdd _ (Nat.not_even_iff_odd.mp hc))
  rw [eq]
  have heven := even_shoreDegree_printed G hd true hword neutral hrow hcol
  exact parityProperty_gadgetSum (row := colOf G.input.graph.val (Classical.choose G.input.graph.property))
    (col := rowOf G.input.graph.val (Classical.choose G.input.graph.property)) rp (rightPinOf G)
    (fun a j => rightPinOf_port G hrp a j) (fun a v hv => rightPinOf_off G hrp a v hv)
    (m := fun c => markWeight embed P.rightFields.get (G.input.rightMarks c))
    (fun c x => (hd.rightEven _ (hcol c)).1 x)
    (w := fun v => markWeight embed P.leftFields.get (G.input.leftMarks v))
    (fun v y => (hd.leftEven _ (hrow v)).1 y)
    (fun v => by
      have hc := heven (.inl v)
      simp only [shoreDegree, Sum.elim_inl, GraphCode.leftDegree] at hc
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      have : (Finset.univ.filter fun f => rowOf G.input.graph.val
          (Classical.choose G.input.graph.property) f = v) =
          Finset.univ.filter fun e : Fin G.input.graph.val.edges.length =>
            (G.input.graph.val.edges.get e).1 = v.val := by
        ext f; simp [rowOf, Fin.ext_iff]
      rw [this]
      exact (ZMod.natCast_eq_zero_iff_even).mpr hc)
    (colAdmissible_trace_mul G.input.graph G.ports G.ordered rp hrp heven)

/-- The tensor at the colours of a side, read as colours of `ℤ/4`. -/
def ShoreColours (side : Bool) {n : ℕ} (a : Fin n → ZMod 4) : Fin n → Fin 4 ⊕ Fin 4 :=
  fun j => if side then .inr (a j) else .inl (a j)

/-- **Lemma 13.7(b), first assertion**, on the shore `side`. -/
theorem parityProperty_printed (hd : EvenWeightsPrinted P R embed) (side : Bool)
    (hword : ∀ i, word i = side) (neutral : ∀ i, R.CurrentNeutral side (G.portCurrent i)) :
    ParityProperty (Equiv.refl (ZMod 4)) fun a : Fin k → ZMod 4 => embed (G.tensor (ShoreColours side a)) := by
  cases side
  · exact parityProperty_printed_left G hd hword neutral
  · exact parityProperty_printed_right G hd hword neutral


/-! ### The labels of the colour wire of a side -/

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {colour : I ↪ Fin 4 ⊕ Fin 4}

/-- The colour of `ℤ/4` on the shore `side`. -/
def onSide (side : Bool) (x : ZMod 4) : Fin 4 ⊕ Fin 4 := if side then .inr x else .inl x

/-- **The sum of the averaging projections of `{0, 2}` and of `{1, 3}`** on the colours of a wire:
the entry `1/2` between two colours of one parity, and `0` otherwise. -/
def parityAveraging (colour : I ↪ Fin 4 ⊕ Fin 4) : Matrix I I ℂ :=
  Matrix.of fun i j => if colour j = colour i ∨ colour j = shiftColour (colour i) then 1 / 2 else 0

/-- The colours of a wire of the shore `side`, read in `ℤ/4`, and the parity property of the
adjacent tensor of the atoms of its least expectation. -/
theorem exists_parity (hd : EvenWeightsPrinted P R embed) {side : Bool}
    (complete : ∀ x, shoreSide x = side → x ∈ Set.range colour)
    (C : NativeUniformCodeModel R side colour embed) :
    ∃ e : I ≃ ZMod 4, (∀ i, colour i = onSide side (e i)) ∧
      ParityProperty e (adjacentTensor C.codeAtoms) := by
  obtain ⟨G, s, live, read⟩ := C.codePlacement
  have entry := codePlacement_entry C G s read
  have embedLive : embed s ≠ 0 := (map_ne_zero embed).mpr live
  have contour : ∀ i, operatorContour (MarkedRectangularOperator.neutralChannelWord side)
      (MarkedRectangularOperator.neutralChannelWord side) i = side := by
    intro i; cases side
    · exact channelContour_false i
    · exact channelContour_true i
  have typed : ∀ i, shoreSide (colour i) = side := by
    intro i
    by_contra wrong
    have e := entry (i, i) (i, i)
    have zero : G.gadget.tensor ![colour i, colour i, colour i, colour i] = 0 := by
      unfold ResidueBoundaryGadget.tensor
      exact ite_eq_right fun all => wrong ((all 0).trans (contour 0))
    rw [zero, map_zero] at e
    exact C.commutantChannel_diag_ne_zero i ((mul_eq_zero.mp e.symm).resolve_left embedLive)
  have hl : ∀ i, ∃ x : Fin 4, colour i = onSide side x := by
    intro i
    have t := typed i
    generalize colour i = w at t
    cases side <;> rcases w with x | x
    · exact ⟨x, rfl⟩
    · exact absurd t (by simp [shoreSide])
    · exact absurd t (by simp [shoreSide])
    · exact ⟨x, rfl⟩
  choose col hcol using hl
  have inj : Function.Injective (onSide side) := by
    intro x y h; cases side
    · exact Sum.inl.inj h
    · exact Sum.inr.inj h
  have bij : Function.Bijective col := by
    refine ⟨fun i j h => colour.injective (by rw [hcol, hcol, h]), fun x => ?_⟩
    obtain ⟨i, hi⟩ := complete (onSide side x) (by cases side <;> rfl)
    exact ⟨i, inj ((hcol i).symm.trans hi)⟩
  let e : I ≃ ZMod 4 := Equiv.ofBijective col bij
  have he : ∀ i, colour i = onSide side (e i) := hcol
  have hd0 : (C.split.size C.codeVacuum : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (C.split.size_pos _).ne'
  refine ⟨e, he, ?_⟩
  refine parityProperty_of_read e (parityProperty_printed G.gadget hd side contour
    (neutral_of_operator G)) (div_ne_zero embedLive hd0) fun u => ?_
  have h := entry (u 2, u 3) (u 1, u 0)
  have lhs : G.gadget.tensor (ShoreColours side fun j => e (u j)) =
      G.gadget.tensor ![colour (u 0), colour (u 1), colour (u 2), colour (u 3)] := by
    congr 1
    funext j
    fin_cases j <;> simp [he, ShoreColours, onSide]
  rw [lhs, h, NativeUniformCodeModel.commutantChannel_apply]
  simp only [adjacentTensor, NativeUniformCodeModel.codeAtoms_P, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hs : star (C.split.codeAtom a (u 1) (u 0)) = C.split.codeAtom a (u 0) (u 1) := by
    have := congrFun (congrFun (C.split.codeAtom_hermitian a).eq (u 0)) (u 1)
    simpa [Matrix.conjTranspose_apply] using this
  rw [hs]
  field_simp

theorem shiftColour_onSide (side : Bool) (x : ZMod 4) :
    shiftColour (onSide side x) = onSide side (x + 2) := by
  cases side <;> rfl

theorem onSide_inj (side : Bool) {x y : ZMod 4} : onSide side x = onSide side y ↔ x = y := by
  cases side
  · exact Sum.inl.injEq x y ▸ Iff.rfl
  · exact Sum.inr.injEq x y ▸ Iff.rfl

theorem translationTwo_eq {side : Bool} (e : I ≃ ZMod 4) (he : ∀ i, colour i = onSide side (e i)) :
    translationTwo e = wireTranslationTwo colour := by
  ext i j
  simp only [translationTwo, wireTranslationTwo, Matrix.of_apply, he, shiftColour_onSide, onSide_inj]

theorem half_eq_parityAveraging {side : Bool} (e : I ≃ ZMod 4)
    (he : ∀ i, colour i = onSide side (e i)) :
    (1 / 2 : ℂ) • (1 + translationTwo e) = parityAveraging colour := by
  ext i j
  have key : (colour j = colour i ↔ j = i) := colour.injective.eq_iff
  have key2 : (colour j = shiftColour (colour i) ↔ e j = e i + 2) := by
    rw [he, he, shiftColour_onSide, onSide_inj]
  simp only [Matrix.smul_apply, Matrix.add_apply, translationTwo, Matrix.of_apply, parityAveraging,
    smul_eq_mul, key, key2]
  by_cases h1 : j = i
  · subst h1
    have : ¬ e j = e j + 2 := (add_two_ne (e j)).symm
    simp [Matrix.one_apply_eq, this]
  · rw [Matrix.one_apply_ne (Ne.symm h1)]
    by_cases h2 : e j = e i + 2 <;> simp [h1, h2]

/-- **Lemma 13.7(b) (even weights).** Let `C = (i^{xy})` on `ℤ/4`, with sides and of period `8`, have no
weight other than the zero function at the odd degree classes and weights at the even ones that
depend on the colour modulo `2` only and are of the form (Q), the zero function included. Then:

* if the colours, read modulo `2`, at which a realisable tensor at legs of the colour wire of the
  side `side` is not zero separate any two of the legs, the tensor is unchanged when `2` is added
  to the colour of a leg;
* the algebra `𝒜` of the colour wire of that side (the span of the atoms of the code of its least
  expectation) is contained in the span of the identity and of the translation `x ↦ x + 2`;
* there are at most two labels: one, with `P₀ = 1`, or two, with `P₀` the sum of the averaging
  projections of `{0, 2}` and of `{1, 3}` and `P₁ = 1 - P₀`. -/
theorem lemma_13_7_b (hd : EvenWeightsPrinted P R embed) {side : Bool}
    (complete : ∀ x, shoreSide x = side → x ∈ Set.range colour)
    (C : NativeUniformCodeModel R side colour embed) :
    (∀ (k : ℕ) (word : Fin k → Bool) (G : ResidueBoundaryGadget R word), (∀ i, word i = side) →
      (∀ i, R.CurrentNeutral side (G.portCurrent i)) →
      ParityProperty (Equiv.refl (ZMod 4)) fun a : Fin k → ZMod 4 =>
        embed (G.tensor (ShoreColours side a))) ∧
    C.codeAtoms.code ≤ Submodule.span ℂ {(1 : Matrix I I ℂ), wireTranslationTwo colour} ∧
    ((Fintype.card C.codeAtoms.A = 1 ∧ C.codeAtoms.P C.codeAtoms.vac = 1) ∨
      (Fintype.card C.codeAtoms.A = 2 ∧ C.codeAtoms.P C.codeAtoms.vac = parityAveraging colour ∧
        ∀ a, a ≠ C.codeAtoms.vac → C.codeAtoms.P a = 1 - C.codeAtoms.P C.codeAtoms.vac)) := by
  obtain ⟨e, he, par⟩ := exists_parity hd complete C
  have flat := C.codeAtoms_flatInput (finite_printed hd side)
  refine ⟨fun k word G hw hn => parityProperty_printed G hd side hw hn, ?_, ?_⟩
  · rw [← translationTwo_eq e he]
    exact Separation.code_le_span_translationTwo C.codeAtoms flat par
  · rcases Separation.vac_eq_one_or_half C.codeAtoms flat par with ⟨s1, v⟩ | ⟨s2, v⟩
    · exact Or.inl ⟨s1, v⟩
    · refine Or.inr ⟨s2, by rw [v, half_eq_parityAveraging e he], fun a ha => ?_⟩
      have third : ∀ b, b ≠ a ∧ b ≠ C.codeAtoms.vac → C.codeAtoms.P b = 0 := by
        rintro b ⟨hba, hbv⟩
        exfalso
        have hcard : ({a, C.codeAtoms.vac, b} : Finset C.codeAtoms.A).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [ha, Ne.symm hba]),
            Finset.card_insert_of_notMem (by simp [Ne.symm hbv]), Finset.card_singleton]
        have := Finset.card_le_univ ({a, C.codeAtoms.vac, b} : Finset C.codeAtoms.A)
        have hs : Fintype.card C.codeAtoms.A = 2 := s2
        omega
      have t := C.codeAtoms.total
      rw [Fintype.sum_eq_add a C.codeAtoms.vac ha third] at t
      exact eq_sub_of_add_eq t

end SymPlGH.Paper.EvenWeights
