module

public import SymPlGH.Paper.Section14C8Datum
public import SymPlGH.Paper.OrderEight.TwoTerminal
public import SymPlGH.Structure.Primary.SheetRays
public import SymPlGH.Problem.TwoSortedFramed.TwoSortedFramedBoundaryGauge
public import SymPlGH.Even.Direct.Even.EvenRouteEntrance

/-!
# The framed datum of `C₈` has finite raw type, and its route has an entrance

Section 14, the worked instance "The matrix `C₈` on two parallel edges". The bipartite block `C₈` has finite type
(Theorem 50.1(c), `OrderEight.orderEight_hasFiniteTypeBlock`), that is finite raw type in sorted mode. This file carries
it to the framed datum of `Section14C8Datum`:

* `completion`: the completion data of `C₈` with one colour per class, unit phases and the period `4`; its normalized
  completed palette has finitely many unmarked rays at every boundary word
  (`finite_unmarkedRays_completion`, from the library's `finite_unmarkedNormalizedRays_of_sortedFRT`);
* `unmarkedRays_subset_completion`: a gadget of the local palette of the frame, with unmarked terminals, keeps its
  graph and its ports in the completed palette, with one moment field of the degree residue at each private vertex;
  its tensor changes by a nonzero scalar, so its ray is a ray of the completed palette;
* `exists_cyclic`: the frame has a cyclic presentation at the entry period `4` with tag period `4` and finite raw
  type;
* `exists_c8_datum`: **a `C₈` framed datum exists**: even, of finite raw type, with a conjugation and the roots `√n`,
  `n ≤ 64`, the block read in `ℂ` being `C₈` and both field lists constant `1`;
* `exists_c8_route`: such a datum with an entrance of its route.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.RouteC8

open SymPlGH.TwoSorted PlanarCounting.Statement SymPlGH.Paper.ExamplesC8 SymPlGH.Paper.LeafF8Datum
open SymPlGH.Paper.OrderEight (exponent orderEight gaussI gaussianField GaussianRat)
open SymPlGH.TwoSorted.ResidueBoundaryGadget

local notation "toC" => GaussianInt.toComplex

variable {F : ExactFieldPresentation} {z : F.K}

/-! ## The completion data of `C₈` -/

variable (F z) in
/-- The completion data of `C₈`: one colour per class, unit phases, the period and the coupon exponent `4`. -/
def completion : TwinPhaseCompletionData (frameOf F z).presentation.field 8 8 8 8 where
  leftClass := id
  rightClass := id
  core := (frameOf F z).presentation.block
  leftPhase := 1
  rightPhase := 1
  period := 4
  period_pos := by norm_num
  leftPhase_pow _ := by simp
  rightPhase_pow _ := by simp
  couponExponent := 4

theorem completion_period : (completion F z).period = 4 := rfl

theorem completion_core : (completion F z).core = (frameOf F z).presentation.block := rfl

theorem classMoment_id_one {K : Type} [Field K] (s : ℕ) (i : Fin 8) :
    classMoment (id : Fin 8 → Fin 8) (1 : Fin 8 → K) i s = 1 := by
  unfold classMoment
  simp

/-- The moment fields of the completion are constant. -/
theorem normalizedLeftMoment_const (s : Fin (completion F z).period) (i : Fin 8) :
    (completion F z).normalizedLeftMoment s i = (completion F z).normalizedLeftMoment s 0 := by
  unfold TwinPhaseCompletionData.normalizedLeftMoment
  show classMoment id 1 i s.val / _ = classMoment id 1 0 s.val / _
  rw [classMoment_id_one, classMoment_id_one]

theorem normalizedRightMoment_const (s : Fin (completion F z).period) (j : Fin 8) :
    (completion F z).normalizedRightMoment s j = (completion F z).normalizedRightMoment s 0 := by
  unfold TwinPhaseCompletionData.normalizedRightMoment
  show classMoment id 1 j s.val / _ = classMoment id 1 0 s.val / _
  rw [classMoment_id_one, classMoment_id_one]

theorem normalizedLeftMoment_ne_zero (s : Fin (completion F z).period) :
    (completion F z).normalizedLeftMoment s 0 ≠ 0 := by
  unfold TwinPhaseCompletionData.normalizedLeftMoment
  show classMoment id 1 0 s.val / _ ≠ 0
  rw [classMoment_id_one]
  exact div_ne_zero one_ne_zero ((completion F z).leftResidueDivisor_ne_zero s)

theorem normalizedRightMoment_ne_zero (s : Fin (completion F z).period) :
    (completion F z).normalizedRightMoment s 0 ≠ 0 := by
  unfold TwinPhaseCompletionData.normalizedRightMoment
  show classMoment id 1 0 s.val / _ ≠ 0
  rw [classMoment_id_one]
  exact div_ne_zero one_ne_zero ((completion F z).rightResidueDivisor_ne_zero s)

/-! ## Sorted finite type of the block -/

/-- `z`, in the field of the frame. -/
def zF (z : F.K) : (frameOf F z).presentation.field.K := z

theorem embed_zF (hz : F.complexEmbedding z = Complex.I) :
    (frameOf F z).presentation.field.complexEmbedding (zF z) = Complex.I := hz

theorem zF_sq (hz : F.complexEmbedding z = Complex.I) : zF z * zF z = -1 := by
  apply (frameOf F z).presentation.field.complexEmbedding_injective
  rw [map_mul, embed_zF hz, map_neg, map_one, Complex.I_mul_I]

/-- The embedding of `ℚ(i)` into the field of the frame sending `i` to `z`. -/
def gaussMap (hz : F.complexEmbedding z = Complex.I) : GaussianRat →+* (frameOf F z).presentation.field.K :=
  (QuadraticAlgebra.lift ⟨zF z, by rw [zF_sq hz]; simp⟩ :
    GaussianRat →ₐ[ℚ] (frameOf F z).presentation.field.K).toRingHom

theorem gaussMap_I (hz : F.complexEmbedding z = Complex.I) : gaussMap hz gaussI = zF z := by
  simp [gaussMap]

theorem block_eq_map (hz : F.complexEmbedding z = Complex.I) :
    Matrix.of (frameOf F z).presentation.block = (Matrix.of orderEight).map (gaussMap hz) := by
  ext x y
  apply (frameOf F z).presentation.field.complexEmbedding_injective
  rw [Matrix.of_apply, Matrix.map_apply, embed_frameOf_block hz]
  show _ = (frameOf F z).presentation.field.complexEmbedding (gaussMap hz (gaussI ^ (exponent x y).val))
  rw [map_pow, map_pow, gaussMap_I, embed_zF hz, c8, toC_ipZ]

theorem sortedFRT_block (hz : F.complexEmbedding z = Complex.I) :
    SymPlGH.FiniteType.SortedFRT (Matrix.of (frameOf F z).presentation.block) := by
  rw [block_eq_map hz]
  refine (SymPlGH.FiniteType.sortedFRT_map_iff _ (gaussMap hz)).mpr ?_
  rw [← SymPlGH.Paper.finiteTypeBlock_iff_sortedFRT]
  exact OrderEight.orderEight_hasFiniteTypeBlock

theorem block_pow_four (hz : F.complexEmbedding z = Complex.I) (i j : Fin 8) :
    (frameOf F z).presentation.block i j ^ 4 = 1 := by
  apply (frameOf F z).presentation.field.complexEmbedding_injective
  rw [map_pow, embed_frameOf_block hz, ← map_pow, c8_pow_four, map_one, map_one]

/-- The rows of `C₈` are orthogonal, read in the field of the frame. -/
theorem core_rows (hz : F.complexEmbedding z = Complex.I) (i i' : Fin 8) :
    ∑ j, (completion F z).core i j * (completion F z).core i' j ^ ((completion F z).period - 1) =
      if i = i' then (8 : (frameOf F z).presentation.field.K) else 0 := by
  rw [completion_core, completion_period]
  apply (frameOf F z).presentation.field.complexEmbedding_injective
  simp only [map_sum, map_mul, map_pow, embed_frameOf_block hz, show 4 - 1 = 3 from rfl]
  simp only [← map_pow, ← star_c8, ← map_mul, ← map_sum, c8_mul_star]
  split_ifs <;> simp [map_ofNat]

theorem core_columns (hz : F.complexEmbedding z = Complex.I) (j j' : Fin 8) :
    ∑ i, (completion F z).core i j * (completion F z).core i j' ^ ((completion F z).period - 1) =
      if j = j' then (8 : (frameOf F z).presentation.field.K) else 0 := by
  rw [completion_core, completion_period]
  apply (frameOf F z).presentation.field.complexEmbedding_injective
  simp only [map_sum, map_mul, map_pow, embed_frameOf_block hz, show 4 - 1 = 3 from rfl]
  simp only [← map_pow, ← star_c8, ← map_mul, ← map_sum, c8_star_mul]
  split_ifs <;> simp [map_ofNat]

/-- **The normalized completed palette of `C₈` has finitely many unmarked rays at every word.** -/
theorem finite_unmarkedRays_completion (hz : F.complexEmbedding z = Complex.I) {n : ℕ} (word : Fin n → Bool) :
    (unmarkedRays (completion F z).normalizedCompletedPalette word).Finite :=
  (completion F z).finite_unmarkedNormalizedRays_of_sortedFRT (κ := 1) one_ne_zero
    (fun x y => by
      show _ = 1 * ((1 : Fin 8 → (frameOf F z).presentation.field.K) x * (frameOf F z).presentation.block x y *
        (1 : Fin 8 → (frameOf F z).presentation.field.K) y)
      simp)
    (sortedFRT_block hz) rfl (by rw [completion_period]; norm_num)
    (by norm_num) (leftSize := 1) (rightSize := 1) one_pos one_pos
    (fun i => by rw [Fintype.card_subtype]; exact Finset.card_eq_one.mpr ⟨i, by ext x; simp [completion]⟩)
    (fun j => by rw [Fintype.card_subtype]; exact Finset.card_eq_one.mpr ⟨j, by ext x; simp [completion]⟩)
    (block_pow_four hz) (core_rows hz) (core_columns hz) word

/-! ## The gadgets of the frame in the completed palette -/

variable (F z) in
/-- The local palette of the frame at the entry period `4`. -/
abbrev Loc := FramedCyclicPresentation.localPalette (frameOf F z) 4

variable (F z) in
/-- The normalized completed palette of the completion data. -/
abbrev Comp := (completion F z).normalizedCompletedPalette

theorem gradeOrder_completion : (completion F z).gradeOrder = 4 := by
  show Nat.gcd 4 4 = 4
  norm_num

/-- The moment mark of a degree residue. -/
def leftMark (d : ℕ) : Fin (completion F z).normalizedCompletedPresentation.leftFields.length :=
  ⟨d % 4, by rw [TwinPhaseCompletionData.normalizedCompleted_leftFields_length]; exact Nat.mod_lt _ (by norm_num)⟩

/-- The moment mark of a degree residue, on the right. -/
def rightMark (d : ℕ) : Fin (completion F z).normalizedCompletedPresentation.rightFields.length :=
  ⟨d % 4, by rw [TwinPhaseCompletionData.normalizedCompleted_rightFields_length]; exact Nat.mod_lt _ (by norm_num)⟩

variable {n : ℕ} {word : Fin n → Bool}

/-- The marks of a gadget of the frame in the completed palette: none at the ports, the moment mark of the degree
residue at every other vertex. -/
def leftMarksOf (G : ResidueBoundaryGadget (Loc F z) word) (v : Fin G.input.graph.val.leftVertices) :
    List (Fin (completion F z).normalizedCompletedPresentation.leftFields.length) :=
  if Sum.inl v ∈ Set.range G.ports then [] else [leftMark (G.input.graph.val.leftDegree v)]

def rightMarksOf (G : ResidueBoundaryGadget (Loc F z) word) (v : Fin G.input.graph.val.rightVertices) :
    List (Fin (completion F z).normalizedCompletedPresentation.rightFields.length) :=
  if Sum.inr v ∈ Set.range G.ports then [] else [rightMark (G.input.graph.val.rightDegree v)]

theorem legal_completed (G : ResidueBoundaryGadget (Loc F z) word) :
    (Comp F z).LawOffBoundary ⟨G.input.graph, leftMarksOf G, rightMarksOf G⟩ (Set.range G.ports) := by
  refine ⟨fun v hv => ?_, fun v hv => ?_⟩
  · change (((leftMarksOf G v).map (Comp F z).left_grade).sum) % (completion F z).gradeOrder =
      G.input.graph.val.leftDegree v % (completion F z).gradeOrder
    simp only [leftMarksOf, if_neg hv, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      gradeOrder_completion]
    show ((G.input.graph.val.leftDegree v % 4) % (completion F z).gradeOrder) % 4 = _
    rw [gradeOrder_completion]
    omega
  · change (((rightMarksOf G v).map (Comp F z).right_grade).sum) % (completion F z).gradeOrder =
      G.input.graph.val.rightDegree v % (completion F z).gradeOrder
    simp only [rightMarksOf, if_neg hv, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      gradeOrder_completion]
    show ((G.input.graph.val.rightDegree v % 4) % (completion F z).gradeOrder) % 4 = _
    rw [gradeOrder_completion]
    omega

/-- The gadget of the frame in the completed palette: the same ordered graph and ports. -/
def toCompletion (G : ResidueBoundaryGadget (Loc F z) word) : ResidueBoundaryGadget (Comp F z) word :=
  G.retableOnGraph (leftMarksOf G) (rightMarksOf G) (legal_completed G)

theorem toCompletion_unmarked (G : ResidueBoundaryGadget (Loc F z) word) : (toCompletion G).UnmarkedTerminals :=
  ⟨fun v hv => if_pos hv, fun v hv => if_pos hv⟩

theorem gradedProductTable_single {K α : Type} [Field K] (fields : List (α → K)) (m : Fin fields.length) :
    gradedProductTable fields [m] = fields.get m := by
  simp [gradedProductTable]

theorem leftFields_get (m : Fin (completion F z).normalizedCompletedPresentation.leftFields.length) (x : Fin 8) :
    (completion F z).normalizedCompletedPresentation.leftFields.get m x =
      (completion F z).normalizedLeftMoment ⟨m.val, by simpa using m.isLt⟩ x := by
  simp [TwinPhaseCompletionData.normalizedCompletedPresentation]

theorem rightFields_get (m : Fin (completion F z).normalizedCompletedPresentation.rightFields.length) (x : Fin 8) :
    (completion F z).normalizedCompletedPresentation.rightFields.get m x =
      (completion F z).normalizedRightMoment ⟨m.val, by simpa using m.isLt⟩ x := by
  simp [TwinPhaseCompletionData.normalizedCompletedPresentation]

/-- The scalar of a left vertex. -/
def leftScale (G : ResidueBoundaryGadget (Loc F z) word) (v : Fin G.input.graph.val.leftVertices) : (completion F z).normalizedCompletedPresentation.field.K :=
  gradedProductTable (completion F z).normalizedCompletedPresentation.leftFields (leftMarksOf G v) 0

def rightScale (G : ResidueBoundaryGadget (Loc F z) word) (v : Fin G.input.graph.val.rightVertices) : (completion F z).normalizedCompletedPresentation.field.K :=
  gradedProductTable (completion F z).normalizedCompletedPresentation.rightFields (rightMarksOf G v) 0

theorem leftTable_eq (G : ResidueBoundaryGadget (Loc F z) word) (v : Fin G.input.graph.val.leftVertices) :
    gradedProductTable (completion F z).normalizedCompletedPresentation.leftFields (leftMarksOf G v) =
      fun x => leftScale G v * 1 := by
  funext x
  rw [mul_one, leftScale]
  unfold leftMarksOf
  split_ifs
  · rfl
  · rw [gradedProductTable_single]
    rw [leftFields_get, leftFields_get]
    exact normalizedLeftMoment_const _ x

theorem rightTable_eq (G : ResidueBoundaryGadget (Loc F z) word) (v : Fin G.input.graph.val.rightVertices) :
    gradedProductTable (completion F z).normalizedCompletedPresentation.rightFields (rightMarksOf G v) =
      fun x => rightScale G v * 1 := by
  funext x
  rw [mul_one, rightScale]
  unfold rightMarksOf
  split_ifs
  · rfl
  · rw [gradedProductTable_single]
    rw [rightFields_get, rightFields_get]
    exact normalizedRightMoment_const _ x

theorem leftScale_ne_zero (G : ResidueBoundaryGadget (Loc F z) word) (v : Fin G.input.graph.val.leftVertices) :
    leftScale G v ≠ 0 := by
  unfold leftScale leftMarksOf
  split_ifs
  · exact one_ne_zero
  · rw [gradedProductTable_single]
    rw [leftFields_get]
    exact normalizedLeftMoment_ne_zero _

theorem rightScale_ne_zero (G : ResidueBoundaryGadget (Loc F z) word) (v : Fin G.input.graph.val.rightVertices) :
    rightScale G v ≠ 0 := by
  unfold rightScale rightMarksOf
  split_ifs
  · exact one_ne_zero
  · rw [gradedProductTable_single]
    rw [rightFields_get]
    exact normalizedRightMoment_ne_zero _

theorem gradedProductTable_one {K : Type} [Field K] (fields : List (Fin 8 → K)) (h : ∀ i, fields.get i = 1)
    (word' : List (Fin fields.length)) : gradedProductTable fields word' = fun _ => 1 := by
  unfold gradedProductTable
  rw [List.prod_eq_one]
  · rfl
  · intro t ht
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp ht
    exact h i

/-- The tensor of a gadget of the frame, read through its graph. -/
theorem tensor_frame (G : ResidueBoundaryGadget (Loc F z) word) :
    G.tensor = fun colour => G.weightedRead (frameOf F z).presentation.block
      (fun _ _ => (1 : (frameOf F z).presentation.field.K)) (fun _ _ => 1) colour := by
  funext colour
  rw [tensor_eq_weightedRead]
  have hl : (fun v => gradedProductTable (frameOf F z).presentation.leftFields (G.input.leftMarks v)) =
      fun _ _ => (1 : (frameOf F z).presentation.field.K) :=
    funext fun v => gradedProductTable_one _ (fun i => (leftField_eq_one F z i).1) _
  have hr : (fun v => gradedProductTable (frameOf F z).presentation.rightFields (G.input.rightMarks v)) =
      fun _ _ => (1 : (frameOf F z).presentation.field.K) :=
    funext fun v => gradedProductTable_one _ (fun i => (rightField_eq_one F z i).1) _
  rw [hl, hr]

/-- **The tensor in the completed palette** is a nonzero multiple of the tensor of the frame, read through its
graph. -/
theorem toCompletion_tensor (G : ResidueBoundaryGadget (Loc F z) word) :
    (toCompletion G).tensor = ((∏ v, leftScale G v) * ∏ v, rightScale G v) •
      fun colour => G.weightedRead (completion F z).normalizedCompletedPresentation.block
        (fun _ _ => (1 : (completion F z).normalizedCompletedPresentation.field.K)) (fun _ _ => 1) colour := by
  funext colour
  rw [tensor_eq_weightedRead, Pi.smul_apply, smul_eq_mul]
  have hl : (fun v => gradedProductTable (completion F z).normalizedCompletedPresentation.leftFields
      ((toCompletion G).input.leftMarks v)) = fun v x => leftScale G v * 1 :=
    funext fun v => leftTable_eq G v
  have hr : (fun v => gradedProductTable (completion F z).normalizedCompletedPresentation.rightFields
      ((toCompletion G).input.rightMarks v)) = fun v x => rightScale G v * 1 :=
    funext fun v => rightTable_eq G v
  rw [hl, hr]
  exact G.weightedRead_mul_vertexScalars _ (fun _ _ => 1) (fun _ _ => 1) (leftScale G) (rightScale G) colour

theorem scale_ne_zero (G : ResidueBoundaryGadget (Loc F z) word) :
    (∏ v, leftScale G v) * ∏ v, rightScale G v ≠ 0 :=
  mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun v _ => leftScale_ne_zero G v)
    (Finset.prod_ne_zero_iff.mpr fun v _ => rightScale_ne_zero G v)

/-- **Every unmarked ray of the local palette of the frame is an unmarked ray of the completed palette.** -/
theorem unmarkedRays_subset_completion (word : Fin n → Bool) :
    unmarkedRays (Loc F z) word ⊆
      unmarkedRays (P := (completion F z).normalizedCompletedPresentation) (Comp F z) word := by
  rintro _ ⟨_, ⟨G, -, live, rfl⟩, rfl⟩
  refine ⟨(toCompletion G).tensor, ⟨toCompletion G, toCompletion_unmarked G, ?_, rfl⟩, ?_⟩
  · rw [toCompletion_tensor]
    refine smul_ne_zero (scale_ne_zero G) fun h => live ?_
    rw [tensor_frame]
    exact h
  · rw [toCompletion_tensor, projectiveRay_smul_nonzero _ _ (scale_ne_zero G), tensor_frame]
    rfl

/-! ## The cyclic presentation and the datum -/

set_option maxHeartbeats 1000000 in
/-- **The framed datum of `C₈` has a cyclic presentation at the entry period `4` with tag period `4` and finite raw
type.** -/
theorem exists_cyclic (hz : F.complexEmbedding z = Complex.I) :
    ∃ Cy : FramedCyclicPresentation (frameOf F z) 4, Cy.tagPeriod = 4 ∧ Cy.HasFiniteRawType := by
  have hadamard : (show Matrix (Fin 8) (Fin 8) ℂ from fun i j =>
      (presentationOf F z).field.complexEmbedding ((frameOf F z).presentation.block i j)).IsHadamard := by
    have e : (show Matrix (Fin 8) (Fin 8) ℂ from fun i j =>
        (presentationOf F z).field.complexEmbedding ((frameOf F z).presentation.block i j)) = c8C := by
      funext i j
      exact embed_frameOf_block hz i j
    rw [e]
    exact c8_isHadamard
  obtain ⟨C⟩ := (frameOf F z).exists_cyclicPresentation 4 (by norm_num) (by norm_num) (block_pow_four hz)
    hadamard
  let Cy : FramedCyclicPresentation (frameOf F z) 4 :=
    { C with
      tagPeriod := 4
      two_le := by norm_num
      even := ⟨2, rfl⟩
      entryDivides := dvd_rfl
      leftDivides := (by norm_num : 2 ∣ 4)
      rightDivides := (by norm_num : 2 ∣ 4)
      leftRoots := fun m x => Or.inr (by rw [(leftField_eq_one F z m).1]; exact one_pow _)
      rightRoots := fun m x => Or.inr (by rw [(rightField_eq_one F z m).1]; exact one_pow _) }
  refine ⟨Cy, rfl, Cy.finiteRawType_iff_local.mpr fun m word charge => ?_⟩
  exact (unmarkedRays_finite_iff_all_charges (Loc F z) word).mp
    ((finite_unmarkedRays_completion hz word).subset (unmarkedRays_subset_completion word)) charge

/-- **A `C₈` framed datum exists.** There are a framed product datum `D` whose block, read in `ℂ`, is `C₈` and a framed
cyclic presentation of `D` at the entry period `4` with tag period `4` such that `D` is an even datum, the presentation
has finite raw type, the field of `D` has a conjugation and the square roots `√n`, `n ≤ 64`, the residue orders are
`2` with grades `0`, and both field lists are nonempty and constant `1` (the weight `1` at the even degree classes). -/
theorem exists_c8_datum :
    ∃ (P₀ : Presentation 8 8) (R₀ : ResiduePalette P₀) (D : FramedProductData P₀ R₀)
      (Cy : FramedCyclicPresentation D 4),
      FramedCyclicPresentation.IsEvenDatum D 4 ∧ Cy.HasFiniteRawType ∧ D.ConjugationRoots ∧
      Cy.tagPeriod = 4 ∧
      (∀ x y : Fin 8, D.presentation.field.complexEmbedding (D.presentation.block x y) = toC (c8 x y)) ∧
      (∀ m x, D.presentation.leftFields.get m x = 1) ∧
      (∀ m y, D.presentation.rightFields.get m y = 1) ∧
      D.presentation.leftFields ≠ [] ∧ D.presentation.rightFields ≠ [] ∧
      D.residuePalette.leftOrder = 2 ∧ D.residuePalette.rightOrder = 2 ∧
      (∀ i, D.residuePalette.left_grade i = 0) ∧ (∀ i, D.residuePalette.right_grade i = 0) := by
  obtain ⟨F, z, hz, conj, roots⟩ := exists_c8_field
  obtain ⟨Cy, tag, raw⟩ := exists_cyclic hz
  refine ⟨presentationOf F z, paletteOf F z, frameOf F z, Cy, frameOf_isEvenDatum F z, raw,
    ⟨conj, fun n hn => roots n (by norm_num at hn; exact hn)⟩, tag, embed_frameOf_block hz,
    fun m x => ?_, fun m y => ?_, leftFields_ne_nil F z, rightFields_ne_nil F z, rfl, rfl,
    fun i => (leftField_eq_one F z i).2, fun i => (rightField_eq_one F z i).2⟩
  · rw [(leftField_eq_one F z m).1, Pi.one_apply]
  · rw [(rightField_eq_one F z m).1, Pi.one_apply]

/-- **The route of a `C₈` datum has an entrance**: a datum of `exists_c8_datum` with an entrance of its route. -/
theorem exists_c8_route :
    ∃ (P₀ : Presentation 8 8) (R₀ : ResiduePalette P₀) (D : FramedProductData P₀ R₀)
      (Cy : FramedCyclicPresentation D 4),
      FramedCyclicPresentation.IsEvenDatum D 4 ∧ Cy.HasFiniteRawType ∧ D.ConjugationRoots ∧ Cy.tagPeriod = 4 ∧
      (∀ x y : Fin 8, D.presentation.field.complexEmbedding (D.presentation.block x y) = toC (c8 x y)) ∧
      Nonempty (SymPlGH.Record.Direct.EvenRouteEntrance D Cy) := by
  obtain ⟨P₀, R₀, D, Cy, even, raw, roots, tag, hblock, -⟩ := exists_c8_datum
  exact ⟨P₀, R₀, D, Cy, even, raw, roots, tag, hblock,
    (SymPlGH.Record.Direct.exists_evenRouteEntrance Cy even raw roots).2⟩

end SymPlGH.Paper.RouteC8
