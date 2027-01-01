module

public import SymPlGH.Paper.Witnesses.RankOneSorted

/-!
# The machine for a rank-one block

Section 48, the case of a Hadamard factor of order one, for a sorted sheet. The machine reads
the multigraph code and the pins, decides whether the graph has a proper
two-colouring and computes one (`PlanarHom.BipartiteRankTwoTractability.coloring`),
and evaluates the closed form of each orientation, as for an ordinary rank-one
matrix with the side of each vertex as an extra restriction on its colours.

* `sortedClosedForm`, `pinnedValue_eq_sortedClosedForm`: the closed form on the
  data read from the input.
* `pinnedSheetEvaluation_sorted_of_rankOne`: pinned one-face evaluation of the
  sorted sheet of a rank-one block `B(a, b) = c · α_a · β_b`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Witnesses

open PlanarCounting.Statement SymPlGH.GHStatement
open PlanarHom.Complexity PlanarHom.Complexity.PairProjectionMachines
open PlanarHom.BipartiteRankTwoTractability PlanarHom.PlanarityParitySolver
open scoped BigOperators

variable {K : Type} [Field K] [Algebra ℚ K] {dimension l r : ℕ}

/-- The local factor at a vertex of degree `d` with prescribed colours `cs`
on the side `s`: `∑ₓ u_x ^ d [x on side s] ∏_{c ∈ cs} [c = x]`. -/
def sideVertexFactor (u : Fin (l + r) → K) (d : ℕ) (cs : List ℕ) (s : Bool) : K :=
  ∑ x : Fin (l + r), u x ^ d * (if isLeftColour x = s then (1 : K) else 0) *
    (cs.map fun c => if c = x.val then (1 : K) else 0).prod

/-- The closed form of one orientation on a multigraph code and a pin list:
the side of the vertex `i` is the value of the assignment at `i`, flipped by
`flip`. -/
def orientationForm (c : K) (u : Fin (l + r) → K) (data : MixedCode × List (ℕ × ℕ))
    (asg : PlanarHom.PlanarityParitySolver.Assignment) (flip : Bool) : K :=
  c ^ data.1.edges.length *
    ((List.range data.1.vertices).reverse.map fun i =>
      sideVertexFactor u (PlanarHom.GraphDegreeMachines.degree data.1 i) (pinColours data.2 i)
        (Bool.xor (lookup asg i) flip)).prod

/-- `1` for a code with no vertex and `0` otherwise. -/
def emptyIndicator (data : MixedCode × List (ℕ × ℕ)) : K :=
  ((List.range data.1.vertices).reverse.map fun _ => (0 : K)).prod

/-- The closed form of a rank-one block: zero without a proper two-colouring,
and otherwise the sum of the two orientations, counted once when there is no
vertex. -/
def sortedClosedForm (c : K) (u : Fin (l + r) → K) (data : MixedCode × List (ℕ × ℕ)) : K :=
  if (coloring data.1).1 = true then
    orientationForm c u data (coloring data.1).2 false +
      orientationForm c u data (coloring data.1).2 true * (1 + -1 * emptyIndicator data)
  else 0

/-! ### The machine -/

theorem fp_sideVertexFactor (basis : Module.Basis (Fin dimension) ℚ K) (u : Fin (l + r) → K) :
    FP ((BitEncoding.unaryNat.prod BitEncoding.nat.list).prod BitEncoding.bool)
      (numberFieldEncoding basis) (fun p => sideVertexFactor u p.1.1 p.1.2 p.2) := by
  classical
  let A := BitEncoding.unaryNat.prod BitEncoding.nat.list
  refine (fp_finsetSum basis (A.prod BitEncoding.bool) Finset.univ
    (fun p (x : Fin (l + r)) => u x ^ p.1.1 * (if isLeftColour x = p.2 then (1 : K) else 0) *
      (p.1.2.map fun c => if c = x.val then (1 : K) else 0).prod) (fun x _ => ?_)).congr
    fun p => rfl
  have hpow := ((fp_fst A BitEncoding.bool).comp
    (fp_fst BitEncoding.unaryNat BitEncoding.nat.list)).comp
    (PlanarHom.FixedPowerMachines.fp_power basis (u x))
  have hside := (fp_snd A BitEncoding.bool).comp
    (PlanarHom.ArithmeticCircuitPrimitives.fp_bool_unary (numberFieldEncoding basis)
      fun s => if isLeftColour x = s then (1 : K) else 0)
  have hind := (((fp_fst A BitEncoding.bool).comp
    (fp_snd BitEncoding.unaryNat BitEncoding.nat.list)).comp
    (PlanarHom.ListMapMachines.fp_map BitEncoding.nat (numberFieldEncoding basis) _
      (fp_indicator basis x.val))).comp (PlanarHom.MaterializedFieldListMachines.fp_product basis)
  have h1 := (hpow.pair hside).comp (PlanarHom.FixedFieldArithmetic.fp_multiplication basis)
  exact (h1.pair hind).comp (PlanarHom.FixedFieldArithmetic.fp_multiplication basis)

/-- The context of a vertex for an orientation: the endpoint list, the pins
and the assignment of sides. -/
abbrev assignmentContextBits := pinContextBits.prod assignmentCode

theorem fp_sideVertexStep (basis : Module.Basis (Fin dimension) ℚ K) (u : Fin (l + r) → K)
    (flip : Bool) :
    FP (assignmentContextBits.prod BitEncoding.nat) (numberFieldEncoding basis)
      (fun p : ((List ℕ × List (ℕ × ℕ)) × PlanarHom.PlanarityParitySolver.Assignment) × ℕ =>
        sideVertexFactor u ((p.1.1.1.filter fun x => decide (x = p.2)).length)
          (pinColours p.1.1.2 p.2) (Bool.xor (lookup p.1.2 p.2) flip)) := by
  have hre : FP (assignmentContextBits.prod BitEncoding.nat) (pinContextBits.prod BitEncoding.nat)
      (fun p : ((List ℕ × List (ℕ × ℕ)) × PlanarHom.PlanarityParitySolver.Assignment) × ℕ =>
          (p.1.1, p.2)) :=
    ((fp_fst assignmentContextBits BitEncoding.nat).comp
        (fp_fst pinContextBits assignmentCode)).pair
      (fp_snd assignmentContextBits BitEncoding.nat)
  have hside := (((fp_snd assignmentContextBits BitEncoding.nat).pair
      ((fp_fst assignmentContextBits BitEncoding.nat).comp
          (fp_snd pinContextBits assignmentCode))).comp
    fp_lookup).comp
      (PlanarHom.ArithmeticCircuitPrimitives.fp_bool_unary BitEncoding.bool fun b => Bool.xor b
          flip)
  exact (((hre.comp fp_degreeAt).pair (hre.comp fp_coloursAt)).pair hside).comp
    (fp_sideVertexFactor basis u)

theorem fp_orientationForm (basis : Module.Basis (Fin dimension) ℚ K) (c : K)
    (u : Fin (l + r) → K) (flip : Bool) :
    FP (MixedCode.encoding.prod pinPairBits.list) (numberFieldEncoding basis)
      (fun data => orientationForm c u data (coloring data.1).2 flip) := by
  let E := MixedCode.encoding.prod pinPairBits.list
  have hasg : FP E assignmentCode (fun data => (coloring data.1).2) :=
    ((fp_fst MixedCode.encoding pinPairBits.list).comp fp_coloring).comp
      (fp_snd BitEncoding.bool assignmentCode)
  have hlist := ((fp_pinContext.pair hasg).pair fp_vertexRange).comp
    (PlanarHom.ListContextMachines.fp_mapWithContext assignmentContextBits BitEncoding.nat
      (numberFieldEncoding basis) _ (fp_sideVertexStep basis u flip))
  exact (fp_edgePower_mul basis c
    (hlist.comp (PlanarHom.MaterializedFieldListMachines.fp_product basis))).congr fun data => rfl

theorem fp_sortedClosedForm (basis : Module.Basis (Fin dimension) ℚ K) (c : K)
    (u : Fin (l + r) → K) :
    FP (MixedCode.encoding.prod pinPairBits.list) (numberFieldEncoding basis)
      (sortedClosedForm c u) := by
  let E := MixedCode.encoding.prod pinPairBits.list
  let N := numberFieldEncoding basis
  have hok : FP E BitEncoding.bool (fun data => decide ((coloring data.1).1 = true)) :=
    (((fp_fst MixedCode.encoding pinPairBits.list).comp fp_coloring).comp
      (fp_fst BitEncoding.bool assignmentCode)).congr fun data => by simp
  have hempty : FP E N emptyIndicator :=
    (((fp_fst MixedCode.encoding pinPairBits.list).comp
      (MixedCode.fp_vertices.comp PlanarHom.UnaryRangeMachines.fp_range)).comp
      (PlanarHom.ListMapMachines.fp_map BitEncoding.nat N _ (fp_const _ _ 0))).comp
      (PlanarHom.MaterializedFieldListMachines.fp_product basis)
  have hneg := ((fp_const E N (-1 : K)).pair hempty).comp
    (PlanarHom.FixedFieldArithmetic.fp_multiplication basis)
  have hfac := ((fp_const E N (1 : K)).pair hneg).comp
    (PlanarHom.FixedFieldArithmetic.fp_addition basis)
  have hsecond := ((fp_orientationForm basis c u true).pair hfac).comp
    (PlanarHom.FixedFieldArithmetic.fp_multiplication basis)
  have hsum := ((fp_orientationForm basis c u false).pair hsecond).comp
    (PlanarHom.FixedFieldArithmetic.fp_addition basis)
  exact (hok.ite hsum (fp_const E N 0)).congr fun data => rfl

/-! ### The closed form on the data of a pinned input -/

omit [Algebra ℚ K] in
theorem sideVertexFactor_eq (input : PinnedFaceInput (l + r)) (u : Fin (l + r) → K)
    (w : Fin input.graph.vertices) (d : ℕ) (s : Bool) :
    sideVertexFactor u d (pinColours input.pinPairs w.val) s = sideLocalFactor input u w d s := by
  classical
  unfold sideVertexFactor sideLocalFactor
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [prod_indicator_list]
  have hiff := forall_pinColours_iff input w x
  by_cases h : input.Allowed w x
  · by_cases hs : isLeftColour x = s
    · rw [ite_eq_left hs, ite_eq_left (hiff.mpr h), ite_eq_left
        (show input.Allowed w x ∧ isLeftColour x = s from ⟨h, hs⟩), mul_one, mul_one]
    · rw [ite_eq_right hs,
        ite_eq_right (show ¬(input.Allowed w x ∧ isLeftColour x = s) from fun h' => hs h'.2),
        mul_zero, zero_mul]
  · rw [ite_eq_right (mt hiff.mp h),
      ite_eq_right (show ¬(input.Allowed w x ∧ isLeftColour x = s) from fun h' => h h'.1), mul_zero]

omit [Algebra ℚ K] in
theorem orientationForm_eq (input : PinnedFaceInput (l + r)) (c : K) (u : Fin (l + r) → K)
    (asg : PlanarHom.PlanarityParitySolver.Assignment) (flip : Bool) :
    orientationForm c u (input.graph.toPlanarHomMixedCode, input.pinPairs) asg flip =
      sideProduct input c u (fun w => Bool.xor (lookup asg w.val) flip) := by
  unfold orientationForm sideProduct
  rw [prod_map_range_reverse, toPlanarHomMixedCode_edges_length]
  congr 1
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [← sideVertexFactor_eq input u w]
  congr 1
  exact (publicDegree_eq_mixedDegree input.graph input.valid w).symm

omit [Algebra ℚ K] in
theorem emptyIndicator_eq (data : MixedCode × List (ℕ × ℕ)) :
    (emptyIndicator data : K) = if data.1.vertices = 0 then 1 else 0 := by
  unfold emptyIndicator
  rw [prod_map_range_reverse]
  by_cases h : data.1.vertices = 0
  · rw [ite_eq_left h]
    apply Finset.prod_eq_one
    intro i _
    exact absurd i.isLt (by omega)
  · rw [ite_eq_right h]
    exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, Nat.pos_of_ne_zero h⟩) rfl

theorem edge_mem_mixed (input : PinnedFaceInput (l + r)) (e : Fin input.graph.edges.length) :
    ((input.multigraph.src e).val, ((input.multigraph.dst e).val, 0)) ∈
      input.graph.toPlanarHomMixedCode.edges := by
  unfold PlanarCounting.Statement.GraphCode.toPlanarHomMixedCode
  exact List.mem_map.mpr ⟨input.graph.edges.get e, List.get_mem _ _, rfl⟩

theorem properSides_of_proper (input : PinnedFaceInput (l + r)) {δ : ℕ → Bool}
    (h : Proper input.graph.toPlanarHomMixedCode δ) :
    ProperSides input (fun w => δ w.val) :=
  fun e => h _ (edge_mem_mixed input e)

theorem proper_of_properSides (input : PinnedFaceInput (l + r))
    {δ : Fin input.graph.vertices → Bool} (h : ProperSides input δ) :
    Proper input.graph.toPlanarHomMixedCode
      (fun i => if hi : i < input.graph.vertices then δ ⟨i, hi⟩ else false) := by
  intro t ht
  unfold PlanarCounting.Statement.GraphCode.toPlanarHomMixedCode at ht
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht
  obtain ⟨e, rfl⟩ := List.get_of_mem hp
  have hv := input.valid e
  have he := h e
  simp only [dite_eq_left hv.1, dite_eq_left hv.2]
  exact he

/-- The pinned value of the double of a rank-one block is the closed form on
the multigraph code and the pins read from the input. -/
theorem pinnedValue_eq_sortedClosedForm (F : ExactFieldPresentation) (c : F.K)
    (α : Fin l → F.K) (β : Fin r → F.K) (input : PinnedFaceInput (l + r)) :
    pinnedValue (doublePresentation F fun a b => c * α a * β b) input =
      sortedClosedForm c (doubleVector α β) (input.graph.toPlanarHomMixedCode, input.pinPairs) := by
  unfold sortedClosedForm
  by_cases hok : (coloring input.graph.toPlanarHomMixedCode).1 = true
  · rw [ite_eq_left hok]
    have hδ := properSides_of_proper input (coloring_sound _ hok)
    rw [pinnedValue_sorted_rankOne F c α β input _ hδ, orientationForm_eq, orientationForm_eq,
      emptyIndicator_eq]
    simp only [Bool.xor_false, Bool.xor_true]
    rw [show input.graph.toPlanarHomMixedCode.vertices = input.graph.vertices from rfl]
    by_cases hn : input.graph.vertices = 0
    · rw [ite_eq_left hn, ite_eq_left hn, show (1 : F.K) + -1 * 1 = 0 by ring, mul_zero, add_zero]
    · rw [ite_eq_right hn, ite_eq_right hn, show (1 : F.K) + -1 * 0 = 1 by ring, mul_one]
  · rw [ite_eq_right hok]
    apply pinnedValue_sorted_rankOne_of_not_bipartite
    intro δ hδ
    exact hok ((coloring_complete _).mpr ⟨_, proper_of_properSides input hδ⟩)

/-- **Pinned one-face evaluation of a rank-one block** (Section 48).
If `B(a, b) = c · α_a · β_b` over the coefficient field, the pinned value of
the sorted sheet `B` is computed in polynomial time, for any number of pins
at any vertices. -/
theorem pinnedSheetEvaluation_sorted_of_rankOne (F : ExactFieldPresentation)
    (B : Fin l → Fin r → F.K) (c : F.K) (α : Fin l → F.K) (β : Fin r → F.K)
    (rankOne : ∀ a b, B a b = c * α a * β b) :
    PinnedSheetEvaluation (.sorted F B) := by
  have hB : B = fun a b => c * α a * β b := funext fun a => funext fun b => rankOne a b
  subst hB
  unfold PinnedSheetEvaluation PinnedOneFaceEvaluation
    PlanarCounting.Statement.HasPolynomialTimeAlgorithm
  have h1 := SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses
    pinnedRecord_parse_polytime (fp_sortedClosedForm F.planarHomBasis c (doubleVector α β))
  have h2 := SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses h1 F.planar_hom_answer_writer
  exact tm2_pullback h2 PinnedFaceInput.record encodePinnedFaceInput_eq_record
    (fun input => by
      change encodeValue F (pinnedValue (doublePresentation F fun a b => c * α a * β b) input) = _
      rw [pinnedValue_eq_sortedClosedForm F c α β input]
      rfl)

end SymPlGH.Paper.Witnesses
