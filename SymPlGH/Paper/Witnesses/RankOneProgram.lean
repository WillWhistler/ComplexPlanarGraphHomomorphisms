module

public import SymPlGH.Paper.Witnesses.RankOne
public import SymPlGH.Paper.Witnesses.RankOneParse
public import SymPlGH.Paper.ListFacts

/-!
# Pinned one-face evaluation of a rank-one matrix

Section 48, the case of a Hadamard factor of order one: for `M(x, y) = c · v_x · v_y` the
closed form of `pinnedValue_rankOne` is computed in polynomial time from the
input word, for arbitrarily many pins anywhere on the graph.

The machine reads the multigraph code and the pins, computes the degree and
the list of prescribed colours of every vertex, the local factor
`∑ₓ v_x^d ∏_{c} [c = x]` over the prescribed colours `c`, the product over
the vertices and the edge scalar `c ^ |E|`.

* `rankOneClosedForm`, `pinnedValue_eq_rankOneClosedForm`: the closed form on
  the data read from the input.
* `fp_rankOneClosedForm`: its polynomial-time computation.
* `pinnedOneFaceEvaluation_of_rankOne`: pinned one-face evaluation of a
  rank-one matrix.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Witnesses

open PlanarCounting.Statement SymPlGH.GHStatement
open PlanarHom.Complexity PlanarHom.Complexity.PairProjectionMachines
open scoped BigOperators

variable {K : Type} [Field K] [Algebra ℚ K] {dimension q : ℕ}

/-- The colours prescribed at the vertex `i` by a list of pins. -/
def pinColours (pins : List (ℕ × ℕ)) (i : ℕ) : List ℕ :=
  (pins.filter fun p => decide (p.1 = i)).map Prod.snd

/-- The local factor at a vertex of degree `d` with prescribed colours `cs`:
`∑ₓ v_x ^ d ∏_{c ∈ cs} [c = x]`. -/
def rankOneVertexFactor (v : Fin q → K) (d : ℕ) (cs : List ℕ) : K :=
  ∑ x : Fin q, v x ^ d * (cs.map fun c => if c = x.val then (1 : K) else 0).prod

/-- The closed form of a rank-one pinned value on a multigraph code and a pin
list: `c ^ |E|` times the product over the vertices of the local factors. -/
def rankOneClosedForm (c : K) (v : Fin q → K) (data : MixedCode × List (ℕ × ℕ)) : K :=
  c ^ data.1.edges.length *
    ((List.range data.1.vertices).reverse.map fun i =>
      rankOneVertexFactor v (PlanarHom.GraphDegreeMachines.degree data.1 i)
        (pinColours data.2 i)).prod

/-! ### The machine -/

/-- A finite sum of polynomial-time field-valued functions is polynomial
time. -/
theorem fp_finsetSum {α I : Type} [DecidableEq I] (basis : Module.Basis (Fin dimension) ℚ K)
    (ea : PlanarHom.Complexity.BitEncoding α) (S : Finset I) (f : α → I → K)
    (hf : ∀ i ∈ S, FP ea (numberFieldEncoding basis) (fun a => f a i)) :
    FP ea (numberFieldEncoding basis) (fun a => ∑ i ∈ S, f a i) := by
  induction S using Finset.induction_on with
  | empty => simpa using fp_const ea (numberFieldEncoding basis) (0 : K)
  | @insert i S hi ih =>
    have ht := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    exact (((hf i (Finset.mem_insert_self _ _)).pair ht).comp
      (PlanarHom.FixedFieldArithmetic.fp_addition basis)).congr (fun a => by simp [hi])

theorem fp_indicator (basis : Module.Basis (Fin dimension) ℚ K) (n : ℕ) :
    FP BitEncoding.nat (numberFieldEncoding basis) (fun c => if c = n then (1 : K) else 0) := by
  have hb := ((fp_id BitEncoding.nat).pair (fp_const BitEncoding.nat BitEncoding.nat n)).comp
    PlanarHom.NatListSumMachines.fp_equal
  exact (hb.comp (PlanarHom.ArithmeticCircuitPrimitives.fp_bool_unary (numberFieldEncoding basis)
    fun b => if b then (1 : K) else 0)).congr
    fun c => by by_cases h : c = n <;> simp [h]

theorem fp_rankOneVertexFactor (basis : Module.Basis (Fin dimension) ℚ K) (v : Fin q → K) :
    FP (BitEncoding.unaryNat.prod BitEncoding.nat.list) (numberFieldEncoding basis)
      (fun p => rankOneVertexFactor v p.1 p.2) := by
  classical
  have h := fp_finsetSum basis (BitEncoding.unaryNat.prod BitEncoding.nat.list) Finset.univ
    (fun p (x : Fin q) => v x ^ p.1 * (p.2.map fun c => if c = x.val then (1 : K) else 0).prod)
    (fun x _ => by
      have hpow := (fp_fst BitEncoding.unaryNat BitEncoding.nat.list).comp
        (PlanarHom.FixedPowerMachines.fp_power basis (v x))
      have hind := ((fp_snd BitEncoding.unaryNat BitEncoding.nat.list).comp
        (PlanarHom.ListMapMachines.fp_map BitEncoding.nat (numberFieldEncoding basis) _
          (fp_indicator basis x.val))).comp
          (PlanarHom.MaterializedFieldListMachines.fp_product basis)
      exact (hpow.pair hind).comp (PlanarHom.FixedFieldArithmetic.fp_multiplication basis))
  exact h.congr fun p => rfl

/-- The context of a vertex: the endpoint list of the edges and the pins. -/
abbrev pinContextBits := BitEncoding.nat.list.prod pinPairBits.list

/-- The degree of a vertex, counted in the endpoint list. -/
theorem fp_degreeAt :
    FP (pinContextBits.prod BitEncoding.nat) BitEncoding.unaryNat
      (fun p : (List ℕ × List (ℕ × ℕ)) × ℕ => (p.1.1.filter fun x => decide (x = p.2)).length) :=
  (((fp_fst pinContextBits BitEncoding.nat).comp
      (fp_fst BitEncoding.nat.list pinPairBits.list)).pair
    (fp_snd pinContextBits BitEncoding.nat)).comp PlanarHom.GraphDegreeMachines.fp_count

/-- The colours prescribed at a vertex. -/
theorem fp_coloursAt :
    FP (pinContextBits.prod BitEncoding.nat) BitEncoding.nat.list
      (fun p : (List ℕ × List (ℕ × ℕ)) × ℕ => pinColours p.1.2 p.2) := by
  have hp : FP (BitEncoding.nat.prod pinPairBits) BitEncoding.bool
      (fun q : ℕ × (ℕ × ℕ) => decide (q.2.1 = q.1)) :=
    (((fp_snd BitEncoding.nat pinPairBits).comp (fp_fst BitEncoding.nat BitEncoding.nat)).pair
      (fp_fst BitEncoding.nat pinPairBits)).comp PlanarHom.NatListSumMachines.fp_equal
  have hfilter := ((fp_snd pinContextBits BitEncoding.nat).pair
      ((fp_fst pinContextBits BitEncoding.nat).comp
        (fp_snd BitEncoding.nat.list pinPairBits.list))).comp
    (PlanarHom.ListContextFilterMachines.fp_filterWithContext BitEncoding.nat pinPairBits _ hp)
  exact hfilter.comp (PlanarHom.ListMapMachines.fp_map pinPairBits BitEncoding.nat Prod.snd
    (fp_snd BitEncoding.nat BitEncoding.nat))

theorem fp_vertexStep (basis : Module.Basis (Fin dimension) ℚ K) (v : Fin q → K) :
    FP (pinContextBits.prod BitEncoding.nat) (numberFieldEncoding basis)
      (fun p : (List ℕ × List (ℕ × ℕ)) × ℕ =>
        rankOneVertexFactor v ((p.1.1.filter fun x => decide (x = p.2)).length)
          (pinColours p.1.2 p.2)) :=
  (fp_degreeAt.pair fp_coloursAt).comp (fp_rankOneVertexFactor basis v)

/-- The endpoint list of the edges and the pin list, read from a multigraph code with pins. -/
theorem fp_pinContext : FP (MixedCode.encoding.prod pinPairBits.list) pinContextBits
    (fun data => (PlanarHom.GraphDegreeMachines.endpoints data.1.edges, data.2)) :=
  ((fp_fst MixedCode.encoding pinPairBits.list).comp
    (MixedCode.fp_edges.comp PlanarHom.GraphDegreeMachines.fp_endpoints)).pair
    (fp_snd MixedCode.encoding pinPairBits.list)

/-- The vertices of a multigraph code with pins, in decreasing order. -/
theorem fp_vertexRange : FP (MixedCode.encoding.prod pinPairBits.list) BitEncoding.nat.list
    (fun data => (List.range data.1.vertices).reverse) :=
  (fp_fst MixedCode.encoding pinPairBits.list).comp
    (MixedCode.fp_vertices.comp PlanarHom.UnaryRangeMachines.fp_range)

/-- A polynomial-time value on a multigraph code with pins, times a fixed scalar to the number of
edges, is computed in polynomial time. -/
theorem fp_edgePower_mul (basis : Module.Basis (Fin dimension) ℚ K) (c : K) {g}
    (hg : FP (MixedCode.encoding.prod pinPairBits.list) (numberFieldEncoding basis) g) :
    FP (MixedCode.encoding.prod pinPairBits.list) (numberFieldEncoding basis)
      (fun data => c ^ data.1.edges.length * g data) := by
  have hpow : FP (MixedCode.encoding.prod pinPairBits.list) (numberFieldEncoding basis)
      (fun data => c ^ data.1.edges.length) :=
    ((fp_fst MixedCode.encoding pinPairBits.list).comp
      (MixedCode.fp_edges.comp (PlanarHom.ListUnaryLengthMachine.fp_length _))).comp
      (PlanarHom.FixedPowerMachines.fp_power basis c)
  exact ((hpow.pair hg).comp (PlanarHom.FixedFieldArithmetic.fp_multiplication basis)).congr
    fun data => rfl

/-- The closed form is computed in polynomial time from the multigraph code
and the pin list. -/
theorem fp_rankOneClosedForm (basis : Module.Basis (Fin dimension) ℚ K) (c : K) (v : Fin q → K) :
    FP (MixedCode.encoding.prod pinPairBits.list) (numberFieldEncoding basis)
      (rankOneClosedForm c v) := by
  have hlist := (fp_pinContext.pair fp_vertexRange).comp
    (PlanarHom.ListContextMachines.fp_mapWithContext pinContextBits BitEncoding.nat
      (numberFieldEncoding basis) _ (fp_vertexStep basis v))
  exact (fp_edgePower_mul basis c
    (hlist.comp (PlanarHom.MaterializedFieldListMachines.fp_product basis))).congr fun data => rfl

/-! ### The closed form on the data of a pinned input -/

theorem prod_map_range_reverse {R : Type} [CommMonoid R] (n : ℕ) (f : ℕ → R) :
    (((List.range n).reverse).map f).prod = ∏ i : Fin n, f i.val := by
  rw [List.map_reverse, List.prod_reverse, ← Fin.prod_univ_fun_getElem]
  apply Fintype.prod_equiv (finCongr (List.length_range (n := n)))
  intro i
  simp [List.getElem_range]

theorem mem_pinColours {q : ℕ} (input : PinnedFaceInput q) (w : Fin input.graph.vertices)
    (c : ℕ) : c ∈ pinColours input.pinPairs w.val ↔ ∃ p ∈ input.pins, p.1 = w ∧ p.2.val = c := by
  unfold pinColours PinnedFaceInput.pinPairs
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨_, ⟨⟨p, hp, rfl⟩, hw⟩, rfl⟩
    exact ⟨p, hp, Fin.ext hw, rfl⟩
  · rintro ⟨p, hp, rfl, rfl⟩
    exact ⟨_, ⟨⟨p, hp, rfl⟩, rfl⟩, rfl⟩

theorem forall_pinColours_iff {q : ℕ} (input : PinnedFaceInput q) (w : Fin input.graph.vertices)
    (x : Fin q) : (∀ c ∈ pinColours input.pinPairs w.val, c = x.val) ↔ input.Allowed w x := by
  constructor
  · intro h p hp hw
    exact Fin.ext (h _ ((mem_pinColours input w _).mpr ⟨p, hp, hw, rfl⟩))
  · intro h c hc
    obtain ⟨p, hp, hw, rfl⟩ := (mem_pinColours input w c).mp hc
    exact congrArg Fin.val (h p hp hw)

theorem toPlanarHomMixedCode_edges_length (g : PlanarCounting.Statement.GraphCode) :
    g.toPlanarHomMixedCode.edges.length = g.edges.length := by
  simp [PlanarCounting.Statement.GraphCode.toPlanarHomMixedCode]

omit [Algebra ℚ K] in
theorem rankOneVertexFactor_eq (input : PinnedFaceInput q) (v : Fin q → K)
    (w : Fin input.graph.vertices) (d : ℕ) :
    rankOneVertexFactor v d (pinColours input.pinPairs w.val) = rankOneLocalFactor input v w d := by
  classical
  unfold rankOneVertexFactor rankOneLocalFactor
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [prod_indicator_list]
  have hiff := forall_pinColours_iff input w x
  by_cases h : input.Allowed w x
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h, mul_one]
  · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h, mul_zero]

/-- The pinned value of a rank-one matrix is the closed form on the
multigraph code and the pins read from the input. -/
theorem pinnedValue_eq_rankOneClosedForm (P : Presentation q) (c : P.field.K)
    (v : Fin q → P.field.K) (rankOne : ∀ x y, P.interaction.table x y = c * v x * v y)
    (input : PinnedFaceInput q) :
    pinnedValue P input =
      rankOneClosedForm c v (input.graph.toPlanarHomMixedCode, input.pinPairs) := by
  rw [pinnedValue_rankOne P c v rankOne input]
  unfold rankOneClosedForm
  rw [prod_map_range_reverse, toPlanarHomMixedCode_edges_length]
  congr 1
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [← rankOneVertexFactor_eq input v w]
  congr 1
  exact publicDegree_eq_mixedDegree input.graph input.valid w

/-- **Pinned one-face evaluation at rank one** (Section 48). If
`M(x, y) = c · v_x · v_y` over the coefficient field, the pinned value
`Z_M(G; τ)` is computed in polynomial time, for any number of pins at any
vertices. -/
theorem pinnedOneFaceEvaluation_of_rankOne (P : Presentation q) (c : P.field.K)
    (v : Fin q → P.field.K) (rankOne : ∀ x y, P.interaction.table x y = c * v x * v y) :
    PinnedOneFaceEvaluation P := by
  unfold PinnedOneFaceEvaluation PlanarCounting.Statement.HasPolynomialTimeAlgorithm
  have h1 := SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses
    pinnedRecord_parse_polytime (fp_rankOneClosedForm P.field.planarHomBasis c v)
  have h2 := SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses h1
    P.field.planar_hom_answer_writer
  exact tm2_pullback h2 PinnedFaceInput.record (encodePinnedFaceInput_eq_record)
    (fun input => by
      rw [pinnedValue_eq_rankOneClosedForm P c v rankOne input]
      rfl)

/-- The ordinary sheet of a rank-one matrix has pinned one-face evaluation. -/
theorem pinnedSheetEvaluation_ordinary_of_rankOne (P : Presentation q) (c : P.field.K)
    (v : Fin q → P.field.K) (rankOne : ∀ x y, P.interaction.table x y = c * v x * v y) :
    PinnedSheetEvaluation (.ordinary P) :=
  pinnedOneFaceEvaluation_of_rankOne P c v rankOne

end SymPlGH.Paper.Witnesses
