module

public import SymPlGH.Evaluation.Parity.LeafStar
public import SymPlGH.Problem.TwoSortedFramed.TwoSortedFramedBoundaryGauge
public import SymPlGH.Problem.TwoSorted.TwoSortedTwinLiftFieldedValue
public import SymPlGH.Problem.TwoSorted.TwoSortedTwinCouponExactValue
public import SymPlGH.Problem.TwoSorted.TwoSortedMarkedMacroGauge
public import SymPlGH.Problem.TwoSortedFramed.TwoSortedFramedLocalTransport
public import SymPlGH.Problem.TwoSorted.TwoSortedMarkedMacroWriter

/-!
# The value of the leaf adjustment

See Lemma 16.7. The physical
sorted edge is `B(x, α) = φ_x Λ(i(x), α)` with `φ = β²`. Summing a left
vertex of degree `d` over the physical colours of its class gives the
moment `W_i(d) = ∑_{x ∈ C_i} φ_x^d` (`weightedBaseValue_physical`); a
right leaf adds one to `d` at the cost of the row sum `ρ` of `Λ`
(`leafMacro_rootedValue`).

* `physicalPresentation`: the bare sorted edge.
* `leafMacro e`, `rootMacro`: the two families of rooted macros, `e`
  right leaves at a left vertex, nothing at a right vertex, each padded to
  the common width `W`.
* `bareValue_leafQuery`: the bare value of the graph with the leaves
  attached is the class-level value with the moment of degree
  `deg + e` at each left vertex, times the fixed local scalars.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Evaluation.Parity

open SymPlGH.TwoSorted PlanarCounting.Statement
open scoped BigOperators Classical

section Physical

variable {K : Type} [CommRing K] {q n : ℕ} (cls : Fin q → Fin n) (φ : Fin q → K)
  (Λ : Fin n → Fin n → K)

/-- **Physical colours contract to class moments.** At a left vertex of
degree `d` with extra weight `φ^k`, the class `i` receives `W_i(d + k)`. -/
theorem weightedBaseValue_physical (g : SymPlGH.TwoSorted.GraphCode) (valid : g.Valid)
    (k : Fin g.leftVertices → ℕ) :
    g.weightedBaseValue valid (fun x α => φ x * Λ (cls x) α) (fun v x => φ x ^ k v) (fun _ _ => 1) =
      g.weightedBaseValue valid Λ (fun v i => classMoment cls φ i (g.leftDegree v + k v))
        (fun _ _ => 1) := by
  unfold SymPlGH.TwoSorted.GraphCode.weightedBaseValue
  let le : Fin g.edges.length → Fin g.leftVertices := fun e => ⟨(g.edges.get e).1, (valid e).1⟩
  let re : Fin g.edges.length → Fin g.rightVertices := fun e => ⟨(g.edges.get e).2, (valid e).2⟩
  have hdeg (v : Fin g.leftVertices) :
      (Finset.univ.filter (fun e => le e = v)).card = g.leftDegree v := by
    unfold SymPlGH.TwoSorted.GraphCode.leftDegree
    congr 1
  have phase (la : Fin g.leftVertices → Fin q) :
      (∏ e, φ (la (le e))) = ∏ v, φ (la v) ^ g.leftDegree v := by
    rw [← SymPlGH.TwoSorted.prod_weight_pow_fibreCount le (fun v => φ (la v))]
    exact Finset.prod_congr rfl fun v _ => by congr 1; convert hdeg v
  change (∑ la : Fin g.leftVertices → Fin q, ∑ ra : Fin g.rightVertices → Fin n,
      (∏ e, φ (la (le e)) * Λ (cls (la (le e))) (ra (re e))) * (∏ v, φ (la v) ^ k v) *
        ∏ _w : Fin g.rightVertices, (1 : K)) =
    ∑ la : Fin g.leftVertices → Fin n, ∑ ra : Fin g.rightVertices → Fin n,
      (∏ e, Λ (la (le e)) (ra (re e))) * (∏ v, classMoment cls φ (la v) (g.leftDegree v + k v)) *
        ∏ _w : Fin g.rightVertices, (1 : K)
  simp only [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib]
  calc
    _ = ∑ ra : Fin g.rightVertices → Fin n, ∑ la : Fin g.leftVertices → Fin q,
        (∏ e, Λ (cls (la (le e))) (ra (re e))) * ∏ v, φ (la v) ^ (g.leftDegree v + k v) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ra _ => Finset.sum_congr rfl fun la _ => ?_
      rw [phase]
      simp only [pow_add, Finset.prod_mul_distrib]
      ring
    _ = ∑ ra : Fin g.rightVertices → Fin n, ∑ c : Fin g.leftVertices → Fin n,
        (∏ e, Λ (c (le e)) (ra (re e))) * ∏ v, classMoment cls φ (c v) (g.leftDegree v + k v) := by
      refine Finset.sum_congr rfl fun ra _ => ?_
      exact sum_class_fibres cls (fun v x => φ x ^ (g.leftDegree v + k v))
        (fun c => ∏ e, Λ (c (le e)) (ra (re e)))
    _ = _ := Finset.sum_comm

end Physical

section Macros

variable {fld : ExactFieldPresentation} {q n : ℕ} (cls : Fin q → Fin n) (φ : Fin q → fld.K)
  (Λ : Fin n → Fin n → fld.K)

/-- **The physical sorted edge** `φ_x Λ(i(x), α)` with no fields. -/
abbrev physicalPresentation : SymPlGH.TwoSorted.Presentation q n where
  field := fld
  block x α := φ x * Λ (cls x) α
  leftFields := []
  rightFields := []

/-- The residue palette without constraints. -/
abbrev freePhysical := freeResiduePalette (physicalPresentation cls φ Λ)

/-- Every degree is legal for the free physical presentation. -/
theorem free_legal {side : Bool} (a b : ℕ) :
    a % (freePhysical cls φ Λ).shoreOrder side = b % (freePhysical cls φ Λ).shoreOrder side := by
  cases side <;> simp [ResiduePalette.shoreOrder, freeResiduePalette, Nat.mod_one]

/-- `e` right leaves at a left root, padded to width `W`. -/
def leafMacro (W e : ℕ) (he : e ≤ W) : MarkedRootedMacro (freePhysical cls φ Λ) false 0 W where
  code := leafCode W e he
  rootMarks := []
  sameMarks i := i.elim0
  oppositeMarks _ := []
  plane := leafCode_planar W e he false rfl
  sameLegal i := i.elim0
  oppositeLegal _ := free_legal cls φ Λ _ _

/-- Nothing at a right root, padded to width `W`. -/
def rootMacro (W : ℕ) : MarkedRootedMacro (freePhysical cls φ Λ) true 0 W where
  code := emptyCode W
  rootMarks := []
  sameMarks i := i.elim0
  oppositeMarks _ := []
  plane := emptyCode_planar W true
  sameLegal i := i.elim0
  oppositeLegal _ := free_legal cls φ Λ _ _

/-- The leaf macro is legal at every degree. -/
theorem leafMacro_legalAt (W e : ℕ) (he : e ≤ W) (d : ℕ) : (leafMacro cls φ Λ W e he).LegalAt d :=
  free_legal cls φ Λ _ _

/-- The root macro is legal at every degree. -/
theorem rootMacro_legalAt (W : ℕ) (d : ℕ) : (rootMacro cls φ Λ W).LegalAt d :=
  free_legal cls φ Λ _ _

/-- **The leaf macro reads `(∑_α B(x, α))^e · n^(W - e)`.** -/
theorem leafMacro_rootedValue (W e : ℕ) (he : e ≤ W) (x : Fin q) :
    (leafMacro cls φ Λ W e he).rootedValue ⟨.inl x, rfl⟩ =
      (∑ α, φ x * Λ (cls x) α) ^ e * (n : fld.K) ^ (W - e) := by
  unfold MarkedRootedMacro.rootedValue
  refine (rootedWeightedValue_pendantStar (V := Fin 0 ⊕ Fin W) (E := Fin e)
    ((leafCode W e he).oriented false) (fun k => Sum.inr (Fin.castLE he k)) (fun k => rfl)
    (fun k => rfl) _ _ _).trans ?_
  rw [Fintype.prod_sum_type]
  simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul]
  have term (j : Fin W) :
      (∑ c : Fin (q + n), (leafMacro cls φ Λ W e he).privateWeight (.inr j) c *
        symmetricBlock (physicalPresentation cls φ Λ).block (finSumFinEquiv (.inl x)) c ^
          (if j.val < e then 1 else 0)) =
      if j.val < e then ∑ α, φ x * Λ (cls x) α else (n : fld.K) := by
    rw [Fin.sum_univ_add]
    simp only [MarkedRootedMacro.privateWeight, leafMacro, Sum.elim_inr, finSumFinEquiv_apply_left,
      symmetricBlock_left_right]
    split_ifs <;> simp [supportedShoreWord, shoreSide, shoreWordValue]
  refine (Finset.prod_congr (g := fun j : Fin W => if j.val < e then ∑ α, φ x * Λ (cls x) α
      else (n : fld.K)) rfl fun j _ => ?_).trans ?_
  · rw [← term j]
    refine Finset.sum_congr rfl fun c _ => ?_
    congr 2
    rw [Finset.filter_congr_decidable]
    split_ifs with hj
    · rw [Finset.card_eq_one]
      refine ⟨⟨j.val, hj⟩, ?_⟩
      ext k
      rw [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨-, h⟩
        apply Fin.ext
        have := congrArg Fin.val (Sum.inr_injective h)
        simpa using this
      · rintro rfl
        exact ⟨Finset.mem_univ _, congrArg Sum.inr (Fin.ext rfl)⟩
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro k _ h
      apply hj
      have := congrArg Fin.val (Sum.inr_injective h)
      simp at this
      omega
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have h1 : (Finset.univ.filter (fun j : Fin W => j.val < e)).card = e := by
    rw [Fin.card_filter_val_lt]; omega
  have h2 : (Finset.univ.filter (fun j : Fin W => ¬ j.val < e)).card = W - e := by
    have := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun j : Fin W => j.val < e)
    rw [h1, Finset.card_univ, Fintype.card_fin] at this
    omega
  rw [h1, h2]

/-- **The root macro reads `q^W`** (its `W` isolated left vertices). -/
theorem rootMacro_rootedValue (W : ℕ) (α : Fin n) :
    (rootMacro cls φ Λ W).rootedValue ⟨.inr α, rfl⟩ = (q : fld.K) ^ W := by
  unfold MarkedRootedMacro.rootedValue
  refine (rootedWeightedValue_pendantStar (V := Fin 0 ⊕ Fin W) (E := Fin 0)
    ((emptyCode W).oriented true) (fun k => k.elim0) (fun k => k.elim0)
    (fun k => k.elim0) _ _ _).trans ?_
  rw [Fintype.prod_sum_type]
  simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul]
  have term (j : Fin W) :
      (∑ c : Fin (q + n), (rootMacro cls φ Λ W).privateWeight (.inr j) c *
        symmetricBlock (physicalPresentation cls φ Λ).block (finSumFinEquiv (.inr α)) c ^ 0) =
      (q : fld.K) := by
    rw [Fin.sum_univ_add]
    simp [MarkedRootedMacro.privateWeight, rootMacro, supportedShoreWord, shoreSide, shoreWordValue]
  refine (Finset.prod_congr (g := fun _ : Fin W => (q : fld.K)) rfl fun j _ => ?_).trans ?_
  · rw [← term j]
    refine Finset.sum_congr rfl fun c _ => ?_
    congr 2
  · rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Every list of labels from an empty palette is empty. -/
theorem list_fin_zero_eq_nil (l : List (Fin 0)) : l = [] := by
  cases l with
  | nil => rfl
  | cons a _ => exact a.elim0

/-- An input of the physical presentation has no fields. -/
theorem physical_noFields (x : FieldedInput (physicalPresentation cls φ Λ)) :
    x = noFieldsInput (physicalPresentation cls φ Λ) x.graph := by
  cases x with
  | mk graph lm rm =>
    unfold noFieldsInput
    congr 1
    · funext v; exact list_fin_zero_eq_nil _
    · funext v; exact list_fin_zero_eq_nil _

variable {leftLabels rightLabels W : ℕ} (eOf : Fin leftLabels → ℕ) (heOf : ∀ i, eOf i ≤ W)

/-- The left macro selected by a label. -/
abbrev leftLeaf (i : Fin leftLabels) : MarkedRootedMacro (freePhysical cls φ Λ) false 0 W :=
  leafMacro cls φ Λ W (eOf i) (heOf i)

/-- The right macro, the same for every label. -/
abbrev rightRoot (_ : Fin rightLabels) : MarkedRootedMacro (freePhysical cls φ Λ) true 0 W :=
  rootMacro cls φ Λ W

/-- The leaf graph of a labelled plane input. -/
abbrev leafQuery (input : LabelledMacroPlaneInput leftLabels rightLabels) : PlaneInput :=
  input.variableQuery (fun i => (leftLeaf cls φ Λ eOf heOf i).code)
    (fun i => (rightRoot cls φ Λ (rightLabels := rightLabels) i).code)
    (fun i => (leftLeaf cls φ Λ eOf heOf i).plane) (fun i => (rightRoot cls φ Λ i).plane)

/-- The leaf law of a labelled macro input. -/
theorem leaf_law (input : LabelledMacroPlaneInput leftLabels rightLabels) :
    LabelledMacroPlaneInput.MarkedResidueLaw input (leftLeaf cls φ Λ eOf heOf) (rightRoot cls φ Λ) :=
  ⟨fun _ => leafMacro_legalAt cls φ Λ _ _ _ _, fun _ => rootMacro_legalAt cls φ Λ _ _⟩

/-- **The value of the leaf graph** (Section 16, the leaf rule): every left
vertex with `e` leaves receives the moment of degree `deg + e`, times
`ρ^e n^(W-e)`; every right vertex receives `q^W`. -/
theorem bareValue_leafQuery (ρ : fld.K) (hρ : ∀ i, ∑ α, Λ i α = ρ)
    (input : LabelledMacroPlaneInput leftLabels rightLabels) :
    bareValue (physicalPresentation cls φ Λ) (leafQuery cls φ Λ eOf heOf input) =
      ((∏ v, ρ ^ eOf (LabelledMacroPlaneInput.leftLabel input v) * (n : fld.K) ^ (W - eOf (LabelledMacroPlaneInput.leftLabel input v))) *
          ∏ _w : Fin input.val.1.val.rightVertices, (q : fld.K) ^ W) *
        input.val.1.val.weightedBaseValue (Classical.choose input.val.1.property) Λ
          (fun v i => classMoment cls φ i (input.val.1.val.leftDegree v + eOf (LabelledMacroPlaneInput.leftLabel input v)))
          (fun _ _ => 1) := by
  let C := LabelledMacroPlaneInput.markedAssembly input (leftLeaf cls φ Λ eOf heOf) (rightRoot cls φ Λ)
    (leaf_law cls φ Λ eOf heOf input)
  have noFields : C.input = noFieldsInput (physicalPresentation cls φ Λ) C.input.graph :=
    physical_noFields cls φ Λ C.input
  have step1 : bareValue (physicalPresentation cls φ Λ) (leafQuery cls φ Λ eOf heOf input) =
      residueValue (freePhysical cls φ Λ) C.query := by
    change _ = fieldedValue (physicalPresentation cls φ Λ) C.input
    rw [noFields, fieldedValue_noFields_eq_bareValue]
    rfl
  rw [step1, C.query_value]
  have hl : C.weights.effectiveLeft C.leftCode C.rightCode (physicalPresentation cls φ Λ).block =
      fun v x => (ρ ^ eOf (LabelledMacroPlaneInput.leftLabel input v) * (n : fld.K) ^ (W - eOf (LabelledMacroPlaneInput.leftLabel input v))) *
        φ x ^ eOf (LabelledMacroPlaneInput.leftLabel input v) := by
    funext v x
    rw [C.effectiveLeft_eq]
    change gradedProductTable _ [] x * (leafMacro cls φ Λ W _ _).rootedValue ⟨.inl x, rfl⟩ = _
    rw [leafMacro_rootedValue]
    simp only [gradedProductTable, List.map_nil, List.prod_nil, Pi.one_apply, one_mul]
    rw [← Finset.mul_sum, hρ]
    ring
  have hr : C.weights.effectiveRight C.leftCode C.rightCode (physicalPresentation cls φ Λ).block =
      fun _ _ => (q : fld.K) ^ W * 1 := by
    funext v y
    rw [C.effectiveRight_eq]
    change gradedProductTable _ [] y * (rootMacro cls φ Λ W).rootedValue ⟨.inr y, rfl⟩ = _
    rw [rootMacro_rootedValue]
    simp only [gradedProductTable, List.map_nil, List.prod_nil, Pi.one_apply, one_mul, mul_one]
  rw [hl, hr, weightedBaseValue_mul_vertexScalars]
  congr 1
  exact weightedBaseValue_physical cls φ Λ _ _ _

end Macros

end SymPlGH.Evaluation.Parity
