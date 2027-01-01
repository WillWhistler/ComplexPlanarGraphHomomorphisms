module

public import SymPlGH.Decision.Primary.Physical
public import SymPlGH.Decision.Primary.ProductLabels
public import SymPlGH.Decision.Primary.Torsion
public import SymPlGH.Decision.Even.Sound
public import SymPlGH.Problem.Cyclic.CyclicNormalizedBoundary
public import SymPlGH.Problem.TwoSortedFramed.TwoSortedFramedBoundaryProducts

/-!
# From a gadget of the palette to a neutral table of a cyclic datum

Lemma 11.2 (the factor `Z_D` of the factorization is legal for the datum) with Theorem 42.1 (neutral
tables): a gadget of a palette with two bare row ports, connected, whose port degrees are
divisible by the tag period of a cyclic datum over any frame of the one-table product palette,
becomes a neutral table of that datum after the product labels, the frame, the period loosening,
the coefficient extension and the edge normalization. The table changes only by a nonzero scalar
and a root-of-unity diagonal, so flat neutral tables give torsion ratios of the original table.

* `CyclicBoundaryGadget.ofBareLocal`: full tags on the private vertices, empty rows at the ports.
* `ofBareLocal_tensor`, `ofBareLocal_terminalTag`.
* `graphPortsConnected_congr`, `boundaryVertexDegree_congr`, `isOfFinOrder_exposedGauge`.
* `hasTorsionRatios_of_ringHomClass`, `HasTorsionRatios.of_const_mul`, `HasTorsionRatios.of_mul_torsion`.
* `hasTorsionRatios_of_neutralTables`: the transfer.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Primary

open SymPlGH SymPlGH.TwoSorted SymPlGH.TwoSorted.ResidueBoundaryGadget PlanarCounting.Statement
open scoped Classical

section Bare

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {period n : ℕ}
  {word : Fin n → Bool}

/-- Full tags on the private vertices (closing each at the full period), empty rows at the
ports. -/
def ofBareLocal (positive : 0 < period) (ld : R.leftOrder ∣ period) (rd : R.rightOrder ∣ period)
    (leftUnit : Fin P.leftFields.length) (rightUnit : Fin P.rightFields.length)
    (left_grade : R.left_grade leftUnit = 0) (right_grade : R.right_grade rightUnit = 0)
    (G : ResidueBoundaryGadget R word) : CyclicBoundaryGadget R period word where
  graph := G.input.graph
  ports := G.ports
  typed := G.typed
  ordered := G.ordered
  left v := if Sum.inl v ∈ Set.range G.ports then [] else
    cyclicTaggedWord R.left_grade leftUnit positive R.leftPositive ld
      (G.input.graph.val.leftDegree v) (G.input.leftMarks v)
  right v := if Sum.inr v ∈ Set.range G.ports then [] else
    cyclicTaggedWord R.right_grade rightUnit positive R.rightPositive rd
      (G.input.graph.val.rightDegree v) (G.input.rightMarks v)
  leftLift v entry mem := by
    by_cases on : Sum.inl v ∈ Set.range G.ports
    · rw [ite_eq_left on] at mem
      exact absurd mem (List.not_mem_nil)
    · rw [ite_eq_right on] at mem
      exact (cyclicTaggedWord_legal R.left_grade leftUnit positive R.leftPositive ld left_grade _ _
        (G.legal.1 v on)).1 entry mem
  rightLift v entry mem := by
    by_cases on : Sum.inr v ∈ Set.range G.ports
    · rw [ite_eq_left on] at mem
      exact absurd mem (List.not_mem_nil)
    · rw [ite_eq_right on] at mem
      exact (cyclicTaggedWord_legal R.right_grade rightUnit positive R.rightPositive rd right_grade _ _
        (G.legal.2 v on)).1 entry mem
  leftClosed v off := by
    rw [ite_eq_right off]
    exact (cyclicTaggedWord_legal R.left_grade leftUnit positive R.leftPositive ld left_grade _ _
      (G.legal.1 v off)).2
  rightClosed v off := by
    rw [ite_eq_right off]
    exact (cyclicTaggedWord_legal R.right_grade rightUnit positive R.rightPositive rd right_grade _ _
      (G.legal.2 v off)).2

/-- The cyclic gadget of a bare gadget has no marks at the boundary left vertices. -/
theorem ofBareLocal_bare (positive : 0 < period) (ld : R.leftOrder ∣ period)
    (rd : R.rightOrder ∣ period) (leftUnit : Fin P.leftFields.length)
    (rightUnit : Fin P.rightFields.length) (left_grade : R.left_grade leftUnit = 0)
    (right_grade : R.right_grade rightUnit = 0) (G : ResidueBoundaryGadget R word) (i : Fin n)
    (v : Fin G.input.graph.val.leftVertices) (h : G.ports i = Sum.inl v) :
    (ofBareLocal positive ld rd leftUnit rightUnit left_grade right_grade G).left v = [] := by
  change (if Sum.inl v ∈ Set.range G.ports then [] else _) = []
  rw [ite_eq_left ⟨i, h⟩]

set_option backward.isDefEq.respectTransparency false in
/-- The local tensor of the cyclic gadget of a bare gadget with unmarked terminals is its tensor. -/
theorem ofBareLocal_tensor (positive : 0 < period) (ld : R.leftOrder ∣ period)
    (rd : R.rightOrder ∣ period) (leftUnit : Fin P.leftFields.length)
    (rightUnit : Fin P.rightFields.length) (left_grade : R.left_grade leftUnit = 0)
    (right_grade : R.right_grade rightUnit = 0) (leftValue : P.leftFields.get leftUnit = 1)
    (rightValue : P.rightFields.get rightUnit = 1) (G : ResidueBoundaryGadget R word)
    (bare : G.UnmarkedTerminals) :
    ((ofBareLocal positive ld rd leftUnit rightUnit left_grade right_grade G).toLocal ld rd).tensor =
      G.tensor := by
  funext c
  rw [ResidueBoundaryGadget.tensor_eq_weightedRead, G.tensor_eq_weightedRead]
  congr 1
  · funext v
    change gradedProductTable P.leftFields ((if Sum.inl v ∈ Set.range G.ports then [] else
      cyclicTaggedWord R.left_grade leftUnit positive R.leftPositive ld
        (G.input.graph.val.leftDegree v) (G.input.leftMarks v)).map Prod.fst) = _
    by_cases on : Sum.inl v ∈ Set.range G.ports
    · rw [ite_eq_left on, bare.1 v on]
      rfl
    · rw [ite_eq_right on]
      unfold gradedProductTable
      rw [List.map_map]
      exact cyclicTaggedWord_product R.left_grade leftUnit positive R.leftPositive ld _ _
        P.leftFields.get leftValue
  · funext v
    change gradedProductTable P.rightFields ((if Sum.inr v ∈ Set.range G.ports then [] else
      cyclicTaggedWord R.right_grade rightUnit positive R.rightPositive rd
        (G.input.graph.val.rightDegree v) (G.input.rightMarks v)).map Prod.fst) = _
    by_cases on : Sum.inr v ∈ Set.range G.ports
    · rw [ite_eq_left on, bare.2 v on]
      rfl
    · rw [ite_eq_right on]
      unfold gradedProductTable
      rw [List.map_map]
      exact cyclicTaggedWord_product R.right_grade rightUnit positive R.rightPositive rd _ _
        P.rightFields.get rightValue

/-- When the boundary degrees are multiples of the period, the terminal tags of the cyclic gadget
    are zero. -/
theorem ofBareLocal_terminalTag (positive : 0 < period) (ld : R.leftOrder ∣ period)
    (rd : R.rightOrder ∣ period) (leftUnit : Fin P.leftFields.length)
    (rightUnit : Fin P.rightFields.length) (left_grade : R.left_grade leftUnit = 0)
    (right_grade : R.right_grade rightUnit = 0) (G : ResidueBoundaryGadget R word)
    (deg : ∀ i, period ∣ TwinPhaseCompletionData.boundaryVertexDegree G.input.graph.val (G.ports i)) :
    (ofBareLocal positive ld rd leftUnit rightUnit left_grade right_grade G).terminalTag positive =
      fun _ => ⟨0, positive⟩ := by
  funext i
  apply Fin.ext
  have d := deg i
  unfold CyclicBoundaryGadget.terminalTag
  simp only [ofBareLocal]
  rcases hp : G.ports i with v | v
  · have on : Sum.inl v ∈ Set.range G.ports := ⟨i, hp⟩
    rw [hp] at d
    simp only [Sum.elim_inl, on, ↓reduceIte, List.map_nil, List.sum_nil, Nat.zero_mod,
      Nat.sub_zero, Nat.add_mod_right]
    exact Nat.eq_zero_of_dvd_of_lt ((Nat.dvd_mod_iff (dvd_refl _)).mpr d) (Nat.mod_lt _ positive)
  · have on : Sum.inr v ∈ Set.range G.ports := ⟨i, hp⟩
    rw [hp] at d
    simp only [Sum.elim_inr, on, ↓reduceIte, List.map_nil, List.sum_nil, Nat.zero_mod,
      Nat.sub_zero, Nat.add_mod_right]
    exact Nat.eq_zero_of_dvd_of_lt ((Nat.dvd_mod_iff (dvd_refl _)).mpr d) (Nat.mod_lt _ positive)

end Bare

/-- Connected ports transfer along equal graphs. -/
theorem graphPortsConnected_congr {g g' : PlaneInput}
    {p : Fin 2 ↪ Fin g.val.leftVertices ⊕ Fin g.val.rightVertices}
    {p' : Fin 2 ↪ Fin g'.val.leftVertices ⊕ Fin g'.val.rightVertices}
    (hg : g' = g) (hp : HEq p' p) (h : GraphPortsConnected g p) : GraphPortsConnected g' p' := by
  subst hg
  obtain rfl := eq_of_heq hp
  exact h

/-- Boundary degrees transfer along equal graphs. -/
theorem boundaryVertexDegree_congr {g g' : PlaneInput}
    {p : Fin 2 ↪ Fin g.val.leftVertices ⊕ Fin g.val.rightVertices}
    {p' : Fin 2 ↪ Fin g'.val.leftVertices ⊕ Fin g'.val.rightVertices}
    (hg : g' = g) (hp : HEq p' p) (i : Fin 2) :
    TwinPhaseCompletionData.boundaryVertexDegree g'.val (p' i) =
      TwinPhaseCompletionData.boundaryVertexDegree g.val (p i) := by
  subst hg
  obtain rfl := eq_of_heq hp
  rfl

/-- The exposed gauge has finite order. -/
theorem isOfFinOrder_exposedGauge {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P}
    (frame : FramedProductData P R) (pattern : Fin n → Fin frame.leftPeriod × Fin frame.rightPeriod)
    (colour : Fin n → Fin l ⊕ Fin r) : IsOfFinOrder (frame.exposedGauge pattern colour) := by
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨frame.leftPeriod * frame.rightPeriod,
    Nat.mul_pos frame.leftPeriodPositive frame.rightPeriodPositive, ?_⟩
  unfold FramedProductData.exposedGauge
  rw [← Finset.prod_pow]
  apply Finset.prod_eq_one
  intro i _
  rcases colour i with x | y
  · show (frame.leftGauge x ^ (pattern i).1.val) ^ (frame.leftPeriod * frame.rightPeriod) = 1
    rw [← pow_mul, mul_comm, pow_mul, pow_mul, frame.leftGaugeOrder, one_pow, one_pow]
  · show (frame.rightGauge y ^ (pattern i).2.val) ^ (frame.leftPeriod * frame.rightPeriod) = 1
    rw [← pow_mul, mul_comm, Nat.mul_comm frame.leftPeriod, pow_mul, pow_mul, frame.rightGaugeOrder,
      one_pow, one_pow]

/-- Torsion ratios pull back along an injective map of a ring-hom class. -/
theorem hasTorsionRatios_of_ringHomClass {I K L M : Type*} [Field K] [Field L] [FunLike M K L]
    [RingHomClass M K L] (e : M) {f : I → K} (h : SymPlGH.HasTorsionRatios fun i => e (f i)) :
    SymPlGH.HasTorsionRatios f :=
  HasTorsionRatios.of_map (e : K →+* L) h

/-- A nonzero constant factor can be removed. -/
theorem HasTorsionRatios.of_const_mul {I K : Type*} [Field K] {f : I → K} {c : K} (hc : c ≠ 0)
    (h : SymPlGH.HasTorsionRatios fun i => c * f i) : SymPlGH.HasTorsionRatios f := by
  intro i j hi hj
  have := h i j (mul_ne_zero hc hi) (mul_ne_zero hc hj)
  rwa [mul_div_mul_left _ _ hc] at this

/-- A nowhere-zero torsion factor can be removed. -/
theorem HasTorsionRatios.of_mul_torsion {I K : Type*} [Field K] {f u : I → K}
    (hu : ∀ i, IsOfFinOrder (u i)) (live : ∀ i, u i ≠ 0)
    (h : SymPlGH.HasTorsionRatios fun i => u i * f i) : SymPlGH.HasTorsionRatios f := by
  have inv (i : I) : IsOfFinOrder (u i)⁻¹ := by
    obtain ⟨k, hk, pk⟩ := isOfFinOrder_iff_pow_eq_one.mp (hu i)
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨k, hk, by rw [inv_pow, pk, inv_one]⟩
  have := HasTorsionRatios.mul_torsion h (u := fun i => (u i)⁻¹) inv
  intro i j hi hj
  have e (k : I) : (u k)⁻¹ * (u k * f k) = f k := by rw [← mul_assoc, inv_mul_cancel₀ (live k), one_mul]
  have := this i j (by beta_reduce; rw [e]; exact hi) (by beta_reduce; rw [e]; exact hj)
  beta_reduce at this
  rwa [e, e] at this

section Transfer

variable {n : ℕ} {Pin : Presentation n n} {Rin : ResiduePalette Pin} (H : ProductRootResources Pin)
  {frame : FramedProductData (productOneTablePresentation Pin Rin H)
    (productOneTableResiduePalette Pin Rin H)}
  {entryPeriod : ℕ} (C : FramedCyclicPresentation frame entryPeriod)

set_option backward.isDefEq.respectTransparency false in
/-- **Flat neutral tables of a cyclic datum give torsion ratios of the palette's two-port
tables** at connected bare gadgets whose port degrees are divisible by the tag period. -/
theorem hasTorsionRatios_of_neutralTables (I : ResidueBoundaryGadget Rin (fun _ : Fin 2 => false))
    (bare : I.UnmarkedTerminals) (conn : PortsConnected I)
    (deg : ∀ i, C.tagPeriod ∣ TwinPhaseCompletionData.boundaryVertexDegree I.input.graph.val (I.ports i))
    (flat : ∀ f ∈ C.leftNeutralTables, SymPlGH.HasTorsionRatios f) :
    SymPlGH.HasTorsionRatios (fun p : Fin n × Fin n => I.tensor ![Sum.inl p.1, Sum.inl p.2]) := by
  let I1 := I.toProductOneTable H
  obtain ⟨I2, hg, hp, bare2, read2⟩ :=
    frame.exists_framedBoundary_of_original_sameGraph I1 (I.toProductOneTable_unmarked H)
  let I3 : ResidueBoundaryGadget (frame.residuePalette.phaseLoosened entryPeriod)
      (fun _ : Fin 2 => false) :=
    ⟨I2.input, I2.ports, I2.typed, I2.ordered,
      frame.residuePalette.phaseLoosened_lawOffBoundary entryPeriod I2.input _ I2.legal⟩
  let I4 := ResidueBoundaryGadget.edgeScaleEquiv (C.root)⁻¹ (I3.coefficientExtend C.embed.toRingHom)
  obtain ⟨a, b, ga, gb, va, vb⟩ := frame.exists_unitaryNormalized_units entryPeriod C.embed C.root
  have ld := (Nat.gcd_dvd_left frame.leftFramedOrder entryPeriod).trans C.leftDivides
  have rd := (Nat.gcd_dvd_left frame.rightFramedOrder entryPeriod).trans C.rightDivides
  have bare4 : I4.UnmarkedTerminals :=
    (ResidueBoundaryGadget.edgeScaleEquiv_unmarked_iff _ _).mpr
      ((I3.coefficientExtend_unmarked_iff C.embed.toRingHom).mpr bare2)
  let I5 := ofBareLocal C.tag_period_positive ld rd a b ga gb I4
  have conn5 : GraphPortsConnected I5.graph I5.ports :=
    graphPortsConnected_congr (g := I.input.graph) (p := I.ports) hg hp conn
  have deg5 : ∀ i, C.tagPeriod ∣
      TwinPhaseCompletionData.boundaryVertexDegree I4.input.graph.val (I4.ports i) := by
    intro i
    have := boundaryVertexDegree_congr (g := I.input.graph) (p := I.ports) hg hp i
    change C.tagPeriod ∣ TwinPhaseCompletionData.boundaryVertexDegree I2.input.graph.val (I2.ports i)
    rw [this]
    exact deg i
  have mem : (fun p : Fin n × Fin n => (I5.toLocal ld rd).tensor ![Sum.inl p.1, Sum.inl p.2]) ∈
      C.leftNeutralTables :=
    ⟨I5, conn5, fun i v h => ofBareLocal_bare _ _ _ _ _ _ _ I4 i v h,
      ofBareLocal_terminalTag _ _ _ _ _ _ _ I4 deg5, rfl⟩
  have hf := flat _ mem
  have tensor5 : (I5.toLocal ld rd).tensor = I4.tensor :=
    ofBareLocal_tensor _ _ _ _ _ _ _ va vb I4 bare4
  rw [tensor5] at hf
  have read4 (c : Fin 2 → Fin n ⊕ Fin n) : I4.tensor c =
      (C.root)⁻¹ ^ I3.input.graph.val.edges.length *
        C.embed (Mul.mul (α := Pin.field.K) (frame.exposedGauge (frame.boundaryGaugePattern I1) c)
          (I.tensor c)) := by
    have e1 := congrFun (ResidueBoundaryGadget.edgeScaleEquiv_tensor (C.root)⁻¹
      (I3.coefficientExtend C.embed.toRingHom)) c
    rw [e1]
    change _ * (I3.coefficientExtend C.embed.toRingHom).tensor c = _
    rw [ResidueBoundaryGadget.coefficientExtend_tensor]
    change _ * C.embed (I2.tensor c) = _
    rw [read2 c, show I1.tensor c = I.tensor c from congrFun (I.toProductOneTable_tensor H bare) c]
    rfl
  let sc : C.field.K := (C.root)⁻¹ ^ I3.input.graph.val.edges.length
  let g : Fin n × Fin n → Pin.field.K := fun p =>
    frame.exposedGauge (frame.boundaryGaugePattern I1) ![Sum.inl p.1, Sum.inl p.2]
  let T : Fin n × Fin n → Pin.field.K := fun p => I.tensor ![Sum.inl p.1, Sum.inl p.2]
  have eqfun : (fun p : Fin n × Fin n => I4.tensor ![Sum.inl p.1, Sum.inl p.2]) =
      fun p => sc * C.embed (Mul.mul (α := Pin.field.K) (g p) (T p)) :=
    funext fun p => read4 _
  rw [eqfun] at hf
  have live : sc ≠ 0 := pow_ne_zero _ (inv_ne_zero C.rootNonzero)
  have h1 := HasTorsionRatios.of_const_mul live hf
  have h2 : SymPlGH.HasTorsionRatios (fun p : Fin n × Fin n => Mul.mul (α := Pin.field.K) (g p) (T p)) :=
    hasTorsionRatios_of_ringHomClass C.embed h1
  exact HasTorsionRatios.of_mul_torsion (u := g) (fun p => isOfFinOrder_exposedGauge frame _ _)
    (fun p => frame.exposedGauge_ne_zero _ _) h2

end Transfer

end SymPlGH.Decision.Primary
