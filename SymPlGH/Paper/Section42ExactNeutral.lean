module

public import SymPlGH.Paper.Section42ExactConnected
public import SymPlGH.Decision.Primary.CyclicTransfer
public import SymPlGH.Decision.ReplicaDatum.MixedCyclic

/-!
# The neutral tables of a cyclic datum are the values of the connected gadgets of `𝒲` (Sections 42.2, 44)

Theorems 42.2 and 44.2 speak of the values `f` of the connected gadgets of `𝒲` with two distinct left terminals
whose degrees are multiples of the period `ℓ`. For a cyclic datum `C` of a framed datum `D`, whose weights are read
modulo the orders of `D` and whose tags are read modulo the tag period `h`, a multiple of `ℓ` (in the even case
`ℓ = 2^t`, `h = 2^(t+1)`), these are:

* `paperTwoPortTables D ℓ`: the values, at two left colours, of the connected gadgets of the residue palette of `D`
  with two left terminals that carry no weight and whose degrees are multiples of `ℓ` (the terminals of a gadget are
  distinct vertices).

The neutral tables `C.leftNeutralTables` are the values of the connected gadgets of the normalized cyclic palette of
`C`, with tags, whose terminals carry no weight and have degrees divisible by `h`. The two families span the same
space, each member of one being a multiple of a member of the other:

* `exists_neutral_line`: the value of every gadget of `D` with two left terminals of neutral currents (connected or
  not, weights allowed at the terminals), read in the field of `C`, is a multiple of a neutral table: the gadget is
  made connected, with terminals of degree `h` and without weights (`exists_connected`), and its vertices with an
  empty list carry the unit weight with the balancing tag.
* `exists_paper_line`: every neutral table is a nonzero multiple of the reading of a member of
  `paperTwoPortTables D ℓ`: the tags are forgotten and the normalization is undone.
* `leftNeutralTables_span_eq_paper`: the two spans are equal.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section42

open SymPlGH SymPlGH.TwoSorted SymPlGH.TwoSorted.ResidueBoundaryGadget SymPlGH.Algorithm.Pfaffian
open SymPlGH.Decision.Primary SymPlGH.Decision.Even
open SymPlGH.TwoSorted.TwinPhaseCompletionData (boundaryVertexDegree)
open scoped BigOperators ComplexConjugate

variable {q entryPeriod : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R}

variable (D) in
/-- **The values of the connected gadgets of `𝒲` with two distinct left terminals whose degrees are multiples of
`ℓ`**, at two left colours: gadgets of the residue palette of `D`, terminals without weights. -/
def paperTwoPortTables (per : ℕ) : Set (Fin q × Fin q → D.presentation.field.K) :=
  {f | ∃ G : ResidueBoundaryGadget D.residuePalette (fun _ : Fin 2 => false), G.GraphConnected ∧
    G.UnmarkedTerminals ∧ (∀ i, per ∣ boundaryVertexDegree G.input.graph.val (G.ports i)) ∧
    f = fun p => G.tensor ![.inl p.1, .inl p.2]}

/-! ### The rows of the block are orthogonal -/

theorem pow_pred_eq_conj {z : ℂ} {h : ℕ} (hh : 0 < h) (hz : z ^ h = 1) : z ^ (h - 1) = conj z := by
  have hn : ‖z‖ = 1 := by
    have := congrArg norm hz
    rw [norm_pow, norm_one] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) hh.ne').mp this
  have z0 : z ≠ 0 := fun h0 => by rw [h0, norm_zero] at hn; exact zero_ne_one hn
  have hinv : z ^ (h - 1) = z⁻¹ := by
    exact eq_inv_of_mul_eq_one_left (by rw [pow_sub_one_mul hh.ne', hz])
  rw [hinv, Complex.inv_def, Complex.normSq_eq_norm_sq, hn]
  simp

/-- **The rows of the block are orthogonal**, in the form `∑_y C(a,y) C(b,y)^{h-1} = n [a = b]`. -/
theorem block_rows (C : FramedCyclicPresentation D entryPeriod) (a b : Fin q) :
    ∑ y, D.presentation.block a y * D.presentation.block b y ^ (C.tagPeriod - 1) =
      if a = b then (q : D.presentation.field.K) else 0 := by
  have hq : 0 < q := a.pos
  have hh : 0 < C.tagPeriod := C.tag_period_positive
  set ι := D.presentation.field.complexEmbedding
  apply ι.injective
  set s : ℂ := ((Real.sqrt q : ℝ) : ℂ)
  have hU : (Matrix.of fun x y => s⁻¹ * ι (D.gaugedBlock x y)) *
      star (Matrix.of fun x y => s⁻¹ * ι (D.gaugedBlock x y)) = 1 :=
    Unitary.mul_star_self_of_mem C.unitary_read
  have e := congrFun (congrFun hU a) b
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.of_apply, Matrix.one_apply] at e
  have hs : s ≠ 0 := by
    rw [Complex.ofReal_ne_zero]; exact (Real.sqrt_pos.mpr (by exact_mod_cast hq)).ne'
  have hsq : s * s = q := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]; simp
  have key : ∀ y, ι (D.presentation.block a y) * conj (ι (D.presentation.block b y)) =
      s * s * (s⁻¹ * ι (D.gaugedBlock a y) * star (s⁻¹ * ι (D.gaugedBlock b y))) := by
    intro y
    rw [Complex.star_def, map_mul, map_inv₀, Complex.conj_ofReal]
    calc ι (D.presentation.block a y) * conj (ι (D.presentation.block b y)) =
        (s * s⁻¹) * (s * s⁻¹) * (ι (D.gaugedBlock a y) * conj (ι (D.gaugedBlock b y))) := by
          rw [mul_inv_cancel₀ hs, one_mul, one_mul]; rfl
      _ = _ := by ring
  have e' : ∑ y, ι (D.presentation.block a y) * conj (ι (D.presentation.block b y)) =
      if a = b then (q : ℂ) else 0 := by
    rw [Finset.sum_congr rfl fun y _ => key y, ← Finset.mul_sum, e, hsq]
    split_ifs <;> simp
  rw [map_sum]
  simp only [map_mul, map_pow]
  rw [Finset.sum_congr rfl fun y _ => by
    rw [pow_pred_eq_conj hh (by rw [← map_pow, C.rootsAt.block, map_one])], e']
  split_ifs <;> simp

/-! ### From a gadget of `D` to a neutral table -/

/-- The two terminals of a connected gadget are joined, and every vertex reaches a terminal. -/
theorem graphPortsConnected_of_graphConnected {l r : ℕ} {P' : Presentation l r} {R' : ResiduePalette P'}
    {word : Fin 2 → Bool} {G : ResidueBoundaryGadget R' word} (h : G.GraphConnected) :
    GraphPortsConnected G.input.graph G.ports :=
  ⟨fun v => ⟨G.ports 0, ⟨0, rfl⟩, h v _⟩, h _ _⟩

/-- **Every gadget value of `D` with two left terminals of neutral currents is, read in the field of `C`, a multiple
of a neutral table.** -/
theorem exists_neutral_line (C : FramedCyclicPresentation D entryPeriod)
    (G : ResidueBoundaryGadget D.residuePalette (fun _ : Fin 2 => false))
    (hcur : ∀ i, (G.portCurrent i).1 = 0) :
    ∃ g ∈ C.leftNeutralTables, ∃ κ : C.field.K,
      ∀ p, C.embed (G.tensor ![.inl p.1, .inl p.2]) = κ * (show C.field.K from g p) := by
  obtain ⟨G', conn, bare, deg', val⟩ := exists_connected D.residuePalette C.tagPeriod C.two_le C.leftDivides
    C.rightDivides C.rootsAt.block (block_rows C) G hcur
  let I3 : ResidueBoundaryGadget (D.residuePalette.phaseLoosened entryPeriod) (fun _ : Fin 2 => false) :=
    ⟨G'.input, G'.ports, G'.typed, G'.ordered,
      D.residuePalette.phaseLoosened_lawOffBoundary entryPeriod G'.input _ G'.legal⟩
  let I4 := ResidueBoundaryGadget.edgeScaleEquiv (C.root)⁻¹ (I3.coefficientExtend C.embed.toRingHom)
  obtain ⟨a, b, ga, gb, va, vb⟩ := D.exists_unitaryNormalized_units entryPeriod C.embed C.root
  have ld := (Nat.gcd_dvd_left D.leftFramedOrder entryPeriod).trans C.leftDivides
  have rd := (Nat.gcd_dvd_left D.rightFramedOrder entryPeriod).trans C.rightDivides
  have bare4 : I4.UnmarkedTerminals :=
    (ResidueBoundaryGadget.edgeScaleEquiv_unmarked_iff _ _).mpr
      ((I3.coefficientExtend_unmarked_iff C.embed.toRingHom).mpr bare)
  let I5 := ofBareLocal C.tag_period_positive ld rd a b ga gb I4
  have conn5 : CyclicBoundaryGadget.Connected _ _ I5 := graphPortsConnected_of_graphConnected conn
  have deg5 : ∀ i, C.tagPeriod ∣
      TwinPhaseCompletionData.boundaryVertexDegree I4.input.graph.val (I4.ports i) := fun i => by
    change C.tagPeriod ∣ boundaryVertexDegree G'.input.graph.val (G'.ports i)
    rw [deg' i]
  have mem : (fun p : Fin q × Fin q => (I5.toLocal ld rd).tensor ![Sum.inl p.1, Sum.inl p.2]) ∈
      C.leftNeutralTables :=
    ⟨I5, conn5, fun i v h => ofBareLocal_bare _ _ _ _ _ _ _ I4 i v h,
      ofBareLocal_terminalTag _ _ _ _ _ _ _ I4 deg5, rfl⟩
  have tensor5 : (I5.toLocal ld rd).tensor = I4.tensor := ofBareLocal_tensor _ _ _ _ _ _ _ va vb I4 bare4
  have read4 (c : Fin 2 → Fin q ⊕ Fin q) : I4.tensor c =
      (C.root)⁻¹ ^ G'.input.graph.val.edges.length * C.embed (G'.tensor c) := by
    have e1 := congrFun (ResidueBoundaryGadget.edgeScaleEquiv_tensor (C.root)⁻¹
      (I3.coefficientExtend C.embed.toRingHom)) c
    rw [e1]
    change _ * (I3.coefficientExtend C.embed.toRingHom).tensor c = _
    rw [ResidueBoundaryGadget.coefficientExtend_tensor]
    rfl
  refine ⟨_, mem, C.embed G.freeScalar * ((q : C.field.K) ^ 5)⁻¹ * C.root ^ G'.input.graph.val.edges.length,
    fun p => ?_⟩
  have hq : (q : C.field.K) ≠ 0 := by
    intro h0
    have := congrArg C.field.complexEmbedding h0
    rw [map_natCast, map_zero, Nat.cast_eq_zero] at this
    exact (Nat.pos_iff_ne_zero.mp p.1.pos) this
  have hq' : (q : D.presentation.field.K) ≠ 0 := by
    intro h0
    apply hq
    rw [← map_natCast C.embed, h0, map_zero]
  have hv := val ![.inl p.1, .inl p.2]
  have hf : G.tensor ![.inl p.1, .inl p.2] =
      G.freeScalar * G'.tensor ![.inl p.1, .inl p.2] * ((q : D.presentation.field.K) ^ 5)⁻¹ := by
    rw [← hv]
    field_simp
  rw [tensor5, read4, hf, map_mul, map_mul, map_inv₀, map_pow, map_natCast]
  have hr : C.root ≠ 0 := C.rootNonzero
  have h1 : (q : C.field.K) ^ 5 * ((q : C.field.K)⁻¹) ^ 5 = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hq, one_pow]
  have h2 : C.root ^ G'.input.graph.val.edges.length * (C.root⁻¹) ^ G'.input.graph.val.edges.length = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hr, one_pow]
  linear_combination (-(C.embed G.freeScalar * C.embed (G'.tensor ![.inl p.1, .inl p.2]) *
    ((q : C.field.K) ^ 5)⁻¹)) * h2

/-! ### From a neutral table to a gadget of `D` -/

/-- A sum of residues has the residue of the sum. -/
theorem sum_map_mod_mod (o : ℕ) (xs : List ℕ) : (xs.map (· % o)).sum % o = xs.sum % o := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [Nat.add_mod, ih, ← Nat.add_mod, Nat.mod_add_mod]

/-- Restrict the coefficients of a gadget of an extended palette. -/
def coefficientRestrict {l r n : ℕ} {P' : Presentation l r} {S : ResiduePalette P'}
    {F : PlanarCounting.Statement.ExactFieldPresentation} (embed : P'.field.K →+* F.K) {word : Fin n → Bool}
    (H : ResidueBoundaryGadget (S.coefficientExtend embed) word) : ResidueBoundaryGadget S word where
  input := (FieldedInput.coefficientEquiv embed).symm H.input
  ports := H.ports
  typed := H.typed
  ordered := H.ordered
  legal := by
    let labels := FieldedInput.coefficientEquiv embed
    let S' := S.coefficientExtend embed
    apply (S.lawOffBoundary_coefficientEquiv embed (labels.symm H.input) _).mp
    constructor
    · intro v off
      have rows : (labels (labels.symm H.input)).leftMarks v = H.input.leftMarks v := by
        simp [labels, FieldedInput.coefficientEquiv, List.map_map, Function.comp_def]
      change (((labels (labels.symm H.input)).leftMarks v).map S'.left_grade).sum % S'.leftOrder =
        H.input.graph.val.leftDegree v % S'.leftOrder
      rw [rows]
      exact H.legal.1 v off
    · intro v off
      have rows : (labels (labels.symm H.input)).rightMarks v = H.input.rightMarks v := by
        simp [labels, FieldedInput.coefficientEquiv, List.map_map, Function.comp_def]
      change (((labels (labels.symm H.input)).rightMarks v).map S'.right_grade).sum % S'.rightOrder =
        H.input.graph.val.rightDegree v % S'.rightOrder
      rw [rows]
      exact H.legal.2 v off

theorem coefficientExtend_restrict {l r n : ℕ} {P' : Presentation l r} {S : ResiduePalette P'}
    {F : PlanarCounting.Statement.ExactFieldPresentation} (embed : P'.field.K →+* F.K) {word : Fin n → Bool}
    (H : ResidueBoundaryGadget (S.coefficientExtend embed) word) :
    (coefficientRestrict embed H).coefficientExtend embed = H := by
  rcases H with ⟨⟨graph, left, right⟩, ports, typed, ordered, legal⟩
  simp [coefficientExtend, coefficientRestrict, FieldedInput.coefficientEquiv, List.map_map, Function.comp_def]

/-- A gadget of the loosened palette is a gadget of `D` when the orders of `D` divide the entry period. -/
def unloosen (hLe : D.leftFramedOrder ∣ entryPeriod) (hRe : D.rightFramedOrder ∣ entryPeriod) {n : ℕ}
    {word : Fin n → Bool} (H : ResidueBoundaryGadget (D.residuePalette.phaseLoosened entryPeriod) word) :
    ResidueBoundaryGadget D.residuePalette word where
  input := H.input
  ports := H.ports
  typed := H.typed
  ordered := H.ordered
  legal := by
    have gl : D.residuePalette.leftOrder.gcd entryPeriod = D.residuePalette.leftOrder := Nat.gcd_eq_left hLe
    have gr : D.residuePalette.rightOrder.gcd entryPeriod = D.residuePalette.rightOrder := Nat.gcd_eq_left hRe
    constructor
    · intro v off
      have h := H.legal.1 v off
      change ((H.input.leftMarks v).map fun m => D.residuePalette.left_grade m %
        D.residuePalette.leftOrder.gcd entryPeriod).sum % D.residuePalette.leftOrder.gcd entryPeriod =
          H.input.graph.val.leftDegree v % D.residuePalette.leftOrder.gcd entryPeriod at h
      rw [gl] at h
      rw [← h, ← sum_map_mod_mod, List.map_map]
      rfl
    · intro v off
      have h := H.legal.2 v off
      change ((H.input.rightMarks v).map fun m => D.residuePalette.right_grade m %
        D.residuePalette.rightOrder.gcd entryPeriod).sum % D.residuePalette.rightOrder.gcd entryPeriod =
          H.input.graph.val.rightDegree v % D.residuePalette.rightOrder.gcd entryPeriod at h
      rw [gr] at h
      rw [← h, ← sum_map_mod_mod, List.map_map]
      rfl

/-- **Every neutral table is a nonzero multiple of the reading of a value of a connected gadget of `𝒲` with two
distinct left terminals whose degrees are multiples of `ℓ`**, `ℓ` dividing the tag period. -/
theorem exists_paper_line (C : FramedCyclicPresentation D entryPeriod) (per : ℕ) (hper : per ∣ C.tagPeriod)
    (hLe : D.leftFramedOrder ∣ entryPeriod) (hRe : D.rightFramedOrder ∣ entryPeriod)
    (g : Fin q × Fin q → C.field.K) (hg : g ∈ C.leftNeutralTables) :
    ∃ f ∈ paperTwoPortTables D per, ∃ κ : C.field.K, κ ≠ 0 ∧ ∀ p, g p = κ * C.embed (f p) := by
  obtain ⟨G, conn, bare, tag, rfl⟩ := hg
  have ld := (Nat.gcd_dvd_left D.leftFramedOrder entryPeriod).trans C.leftDivides
  have rd := (Nat.gcd_dvd_left D.rightFramedOrder entryPeriod).trans C.rightDivides
  let H : ResidueBoundaryGadget (((D.residuePalette.phaseLoosened entryPeriod).coefficientExtend
      C.embed.toRingHom).edgeScaled (C.root)⁻¹) (fun _ : Fin 2 => false) := G.toLocal ld rd
  let H2 := (ResidueBoundaryGadget.edgeScaleEquiv
    (R := (D.residuePalette.phaseLoosened entryPeriod).coefficientExtend C.embed.toRingHom) (C.root)⁻¹).symm H
  let H3 := coefficientRestrict C.embed.toRingHom H2
  let H4 := unloosen hLe hRe H3
  have e2 : ResidueBoundaryGadget.edgeScaleEquiv
      (R := (D.residuePalette.phaseLoosened entryPeriod).coefficientExtend C.embed.toRingHom) (C.root)⁻¹ H2 = H :=
    Equiv.apply_symm_apply _ _
  have read (c : Fin 2 → Fin q ⊕ Fin q) :
      H.tensor c = (C.root)⁻¹ ^ G.graph.val.edges.length * C.embed (H4.tensor c) := by
    rw [← e2]
    have e1 := congrFun (ResidueBoundaryGadget.edgeScaleEquiv_tensor (C.root)⁻¹ H2) c
    rw [e1]
    change _ * H2.tensor c = _
    rw [← coefficientExtend_restrict C.embed.toRingHom H2, coefficientExtend_tensor]
    rfl
  refine ⟨fun p => H4.tensor ![.inl p.1, .inl p.2], ⟨H4, ?_, ?_, ?_, rfl⟩, (C.root)⁻¹ ^ G.graph.val.edges.length,
    pow_ne_zero _ (inv_ne_zero C.rootNonzero), fun p => read _⟩
  · intro v w
    have reach : ∀ u, Relation.EqvGen (EndpointStep (G.graph.val.toGraph (Classical.choose G.graph.property)).src
        (G.graph.val.toGraph (Classical.choose G.graph.property)).dst) u (G.ports 0) := by
      intro u
      obtain ⟨t, ⟨i, rfl⟩, path⟩ := conn.1 u
      fin_cases i
      · exact path
      · exact path.trans _ _ _ (.symm _ _ conn.2)
    exact (reach v).trans _ _ _ (.symm _ _ (reach w))
  · constructor
    · rintro v ⟨i, hi⟩
      change ((G.left v).map Prod.fst).map _ = []
      rw [bare i v hi]
      rfl
    · rintro v ⟨i, hi⟩
      have := G.typed i
      have hi' : G.ports i = Sum.inr v := hi
      rw [hi'] at this
      cases this
  · intro i
    have ht := congrArg Fin.val (congrFun tag i)
    unfold CyclicBoundaryGadget.terminalTag at ht
    change per ∣ boundaryVertexDegree G.graph.val (G.ports i)
    refine hper.trans ?_
    have hpos := C.tag_period_positive
    rcases hp : G.ports i with v | v
    · simp only [hp, Sum.elim_inl, bare i v hp, List.map_nil, List.sum_nil, Nat.zero_mod, Nat.sub_zero,
        Nat.add_mod_right] at ht
      exact Nat.dvd_of_mod_eq_zero ht
    · have := G.typed i
      rw [hp] at this
      cases this

/-! ### The two spans -/

/-- **The neutral tables span the readings of the values of the connected gadgets of `𝒲` with two distinct left
terminals whose degrees are multiples of `ℓ`**, for `ℓ` a multiple of the orders of `D` dividing the tag period, the
orders of `D` dividing the entry period. -/
theorem leftNeutralTables_span_eq_paper (C : FramedCyclicPresentation D entryPeriod) (per : ℕ)
    (hl : D.leftFramedOrder ∣ per) (hper : per ∣ C.tagPeriod)
    (hLe : D.leftFramedOrder ∣ entryPeriod) (hRe : D.rightFramedOrder ∣ entryPeriod) :
    Submodule.span C.field.K ((fun f p => C.embed (f p)) '' paperTwoPortTables D per) =
      Submodule.span C.field.K {g : Fin q × Fin q → C.field.K | g ∈ C.leftNeutralTables} := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨f, ⟨G, -, bare, deg, rfl⟩, rfl⟩
    obtain ⟨g, hg, κ, h⟩ := exists_neutral_line C G
      (fun i => portCurrent_fst_eq_zero G bare i (hl.trans (deg i)))
    let g' : Fin q × Fin q → C.field.K := g
    have hg' : g' ∈ {g : Fin q × Fin q → C.field.K | g ∈ C.leftNeutralTables} := hg
    have : (fun p => C.embed (G.tensor ![.inl p.1, .inl p.2])) = κ • g' := funext fun p => h p
    rw [SetLike.mem_coe]
    beta_reduce
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span hg')
  · rw [Submodule.span_le]
    intro g hg
    obtain ⟨f, hf, κ, -, h⟩ := exists_paper_line C per hper hLe hRe g hg
    have : g = κ • (fun p => C.embed (f p)) := funext fun p => h p
    rw [SetLike.mem_coe, this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨f, hf, rfl⟩)

end SymPlGH.Paper.Section42
