module

public import SymPlGH.Paper.Section42ExactPaper

/-!
# The span of the powers does not depend on the embedding (Section 42)

The span of the powers `pw(f)` of the values `f` of the connected gadgets of `𝒲` with two distinct left terminals
whose degrees are multiples of `ℓ` is read in `ℂ` through an embedding `e` of the field of the cyclic datum
(`Cert.paperPowerSpan`). It is the same for every embedding (`paperPowerSpan_eq_of_embeddings`). The entries of the
matrix and of the weights of `𝒲` are zero or roots of unity of the tag period `N`, and two embeddings differ on
these roots by one power: `e' u = (e u)^k` for some `k ≥ 1` and every `u` with `u^N = 1`
(`exists_pow_of_roots`). The gadget with every edge taken `k` times and every list of weights repeated `k` times
(`ResidueBoundaryGadget.edgePower`) is again connected, with unweighted terminals whose degrees are multiples of `ℓ`,
and its value read through `e` is the value of the first gadget read through `e'`
(`map_tensor_edgePower`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section42

open SymPlGH.TwoSorted SymPlGH.Algorithm.Pfaffian
open SymPlGH.TwoSorted.TwinPhaseCompletionData (boundaryVertexDegree)
open scoped BigOperators

/-! ### Two embeddings differ on the roots of unity by a power -/

/-- **Two embeddings into `ℂ` differ on the `N`th roots of unity by one power**: there is `k ≥ 1` with
`e' u = (e u)^k` for every `u` with `u^N = 1`. -/
theorem exists_pow_of_roots {K : Type*} [Field K] (e e' : K →+* ℂ) {N : ℕ} (hN : 0 < N) :
    ∃ k : ℕ, 1 ≤ k ∧ ∀ u : K, u ^ N = 1 → e' u = e u ^ k := by
  have : NeZero N := ⟨hN.ne'⟩
  obtain ⟨w, hw⟩ := IsCyclic.exists_generator (α := rootsOfUnity N K)
  set ζ : K := ((w : Kˣ) : K) with hζ
  have hζN : ζ ^ N = 1 := by
    have h := w.2
    rw [mem_rootsOfUnity] at h
    rw [hζ, ← Units.val_pow_eq_pow_val, h, Units.val_one]
  have hfin : IsOfFinOrder ζ := isOfFinOrder_iff_pow_eq_one.mpr ⟨N, hN, hζN⟩
  set d := orderOf ζ with hd
  have hd0 : 0 < d := hfin.orderOf_pos
  have : NeZero d := ⟨hd0.ne'⟩
  have hprim : IsPrimitiveRoot (e ζ) d := (IsPrimitiveRoot.orderOf ζ).map_of_injective e.injective
  have hpow : (e' ζ) ^ d = 1 := by rw [← map_pow, hd, pow_orderOf_eq_one, map_one]
  obtain ⟨i, -, hi⟩ := hprim.eq_pow_of_pow_eq_one hpow
  refine ⟨i + d, by omega, fun u hu => ?_⟩
  obtain ⟨m, hm⟩ := (mem_powers_iff_mem_zpowers.mpr (hw (rootsOfUnity.mkOfPowEq u hu)))
  have hu' : u = ζ ^ m := by
    have h := congrArg (fun x : rootsOfUnity N K => ((x : Kˣ) : K)) hm
    simp only [rootsOfUnity.coe_mkOfPowEq] at h
    rw [← h, hζ]
    simp
  have hed : (e ζ) ^ d = 1 := by rw [← map_pow, hd, pow_orderOf_eq_one, map_one]
  rw [hu', map_pow, map_pow, ← hi, ← pow_mul, ← pow_mul, show m * (i + d) = i * m + d * m by ring, pow_add,
    pow_mul (e ζ) d m, hed, one_pow, mul_one]

end SymPlGH.Paper.Section42

/-! ### The gadget with every edge taken `k` times -/

namespace SymPlGH.TwoSorted

open SymPlGH.Paper.Section42 SymPlGH.Algorithm.Pfaffian
open SymPlGH.TwoSorted.TwinPhaseCompletionData (boundaryVertexDegree)

section EdgePower

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P} {word : Fin n → Bool}

/-- The fielded input with every edge taken `k` times and every list of weights repeated `k` times. -/
def FieldedInput.edgePower (input : FieldedInput P) (k : ℕ) : FieldedInput P where
  graph := input.graph.replicateEdgeOccurrences (fun _ => k)
  leftMarks v := (List.replicate k (input.leftMarks v)).flatten
  rightMarks v := (List.replicate k (input.rightMarks v)).flatten

theorem leftDegree_edgePower (g : GraphCode) (k : ℕ) (v : Fin g.leftVertices) :
    (g.replicateEdgeOccurrences (fun _ => k)).leftDegree v = k * g.leftDegree v := by
  rw [GraphCode.leftDegree_replicateEdgeOccurrences, Finset.sum_const, smul_eq_mul, mul_comm]
  rfl

theorem rightDegree_edgePower (g : GraphCode) (k : ℕ) (v : Fin g.rightVertices) :
    (g.replicateEdgeOccurrences (fun _ => k)).rightDegree v = k * g.rightDegree v := by
  rw [GraphCode.rightDegree_replicateEdgeOccurrences, Finset.sum_const, smul_eq_mul, mul_comm]
  rfl

theorem sum_map_flatten_replicate {α : Type*} (f : α → ℕ) (k : ℕ) (L : List α) :
    ((List.replicate k L).flatten.map f).sum = k * (L.map f).sum := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, List.map_append, List.sum_append, ih]
    ring

theorem lawOffBoundary_edgePower (input : FieldedInput P) (k : ℕ)
    (B : Set (Fin input.graph.val.leftVertices ⊕ Fin input.graph.val.rightVertices))
    (h : R.LawOffBoundary input B) : R.LawOffBoundary (input.edgePower k) B := by
  refine ⟨fun (v : Fin input.graph.val.leftVertices) hv => ?_, fun (v : Fin input.graph.val.rightVertices) hv => ?_⟩
  · show ((List.replicate k (input.leftMarks v)).flatten.map R.left_grade).sum % R.leftOrder =
      (input.graph.val.replicateEdgeOccurrences (fun _ => k)).leftDegree v % R.leftOrder
    rw [sum_map_flatten_replicate, leftDegree_edgePower, Nat.mul_mod, h.1 v hv, ← Nat.mul_mod]
  · show ((List.replicate k (input.rightMarks v)).flatten.map R.right_grade).sum % R.rightOrder =
      (input.graph.val.replicateEdgeOccurrences (fun _ => k)).rightDegree v % R.rightOrder
    rw [sum_map_flatten_replicate, rightDegree_edgePower, Nat.mul_mod, h.2 v hv, ← Nat.mul_mod]

/-- **The gadget with every edge taken `k` times** and every list of weights repeated `k` times, with the same
terminals. -/
def ResidueBoundaryGadget.edgePower (G : ResidueBoundaryGadget R word) (k : ℕ) :
    ResidueBoundaryGadget R word where
  input := G.input.edgePower k
  ports := G.ports
  typed := G.typed
  ordered := PlaneInput.HasOrderedBoundary.replicateEdgeOccurrences G.input.graph G.ordered _
  legal := lawOffBoundary_edgePower G.input k _ G.legal

variable (G : ResidueBoundaryGadget R word)

theorem ResidueBoundaryGadget.boundaryVertexDegree_edgePower (k : ℕ) (i : Fin n) :
    boundaryVertexDegree (G.edgePower k).input.graph.val ((G.edgePower k).ports i) =
      k * boundaryVertexDegree G.input.graph.val (G.ports i) := by
  change boundaryVertexDegree (G.input.graph.val.replicateEdgeOccurrences (fun _ => k)) (G.ports i) = _
  rcases G.ports i with v | v
  · exact leftDegree_edgePower _ k v
  · exact rightDegree_edgePower _ k v

theorem ResidueBoundaryGadget.unmarkedTerminals_edgePower (k : ℕ) (hG : G.UnmarkedTerminals) : (G.edgePower k).UnmarkedTerminals := by
  refine ⟨fun v hv => ?_, fun v hv => ?_⟩
  · show (List.replicate k (G.input.leftMarks v)).flatten = []
    rw [hG.1 v hv]
    simp
  · show (List.replicate k (G.input.rightMarks v)).flatten = []
    rw [hG.2 v hv]
    simp

theorem ResidueBoundaryGadget.graphConnected_edgePower {k : ℕ} (hk : 1 ≤ k) (hG : G.GraphConnected) : (G.edgePower k).GraphConnected := by
  intro v w
  let g := G.input.graph.val
  have m := eqvGen_map
    (s' := ((G.edgePower k).input.graph.val.toGraph (Classical.choose (G.edgePower k).input.graph.property)).src)
    (t' := ((G.edgePower k).input.graph.val.toGraph (Classical.choose (G.edgePower k).input.graph.property)).dst)
    (fun x => x) (fun e => g.replicatedEdgeEquiv (fun _ => k) ⟨e, ⟨0, hk⟩⟩)
    (fun e => by
      have he := g.get_replicatedEdgeEquiv (fun _ => k) ⟨e, ⟨0, hk⟩⟩
      simp only [GraphCode.toGraph]
      congr 1
      exact Fin.ext (congrArg Prod.fst he))
    (fun e => by
      have he := g.get_replicatedEdgeEquiv (fun _ => k) ⟨e, ⟨0, hk⟩⟩
      simp only [GraphCode.toGraph]
      congr 1
      exact Fin.ext (congrArg Prod.snd he)) (hG v w)
  exact m

theorem map_pinIndicator {K L X : Type*} [Field K] [Field L] [DecidableEq X] (φ : K →+* L) (p : Option X) (x : X) :
    φ (pinIndicator p x) = pinIndicator p x := by
  cases p with
  | none => simp [pinIndicator]
  | some a => by_cases h : x = a <;> simp [pinIndicator, h]

theorem gradedProductTable_replicate {α K : Type*} [Field K] (fields : List (α → K)) (k : ℕ)
    (word : List (Fin fields.length)) (x : α) :
    gradedProductTable fields (List.replicate k word).flatten x = gradedProductTable fields word x ^ k := by
  induction k with
  | zero => simp [gradedProductTable]
  | succ k ih =>
    have h : gradedProductTable fields ((List.replicate (k + 1) word).flatten) =
        gradedProductTable fields word * gradedProductTable fields (List.replicate k word).flatten := by
      simp [gradedProductTable, List.replicate_succ, List.flatten_cons, List.map_append, List.prod_append]
    rw [h, Pi.mul_apply, ih, pow_succ, mul_comm]

/-- **The value of the gadget with every edge taken `k` times**: if `φ' u = (φ u)^k` on the entries of the matrix and
of the weights, then the value of `G` read through `φ'` is the value of the gadget with every edge taken `k` times read
through `φ`. -/
theorem ResidueBoundaryGadget.map_tensor_edgePower (k : ℕ) (φ φ' : P.field.K →+* ℂ)
    (hb : ∀ a y, φ' (P.block a y) = φ (P.block a y) ^ k)
    (hl : ∀ m x, φ' (P.leftFields.get m x) = φ (P.leftFields.get m x) ^ k)
    (hr : ∀ m y, φ' (P.rightFields.get m y) = φ (P.rightFields.get m y) ^ k)
    (colour : Fin n → Fin l ⊕ Fin r) :
    φ' (G.tensor colour) = φ ((G.edgePower k).tensor colour) := by
  rw [G.tensor_eq_weightedRead, (G.edgePower k).tensor_eq_weightedRead]
  unfold ResidueBoundaryGadget.weightedRead
  by_cases typed : ∀ i, shoreSide (colour i) = word i
  · rw [ite_eq_left typed, ite_eq_left typed, SymPlGH.Decision.ReplicaDatum.map_weightedBaseValue,
      SymPlGH.Decision.ReplicaDatum.map_weightedBaseValue]
    have hlw : ∀ (marks : List (Fin P.leftFields.length)) x,
        φ' (gradedProductTable P.leftFields marks x) = φ (gradedProductTable P.leftFields marks x) ^ k := by
      intro marks x
      induction marks with
      | nil => simp [gradedProductTable]
      | cons m ms ih =>
        simp only [gradedProductTable, List.map_cons, List.prod_cons, Pi.mul_apply, map_mul, mul_pow] at ih ⊢
        rw [ih, hl m x]
    have hrw : ∀ (marks : List (Fin P.rightFields.length)) y,
        φ' (gradedProductTable P.rightFields marks y) = φ (gradedProductTable P.rightFields marks y) ^ k := by
      intro marks y
      induction marks with
      | nil => simp [gradedProductTable]
      | cons m ms ih =>
        simp only [gradedProductTable, List.map_cons, List.prod_cons, Pi.mul_apply, map_mul, mul_pow] at ih ⊢
        rw [ih, hr m y]
    rw [CyclicBoundaryGadget.weightedBaseValue_uniformEdges, CyclicBoundaryGadget.weightedBaseValue_uniformEdges]
    refine Eq.trans ?_ (weightedEdgeTableValue_replicateEdgeOccurrences G.input.graph (fun _ => k)
      (fun a b => φ (P.block a b)) _ _).symm
    unfold weightedEdgeTableValue
    refine Finset.sum_congr rfl fun la _ => Finset.sum_congr rfl fun ra _ => ?_
    congr 1
    · congr 1
      · exact Finset.prod_congr rfl fun e _ => hb _ _
      · refine Finset.prod_congr rfl fun v _ => ?_
        show φ' (gradedProductTable P.leftFields (G.input.leftMarks v) (la v) * _) =
          φ (gradedProductTable P.leftFields ((List.replicate k (G.input.leftMarks v)).flatten) (la v) * _)
        rw [map_mul, map_mul, hlw, gradedProductTable_replicate, map_pow, map_pinIndicator, map_pinIndicator]
        rfl
    · refine Finset.prod_congr rfl fun v _ => ?_
      show φ' (gradedProductTable P.rightFields (G.input.rightMarks v) (ra v) * _) =
        φ (gradedProductTable P.rightFields ((List.replicate k (G.input.rightMarks v)).flatten) (ra v) * _)
      rw [map_mul, map_mul, hrw, gradedProductTable_replicate, map_pow, map_pinIndicator, map_pinIndicator]
      rfl
  · rw [ite_eq_right typed, ite_eq_right typed, map_zero, map_zero]

end EdgePower

end SymPlGH.TwoSorted

namespace SymPlGH.Paper.Section42

open SymPlGH.TwoSorted

/-! ### The span of the powers at two embeddings -/

section Spans

variable {q entryPeriod : ℕ} {Pr : Presentation q q} {Rp : ResiduePalette Pr} {Dp : FramedProductData Pr Rp}

theorem paperPowerSpan_le_of_embeddings (Cy : FramedCyclicPresentation Dp entryPeriod) (e e' : Cy.field.K →+* ℂ)
    (per : ℕ) : SymPlGH.Decision.Even.Cert.paperPowerSpan Cy e' per ≤
      SymPlGH.Decision.Even.Cert.paperPowerSpan Cy e per := by
  obtain ⟨k, hk, hpow⟩ := exists_pow_of_roots (e.comp Cy.embed.toRingHom) (e'.comp Cy.embed.toRingHom)
    Cy.tag_period_positive
  have hroot : ∀ u : Dp.presentation.field.K, u ^ entryPeriod = 1 → u ^ Cy.tagPeriod = 1 := by
    intro u hu
    obtain ⟨c, hc⟩ := Cy.entryDivides
    rw [hc, pow_mul, hu, one_pow]
  have hzero : ∀ u : Dp.presentation.field.K, (u = 0 ∨ u ^ Cy.tagPeriod = 1) →
      (e'.comp Cy.embed.toRingHom) u = (e.comp Cy.embed.toRingHom) u ^ k := by
    rintro u (h0 | h1)
    · rw [h0, map_zero, map_zero, zero_pow (by omega : k ≠ 0)]
    · exact hpow u h1
  refine Submodule.span_le.2 ?_
  rintro T ⟨f, ⟨G, hc, hu, hdeg, rfl⟩, g, κ, hκ, hg, hT⟩
  refine Submodule.subset_span ⟨fun p => (G.edgePower k).tensor ![.inl p.1, .inl p.2],
    ⟨G.edgePower k, G.graphConnected_edgePower hk hc, G.unmarkedTerminals_edgePower k hu,
      fun i => by rw [G.boundaryVertexDegree_edgePower k i]; exact (hdeg i).mul_left k, rfl⟩,
    g, κ, hκ, fun z => ?_, hT⟩
  rw [← hg z]
  symm
  exact G.map_tensor_edgePower k (e.comp Cy.embed.toRingHom) (e'.comp Cy.embed.toRingHom)
    (fun a y => hpow _ (hroot _ (Cy.entryPeriodic a y))) (fun m x => hzero _ (Cy.leftRoots m x))
    (fun m y => hzero _ (Cy.rightRoots m y)) _

/-- **The span of the powers does not depend on the embedding** of the field of the cyclic datum into `ℂ`. -/
theorem paperPowerSpan_eq_of_embeddings (Cy : FramedCyclicPresentation Dp entryPeriod) (e e' : Cy.field.K →+* ℂ)
    (per : ℕ) : SymPlGH.Decision.Even.Cert.paperPowerSpan Cy e per =
      SymPlGH.Decision.Even.Cert.paperPowerSpan Cy e' per :=
  le_antisymm (paperPowerSpan_le_of_embeddings Cy e' e per) (paperPowerSpan_le_of_embeddings Cy e e' per)

end Spans

end SymPlGH.Paper.Section42
