module

public import SymPlGH.Paper.ComponentTestSeveral
public import SymPlGH.Hardness.Ordinary.CableLiftProof
public import SymPlGH.FiniteType.ClosedComponents

@[expose] public section

attribute [local simp] Function.swap

/-!
# The modulus does not depend on the bits: networks with balanced vertices

Lemma 37.3(a) of the paper for a function of two cables that is supported on triples and realised
by a network every vertex of which meets as many ends of edges `H` as of edges `H̄`; the statement
for networks whose vertices are even or carry moments is
`SymPlGH.Paper.ModulusPrinted.modulus_const_printed` (`Section37ModulusPrintedFinal`).

A *cable* `(ρ, j)` (Section 37.2) is a position `ρ = (g, p, s)` with an outer label `j`; it lies over
the triple `(g, p, j)` (`CableArg`, `CableArg.triple`; the library type `Cable C` is the type of the
triples). A function of two cables is *supported on triples* if it vanishes unless its two
arguments lie over one triple (`SupportedOnTriples`). A *balanced network* realising it
(`TwoCableNetwork`) is a drawn plane graph with four marked vertices `a₁, a'₁, a₂, a'₂` on its outer
face, in this cyclic order, whose edges carry the Hadamard factor `H`, its conjugate `H̄` or
insertable named matrices on indices, every vertex meeting as many ends of edges `H` as of edges
`H̄`, and whose value at indices `a_i` of the positions `ρ_i` and indices `a'_i` of the outer parts
`j_i` is a fixed positive rational number times the function.

* Drawn gadgets: relabelling (`relabelGadget`), deletion of closed components (`liveGadget`), a loop
  and pairs `H`, `H̄` between consecutive marked vertices (`pairUp`).
* `modulus_const`: if the problem is not `#P`-hard and `N` is an extremal pump with the coordinates
  of Theorem 35.1, a function of two cables that is supported on triples and realised by a balanced
  network, equal on the cables over a triple `(g, p, j)` to `u(s) u(s')` for a vector `u` on `F₂^e`
  with nonnegative real entries, has `u` constant.
-/

noncomputable section

namespace SymPlGH.Paper.ModulusPrinted

open SymPlGH.Hardness.Ordinary SymPlGH.Hardness.Ordinary.Moments
open SymPlGH.Hardness.Sorted SymPlGH.Hardness.Sorted.Cycles
open SymPlGH.Paper.ComponentTestSeveral SymPlGH.FiniteType
open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Drawn SymPlGH.Cable SymPlGH.HolantNetwork
open PlanarHom.Fisher (pathSource pathTarget)
open scoped ComplexConjugate

/-! ### Relabelling and deleting closed components of a drawn gadget -/

section Gadgets

variable {b b' n : ℕ}

/-- A drawn gadget with its labels renamed. -/
abbrev relabelGadget (g : Gadget b n) (ι : Fin b → Fin b') : Gadget b' n :=
  ⟨g.V, g.E, g.graph, g.drawing, fun e => ι (g.kind e)⟩

open scoped Classical in
/-- A drawn gadget with its closed components deleted. -/
abbrev liveGadget (g : Gadget b n) : Gadget b n :=
  ⟨LiveVertex g.graph, LiveEdge g.graph, liveGraph g.graph, SymPlGH.FiniteType.OrderedBoundaryDrawing.live g.graph g.drawing, fun e => g.kind e.1⟩

theorem relabel_value {C K K' : Type} [Fintype C] [Field K] [Field K'] (g : Gadget b n)
    (ι : Fin b → Fin b') (M : Fin b' → Matrix C C K) (φ : K →+* K') (N : Fin b → Matrix C C K')
    (h : ∀ k x y, φ (M (ι k) x y) = N k x y) (x : Fin n → C) :
    φ ((relabelGadget g ι).value M x) = g.value N x := by
  simp only [Gadget.value, relabelGadget, SymPlGH.boundaryGraphValue, map_sum, map_prod,
    Finset.prod_const_one, one_mul, h]

theorem liveGadget_value {C K : Type} [Fintype C] [Field K] (g : Gadget b n)
    (M : Fin b → Matrix C C K) :
    ∃ s : K, ∀ x : Fin n → C, g.value M x = s * (liveGadget g).value M x :=
  boundaryGraphValue_live g.graph (fun e => M (g.kind e))

theorem relabel_tallied (g : Gadget b n) (ι : Fin b → Fin b') (charge : Fin b → ℤ)
    (charge' : Fin b' → ℤ) (hc : ∀ k, charge' (ι k) = charge k) {t : Fin n → ℤ}
    (h : Tallied g charge t) : Tallied (relabelGadget g ι) charge' t := by
  refine ⟨fun v => ?_, fun p => ?_⟩
  · show graphTally g.graph (fun e => charge' (ι (g.kind e))) (.inr v) = 0
    simp only [hc]; exact h.1 v
  · show graphTally g.graph (fun e => charge' (ι (g.kind e))) (.inl p) = t p
    simp only [hc]; exact h.2 p

theorem liveVertex_eq_iff {V E : Type} (G : PlanarHom.MultiGraph (Fin n ⊕ V) E) (u : Fin n ⊕ V)
    (hu : Reach G u) (y : Fin n ⊕ LiveVertex G) :
    liveVertex G u hu = y ↔ u = Sum.map id Subtype.val y := by
  constructor
  · rintro rfl; exact (embed_liveVertex G u hu).symm
  · intro h
    apply (Sum.map_injective.mpr ⟨Function.injective_id, Subtype.val_injective⟩)
    rw [embed_liveVertex, h]

open scoped Classical in
theorem graphTally_live {V E : Type} [Fintype E] (G : PlanarHom.MultiGraph (Fin n ⊕ V) E)
    (wt : E → ℤ) (y : Fin n ⊕ LiveVertex G) :
    graphTally (liveGraph G) (fun e => wt e.1) y = graphTally G wt (Sum.map id Subtype.val y) := by
  classical
  have hy : Reach G (Sum.map id Subtype.val y) := by
    rcases y with i | ⟨v, hv⟩
    · exact ⟨i, Relation.EqvGen.refl _⟩
    · exact hv
  unfold graphTally
  rw [← Fintype.sum_subtype_add_sum_subtype (fun e => Reach G (G.src e))]
  rw [Finset.sum_eq_zero (s := (Finset.univ : Finset {e // ¬ Reach G (G.src e)})), add_zero]
  swap
  · intro e _
    have h1 : G.src e.1 ≠ Sum.map id Subtype.val y := fun h => e.2 (h ▸ hy)
    have h2 : G.dst e.1 ≠ Sum.map id Subtype.val y := fun h =>
      e.2 (hy.of_eqvGen (h ▸ Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨e.1, rfl, rfl⟩)))
    simp [h1, h2]
  refine Finset.sum_congr rfl fun e _ => ?_
  have h1 : (liveGraph G).src e = y ↔ G.src e.1 = Sum.map id Subtype.val y :=
    liveVertex_eq_iff G (G.src e.1) e.2 y
  have h2 : (liveGraph G).dst e = y ↔ G.dst e.1 = Sum.map id Subtype.val y :=
    liveVertex_eq_iff G (G.dst e.1) (reach_dst e.1 e.2) y
  by_cases a1 : G.src e.1 = Sum.map id Subtype.val y <;>
    by_cases a2 : G.dst e.1 = Sum.map id Subtype.val y <;>
    simp [a1, a2, h1.mpr, h2.mpr, mt h1.mp, mt h2.mp]

theorem liveGadget_tallied (g : Gadget b n) (charge : Fin b → ℤ) {t : Fin n → ℤ}
    (h : Tallied g charge t) : Tallied (liveGadget g) charge t := by
  refine ⟨fun v => ?_, fun p => ?_⟩
  · exact (graphTally_live g.graph (fun e => charge (g.kind e)) (.inr v)).trans (h.1 v.1)
  · exact (graphTally_live g.graph (fun e => charge (g.kind e)) (.inl p)).trans (h.2 p)

theorem liveGadget_portConnected (g : Gadget b n) :
    PortConnected (liveGadget g).graph := by
  intro v
  obtain ⟨i, hi⟩ := live_rooted g.graph (.inr v)
  exact ⟨i, Relation.EqvGen.symm _ _ hi⟩

end Gadgets

/-! ### The normalized drawing: a loop and pairs `H`, `H̄` between consecutive marked vertices -/

section Normal

variable {b : ℕ}

/-- The gadget `g` with a loop labelled `σ` at its first marked vertex and, between each two
consecutive marked vertices, two parallel edges labelled `hp` and `hm`. -/
def pairUp (hp hm σ : Fin b) (g : Gadget b 4) : Gadget b 4 :=
  adj (adj (adj (adj (adj (adj (loop g 0 σ) 0 hp) 0 hm) 1 hp) 1 hm) 2 hp) 2 hm

theorem pairUp_value {C K : Type} [Fintype C] [Field K] (hp hm σ : Fin b) (g : Gadget b 4)
    (M : Fin b → Matrix C C K) (hpm : ∀ u v, M hp u v * M hm u v = 1) (x : Fin 4 → C) :
    (pairUp hp hm σ g).value M x = g.value M x * M σ (x 0) (x 0) := by
  simp only [pairUp, adj_value, loop_value]
  have h0 := hpm (x (pathSource (n := 4) 0)) (x (pathTarget (n := 4) 0))
  have h1 := hpm (x (pathSource (n := 4) 1)) (x (pathTarget (n := 4) 1))
  have h2 := hpm (x (pathSource (n := 4) 2)) (x (pathTarget (n := 4) 2))
  linear_combination (g.value M x * M σ (x 0) (x 0) * M hp (x (pathSource (n := 4) 1))
      (x (pathTarget (n := 4) 1)) * M hm (x (pathSource (n := 4) 1)) (x (pathTarget (n := 4) 1)) *
      M hp (x (pathSource (n := 4) 2)) (x (pathTarget (n := 4) 2)) *
      M hm (x (pathSource (n := 4) 2)) (x (pathTarget (n := 4) 2))) * h0 +
    (g.value M x * M σ (x 0) (x 0) * M hp (x (pathSource (n := 4) 2)) (x (pathTarget (n := 4) 2)) *
      M hm (x (pathSource (n := 4) 2)) (x (pathTarget (n := 4) 2))) * h1 +
    (g.value M x * M σ (x 0) (x 0)) * h2

theorem pair_tallied (charge : Fin b → ℤ) (hp hm : Fin b) (hcp : charge hp = 1) (hcm : charge hm = -1)
    (g : Gadget b 4) (i : Fin (4 - 1)) (h : Tallied g charge fun _ => 0) :
    Tallied (adj (adj g i hp) i hm) charge fun _ => 0 := by
  refine (adj_tallied charge _ i hm (adj_tallied charge g i hp h)).congr charge (funext fun p => ?_)
  rw [hcp, hcm]
  split_ifs <;> simp

theorem pairUp_tallied (charge : Fin b → ℤ) (hp hm σ : Fin b) (hcp : charge hp = 1)
    (hcm : charge hm = -1) (hcs : charge σ = 0) (g : Gadget b 4) (h : Tallied g charge fun _ => 0) :
    Tallied (pairUp hp hm σ g) charge fun _ => 0 := by
  have h0 : Tallied (loop g 0 σ) charge fun _ => 0 :=
    (loop_tallied charge g 0 σ h).congr charge (funext fun p => by rw [hcs]; simp)
  exact pair_tallied charge hp hm hcp hcm _ 2 (pair_tallied charge hp hm hcp hcm _ 1
    (pair_tallied charge hp hm hcp hcm _ 0 h0))

theorem pairUp_conn (hp hm σ : Fin b) (g : Gadget b 4) (h : PortConnected g.graph) :
    DrawingConn (pairUp hp hm σ g).graph := by
  refine ⟨fun v => ?_, fun k => ?_⟩
  · obtain ⟨p, hv⟩ := h v
    exact ⟨p, conn_withEdge _ _ (conn_withEdge _ _ (conn_withEdge _ _ (conn_withEdge _ _
      (conn_withEdge _ _ (conn_withEdge _ _ (conn_withEdge _ _ hv))))))⟩
  · fin_cases k
    · exact conn_withEdge _ _ (conn_withEdge _ _ (conn_withEdge _ _ (conn_withEdge _ _
        (conn_withEdge _ _ (Conn.edge (adj (loop g 0 σ) 0 hp).graph (.inr ()))))))
    · exact conn_withEdge _ _ (conn_withEdge _ _ (conn_withEdge _ _
        (Conn.edge (adj (adj (adj (loop g 0 σ) 0 hp) 0 hm) 1 hp).graph (.inr ()))))
    · exact conn_withEdge _ _
        (Conn.edge (adj (adj (adj (adj (adj (loop g 0 σ) 0 hp) 0 hm) 1 hp) 1 hm) 2 hp).graph (.inr ()))

end Normal

/-! ### Algebraic values -/

private theorem qbar_isAlgebraic (x : Qbar) :
    IsAlgebraic ℚ (SymPlGH.Bridge.qbarComplexEmbedding x) := by
  let _ : Algebra.IsAlgebraic ℚ Qbar := AlgebraicClosure.isAlgebraic ℚ
  let f : Qbar →ₐ[ℚ] ℂ := IsAlgClosed.lift (R := ℚ) (S := Qbar) (M := ℂ)
  change IsAlgebraic ℚ (f x)
  exact (Algebra.IsAlgebraic.isAlgebraic x).algHom f

private theorem isAlgebraic_of_pow_eq_one {z : ℂ} {n : ℕ} (hn : 0 < n) (h : z ^ n = 1) :
    IsAlgebraic ℚ z :=
  ⟨Polynomial.X ^ n - Polynomial.C 1, Polynomial.X_pow_sub_C_ne_zero hn 1, by simp [h]⟩

/-- The value of a drawn gadget over matrices with algebraic entries is algebraic. -/
theorem gadget_value_isAlgebraic {b n : ℕ} {C : Type} [Fintype C] (g : Gadget b n)
    (N : Fin b → Matrix C C ℂ) (hN : ∀ k x y, IsAlgebraic ℚ (N k x y)) (x : Fin n → C) :
    IsAlgebraic ℚ (g.value N x) := by
  have key : ∀ z : ℂ, IsAlgebraic ℚ z ↔ z ∈ integralClosure ℚ ℂ := fun z =>
    isAlgebraic_iff_isIntegral.trans Iff.rfl
  rw [key]
  unfold Gadget.value SymPlGH.boundaryGraphValue
  refine Subalgebra.sum_mem _ fun col _ => Subalgebra.mul_mem _ ?_
    (Subalgebra.prod_mem _ fun e _ => (key _).mp (hN _ _ _))
  simp only [Finset.prod_const_one]
  exact Subalgebra.one_mem _

/-! ### Cables, support on triples, networks -/

section Chart

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}

/-- A cable `(ρ, j)` (Section 37.2): a position `ρ = (g, p, s)` and an outer label `j`. -/
abbrev CableArg (C : SeparatedChart P L X) := (Fin C.h × Fin C.s × Cube C.e) × Fin C.h

/-- The triple `(g, p, j)` over which a cable `((g, p, s), j)` lies. -/
def CableArg.triple {C : SeparatedChart P L X} (c : CableArg C) : Cable C := (c.1.1, c.1.2.1, c.2)

/-- A function of two cables is **supported on triples** if it vanishes unless its two arguments
lie over one triple. -/
def SupportedOnTriples (C : SeparatedChart P L X) (F : CableArg C → CableArg C → ℂ) : Prop :=
  ∀ x y : CableArg C, x.triple ≠ y.triple → F x y = 0

/-- The cable of the position of the index `a` and the outer part of the index `a'`. -/
def cableAt (C : SeparatedChart P L X) (a a' : Fin L.order) : CableArg C :=
  (((C.label a).1, (C.label a).2.1, (C.label a).2.2.1), (C.label a').1)

/-- The matrices on the edges of a network on indices: the named matrices `R j`, then the Hadamard
factor `H` and its conjugate `H̄`. -/
def netMatrix (L : OrdLift P) {m : ℕ} (R : Fin m → Matrix (Fin L.order) (Fin L.order) Qbar) :
    Fin (m + 2) → Matrix (Fin L.order) (Fin L.order) ℂ :=
  Fin.addCases (fun j => (R j).map SymPlGH.Bridge.qbarComplexEmbedding) ![L.core, L.core.map conj]

/-- The charges of the edges of a network: `0` on a named matrix, `1` on `H` and `-1` on `H̄`. -/
def netCharge (m : ℕ) : Fin (m + 2) → ℤ := Fin.addCases (fun _ => 0) ![1, -1]

/-- **A network realising a function of two cables** (Section 37.2): a drawn plane graph with the
four marked vertices `a₁, a'₁, a₂, a'₂` on its outer face, in this cyclic order, whose edges carry
`H`, `H̄` or insertable named matrices `R j` on indices, every vertex, marked or not, meeting as many
ends of edges `H` as of edges `H̄` (a loop counted twice), and whose value at indices `a_i` of the
positions `ρ_i` and `a'_i` of the outer parts `j_i` is a fixed positive rational number `c` times
`F((ρ₁, j₁), (ρ₂, j₂))`. -/
structure TwoCableNetwork (C : SeparatedChart P L X) (F : CableArg C → CableArg C → ℂ) where
  m : ℕ
  R : Fin m → Matrix (Fin L.order) (Fin L.order) Qbar
  insertable : ∀ j, ClassAdjoinable L (R j)
  net : Gadget (m + 2) 4
  balanced : Tallied net (netCharge m) fun _ => 0
  c : ℚ
  c_pos : 0 < c
  value : ∀ a₁ a₁' a₂ a₂' : Fin L.order,
    net.value (netMatrix L R) ![a₁, a₁', a₂, a₂'] = (c : ℂ) * F (cableAt C a₁ a₁') (cableAt C a₂ a₂')

theorem netMatrix_isAlgebraic {m : ℕ} (R : Fin m → Matrix (Fin L.order) (Fin L.order) Qbar)
    (k : Fin (m + 2)) (x y : Fin L.order) : IsAlgebraic ℚ (netMatrix L R k x y) := by
  have hT := fun a b => L.core_torsion' a b
  refine Fin.addCases (fun j => ?_) (fun i => ?_) k
  · simp only [netMatrix, Fin.addCases_left, Matrix.map_apply]
    exact qbar_isAlgebraic _
  · fin_cases i
    · simp only [netMatrix, Fin.addCases_right]
      exact isAlgebraic_of_pow_eq_one L.period_pos (hT x y)
    · simp only [netMatrix, Fin.addCases_right]
      refine isAlgebraic_of_pow_eq_one L.period_pos ?_
      show ((L.core.map conj) x y) ^ L.period = 1
      rw [Matrix.map_apply, ← map_pow, hT x y, map_one]

end Chart

/-! ### Lemma 37.3(a) for balanced networks -/

section Modulus

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}

theorem triple_cableAt_base {C : SeparatedChart P L X} {a a' c c' : Fin L.order}
    (h : (cableAt C a a').triple = (cableAt C c c').triple) : baseBlock C a = baseBlock C c := by
  simp only [CableArg.triple, cableAt, Prod.mk.injEq] at h
  simp only [baseBlock, h.1, h.2.1]

theorem triple_cableAt_tag {C : SeparatedChart P L X} {a a' c c' : Fin L.order}
    (h : (cableAt C a a').triple = (cableAt C c c').triple) : tagBlock C a' = tagBlock C c' := by
  simp only [CableArg.triple, cableAt, Prod.mk.injEq] at h
  simp only [tagBlock, h.2.2]

theorem cableAt_blockPair (C : SeparatedChart P L X) (b : Cable C) (β : BlockPair C) :
    cableAt C (blockPairColour C b β 0) (blockPairColour C b β 1) = ((b.1, b.2.1, toZ β.1), b.2.2) := by
  simp [cableAt, blockPairColour, label_colour]

/-- **Lemma 37.3(a) for balanced networks** (the modulus does not depend on the bits). Suppose that
the problem is not `#P`-hard, and let `N` be an extremal pump, with the coordinates `C` of
Theorem 35.1. Let a function `F` of two cables be supported on triples and realised by a balanced
network, and suppose that on the cables
over a triple `(g, p, j)` it is the function `(s, s') ↦ u(s) u(s')`, for a vector `u` on `F₂^e` with
nonnegative real entries. Then `u` is constant. -/
theorem modulus_const (nh : ¬ IsTuringHard P) (hX : IsExtremalPump P L X) (C : SeparatedChart P L X)
    {F : CableArg C → CableArg C → ℂ} (hF : SupportedOnTriples C F) (N : TwoCableNetwork C F)
    (b : Cable C) (u : Cube C.e → ℝ) (nonneg : ∀ s, 0 ≤ u s)
    (hu : ∀ s s', F ((b.1, b.2.1, s), b.2.2) ((b.1, b.2.1, s'), b.2.2) = u s * u s') :
    ∀ s s', u s = u s' := by
  by_cases zero : ∀ s, u s = 0
  · intro s s'; rw [zero s, zero s']
  push Not at zero
  obtain ⟨s₀, hs₀⟩ := zero
  have hA := hX.1
  -- the value of the closed components
  obtain ⟨σ, hσ⟩ := liveGadget_value N.net (netMatrix L N.R)
  let a₀ := colour C b.1 b.2.1 s₀ b.1
  let a₀' := colour C b.2.2 ⟨0, C.s_pos⟩ 0 b.2.2
  have hcab : cableAt C a₀ a₀' = ((b.1, b.2.1, s₀), b.2.2) := by
    simp [a₀, a₀', cableAt, label_colour]
  have hc0 : (N.c : ℂ) ≠ 0 := by exact_mod_cast N.c_pos.ne'
  have hv0 : N.net.value (netMatrix L N.R) ![a₀, a₀', a₀, a₀'] ≠ 0 := by
    rw [N.value, hcab, hu]
    exact mul_ne_zero hc0 (by exact_mod_cast mul_ne_zero hs₀ hs₀)
  have hσ0 : σ ≠ 0 := fun h => hv0 (by rw [hσ, h, zero_mul])
  have hl0 : (liveGadget N.net).value (netMatrix L N.R) ![a₀, a₀', a₀, a₀'] ≠ 0 := fun h =>
    hv0 (by rw [hσ, h, mul_zero])
  have hσalg : IsAlgebraic ℚ σ := by
    have e : σ = N.net.value (netMatrix L N.R) ![a₀, a₀', a₀, a₀'] /
        (liveGadget N.net).value (netMatrix L N.R) ![a₀, a₀', a₀, a₀'] := by
      rw [hσ, mul_div_cancel_right₀ _ hl0]
    rw [e, div_eq_mul_inv]
    exact (gadget_value_isAlgebraic _ _ (netMatrix_isAlgebraic N.R) _).mul
      (gadget_value_isAlgebraic _ _ (netMatrix_isAlgebraic N.R) _).inv
  obtain ⟨γ, hγ⟩ := exists_qbar_reading hσalg
  -- the stock labels of a cable and the labels of the network, in one family
  obtain ⟨RE, hRE, rE⟩ := exact_code (sameE_exactAdjoinable C hA)
  obtain ⟨RF, hRF, rF⟩ := exact_code (sameF_exactAdjoinable C hA)
  obtain ⟨RO, hRO, rO⟩ := exact_code (sameO_exactAdjoinable C hA)
  have aw : IsAlgebraic ℚ (fibreSize C : ℂ) := isAlgebraic_nat' _
  have ah : IsAlgebraic ℚ (C.h : ℂ) := isAlgebraic_nat' _
  have aS : IsAlgebraic ℚ (outerSize C : ℂ) := isAlgebraic_nat' _
  have aN := crossConst_isAlgebraic C
  obtain ⟨REs, hREs, rEs⟩ := scaled_code (sameE_exactAdjoinable C hA) ((aN.mul ah).inv)
  obtain ⟨RZ, hRZ, rZ⟩ := scaled_code (sameE_exactAdjoinable C hA) (isAlgebraic_zero (R := ℚ) (A := ℂ))
  obtain ⟨RE3, hRE3, rE3⟩ := scaled_code (sameE_exactAdjoinable C hA) (((aw.pow 3).mul (ah.mul aS)).inv)
  obtain ⟨RT, hRT, rT⟩ := pumpLabel_exists C hA (((aw.pow 2).mul (aN.mul ah)).inv)
  let stock : Fin 8 → Matrix (Fin L.order) (Fin L.order) Qbar :=
    ![RE, RF, RO, REs, RZ, RT, RE3, γ • (1 : Matrix (Fin L.order) (Fin L.order) Qbar)]
  let R' : Fin (8 + N.m) → Matrix (Fin L.order) (Fin L.order) Qbar := Fin.append stock N.R
  have eL : ∀ i, R' (Fin.castAdd N.m i) = stock i := fun i => Fin.append_left _ _ i
  have eR : ∀ j, R' (Fin.natAdd 8 j) = N.R j := fun j => Fin.append_right _ _ j
  have hR' : ∀ j, ClassAdjoinable L (R' j) := by
    intro j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · rw [eL]
      fin_cases i
      exacts [hRE, hRF, hRO, hREs, hRZ, hRT, hRE3, (classIdentity_adjoinable (L := L)).smul γ]
    · rw [eR]; exact N.insertable i
  obtain ⟨Lb⟩ := exists_chartLabels L R' hR'
  let ci : CodeIndex C R' :=
    ⟨Fin.castAdd N.m 1, Fin.castAdd N.m 2, fun u v => by rw [eL]; exact rF u v,
      fun u v => by rw [eL]; exact rO u v⟩
  let bi : BasicIndex C R' :=
    { toCodeIndex := ci, iE := Fin.castAdd N.m 0, iEs := Fin.castAdd N.m 3,
      iZero := Fin.castAdd N.m 4, readE := fun u v => by rw [eL]; exact rE u v,
      readEs := fun u v => by rw [eL]; exact rEs u v,
      readZero := fun u v => by
        rw [eL]
        show SymPlGH.Bridge.qbarComplexEmbedding (RZ u v) = 0
        rw [rZ]; split_ifs <;> rfl }
  let ii : IsingIndex C R' :=
    { toBasicIndex := bi, iT := Fin.castAdd N.m 5, readT := fun u v => by rw [eL]; exact rT u v }
  let ei : Eq3Index C R' :=
    { toBasicIndex := bi, iE3 := Fin.castAdd N.m 6, readE3 := fun u v => by rw [eL]; exact rE3 u v }
  -- the network relabelled into the labels of the cable
  let ι : Fin (N.m + 2) → Fin Lb.nb := Fin.addCases (fun j => Lb.lab (Fin.natAdd 8 j)) ![Lb.hp, Lb.hm]
  have hι : ∀ k x y, Lb.F.complexEmbedding (Lb.M (ι k) x y) = netMatrix L N.R k x y := by
    intro k x y
    refine Fin.addCases (fun j => ?_) (fun i => ?_) k
    · simp only [ι, netMatrix, Fin.addCases_left, Matrix.map_apply]
      rw [Lb.labRead, eR]
    · fin_cases i
      · simp only [ι, netMatrix, Fin.addCases_right]
        exact Lb.hpRead x y
      · simp only [ι, netMatrix, Fin.addCases_right]
        exact Lb.hmRead x y
  have hιc : ∀ k, Lb.charge (ι k) = netCharge N.m k := by
    intro k
    refine Fin.addCases (fun j => ?_) (fun i => ?_) k
    · simp only [ι, netCharge, Fin.addCases_left]; exact Lb.labCharge _
    · fin_cases i
      · simp only [ι, netCharge, Fin.addCases_right]; exact Lb.hpCharge
      · simp only [ι, netCharge, Fin.addCases_right]; exact Lb.hmCharge
  let iσ : Fin Lb.nb := Lb.lab (Fin.castAdd N.m 7)
  have hiσ : ∀ x, Lb.F.complexEmbedding (Lb.M iσ x x) = σ := by
    intro x
    rw [Lb.labRead, eL]
    show SymPlGH.Bridge.qbarComplexEmbedding ((γ • (1 : Matrix (Fin L.order) (Fin L.order) Qbar)) x x) = σ
    simp [hγ]
  let G : Gadget Lb.nb 4 := pairUp Lb.hp Lb.hm iσ (liveGadget (relabelGadget N.net ι))
  have hpm : ∀ x y, Lb.F.complexEmbedding (Lb.M Lb.hp x y * Lb.M Lb.hm x y) = 1 := by
    intro x y
    rw [map_mul, Lb.hpRead, Lb.hmRead, mul_comm]
    exact core_unimodular x y
  have hG : ∀ a₁ a₁' a₂ a₂', Lb.F.complexEmbedding (G.value Lb.M ![a₁, a₁', a₂, a₂']) =
      (N.c : ℂ) * F (cableAt C a₁ a₁') (cableAt C a₂ a₂') := by
    intro a₁ a₁' a₂ a₂'
    rw [pairUp_value _ _ _ _ _ (fun x y => Lb.F.complexEmbedding.injective (by rw [hpm, map_one])),
      map_mul, ← N.value, hσ, mul_comm σ]
    congr 1
    · exact relabel_value (liveGadget N.net) ι Lb.M Lb.F.complexEmbedding (netMatrix L N.R) hι _
    · exact hiσ _
  have hGt : Tallied G Lb.charge fun _ => 0 :=
    pairUp_tallied _ _ _ _ Lb.hpCharge Lb.hmCharge (Lb.labCharge _) _
      (liveGadget_tallied _ _ (relabel_tallied N.net ι _ _ hιc N.balanced))
  have hGc : DrawingConn G.graph := pairUp_conn _ _ _ _ (liveGadget_portConnected _)
  -- the lifted binary
  let S := cableSetting C Lb ci b
  let v : Cube C.e → ℝ := fun t => (fibreSize C : ℝ) * Real.sqrt N.c * u t
  let uB : PlanarHom.Boolean.Cube C.e → ℝ := fun x => v (toZ x)
  let f : Cycles.Tensor C.e := fun l => ((uB (l.getD 0 cube0) * uB (l.getD 1 cube0) : ℝ) : ℂ)
  have hw : (fibreSize C : ℂ) ≠ 0 := by
    have h1 := C.two_le_h; have h2 := C.s_pos
    exact_mod_cast (show fibreSize C ≠ 0 from
      Nat.mul_ne_zero (by omega) (Nat.mul_ne_zero (Nat.mul_ne_zero (by omega) (by positivity)) (by omega)))
  have hsq : (Real.sqrt N.c : ℂ) * Real.sqrt N.c = (N.c : ℂ) := by
    have := Real.mul_self_sqrt (show (0 : ℝ) ≤ N.c by exact_mod_cast N.c_pos.le)
    exact_mod_cast this
  have A : LiftedAtom S 2 f :=
    { table := gadgetTable C Lb ci b false (n := 2) G
      draw := gadgetDrawing C Lb ci b false (n := 2) G
      conn := gadgetDrawing_conn C Lb ci b false (n := 2) G hGc
      bal := gadgetDrawing_balanced C Lb ci b false (n := 2) G hGt
      local₀ := fun x hx => by
        refine eq_zero_of_embedding ?_
        show Lb.F.complexEmbedding (G.value Lb.M (strandPins (cableColour L) false x)) = 0
        erw [pins_left' (L := L) x]; rw [hG]
        exact mul_eq_zero_of_right _ (hF _ _ fun h => fin2_ne hx (triple_cableAt_base h))
      local₁ := fun x hx => by
        refine eq_zero_of_embedding ?_
        show Lb.F.complexEmbedding (G.value Lb.M (strandPins (cableColour L) false x)) = 0
        erw [pins_left' (L := L) x]; rw [hG]
        exact mul_eq_zero_of_right _ (hF _ _ fun h => fin2_ne hx (triple_cableAt_tag h))
      restrict := fun y => by
        show Lb.F.complexEmbedding (G.value Lb.M (strandPins (cableColour L) false
          fun j => (S.emb (y j)).val)) = _
        erw [pins_left' (L := L)]
        erw [colour_emb' C Lb ci b (y 0), colour_emb' C Lb ci b (y 1)]
        rw [hG, cableAt_blockPair, cableAt_blockPair, hu]
        simp only [f, uB, v, List.ofFn_succ, List.ofFn_zero, List.getD_cons_zero, List.getD_cons_succ,
          ]
        erw [κ_eq C Lb ci b (y 0), κ_eq C Lb ci b (y 1)]
        rw [show ((cableSetting C Lb ci b).w : ℂ) = fibreSize C from rfl]
        push_cast
        field_simp
        linear_combination (-(u (toZ ((Fintype.equivFin (BlockPair C)).symm (y 0)).1) *
          u (toZ ((Fintype.equivFin (BlockPair C)).symm (y 1)).1)) : ℂ) * hsq }
  -- the palette of the binary and the active block
  let pal : ℕ → Set (Cycles.Tensor C.e) := fun k => {z | k = 2 ∧ (z = f ∨ z = isingTensor C b.1)}
  have mirror_f : ∀ l : List (PlanarHom.Boolean.Cube C.e), l.length = 2 →
      f l = (fun l => conj (f l.reverse)) l := by
    intro l hl
    match l, hl with
    | [x, y], _ =>
      simp only [f, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
        List.getD_cons_zero, List.getD_cons_succ, Complex.conj_ofReal, mul_comm]
  have atoms : ∀ {k : ℕ} {z : Cycles.Tensor C.e}, AtomTensor pal k z → Nonempty (LiftedAtom S k z) := by
    intro k z hz
    rcases hz with ⟨rfl, rfl | rfl⟩ | ⟨z₀, ⟨rfl, rfl | rfl⟩, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨A⟩
    · exact ⟨liftedIsing C Lb ii b⟩
    · exact ⟨A.congr mirror_f⟩
    · exact ⟨(liftedIsing C Lb ii b).congr fun l hl => (mirror_ising C b.1 l hl).symm⟩
    · exact ⟨liftedEq3 C Lb ei b⟩
    · exact ⟨liftedZero C Lb bi b⟩
  have hT : isingTensor C b.1 ∈ pal 2 := ⟨rfl, Or.inr rfl⟩
  choose T hTv using fun x y => (liftedIsing C Lb ii b).mem_coeffField [x, y] rfl
  have hTmem : (Matrix.of fun x y => T x y) ∈ frameZero Lb.F pal :=
    mem_frameZero_of_genPal (GenPal.atom hT) fun x y => (hTv x y).symm
  have hconst := const_of_pinnedPair_mem nh Lb.conjClosed S pal atoms ⟨liftedIdentity C Lb bi b⟩
    (Matrix.of fun x y => T x y) hTmem (C.ρ b.1) (fun c => ⟨C.ρ_pos _ c, C.ρ_lt_one _ c⟩)
    (fun x y => by
      simp only [Matrix.of_apply]
      rw [hTv x y]
      simp [isingTensor, ising_toZ])
    uB (fun x => by
      have := nonneg (toZ x)
      have : (0 : ℝ) ≤ fibreSize C := by positivity
      exact mul_nonneg (mul_nonneg this (Real.sqrt_nonneg _)) (nonneg _)) ⟨rfl, Or.inl rfl⟩
  intro s s'
  have e := hconst (ofZ s) (ofZ s')
  simp only [uB, v, toZ_ofZ] at e
  have hpos : (0 : ℝ) < (fibreSize C : ℝ) * Real.sqrt N.c := by
    refine mul_pos ?_ (Real.sqrt_pos.mpr (by exact_mod_cast N.c_pos))
    exact_mod_cast (show 0 < fibreSize C by
      unfold fibreSize; have := C.two_le_h; have := C.s_pos; positivity)
  exact mul_left_cancel₀ hpos.ne' e

end Modulus

end SymPlGH.Paper.ModulusPrinted
