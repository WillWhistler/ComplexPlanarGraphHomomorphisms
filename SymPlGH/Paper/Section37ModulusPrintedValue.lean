module

public import SymPlGH.Paper.Section37ModulusPrintedPhysical

/-!
# Networks on indices read on the physical colours (Sections 6.2 and 34.1)

A network on indices is evaluated on twin classes: the twins of an index are summed once and for
all, and a vertex read at the degree `d` carries the moment `μ(a, d)`, the sum of the `d`-th powers
of the phases of the twins of `a` (Lemma 6.1). Here this is proved for an arbitrary plane
graph whose edges carry physical matrices `W(x, y) = β(x)^{s} β(y)^{t} W'(π x, π y)`, with `β` the
phase and `π` the map to indices: the sum over physical colourings of the inner vertices is the sum
over index colourings, with the moment of the total exponent at every inner vertex
(`physical_eq_twinSum`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.ModulusPrinted

open SymPlGH.Hardness.Ordinary PlanarCounting.Statement SymPlGH.GHStatement

variable {q : ℕ} {P : Presentation q}

/-- The moment `μ(a, z) = Σ_{π x = a} β(x)^z` at an integer degree. -/
def momentZ (L : OrdLift P) (z : ℤ) (a : Fin L.order) : ℂ :=
  ∑ x ∈ Finset.univ.filter (fun x => L.rowClass x = a), L.rowPhase x ^ z

/-- The total exponent at a vertex: the exponents of the ends of the edges at it. -/
def endExp {n : ℕ} {V E : Type} [Fintype E] (G : PlanarHom.MultiGraph (Fin n ⊕ V) E)
    (sE dE : E → ℤ) (w : Fin n ⊕ V) : ℤ := by
  classical
  exact ∑ e, ((if G.src e = w then sE e else 0) + (if G.dst e = w then dE e else 0))

theorem prod_ends_zpow {n : ℕ} {V E : Type} [Fintype V] [Fintype E]
    (G : PlanarHom.MultiGraph (Fin n ⊕ V) E) (sE dE : E → ℤ) (f : Fin n ⊕ V → ℂ)
    (hf : ∀ w, f w ≠ 0) :
    ∏ e, (f (G.src e) ^ sE e * f (G.dst e) ^ dE e) = ∏ w, f w ^ endExp G sE dE w := by
  classical
  let u : Fin n ⊕ V → ℂˣ := fun w => Units.mk0 (f w) (hf w)
  have key : ∏ e, (u (G.src e) ^ sE e * u (G.dst e) ^ dE e) = ∏ w, u w ^ endExp G sE dE w := by
    rw [Finset.prod_mul_distrib, ProductPullback.prod_endpoint_zpow G.src sE u,
      ProductPullback.prod_endpoint_zpow G.dst dE u, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun w _ => ?_
    rw [← zpow_add, endExp, ← Finset.sum_add_distrib]
  have := congrArg Units.val key
  simpa [u, Units.coe_prod, Units.val_zpow_eq_zpow_val] using this

/-- **Twins summed**: a plane graph over physical matrices that are products of powers of the phases
of the ends with matrices on indices. -/
theorem physical_eq_twinSum (L : OrdLift P) {n : ℕ} {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (G : PlanarHom.MultiGraph (Fin n ⊕ V) E) (Wp : E → Matrix (Fin q) (Fin q) ℂ)
    (Wc : E → Matrix (Fin L.order) (Fin L.order) ℂ) (sE dE : E → ℤ)
    (hW : ∀ e x y, Wp e x y = L.rowPhase x ^ sE e * L.rowPhase y ^ dE e *
      Wc e (L.rowClass x) (L.rowClass y)) (y : Fin n → Fin q) :
    ∑ X : V → Fin q, ∏ e, Wp e (Sum.elim y X (G.src e)) (Sum.elim y X (G.dst e)) =
      (∏ p, L.rowPhase (y p) ^ endExp G sE dE (.inl p)) *
        ∑ A : V → Fin L.order, (∏ v, momentZ L (endExp G sE dE (.inr v)) (A v)) *
          ∏ e, Wc e (Sum.elim (L.rowClass ∘ y) A (G.src e)) (Sum.elim (L.rowClass ∘ y) A (G.dst e)) := by
  classical
  have hcls : ∀ (X : V → Fin q) (w : Fin n ⊕ V),
      L.rowClass (Sum.elim y X w) = Sum.elim (L.rowClass ∘ y) (L.rowClass ∘ X) w := by
    intro X w; rcases w with p | v <;> rfl
  have step : ∀ X : V → Fin q, ∏ e, Wp e (Sum.elim y X (G.src e)) (Sum.elim y X (G.dst e)) =
      (∏ p, L.rowPhase (y p) ^ endExp G sE dE (.inl p)) *
        ((∏ v, L.rowPhase (X v) ^ endExp G sE dE (.inr v)) *
          ∏ e, Wc e (Sum.elim (L.rowClass ∘ y) (L.rowClass ∘ X) (G.src e))
            (Sum.elim (L.rowClass ∘ y) (L.rowClass ∘ X) (G.dst e))) := by
    intro X
    simp only [hW, hcls]
    rw [Finset.prod_mul_distrib, prod_ends_zpow G sE dE (fun w => L.rowPhase (Sum.elim y X w))
      (fun w => phase_ne_zero P L _), Fintype.prod_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    ring
  simp only [step, ← Finset.mul_sum]
  congr 1
  rw [← Finset.sum_fiberwise Finset.univ (fun X : V → Fin q => L.rowClass ∘ X)]
  refine Finset.sum_congr rfl fun A _ => ?_
  have fib : Finset.univ.filter (fun X : V → Fin q => L.rowClass ∘ X = A) =
      Fintype.piFinset (fun v => Finset.univ.filter (fun x => L.rowClass x = A v)) := by
    ext X
    simp [Fintype.mem_piFinset, funext_iff]
  rw [Finset.sum_congr rfl (fun X hX => by
      rw [(Finset.mem_filter.mp hX).2]) , ← Finset.sum_mul, fib]
  congr 1
  unfold momentZ
  rw [Finset.prod_univ_sum]

/-! ### Deleting closed components, with weights at the inner vertices -/

section Live

open SymPlGH.FiniteType

variable {n : ℕ} {V E : Type} {C K : Type} [Fintype C] [CommSemiring K]

/-- The value of a graph with marked vertices whose inner vertices carry weights `wt v`. -/
def vertexWeightedValue [Fintype V] [Fintype E] (G : PlanarHom.MultiGraph (Fin n ⊕ V) E)
    (A : E → Matrix C C K) (wt : V → C → K) (x : Fin n → C) : K := by
  classical
  exact ∑ col : V → C, (∏ v, wt v (col v)) * ∏ e, A e (Sum.elim x col (G.src e)) (Sum.elim x col (G.dst e))

open scoped Classical in
/-- **Deletion of closed components** with weights at the inner vertices: the value changes by one
factor, the value of the closed components, which may be zero. -/
theorem weightedValue_live [Fintype V] [Fintype E] (G : PlanarHom.MultiGraph (Fin n ⊕ V) E)
    (A : E → Matrix C C K) (wt : V → C → K) :
    ∃ s : K, ∀ x : Fin n → C, vertexWeightedValue G A wt x =
      s * vertexWeightedValue (liveGraph G) (fun e => A e.1) (fun v => wt v.1) x := by
  classical
  let p : V → Prop := fun v => Reach G (.inr v)
  let comb : (LiveVertex G → C) → ({v // ¬ p v} → C) → V → C := fun c1 c2 =>
    (Equiv.piEquivPiSubtypeProd p (fun _ => C)).symm (c1, c2)
  have comb_live (c1 c2) (v : V) (hv : p v) : comb c1 c2 v = c1 ⟨v, hv⟩ := by
    simp [comb, Equiv.piEquivPiSubtypeProd, hv]
  have comb_dead (c1 c2) (v : V) (hv : ¬ p v) : comb c1 c2 v = c2 ⟨v, hv⟩ := by
    simp [comb, Equiv.piEquivPiSubtypeProd, hv]
  let P2 : (Fin n → C) → (LiveVertex G → C) → ({v // ¬ p v} → C) → K := fun x c1 c2 =>
    (∏ v : {v // ¬ p v}, wt v.1 (c2 v)) *
    ∏ e : {e // ¬ Reach G (G.src e)}, A e.1 (Sum.elim x (comb c1 c2) (G.src e.1))
      (Sum.elim x (comb c1 c2) (G.dst e.1))
  have P2_const : ∀ x x' c1 c1' c2, P2 x c1 c2 = P2 x' c1' c2 := by
    intro x x' c1 c1' c2
    simp only [P2]
    congr 1
    refine Finset.prod_congr rfl fun e _ => ?_
    have hd : ¬ Reach G (G.dst e.1) := fun h =>
      e.2 (h.of_eqvGen (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨e.1, rfl, rfl⟩)))
    have key : ∀ u, ¬ Reach G u → Sum.elim x (comb c1 c2) u = Sum.elim x' (comb c1' c2) u := by
      rintro (i | v) hu
      · exact absurd ⟨i, Relation.EqvGen.refl _⟩ hu
      · simp only [Sum.elim_inr]
        rw [comb_dead _ _ v hu, comb_dead _ _ v hu]
    rw [key _ e.2, key _ hd]
  have live_eq : ∀ x c1 c2, ∏ e : LiveEdge G, A e.1 (Sum.elim x (comb c1 c2) (G.src e.1))
      (Sum.elim x (comb c1 c2) (G.dst e.1)) =
      ∏ e : LiveEdge G, A e.1 (Sum.elim x c1 ((liveGraph G).src e))
        (Sum.elim x c1 ((liveGraph G).dst e)) := by
    intro x c1 c2
    refine Finset.prod_congr rfl fun e _ => ?_
    have key : ∀ (u : Fin n ⊕ V) (hu : Reach G u),
        Sum.elim x (comb c1 c2) u = Sum.elim x c1 (liveVertex G u hu) := by
      rintro (i | v) hu
      · rfl
      · simp only [Sum.elim_inr, liveVertex]
        exact comb_live _ _ v hu
    rw [key _ e.2, key _ (reach_dst e.1 e.2)]
    rfl
  have wt_eq : ∀ c1 c2, ∏ v, wt v (comb c1 c2 v) =
      (∏ v : LiveVertex G, wt v.1 (c1 v)) * ∏ v : {v // ¬ p v}, wt v.1 (c2 v) := by
    intro c1 c2
    rw [← Fintype.prod_subtype_mul_prod_subtype p]
    congr 1
    · exact Finset.prod_congr rfl fun v _ => by rw [comb_live _ _ v.1 v.2]
    · exact Finset.prod_congr rfl fun v _ => by rw [comb_dead _ _ v.1 v.2]
  by_cases hx : IsEmpty (Fin n → C)
  · exact ⟨0, fun x => (hx.false x).elim⟩
  obtain ⟨x0⟩ := not_isEmpty_iff.mp hx
  by_cases hC : IsEmpty (LiveVertex G → C)
  · refine ⟨0, fun x => ?_⟩
    rw [zero_mul]
    unfold vertexWeightedValue
    have : IsEmpty (V → C) := ⟨fun col => hC.false fun v => col v.1⟩
    simp
  obtain ⟨c0⟩ := not_isEmpty_iff.mp hC
  refine ⟨∑ c2, P2 x0 c0 c2, fun x => ?_⟩
  have split : ∀ c1 c2, (∏ v, wt v (comb c1 c2 v)) * ∏ e, A e (Sum.elim x (comb c1 c2) (G.src e))
      (Sum.elim x (comb c1 c2) (G.dst e)) =
      ((∏ v : LiveVertex G, wt v.1 (c1 v)) * ∏ e : LiveEdge G, A e.1 (Sum.elim x c1 ((liveGraph G).src e))
        (Sum.elim x c1 ((liveGraph G).dst e))) * P2 x c1 c2 := by
    intro c1 c2
    rw [wt_eq, ← live_eq x c1 c2,
      ← Fintype.prod_subtype_mul_prod_subtype (fun e => Reach G (G.src e))]
    simp only [P2]
    ring
  unfold vertexWeightedValue
  rw [← (Equiv.piEquivPiSubtypeProd p (fun _ => C)).symm.sum_comp, Fintype.sum_prod_type,
    Finset.mul_sum]
  refine Finset.sum_congr (by convert rfl) fun c1 _ => ?_
  change ∑ c2, (∏ v, wt v (comb c1 c2 v)) * ∏ e, A e (Sum.elim x (comb c1 c2) (G.src e))
    (Sum.elim x (comb c1 c2) (G.dst e)) = _
  simp only [split, ← Finset.mul_sum]
  rw [mul_comm]
  congr 1
  simp only [P2_const x x0 c1 c0]

end Live

/-! ### Moments at an integer degree -/

section Moments

theorem zpow_eq_pow_of_modEq {x : ℂ} {T : ℕ} (hx : x ^ T = 1) (hx0 : x ≠ 0) {z : ℤ} {d : ℕ}
    (h : z ≡ (d : ℤ) [ZMOD T]) : x ^ z = x ^ d := by
  obtain ⟨k, hk⟩ := (Int.modEq_iff_dvd.mp h.symm)
  have hz : z = d + T * k := by linarith
  rw [hz, zpow_add₀ hx0, zpow_mul, zpow_natCast, zpow_natCast, hx, one_zpow, mul_one]

theorem momentZ_eq_classMoment (L : OrdLift P) {z : ℤ} {d : ℕ} (h : z ≡ (d : ℤ) [ZMOD L.period])
    (a : Fin L.order) : momentZ L z a = classMoment L d a := by
  unfold momentZ classMoment
  exact Finset.sum_congr rfl fun x _ =>
    zpow_eq_pow_of_modEq (phase_pow_period P L x) (phase_ne_zero P L x) h

theorem classMoment_zero (L : OrdLift P) (a : Fin L.order) : classMoment L 0 a = L.rowSize := by
  unfold classMoment
  simp only [pow_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [← L.row_card a, Fintype.card_subtype]

end Moments

/-! ### The physical matrices as phases times matrices on indices -/

section PhysNet

theorem physMatrix_eq (L : OrdLift P) {m : ℕ} (R : Fin m → Matrix (Fin L.order) (Fin L.order) Qbar)
    (k : Fin (m + 2)) (x y : Fin q) :
    physMatrix L R k x y = L.rowPhase x ^ netCharge m k * L.rowPhase y ^ netCharge m k *
      netMatrix L R k (L.rowClass x) (L.rowClass y) := by
  refine Fin.addCases (fun j => ?_) (fun i => ?_) k
  · rw [physMatrix_left]
    simp [netCharge, netMatrix]
  · rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · rw [physMatrix_hp]
      simp [netCharge, netMatrix]
    · rw [physMatrix_hm]
      simp [netCharge, netMatrix]

end PhysNet

/-! ### Networks on indices with moments -/

section Printed

open SymPlGH.Drawn SymPlGH.HolantNetwork

/-- `1` on the labels `H` and `H̄`, `0` on the named matrices. -/
def isH (m : ℕ) : Fin (m + 2) → ℕ := Fin.addCases (fun _ => 0) (fun _ => 1)

/-- The number of ends at a vertex of the edges that carry `H` or `H̄` (a loop counted twice). -/
def hEnds {m n : ℕ} (g : Gadget (m + 2) n) (w : Fin n ⊕ g.V) : ℕ := by
  classical
  exact ∑ e, isH m (g.kind e) * ((if g.graph.src e = w then 1 else 0) + (if g.graph.dst e = w then 1 else 0))

/-- The weight of an inner vertex: `1` at an even vertex, the moment `μ(a, d)` at a vertex that
carries the moment of the degree `d`. -/
def momentWeight (L : OrdLift P) : Option ℕ → Fin L.order → ℂ
  | none => fun _ => 1
  | some d => classMoment L d

/-- The value of a network on indices whose inner vertices are even (`none`) or carry the moment of
a degree (`some d`): the sum over the indices of the inner vertices of the product of the entries
on the edges and of the moments. -/
def printedValue (L : OrdLift P) {m n : ℕ} (R : Fin m → Matrix (Fin L.order) (Fin L.order) Qbar)
    (g : Gadget (m + 2) n) (moment : g.V → Option ℕ) (x : Fin n → Fin L.order) : ℂ :=
  vertexWeightedValue g.graph (fun e => netMatrix L R (g.kind e)) (fun v => momentWeight L (moment v)) x

theorem tally_modEq_hEnds {m n : ℕ} (g : Gadget (m + 2) n) (w : Fin n ⊕ g.V) :
    graphTally g.graph (fun e => netCharge m (g.kind e)) w ≡ (hEnds g w : ℤ) [ZMOD 2] := by
  classical
  apply Int.ModEq.symm
  rw [Int.modEq_iff_dvd]
  unfold graphTally hEnds
  push_cast
  rw [← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun e _ => ?_
  generalize g.kind e = k
  refine Fin.addCases (fun j => ?_) (fun i => ?_) k
  · simp only [netCharge, isH, Fin.addCases_left]
    split_ifs <;> simp
  · simp only [netCharge, isH, Fin.addCases_right]
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
      split_ifs <;> norm_num

end Printed

/-! ### The network on the physical colours, loaded at its ends -/

section Physical

open SymPlGH.Drawn

/-- The network with its edges on the physical labels, the edge `e` loaded by `ℓ (inl e)` at its
source and by `ℓ (inr e)` at its target. -/
abbrev physGadget (L : OrdLift P) {m n : ℕ} {R : Fin m → Matrix (Fin L.order) (Fin L.order) Qbar}
    (PL : PhysicalLabels L R) (g : Gadget (m + 2) n) (ℓ : g.E ⊕ g.E → Fin L.period) : Gadget PL.nb n :=
  ⟨g.V, g.E, g.graph, g.drawing, fun e => PL.load (g.kind e) (ℓ (.inl e)) (ℓ (.inr e))⟩

/-- The exponent of the phase at a vertex of the loaded network. -/
def physExp {m n : ℕ} (g : Gadget (m + 2) n) (ℓ : g.E ⊕ g.E → ℕ) (w : Fin n ⊕ g.V) : ℤ :=
  endExp g.graph (fun e => 2 * (ℓ (.inl e) : ℤ) + netCharge m (g.kind e))
    (fun e => 2 * (ℓ (.inr e) : ℤ) + netCharge m (g.kind e)) w

/-- **The loaded network on the physical colours**: if the exponent of the phase vanishes modulo
the period at every marked vertex and at every even inner vertex, and is the degree of the moment
at every other inner vertex, then the value at physical colours is `t^k` times the value on twin
classes at their indices, `k` the number of even inner vertices. -/
theorem physGadget_value (L : OrdLift P) {m n : ℕ}
    {R : Fin m → Matrix (Fin L.order) (Fin L.order) Qbar} (PL : PhysicalLabels L R)
    (g : Gadget (m + 2) n) (moment : g.V → Option ℕ) (ℓ : g.E ⊕ g.E → Fin L.period)
    (hport : ∀ p, physExp g (fun h => (ℓ h).val) (.inl p) ≡ 0 [ZMOD L.period])
    (hinner : ∀ v, physExp g (fun h => (ℓ h).val) (.inr v) ≡ ((moment v).elim 0 id : ℕ) [ZMOD L.period])
    (y : Fin n → Fin q) :
    PL.F.complexEmbedding ((physGadget L PL g ℓ).value PL.M y) =
      (L.rowSize : ℂ) ^ (Finset.univ.filter (fun v => moment v = none)).card *
        printedValue L R g moment (L.rowClass ∘ y) := by
  classical
  have hW : ∀ (e : g.E) x z, PL.F.complexEmbedding (PL.M (PL.load (g.kind e) (ℓ (.inl e)) (ℓ (.inr e))) x z) =
      L.rowPhase x ^ (2 * ((ℓ (.inl e)).val : ℤ) + netCharge m (g.kind e)) *
      L.rowPhase z ^ (2 * ((ℓ (.inr e)).val : ℤ) + netCharge m (g.kind e)) *
      netMatrix L R (g.kind e) (L.rowClass x) (L.rowClass z) := by
    intro e x z
    rw [PL.loadRead, physMatrix_eq, zpow_add₀ (phase_ne_zero P L x), zpow_add₀ (phase_ne_zero P L z)]
    simp only [zpow_mul, zpow_ofNat, zpow_natCast]
    ring
  have hval : PL.F.complexEmbedding ((physGadget L PL g ℓ).value PL.M y) =
      ∑ X : g.V → Fin q, ∏ e : g.E, PL.F.complexEmbedding (PL.M (PL.load (g.kind e) (ℓ (.inl e)) (ℓ (.inr e)))
        (Sum.elim y X (g.graph.src e)) (Sum.elim y X (g.graph.dst e))) := by
    simp only [Gadget.value, SymPlGH.boundaryGraphValue, map_sum, map_prod,
      Finset.prod_const_one, one_mul]
  rw [hval, physical_eq_twinSum L g.graph _ (fun e => netMatrix L R (g.kind e)) _ _ hW y]
  have hports : ∏ p, L.rowPhase (y p) ^ physExp g (fun h => (ℓ h).val) (.inl p) = 1 := by
    refine Finset.prod_eq_one fun p _ => ?_
    rw [zpow_eq_pow_of_modEq (phase_pow_period P L _) (phase_ne_zero P L _) (d := 0)
      (by simpa using hport p), pow_zero]
  change (∏ p, L.rowPhase (y p) ^ physExp g (fun h => (ℓ h).val) (.inl p)) * _ = _
  rw [hports, one_mul, printedValue, vertexWeightedValue, Finset.mul_sum]
  refine Finset.sum_congr rfl fun A _ => ?_
  have hm : ∀ v, momentZ L (physExp g (fun h => (ℓ h).val) (.inr v)) (A v) =
      (if moment v = none then (L.rowSize : ℂ) else 1) * momentWeight L (moment v) (A v) := by
    intro v
    rw [momentZ_eq_classMoment L (hinner v)]
    rcases moment v with _ | d
    · simp [momentWeight, classMoment_zero]
    · simp [momentWeight]
  change (∏ v, momentZ L (physExp g (fun h => (ℓ h).val) (.inr v)) (A v)) * _ = _
  rw [Finset.prod_congr rfl (fun v _ => hm v), Finset.prod_mul_distrib, Finset.prod_ite,
    Finset.prod_const_one, mul_one, Finset.prod_const]
  ring

end Physical

/-! ### Choosing the loads: one selected end at each vertex -/

section Loads

open SymPlGH.Drawn SymPlGH.HolantNetwork

/-- The vertex of an end: `inl e` is the source of `e`, `inr e` its target. -/
def endPoint {n : ℕ} {V E : Type} (G : PlanarHom.MultiGraph (Fin n ⊕ V) E) : E ⊕ E → Fin n ⊕ V :=
  Sum.elim G.src G.dst

open scoped Classical in
theorem physExp_eq {m n : ℕ} (g : Gadget (m + 2) n) (ℓ : g.E ⊕ g.E → ℕ) (w : Fin n ⊕ g.V) :
    physExp g ℓ w = graphTally g.graph (fun e => netCharge m (g.kind e)) w +
      2 * ∑ h, (if endPoint g.graph h = w then (ℓ h : ℤ) else 0) := by
  unfold physExp endExp graphTally
  rw [Fintype.sum_sum_type]
  simp only [endPoint, Sum.elim_inl, Sum.elim_inr]
  rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases h1 : g.graph.src e = w <;> by_cases h2 : g.graph.dst e = w <;> simp [h1, h2] <;> ring

/-- A vertex joined to a marked vertex by a chain of edges, and not itself marked, is the end of
an edge. -/
theorem exists_end_of_conn {n : ℕ} {V E : Type} (G : PlanarHom.MultiGraph (Fin n ⊕ V) E) (i : Fin n)
    (v : V) (h : Relation.EqvGen (SymPlGH.Algorithm.Pfaffian.EndpointStep G.src G.dst) (.inl i) (.inr v)) :
    ∃ x, endPoint G x = .inr v := by
  by_contra hno
  push Not at hno
  have key : ∀ a b, Relation.EqvGen (SymPlGH.Algorithm.Pfaffian.EndpointStep G.src G.dst) a b →
      (a = .inr v ↔ b = .inr v) := by
    intro a b hab
    induction hab with
    | rel a b st =>
      obtain ⟨e, rfl, rfl⟩ := st
      exact ⟨fun h => absurd h (hno (.inl e)), fun h => absurd h (hno (.inr e))⟩
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  exact Sum.inl_ne_inr ((key _ _ h).mpr rfl)

/-- **Loads exist**: if the degree wanted at every vertex (`0` at a marked or even vertex, the
degree of the moment otherwise) has the parity of the number of ends of edges `H`, `H̄` at it, and
every vertex that carries a moment is the end of an edge, then loads below the period give the
wanted exponents modulo the period. -/
theorem exists_loads (L : OrdLift P) {m n : ℕ} (g : Gadget (m + 2) n) (moment : g.V → Option ℕ)
    (hpar : ∀ w : Fin n ⊕ g.V,
      ((Sum.elim (fun _ => 0) (fun v => (moment v).elim 0 id) w : ℕ) : ℤ) ≡ (hEnds g w : ℤ) [ZMOD 2])
    (hend : ∀ v, (moment v).isSome → ∃ x, endPoint g.graph x = .inr v) :
    ∃ ℓ : g.E ⊕ g.E → Fin L.period,
      (∀ p, physExp g (fun h => (ℓ h).val) (.inl p) ≡ 0 [ZMOD L.period]) ∧
      (∀ v, physExp g (fun h => (ℓ h).val) (.inr v) ≡ ((moment v).elim 0 id : ℕ) [ZMOD L.period]) := by
  classical
  have hT : 0 < L.period := L.toPeriodicLift.period_pos
  let target : Fin n ⊕ g.V → ℤ := fun w => ((Sum.elim (fun _ => 0) (fun v => (moment v).elim 0 id) w : ℕ) : ℤ)
  let tally : Fin n ⊕ g.V → ℤ := graphTally g.graph (fun e => netCharge m (g.kind e))
  let load : Fin n ⊕ g.V → ℕ := fun w => Int.toNat (((target w - tally w) / 2) % L.period)
  have load_lt : ∀ w, load w < L.period := by
    intro w
    have h0 : 0 ≤ ((target w - tally w) / 2) % (L.period : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hT.ne')
    have h1 : ((target w - tally w) / 2) % (L.period : ℤ) < L.period := Int.emod_lt_of_pos _ (by exact_mod_cast hT)
    simp only [load]
    omega
  let sel : Fin n ⊕ g.V → Option (g.E ⊕ g.E) := fun w =>
    if h : ∃ x, endPoint g.graph x = w then some h.choose else none
  let ℓ : g.E ⊕ g.E → Fin L.period := fun x =>
    if sel (endPoint g.graph x) = some x then ⟨load (endPoint g.graph x), load_lt _⟩ else ⟨0, hT⟩
  have sum_at : ∀ w, ∑ x, (if endPoint g.graph x = w then ((ℓ x).val : ℤ) else 0) =
      if ∃ x, endPoint g.graph x = w then (load w : ℤ) else 0 := by
    intro w
    by_cases hw : ∃ x, endPoint g.graph x = w
    · have hc := hw.choose_spec
      have hsel : sel w = some hw.choose := by simp only [sel, hw, dite_true]
      simp only [hw, ite_true]
      rw [Finset.sum_eq_single hw.choose]
      · simp only [hc, ite_true, ℓ, hsel]
      · intro x _ hx
        by_cases h1 : endPoint g.graph x = w
        · have : sel w ≠ some x := by
            rw [hsel]; exact fun h => hx (Option.some.inj h).symm
          simp [h1, ℓ, this]
        · simp [h1]
      · simp
    · simp only [hw, ite_false]
      refine Finset.sum_eq_zero fun x _ => ?_
      have : ¬ endPoint g.graph x = w := fun h => hw ⟨x, h⟩
      simp [this]
  have tally_zero : ∀ w, ¬ (∃ x, endPoint g.graph x = w) →
      graphTally g.graph (fun e => netCharge m (g.kind e)) w = 0 := by
    intro w hw
    simp only [graphTally]
    refine Finset.sum_eq_zero fun e _ => ?_
    have h1 : g.graph.src e ≠ w := fun h => hw ⟨.inl e, h⟩
    have h2 : g.graph.dst e ≠ w := fun h => hw ⟨.inr e, h⟩
    simp [h1, h2]
  have key : ∀ w, (∃ x, endPoint g.graph x = w) →
      physExp g (fun h => (ℓ h).val) w ≡ target w [ZMOD L.period] := by
    intro w hw
    rw [physExp_eq, sum_at]
    simp only [hw, ite_true]
    have hpw : (2 : ℤ) ∣ target w - tally w := by
      have h1 := hpar w
      have h2 := tally_modEq_hEnds g w
      exact (Int.ModEq.trans h1 h2.symm).symm.dvd
    obtain ⟨k, hk⟩ := hpw
    have hk2 : (target w - tally w) / 2 = k := by omega
    have hload : (load w : ℤ) = k % L.period := by
      simp only [load, hk2]
      exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hT.ne'))
    rw [hload]
    apply Int.ModEq.symm
    rw [Int.modEq_iff_dvd]
    refine ⟨-2 * (k / L.period), ?_⟩
    have := Int.emod_add_mul_ediv k L.period
    simp only [tally] at hk
    linear_combination -hk + 2 * this
  refine ⟨ℓ, fun p => ?_, fun v => ?_⟩
  · by_cases hw : ∃ x, endPoint g.graph x = .inl p
    · exact key _ hw
    · rw [physExp_eq, sum_at, tally_zero _ hw]
      simp [hw]
  · by_cases hw : ∃ x, endPoint g.graph x = .inr v
    · exact key _ hw
    · rcases hm : moment v with _ | d
      · rw [physExp_eq, sum_at, tally_zero _ hw]
        simp [hw]
      · exact absurd (hend v (by simp [hm])) hw

end Loads

end SymPlGH.Paper.ModulusPrinted
