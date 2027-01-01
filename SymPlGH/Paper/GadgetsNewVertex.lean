module

public import SymPlGH.Paper.GadgetsBundles
public import SymPlGH.Problem.BoundaryRibbonInsertion

/-!
# A moment at a new vertex

Let `v` be a terminal of a plane gadget and `j ≥ 1`. Add a new vertex `v'`
and `j` equality paths from `v'` to `v`, each an edge from `v'` to a middle
vertex and a conjugate edge (`ℓ - 1` parallel edges) from the middle vertex to
`v` (Section 6). The result is again a plane
gadget with the same terminals (`newVertex_drawing`); the degree of `v` grows
by `j (ℓ - 1)` and the other degrees are unchanged; and the value on twin
classes is multiplied by `(m t) ^ j μ_{a_v}(j)` (`classValue_newVertex`): the
paths force the class of `v'` to be that of `v`, and `v'` has degree `j`.

The construction is an instance of attaching a rooted graph at a terminal
(`attachAt`), which keeps a terminal drawing by the rooted attachment of the
library; the rooted graph of the `j` paths (`thetaGraph`) is drawn by inserting
an equality path into each of `j` parallel edges.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH.FiniteType
open scoped BigOperators

/-! ### Attaching a rooted graph at a terminal -/

section Attach

variable {n : ℕ} {V E W F : Type}

/-- A vertex of the host, in the attached graph. -/
def hostVertex : Fin n ⊕ V → Fin n ⊕ (V ⊕ W) := Sum.elim Sum.inl (fun v => .inr (.inl v))

/-- A vertex of the rooted graph, in the attached graph: the root is the
vertex `r` of the host. -/
def rootedVertex (r : Fin n ⊕ V) : PUnit.{1} ⊕ W → Fin n ⊕ (V ⊕ W) :=
  Sum.elim (fun _ => hostVertex r) (fun w => .inr (.inr w))

/-- **Attaching a rooted graph at a vertex**: the root of `H` is identified
with the vertex `r` of `G` (a terminal or an inner vertex); every other vertex
of `H` is a new inner vertex. -/
def attachAt (G : MultiGraph (Fin n ⊕ V) E) (r : Fin n ⊕ V) (H : MultiGraph (PUnit.{1} ⊕ W) F) :
    MultiGraph (Fin n ⊕ (V ⊕ W)) (E ⊕ F) where
  src := Sum.elim (fun e => hostVertex (G.src e)) (fun f => rootedVertex r (H.src f))
  dst := Sum.elim (fun e => hostVertex (G.dst e)) (fun f => rootedVertex r (H.dst f))

theorem hostVertex_ne_inr_inr (u : Fin n ⊕ V) (w : W) : hostVertex u ≠ .inr (.inr w) := by
  rcases u with _ | _ <;> simp [hostVertex]

theorem rootedVertex_eq_host (r : Fin n ⊕ V) (u : PUnit.{1} ⊕ W) (x : Fin n ⊕ V) :
    rootedVertex r u = hostVertex x ↔ u = .inl PUnit.unit ∧ r = x := by
  rcases u with _ | _
  · rcases r with _ | _ <;> rcases x with _ | _ <;> simp [rootedVertex, hostVertex]
  · rcases x with _ | _ <;> simp [rootedVertex, hostVertex]

theorem rootedVertex_eq_inr_inr (r : Fin n ⊕ V) (u : PUnit.{1} ⊕ W) (w : W) :
    rootedVertex r u = .inr (.inr w) ↔ u = .inr w := by
  rcases u with _ | _
  · simp only [rootedVertex, Sum.elim_inl, reduceCtorEq, iff_false]
    exact hostVertex_ne_inr_inr r w
  · simp [rootedVertex]

variable [Fintype E] [Fintype F]

open scoped Classical in
/-- The vertices of the host keep their degrees, except the root vertex `r`,
which gains the degree of the root of `H`. -/
theorem vertexDegree_attachAt_host (G : MultiGraph (Fin n ⊕ V) E) (r : Fin n ⊕ V)
    (H : MultiGraph (PUnit.{1} ⊕ W) F) (x : Fin n ⊕ V) :
    vertexDegree (attachAt G r H) (hostVertex x) =
      vertexDegree G x + if r = x then vertexDegree H (.inl PUnit.unit) else 0 := by
  classical
  have hh : ∀ u, hostVertex (W := W) u = hostVertex x ↔ u = x := fun u => by
    rcases u with _ | _ <;> rcases x with _ | _ <;> simp [hostVertex]
  rw [vertexDegree_eq_sum, Fintype.sum_sum_type]
  simp only [attachAt, Sum.elim_inl, Sum.elim_inr]
  congr 1
  · rw [vertexDegree_eq_sum]
    exact Finset.sum_congr rfl fun e _ => by
      congr 1 <;> exact if_congr (hh _) rfl rfl
  · by_cases h : r = x
    · rw [ite_eq_left h, vertexDegree_eq_sum]
      exact Finset.sum_congr rfl fun f _ => by
        congr 1 <;> exact if_congr (by rw [rootedVertex_eq_host]; simp [h]) rfl rfl
    · rw [ite_eq_right h]
      refine Finset.sum_eq_zero fun f _ => ?_
      split_ifs <;> simp_all [rootedVertex_eq_host]

open scoped Classical in
/-- The new inner vertices have their degrees in the rooted graph. -/
theorem vertexDegree_attachAt_rooted (G : MultiGraph (Fin n ⊕ V) E) (r : Fin n ⊕ V)
    (H : MultiGraph (PUnit.{1} ⊕ W) F) (w : W) :
    vertexDegree (attachAt G r H) (.inr (.inr w)) = vertexDegree H (.inr w) := by
  classical
  rw [vertexDegree_eq_sum, Fintype.sum_sum_type, vertexDegree_eq_sum]
  simp only [attachAt, Sum.elim_inl, Sum.elim_inr]
  rw [Finset.sum_eq_zero fun e _ => by
    split_ifs <;> simp_all [hostVertex_ne_inr_inr], zero_add]
  exact Finset.sum_congr rfl fun f _ => by
    congr 1 <;> exact if_congr (rootedVertex_eq_inr_inr r _ w) rfl rfl

open scoped Classical in
theorem vertexDegree_attachAt_terminal (G : MultiGraph (Fin n ⊕ V) E) (r : Fin n ⊕ V)
    (H : MultiGraph (PUnit.{1} ⊕ W) F) (j : Fin n) :
    vertexDegree (attachAt G r H) (.inl j) =
      vertexDegree G (.inl j) + if r = .inl j then vertexDegree H (.inl PUnit.unit) else 0 :=
  vertexDegree_attachAt_host G r H (.inl j)

open scoped Classical in
theorem vertexDegree_attachAt_inner (G : MultiGraph (Fin n ⊕ V) E) (r : Fin n ⊕ V)
    (H : MultiGraph (PUnit.{1} ⊕ W) F) (v : V) :
    vertexDegree (attachAt G r H) (.inr (.inl v)) =
      vertexDegree G (.inr v) + if r = .inr v then vertexDegree H (.inl PUnit.unit) else 0 :=
  vertexDegree_attachAt_host G r H (.inr v)

theorem sum_sumArrow_split {C R : Type} [Fintype C] [AddCommMonoid R] [Fintype V] [Fintype W]
    {i : Fintype (V ⊕ W → C)} {iV : Fintype (V → C)} {iW : Fintype (W → C)}
    (f : (V ⊕ W → C) → R) :
    @Finset.sum _ _ _ (@Finset.univ _ i) f =
      @Finset.sum _ _ _ (@Finset.univ _ iV) fun a =>
        @Finset.sum _ _ _ (@Finset.univ _ iW) fun b => f (Sum.elim a b) := by
  classical
  have e1 : @Finset.univ _ i = Finset.univ := congrArg (@Finset.univ _) (Subsingleton.elim _ _)
  have e2 : @Finset.univ _ iV = Finset.univ := congrArg (@Finset.univ _) (Subsingleton.elim _ _)
  have e3 : @Finset.univ _ iW = Finset.univ := congrArg (@Finset.univ _) (Subsingleton.elim _ _)
  rw [e1, e2, e3, ← (Equiv.sumArrowEquivProdArrow V W C).symm.sum_comp, Fintype.sum_prod_type]
  rfl

theorem elim_hostVertex {C : Type} (x : Fin n → C) (a : V → C) (b : W → C) (u : Fin n ⊕ V) :
    Sum.elim x (Sum.elim a b) (hostVertex u) = Sum.elim x a u := by
  rcases u with _ | _ <;> rfl

theorem elim_rootedVertex {C : Type} (x : Fin n → C) (a : V → C) (b : W → C) (r : Fin n ⊕ V)
    (u : PUnit.{1} ⊕ W) :
    Sum.elim x (Sum.elim a b) (rootedVertex r u) = Sum.elim (fun _ => Sum.elim x a r) b u := by
  rcases u with _ | _
  · exact elim_hostVertex x a b r
  · rfl

namespace TwinnedHadamard

variable {q : ℕ} {M : Fin q → Fin q → Qbar} (T : TwinnedHadamard M)

open scoped Classical in
/-- The value on twin classes of a rooted graph, as a function of the index
`b` of its root: the root is summed over nothing and carries no moment. -/
def rootedClassValue [Fintype W] (H : MultiGraph (PUnit.{1} ⊕ W) F) (b : Fin T.order) : Qbar :=
  ∑ γ : W → Fin T.order, (∏ w, T.moment (γ w) (vertexDegree H (.inr w))) *
    ∏ f, T.core (Sum.elim (fun _ => b) γ (H.src f)) (Sum.elim (fun _ => b) γ (H.dst f))

open scoped Classical in
/-- **The value on twin classes of an attached graph**: the summand of the
host at indices `β` of its inner vertices gains the factor of the rooted graph
at the index of the root vertex `r`, and the degrees are those of the attached
graph. -/
theorem classValue_attachAt [Fintype V] [Fintype W] (G : MultiGraph (Fin n ⊕ V) E)
    (r : Fin n ⊕ V) (H : MultiGraph (PUnit.{1} ⊕ W) F) (α : Fin n → Fin T.order) :
    T.classValue (attachAt G r H) α =
      ∑ β : V → Fin T.order,
        (∏ v, T.moment (β v) (vertexDegree (attachAt G r H) (.inr (.inl v)))) *
        T.rootedClassValue H (Sum.elim α β r) *
        ∏ e, T.core (Sum.elim α β (G.src e)) (Sum.elim α β (G.dst e)) := by
  classical
  unfold classValue rootedClassValue
  rw [sum_sumArrow_split]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
  simp only [vertexDegree_attachAt_rooted]
  simp only [attachAt, Sum.elim_inl, Sum.elim_inr, elim_hostVertex, elim_rootedVertex]
  ring

open scoped Classical in
/-- **Attaching at a terminal** multiplies the value on twin classes by the
value of the rooted graph at the class of the terminal. -/
theorem classValue_attachAt_terminal [Fintype V] [Fintype W] (G : MultiGraph (Fin n ⊕ V) E)
    (i : Fin n) (H : MultiGraph (PUnit.{1} ⊕ W) F) (α : Fin n → Fin T.order) :
    T.classValue (attachAt G (.inl i) H) α = T.classValue G α * T.rootedClassValue H (α i) := by
  rw [classValue_attachAt, classValue, Finset.sum_mul]
  refine Finset.sum_congr rfl fun β _ => ?_
  simp only [vertexDegree_attachAt_inner, reduceCtorEq, ↓reduceIte, add_zero, Sum.elim_inl]
  ring

end TwinnedHadamard

/-- The vertices of the host with the attached rooted graph, regrouped. -/
theorem hostVertex_eq_assoc (u : Fin n ⊕ V) :
    hostVertex (W := W) u = Equiv.sumAssoc (Fin n) V W (.inl u) := by
  rcases u with _ | _ <;> rfl

theorem rootedVertex_eq_assoc (r : Fin n ⊕ V) (u : PUnit.{1} ⊕ W) :
    rootedVertex r u =
      Equiv.sumAssoc (Fin n) V W (PlanarHom.MultiGraph.attachRootedVertex r u) := by
  rcases u with _ | _
  · exact hostVertex_eq_assoc r
  · rfl

/-- The library's rooted attachment at the terminal, with its vertices
regrouped, is the attached graph. -/
def attachAtEquiv (G : MultiGraph (Fin n ⊕ V) E) (r : Fin n ⊕ V)
    (H : MultiGraph (PUnit.{1} ⊕ W) F) :
    PlanarHom.MultiGraph.IncidenceEquiv
      ((toLibGraph G).attachRooted (toLibGraph H) r) (toLibGraph (attachAt G r H)) where
  vertex := Equiv.sumAssoc (Fin n) V W
  edge := Equiv.refl _
  src_eq := by
    rintro (e | f)
    · exact hostVertex_eq_assoc (G.src e)
    · exact rootedVertex_eq_assoc r (H.src f)
  dst_eq := by
    rintro (e | f)
    · exact hostVertex_eq_assoc (G.dst e)
    · exact rootedVertex_eq_assoc r (H.dst f)

omit [Fintype F] in
/-- **An attached graph keeps a terminal drawing**, when the rooted graph has
a drawing in the upper half-plane with its root on the axis. -/
theorem attachAt_drawing [Finite V] [Finite W] (G : MultiGraph (Fin n ⊕ V) E) (r : Fin n ⊕ V)
    (H : MultiGraph (PUnit.{1} ⊕ W) F) (hG : Nonempty (TerminalDrawing G))
    (hH : Nonempty (SymPlGH.OrderedBoundaryDrawing (SymPlGH.rootedPortGraph (toLibGraph H)))) :
    Nonempty (TerminalDrawing (attachAt G r H)) := by
  obtain ⟨d⟩ := hG
  obtain ⟨u⟩ := hH
  let D := d.toOrdered
  let ports : Fin n ↪ Fin n ⊕ V := ⟨Sum.inl, Sum.inl_injective⟩
  let P : SymPlGH.OrderedPortDrawing (toLibGraph G) ports :=
    { drawing := D.drawing
      nonnegative := by
        rintro (j | v)
        · exact (D.boundaryAxis j).ge
        · exact (D.privateVertices v).le
      curves := D.privateCurves
      axis := D.boundaryAxis
      order := D.boundaryOrder }
  obtain ⟨Q⟩ := P.nonempty_attachRooted r u
  let R := Q.transport (attachAtEquiv G r H)
  exact ⟨TerminalDrawing.ofOrdered
    (SymPlGH.OrderedBoundaryDrawing.ofNonnegative R.drawing R.nonnegative R.curves
      (fun j => R.axis j) (fun a b h => R.order h))⟩

end Attach

/-! ### The rooted graph of `j` equality paths -/

section Theta

/-- **`j` equality paths from a new vertex to the root**: the new vertex
`inr (inl ())` is joined to `j` middle vertices `inr (inr k)` by one edge each,
and each middle vertex to the root by `ℓ - 1` parallel edges. -/
def thetaGraph (j ℓ : ℕ) : MultiGraph (PUnit.{1} ⊕ (Unit ⊕ Fin j))
    (Fin j ⊕ (Fin j × Fin (ℓ - 1))) where
  src := Sum.elim (fun _ => .inr (.inl ())) (fun p => .inr (.inr p.1))
  dst := Sum.elim (fun k => .inr (.inr k)) (fun _ => .inl PUnit.unit)

theorem vertexDegree_thetaGraph_root (j ℓ : ℕ) :
    vertexDegree (thetaGraph j ℓ) (.inl PUnit.unit) = j * (ℓ - 1) := by
  classical
  simp [vertexDegree_eq_sum, thetaGraph, Fintype.sum_sum_type]

theorem vertexDegree_thetaGraph_new (j ℓ : ℕ) (u : Unit) :
    vertexDegree (thetaGraph j ℓ) (.inr (.inl u)) = j := by
  classical
  simp [vertexDegree_eq_sum, thetaGraph, Fintype.sum_sum_type]

theorem vertexDegree_thetaGraph_middle (j ℓ : ℕ) (k : Fin j) :
    vertexDegree (thetaGraph j ℓ) (.inr (.inr k)) = 1 + (ℓ - 1) := by
  classical
  rw [vertexDegree_eq_sum, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp [thetaGraph, Finset.sum_ite_eq']

/-- The vertices of `j` equality paths inserted into `j` parallel edges, as
the vertices of `thetaGraph`. -/
def thetaVertexEquiv (j ℓ : ℕ) :
    (Fin 2 ⊕ Empty) ⊕ (Σ _ : Fin j, (equalityPathGad ℓ).I) ≃ PUnit.{1} ⊕ (Unit ⊕ Fin j) where
  toFun
    | .inl (.inl t) => if t = 0 then .inr (.inl ()) else .inl PUnit.unit
    | .inl (.inr e) => e.elim
    | .inr ⟨k, .inl _⟩ => .inr (.inr k)
    | .inr ⟨_, .inr (.inl e)⟩ => e.elim
    | .inr ⟨_, .inr (.inr e)⟩ => e.elim
  invFun
    | .inl _ => .inl (.inl 1)
    | .inr (.inl _) => .inl (.inl 0)
    | .inr (.inr k) => .inr ⟨k, .inl PUnit.unit⟩
  left_inv := by
    rintro ((t | e) | ⟨k, u | e | e⟩)
    · fin_cases t <;> rfl
    · exact e.elim
    · rfl
    · exact e.elim
    · exact e.elim
  right_inv := by
    rintro (u | u | k) <;> rfl

/-- The edges of `j` equality paths inserted into `j` parallel edges, as the
edges of `thetaGraph`. -/
def thetaEdgeEquiv (j ℓ : ℕ) :
    (Σ _ : Fin j, (equalityPathGad ℓ).E) ≃ Fin j ⊕ (Fin j × Fin (ℓ - 1)) where
  toFun
    | ⟨k, .inl _⟩ => .inl k
    | ⟨k, .inr r⟩ => .inr (k, r)
  invFun
    | .inl k => ⟨k, .inl 0⟩
    | .inr p => ⟨p.1, .inr p.2⟩
  left_inv := by
    rintro ⟨k, f | r⟩
    · rw [Subsingleton.elim f 0]
    · rfl
  right_inv := by
    rintro (k | p) <;> rfl

/-- Inserting an equality path into each of `j` parallel edges gives
`thetaGraph`. -/
def thetaEquiv (j ℓ : ℕ) :
    PlanarHom.MultiGraph.IncidenceEquiv
      ((Gad.edges j).toGraph.insertFamily fun _ => (equalityPathGad ℓ).G)
      (toLibGraph (thetaGraph j ℓ)) where
  vertex := thetaVertexEquiv j ℓ
  edge := thetaEdgeEquiv j ℓ
  src_eq := by
    rintro ⟨k, f | r⟩ <;> rfl
  dst_eq := by
    rintro ⟨k, f | r⟩ <;> rfl

/-- **The `j` equality paths are drawn in the upper half-plane with the root
on the axis.** -/
theorem thetaGraph_drawing (j ℓ : ℕ) :
    Nonempty (SymPlGH.OrderedBoundaryDrawing
      (SymPlGH.rootedPortGraph (toLibGraph (thetaGraph j ℓ)))) := by
  obtain ⟨D⟩ := Gad.toGraph_drawing (Gad.edges j)
  have nonneg : ∀ v, 0 ≤ (D.drawing.point v).2 := by
    rintro (t | e)
    · exact (D.boundaryAxis t).ge
    · exact e.elim
  obtain ⟨out, same, inner, curves⟩ :=
    D.drawing.exists_insertFamilyDrawing_upperHalfPlane nonneg D.privateCurves
      (K := fun _ : Fin j => (equalityPathGad ℓ).G)
      (fun _ => Classical.choice (equalityPathGad ℓ).plane.exists_stripDrawing)
  have all : ∀ v, 0 ≤ (out.point v).2 := by
    rintro (v | w)
    · rw [same]
      exact nonneg v
    · exact (inner w).le
  have root : (out.point (.inl (.inl 1))).2 = 0 := by
    rw [same]
    exact D.boundaryAxis 1
  let R := out.transport ((thetaEquiv j ℓ).trans (SymPlGH.rootedPortEquiv _))
  exact ⟨SymPlGH.OrderedBoundaryDrawing.ofNonnegative R (fun v => all _)
    (fun f t ht => curves _ t ht)
    (fun p => by rw [Subsingleton.elim p 0]; exact root)
    (fun a b h => (h.ne (Subsingleton.elim a b)).elim)⟩

namespace TwinnedHadamard

variable {q : ℕ} {M : Fin q → Fin q → Qbar} {T : TwinnedHadamard M}

open scoped Classical in
/-- **The value of `j` equality paths to a new vertex**: at the index `b` of
the root it is `(m t) ^ j μ_b(j)`. -/
theorem IsPeriod.rootedClassValue_thetaGraph {ℓ : ℕ} (hℓ : T.IsPeriod ℓ) {j : ℕ} (hj : 1 ≤ j)
    (b : Fin T.order) :
    T.rootedClassValue (thetaGraph j ℓ) b = (T.order * T.twinSize) ^ j * T.moment b j := by
  classical
  unfold rootedClassValue
  rw [sum_sumArrow_split (iV := inferInstance) (iW := inferInstance)]
  have hmid : ∀ d : Fin T.order, T.moment d (1 + (ℓ - 1)) = T.twinSize := fun d =>
    hℓ.moment_of_dvd d (by rw [Nat.add_sub_cancel' hℓ.pos])
  have inner : ∀ c : Fin T.order, ∑ δ : Fin j → Fin T.order,
      (∏ k, T.twinSize * (T.core c (δ k) * T.core (δ k) b ^ (ℓ - 1))) =
        (T.twinSize * if c = b then (T.order : Qbar) else 0) ^ j := by
    intro c
    rw [← Fintype.prod_sum (fun (_ : Fin j) d => (T.twinSize : Qbar) * (T.core c d *
      T.core d b ^ (ℓ - 1))), Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Finset.mul_sum]
    congr 2
    rw [← T.core_orthogonal c b]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [hℓ.core_pow_pred, T.core_symmetric d b]
  have term : ∀ (a : Unit → Fin T.order) (δ : Fin j → Fin T.order),
      (∏ w, T.moment (Sum.elim a δ w) (vertexDegree (thetaGraph j ℓ) (.inr w))) *
        ∏ f, T.core (Sum.elim (fun _ => b) (Sum.elim a δ) ((thetaGraph j ℓ).src f))
          (Sum.elim (fun _ => b) (Sum.elim a δ) ((thetaGraph j ℓ).dst f)) =
      T.moment (a default) j *
        ∏ k, T.twinSize * (T.core (a default) (δ k) * T.core (δ k) b ^ (ℓ - 1)) := by
    intro a δ
    rw [Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_prod_type]
    simp only [Fintype.prod_unique, Sum.elim_inl, Sum.elim_inr, vertexDegree_thetaGraph_new,
      vertexDegree_thetaGraph_middle, hmid, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    simp only [thetaGraph, Sum.elim_inl, Sum.elim_inr, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    ring
  simp only [term, ← Finset.mul_sum, inner]
  rw [show (∑ x : Unit → Fin T.order, T.moment (x default) j *
      (T.twinSize * if x default = b then (T.order : Qbar) else 0) ^ j) =
      ∑ c : Fin T.order, T.moment c j * (T.twinSize * if c =
        b then (T.order : Qbar) else 0) ^ j from
    Fintype.sum_equiv (Equiv.funUnique Unit (Fin T.order)) _ _ (fun _ => rfl)]
  rw [Finset.sum_eq_single b]
  · rw [ite_eq_left rfl]
    ring
  · intro c _ hc
    rw [ite_eq_right hc, mul_zero, zero_pow (by omega), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ b) h

end TwinnedHadamard

end Theta

/-! ### The new vertex -/

/-- The gadget with a new inner vertex joined to the vertex `r` by `j`
equality paths, with their conjugate edges at `r`. -/
def newVertex {n : ℕ} {V E : Type} (G : MultiGraph (Fin n ⊕ V) E) (r : Fin n ⊕ V) (j ℓ : ℕ) :=
  attachAt G r (thetaGraph j ℓ)

theorem newVertex_drawing {n : ℕ} {V E : Type} [Finite V] [Fintype E] (G : MultiGraph (Fin n ⊕ V) E)
    (hG : Nonempty (TerminalDrawing G)) (r : Fin n ⊕ V) (j ℓ : ℕ) :
    Nonempty (TerminalDrawing (newVertex G r j ℓ)) :=
  attachAt_drawing G r _ hG (thetaGraph_drawing j ℓ)

open scoped Classical in
/-- The degree of `r` grows by `j (ℓ - 1)`; the other old vertices keep their
degrees. -/
theorem vertexDegree_newVertex {n : ℕ} {V E : Type} [Fintype E] (G : MultiGraph (Fin n ⊕ V) E)
    (r : Fin n ⊕ V) (j ℓ : ℕ) (x : Fin n ⊕ V) :
    vertexDegree (newVertex G r j ℓ) (hostVertex x) =
      vertexDegree G x + if r = x then j * (ℓ - 1) else 0 := by
  rw [newVertex, vertexDegree_attachAt_host, vertexDegree_thetaGraph_root]

namespace TwinnedHadamard

variable {q : ℕ} {M : Fin q → Fin q → Qbar} {T : TwinnedHadamard M}

open scoped Classical in
/-- **A moment at a new vertex**: let `v` be a vertex of a gadget
and `j ≥ 1`; join a new inner vertex to `v` by `j` equality paths, their
conjugate edges at `v`. The value on twin classes of the new gadget is that of
the old one with the weight at `v` multiplied by `(m t) ^ j μ_{a_v}(j)`: the
summand at indices `β` of the old inner vertices gains this factor at the
index `a_v` of `v`, every old inner vertex keeps its moment, the degree of
`v` (where it carries a moment) being `j (ℓ - 1)` larger. -/
theorem IsPeriod.classValue_newVertex {ℓ : ℕ} (hℓ : T.IsPeriod ℓ) {n : ℕ} {V E : Type}
    [Fintype V] [Fintype E] (G : MultiGraph (Fin n ⊕ V) E) (r : Fin n ⊕ V) {j : ℕ} (hj : 1 ≤ j)
    (α : Fin n → Fin T.order) :
    T.classValue (newVertex G r j ℓ) α =
      ∑ β : V → Fin T.order,
        (∏ v, T.moment (β v) (vertexDegree G (.inr v) + if r = .inr v then j * (ℓ - 1) else 0)) *
        ((T.order * T.twinSize) ^ j * T.moment (Sum.elim α β r) j) *
        ∏ e, T.core (Sum.elim α β (G.src e)) (Sum.elim α β (G.dst e)) := by
  rw [newVertex, classValue_attachAt]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [hℓ.rootedClassValue_thetaGraph hj]
  simp only [vertexDegree_attachAt_inner, vertexDegree_thetaGraph_root]

/-- **A moment at a new vertex, at a terminal**: joining a new vertex to the
terminal `i` by `j ≥ 1` equality paths multiplies the value on twin classes by
`(m t) ^ j μ_{α i}(j)`. -/
theorem IsPeriod.classValue_newVertex_terminal {ℓ : ℕ} (hℓ : T.IsPeriod ℓ) {n : ℕ} {V E : Type}
    [Fintype V] [Fintype E] (G : MultiGraph (Fin n ⊕ V) E) (i : Fin n) {j : ℕ} (hj : 1 ≤ j)
    (α : Fin n → Fin T.order) :
    T.classValue (newVertex G (.inl i) j ℓ) α =
      (T.order * T.twinSize) ^ j * T.moment (α i) j * T.classValue G α := by
  rw [newVertex, classValue_attachAt_terminal, hℓ.rootedClassValue_thetaGraph hj]
  ring

end TwinnedHadamard

end SymPlGH.Paper
