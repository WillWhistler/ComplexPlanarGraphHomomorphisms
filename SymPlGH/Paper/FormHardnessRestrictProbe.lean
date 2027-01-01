module

public import SymPlGH.Structure.Rectangular.PaidLabels
public import PlanarHom.RootedCodeSemantics

/-!
# Rooted typed probes, glued at a root

A probe over a typed language is a plane graph with one root and finitely
many private vertices. Its edges carry binary labels, it has unary
occurrences, and every vertex has a tag. To glue a probe at vertex `0` of a
typed graph, identify its root with that vertex and append its private
vertices, edges, unary occurrences and tags. The glued graph is typed and
plane again, and the gluing is computed in polynomial time. Read with a fixed
colour at vertex `0`, the value of the glued graph is the value of the graph
times the rooted value of the probe at that colour (`pinned_glueRaw`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.FormHardness

open PlanarHom PlanarHom.Complexity PlanarHom.Complexity.MixedCode PlanarHom.PrescribedDomains
open PlanarHom.Complexity.PairProjectionMachines
open RootedCodeMachines (endpoint endpoint_lt)
open scoped BigOperators Classical

set_option backward.isDefEq.respectTransparency false


variable {bt ut dt : ℕ}

/-- A rooted typed plane probe: a plane graph on a root and `p` private
vertices with `m` edges, a binary label on every edge, `r` unary
occurrences, and a tag at the root and at every private vertex. -/
structure Probe (bt ut dt : ℕ) where
  p : ℕ
  m : ℕ
  graph : RootedGraph (Fin p) (Fin m)
  planar : graph.Planar
  label : Fin m → Fin bt
  r : ℕ
  mark : Fin r → (PUnit.{1} ⊕ Fin p) × Fin ut
  rootTag : Fin dt
  tag : Fin p → Fin dt

namespace Probe

variable (P : Probe bt ut dt)

/-- The tag of a vertex of the probe. -/
def tagOf : PUnit.{1} ⊕ Fin P.p → Fin dt := Sum.elim (fun _ => P.rootTag) P.tag

/-- Every edge and every unary occurrence of the probe is placed as the
typed language allows. -/
def Typed (B : Fin bt → Fin dt → Fin dt → Prop) (T : Fin ut → Fin dt → Prop) : Prop :=
  (∀ k, B (P.label k) (P.tagOf (P.graph.src k)) (P.tagOf (P.graph.dst k))) ∧
    ∀ i, T (P.mark i).2 (P.tagOf (P.mark i).1)

/-- The edges of the probe, renumbered for a host with `n` vertices. -/
def newEdges (n : ℕ) : List (ℕ × ℕ × ℕ) :=
  List.ofFn fun k => (endpoint n 0 (P.graph.src k), endpoint n 0 (P.graph.dst k), (P.label k).val)

/-- The unary occurrences of the probe, renumbered for a host with `n`
vertices. -/
def newMarks (n : ℕ) : List (ℕ × ℕ) :=
  List.ofFn fun i => (endpoint n 0 (P.mark i).1, ((P.mark i).2).val)

/-- The domain records of the private vertices, for a host with `n`
vertices. -/
def newDomains (n : ℕ) : List (ℕ × ℕ) :=
  List.ofFn fun j : Fin P.p => (endpoint n 0 (Sum.inr j : PUnit.{1} ⊕ Fin P.p), ut + (P.tag j).val)

/-- The probe glued at vertex `0` of a graph without domain records. -/
def glueRaw (g : MixedCode) : MixedCode :=
  ⟨g.vertices + P.p, g.edges ++ P.newEdges g.vertices, P.newMarks g.vertices ++ g.unaries⟩

/-- The probe glued at vertex `0` of a typed graph with its domain records. -/
def glue (g : MixedCode) : MixedCode :=
  ⟨g.vertices + P.p, g.edges ++ P.newEdges g.vertices,
    P.newMarks g.vertices ++ g.unaries ++ P.newDomains g.vertices⟩

theorem domainOccurrences_glueRaw (g : MixedCode) (δ : Fin g.vertices → Fin dt) :
    domainOccurrences (unaryTypes := ut) (P.glueRaw g) (Fin.append δ P.tag) =
      domainOccurrences (unaryTypes := ut) g δ ++ P.newDomains g.vertices := by
  unfold domainOccurrences newDomains
  change List.ofFn (fun v : Fin (g.vertices + P.p) => (v.val, ut + (Fin.append δ P.tag v).val)) = _
  rw [List.ofFn_add]
  congr 1
  · apply congrArg List.ofFn
    funext i
    exact Prod.ext rfl (congrArg (fun t : Fin dt => ut + t.val) (Fin.append_left δ P.tag i))
  · apply congrArg List.ofFn
    funext j
    exact Prod.ext rfl (congrArg (fun t : Fin dt => ut + t.val) (Fin.append_right δ P.tag j))

theorem glue_withDomains (g : MixedCode) (δ : Fin g.vertices → Fin dt) :
    P.glue (withDomains (unaryTypes := ut) g δ) =
      withDomains (unaryTypes := ut) (P.glueRaw g) (Fin.append δ P.tag) := by
  have h := P.domainOccurrences_glueRaw g δ
  unfold glue glueRaw withDomains at *
  rw [h]
  simp only [List.append_assoc]

/-- Reading an appended assignment at a renumbered probe vertex. -/
theorem append_endpoint {α : Type*} {n : ℕ} (hn : 0 < n) (σ : Fin n → α) (η : Fin P.p → α)
    (a : PUnit.{1} ⊕ Fin P.p) (h : endpoint n 0 a < n + P.p) :
    Fin.append σ η ⟨endpoint n 0 a, h⟩ = Sum.elim (fun _ => σ ⟨0, hn⟩) η a := by
  cases a with
  | inl u =>
    have e : (⟨endpoint n 0 (.inl u), h⟩ : Fin (n + P.p)) = Fin.castAdd P.p ⟨0, hn⟩ := rfl
    rw [e, Fin.append_left]
    rfl
  | inr j =>
    have e : (⟨endpoint n 0 (.inr j), h⟩ : Fin (n + P.p)) = Fin.natAdd n j := rfl
    rw [e, Fin.append_right]
    rfl

/-- Reading an appended assignment at an old vertex. -/
theorem append_old {α : Type*} {n p : ℕ} (σ : Fin n → α) (η : Fin p → α) (i : ℕ)
    (h : i < n + p) (h' : i < n) : Fin.append σ η ⟨i, h⟩ = σ ⟨i, h'⟩ := by
  have e : (⟨i, h⟩ : Fin (n + p)) = Fin.castAdd p ⟨i, h'⟩ := rfl
  rw [e, Fin.append_left]

theorem glueRaw_valid (g : MixedCode) (hg : g.Valid bt ut) (hn : 0 < g.vertices) :
    (P.glueRaw g).Valid bt ut := by
  constructor
  · intro e he
    rcases List.mem_append.mp he with he | he
    · have h := hg.1 e he
      exact ⟨h.1.trans_le (Nat.le_add_right _ _), h.2.1.trans_le (Nat.le_add_right _ _), h.2.2⟩
    · obtain ⟨k, rfl⟩ := List.mem_ofFn.mp he
      exact ⟨endpoint_lt _ _ hn _, endpoint_lt _ _ hn _, (P.label k).isLt⟩
  · intro u hu
    rcases List.mem_append.mp hu with hu | hu
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hu
      exact ⟨endpoint_lt _ _ hn _, ((P.mark i).2).isLt⟩
    · have h := hg.2 u hu
      exact ⟨h.1.trans_le (Nat.le_add_right _ _), h.2⟩

theorem glueRaw_typed {B : Fin bt → Fin dt → Fin dt → Prop} {T : Fin ut → Fin dt → Prop}
    (hP : P.Typed B T) (g : MixedCode) (hg : g.Valid bt ut) (hn : 0 < g.vertices)
    (δ : Fin g.vertices → Fin dt) (ht : PrescribedDomains.Typed B T g hg δ)
    (hroot : δ ⟨0, hn⟩ = P.rootTag) :
    PrescribedDomains.Typed B T (P.glueRaw g) (P.glueRaw_valid g hg hn) (Fin.append δ P.tag) := by
  have tags (a : PUnit.{1} ⊕ Fin P.p) (h : endpoint g.vertices 0 a < g.vertices + P.p) :
      Fin.append δ P.tag ⟨endpoint g.vertices 0 a, h⟩ = P.tagOf a := by
    rw [P.append_endpoint hn]
    cases a with
    | inl u => exact hroot
    | inr j => rfl
  constructor
  · intro e he
    rcases List.mem_append.mp he with old | new
    · have h := hg.1 e old
      rw [append_old δ P.tag e.1 _ h.1, append_old δ P.tag e.2.1 _ h.2.1]
      exact ht.1 e old
    · obtain ⟨k, rfl⟩ := List.mem_ofFn.mp new
      dsimp only
      rw [tags, tags]
      exact hP.1 k
  · intro u hu
    rcases List.mem_append.mp hu with new | old
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp new
      dsimp only
      rw [tags]
      exact hP.2 i
    · have h := hg.2 u old
      rw [append_old δ P.tag u.1 _ h.1]
      exact ht.2 u old

theorem glueRaw_planar (g : MixedCode) (hg : g.Valid bt ut) (plane : g.underlying.PlanarValid)
    (hn : 0 < g.vertices) : (P.glueRaw g).underlying.PlanarValid := by
  have wider : g.Valid (bt + 1) ut :=
    ⟨fun e he => let h := hg.1 e he; ⟨h.1, h.2.1, Nat.lt_succ_of_lt h.2.2⟩, hg.2⟩
  have attached := RootedCodeMachines.attach_planarValid P.graph P.planar bt g ⟨wider, plane⟩
    ⟨0, hn⟩ (Nat.lt_succ_self bt)
  have same : (P.glueRaw g).underlying = (RootedCodeMachines.attach P.graph bt
    (0, g)).underlying := by
    simp only [glueRaw, RootedCodeMachines.attach, underlying, newEdges,
      RootedCodeMachines.newEdges, List.map_append, List.map_ofFn]
    rfl
  rw [same]
  exact attached.2

/-! ### Values -/

variable {C K : Type} [Fintype C] [Field K]

/-- The weight of one assignment of a graph without domain records, with
the domains of its tags. -/
def term (g : MixedCode) (M : Fin bt → Matrix C C K) (U : Fin ut → C → K) (D : Fin dt → Set C)
    (δ : Fin g.vertices → Fin dt) (σ : Fin g.vertices → C) : K :=
  if Allowed D δ σ then
    (g.edges.map (binaryValue g.vertices bt M σ)).prod *
      (g.unaries.map (unaryValue g.vertices ut U σ)).prod
  else 0

/-- The sum of the weights, each multiplied by `φ` at the colour of vertex
`0`. With `φ` the indicator of a colour it is the value pinned there. -/
def pinned (g : MixedCode) (hn : 0 < g.vertices) (M : Fin bt → Matrix C C K) (U : Fin ut → C → K)
    (D : Fin dt → Set C) (δ : Fin g.vertices → Fin dt) (φ : C → K) : K :=
  ∑ σ : Fin g.vertices → C, φ (σ ⟨0, hn⟩) * term g M U D δ σ

theorem evaluateRestricted_eq_pinned (g : MixedCode) (hg : g.Valid bt ut) (hn : 0 < g.vertices)
    (M : Fin bt → Matrix C C K) (U : Fin ut → C → K) (D : Fin dt → Set C)
    (δ : Fin g.vertices → Fin dt) :
    evaluateRestricted g hg M U (fun _ => 1) D δ = pinned g hn M U D δ (fun _ => 1) := by
  unfold evaluateRestricted pinned term
  apply Finset.sum_congr rfl
  intro σ _
  split <;> simp

/-- The weight of a probe at a colour `a` of its root and an assignment `η`
of its private vertices; the root carries no domain indicator. -/
def weightAt (M : Fin bt → Matrix C C K) (U : Fin ut → C → K) (D : Fin dt → Set C) (a : C)
    (η : Fin P.p → C) : K :=
  (∏ j, indicator (D (P.tag j)) (η j)) *
    (∏ k, M (P.label k) (Sum.elim (fun _ => a) η (P.graph.src k))
      (Sum.elim (fun _ => a) η (P.graph.dst k))) *
    ∏ i, U (P.mark i).2 (Sum.elim (fun _ => a) η (P.mark i).1)

/-- The rooted value of a probe at a colour of its root. -/
def rootedValue (M : Fin bt → Matrix C C K) (U : Fin ut → C → K) (D : Fin dt → Set C) (a : C) : K :=
  ∑ η : Fin P.p → C, P.weightAt M U D a η

omit [Fintype C] in
private theorem allowed_append {n : ℕ} (D : Fin dt → Set C) (δ : Fin n → Fin dt)
    (σ : Fin n → C) (η : Fin P.p → C) :
    Allowed D (Fin.append δ P.tag) (Fin.append σ η) ↔ Allowed D δ σ ∧ Allowed D P.tag η := by
  unfold Allowed
  rw [Fin.forall_fin_add]
  simp only [Fin.append_left, Fin.append_right]

private theorem term_append (g : MixedCode) (hg : g.Valid bt ut) (hn : 0 < g.vertices)
    (M : Fin bt → Matrix C C K) (U : Fin ut → C → K) (D : Fin dt → Set C)
    (δ : Fin g.vertices → Fin dt) (σ : Fin g.vertices → C) (η : Fin P.p → C) :
    term (P.glueRaw g) M U D (Fin.append δ P.tag) (Fin.append σ η) =
      term g M U D δ σ * P.weightAt M U D (σ ⟨0, hn⟩) η := by
  have oldEdges : (g.edges.map (binaryValue (g.vertices + P.p) bt M (Fin.append σ η))) =
      g.edges.map (binaryValue g.vertices bt M σ) := by
    apply List.map_congr_left
    intro e he
    have h := hg.1 e he
    have h' : e.1 < g.vertices + P.p ∧ e.2.1 < g.vertices + P.p ∧ e.2.2 < bt :=
      ⟨h.1.trans_le (Nat.le_add_right _ _), h.2.1.trans_le (Nat.le_add_right _ _), h.2.2⟩
    simp only [binaryValue, h, h', and_self, ↓reduceDIte]
    rw [append_old σ η e.1 _ h.1, append_old σ η e.2.1 _ h.2.1]
  have newEdges' : ((P.newEdges g.vertices).map
      (binaryValue (g.vertices + P.p) bt M (Fin.append σ η))).prod =
      ∏ k, M (P.label k) (Sum.elim (fun _ => σ ⟨0, hn⟩) η (P.graph.src k))
        (Sum.elim (fun _ => σ ⟨0, hn⟩) η (P.graph.dst k)) := by
    simp only [newEdges, List.map_ofFn, List.prod_ofFn, Function.comp_apply]
    apply Finset.prod_congr rfl
    intro k _
    have h : endpoint g.vertices 0 (P.graph.src k) < g.vertices + P.p ∧
        endpoint g.vertices 0 (P.graph.dst k) < g.vertices + P.p ∧ (P.label k).val < bt :=
      ⟨endpoint_lt _ _ hn _, endpoint_lt _ _ hn _, (P.label k).isLt⟩
    simp only [binaryValue, h, and_self, ↓reduceDIte]
    rw [P.append_endpoint hn, P.append_endpoint hn]
  have oldMarks : (g.unaries.map (unaryValue (g.vertices + P.p) ut U (Fin.append σ η))) =
      g.unaries.map (unaryValue g.vertices ut U σ) := by
    apply List.map_congr_left
    intro u hu
    have h := hg.2 u hu
    have h' : u.1 < g.vertices + P.p ∧ u.2 < ut := ⟨h.1.trans_le (Nat.le_add_right _ _), h.2⟩
    simp only [unaryValue, h, h', and_self, ↓reduceDIte]
    rw [append_old σ η u.1 _ h.1]
  have newMarks' : ((P.newMarks g.vertices).map
      (unaryValue (g.vertices + P.p) ut U (Fin.append σ η))).prod =
      ∏ i, U (P.mark i).2 (Sum.elim (fun _ => σ ⟨0, hn⟩) η (P.mark i).1) := by
    simp only [newMarks, List.map_ofFn, List.prod_ofFn, Function.comp_apply]
    apply Finset.prod_congr rfl
    intro i _
    have h : endpoint g.vertices 0 (P.mark i).1 < g.vertices + P.p ∧ ((P.mark i).2).val < ut :=
      ⟨endpoint_lt _ _ hn _, ((P.mark i).2).isLt⟩
    simp only [unaryValue, h, and_self, ↓reduceDIte]
    rw [P.append_endpoint hn]
  have edges : ((P.glueRaw g).edges.map
      (binaryValue (P.glueRaw g).vertices bt M (Fin.append σ η))).prod =
      (g.edges.map (binaryValue g.vertices bt M σ)).prod *
        ∏ k, M (P.label k) (Sum.elim (fun _ => σ ⟨0, hn⟩) η (P.graph.src k))
          (Sum.elim (fun _ => σ ⟨0, hn⟩) η (P.graph.dst k)) := by
    change ((g.edges ++ P.newEdges g.vertices).map
      (binaryValue (g.vertices + P.p) bt M (Fin.append σ η))).prod = _
    rw [List.map_append, List.prod_append, oldEdges, newEdges']
  have unaries : ((P.glueRaw g).unaries.map
      (unaryValue (P.glueRaw g).vertices ut U (Fin.append σ η))).prod =
      (∏ i, U (P.mark i).2 (Sum.elim (fun _ => σ ⟨0, hn⟩) η (P.mark i).1)) *
        (g.unaries.map (unaryValue g.vertices ut U σ)).prod := by
    change ((P.newMarks g.vertices ++ g.unaries).map
      (unaryValue (g.vertices + P.p) ut U (Fin.append σ η))).prod = _
    rw [List.map_append, List.prod_append, oldMarks, newMarks']
  unfold term weightAt
  rw [edges, unaries, indicator_product, P.allowed_append D δ σ η]
  by_cases h1 : Allowed D δ σ <;> by_cases h2 : Allowed D P.tag η <;> simp [h1, h2]; ring

/-- **Gluing a probe multiplies by its rooted value.** Read with any
function `φ` of the colour of vertex `0`, the glued graph has the value of
the graph read with `φ` times the rooted value of the probe. -/
theorem pinned_glueRaw (g : MixedCode) (hg : g.Valid bt ut) (hn : 0 < g.vertices)
    (hn' : 0 < (P.glueRaw g).vertices)
    (M : Fin bt → Matrix C C K) (U : Fin ut → C → K) (D : Fin dt → Set C)
    (δ : Fin g.vertices → Fin dt) (φ : C → K) :
    pinned (P.glueRaw g) hn' M U D (Fin.append δ P.tag) φ =
      pinned g hn M U D δ (fun a => φ a * P.rootedValue M U D a) := by
  unfold pinned
  change ∑ σ : Fin (g.vertices + P.p) → C, φ (σ ⟨0, hn'⟩) *
    term (P.glueRaw g) M U D (Fin.append δ P.tag) σ = _
  rw [← (Fin.appendEquiv g.vertices P.p).sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro σ _
  have root (η : Fin P.p → C) : Fin.append σ η ⟨0, hn'⟩ = σ ⟨0, hn⟩ := append_old σ η 0 hn' hn
  change ∑ η : Fin P.p → C, φ (Fin.append σ η ⟨0, hn'⟩) *
    term (P.glueRaw g) M U D (Fin.append δ P.tag) (Fin.append σ η) = _
  simp only [root, P.term_append g hg hn]
  rw [rootedValue, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro η _
  ring

/-! ### Polynomial time -/

private theorem fp_endpointAt (a : PUnit.{1} ⊕ Fin P.p) :
    FP MixedCode.encoding BitEncoding.nat (fun g : MixedCode => endpoint g.vertices 0 a) :=
  ((fp_const MixedCode.encoding BitEncoding.nat 0).pair (fp_id MixedCode.encoding)).comp
    (RootedCodeMachines.fp_endpoint a)

/-- Gluing a fixed probe is computed in polynomial time. -/
theorem fp_glue : FP MixedCode.encoding MixedCode.encoding P.glue := by
  have hv := (MixedCode.fp_vertices.comp (UnaryPolynomialMachines.fp_offset P.p)).congr
    (fun g => Nat.add_comm P.p g.vertices)
  have edgesNew : FP MixedCode.encoding MixedCode.edgeEncoding
    (fun g => P.newEdges g.vertices) := by
    have h := FixedVectorMachines.fp_assemble MixedCode.encoding
      (BitEncoding.nat.prod (BitEncoding.nat.prod BitEncoding.nat)) P.m
      (fun g k => (endpoint g.vertices 0 (P.graph.src k), endpoint g.vertices 0 (P.graph.dst k),
        (P.label k).val))
      (fun k => (P.fp_endpointAt _).pair ((P.fp_endpointAt _).pair
        (fp_const MixedCode.encoding BitEncoding.nat _)))
    exact h.transportOutput (fun _ => rfl)
  have marksNew : FP MixedCode.encoding MixedCode.unaryEncoding
    (fun g => P.newMarks g.vertices) := by
    have h := FixedVectorMachines.fp_assemble MixedCode.encoding
      (BitEncoding.nat.prod BitEncoding.nat) P.r
      (fun g i => (endpoint g.vertices 0 (P.mark i).1, ((P.mark i).2).val))
      (fun i => (P.fp_endpointAt _).pair (fp_const MixedCode.encoding BitEncoding.nat _))
    exact h.transportOutput (fun _ => rfl)
  have domainsNew : FP MixedCode.encoding MixedCode.unaryEncoding
      (fun g => P.newDomains g.vertices) := by
    have h := FixedVectorMachines.fp_assemble MixedCode.encoding
      (BitEncoding.nat.prod BitEncoding.nat) P.p
      (fun g j => (endpoint g.vertices 0 (Sum.inr j : PUnit.{1} ⊕ Fin P.p), ut + (P.tag j).val))
      (fun j => (P.fp_endpointAt _).pair (fp_const MixedCode.encoding BitEncoding.nat _))
    exact h.transportOutput (fun _ => rfl)
  have he := (MixedCode.fp_edges.pair edgesNew).comp
    (ListMutationMachines.fp_append (BitEncoding.nat.prod (BitEncoding.nat.prod BitEncoding.nat)))
  have hfront := (marksNew.pair MixedCode.fp_unaries).comp
    (ListMutationMachines.fp_append (BitEncoding.nat.prod BitEncoding.nat))
  have hu := (hfront.pair domainsNew).comp
    (ListMutationMachines.fp_append (BitEncoding.nat.prod BitEncoding.nat))
  exact (hv.pair (he.pair hu)).transportOutput (fun _ => rfl)

end Probe

open Probe (pinned term)

/-! ### Words of probes -/

/-- A word of probes glued one after the other at vertex `0`. -/
def glueWord (w : List (Probe bt ut dt)) (g : MixedCode) : MixedCode :=
  w.foldr (fun P g => P.glue g) g

/-- A word of probes glued at vertex `0` of a graph without domain records. -/
def glueRawWord (w : List (Probe bt ut dt)) (g : MixedCode) : MixedCode :=
  w.foldr (fun P g => P.glueRaw g) g

/-- The tags of a graph with a word of probes glued at vertex `0`. -/
def wordTags : (w : List (Probe bt ut dt)) → (g : MixedCode) → (Fin g.vertices → Fin dt) →
    Fin (glueRawWord w g).vertices → Fin dt
  | [], _, δ => δ
  | P :: w, g, δ => Fin.append (wordTags w g δ) P.tag

theorem fp_glueWord (w : List (Probe bt ut dt)) :
    FP MixedCode.encoding MixedCode.encoding (glueWord w) := by
  induction w with
  | nil => exact (fp_id MixedCode.encoding).congr (fun _ => rfl)
  | cons P w ih => exact (ih.comp P.fp_glue).congr (fun _ => rfl)

theorem glueRawWord_vertices (w : List (Probe bt ut dt)) (g : MixedCode) :
    g.vertices ≤ (glueRawWord w g).vertices := by
  induction w with
  | nil => exact le_rfl
  | cons P w ih => exact ih.trans (Nat.le_add_right _ _)

theorem glueWord_withDomains (w : List (Probe bt ut dt)) (g : MixedCode)
    (δ : Fin g.vertices → Fin dt) :
    glueWord w (withDomains (unaryTypes := ut) g δ) =
      withDomains (unaryTypes := ut) (glueRawWord w g) (wordTags w g δ) := by
  induction w with
  | nil => rfl
  | cons P w ih =>
    change P.glue (glueWord w (withDomains g δ)) = _
    rw [ih]
    exact P.glue_withDomains _ _

theorem glueRawWord_valid (w : List (Probe bt ut dt)) (g : MixedCode) (hg : g.Valid bt ut)
    (hn : 0 < g.vertices) : (glueRawWord w g).Valid bt ut := by
  induction w with
  | nil => exact hg
  | cons P w ih => exact P.glueRaw_valid _ ih (hn.trans_le (glueRawWord_vertices w g))

theorem wordTags_root (w : List (Probe bt ut dt)) (g : MixedCode) (δ : Fin g.vertices → Fin dt)
    (hn : 0 < g.vertices) (hn' : 0 < (glueRawWord w g).vertices) :
    wordTags w g δ ⟨0, hn'⟩ = δ ⟨0, hn⟩ := by
  induction w with
  | nil => rfl
  | cons P w ih =>
    have hm : 0 < (glueRawWord w g).vertices := hn.trans_le (glueRawWord_vertices w g)
    change Fin.append (wordTags w g δ) P.tag ⟨0, hn'⟩ = _
    rw [Probe.append_old _ _ 0 hn' hm]
    exact ih hm

theorem glueRawWord_typed {B : Fin bt → Fin dt → Fin dt → Prop} {T : Fin ut → Fin dt → Prop}
    (w : List (Probe bt ut dt)) (g : MixedCode) (hg : g.Valid bt ut) (hn : 0 < g.vertices)
    (δ : Fin g.vertices → Fin dt) (ht : PrescribedDomains.Typed B T g hg δ)
    (hw : ∀ P ∈ w, P.Typed B T ∧ P.rootTag = δ ⟨0, hn⟩) :
    PrescribedDomains.Typed B T (glueRawWord w g) (glueRawWord_valid w g hg hn)
      (wordTags w g δ) := by
  induction w with
  | nil => exact ht
  | cons P w ih =>
    have hm : 0 < (glueRawWord w g).vertices := hn.trans_le (glueRawWord_vertices w g)
    have here := hw P List.mem_cons_self
    exact P.glueRaw_typed here.1 _ _ hm _ (ih (fun Q hQ => hw Q (List.mem_cons_of_mem _ hQ)))
      ((wordTags_root w g δ hn hm).trans here.2.symm)

theorem glueRawWord_planar (w : List (Probe bt ut dt)) (g : MixedCode) (hg : g.Valid bt ut)
    (plane : g.underlying.PlanarValid) (hn : 0 < g.vertices) :
    (glueRawWord w g).underlying.PlanarValid := by
  induction w with
  | nil => exact plane
  | cons P w ih =>
    exact P.glueRaw_planar _ (glueRawWord_valid w g hg hn) ih
      (hn.trans_le (glueRawWord_vertices w g))

/-- A typed graph with a word of typed probes glued at its vertex `0`, all
probes rooted at the tag of that vertex, is again a typed plane input. -/
theorem encodedGraph_glueWord {B : Fin bt → Fin dt → Fin dt → Prop} {T : Fin ut → Fin dt → Prop}
    (w : List (Probe bt ut dt)) (g : MixedCode) (hg : g.Valid bt ut) (hn : 0 < g.vertices)
    (δ : Fin g.vertices → Fin dt) (ht : PrescribedDomains.Typed B T g hg δ)
    (plane : g.underlying.PlanarValid)
    (hw : ∀ P ∈ w, P.Typed B T ∧ P.rootTag = δ ⟨0, hn⟩) :
    EncodedGraph B T (glueWord w (withDomains (unaryTypes := ut) g δ)) := by
  rw [glueWord_withDomains]
  exact encodedInput_encode_withDomains (glueRawWord_typed w g hg hn δ ht hw)
    (glueRawWord_planar w g hg plane hn)

variable {C K : Type} [Fintype C] [Field K]

/-- **A word of probes multiplies by its rooted values.** -/
theorem pinned_glueRawWord (w : List (Probe bt ut dt)) (g : MixedCode) (hg : g.Valid bt ut)
    (hn : 0 < g.vertices) (hn' : 0 < (glueRawWord w g).vertices)
    (M : Fin bt → Matrix C C K) (U : Fin ut → C → K) (D : Fin dt → Set C)
    (δ : Fin g.vertices → Fin dt) (φ : C → K) :
    pinned (glueRawWord w g) hn' M U D (wordTags w g δ) φ =
      pinned g hn M U D δ (fun a => φ a * (w.map fun P => P.rootedValue M U D a).prod) := by
  induction w generalizing φ with
  | nil => simp [pinned]; rfl
  | cons P w ih =>
    have hm : 0 < (glueRawWord w g).vertices := hn.trans_le (glueRawWord_vertices w g)
    change pinned (P.glueRaw (glueRawWord w g)) hn' M U D (Fin.append (wordTags w g δ) P.tag) φ = _
    rw [P.pinned_glueRaw _ (glueRawWord_valid w g hg hn) hm, ih hm]
    unfold pinned
    apply Finset.sum_congr rfl
    intro σ _
    simp only [List.map_cons, List.prod_cons]
    ring

end SymPlGH.Paper.FormHardness
