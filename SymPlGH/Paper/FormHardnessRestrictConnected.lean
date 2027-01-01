module

public import SymPlGH.Paper.FormHardnessRestrictProbe
public import SymPlGH.Hardness.Ordinary.BlockRestriction

@[expose] public section

attribute [local simp] Function.swap

/-!
# Restriction to a closed set of colours, on connected inputs

Let `C` be a set of colours such that no binary label of a typed language,
at any of its placements, joins a colour of `C` to a colour outside `C`.
On a connected typed plane input, an assignment of nonzero weight then has
all its colours in `C` as soon as vertex `0` has its colour in `C`. So the
value with every tag domain cut down to `C` is the sum, over the colours
`c` of `C`, of the value pinned to `c` at vertex `0`.

The pinned values are recovered from the language itself. Two colours are
told apart by a probe if their rooted values differ. For every pair of
colours that some legal input of the same root tag tells apart, that input,
read as a probe, tells them apart. Glue words of these probes at vertex `0`
and recover the pinned values from the answers by the fixed interpolation
row of the component moments, averaging over colours that no probe tells
apart: on those the pinned values of every input agree. The probes and the
coefficients depend only on the language, not on the input. The query
reads the tag of vertex `0` and uses the probes of that tag.
-/

noncomputable section

namespace SymPlGH.Paper.FormHardness

open PlanarHom PlanarHom.Complexity PlanarHom.Complexity.MixedCode PlanarHom.PrescribedDomains
open PlanarHom.Complexity.PairProjectionMachines
open SymPlGH.Reduction.Exact
open Probe (pinned term)
open scoped BigOperators Classical

set_option backward.isDefEq.respectTransparency false


variable {bt ut dt q : ℕ} {K : Type} [Field K]

/-! ### Values read at vertex `0` of a typed code -/

/-- The weight of one assignment of a typed code, with its domain records
read through the domains `D`. -/
def codeTerm (g : MixedCode) (M : Fin bt → Matrix (Fin q) (Fin q) K) (U : Fin ut → Fin q → K)
    (D : Fin dt → Set (Fin q)) (σ : Fin g.vertices → Fin q) : K :=
  (g.edges.map (binaryValue g.vertices bt M σ)).prod *
    (g.unaries.map (unaryValue g.vertices (ut + dt) (extendedUnaries U D) σ)).prod

/-- The sum of the weights of a typed code, each multiplied by `φ` at the
colour of vertex `0`. -/
def codePinned (g : MixedCode) (M : Fin bt → Matrix (Fin q) (Fin q) K) (U : Fin ut → Fin q → K)
    (D : Fin dt → Set (Fin q)) (φ : Fin q → K) : K :=
  if h : 0 < g.vertices then ∑ σ : Fin g.vertices → Fin q, φ (σ ⟨0, h⟩) * codeTerm g M U D σ
  else 0

theorem codeTerm_withDomains (g : MixedCode) (hg : g.Valid bt ut)
    (M : Fin bt → Matrix (Fin q) (Fin q) K) (U : Fin ut → Fin q → K) (D : Fin dt → Set (Fin q))
    (δ : Fin g.vertices → Fin dt) (σ : Fin g.vertices → Fin q) :
    codeTerm (withDomains (unaryTypes := ut) g δ) M U D σ = term g M U D δ σ := by
  unfold codeTerm term withDomains
  simp only [List.map_append, List.prod_append]
  rw [originalUnaries_product g hg U D σ, domainOccurrences_product g U D δ σ, indicator_product]
  split <;> simp

theorem codePinned_withDomains (g : MixedCode) (hg : g.Valid bt ut) (hn : 0 < g.vertices)
    (M : Fin bt → Matrix (Fin q) (Fin q) K) (U : Fin ut → Fin q → K) (D : Fin dt → Set (Fin q))
    (δ : Fin g.vertices → Fin dt) (φ : Fin q → K) :
    codePinned (withDomains (unaryTypes := ut) g δ) M U D φ = pinned g hn M U D δ φ := by
  have hn' : 0 < (withDomains (unaryTypes := ut) g δ).vertices := hn
  unfold codePinned
  simp only [hn', ↓reduceDIte]
  unfold pinned
  apply Finset.sum_congr rfl
  intro σ _
  rw [codeTerm_withDomains g hg]

/-- On a valid code with at least one vertex, the library's evaluation with the domain unaries
appended is the pinned code sum. -/
theorem totalEvaluation_eq_codePinned (g : MixedCode) (hg : g.Valid bt (ut + dt))
    (hn : 0 < g.vertices) (M : Fin bt → Matrix (Fin q) (Fin q) K) (U : Fin ut → Fin q → K)
    (D : Fin dt → Set (Fin q)) :
    totalEvaluation M (extendedUnaries U D) (fun _ => 1) g = codePinned g M U D (fun _ => 1) := by
  rw [totalEvaluation_valid _ _ _ _ hg]
  unfold evaluate codePinned codeTerm
  simp [hn]

/-- A read at vertex `0` is the sum of the values pinned there. -/
theorem codePinned_eq_sum (g : MixedCode) (M : Fin bt → Matrix (Fin q) (Fin q) K)
    (U : Fin ut → Fin q → K) (D : Fin dt → Set (Fin q)) (φ : Fin q → K) :
    codePinned g M U D φ = ∑ c, φ c * codePinned g M U D (fun a => if a = c then 1 else 0) := by
  unfold codePinned
  split
  · simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro σ _
    simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq]
    simp
  · simp

/-! ### The tag of vertex `0` -/

/-- The tag of vertex `0`, read from the first domain record of a typed
code. -/
def rootTagCode (ut : ℕ) (g : MixedCode) : ℕ :=
  ((g.unaries.filter fun j => decide (ut ≤ j.2)).map fun j => j.2 - ut).headD 0

theorem rootTagCode_withDomains (g : MixedCode) (hg : g.Valid bt ut) (hn : 0 < g.vertices)
    (δ : Fin g.vertices → Fin dt) :
    rootTagCode ut (withDomains (unaryTypes := ut) g δ) = (δ ⟨0, hn⟩).val := by
  unfold rootTagCode withDomains
  dsimp only
  rw [List.filter_append]
  have ordinary : (g.unaries.filter fun j => decide (ut ≤ j.2)) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro j hj
    have small := (hg.2 j (List.mem_filter.mp hj).1).2
    have large := of_decide_eq_true (List.mem_filter.mp hj).2
    omega
  have reserved : ((domainOccurrences (unaryTypes := ut) g δ).filter fun j => decide (ut ≤ j.2)) =
      domainOccurrences (unaryTypes := ut) g δ := by
    apply List.filter_eq_self.mpr
    intro j hj
    obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hj
    exact decide_eq_true (Nat.le_add_right _ _)
  rw [ordinary, reserved, List.nil_append]
  unfold domainOccurrences
  rw [List.map_ofFn]
  rw [List.headD_eq_head?_getD, List.head?_eq_getElem?, List.getElem?_ofFn]
  simp [hn]

theorem fp_rootTagCode (ut : ℕ) : FP MixedCode.encoding BitEncoding.nat (rootTagCode ut) := by
  let N := BitEncoding.nat
  let second := fp_snd N N
  let threshold := fp_const (N.prod N) N ut
  have reserved : FP (N.prod N) BitEncoding.bool (fun j : ℕ × ℕ => decide (ut ≤ j.2)) :=
    (threshold.pair second).comp PlanarityLRRawConstraints.fp_le
  have lower : FP (N.prod N) N (fun j : ℕ × ℕ => j.2 - ut) :=
    (second.pair threshold).comp BinaryArithmetic.fp_subtraction
  exact ((MixedCode.fp_unaries.comp (ListFilterMachines.fp_filter (N.prod N) _ reserved)).comp
    (ListMapMachines.fp_map (N.prod N) N _ lower)).comp (ListDecompositionMachines.fp_headD N 0)

/-! ### Connected inputs -/

/-- A connected typed plane input with at least one vertex. -/
def ConnectedInput (B : Fin bt → Fin dt → Fin dt → Prop) (T : Fin ut → Fin dt → Prop)
    (g : MixedCode) : Prop :=
  EncodedGraph B T g ∧ (GraphComponentCode.support g).Connected ∧ 0 < g.vertices

theorem encodedGraph_unpack {B : Fin bt → Fin dt → Fin dt → Prop} {T : Fin ut → Fin dt → Prop}
    {g : MixedCode} (h : EncodedGraph B T g) :
    ∃ (g₀ : MixedCode) (hg : g₀.Valid bt ut) (δ : Fin g₀.vertices → Fin dt),
      PrescribedDomains.Typed B T g₀ hg δ ∧ g₀.underlying.PlanarValid ∧
        g = withDomains (unaryTypes := ut) g₀ δ := by
  obtain ⟨raw, valid, δ, shape, plane, issued⟩ := h
  exact ⟨raw, valid, δ, shape, plane,
    Option.some.inj ((MixedCode.encoding.decode_encode g).symm.trans issued)⟩

/-- On a connected typed graph, an assignment of nonzero weight whose colour
at vertex `0` lies in `C` has all its colours in `C`. -/
theorem colours_mem_of_root {B : Fin bt → Fin dt → Fin dt → Prop} {T : Fin ut → Fin dt → Prop}
    (M : Fin bt → Matrix (Fin q) (Fin q) K) (U : Fin ut → Fin q → K) (D : Fin dt → Set (Fin q))
    (C : Set (Fin q))
    (closed : ∀ i s t, B i s t → ∀ x ∈ D s, ∀ y ∈ D t, M i x y ≠ 0 → (x ∈ C ↔ y ∈ C))
    (g : MixedCode) (hg : g.Valid bt ut) (δ : Fin g.vertices → Fin dt)
    (ht : PrescribedDomains.Typed B T g hg δ) (conn : (GraphComponentCode.support g).Connected)
    (σ : Fin g.vertices → Fin q) (allowed : Allowed D δ σ)
    (nonzero : (g.edges.map (binaryValue g.vertices bt M σ)).prod *
      (g.unaries.map (unaryValue g.vertices ut U σ)).prod ≠ 0)
    (r : Fin g.vertices) (hr : σ r ∈ C) : ∀ v, σ v ∈ C := by
  have edge (e : ℕ × ℕ × ℕ) (he : e ∈ g.edges) :
      σ ⟨e.1, (hg.1 e he).1⟩ ∈ C ↔ σ ⟨e.2.1, (hg.1 e he).2.1⟩ ∈ C := by
    have fits := hg.1 e he
    have value : binaryValue g.vertices bt M σ e ≠ 0 := by
      intro zero
      apply nonzero
      rw [List.prod_eq_zero (List.mem_map.mpr ⟨e, he, zero⟩), zero_mul]
    simp only [binaryValue, fits, and_self, ↓reduceDIte] at value
    exact closed _ _ _ (ht.1 e he) _ (allowed _) _ (allowed _) value
  have step (u v : Fin g.vertices) (adj : (GraphComponentCode.support g).Adj u v) :
      σ u ∈ C → σ v ∈ C := by
    obtain ⟨_, e, he, ends⟩ := adj
    rcases ends with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hu : (⟨e.1, (hg.1 e he).1⟩ : Fin g.vertices) = u := Fin.ext h1
      have hv : (⟨e.2.1, (hg.1 e he).2.1⟩ : Fin g.vertices) = v := Fin.ext h2
      have := edge e he
      rw [hu, hv] at this
      exact this.mp
    · have hv : (⟨e.1, (hg.1 e he).1⟩ : Fin g.vertices) = v := Fin.ext h1
      have hu : (⟨e.2.1, (hg.1 e he).2.1⟩ : Fin g.vertices) = u := Fin.ext h2
      have := edge e he
      rw [hu, hv] at this
      exact this.mpr
  intro v
  have reach := (SimpleGraph.reachable_iff_reflTransGen r v).mp (conn.preconnected r v)
  induction reach with
  | refl => exact hr
  | tail _ adj ih => exact step _ _ adj ih

/-- With the domains cut down to a closed set `C`, the weight of an
assignment of a connected typed graph is its weight times the indicator of
`C` at vertex `0`. -/
theorem term_restrict {B : Fin bt → Fin dt → Fin dt → Prop} {T : Fin ut → Fin dt → Prop}
    (M : Fin bt → Matrix (Fin q) (Fin q) K) (U : Fin ut → Fin q → K) (D : Fin dt → Set (Fin q))
    (C : Set (Fin q))
    (closed : ∀ i s t, B i s t → ∀ x ∈ D s, ∀ y ∈ D t, M i x y ≠ 0 → (x ∈ C ↔ y ∈ C))
    (g : MixedCode) (hg : g.Valid bt ut) (hn : 0 < g.vertices) (δ : Fin g.vertices → Fin dt)
    (ht : PrescribedDomains.Typed B T g hg δ) (conn : (GraphComponentCode.support g).Connected)
    (σ : Fin g.vertices → Fin q) :
    term g M U (fun s => D s ∩ C) δ σ =
      (if σ ⟨0, hn⟩ ∈ C then 1 else 0) * term g M U D δ σ := by
  have allowedIff : Allowed (fun s => D s ∩ C) δ σ ↔ Allowed D δ σ ∧ ∀ v, σ v ∈ C := by
    simp only [Allowed, Set.mem_inter_iff, forall_and]
  unfold term
  by_cases hA : Allowed D δ σ
  · by_cases hall : ∀ v, σ v ∈ C
    · simp only [allowedIff.mpr ⟨hA, hall⟩, hA, hall _, ↓reduceIte, one_mul]
    · have hnot : ¬Allowed (fun s => D s ∩ C) δ σ := fun h => hall (allowedIff.mp h).2
      simp only [hnot, hA, ↓reduceIte]
      by_cases h0 : σ ⟨0, hn⟩ ∈ C
      · simp only [h0, ↓reduceIte, one_mul]
        by_contra hP
        exact hall (colours_mem_of_root M U D C closed g hg δ ht conn σ hA (Ne.symm hP) _ h0)
      · simp only [h0, ↓reduceIte, zero_mul]
  · have hnot : ¬Allowed (fun s => D s ∩ C) δ σ := fun h => hA (allowedIff.mp h).1
    simp only [hnot, hA, ↓reduceIte, mul_zero]

/-- **The restricted value of a connected input** is the sum of its values
pinned at vertex `0` to the colours of `C`. -/
theorem restricted_eq_codePinned {B : Fin bt → Fin dt → Fin dt → Prop} {T : Fin ut → Fin dt → Prop}
    (M : Fin bt → Matrix (Fin q) (Fin q) K) (U : Fin ut → Fin q → K) (D : Fin dt → Set (Fin q))
    (C : Set (Fin q))
    (closed : ∀ i s t, B i s t → ∀ x ∈ D s, ∀ y ∈ D t, M i x y ≠ 0 → (x ∈ C ↔ y ∈ C))
    (g : MixedCode) (input : ConnectedInput B T g) :
    totalEvaluation M (extendedUnaries U (fun s => D s ∩ C)) (fun _ => 1) g =
      codePinned g M U D (fun a => if a ∈ C then 1 else 0) := by
  obtain ⟨encoded, conn, hn⟩ := input
  obtain ⟨g₀, hg, δ, ht, _, rfl⟩ := encodedGraph_unpack encoded
  rw [totalEvaluation_valid _ _ _ _ (withDomains_valid g₀ hg δ), evaluate_withDomains g₀ hg,
    Probe.evaluateRestricted_eq_pinned g₀ hg hn, codePinned_withDomains g₀ hg hn]
  unfold pinned
  apply Finset.sum_congr rfl
  intro σ _
  rw [term_restrict M U D C closed g₀ hg hn δ ht conn σ, one_mul]

/-! ### A typed input read as a probe -/

/-- The vertices of a graph with `p + 1` vertices, with vertex `0` as the
root and the others as private vertices. -/
def rootSplit {n p : ℕ} (hp : n = p + 1) : Fin n ≃ PUnit.{1} ⊕ Fin p where
  toFun v := if h : v.val = 0 then .inl () else .inr ⟨v.val - 1, by have := v.isLt; omega⟩
  invFun := Sum.elim (fun _ => ⟨0, by omega⟩) (fun j => ⟨j.val + 1, by have := j.isLt; omega⟩)
  left_inv v := by
    by_cases h : v.val = 0
    · simp only [h, ↓reduceDIte, Sum.elim_inl]
      exact Fin.ext h.symm
    · simp only [h, ↓reduceDIte, Sum.elim_inr]
      apply Fin.ext
      simp only
      omega
  right_inv a := by
    cases a with
    | inl u => simp
    | inr j => simp

theorem rootSplit_zero {n p : ℕ} (hp : n = p + 1) (hn : 0 < n) :
    rootSplit hp ⟨0, hn⟩ = .inl () := by
  simp [rootSplit]

theorem rootSplit_symm_inl {n p : ℕ} (hp : n = p + 1) (hn : 0 < n) (u : PUnit.{1}) :
    (rootSplit hp).symm (.inl u) = ⟨0, hn⟩ := rfl

/-- A list product as a product over the positions of the list. -/
theorem list_map_prod {α M : Type*} [CommMonoid M] (l : List α) (f : α → M) :
    (l.map f).prod = ∏ i : Fin l.length, f (l.get i) := by
  conv_lhs => rw [← List.ofFn_get l]
  rw [List.map_ofFn, List.prod_ofFn]
  rfl

/-- **Every typed plane input with a vertex is a probe** rooted at its
vertex `0`: its rooted value, with the domain indicator of the root, is the
value of the input pinned at vertex `0`. -/
theorem exists_probe {B : Fin bt → Fin dt → Fin dt → Prop} {T : Fin ut → Fin dt → Prop}
    (M : Fin bt → Matrix (Fin q) (Fin q) K) (U : Fin ut → Fin q → K) (D : Fin dt → Set (Fin q))
    (g : MixedCode) (hg : g.Valid bt ut) (hn : 0 < g.vertices) (δ : Fin g.vertices → Fin dt)
    (ht : PrescribedDomains.Typed B T g hg δ) (plane : g.underlying.PlanarValid) :
    ∃ P : Probe bt ut dt, P.Typed B T ∧ P.rootTag = δ ⟨0, hn⟩ ∧
      ∀ c, indicator (D (δ ⟨0, hn⟩)) c * P.rootedValue M U D c =
        pinned g hn M U D δ (fun a => if a = c then 1 else 0) := by
  obtain ⟨p, hp⟩ : ∃ p, g.vertices = p + 1 := ⟨g.vertices - 1, by omega⟩
  let e := rootSplit hp
  let G := g.toMultiGraph hg
  let graph : RootedGraph (Fin p) (Fin g.edges.length) :=
    ⟨fun k => e (G.src k), fun k => e (G.dst k)⟩
  have planar : graph.Planar := by
    let transport : MultiGraph.IncidenceEquiv G graph :=
      { vertex := e, edge := Equiv.refl _, src_eq := fun _ => rfl, dst_eq := fun _ => rfl }
    exact transport.planar_iff.mp ((MixedCode.planarValid_iff g hg).mp ⟨hg, plane⟩)
  let P : Probe bt ut dt :=
    { p := p
      m := g.edges.length
      graph := graph
      planar := planar
      label := fun k => ⟨(g.edges.get k).2.2, (hg.1 _ (List.get_mem _ _)).2.2⟩
      r := g.unaries.length
      mark := fun i => (e ⟨(g.unaries.get i).1, (hg.2 _ (List.get_mem _ _)).1⟩,
        ⟨(g.unaries.get i).2, (hg.2 _ (List.get_mem _ _)).2⟩)
      rootTag := δ ⟨0, hn⟩
      tag := fun j => δ (e.symm (.inr j)) }
  have tagOf (a : PUnit.{1} ⊕ Fin p) : P.tagOf a = δ (e.symm a) := by
    cases a <;> rfl
  have tagOfE (v : Fin g.vertices) : P.tagOf (e v) = δ v := by
    rw [tagOf, e.symm_apply_apply]
  refine ⟨P, ⟨fun k => ?_, fun i => ?_⟩, rfl, fun c => ?_⟩
  · change B (P.label k) (P.tagOf (e (G.src k))) (P.tagOf (e (G.dst k)))
    rw [tagOfE, tagOfE]
    exact ht.1 _ (List.get_mem _ _)
  · change T (P.mark i).2 (P.tagOf (e _))
    rw [tagOfE]
    exact ht.2 _ (List.get_mem _ _)
  · let ext : (Fin p → Fin q) → Fin g.vertices → Fin q := fun η v => Sum.elim (fun _ => c) η (e v)
    have e0 : e ⟨0, hn⟩ = .inl () := rootSplit_zero hp hn
    have extRoot (η : Fin p → Fin q) : ext η ⟨0, hn⟩ = c := by
      change Sum.elim (fun _ => c) η (e ⟨0, hn⟩) = c
      rw [e0]
      rfl
    have extPrivate (η : Fin p → Fin q) (j : Fin p) : ext η (e.symm (.inr j)) = η j := by
      change Sum.elim (fun _ => c) η (e (e.symm (.inr j))) = η j
      rw [e.apply_symm_apply]
      rfl
    have allowed (η : Fin p → Fin q) :
        Allowed D δ (ext η) ↔ c ∈ D (δ ⟨0, hn⟩) ∧ Allowed D P.tag η := by
      constructor
      · intro h
        refine ⟨?_, fun j => ?_⟩
        · have := h ⟨0, hn⟩
          rwa [extRoot] at this
        · have := h (e.symm (.inr j))
          rwa [extPrivate] at this
      · rintro ⟨h0, hη⟩ v
        have back := e.symm_apply_apply v
        rcases hv : e v with u | j
        · rw [hv, rootSplit_symm_inl hp hn] at back
          subst back
          rw [extRoot]
          exact h0
        · rw [hv] at back
          rw [← back, extPrivate]
          exact hη j
    have edges (η : Fin p → Fin q) :
        (g.edges.map (binaryValue g.vertices bt M (ext η))).prod =
          ∏ k, M (P.label k) (Sum.elim (fun _ => c) η (P.graph.src k))
            (Sum.elim (fun _ => c) η (P.graph.dst k)) := by
      rw [list_map_prod]
      apply Finset.prod_congr rfl
      intro k _
      have fits := hg.1 _ (List.get_mem g.edges k)
      simp only [binaryValue, fits, and_self, ↓reduceDIte]
      rfl
    have marks (η : Fin p → Fin q) :
        (g.unaries.map (unaryValue g.vertices ut U (ext η))).prod =
          ∏ i, U (P.mark i).2 (Sum.elim (fun _ => c) η (P.mark i).1) := by
      rw [list_map_prod]
      apply Finset.prod_congr rfl
      intro i _
      have fits := hg.2 _ (List.get_mem g.unaries i)
      simp only [unaryValue, fits, and_self, ↓reduceDIte]
      rfl
    have value (η : Fin p → Fin q) :
        term g M U D δ (ext η) = indicator (D (δ ⟨0, hn⟩)) c * P.weightAt M U D c η := by
      unfold term Probe.weightAt
      rw [edges, marks, indicator_product, allowed]
      by_cases h0 : c ∈ D (δ ⟨0, hn⟩) <;> by_cases h1 : Allowed D P.tag η <;>
        simp [h0, h1, indicator]
    have restrictExt (σ : Fin g.vertices → Fin q) (hσ : σ ⟨0, hn⟩ = c) :
        ext (fun j => σ (e.symm (.inr j))) = σ := by
      funext v
      have back := e.symm_apply_apply v
      rcases hv : e v with u | j
      · rw [hv, rootSplit_symm_inl hp hn] at back
        subst back
        rw [extRoot, hσ]
      · rw [hv] at back
        rw [← back, extPrivate]
    unfold Probe.rootedValue pinned
    rw [Finset.mul_sum]
    simp only [ite_mul, one_mul, zero_mul]
    rw [← Finset.sum_filter]
    symm
    apply Finset.sum_nbij' (fun σ j => σ (e.symm (.inr j))) ext
    · intro σ _
      exact Finset.mem_univ _
    · intro η _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, extRoot η⟩
    · intro σ hσ
      exact restrictExt σ (Finset.mem_filter.mp hσ).2
    · intro η _
      funext j
      exact extPrivate η j
    · intro σ hσ
      have hσ' := (Finset.mem_filter.mp hσ).2
      rw [← value, restrictExt σ hσ']

/-! ### The probes of one root tag -/

section Tag

variable (B : Fin bt → Fin dt → Fin dt → Prop) (T : Fin ut → Fin dt → Prop)
  (M : Fin bt → Matrix (Fin q) (Fin q) K) (U : Fin ut → Fin q → K) (D : Fin dt → Set (Fin q))
  (s : Fin dt)

/-- A connected typed plane input whose vertex `0` has tag `s`. -/
def RootedInput (g : MixedCode) : Prop := ConnectedInput B T g ∧ rootTagCode ut g = s.val

/-- The values of a typed code pinned at vertex `0` to each colour. -/
def pinnedValues (g : MixedCode) (c : Fin q) : K :=
  codePinned g M U D (fun a => if a = c then 1 else 0)

/-- The pairs of colours whose pinned values differ on some input with
root tag `s`. -/
abbrev Separated : Type :=
  {pr : Fin q × Fin q // ∃ g : {g // RootedInput B T s g},
    pinnedValues M U D g.val pr.1 ≠ pinnedValues M U D g.val pr.2}

instance : Fintype (Separated B T M U D s) := Fintype.ofFinite _

theorem rootedInput_unpack {g : MixedCode} (h : RootedInput B T s g) :
    ∃ (g₀ : MixedCode) (hg : g₀.Valid bt ut) (hn : 0 < g₀.vertices) (δ : Fin g₀.vertices → Fin dt),
      PrescribedDomains.Typed B T g₀ hg δ ∧ g₀.underlying.PlanarValid ∧
        (GraphComponentCode.support g₀).Connected ∧ δ ⟨0, hn⟩ = s ∧
          g = withDomains (unaryTypes := ut) g₀ δ := by
  obtain ⟨⟨encoded, conn, hn⟩, tag⟩ := h
  obtain ⟨g₀, hg, δ, ht, plane, rfl⟩ := encodedGraph_unpack encoded
  refine ⟨g₀, hg, hn, δ, ht, plane, conn, Fin.ext ?_, rfl⟩
  rw [← rootTagCode_withDomains g₀ hg hn δ]
  exact tag

theorem exists_separatingProbe (pr : Separated B T M U D s) :
    ∃ P : Probe bt ut dt, P.Typed B T ∧ P.rootTag = s ∧
      ∀ c, indicator (D s) c * P.rootedValue M U D c =
        pinnedValues M U D (Classical.choose pr.property).val c := by
  obtain ⟨g₀, hg, hn, δ, ht, plane, _, root, same⟩ :=
    rootedInput_unpack B T s (Classical.choose pr.property).property
  obtain ⟨P, typed, tag, value⟩ := exists_probe M U D g₀ hg hn δ ht plane
  refine ⟨P, typed, tag.trans root, fun c => ?_⟩
  calc indicator (D s) c * P.rootedValue M U D c
      = pinned g₀ hn M U D δ (fun a => if a = c then 1 else 0) := by rw [← root]; exact value c
    _ = _ := by rw [pinnedValues, same, codePinned_withDomains g₀ hg hn]

/-- A probe chosen for a separated pair: an input of root tag `s` on
which the pinned values of the pair differ. -/
def separatingProbe (pr : Separated B T M U D s) : Probe bt ut dt :=
  Classical.choose (exists_separatingProbe B T M U D s pr)

theorem separatingProbe_spec (pr : Separated B T M U D s) :
    (separatingProbe B T M U D s pr).Typed B T ∧ (separatingProbe B T M U D s pr).rootTag = s ∧
      ∀ c, indicator (D s) c * (separatingProbe B T M U D s pr).rootedValue M U D c =
        pinnedValues M U D (Classical.choose pr.property).val c :=
  Classical.choose_spec (exists_separatingProbe B T M U D s pr)

/-- The profile of a colour: its rooted values under the separating
probes, with the domain indicator of tag `s`. -/
def profile (c : Fin q) (pr : Separated B T M U D s) : K :=
  indicator (D s) c * (separatingProbe B T M U D s pr).rootedValue M U D c

/-- Colours with equal profiles have equal pinned values on every input of
root tag `s`. -/
theorem pinnedValues_eq_of_profile (g : MixedCode) (hg : RootedInput B T s g) (i j : Fin q)
    (same : profile B T M U D s j = profile B T M U D s i) :
    pinnedValues M U D g j = pinnedValues M U D g i := by
  by_contra different
  let pr : Separated B T M U D s := ⟨(j, i), ⟨g, hg⟩, different⟩
  have read := congrFun same pr
  unfold profile at read
  rw [(separatingProbe_spec B T M U D s pr).2.2, (separatingProbe_spec B T M U D s pr).2.2] at read
  exact Classical.choose_spec pr.property read

/-- The sample grid of the moment interpolation. -/
abbrev Grid := SymPlGH.GHStatement.ComponentMomentGrid (Fin q) (Separated B T M U D s)

/-- The word of probes of one sample: every separating probe as often as
the sample says. -/
def sampleWord (t : Grid B T M U D s) : List (Probe bt ut dt) :=
  (List.ofFn fun j : Fin (Fintype.card (Separated B T M U D s)) =>
    let pr := (Fintype.equivFin (Separated B T M U D s)).symm j
    List.replicate (t pr).val (separatingProbe B T M U D s pr)).flatten

theorem sampleWord_mem (t : Grid B T M U D s) (P : Probe bt ut dt)
    (member : P ∈ sampleWord B T M U D s t) :
    ∃ pr, P = separatingProbe B T M U D s pr := by
  unfold sampleWord at member
  obtain ⟨copies, inList, inside⟩ := List.mem_flatten.mp member
  obtain ⟨index, rfl⟩ := List.mem_ofFn.mp inList
  exact ⟨_, (List.mem_replicate.mp inside).2⟩

theorem sampleWord_product (t : Grid B T M U D s) (c : Fin q) :
    ((sampleWord B T M U D s t).map fun P => P.rootedValue M U D c).prod =
      ∏ pr : Separated B T M U D s,
        (separatingProbe B T M U D s pr).rootedValue M U D c ^ (t pr).val := by
  unfold sampleWord
  simp only [List.map_flatten, List.prod_flatten, List.map_ofFn, List.prod_ofFn]
  refine Fintype.prod_equiv (Fintype.equivFin (Separated B T M U D s)).symm _ _ ?_
  intro index
  simp only [Function.comp_apply, List.map_replicate, List.prod_replicate]

theorem pinnedValues_eq_zero {g : MixedCode} (hg : RootedInput B T s g) (c : Fin q)
    (hc : c ∉ D s) : pinnedValues M U D g c = 0 := by
  obtain ⟨g₀, valid, hn, δ, _, _, _, root, rfl⟩ := rootedInput_unpack B T s hg
  rw [pinnedValues, codePinned_withDomains g₀ valid hn]
  unfold pinned
  apply Finset.sum_eq_zero
  intro σ _
  by_cases h : σ ⟨0, hn⟩ = c
  · have : ¬Allowed D δ σ := fun allowed => hc (h ▸ root ▸ allowed ⟨0, hn⟩)
    simp [term, this]
  · simp [h]

/-- **The moment of one sample.** Gluing the word of a sample at vertex `0`
of an input of root tag `s` gives the component moment of its pinned values
with the profiles. -/
theorem total_glueWord (g : MixedCode) (hg : RootedInput B T s g) (t : Grid B T M U D s) :
    totalEvaluation M (extendedUnaries U D) (fun _ => 1) (glueWord (sampleWord B T M U D s t) g) =
      SymPlGH.GHStatement.componentProbeMoment (profile B T M U D s) (pinnedValues M U D g) t := by
  have zero := pinnedValues_eq_zero B T M U D s hg
  obtain ⟨g₀, valid, hn, δ, _, _, _, root, rfl⟩ := rootedInput_unpack B T s hg
  let w := sampleWord B T M U D s t
  have hn' : 0 < (glueRawWord w g₀).vertices := hn.trans_le (glueRawWord_vertices w g₀)
  have valid' := glueRawWord_valid w g₀ valid hn
  rw [glueWord_withDomains, totalEvaluation_valid _ _ _ _ (withDomains_valid _ valid' _),
    evaluate_withDomains _ valid', Probe.evaluateRestricted_eq_pinned _ valid' hn',
    pinned_glueRawWord w g₀ valid hn hn', ← codePinned_withDomains g₀ valid hn, codePinned_eq_sum]
  unfold SymPlGH.GHStatement.componentProbeMoment
  apply Finset.sum_congr rfl
  intro c _
  rw [one_mul, sampleWord_product, mul_comm]
  change pinnedValues M U D _ c * _ = _
  by_cases hc : c ∈ D s
  · congr 1
    apply Finset.prod_congr rfl
    intro pr _
    simp [profile, indicator, hc]
  · rw [zero c hc, zero_mul, zero_mul]

variable [CharZero K]

/-- The indicator of `C` as a weight on the colours. -/
def partWeight (C : Set (Fin q)) (c : Fin q) : K := if c ∈ C then 1 else 0

/-- The order of the samples. -/
def sampleOrder : Fin (Fintype.card (Grid B T M U D s)) ≃ Grid B T M U D s :=
  (Fintype.equivFin (Grid B T M U D s)).symm

/-- The queries for an input of root tag `s`: one glued word per sample. -/
def tagQueries (g : MixedCode) : List MixedCode :=
  List.ofFn fun k => glueWord (sampleWord B T M U D s (sampleOrder B T M U D s k)) g

/-- The fixed recovery row for root tag `s`. -/
def tagRecover (C : Set (Fin q)) (answers : List K) : K :=
  SymPlGH.Hardness.Ordinary.BlockRestriction.weightedMomentRecover (profile B T M U D s)
    (partWeight C) (sampleOrder B T M U D s) answers

theorem tagRecover_correct (C : Set (Fin q)) (g : MixedCode) (hg : RootedInput B T s g) :
    tagRecover B T M U D s C
        ((tagQueries B T M U D s g).map
          (totalEvaluation M (extendedUnaries U D) (fun _ => 1))) =
      codePinned g M U D (fun a => if a ∈ C then 1 else 0) := by
  have samples : (tagQueries B T M U D s g).map
      (totalEvaluation M (extendedUnaries U D) (fun _ => 1)) =
      List.ofFn (fun k => SymPlGH.GHStatement.componentProbeMoment (profile B T M U D s)
        (pinnedValues M U D g) (sampleOrder B T M U D s k)) := by
    simp only [tagQueries, List.map_ofFn]
    exact congrArg List.ofFn (funext fun k => total_glueWord B T M U D s g hg _)
  rw [samples, tagRecover, SymPlGH.Hardness.Ordinary.BlockRestriction.weightedMomentRecover_ofFn
    _ _ _ _ (fun i j same => pinnedValues_eq_of_profile B T M U D s g hg i j same),
    codePinned_eq_sum]
  rfl

end Tag

/-! ### Choosing the probes by the tag of vertex `0` -/

/-- The value of `f` at the first tag of the list that the key names. -/
def pickTag {α β : Type} (key : α → ℕ) (f : Fin dt → α → β) (d : β) :
    List (Fin dt) → α → β
  | [], _ => d
  | s :: rest, a => if key a = s.val then f s a else pickTag key f d rest a

theorem pickTag_eq {α β : Type} (key : α → ℕ) (f : Fin dt → α → β) (d : β) (a : α) (s : Fin dt)
    (hs : key a = s.val) : ∀ l : List (Fin dt), s ∈ l → pickTag key f d l a = f s a := by
  intro l member
  induction l with
  | nil => exact absurd member List.not_mem_nil
  | cons s' rest ih =>
    unfold pickTag
    by_cases h : key a = s'.val
    · have : s' = s := Fin.ext (h.symm.trans hs)
      subst this
      simp [h]
    · simp only [h, ↓reduceIte]
      rcases List.mem_cons.mp member with same | inner
      · exact absurd (same ▸ hs) h
      · exact ih inner

theorem fp_pickTag {α β : Type} {ea : PlanarHom.Complexity.BitEncoding α}
    {eb : PlanarHom.Complexity.BitEncoding β} (key : α → ℕ)
    (f : Fin dt → α → β) (d : β) (hkey : FP ea PlanarHom.Complexity.BitEncoding.nat key)
    (hf : ∀ s, FP ea eb (f s)) :
    ∀ l : List (Fin dt), FP ea eb (pickTag key f d l) := by
  intro l
  induction l with
  | nil => exact (fp_const ea eb d).congr (fun _ => rfl)
  | cons s rest ih =>
    have test : FP ea PlanarHom.Complexity.BitEncoding.bool (fun a => decide (key a = s.val)) :=
      (hkey.pair (fp_const ea PlanarHom.Complexity.BitEncoding.nat s.val)).comp
        NatListSumMachines.fp_equal
    exact (FP.ite test (hf s) ih).congr (fun _ => rfl)

/-! ### The connected query -/

section Query

variable {dimension : ℕ} [Algebra ℚ K]

/-- **Restriction to a closed set of colours, on connected inputs.** Let `C`
be a set of colours such that no binary label of the typed language, at any
of its placements, joins a colour of `C` to a colour outside `C`. Then the
value of a connected typed plane input with every tag domain cut down to
`C` is computed by one costed finite query of the same language with its
full domains. -/
def restrictConnectedQuery (basis : Module.Basis (Fin dimension) ℚ K)
    (B : Fin bt → Fin dt → Fin dt → Prop) (T : Fin ut → Fin dt → Prop)
    (M : Fin bt → Matrix (Fin q) (Fin q) K) (U : Fin ut → Fin q → K) (D : Fin dt → Set (Fin q))
    (C : Set (Fin q))
    (closed : ∀ i s t, B i s t → ∀ x ∈ D s, ∀ y ∈ D t, M i x y ≠ 0 → (x ∈ C ↔ y ∈ C)) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict MixedCode.encoding.toFinEncoding (ConnectedInput B T))
      (SymPlGH.BitEncoding.restrict MixedCode.encoding.toFinEncoding (EncodedGraph B T))
      (numberFieldEncoding basis).toFinEncoding (numberFieldEncoding basis).toFinEncoding
      (fun g : {g // ConnectedInput B T g} =>
        totalEvaluation M (extendedUnaries U (fun s => D s ∩ C)) (fun _ => 1) g.val)
      (fun g : {g // EncodedGraph B T g} =>
        totalEvaluation M (extendedUnaries U D) (fun _ => 1) g.val) := by
  letI : CharZero K := Algebra.charZero_of_charZero ℚ K
  let F := numberFieldEncoding basis
  let queries := pickTag (rootTagCode ut) (fun s => tagQueries B T M U D s) [] (List.finRange dt)
  let recover : MixedCode → List K → K := fun g answers =>
    pickTag (fun pair : MixedCode × List K => rootTagCode ut pair.1)
      (fun s pair => tagRecover B T M U D s C pair.2) 0 (List.finRange dt) (g, answers)
  have hq : FP MixedCode.encoding MixedCode.encoding.list queries := by
    apply fp_pickTag _ _ _ (fp_rootTagCode ut)
    intro s
    have assembled := FixedVectorMachines.fp_assemble MixedCode.encoding MixedCode.encoding _
      (fun g k => glueWord (sampleWord B T M U D s (sampleOrder B T M U D s k)) g)
      (fun k => fp_glueWord _)
    exact assembled.transportOutput (fun _ => rfl)
  have hr : FP (MixedCode.encoding.prod F.list) F (fun pair => recover pair.1 pair.2) := by
    apply fp_pickTag _ _ _ ((fp_fst MixedCode.encoding F.list).comp (fp_rootTagCode ut))
    intro s
    exact (fp_snd MixedCode.encoding F.list).comp
      (SymPlGH.Hardness.Ordinary.BlockRestriction.fp_weightedMomentRecover basis _ _ _)
  have tagOf (g : MixedCode) (hg : ConnectedInput B T g) :
      ∃ s : Fin dt, RootedInput B T s g := by
    obtain ⟨g₀, valid, δ, _, _, same⟩ := encodedGraph_unpack hg.1
    have hn : 0 < g₀.vertices := by rw [same] at hg; exact hg.2.2
    refine ⟨δ ⟨0, hn⟩, hg, ?_⟩
    rw [same, rootTagCode_withDomains g₀ valid hn δ]
  apply sourceCertifiedBatchFiniteQuery MixedCode.encoding MixedCode.encoding F F
    (ConnectedInput B T) (EncodedGraph B T)
    (totalEvaluation M (extendedUnaries U (fun s => D s ∩ C)) (fun _ => 1))
    (totalEvaluation M (extendedUnaries U D) (fun _ => 1)) queries recover hq hr
  · intro g hg query member
    obtain ⟨s, hs⟩ := tagOf g hg
    have pick : queries g = tagQueries B T M U D s g :=
      pickTag_eq (rootTagCode ut) (fun s => tagQueries B T M U D s) [] g s hs.2 _
        (List.mem_finRange s)
    rw [pick] at member
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp member
    obtain ⟨g₀, valid, hn, δ, ht, plane, _, root, rfl⟩ := rootedInput_unpack B T s hs
    apply encodedGraph_glueWord _ g₀ valid hn δ ht plane
    intro P member
    obtain ⟨pr, rfl⟩ := sampleWord_mem B T M U D s _ P member
    have spec := separatingProbe_spec B T M U D s pr
    exact ⟨spec.1, spec.2.1.trans root.symm⟩
  · intro g hg
    obtain ⟨s, hs⟩ := tagOf g hg
    have pickQ : queries g = tagQueries B T M U D s g :=
      pickTag_eq (rootTagCode ut) (fun s => tagQueries B T M U D s) [] g s hs.2 _
        (List.mem_finRange s)
    have pickR : recover g ((queries g).map (totalEvaluation M (extendedUnaries U D)
      (fun _ => 1))) =
        tagRecover B T M U D s C
          ((queries g).map (totalEvaluation M (extendedUnaries U D) (fun _ => 1))) :=
      pickTag_eq (fun pair : MixedCode × List K => rootTagCode ut pair.1)
        (fun s pair => tagRecover B T M U D s C pair.2) 0 (g, _) s hs.2 _ (List.mem_finRange s)
    rw [pickR, pickQ, tagRecover_correct B T M U D s C g hs,
      restricted_eq_codePinned M U D C closed g hg]

end Query

end SymPlGH.Paper.FormHardness
