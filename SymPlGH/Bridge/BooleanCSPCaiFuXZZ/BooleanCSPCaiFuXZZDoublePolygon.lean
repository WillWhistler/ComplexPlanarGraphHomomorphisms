module

public import PlanarHom.ParallelSourceEuler
public import PlanarHom.FisherGlobalEuler
public import PlanarHom.PlanarityLRDualReachability

/-!
# Xia–Zhang–Zhao's doubled-incident polygon graph

The first graph gadget in Section 3.1 duplicates each old edge and
replaces an old degree-`d` vertex by a cycle of `2d` vertices. The
inherited parallel-copy rotation and Fisher polygon graph
give this literal multigraph, retaining the two copies of every edge.
This module treats its graph combinatorics; the paper's later block
substitutions and interpolation are separate.
-/

@[expose] public section

namespace SymPlGH.Bridge

open PlanarHom
open PlanarHom.MultiGraph
open PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.PlanarityLRRealization
open PlanarHom.ParallelSource
open PlanarHom.Fisher
open PlanarHom.FinitePermutationCycles

noncomputable section

variable {V E : Type} [DecidableEq (Dart E)]
variable {G : MultiGraph V E}

/-- Two parallel copies of each old edge, followed by the cyclic
replacement of each vertex. Its vertices are the doubled edge darts,
and its edges are the doubled external edges and polygon sides. -/
def caiFuXZZDoublePolygon (R : RotationRows G) :
    MultiGraph (Dart (E × Fin 2)) ((E × Fin 2) ⊕ Dart (E × Fin 2)) :=
  by
    letI : DecidableEq E := Classical.decEq E
    letI : DecidableEq (Dart (E × Fin 2)) := inferInstance
    exact polygonGraph (rows R 2)

omit [DecidableEq (Dart E)] in
/-- Every original edge contributes four polygon vertices, one for each
endpoint of each of its two copies. -/
theorem caiFuXZZDoublePolygon_vertex_card [Fintype E] :
    Fintype.card (Dart (E × Fin 2)) = 4 * Fintype.card E := by
  simp [Dart, Fintype.card_prod]
  omega

/-- A doubled dart's position within its local pair, taking into
account the reversed order on the opposite edge end. -/
def caiFuXZZLocalPairIndex (a : Dart (E × Fin 2)) : Fin 2 :=
  orientedIndex a.2 a.1.2

/-- The side of a dart of the doubled polygon: whether its local pair index is one. -/
def caiFuXZZDoublePolygonSide (a : Dart (E × Fin 2)) : Bool :=
  decide (caiFuXZZLocalPairIndex a = 1)

omit [DecidableEq (Dart E)] in
/-- The local pair index of the `i`-th copy of a dart is `i`. -/
theorem caiFuXZZLocalPairIndex_copy (a : Dart E) (i : Fin 2) :
    caiFuXZZLocalPairIndex (copyDart a i) = i := by
  simp [caiFuXZZLocalPairIndex, copyDart, orientedIndex_twice]

omit [DecidableEq (Dart E)] in
/-- The two sides of a doubled edge differ. -/
theorem caiFuXZZDoublePolygonSide_external (e : E × Fin 2) :
    caiFuXZZDoublePolygonSide (e, true) ≠
      caiFuXZZDoublePolygonSide (e, false) := by
  rcases e with ⟨e, i⟩
  fin_cases i <;>
    simp [caiFuXZZDoublePolygonSide, caiFuXZZLocalPairIndex,
      orientedIndex]

omit [DecidableEq (Dart E)] in
/-- Every dart of the doubled graph is the copy of its base dart at its local pair index. -/
theorem caiFuXZZ_copy_base (a : Dart (E × Fin 2)) :
    copyDart (baseDart a) (caiFuXZZLocalPairIndex a) = a := by
  rcases a with ⟨⟨e, i⟩, b⟩
  fin_cases i <;> cases b <;>
    rfl

/-- The dart reached from `a` in the double polygon lies on the other side from `a`. -/
theorem caiFuXZZDoublePolygonSide_rotation (R : RotationRows G)
    (a : Dart (E × Fin 2)) :
    caiFuXZZDoublePolygonSide ((caiFuXZZDoublePolygon R).dst (.inr a)) ≠
      caiFuXZZDoublePolygonSide a := by
  classical
  change caiFuXZZDoublePolygonSide ((rows R 2).rotation a) ≠
    caiFuXZZDoublePolygonSide a
  have h (base : Dart E) (i : Fin 2) :
      caiFuXZZDoublePolygonSide
          ((rows R 2).rotation (copyDart base i)) ≠
        caiFuXZZDoublePolygonSide (copyDart base i) := by
    fin_cases i
    · change caiFuXZZDoublePolygonSide
          ((rows R 2).rotation (copyDart base (0 : Fin 2))) ≠
          caiFuXZZDoublePolygonSide (copyDart base (0 : Fin 2))
      rw [rotation_inner R base (0 : Fin 2) (by decide)]
      simp [caiFuXZZDoublePolygonSide, caiFuXZZLocalPairIndex_copy]
    · change caiFuXZZDoublePolygonSide
          ((rows R 2).rotation (copyDart base (1 : Fin 2))) ≠
          caiFuXZZDoublePolygonSide (copyDart base (1 : Fin 2))
      change caiFuXZZDoublePolygonSide
          ((rows R (1 + 1)).rotation (copyDart base (Fin.last 1))) ≠
          caiFuXZZDoublePolygonSide (copyDart base (Fin.last 1))
      rw [rotation_last R 1 base]
      simp [caiFuXZZDoublePolygonSide, caiFuXZZLocalPairIndex_copy]
  simpa only [caiFuXZZ_copy_base] using
    h (baseDart a) (caiFuXZZLocalPairIndex a)

/-- Every external and polygon edge joins opposite colours. The doubled
local order makes the result bipartite without a bipartition assumption
on the original graph. -/
theorem caiFuXZZDoublePolygon_bipartite (R : RotationRows G) :
    ∀ e : (E × Fin 2) ⊕ Dart (E × Fin 2),
      caiFuXZZDoublePolygonSide ((caiFuXZZDoublePolygon R).src e) ≠
        caiFuXZZDoublePolygonSide ((caiFuXZZDoublePolygon R).dst e) := by
  intro e
  cases e with
  | inl e => exact caiFuXZZDoublePolygonSide_external e
  | inr a => exact (caiFuXZZDoublePolygonSide_rotation R a).symm

/-- A complete ordered row has the same length as its multigraph degree,
with both dart occurrences of every loop counted separately. -/
theorem caiFuXZZ_rotationRows_degree_eq_length
    {W F : Type} [Fintype F]
    {H : MultiGraph W F} (v : W) (row : List (Dart F))
    (hnodup : row.Nodup)
    (hmem : ∀ d : Dart F, d ∈ row ↔ (H.dartPair d).1 = v) :
    H.selectedDegree Finset.univ v = row.length := by
  classical
  rw [H.degree_eq_dartCard]
  let e : Fin row.length ≃ H.VertexDarts v :=
    (List.Nodup.getEquiv row hnodup).trans
      { toFun := fun
          | ⟨(f, b), hm⟩ => ⟨(f, !b), by
              have hd := (hmem (f, b)).mp hm
              cases b <;> simpa [MultiGraph.dartVertex, MultiGraph.dartPair] using hd⟩
        invFun := fun
          | ⟨(f, b), hv⟩ => ⟨(f, !b), by
              apply (hmem (f, !b)).mpr
              cases b <;> simpa [MultiGraph.dartVertex, MultiGraph.dartPair] using hv⟩
        left_inv := by
          rintro ⟨⟨f, b⟩, hm⟩
          apply Subtype.ext
          cases b <;> rfl
        right_inv := by
          rintro ⟨⟨f, b⟩, hm⟩
          apply Subtype.ext
          cases b <;> rfl }
  simpa using (Fintype.card_congr e).symm

/-- Every new vertex is cubic: one doubled old edge and two adjacent
polygon sides. The statement includes parallel and loop occurrences. -/
theorem caiFuXZZDoublePolygon_cubic [Fintype E]
    (R : RotationRows G) (a : Dart (E × Fin 2)) :
    (caiFuXZZDoublePolygon R).selectedDegree Finset.univ a = 3 := by
  classical
  change (polygonGraph (rows R 2)).selectedDegree Finset.univ a = 3
  have h := caiFuXZZ_rotationRows_degree_eq_length a
    (polygonRow (rows R 2) a)
    (polygonRow_nodup (rows R 2) a)
    (fun d => mem_polygonRow (rows R 2) a d)
  rw [h]
  rfl

/-- A Boolean assignment on original vertices, copied to both ends of
each doubled edge. -/
def caiFuXZZLiftAssignment (σ : V → Bool) (a : Dart (E × Fin 2)) : Bool :=
  σ (((G.thicken 2).dartPair a).1)

omit [DecidableEq (Dart E)] in
/-- The lifted assignment on the `true` side is the assignment at the source. -/
@[simp] theorem caiFuXZZLiftAssignment_true (σ : V → Bool)
    (e : E) (i : Fin 2) :
    caiFuXZZLiftAssignment (G := G) σ ((e, i), true) = σ (G.src e) := rfl

omit [DecidableEq (Dart E)] in
/-- The lifted assignment on the `false` side is the assignment at the target. -/
@[simp] theorem caiFuXZZLiftAssignment_false (σ : V → Bool)
    (e : E) (i : Fin 2) :
    caiFuXZZLiftAssignment (G := G) σ ((e, i), false) = σ (G.dst e) := rfl

/-- Assignments constant on all doubled darts of each old vertex are
exactly assignments lifted from the original graph. Nonisolation
recovers the bit of every original vertex. -/
theorem caiFuXZZ_hostAssignment_iff_lift [Fintype V] [Fintype E]
    (hincident : ∀ v : V, ∃ a : Dart E, (G.dartPair a).1 = v)
    (τ : Dart (E × Fin 2) → Bool) :
    (∀ a b, ((G.thicken 2).dartPair a).1 =
        ((G.thicken 2).dartPair b).1 → τ a = τ b) ↔
      ∃ σ : V → Bool, ∀ a, τ a = caiFuXZZLiftAssignment (G := G) σ a := by
  classical
  have hinc : ∀ v : V, ∃ a : Dart (E × Fin 2),
      ((G.thicken 2).dartPair a).1 = v :=
    parallel_incident 2 (by decide) hincident
  constructor
  · intro hconstant
    let chosen : V → Dart (E × Fin 2) := fun v => Classical.choose (hinc v)
    let σ : V → Bool := fun v => τ (chosen v)
    refine ⟨σ, ?_⟩
    intro a
    have hsame : ((G.thicken 2).dartPair a).1 =
        ((G.thicken 2).dartPair (chosen ((G.thicken 2).dartPair a).1)).1 := by
      exact (Classical.choose_spec (hinc _)).symm
    simpa [σ, chosen, caiFuXZZLiftAssignment] using
      hconstant a (chosen ((G.thicken 2).dartPair a).1) hsame
  · rintro ⟨σ, hσ⟩ a b hab
    rw [hσ a, hσ b]
    exact congrArg σ hab

/-- An assignment is constant on the actual polygon edges exactly when
it is constant on all doubled darts of each old vertex. The reverse
direction uses the full cyclic orbit of every ordered incidence row. -/
theorem caiFuXZZ_cycleEdges_iff_hostConstant [Fintype E]
    (R : RotationRows G) (τ : Dart (E × Fin 2) → Bool) :
    (∀ a, τ ((caiFuXZZDoublePolygon R).src (.inr a)) =
      τ ((caiFuXZZDoublePolygon R).dst (.inr a))) ↔
      (∀ a b, ((G.thicken 2).dartPair a).1 =
        ((G.thicken 2).dartPair b).1 → τ a = τ b) := by
  classical
  change (∀ a, τ a = τ ((rows R 2).rotation a)) ↔ _
  constructor
  · intro hcycle a b hhost
    obtain ⟨n, hn⟩ := (rows R 2).exists_rotation_iterate_of_sameHost a b hhost
    have hiter (k : ℕ) : τ a = τ (((rows R 2).rotation^[k]) a) := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact ih.trans (hcycle _)
    simpa [hn] using hiter n
  · intro hconstant a
    exact hconstant a ((rows R 2).rotation a) ((rows R 2).rotation_host a).symm

/-- The two coefficient restrictions in XZZ Equation (4), stated on
the literal doubled polygon vertices: each old vertex's cycle is
monochromatic, and no external edge has two unselected endpoints.
The latter explicitly quantifies over both parallel occurrences. -/
def CaiFuXZZSelectedCoefficientCondition (R : RotationRows G)
    (τ : Dart (E × Fin 2) → Bool) : Prop :=
  (∀ a, τ ((caiFuXZZDoublePolygon R).src (.inr a)) =
      τ ((caiFuXZZDoublePolygon R).dst (.inr a))) ∧
    (∀ e : E × Fin 2, τ (e, true) = true ∨ τ (e, false) = true)

/-- The surviving coefficient of the XZZ interpolation counts exactly
old-graph covers. This is the combinatorial bijection underlying their
Equation (4); it does not use the block transfer matrix. -/
theorem caiFuXZZSelectedCoefficientCondition_iff_cover [Fintype V] [Fintype E]
    (R : RotationRows G)
    (hincident : ∀ v : V, ∃ a : Dart E, (G.dartPair a).1 = v)
    (τ : Dart (E × Fin 2) → Bool) :
    CaiFuXZZSelectedCoefficientCondition R τ ↔
      ∃ σ : V → Bool,
        (∀ e : E, σ (G.src e) = true ∨ σ (G.dst e) = true) ∧
          ∀ a, τ a = caiFuXZZLiftAssignment (G := G) σ a := by
  constructor
  · rintro ⟨hmono, hcross⟩
    obtain ⟨σ, hσ⟩ := (caiFuXZZ_hostAssignment_iff_lift
      (G := G) hincident τ).mp
        ((caiFuXZZ_cycleEdges_iff_hostConstant R τ).mp hmono)
    refine ⟨σ, ?_, hσ⟩
    intro e
    have h := hcross (e, 0)
    rw [hσ ((e, 0), true), hσ ((e, 0), false)] at h
    simpa using h
  · rintro ⟨σ, hcover, hσ⟩
    constructor
    · exact (caiFuXZZ_cycleEdges_iff_hostConstant R τ).mpr
        ((caiFuXZZ_hostAssignment_iff_lift
          (G := G) hincident τ).mpr ⟨σ, hσ⟩)
    · rintro ⟨e, i⟩
      rw [hσ ((e, i), true), hσ ((e, i), false)]
      simpa using hcover e

omit [DecidableEq (Dart E)] in
/-- No original vertex bit is lost by the doubled-polygon lift when
every original vertex has an incident edge. -/
theorem caiFuXZZLiftAssignment_injective [Fintype V] [Fintype E]
    (hincident : ∀ v : V, ∃ a : Dart E, (G.dartPair a).1 = v) :
    Function.Injective (fun σ : V → Bool =>
      caiFuXZZLiftAssignment (G := G) σ) := by
  intro σ ρ h
  funext v
  obtain ⟨a, ha⟩ := hincident v
  have hv := congrFun h (copyDart a (0 : Fin 2))
  simpa [caiFuXZZLiftAssignment, thicken_host, base_copy, ha] using hv

/-- XZZ Equation (4) as a bijection of finite assignment spaces. The
interpolation coefficient selected by monochromatic cycles and covered
cross edges has exactly the original vertex-cover count. -/
noncomputable def caiFuXZZCoverCoefficientEquiv [Fintype V] [Fintype E]
    (R : RotationRows G)
    (hincident : ∀ v : V, ∃ a : Dart E, (G.dartPair a).1 = v) :
    {σ : V → Bool // ∀ e : E,
      σ (G.src e) = true ∨ σ (G.dst e) = true} ≃
      {τ : Dart (E × Fin 2) → Bool //
        CaiFuXZZSelectedCoefficientCondition R τ} := by
  classical
  let lift : {σ : V → Bool // ∀ e : E,
      σ (G.src e) = true ∨ σ (G.dst e) = true} →
      {τ : Dart (E × Fin 2) → Bool //
        CaiFuXZZSelectedCoefficientCondition R τ} :=
    fun σ => ⟨caiFuXZZLiftAssignment (G := G) σ.1,
      (caiFuXZZSelectedCoefficientCondition_iff_cover
        R hincident _).mpr ⟨σ.1, σ.2, fun _ => rfl⟩⟩
  have hinj : Function.Injective lift := by
    intro σ ρ h
    apply Subtype.ext
    apply caiFuXZZLiftAssignment_injective (G := G) hincident
    exact congrArg Subtype.val h
  have hsurj : Function.Surjective lift := by
    intro τ
    obtain ⟨σ, hcover, htable⟩ :=
      (caiFuXZZSelectedCoefficientCondition_iff_cover
        R hincident τ.1).mp τ.2
    refine ⟨⟨σ, hcover⟩, ?_⟩
    apply Subtype.ext
    funext a
    exact (htable a).symm
  exact Equiv.ofBijective lift ⟨hinj, hsurj⟩

/-- The number of selections satisfying the coefficient condition equals the number of vertex
    covers. -/
theorem caiFuXZZ_selectedCoefficient_card_eq_cover [Fintype V] [Fintype E]
    (R : RotationRows G)
    (hincident : ∀ v : V, ∃ a : Dart E, (G.dartPair a).1 = v) :
    Nat.card {τ : Dart (E × Fin 2) → Bool //
        CaiFuXZZSelectedCoefficientCondition R τ} =
      Nat.card {σ : V → Bool // ∀ e : E,
        σ (G.src e) = true ∨ σ (G.dst e) = true} := by
  exact Nat.card_congr (caiFuXZZCoverCoefficientEquiv R hincident).symm

/-- The Boolean-assignment cover convention used by the coefficient
proof agrees with the finite-set cover convention of the public graph
source, including repeated edges and loops. -/
noncomputable def caiFuXZZCoverBitsFinsetEquiv [Fintype V] :
    {σ : V → Bool // ∀ e : E,
      σ (G.src e) = true ∨ σ (G.dst e) = true} ≃
      {cover : Finset V // ∀ e : E,
        G.src e ∈ cover ∨ G.dst e ∈ cover} := by
  classical
  let toCover (σ : V → Bool) : Finset V :=
    Finset.univ.filter (fun v => σ v = true)
  have mem_toCover (σ : V → Bool) (v : V) :
      v ∈ toCover σ ↔ σ v = true := by
    simp [toCover]
  refine
    { toFun := fun σ => ⟨toCover σ.1, fun e => by
        simpa only [mem_toCover] using σ.2 e⟩
      invFun := fun cover => ⟨(fun v => decide (v ∈ cover.1)), fun e => by
        simpa only [decide_eq_true_eq] using cover.2 e⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro σ
    apply Subtype.ext
    funext v
    simp only [mem_toCover]
    cases σ.1 v <;> rfl
  · intro cover
    apply Subtype.ext
    ext v
    simp only [mem_toCover, decide_eq_true_eq]

/-- The selected coefficient counts the covers of the graph. -/
theorem caiFuXZZ_selectedCoefficient_card_eq_finsetCovers
    [Fintype V] [Fintype E] (R : RotationRows G)
    (hincident : ∀ v : V, ∃ a : Dart E, (G.dartPair a).1 = v) :
    Nat.card {τ : Dart (E × Fin 2) → Bool //
        CaiFuXZZSelectedCoefficientCondition R τ} =
      Nat.card {cover : Finset V // ∀ e : E,
        G.src e ∈ cover ∨ G.dst e ∈ cover} := by
  rw [caiFuXZZ_selectedCoefficient_card_eq_cover R hincident]
  exact Nat.card_congr (caiFuXZZCoverBitsFinsetEquiv (G := G))

end

end SymPlGH.Bridge
