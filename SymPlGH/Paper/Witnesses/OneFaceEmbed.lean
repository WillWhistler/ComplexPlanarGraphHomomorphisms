module

public import SymPlGH.Paper.Witnesses.OneFaceEmbedPlane
public import SymPlGH.Paper.Witnesses.OneFaceEmbedProgram
public import SymPlGH.Problem.Counting.CountingPathEvaluator
public import SymPlGH.Problem.Components

/-!
# Connected components with genus-zero rotations: the proof

Each computed component of a plane input is connected and planar, so its
graph code with the rows of the left-right planarity test is a plane
component (`mixedPlaneComponent`). The value of the input is the product of
the values of its components, and every product over the edge occurrences
splits over the components, since every edge lies in exactly one of them.
-/

@[expose] public section

namespace SymPlGH.Paper.Witnesses

open PlanarCounting.Statement SymPlGH.GHStatement
open PlanarHom.Complexity (MixedCode)
open PlanarHom.GraphComponentCode

/-! ### Values -/

theorem mixedPlaneComponent_edgeProd {q : ℕ} {R : Type} [CommMonoid R] (M : Fin q → Fin q → R)
    {c : MixedCode} (hp : c.PlanarValid 1 0) (hconn : (support c).Connected)
    (τ : Fin c.vertices → Fin q) :
    ∏ e : Fin (mixedPlaneComponent hp hconn).graph.edges.length,
        M (τ ((codeGraph (mixedPlaneComponent hp hconn).graph
          (mixedPlaneComponent hp hconn).valid).src e))
          (τ ((codeGraph (mixedPlaneComponent hp hconn).graph
            (mixedPlaneComponent hp hconn).valid).dst e)) =
      (c.edges.map (MixedCode.binaryValue c.vertices 1 (fun _ => M) τ)).prod := by
  rw [← Fin.prod_univ_fun_getElem]
  symm
  refine Fintype.prod_equiv (mixedIncidenceEquiv hp.1).edge _ _ fun e => ?_
  have h := hp.1.1 _ (List.getElem_mem e.2)
  change _ = M
    (τ ((codeGraph (mixedGraphCode c) (mixedGraphCode_valid hp.1)).src
      ((mixedIncidenceEquiv hp.1).edge e)))
    (τ ((codeGraph (mixedGraphCode c) (mixedGraphCode_valid hp.1)).dst
      ((mixedIncidenceEquiv hp.1).edge e)))
  rw [(mixedIncidenceEquiv hp.1).src_eq, (mixedIncidenceEquiv hp.1).dst_eq]
  unfold MixedCode.binaryValue
  rw [dite_eq_left h]
  rfl

theorem mixedPlaneComponent_value {q : ℕ} (P : Presentation q) {c : MixedCode}
    (hp : c.PlanarValid 1 0) (hconn : (support c).Connected) (hu : c.unaries = []) :
    MixedCode.totalEvaluation (fun _ : Fin 1 => P.interaction.table)
        (fun u : Fin 0 => Fin.elim0 u) (fun _ => (1 : P.field.K)) c =
      (mixedPlaneComponent hp hconn).value P := by
  unfold MixedCode.totalEvaluation
  rw [dite_eq_left hp.1]
  unfold MixedCode.evaluate PlaneComponent.value
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [hu]
  simp only [Finset.prod_const_one, one_mul, List.map_nil, List.prod_nil, mul_one]
  exact (mixedPlaneComponent_edgeProd _ hp hconn σ).symm

/-! ### The split -/

theorem getD_idxOf {xs : List ℕ} {a : ℕ} (h : a ∈ xs) : xs.getD (xs.idxOf a) 0 = a := by
  have hl := List.idxOf_lt_length_iff.mpr h
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some,
    List.getElem_idxOf hl]

section Split

variable (G : PlaneGraphInput)

private abbrev mix := G.val.toPlanarHomMixedCode

private theorem mix_valid : (mix G).Valid 1 0 :=
  G.val.toPlanarHomMixedCode_valid (Classical.choose G.property)

private theorem mix_planar : (mix G).PlanarValid 1 0 := G.to_planar_hom_mixed_planar_valid

private theorem extract_planar (xs : List ℕ) (hx : xs ∈ parts (mix G)) :
    (extract (mix G) xs).PlanarValid 1 0 :=
  extract_planarValid _ (mix_planar G) xs (part_nodup _ xs hx) (part_vertex_lt _ xs hx)

/-- The plane components of a plane input. -/
private noncomputable def planeComponents : List PlaneComponent :=
  (parts (mix G)).attach.map fun x =>
    mixedPlaneComponent (extract_planar G x.1 x.2) (extract_connected _ (mix_valid G) x.1 x.2)

private theorem planeComponents_raw :
    (planeComponents G).map PlaneComponent.raw = (componentRecords G).map Prod.snd := by
  unfold planeComponents componentRecords
  rw [List.map_map, List.map_map]
  rw [← List.attach_map_val (l := parts (mix G))]
  refine List.map_congr_left fun x _ => ?_
  simp only [Function.comp_apply, mixedPlaneComponent_raw]
  rfl

private theorem planeComponents_value {q : ℕ} (P : Presentation q) :
    value P G = ((planeComponents G).map (PlaneComponent.value P)).prod := by
  rw [value_eq_componentProduct]
  unfold componentMixedCodes components planeComponents
  rw [List.map_map, List.map_map]
  rw [← List.attach_map_val (l := parts (mix G))]
  congr 1
  refine List.map_congr_left fun x _ => ?_
  simp only [Function.comp_apply]
  apply mixedPlaneComponent_value
  simp [extract, GraphCode.toPlanarHomMixedCode]

private theorem mem_records {t : ComponentRecord} (ht : t ∈ componentRecords G) :
    ∃ xs ∈ parts (mix G), componentRecord (mix G) xs = t :=
  List.mem_map.mp ht

private theorem record_edges (xs : List ℕ) :
    (componentRecord (mix G) xs).2.2.1 =
      (G.val.edges.filter fun e => decide (e.1 ∈ xs ∧ e.2 ∈ xs)).map
        fun e => (xs.idxOf e.1, xs.idxOf e.2) := by
  simp [componentRecord, mixedGraphCode, extract, GraphCode.toPlanarHomMixedCode,
    List.filter_map, List.map_map, Function.comp_def, edgeInside]

private theorem record_edgeProduct {M : Type} [CommMonoid M] (w : ℕ → ℕ → M) (xs : List ℕ) :
    (((componentRecord (mix G) xs).2.2.1.map fun e => w (xs.getD e.1 0) (xs.getD e.2 0)).prod) =
      (((mix G).edges.filter (edgeInside xs)).map fun e => w e.1 e.2.1).prod := by
  simp only [componentRecord, mixedGraphCode, extract, List.map_map]
  congr 1
  refine List.map_congr_left fun e he => ?_
  have hm := (List.mem_filter.mp he).2
  simp only [edgeInside, decide_eq_true_eq] at hm
  simp only [Function.comp_apply]
  rw [getD_idxOf hm.1, getD_idxOf hm.2]

private theorem edgeProduct {M : Type} [CommMonoid M] (w : ℕ → ℕ → M) :
    (G.val.edges.map fun e => w e.1 e.2).prod =
      ((componentRecords G).map fun t =>
        (t.2.2.1.map fun e => w (t.1.getD e.1 0) (t.1.getD e.2 0)).prod).prod := by
  have hl : (G.val.edges.map fun e => w e.1 e.2).prod =
      ((mix G).edges.map fun e => w e.1 e.2.1).prod := by
    simp [GraphCode.toPlanarHomMixedCode, List.map_map, Function.comp_def]
  have hP := prod_filtered_partition (mix G).edges
    (fun p : PartIndex (mix G) => fun e => e.1 ∈ (parts (mix G)).get p ∧ e.2.1 ∈
        (parts (mix G)).get p)
    (fun e => w e.1 e.2.1) (edge_unique_part _ (mix_valid G))
  rw [hl, ← hP]
  unfold componentRecords
  rw [List.map_map, ← Fin.prod_univ_fun_getElem]
  refine Finset.prod_congr rfl fun p _ => ?_
  simp only [Function.comp_apply, List.get_eq_getElem]
  exact (record_edgeProduct G w _).symm

private theorem input_edgeProd {q : ℕ} {R : Type} [CommMonoid R] (M : Fin q → Fin q → R)
    (σ : Fin G.val.vertices → Fin q) :
    ∏ e : Fin G.val.edges.length, M (σ (CountingEvaluation.inputSrc G e))
        (σ (CountingEvaluation.inputDst G e)) =
      ((mix G).edges.map (MixedCode.binaryValue (mix G).vertices 1 (fun _ => M) σ)).prod := by
  rw [← Fin.prod_univ_fun_getElem]
  have hl : (mix G).edges.length = G.val.edges.length := by
    simp [GraphCode.toPlanarHomMixedCode]
  symm
  refine Fintype.prod_equiv (finCongr hl) _ _ fun e => ?_
  have h := mix_valid G |>.1 _ (List.getElem_mem e.2)
  unfold MixedCode.binaryValue
  rw [dite_eq_left h]
  apply congrArg₂ <;> apply congrArg <;> apply Fin.ext <;>
    simp [CountingEvaluation.inputSrc, CountingEvaluation.inputDst, GraphCode.toGraph,
      GraphCode.toPlanarHomMixedCode, List.get_eq_getElem]

private theorem zip_records :
    (planeComponents G).zip (componentRecords G) =
      (parts (mix G)).attach.map fun x =>
        (mixedPlaneComponent (extract_planar G x.1 x.2)
          (extract_connected _ (mix_valid G) x.1 x.2), componentRecord (mix G) x.1) := by
  unfold planeComponents componentRecords
  rw [← List.attach_map_val (l := parts (mix G)), List.zip_map']

/-- **Vertex-weighted splitting over the components.** For vertex weights `f`
(read on the original vertex numbers) and a matrix `M`, the weighted sum over
the colourings of a plane input is the product over its plane components of
the same sums, the vertex weights read through the vertex lists. -/
theorem componentSplit_weighted : ∃ Ks : List PlaneComponent,
    Ks.map PlaneComponent.raw = (componentRecords G).map Prod.snd ∧
      ∀ {q : ℕ} {R : Type} [CommSemiring R] (f : ℕ → Fin q → R) (M : Fin q → Fin q → R),
        (∑ σ : Fin G.val.vertices → Fin q, (∏ v, f v.val (σ v)) *
          ∏ e : Fin G.val.edges.length,
            M (σ (CountingEvaluation.inputSrc G e)) (σ (CountingEvaluation.inputDst G e))) =
        ((Ks.zip (componentRecords G)).map fun Kt =>
          ∑ τ : Fin Kt.1.graph.vertices → Fin q, (∏ i, f (Kt.2.1.getD i.val 0) (τ i)) *
            ∏ e, M (τ ((codeGraph Kt.1.graph Kt.1.valid).src e))
              (τ ((codeGraph Kt.1.graph Kt.1.valid).dst e))).prod := by
  refine ⟨planeComponents G, planeComponents_raw G, fun {q R} _ f M => ?_⟩
  classical
  let m := mix G
  let F (p : PartIndex m) (τ : PartVertex m p → Fin q) : R :=
    (∏ i, f (partVertex m p i).val (τ i)) *
      ((extract m ((parts m).get p)).edges.map
        (MixedCode.binaryValue ((parts m).get p).length 1 (fun _ => M) τ)).prod
  have hsplit : ∀ σ : Fin G.val.vertices → Fin q,
      (∏ v, f v.val (σ v)) * ∏ e : Fin G.val.edges.length,
          M (σ (CountingEvaluation.inputSrc G e)) (σ (CountingEvaluation.inputDst G e)) =
        ∏ p, F p (componentColoringEquiv m (Fin q) σ p) := by
    intro σ
    have hv : (∏ v, f v.val (σ v)) =
        ∏ p : PartIndex m, ∏ i : PartVertex m p, f (partVertex m p i).val
            (σ (partVertex m p i)) := by
      exact (Fintype.prod_equiv (partVertexEquiv m)
        (fun x => f (partVertex m x.1 x.2).val (σ (partVertex m x.1 x.2)))
        (fun v => f v.val (σ v)) (fun _ => rfl)).symm.trans (Fintype.prod_sigma _)
    have hB := prod_filtered_partition m.edges
      (fun p : PartIndex m => fun e => e.1 ∈ (parts m).get p ∧ e.2.1 ∈ (parts m).get p)
      (MixedCode.binaryValue m.vertices 1 (fun _ => M) σ) (edge_unique_part m (mix_valid G))
    rw [input_edgeProd G M σ, hv, ← hB, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ => ?_
    simp only [F, componentColoringEquiv, Equiv.coe_fn_mk]
    rw [extract_binary_prod m (mix_valid G) p σ (fun _ => M)]
    rfl
  calc _ = ∑ σ : Fin G.val.vertices → Fin q, ∏ p, F p (componentColoringEquiv m (Fin q) σ p) :=
        Finset.sum_congr rfl fun σ _ => hsplit σ
    _ = ∑ τ : (∀ p : PartIndex m, PartVertex m p → Fin q), ∏ p, F p (τ p) :=
        Fintype.sum_equiv (componentColoringEquiv m (Fin q)) _ _ (fun _ => rfl)
    _ = ∏ p : PartIndex m, ∑ τ : PartVertex m p → Fin q, F p τ := (Fintype.prod_sum F).symm
    _ = _ := by
      rw [zip_records, List.map_map, ← Fin.prod_univ_fun_getElem]
      refine Fintype.prod_equiv (finCongr List.length_attach.symm) _ _ fun p => ?_
      simp only [Function.comp_apply, List.getElem_attach, finCongr_apply, Fin.val_cast]
      refine Finset.sum_congr rfl fun τ _ => ?_
      simp only [F]
      refine congrArg₂ (· * ·) ?_
        (mixedPlaneComponent_edgeProd M (c := extract m ((parts m).get p)) _ _ τ).symm
      refine Finset.prod_congr rfl fun i _ => ?_
      congr 1
      change ((parts m).get p).get i = ((parts m)[p.val]).getD i.val 0
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp)]
      simp [List.get_eq_getElem]

end Split

/-- **Connected components with genus-zero rotations** (Section 48). -/
theorem component_split : ComponentSplit where
  polytime := fp_componentRecords
  components G := ⟨planeComponents G, planeComponents_raw G, fun _ P => planeComponents_value G P⟩
  nonempty G t ht := by
    obtain ⟨xs, hx, rfl⟩ := mem_records G ht
    exact parts_nonempty _ xs hx
  nodup G t ht := by
    obtain ⟨xs, hx, rfl⟩ := mem_records G ht
    exact part_nodup _ xs hx
  lt G t ht v hv := by
    obtain ⟨xs, hx, rfl⟩ := mem_records G ht
    exact part_vertex_lt _ xs hx v hv
  vertices G t ht := by
    obtain ⟨xs, hx, rfl⟩ := mem_records G ht
    rfl
  perm G := by
    unfold componentRecords
    rw [List.flatMap_map]
    simp only [componentRecord]
    rw [List.flatMap_id']
    exact parts_flatten_perm _
  closed G t ht e he := by
    obtain ⟨xs, hx, rfl⟩ := mem_records G ht
    exact part_edge_closed _ (mix_valid G) xs hx (e.1, e.2, 0)
      (List.mem_map_of_mem (f := fun ends : ℕ × ℕ => (ends.1, (ends.2, 0))) he)
  edges G t ht := by
    obtain ⟨xs, hx, rfl⟩ := mem_records G ht
    exact record_edges G xs
  edgeProduct G w := edgeProduct G w

end SymPlGH.Paper.Witnesses
