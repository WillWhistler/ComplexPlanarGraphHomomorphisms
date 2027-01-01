module

public import SymPlGH.Problem.CablePairPlane
public import SymPlGH.Geometry.PlaneTwoRoot
public import SymPlGH.Geometry.PlaneEdgeMoves

/-!
# Gluing a probe at two cofacial roots

Section 32 and Lemma 37.2: the
probes glued at the two roots keep the roots on one face (`pair_glue_cofacial`).
The host with an edge between its roots and the probe with an edge between its
roots are plane; their disjoint union is plane, and the two bridges are the
two edges of `SymPlGH.TwoRoot.twoRootGraph_planar` for the single chord of
the probe, the edge between the host roots playing the edge between the roots.
Deleting the chord leaves the glued code with an edge between the host roots,
so the host roots are cofacial.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.MixedRootedPair

open PlanarHom PlanarHom.MultiGraph PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.FixedGadgetNetwork SymPlGH.TwoRoot SymPlGH.EdgeMoves
open scoped Classical

/-- The edges of the glued code inside the graph with the two root edges. -/
def glueEdge (hl pl : ℕ) (i : ℕ) (h : i < hl + (2 + pl)) :
    ((Fin hl ⊕ Unit) ⊕ (Fin pl ⊕ Unit)) ⊕ (Fin 1 ⊕ Fin 1) :=
  if h1 : i < hl then .inl (.inl (.inl ⟨i, h1⟩))
  else if h2 : i = hl then .inr (.inl 0)
  else if h3 : i = hl + 1 then .inr (.inr 0)
  else .inl (.inr (.inl ⟨i - hl - 2, by omega⟩))

/-- The glue edges are distinct. -/
theorem glueEdge_injective (hl pl : ℕ) {i j : ℕ} (hi : i < hl + (2 + pl)) (hj : j < hl + (2 + pl))
    (h : glueEdge hl pl i hi = glueEdge hl pl j hj) : i = j := by
  unfold glueEdge at h
  split_ifs at h <;>
    (try simp only [Sum.inl.injEq, Sum.inr.injEq, Fin.mk.injEq, reduceCtorEq] at h) <;> omega

variable {b : ℕ}

/-- Gluing a probe adds the two bridge edges and the shifted probe edges. -/
theorem glued_edges (probe : PairProbe b) (bridge₀ bridge₁ : Fin b) (host : (ℕ × ℕ) × MixedCode) :
    (attachPair probe.code probe.root₀ probe.root₁ bridge₀ bridge₁ host).edges =
      host.2.edges ++ ((host.1.1, host.2.vertices + probe.root₀.val, bridge₀.val) ::
        (host.1.2, host.2.vertices + probe.root₁.val, bridge₁.val) ::
          probe.code.edges.map (fun e => (host.2.vertices + e.1, host.2.vertices + e.2.1, e.2.2))) := by
  simp [attachPair, attachTemplate, pairTemplate, remapEdge, remapVertex, Function.comp_def]
  exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega),
    fun _ _ _ _ => ⟨fun h => absurd h (by omega), fun h => absurd h (by omega)⟩⟩

/-- **Gluing a probe at two cofacial roots keeps the host roots cofacial.** -/
theorem pair_glue_cofacial : PairGlueCofacial := by
  intro b bridge₀ bridge₁ host probe hhost hprobe
  obtain ⟨hv, h₀, h₁, hne, dr, face⟩ := hhost
  obtain ⟨pv, p₀, p₁, pne, pdr, pface⟩ := hprobe
  let H := host.2.toMultiGraph hv
  let P := probe.code.toMultiGraph pv
  have Hw : (H.withEdge ⟨host.1.1, h₀⟩ ⟨host.1.2, h₁⟩).Planar :=
    (exists_cofacialDrawing_iff_withEdge_planar (G := H) _ _ (fun h => hne (congrArg Fin.val h))).mp
      ⟨dr, face⟩
  have Pw : (P.withEdge ⟨probe.root₀.val, p₀⟩ ⟨probe.root₁.val, p₁⟩).Planar :=
    (exists_cofacialDrawing_iff_withEdge_planar (G := P) _ _ (fun h => pne (congrArg Fin.val h))).mp
      ⟨pdr, by exact pface⟩
  let U := (H.withEdge ⟨host.1.1, h₀⟩ ⟨host.1.2, h₁⟩).disjointUnion
    (P.withEdge ⟨probe.root₀.val, p₀⟩ ⟨probe.root₁.val, p₁⟩)
  have T := twoRootGraph_planar U (disjointUnion_planar_of Hw Pw) (c := 1) (.inl (.inr ()))
    (fun _ => .inr (.inr ())) (Sum.elim (fun _ => 1) (fun _ => 0))
    (by rintro ((e | e) | (e | e)) <;> rfl) rfl (fun j => by simp [U, MultiGraph.disjointUnion, MultiGraph.withEdge])
    (fun j h => pne (by
      simp only [U, MultiGraph.disjointUnion, MultiGraph.withEdge, Sum.map_inr, Sum.elim_inr,
        Sum.inr.injEq] at h
      exact congrArg Fin.val h))
    (fun h => hne (by
      simp only [U, MultiGraph.disjointUnion, MultiGraph.withEdge, Sum.map_inl, Sum.elim_inr,
        Sum.inl.injEq] at h
      exact congrArg Fin.val h))
  have gv := attachPair_valid probe.code probe.valid probe.root₀ probe.root₁ bridge₀ bridge₁ host.2 hv
    ⟨_, h₀⟩ ⟨_, h₁⟩
  have g₀ : host.1.1 < (attachPair probe.code probe.root₀ probe.root₁ bridge₀ bridge₁ host).vertices := by
    simp only [attachPair_vertices]; omega
  have g₁ : host.1.2 < (attachPair probe.code probe.root₀ probe.root₁ bridge₀ bridge₁ host).vertices := by
    simp only [attachPair_vertices]; omega
  refine ⟨gv, g₀, g₁, hne, ?_⟩
  refine (exists_cofacialDrawing_iff_withEdge_planar _ _ (fun h => hne (congrArg Fin.val h))).mpr ?_
  have hlen : (attachPair probe.code probe.root₀ probe.root₁ bridge₀ bridge₁ host).edges.length =
      host.2.edges.length + (2 + probe.code.edges.length) := by
    rw [glued_edges]; simp; omega
  have hget := glued_edges probe bridge₀ bridge₁ host
  let vmap : Fin (host.2.vertices + probe.code.vertices) → Fin host.2.vertices ⊕ Fin probe.code.vertices :=
    finSumFinEquiv.symm
  refine planar_of_embedding _ _ vmap finSumFinEquiv.symm.injective
    (Sum.elim (fun i => glueEdge _ _ i.val (i.isLt.trans_eq hlen)) (fun _ => .inl (.inl (.inr ())))) ?_ ?_ ?_ T
  · rintro (i | u) (j | u') h
    · exact congrArg Sum.inl (Fin.ext (glueEdge_injective _ _ (i.isLt.trans_eq hlen) (j.isLt.trans_eq hlen) h))
    · simp only [Sum.elim_inl, Sum.elim_inr, glueEdge] at h
      split_ifs at h <;> simp at h
    · simp only [Sum.elim_inl, Sum.elim_inr, glueEdge] at h
      split_ifs at h <;> simp at h
    · rfl
  all_goals
    have key : ∀ (x : Fin (host.2.vertices + probe.code.vertices))
        (y : Fin host.2.vertices ⊕ Fin probe.code.vertices), (finSumFinEquiv y).val = x.val → y = vmap x :=
      fun x y h => by simp only [vmap]; rw [Equiv.eq_symm_apply]; exact Fin.ext h
    rintro (i | u)
    · refine key _ _ ?_
      have hi := i.isLt.trans_eq hlen
      simp only [Sum.elim_inl, MultiGraph.withEdge, MixedCode.toMultiGraph, List.get_eq_getElem]
      rw [List.getElem_of_eq hget]
      unfold glueEdge
      split_ifs with c1 c2 c3
      · simp [twoRootGraph, U, H, MultiGraph.disjointUnion, MultiGraph.withEdge, MixedCode.toMultiGraph,
          List.getElem_append_left c1]
      · simp [twoRootGraph, U, H, P, MultiGraph.disjointUnion, MultiGraph.withEdge, MixedCode.toMultiGraph, c2]
      · simp [twoRootGraph, U, H, P, MultiGraph.disjointUnion, MultiGraph.withEdge, MixedCode.toMultiGraph, c3]
      · have n0 : i.val - host.2.edges.length ≠ 0 := by omega
        have n1 : i.val - (host.2.edges.length + 1) ≠ 0 := by omega
        have e2 : host.2.edges.length + 1 + 1 = host.2.edges.length + 2 := rfl
        rw [List.getElem_append_right (by omega)]
        simp [twoRootGraph, U, H, P, MultiGraph.disjointUnion, MultiGraph.withEdge, MixedCode.toMultiGraph,
          List.getElem_cons, n0, n1, e2, Nat.sub_sub]
    · refine key _ _ ?_
      simp [twoRootGraph, U, H, P, MultiGraph.disjointUnion, MultiGraph.withEdge, MixedCode.toMultiGraph]

end SymPlGH.MixedRootedPair
