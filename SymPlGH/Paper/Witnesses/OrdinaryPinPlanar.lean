module

public import SymPlGH.Paper.Witnesses.OrdinaryPinCode
public import SymPlGH.Paper.Witnesses.Defs
public import SymPlGH.Bridge.RotationContourPlanarityRecovery
public import SymPlGH.Statement.PlaneGraphPlanarHomBridge
public import SymPlGH.Problem.Planar.PlanarHomMixedComparison
public import PlanarHom.RootedSinglePendant
public import PlanarHom.LoopAdditionMachines

/-!
# The augmented code is plane

Section 48. The graph of a pinned plane input is planar: it is connected with a
genus-zero rotation system (`PinnedFaceInput.codeGraph_planar`). Private leaves and loops keep a
plane graph plane: the leaves are rooted single pendants attached one after the other, and the
loops are rooted loops (`pendantCode_isPlane`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Witnesses

open PlanarCounting.Statement
open SymPlGH.Bridge.RotationContour (planar_of_connectedEulerRotation)

/-- **The graph of a pinned plane input is planar.** -/
theorem PinnedFaceInput.codeGraph_planar {q : ℕ} (input : PinnedFaceInput q) :
    (codeGraph input.graph input.valid).Planar :=
  planar_of_connectedEulerRotation input.rotation input.face input.connected (by
    rw [Fintype.card_fin, Fintype.card_fin]
    change _ + Nat.card _ = _
    rw [Nat.card_eq_fintype_card]
    exact input.genusZero input.edges_pos)

theorem PinnedFaceInput.is_plane {q : ℕ} (input : PinnedFaceInput q) :
    (input.graph.toGraph input.valid).IsPlane :=
  fromPlanarHomGraph_isPlane input.codeGraph_planar

/-- The code with leaves and no loops. -/
def leafCode (g : GraphCode) {k : ℕ} (att : Fin k → Fin g.vertices) : GraphCode where
  vertices := g.vertices + k
  edges := g.edges ++ List.ofFn (fun j : Fin k => ((att j : ℕ), g.vertices + j))

theorem leafCode_mixed_succ (g : GraphCode) {k : ℕ} (att : Fin (k + 1) → Fin g.vertices) :
    (leafCode g att).toPlanarHomMixedCode =
      PlanarHom.RootedCodeMachines.attach PlanarHom.RootedGraph.singlePendant 0
        ((att (Fin.last k) : ℕ), (leafCode g (fun j => att j.castSucc)).toPlanarHomMixedCode) := by
  simp only [leafCode, GraphCode.toPlanarHomMixedCode, PlanarHom.RootedCodeMachines.attach,
    PlanarHom.RootedCodeMachines.newEdges, PlanarHom.Complexity.MixedCode.mk.injEq]
  refine ⟨by omega, ?_, trivial⟩
  rw [List.ofFn_succ', List.concat_eq_append]
  simp only [List.map_append, List.append_assoc]
  congr 2

theorem leafCode_planarValid (g : GraphCode) (hg : g.toPlanarHomMixedCode.PlanarValid 1 0) :
    ∀ {k : ℕ} (att : Fin k → Fin g.vertices), (leafCode g att).toPlanarHomMixedCode.PlanarValid 1 0
  | 0, att => by
    have : leafCode g att = g := by
      cases g; simp [leafCode]
    rw [this]; exact hg
  | k + 1, att => by
    rw [leafCode_mixed_succ]
    have ih := leafCode_planarValid g hg (fun j => att j.castSucc)
    have hroot : (att (Fin.last k) : ℕ) <
        (leafCode g (fun j => att j.castSucc)).toPlanarHomMixedCode.vertices := by
      simp only [GraphCode.toPlanarHomMixedCode, leafCode]
      have := (att (Fin.last k)).isLt
      omega
    exact PlanarHom.RootedCodeMachines.attach_planarValid _
        PlanarHom.RootedGraph.singlePendant_planar
      0 _ ih ⟨_, hroot⟩ Nat.zero_lt_one

theorem pendantCode_mixed (g : GraphCode) {k : ℕ} (att : Fin k → Fin g.vertices) (ℓ : ℕ → ℕ) :
    (pendantCode g att ℓ).toPlanarHomMixedCode =
      PlanarHom.Complexity.MixedCode.addLoopsAt 0
        ((List.range (g.vertices + k)).flatMap fun w => List.replicate (ℓ w) w)
        (leafCode g att).toPlanarHomMixedCode := by
  simp only [pendantCode, leafCode, GraphCode.toPlanarHomMixedCode,
      PlanarHom.Complexity.MixedCode.addLoopsAt,
    List.map_append, List.map_flatMap, List.map_replicate]

/-- **The augmented code of a plane code is plane.** -/
theorem pendantCode_isPlane (g : GraphCode) (hg : g.Valid) (hplane : (g.toGraph hg).IsPlane)
    {k : ℕ} (att : Fin k → Fin g.vertices) (ℓ : ℕ → ℕ) :
    ((pendantCode g att ℓ).toGraph (pendantCode_valid g hg att ℓ)).IsPlane := by
  rw [← GraphCode.toPlanarHomMixedCode_planarValid_iff, pendantCode_mixed]
  have hleaf := leafCode_planarValid g ((g.toPlanarHomMixedCode_planarValid_iff hg).mpr hplane) att
  refine PlanarHom.Complexity.MixedCode.addLoopsAt_planar 0 Nat.zero_lt_one _ _ hleaf ?_
  intro r hr
  simp only [List.mem_flatMap, List.mem_range, List.mem_replicate] at hr
  obtain ⟨w, hw, -, rfl⟩ := hr
  simp only [GraphCode.toPlanarHomMixedCode, leafCode]
  exact hw

end SymPlGH.Paper.Witnesses
