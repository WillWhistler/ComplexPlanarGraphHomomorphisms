module

public import SymPlGH.Problem.Ising.IsingAmbientBlocks
public import PlanarHom.FixedGadgetNetworkSemantics
public import PlanarHom.FixedGadgetNetworkMachines

/-!
# Same-component bridge probes for a labelled palette

A probe is a fixed ordered labelled graph attached at one named root through
one bridge. A block-constant bridge reads the closed probe value of the host
colour's component, with exactly one copy of the bridge scalar.
-/

@[expose] public section

namespace SymPlGH.IsingAmbient

open PlanarHom.Complexity
open PlanarHom.FixedGadgetNetwork
open scoped BigOperators

variable {I R : Type} [CommSemiring R] {b : ℕ}

/-- The port is vertex zero. Its one bridge edge leads to the prescribed
probe root. Every original probe occurrence is shifted by one slot. -/
def probeTemplate (probe : MixedCode) (probeRoot : Fin probe.vertices)
    (bridge : Fin b) : Template where
  boundary := 1
  privateCount := probe.vertices
  edges := (0, 1 + probeRoot.val, bridge.val) ::
    probe.edges.map (fun e => (1 + e.1, 1 + e.2.1, e.2.2))
  unaries := []

/-- The probe template is valid. -/
theorem probeTemplate_valid (probe : MixedCode) (valid : probe.Valid b 0)
    (probeRoot : Fin probe.vertices) (bridge : Fin b) :
    (probeTemplate probe probeRoot bridge).code.Valid b 0 := by
  constructor
  · intro edge member
    simp only [probeTemplate, Template.code, List.mem_cons, List.mem_map] at member
    rcases member with rfl | ⟨e, he, rfl⟩
    · exact ⟨by change 0 < 1 + probe.vertices; omega,
        Nat.add_lt_add_left probeRoot.isLt 1, bridge.isLt⟩
    · have bounds := valid.1 e he
      exact ⟨Nat.add_lt_add_left bounds.1 1, Nat.add_lt_add_left bounds.2.1 1, bounds.2.2⟩
  · simp [probeTemplate, Template.code]

/-- Place the probe at a literal named vertex of the input mixed code. -/
def attachProbe (probe : MixedCode) (probeRoot : Fin probe.vertices) (bridge : Fin b)
    (host : ℕ × MixedCode) : MixedCode :=
  attachTemplate (probeTemplate probe probeRoot bridge) host.2 [host.1]

/-- Attaching a probe keeps a code valid. -/
theorem attachProbe_valid (probe : MixedCode) (valid : probe.Valid b 0)
    (probeRoot : Fin probe.vertices) (bridge : Fin b)
    (host : MixedCode) (hostValid : host.Valid b 0) (root : Fin host.vertices) :
    (attachProbe probe probeRoot bridge (root.val, host)).Valid b 0 :=
  attachTemplate_valid _ _ _ (probeTemplate_valid probe valid probeRoot bridge)
    hostValid rfl (by simp)

/-- Attaching a probe at a root with a bridge is polynomial-time computable. -/
theorem fp_attachProbe (probe : MixedCode) (probeRoot : Fin probe.vertices)
    (bridge : Fin b) :
    FP (BitEncoding.nat.prod MixedCode.encoding) MixedCode.encoding
      (attachProbe probe probeRoot bridge) := by
  let input := BitEncoding.nat.prod MixedCode.encoding
  have root : FP input BitEncoding.nat Prod.fst := PairProjectionMachines.fp_fst _ _
  have singleton : FP input BitEncoding.nat.list (fun host => [host.1]) :=
    (root.pair (fp_const input BitEncoding.nat.list [])).comp
      (PlanarHom.ListMutationMachines.fp_cons BitEncoding.nat)
  have reorder : FP input (MixedCode.encoding.prod BitEncoding.nat.list)
      (fun host : ℕ × MixedCode => (host.2, [host.1])) :=
    (PairProjectionMachines.fp_snd _ _).pair singleton
  exact reorder.comp (fp_attachTemplate (probeTemplate probe probeRoot bridge))

private theorem factor_probeTemplate {C : Type}
    (probe : MixedCode) (valid : probe.Valid b 0)
    (probeRoot : Fin probe.vertices) (bridge : Fin b)
    (M : Fin b → Matrix C C R) (outer : Fin 1 → C)
    (assignment : Fin probe.vertices → C) :
    factor (probeTemplate probe probeRoot bridge).code M (Fin.elim0 : Fin 0 → C → R)
      (mergeColor outer assignment) =
      M bridge (outer 0) (assignment probeRoot) * binaryWeight probe M assignment := by
  simp only [factor, probeTemplate, Template.code, List.map_cons, List.map_map,
    List.map_nil, List.prod_nil, List.prod_cons, mul_one, binaryWeight]
  congr 1
  · have bounds : 0 < 1 + probe.vertices ∧
        1 + (probeRoot : ℕ) < 1 + probe.vertices ∧ (bridge : ℕ) < b :=
      ⟨by omega, Nat.add_lt_add_left probeRoot.isLt 1, bridge.isLt⟩
    simp only [MixedCode.binaryValue, dite_eq_left bounds]
    exact congrArg₂ (M bridge) (mergeColor_left outer assignment 0)
      (mergeColor_right outer assignment probeRoot)
  · apply congrArg List.prod
    apply List.map_congr_left
    intro e he
    have old := valid.1 e he
    have bounds : 1 + e.1 < 1 + probe.vertices ∧
        1 + e.2.1 < 1 + probe.vertices ∧ e.2.2 < b :=
      ⟨Nat.add_lt_add_left old.1 1, Nat.add_lt_add_left old.2.1 1, old.2.2⟩
    simp only [Function.comp_apply, MixedCode.binaryValue, dite_eq_left bounds, dite_eq_left old]
    exact congrArg₂ (M ⟨e.2.2, old.2.2⟩)
      (mergeColor_right outer assignment ⟨e.1, old.1⟩)
      (mergeColor_right outer assignment ⟨e.2.1, old.2.1⟩)

private theorem factor_eq_binaryWeight {C : Type} (g : MixedCode)
    (M : Fin b → Matrix C C R) (assignment : Fin g.vertices → C) :
    factor g M (Fin.elim0 : Fin 0 → C → R) assignment = binaryWeight g M assignment := by
  have unit : (fun occ => MixedCode.unaryValue g.vertices 0 (Fin.elim0 : Fin 0 → C → R)
      assignment occ) = fun _ => 1 := by
    funext occ
    simp [MixedCode.unaryValue]
  simp [factor, binaryWeight, unit]

/-- The exact weight of a merged assignment factors into the host,
the one bridge entry, and the unmodified probe weight. -/
theorem binaryWeight_attachProbe_mergeColor {C : Type} [Fintype C]
    (probe : MixedCode) (valid : probe.Valid b 0)
    (probeRoot : Fin probe.vertices) (bridge : Fin b)
    (host : MixedCode) (hostValid : host.Valid b 0) (root : Fin host.vertices)
    (M : Fin b → Matrix C C R) (assignment : Fin host.vertices → C)
    (colours : Fin probe.vertices → C) :
    binaryWeight (attachProbe probe probeRoot bridge (root.val, host)) M
        (mergeColor assignment colours) =
      binaryWeight host M assignment *
        (M bridge (assignment root) (colours probeRoot) * binaryWeight probe M colours) := by
  let template := probeTemplate probe probeRoot bridge
  have width : [root.val].length = template.boundary := rfl
  have sites : ∀ v ∈ [root.val], v < host.vertices := by simp
  refine (factor_eq_binaryWeight
    (attachTemplate template host [root.val]) M (mergeColor assignment colours)).symm.trans ?_
  refine (factor_attachTemplate template host [root.val]
    (probeTemplate_valid probe valid probeRoot bridge) hostValid width sites
    M Fin.elim0 assignment colours).trans ?_
  exact congrArg₂ (· * ·) (factor_eq_binaryWeight host M assignment)
    (factor_probeTemplate probe valid probeRoot bridge M
      (portsColor template [root.val] width sites assignment) colours)

end SymPlGH.IsingAmbient
