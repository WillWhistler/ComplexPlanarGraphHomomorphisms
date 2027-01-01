module

public import SymPlGH.Problem.Ising.IsingAmbientProbeWord

/-!
# A fixed rooted bridge test with its original unary rows

The bridge is the same ordered physical attachment as for an unmarked
probe. Ordinary unary coupons and the reserved domain occurrences are
shifted to the corresponding appended vertices by that template writer.
-/

@[expose] public section

namespace SymPlGH.IsingAmbient

open PlanarHom.Complexity PlanarHom.FixedGadgetNetwork
open PlanarHom.Complexity.PairProjectionMachines

variable {b u : ℕ}

/-- A plane mixed-code test with a specified vertex for its bridge. -/
structure MarkedProbe (b u : ℕ) where
  code : MixedCode
  planar : code.PlanarValid b u
  root : Fin code.vertices

private def eraseMarks (g : MixedCode) : MixedCode := ⟨g.vertices, g.edges, []⟩

private theorem eraseMarks_planar (g : MixedCode) (h : g.PlanarValid b u) :
    (eraseMarks g).PlanarValid b 0 :=
  ⟨⟨h.1.1, by simp [eraseMarks]⟩, h.2⟩

/-- The template of a probe at a bridge. -/
def MarkedProbe.template (probe : MarkedProbe b u) (bridge : Fin b) : Template :=
  { probeTemplate probe.code probe.root bridge with
    unaries := probe.code.unaries.map (fun e => (1 + e.1, e.2)) }

/-- The template of a marked probe is valid. -/
theorem MarkedProbe.template_valid (probe : MarkedProbe b u) (bridge : Fin b) :
    (probe.template bridge).code.Valid b u := by
  refine ⟨(probeTemplate_valid (eraseMarks probe.code) (eraseMarks_planar probe.code probe.planar).1
    probe.root bridge).1, fun e mem => ?_⟩
  change e ∈ probe.code.unaries.map _ at mem
  obtain ⟨old, inProbe, rfl⟩ := List.mem_map.mp mem
  exact ⟨Nat.add_lt_add_left (probe.planar.1.2 old inProbe).1 1, (probe.planar.1.2 old inProbe).2⟩

/-- Attach one literal copy at the old numeric root using the fixed template
writer. The bridge is its first new binary occurrence. -/
def attachMarkedProbe (probe : MarkedProbe b u) (bridge : Fin b) (host : ℕ × MixedCode) : MixedCode :=
  attachTemplate (probe.template bridge) host.2 [host.1]

/-- Attaching a marked probe adds its vertices. -/
@[simp] theorem attachMarkedProbe_vertices (probe : MarkedProbe b u) (bridge : Fin b)
    (host : ℕ × MixedCode) :
    (attachMarkedProbe probe bridge host).vertices = host.2.vertices + probe.code.vertices := rfl

/-- Attaching a marked probe adds the shifted probe unaries. -/
theorem attachMarkedProbe_unaries (probe : MarkedProbe b u) (bridge : Fin b) (host : ℕ × MixedCode) :
    (attachMarkedProbe probe bridge host).unaries = host.2.unaries ++
      probe.code.unaries.map (fun e => (host.2.vertices + e.1, e.2)) := by
  simp only [attachMarkedProbe, MarkedProbe.template, probeTemplate, attachTemplate, List.map_map]
  congr 1
  apply List.map_congr_left
  intro e _
  simp [remapUnary, remapVertex]

/-- Attaching a marked probe keeps the code planar valid. -/
theorem attachMarkedProbe_planarValid (probe : MarkedProbe b u) (bridge : Fin b) (host : MixedCode)
    (hostPlanar : host.PlanarValid b u) (root : Fin host.vertices) :
    (attachMarkedProbe probe bridge (root.val, host)).PlanarValid b u :=
  ⟨attachTemplate_valid _ _ _ (probe.template_valid bridge) hostPlanar.1 rfl (by simp),
    (attachProbe_planarValid (eraseMarks probe.code) (eraseMarks_planar probe.code probe.planar)
      probe.root bridge (eraseMarks host) (eraseMarks_planar host hostPlanar) root).2⟩

open scoped BigOperators

variable {C K : Type} [Fintype C] [CommSemiring K]

omit [Fintype C] in
private theorem unaryValue_appended (probe : MarkedProbe b u) (e : ℕ × ℕ)
    (mem : e ∈ probe.code.unaries) (U : Fin u → C → K) {n : ℕ}
    (a : Fin n → C) (c : Fin probe.code.vertices → C) :
    MixedCode.unaryValue (n + probe.code.vertices) u U (mergeColor a c) (n + e.1, e.2) =
      MixedCode.unaryValue probe.code.vertices u U c e := by
  have old := probe.planar.1.2 e mem
  have appended : n + e.1 < n + probe.code.vertices ∧ e.2 < u :=
    ⟨Nat.add_lt_add_left old.1 n, old.2⟩
  simp only [MixedCode.unaryValue, dite_eq_left old, dite_eq_left appended]
  exact congrArg (U ⟨e.2, old.2⟩) (mergeColor_right a c ⟨e.1, old.1⟩)

/-- The ordered bridge is the only mixed factor between the old host and
the probe. Both sides keep their original unary factors. -/
theorem factor_attachMarkedProbe_mergeColor (probe : MarkedProbe b u) (bridge : Fin b)
    (host : MixedCode) (hostPlanar : host.PlanarValid b u) (root : Fin host.vertices)
    (M : Fin b → Matrix C C K) (U : Fin u → C → K) (a : Fin host.vertices → C)
    (c : Fin probe.code.vertices → C) :
    factor (attachMarkedProbe probe bridge (root.val, host)) M U (mergeColor a c) =
      factor host M U a * (M bridge (a root) (c probe.root) * factor probe.code M U c) := by
  have binary := binaryWeight_attachProbe_mergeColor (eraseMarks probe.code)
    (eraseMarks_planar probe.code probe.planar).1 probe.root bridge (eraseMarks host)
    (eraseMarks_planar host hostPlanar).1 root M a c
  change binaryWeight (attachMarkedProbe probe bridge (root.val, host)) M (mergeColor a c) =
    binaryWeight host M a * (M bridge (a root) (c probe.root) * binaryWeight probe.code M c) at binary
  change (binaryWeight (attachMarkedProbe probe bridge (root.val, host)) M (mergeColor a c) *
      ((attachMarkedProbe probe bridge (root.val, host)).unaries.map
        (MixedCode.unaryValue (host.vertices + probe.code.vertices) u U (mergeColor a c))).prod) =
    (binaryWeight host M a * _) * (M bridge (a root) (c probe.root) * (binaryWeight probe.code M c * _))
  rw [binary, attachMarkedProbe_unaries, List.map_append, List.prod_append,
    List.map_map]
  have old : host.unaries.map (MixedCode.unaryValue (host.vertices + probe.code.vertices) u U (mergeColor a c)) =
      host.unaries.map (MixedCode.unaryValue host.vertices u U a) :=
    List.map_congr_left (fun e he => unaryValue_old U a c e (hostPlanar.1.2 e he))
  have appended : probe.code.unaries.map
      (MixedCode.unaryValue (host.vertices + probe.code.vertices) u U (mergeColor a c) ∘
        fun e => (host.vertices + e.1, e.2)) =
      probe.code.unaries.map (MixedCode.unaryValue probe.code.vertices u U c) :=
    List.map_congr_left (fun e he => unaryValue_appended probe e he U a c)
  rw [old, appended]
  ac_rfl

end SymPlGH.IsingAmbient
