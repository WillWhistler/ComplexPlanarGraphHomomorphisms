module

public import SymPlGH.Problem.Native.NativeColumnProbeDegree
public import SymPlGH.Problem.Rooted.RootedMixedClassFiniteQuery

/-!
# A native language for rooted column probes

Every old edge has its prescribed shores. Every coupon joins columns.
The grade condition concerns the degree from old edges, before the
neutral coupons are expanded. A rooted probe word preserves this
condition at each original vertex and at each copied probe vertex.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeColumnCoupon

open SymPlGH.IsingAmbient SymPlGH.MixedRootedClass
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open SymPlGH.Reduction.Exact
open scoped Classical

/-- The edge joins the shores required by its label. -/
def EdgeTyped (shore : ℕ → Bool) (edge : RawEdge) : Prop :=
  if edge.2.2 = 0 then shore edge.1 = false ∧ shore edge.2.1 = true
  else shore edge.1 = true ∧ shore edge.2.1 = true

/-- The native degree predicate is supplied by the chosen vertex
language. For empty words its residue specialization is divisibility
by the corresponding shore order. -/
structure ColumnWord (permitted : Bool → ℕ → Prop) (g : MixedCode) where
  shore : ℕ → Bool
  typed : ∀ e ∈ g.edges, EdgeTyped shore e
  degree : ∀ v < g.vertices, permitted (shore v) (crossDegree g v)
  covered : ∀ v < g.vertices, ∃ e ∈ g.edges, e.2.2 = 0 ∧ (e.1 = v ∨ e.2.1 = v)

def NativeColumnProbeLanguage.joinedShore (hostVertices : ℕ) (old new : ℕ → Bool) (v : ℕ) : Bool :=
  if v < hostVertices then old v else new (v - hostVertices)
open NativeColumnProbeLanguage

/-- The joined shore agrees with the old shore on old vertices. -/
theorem joinedShore_old {n v : ℕ} (h : v < n) (old new : ℕ → Bool) :
    joinedShore n old new v = old v := ite_eq_left h

/-- The joined shore agrees with the new shore on copied vertices. -/
theorem joinedShore_copy (n v : ℕ) (old new : ℕ → Bool) :
    joinedShore n old new (n + v) = new v := by
  have outside : ¬ n + v < n := by omega
  simp [joinedShore, outside]

/-- Attaching one fixed probe through the neutral column bridge
retains every native degree condition and both roots are columns. -/
def ColumnWord.attachProbe {permitted : Bool → ℕ → Prop}
    {host probe : MixedCode} (hostWord : ColumnWord permitted host) (probeWord : ColumnWord permitted probe)
    (hostValid : host.Valid 2 0) (root : Fin host.vertices) (probeRoot : Fin probe.vertices)
    (atHost : hostWord.shore root.val = true) (atProbe : probeWord.shore probeRoot.val = true) :
    ColumnWord permitted (attachProbe probe probeRoot (1 : Fin 2) (root.val, host)) := by
  let shore := joinedShore host.vertices hostWord.shore probeWord.shore
  have readOld {v : ℕ} (h : v < host.vertices) : shore v = hostWord.shore v :=
    joinedShore_old h _ _
  have readCopy (v : ℕ) : shore (host.vertices + v) = probeWord.shore v := joinedShore_copy _ _ _ _
  refine { shore := shore, typed := ?_, degree := ?_, covered := ?_ }
  · intro edge member
    rw [attachProbe_edges] at member
    rcases List.mem_append.mp member with old | new
    · obtain ⟨left, right, _⟩ := hostValid.1 edge old
      simpa only [EdgeTyped, readOld left, readOld right] using hostWord.typed edge old
    · rcases List.mem_cons.mp new with bridge | copies
      · subst edge
        have src := (readOld root.isLt).trans atHost
        have dst := (readCopy probeRoot.val).trans atProbe
        simp only [EdgeTyped, src, dst]
        decide
      · obtain ⟨old, mem, rfl⟩ := List.mem_map.mp copies
        simpa only [EdgeTyped, shiftEdge, readCopy] using probeWord.typed old mem
  · intro v bound
    change v < host.vertices + probe.vertices at bound
    by_cases old : v < host.vertices
    · rw [crossDegree_attachProbe_old _ _ _ _ old, readOld old]
      exact hostWord.degree v old
    · let p := v - host.vertices
      have split : v = host.vertices + p := by dsimp [p]; omega
      have belongs : p < probe.vertices := by omega
      rw [split, crossDegree_attachProbe_copy _ _ _ hostValid, readCopy]
      exact probeWord.degree p belongs

  · intro v bound
    change v < host.vertices + probe.vertices at bound
    rw [attachProbe_edges]
    by_cases old : v < host.vertices
    · obtain ⟨e, mem, label, endpoint⟩ := hostWord.covered v old
      exact ⟨e, List.mem_append_left _ mem, label, endpoint⟩
    · let p := v - host.vertices
      have split : v = host.vertices + p := by dsimp [p]; omega
      have belongs : p < probe.vertices := by omega
      obtain ⟨e, mem, label, endpoint⟩ := probeWord.covered p belongs
      refine ⟨shiftEdge host.vertices e, List.mem_append_right _ (List.mem_cons_of_mem _
        (List.mem_map.mpr ⟨e, mem, rfl⟩)), label, ?_⟩
      rcases endpoint with src | dst
      · exact Or.inl ((congrArg (host.vertices + ·) src).trans split.symm)
      · exact Or.inr ((congrArg (host.vertices + ·) dst).trans split.symm)

/-- Attaching a probe keeps the root on the shore. -/
theorem ColumnWord.attachProbe_keepsRoot {permitted : Bool → ℕ → Prop}
    {host probe : MixedCode} (hostWord : ColumnWord permitted host) (probeWord : ColumnWord permitted probe)
    (hostValid : host.Valid 2 0) (root : Fin host.vertices) (probeRoot : Fin probe.vertices)
    (atHost : hostWord.shore root.val = true) (atProbe : probeWord.shore probeRoot.val = true) :
    (hostWord.attachProbe probeWord hostValid root probeRoot atHost atProbe).shore root.val = true :=
  (joinedShore_old root.isLt _ _).trans atHost

/-- Rooted probes use the same native presentation as their host. -/
def NativeRootedValid (permitted : Bool → ℕ → Prop) (p : ℕ × MixedCode) : Prop :=
  RootedValid 2 p ∧ ∃ word : ColumnWord permitted p.2, word.shore p.1 = true

/-- The code is valid for the native column language. -/
def NativeColumnValid (permitted : Bool → ℕ → Prop) (g : MixedCode) : Prop :=
  g.PlanarValid 2 0 ∧ Nonempty (ColumnWord permitted g)

/-- Iterating the attachments preserves the native language for every
word of fixed native probes. -/
theorem nativeRootedValid_attachProbeWord {permitted : Bool → ℕ → Prop}
    (word : List (LabelledProbe 2))
    (probes : ∀ probe ∈ word, NativeRootedValid permitted (probe.root.val, probe.code))
    (host : ℕ × MixedCode) (valid : NativeRootedValid permitted host) :
    NativeRootedValid permitted (host.1, attachProbeWord word 1 host) := by
  induction word generalizing host with
  | nil => exact valid
  | cons probe rest ih =>
    obtain ⟨⟨hostPlane, hostConnected, rootBound⟩, hostWord, onHost⟩ := valid
    obtain ⟨_, probeWord, onProbe⟩ := probes probe (List.mem_cons_self)
    let hostRoot : Fin host.2.vertices := ⟨host.1, rootBound⟩
    let next := attachProbe probe.code probe.root (1 : Fin 2) host
    have plane := attachProbe_planarValid probe.code probe.planar probe.root 1 host.2 hostPlane hostRoot
    have connected := attachProbe_connected probe.code probe.planar.1 probe.connected probe.root 1
      host.2 hostPlane.1 hostConnected hostRoot
    have bound : host.1 < next.vertices := rootBound.trans_le (Nat.le_add_right _ _)
    let nextWord := hostWord.attachProbe probeWord hostPlane.1 hostRoot probe.root onHost onProbe
    have nextRoot := hostWord.attachProbe_keepsRoot probeWord hostPlane.1 hostRoot probe.root onHost onProbe
    exact ih (fun p member => probes p (List.mem_cons_of_mem _ member))
      (host.1, next) ⟨⟨plane, connected, bound⟩, nextWord, nextRoot⟩

/-- Fixed probes are chosen from the native degree language. Every
emitted query carries a valid declaration of shores and old degrees. -/
def rootedClassNativeColumnFiniteQuery
    {C I K : Type} [Fintype C] [Fintype I] [Field K] [Algebra ℚ K] {dimension : ℕ}
    (basis : Module.Basis (Fin dimension) ℚ K) (M : Fin 2 → Matrix C C K)
    (classOf : C → I) (sector : I) (scale : K) (nonzero : scale ≠ 0)
    (bridgeRead : ∀ x y, M 1 x y = if classOf x = classOf y then scale else 0)
    (permitted : Bool → ℕ → Prop) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict (BitEncoding.nat.prod encoding).toFinEncoding
        (NativeRootedValid permitted))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (NativeColumnValid permitted))
      (numberFieldEncoding basis).toFinEncoding (numberFieldEncoding basis).toFinEncoding
      (fun p : {p : ℕ × MixedCode // NativeRootedValid permitted p} =>
        rootedClassValue M classOf sector p.val)
      (fun g : {g : MixedCode // NativeColumnValid permitted g} =>
        totalEvaluation M Fin.elim0 (fun _ => 1) g.val) :=
  rootedClassMixedFiniteQueryOn (NativeRootedValid permitted) (fun _ h => by exact h.1)
    basis M classOf 1 scale nonzero bridgeRead sector (NativeColumnValid permitted)
    (fun p h word probes =>
      let final := nativeRootedValid_attachProbeWord word probes p h
      ⟨final.1.1, ⟨Classical.choose final.2⟩⟩)

end SymPlGH.TwoSorted.NativeColumnCoupon
