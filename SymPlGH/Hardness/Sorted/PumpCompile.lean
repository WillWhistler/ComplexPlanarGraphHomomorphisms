module

public import SymPlGH.Hardness.Sorted.PumpPhysicalPalette
public import SymPlGH.Hardness.Sorted.CyclesAccess
public import SymPlGH.Problem.HolantRootedBalance
public import SymPlGH.Problem.Ordered.OrderedGraphPrimitives

/-!
# (Section 28): the rooted compilation of the physical palette

See Section 28. A finite family of physical left signatures of a
`PumpAtomData` (drawn atoms with their rims, `atomEntry`, and single edges of a
physical label between two tied ports, `labelEntry`) gives the physical
palette on the native colours: these signatures on the left and, on the right, the label tie with its rim (`physRight`), which
reads the pulled-back identity binary on the colours of a block. Every
signature is block-local by its rim and drawn over the physical labels, every
drawing is joined to its ports, and with all label charges zero the
undirected tallies vanish, so the rooted planar compiler applies
(`physPalette_rootedCompile`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace SymPlGH.Hardness.Sorted.Pump

open PlanarHom SymPlGH SymPlGH.TwoSorted SymPlGH.TwoSorted.TwinPhaseCompletionData
open PlanarCounting.Statement Channel SymPlGH.HolantNetwork PlanarHom.Fisher
open SymPlGH.Hardness.Ordinary
open PlanarHom.Boolean (Cube)
open scoped BigOperators Classical

variable {h : ℕ} {host : SymPlGH.GHStatement.Presentation h} {F : ExactFieldPresentation} {e : ℕ}
  {pal : ℕ → Set (Cycles.Tensor e)} (P : PumpAtomData host F pal)

/-- **The right physical signature**: the label tie with its rim of a root
block tie. -/
def physRight : SymPlGH.Statement.Signature F.K (P.l + P.r) where
  arity := 2
  table x := boundaryGraphValue (rimGraph boundaryEdgeGraph)
    (fun ε => P.M (Sum.elim (fun _ => P.labelTieLabel) (fun _ => P.blockTieLabel) ε)) (fun _ => 1) x

/-- The right physical signature is drawn over the physical labels. -/
def physRightDrawing : BinaryDrawing (RingHom.id F.K) P.M (Equiv.refl _) (physRight P) where
  V := Empty
  E := Unit ⊕ Fin (2 - 1)
  graph := rimGraph boundaryEdgeGraph
  drawing := boundaryEdgeOrderedDrawing.rim
  kind := Sum.elim (fun _ => P.labelTieLabel) (fun _ => P.blockTieLabel)
  value _ := rfl

/-- A drawing transported along an equality of signatures. -/
def BinaryDrawing.transport' {A K C : Type} [CommSemiring A] [CommSemiring K] [Fintype C] {d b : ℕ}
    {ι : A →+* K} {M : Fin b → Matrix C C K} {colour : Fin d ≃ C}
    {σ τ : SymPlGH.Statement.Signature A d} (hστ : σ = τ) (D : BinaryDrawing ι M colour τ) :
    BinaryDrawing ι M colour σ := hστ ▸ D

/-- Transporting a binary drawing keeps it port connected. -/
theorem portConnected_transport' {A K C : Type} [CommSemiring A] [CommSemiring K] [Fintype C]
    {d b : ℕ} {ι : A →+* K} {M : Fin b → Matrix C C K} {colour : Fin d ≃ C}
    {σ τ : SymPlGH.Statement.Signature A d} (hστ : σ = τ) (D : BinaryDrawing ι M colour τ)
    (hD : PortConnected D.graph) : PortConnected (BinaryDrawing.transport' hστ D).graph := by
  subst hστ
  exact hD

/-- Connections of a graph persist in its rim graph. -/
theorem conn_rimGraph {n : ℕ} {V E : Type} (G : PlanarHom.MultiGraph (Fin n ⊕ V) E) {a b : Fin n ⊕ V}
    (hab : Conn G a b) : Conn (rimGraph G) a b := by
  induction hab with
  | rel x y hxy =>
    obtain ⟨ε, hs, hd⟩ := hxy
    exact Relation.EqvGen.rel _ _ ⟨.inl ε, hs, hd⟩
  | refl x => exact Relation.EqvGen.refl x
  | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y z _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

/-- Consecutive equal values are all equal. -/
theorem eq_of_consecutive {α : Type} {n : ℕ} (x : Fin n → α)
    (hx : ∀ i : Fin (n - 1), x (pathSource i) = x (pathTarget i)) (p q : Fin n) : x p = x q := by
  have h0 : ∀ (k : ℕ) (hk : k < n), x ⟨k, hk⟩ = x ⟨0, by omega⟩ := by
    intro k
    induction k with
    | zero => intro hk; rfl
    | succ k ih =>
      intro hk
      have := hx ⟨k, by omega⟩
      simp only [pathSource, pathTarget] at this
      rw [← this, ih]
  exact (h0 p.val p.isLt).trans (h0 q.val q.isLt).symm

/-- A rim of block ties makes a boundary value block-local. -/
theorem rim_blockLocal {n : ℕ} {V E : Type} [Fintype V] [Fintype E] (G : PlanarHom.MultiGraph (Fin n ⊕ V) E)
    (W : E → Matrix (Fin (P.l + P.r)) (Fin (P.l + P.r)) F.K) (x : Fin n → Fin (P.l + P.r))
    (hx : ∃ p q, P.blockOf (x p) ≠ P.blockOf (x q)) :
    boundaryGraphValue (rimGraph G) (Sum.elim W fun _ => P.M P.blockTieLabel) (fun _ => 1) x = 0 := by
  rw [boundaryGraphValue_rim]
  obtain ⟨p, q, hpq⟩ := hx
  have : ¬ ∀ i : Fin (n - 1), P.blockOf (x (pathSource i)) = P.blockOf (x (pathTarget i)) :=
    fun hall => hpq (eq_of_consecutive (fun j => P.blockOf (x j)) hall p q)
  push Not at this
  obtain ⟨i, hi⟩ := this
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [P.blockTie]; simp [hi]), zero_mul]

/-- **A physical left signature**: a block-local signature on the native
colours drawn over the physical labels and joined to its ports. -/
structure PumpAtomData.PhysEntry where
  sig : SymPlGH.Statement.Signature F.K (P.l + P.r)
  draw : BinaryDrawing (RingHom.id F.K) P.M (Equiv.refl _) sig
  connected : PortConnected draw.graph
  blockLocal : ∀ x : Fin sig.arity → Fin (P.l + P.r),
    (∃ p q, P.blockOf (x p) ≠ P.blockOf (x q)) → sig.table x = 0

/-- The physical atom of a drawn atom as a physical left signature. -/
def atomEntry {n : ℕ} {f : Cycles.Tensor e} (A : P.Atom n f) : P.PhysEntry where
  sig := physSignature P A
  draw := physDrawing P A
  connected := fun v => by
    obtain ⟨p, hp⟩ := A.portConnected v
    exact ⟨p, conn_rimGraph _ hp⟩
  blockLocal x hx := by
    have hw : (fun ε => P.M (Sum.elim A.drawing.kind (fun _ => P.blockTieLabel) ε)) =
        Sum.elim (fun ε => P.M (A.drawing.kind ε))
          (fun _ : Fin (A.sig.arity - 1) => P.M P.blockTieLabel) := by
      funext y
      rcases y <;> rfl
    change boundaryGraphValue (rimGraph A.drawing.graph) _ (fun _ => 1) x = 0
    rw [hw]
    exact rim_blockLocal P _ _ x hx

/-- **A label edge**: one edge of the physical label `L` between two ports
tied by a root block tie. -/
def labelEdge (L : Fin P.b) : SymPlGH.Statement.Signature F.K (P.l + P.r) where
  arity := 2
  table x := boundaryGraphValue (rimGraph boundaryEdgeGraph)
    (fun ε => P.M (Sum.elim (fun _ => L) (fun _ => P.blockTieLabel) ε)) (fun _ => 1) x

/-- The label edge as a physical left signature. -/
def labelEntry (L : Fin P.b) : P.PhysEntry where
  sig := labelEdge P L
  draw :=
    { V := Empty
      E := Unit ⊕ Fin (2 - 1)
      graph := rimGraph boundaryEdgeGraph
      drawing := boundaryEdgeOrderedDrawing.rim
      kind := Sum.elim (fun _ => L) (fun _ => P.blockTieLabel)
      value _ := rfl }
  connected := fun v => v.elim
  blockLocal x hx := by
    have hw : (fun ε => P.M (Sum.elim (fun _ : Unit => L) (fun _ => P.blockTieLabel) ε)) =
        Sum.elim (fun _ : Unit => P.M L) (fun _ : Fin (2 - 1) => P.M P.blockTieLabel) := by
      funext y
      rcases y <;> rfl
    change boundaryGraphValue (rimGraph boundaryEdgeGraph) _ (fun _ => 1) x = 0
    rw [hw]
    exact rim_blockLocal P _ _ x hx

/-- **The physical palette** of a family of physical left signatures and `rc`
right signatures. -/
def physPalette {m : ℕ} (entries : Fin m → P.PhysEntry) (rc : ℕ) :
    SymPlGH.Statement.Palette F.K (P.l + P.r) :=
  ⟨List.ofFn fun i => (entries i).sig, List.replicate rc (physRight P)⟩

/-- The physical presentation of a family of physical left signatures. -/
abbrev physPresentation {m : ℕ} (entries : Fin m → P.PhysEntry) (rc : ℕ) :
    SymPlGH.Statement.Presentation (P.l + P.r) :=
  Cycles.exactPresentation F (physPalette P entries rc)

/-- **The rooted compilation of the physical palette** (Theorem 28.6) into plane
graphs over the physical labels with zero label charges. -/
theorem physPalette_rootedCompile {m : ℕ} (entries : Fin m → P.PhysEntry) (rc : ℕ) :
    RootedHolantCompileOn (UndirectedTallyPlaneValid (fun _ : Fin P.b => (0 : ℤ)))
      (physPresentation P entries rc) F P.M (RingHom.id F.K) (Equiv.refl (Fin (P.l + P.r)))
      P.blockOf := by
  have hL : ∀ i : Fin (physPresentation P entries rc).palette.left.length,
      (physPresentation P entries rc).palette.left.get i =
        (entries (Fin.cast List.length_ofFn i)).sig :=
    fun i => List.get_ofFn _ i
  have hR : ∀ i : Fin (physPresentation P entries rc).palette.right.length,
      (physPresentation P entries rc).palette.right.get i = physRight P :=
    fun i => List.eq_of_mem_replicate (List.get_mem _ i)
  let drawLeft : ∀ i : Fin (physPresentation P entries rc).palette.left.length,
      BinaryDrawing (RingHom.id F.K) P.M (Equiv.refl _) ((physPresentation P entries rc).palette.left.get i) :=
    fun i => BinaryDrawing.transport' (hL i) (entries _).draw
  let drawRight : ∀ i : Fin (physPresentation P entries rc).palette.right.length,
      BinaryDrawing (RingHom.id F.K) P.M (Equiv.refl _) ((physPresentation P entries rc).palette.right.get i) :=
    fun i => BinaryDrawing.transport' (hR i) (physRightDrawing P)
  have tally0 : ∀ {V E : Type} {_ : Fintype E} (G : PlanarHom.MultiGraph V E) (v : V),
      graphTally G (fun _ => (0 : ℤ)) v = 0 := by
    intro V E _ G v
    simp [graphTally]
  refine rootedHolantCompileOn_undirected (physPresentation P entries rc) drawLeft drawRight
    P.identityLabel P.blockTieLabel (fun _ => 0)
    (fun i v => tally0 (drawLeft i).graph (.inr v))
    (fun i p => by rw [add_zero]; exact tally0 (drawLeft i).graph (.inl p))
    (fun i v => tally0 (drawRight i).graph (.inr v))
    (fun i p => by rw [add_zero]; exact tally0 (drawRight i).graph (.inl p)) rfl
    P.blockOf (fun x y => by rw [P.blockTie x y]; congr) ?_ ?_ ?_ ?_
  · -- block locality
    intro σ hσ x hx
    rcases List.mem_append.mp hσ with hσ | hσ
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hσ
      exact (entries i).blockLocal x hx
    · obtain rfl : σ = physRight P := List.eq_of_mem_replicate hσ
      have hw : (fun ε => P.M (Sum.elim (fun _ : Unit => P.labelTieLabel) (fun _ => P.blockTieLabel) ε)) =
          Sum.elim (fun _ : Unit => P.M P.labelTieLabel) (fun _ : Fin (2 - 1) => P.M P.blockTieLabel) := by
        funext y
        rcases y <;> rfl
      change boundaryGraphValue (rimGraph boundaryEdgeGraph) _ (fun _ => 1) x = 0
      rw [hw]
      exact rim_blockLocal P _ _ x hx
  · -- the left drawings reach their ports
    intro i
    exact portConnected_transport' (hL i) _ (entries _).connected
  · intro i
    exact portConnected_transport' (hR i) _ (fun v => v.elim)
  · ext x y
    rw [P.identity]
    simp [Matrix.one_apply]

end SymPlGH.Hardness.Sorted.Pump
