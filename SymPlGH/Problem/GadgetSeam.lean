module

public import SymPlGH.Problem.DrawnGadget
public import SymPlGH.Hardness.Ordinary.BalancedLibrary

@[expose] public section

attribute [local simp] Function.swap

/-!
# Joining two drawn gadgets along a boundary interval

Two drawn gadgets whose last `k` ports correspond are joined along them
(`Gadget.seam`): the joined ports become private vertices, the first `a`
ports of the first gadget come first, then the first `c` ports of the second
gadget in reverse order. The drawing is the seam join of ordered boundary
drawings (`SplitBoundaryDrawing.joinOrderedSeam`), so the joined gadget is
plane. Its value is the sum over the joined ports of the product of the two
values (`seam_value`); zero tallies and linkage are kept (`seam_tallied`,
`seam_linked`).
-/

noncomputable section

namespace SymPlGH.Drawn

open PlanarHom PlanarHom.MultiGraph SymPlGH SymPlGH.Hardness.Ordinary
open scoped Classical BigOperators

variable {b : ℕ}

/-- **The seam join of two gadgets** along their last `k` ports. -/
def Gadget.seam {a k c : ℕ} (g : Gadget b (a + k)) (g' : Gadget b (c + k)) : Gadget b (a + c) :=
  ⟨Fin k ⊕ (g.V ⊕ g'.V), g.E ⊕ g'.E, boundarySeamGraph (splitBoundaryGraph g.graph) (splitBoundaryGraph g'.graph),
    SplitBoundaryDrawing.joinOrderedSeam g.drawing g'.drawing, Sum.elim g.kind g'.kind⟩

section Value

variable {C K : Type} [Fintype C] [Field K] (M : Fin b → Matrix C C K)

private theorem oneSort_value {I V E : Type} [Fintype I] [Fintype V] [Fintype E]
    (G : MultiGraph (I ⊕ V) E) (A : E → Matrix C C K) (pins : I → C) :
    typedBoundaryGraphValue G A (fun _ => ()) (fun _ => ()) pins =
      boundaryGraphValue G A (fun _ => 1) pins := by
  rw [typedBoundaryGraphValue_eq_pinned G A (fun _ => ()) (fun _ => ()) pins (fun _ => rfl)]
  simp only [ite_true, boundaryGraphValue]

private theorem oneSort_split {a b' : ℕ} {V E : Type} [Fintype V] [Fintype E]
    (G : MultiGraph (Fin (a + b') ⊕ V) E) (A : E → Matrix C C K) (x : Fin a → C) (z : Fin b' → C) :
    splitTypedSeamValue (splitBoundaryGraph G) A (fun _ => ()) (fun _ => ()) x z =
      boundaryGraphValue G A (fun _ => 1) (Fin.append x z) :=
  (splitTypedSeamValue_splitBoundaryGraph G A (fun _ => ()) (fun _ => ()) x z).trans
    (oneSort_value G A _)

/-- **The value of a seam join.** -/
theorem seam_value {a k c : ℕ} (g : Gadget b (a + k)) (g' : Gadget b (c + k)) (pins : Fin (a + c) → C) :
    (g.seam g').value M pins = ∑ z : Fin k → C,
      g.value M (Fin.append (fun i : Fin a => pins (Fin.castAdd c i)) z) *
        g'.value M (Fin.append (fun j : Fin c => pins (Fin.natAdd a j.rev)) z) := by
  let x (i : Fin a) := pins (Fin.castAdd c i)
  let y (j : Fin c) := pins (Fin.natAdd a j.rev)
  have order : Fin.append x (y ∘ Fin.rev) = pins := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
      simp only [Fin.append_left, Fin.append_right, Function.comp_apply, x, y, Fin.rev_rev]
  have sorts : boundarySeamSort (fun _ : Fin a ⊕ (Fin k ⊕ g.V) => ())
      (fun _ : Fin c ⊕ (Fin k ⊕ g'.V) => ()) = fun _ => () :=
    funext fun _ => Subsingleton.elim _ _
  have read := typedBoundaryGraphValue_boundarySeam_all
    (fun _ => ()) (fun _ => ()) (splitBoundaryGraph g.graph) (splitBoundaryGraph g'.graph)
    (fun ε => M (g.kind ε)) (fun ε => M (g'.kind ε)) (fun _ => ()) (fun _ => rfl) x y
  rw [sorts, order, oneSort_value] at read
  simp only [oneSort_split] at read
  have labels : (Sum.elim (fun ε => M (g.kind ε)) (fun ε => M (g'.kind ε)) : g.E ⊕ g'.E → Matrix C C K) =
      fun ε => M (Sum.elim g.kind g'.kind ε) := by
    funext ε
    rcases ε with ε | ε <;> rfl
  rw [labels] at read
  exact read

end Value

/-! ### Tallies and linkage -/

/-- **A seam join of gadgets with zero tallies has zero tallies.** -/
theorem seam_tallied (charge : Fin b → ℤ) {a k c : ℕ} (g : Gadget b (a + k)) (g' : Gadget b (c + k))
    (hg : Tallied g charge fun _ => 0) (hg' : Tallied g' charge fun _ => 0) :
    Tallied (g.seam g') charge fun _ => 0 := by
  have zG : ∀ x, tallyU g.graph (charge ∘ g.kind) x = 0 := by
    rintro (p | v)
    · exact hg.2 p
    · exact hg.1 v
  have zH : ∀ x, tallyU g'.graph (charge ∘ g'.kind) x = 0 := by
    rintro (p | v)
    · exact hg'.2 p
    · exact hg'.1 v
  have zG' := tallyU_reindex_zero g.graph splitBoundaryVertexEquiv.symm (Equiv.refl g.E) _ zG
  have zH' := tallyU_reindex_zero g'.graph splitBoundaryVertexEquiv.symm (Equiv.refl g'.E) _ zH
  have all : ∀ x, SymPlGH.HolantNetwork.graphTally (g.seam g').graph
      (fun e => charge ((g.seam g').kind e)) x = 0 := by
    intro x
    have := tallyU_union_zero (splitBoundaryGraph g.graph) (splitBoundaryGraph g'.graph) seamLeft seamRight
      (charge ∘ g.kind) (charge ∘ g'.kind) zG' zH' x
    have e : (fun e => charge ((g.seam g').kind e)) = Sum.elim (charge ∘ g.kind) (charge ∘ g'.kind) := by
      funext ε
      rcases ε with ε | ε <;> rfl
    rw [e]
    exact this
  exact ⟨fun v => all _, fun p => all _⟩

/-- Every two vertices of the gadget are joined. -/
def Connected {n : ℕ} (g : Gadget b n) : Prop := ∀ x y, SymPlGH.HolantNetwork.Conn g.graph x y

/-- A linked gadget is connected. -/
theorem connected_of_linked {n : ℕ} (g : Gadget b (n + 1)) (h : Linked g) : Connected g :=
  fun x y => (h x).trans' (h y).symm'

/-- A connected gadget is linked. -/
theorem linked_of_connected {n : ℕ} (g : Gadget b (n + 1)) (h : Connected g) : Linked g :=
  fun x => h x _

open SymPlGH.HolantNetwork in
/-- **A seam join of connected gadgets along at least one port is connected.** -/
theorem seam_connected {a k c : ℕ} (g : Gadget b (a + (k + 1))) (g' : Gadget b (c + (k + 1)))
    (hg : Connected g) (hg' : Connected g') : Connected (g.seam g') := by
  have cL : ∀ u u' : Fin a ⊕ (Fin (k + 1) ⊕ g.V),
      Conn (g.seam g').graph (seamLeft u) (seamLeft u') := by
    intro u u'
    have h := Conn.reindex splitBoundaryVertexEquiv.symm (Equiv.refl _)
      (hg (splitBoundaryVertexEquiv u) (splitBoundaryVertexEquiv u'))
    simp only [Equiv.symm_apply_apply] at h
    exact Conn.map seamLeft (fun e => ⟨.inl e, rfl, rfl⟩) h
  have cR : ∀ u u' : Fin c ⊕ (Fin (k + 1) ⊕ g'.V),
      Conn (g.seam g').graph (seamRight u) (seamRight u') := by
    intro u u'
    have h := Conn.reindex splitBoundaryVertexEquiv.symm (Equiv.refl _)
      (hg' (splitBoundaryVertexEquiv u) (splitBoundaryVertexEquiv u'))
    simp only [Equiv.symm_apply_apply] at h
    exact Conn.map seamRight (fun e => ⟨.inr e, rfl, rfl⟩) h
  let base : Fin (a + c) ⊕ (g.seam g').V := .inr (.inl 0)
  have toBase : ∀ x, Conn (g.seam g').graph x base := by
    rintro (i | (j | (v | w)))
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · exact cL (.inl j) (.inr (.inl 0))
      · have e : (seamRight (.inl j.rev) : Fin (a + c) ⊕ (g.seam g').V) =
            .inl (Fin.natAdd a j) := by simp [seamRight]
        have := cR (.inl j.rev) (.inr (.inl 0))
        rw [e] at this
        exact this
    · exact cL (.inr (.inl j)) (.inr (.inl 0))
    · exact cL (.inr (.inr v)) (.inr (.inl 0))
    · exact cR (.inr (.inr w)) (.inr (.inl 0))
  exact fun x y => (toBase x).trans' (toBase y).symm'

open SymPlGH.HolantNetwork in
/-- A new first port joined to the old last port is linked. -/
theorem rot_bare_adj_linked {n : ℕ} (g : Gadget b (n + 1)) (k : Fin b) (h : Linked g) :
    Linked (adj (rot (bare g)) ⟨0, by omega⟩ k) := by
  let vtx : Fin (n + 2) ⊕ g.V ≃ Fin (n + 2) ⊕ g.V := (finRotate (n + 2)).sumCongr (Equiv.refl _)
  have old : ∀ y : Fin (n + 1) ⊕ g.V, Conn (adj (rot (bare g)) ⟨0, by omega⟩ k).graph
      (vtx (Sum.map Fin.succ id y)) (vtx (Sum.map Fin.succ id (.inl 0))) := by
    intro y
    have h1 := Conn.map (H := (bare g).graph) (Sum.map Fin.succ id) (fun e => ⟨e, rfl, rfl⟩) (h y)
    have h2 : Conn (rot (bare g)).graph (vtx (Sum.map Fin.succ id y)) (vtx (Sum.map Fin.succ id (.inl 0))) :=
      Conn.reindex vtx (Equiv.refl _) h1
    exact conn_withEdge _ _ h2
  have last : vtx (Sum.map Fin.succ id (.inl (Fin.last n))) = .inl 0 := by
    simp only [vtx, Equiv.sumCongr_apply, Sum.map_inl, Fin.succ_last]
    rw [finRotate_last]
  have new : vtx (.inl 0) = .inl 1 := by
    simp [vtx]
  have edge : Conn (adj (rot (bare g)) ⟨0, by omega⟩ k).graph (.inl 0) (.inl 1) :=
    Conn.edge (adj (rot (bare g)) ⟨0, by omega⟩ k).graph (.inr ())
  have toZero : ∀ y : Fin (n + 1) ⊕ g.V, Conn (adj (rot (bare g)) ⟨0, by omega⟩ k).graph
      (vtx (Sum.map Fin.succ id y)) (.inl 0) := by
    intro y
    have := (old y).trans' (old (.inl (Fin.last n))).symm'
    rw [last] at this
    exact this
  intro x
  have hx : vtx (vtx.symm x) = x := vtx.apply_symm_apply x
  rw [← hx]
  rcases vtx.symm x with i | v
  · refine Fin.cases ?_ (fun i => toZero (.inl i)) i
    rw [new]
    exact edge.symm'
  · exact toZero (.inr v)

/-- Zero tallies survive a bare port. -/
theorem bare_tallied_zero (charge : Fin b → ℤ) {n : ℕ} (g : Gadget b (n + 1)) (h : Tallied g charge fun _ => 0) :
    Tallied (bare g) charge fun _ => 0 :=
  (bare_tallied charge g h).congr charge (by funext p; refine Fin.cases rfl (fun _ => rfl) p)

/-- Zero tallies survive an edge of charge zero. -/
theorem adj_tallied_zero (charge : Fin b → ℤ) {n : ℕ} (g : Gadget b n) (i : Fin (n - 1)) (k : Fin b)
    (hk : charge k = 0) (h : Tallied g charge fun _ => 0) : Tallied (adj g i k) charge fun _ => 0 :=
  (adj_tallied charge g i k h).congr charge (by funext p; simp [hk])

/-- Zero tallies survive a rotation. -/
theorem rot_tallied_zero (charge : Fin b → ℤ) {n : ℕ} (g : Gadget b (n + 2)) (h : Tallied g charge fun _ => 0) :
    Tallied (rot g) charge fun _ => 0 :=
  (rot_tallied charge g h).congr charge rfl

/-- **The mirror image**: the ports in reverse order. -/
def Gadget.refl {n : ℕ} (g : Gadget b n) : Gadget b n :=
  ⟨g.V, g.E, reflectedBoundaryGraph g.graph, g.drawing.reflectBoundary, g.kind⟩

/-- The reflected gadget has at `x` the value of the gadget at the reversed assignment. -/
theorem refl_value {C K : Type} [Fintype C] [Field K] (M : Fin b → Matrix C C K) {n : ℕ} (g : Gadget b n)
    (x : Fin n → C) : g.refl.value M x = g.value M (x ∘ Fin.rev) :=
  boundaryGraphValue_reindex_ports g.graph Fin.revPerm _ _ x

open SymPlGH.HolantNetwork in
/-- Reflecting a connected gadget gives a connected gadget. -/
theorem refl_connected {n : ℕ} (g : Gadget b n) (h : Connected g) : Connected g.refl := by
  let vtx : Fin n ⊕ g.V ≃ Fin n ⊕ g.V := (Fin.revPerm (n := n)).sumCongr (Equiv.refl _)
  intro x y
  obtain ⟨x', rfl⟩ := vtx.surjective x
  obtain ⟨y', rfl⟩ := vtx.surjective y
  exact Conn.reindex vtx (Equiv.refl _) (h x' y')

/-- Reflecting a gadget of zero tally gives a gadget of zero tally. -/
theorem refl_tallied_zero (charge : Fin b → ℤ) {n : ℕ} (g : Gadget b n) (h : Tallied g charge fun _ => 0) :
    Tallied g.refl charge fun _ => 0 := by
  let vtx : Fin n ⊕ g.V ≃ Fin n ⊕ g.V := (Fin.revPerm (n := n)).sumCongr (Equiv.refl _)
  have tr : ∀ y, SymPlGH.HolantNetwork.graphTally g.refl.graph (fun e => charge (g.refl.kind e)) (vtx y) =
      SymPlGH.HolantNetwork.graphTally g.graph (fun e => charge (g.kind e)) y :=
    fun y => SymPlGH.HolantNetwork.graphTally_reindex g.graph (fun e => charge (g.kind e)) vtx (Equiv.refl _) y
  refine ⟨fun v => (tr (.inr v)).trans (h.1 v), fun p => ?_⟩
  have := tr (.inl (Fin.rev p))
  simp only [vtx, Equiv.sumCongr_apply, Sum.map_inl, Fin.revPerm_apply, Fin.rev_rev] at this
  exact this.trans (h.2 _)

open SymPlGH.HolantNetwork in
/-- Rotation keeps a gadget connected. -/
theorem rot_connected {n : ℕ} (g : Gadget b (n + 2)) (h : Connected g) : Connected (rot g) := by
  let vtx : Fin (n + 2) ⊕ g.V ≃ Fin (n + 2) ⊕ g.V := (finRotate (n + 2)).sumCongr (Equiv.refl _)
  intro x y
  obtain ⟨x', rfl⟩ := vtx.surjective x
  obtain ⟨y', rfl⟩ := vtx.surjective y
  exact Conn.reindex vtx (Equiv.refl _) (h x' y')

end SymPlGH.Drawn
