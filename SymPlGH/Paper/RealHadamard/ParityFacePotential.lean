module

public import SymPlGH.Paper.RealHadamard.ParityLocal
public import PlanarHom.PlanarityLRGlobalEulerIsolates

@[expose] public section

attribute [local simp] Function.swap

/-!
# Face potentials of cycles on the computed planar rotation system

For a planar numbered multigraph, take the rotation system computed by the
left-right planarity test. Every mod-two cycle has a face potential: a function
on darts constant along faces whose values on the two darts of each edge differ
by the cycle's value. On each connected component with an edge, Euler's formula
`V + F = E + 2` holds for the restricted rotation system, and the dual-cut
theorem of the rotation system gives a potential there; the potentials of the
components are put together.
-/

namespace SymPlGH.Paper.RealHadamard

open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.PlanarityLRRealization PlanarHom.Complexity PlanarHom.FinitePermutationCycles

variable (g : MixedCode) {bt ut : ℕ} (hp : g.PlanarValid bt ut)

/-- The computed rotation system of a planar numbered multigraph. -/
noncomputable abbrev lrRows : RotationRows (g.toMultiGraph hp.1) :=
  directRotationRows g hp.1 (PlanarityLRConstraints.decideAligned g).2

/-- The component of a dart, named by its root. -/
def dartRoot (a : Dart (Fin g.edges.length)) : ℕ :=
  PlanarityLRDirect.componentRoot g (PlanarityLRRawConstraints.source g a.1.val)

/-- A dart as a dart of the component graph of its root. -/
def dartIn (r : ℕ) (a : Dart (Fin g.edges.length)) (h : dartRoot g a = r) :
    Dart (ComponentEdge g r) :=
  (⟨a.1, h⟩, a.2)

include hp in
theorem dartRoot_spec (a : Dart (Fin g.edges.length)) :
    dartRoot g a < g.vertices ∧ PlanarityDepthFirstSearch.height g (dartRoot g a) = 0 := by
  have h := original_host_componentRoot g hp.1 a
  have hs := PlanarityLRDirect.componentRoot_spec g ((g.toMultiGraph hp.1).dartPair a).1.isLt
  rw [h] at hs
  exact ⟨hs.1, hs.2.2⟩

theorem dartRoot_facePerm (a : Dart (Fin g.edges.length)) :
    dartRoot g ((lrRows g hp).facePerm a) = dartRoot g a := by
  have h1 := original_host_componentRoot g hp.1 ((lrRows g hp).facePerm a)
  have h2 := original_host_componentRoot g hp.1 (reversePerm _ a)
  rw [RotationRows.facePerm_host] at h1
  exact h1.symm.trans h2

variable {g}

/-- A cycle restricted to a component is a cycle of the component graph. -/
theorem component_boundary (r : ℕ) (x : Fin g.edges.length → ZMod 2)
    (hx : ((g.toMultiGraph hp.1).coboundaryMatrix (ZMod 2)).transpose.mulVec x = 0) :
    ((componentGraph g hp.1 r).coboundaryMatrix (ZMod 2)).transpose.mulVec
      (fun e => x e.val) = 0 := by
  classical
  funext u
  have hu := congrFun hx u.val
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply] at hu ⊢
  let P : Fin g.edges.length → Prop := fun e =>
    PlanarityLRDirect.componentRoot g (PlanarityLRRawConstraints.source g e.val) = r
  let F : Fin g.edges.length → ZMod 2 := fun e =>
    (g.toMultiGraph hp.1).coboundaryMatrix (ZMod 2) e u.val * x e
  have hzero : ∑ e : {e // ¬ P e}, F e.val = 0 := by
    refine Finset.sum_eq_zero fun e _ => ?_
    have hs : (g.toMultiGraph hp.1).src e.val ≠ u.val := by
      intro h
      apply e.2
      have := original_host_componentRoot g hp.1 (e.val, true)
      simp only [dartPair, ite_true] at this
      show _ = r
      rw [← this, h]
      exact u.2
    have hd : (g.toMultiGraph hp.1).dst e.val ≠ u.val := by
      intro h
      apply e.2
      have := original_host_componentRoot g hp.1 (e.val, false)
      simp only [dartPair, Bool.false_eq_true, ite_false] at this
      show _ = r
      rw [← this, h]
      exact u.2
    simp [F, coboundaryMatrix, hs, hd]
  have hsplit : ∑ e : {e // P e}, F e.val = ∑ e, F e := by
    rw [← Fintype.sum_subtype_add_sum_subtype P F, hzero, add_zero]
  have hentry : ∀ e : ComponentEdge g r,
      (componentGraph g hp.1 r).coboundaryMatrix (ZMod 2) e u =
        (g.toMultiGraph hp.1).coboundaryMatrix (ZMod 2) e.val u.val := by
    intro e
    have hs : ((componentGraph g hp.1 r).src e = u) ↔ (g.toMultiGraph hp.1).src e.val = u.val :=
      Subtype.ext_iff
    have hd : ((componentGraph g hp.1 r).dst e = u) ↔ (g.toMultiGraph hp.1).dst e.val = u.val :=
      Subtype.ext_iff
    unfold coboundaryMatrix
    by_cases h1 : (g.toMultiGraph hp.1).src e.val = u.val <;>
      by_cases h2 : (g.toMultiGraph hp.1).dst e.val = u.val <;>
      simp [h1, h2, hs.mpr, hd.mpr, mt hs.mp, mt hd.mp]
  calc ∑ e : ComponentEdge g r, (componentGraph g hp.1 r).coboundaryMatrix (ZMod 2) e u * x e.val
      = ∑ e : {e // P e}, F e.val := Finset.sum_congr rfl fun e _ => by rw [hentry]
    _ = ∑ e, F e := hsplit
    _ = 0 := hu

/-- The conditions under which a component graph receives a face potential. -/
def ComponentGood (x : Fin g.edges.length → ZMod 2) (r : ℕ) : Prop :=
  r < g.vertices ∧ PlanarityDepthFirstSearch.height g r = 0 ∧ Nonempty (ComponentEdge g r) ∧
    ((componentGraph g hp.1 r).coboundaryMatrix (ZMod 2)).transpose.mulVec (fun e => x e.val) = 0

/-- Euler's formula `V + F = E + 2` for the rotation system of a component with an
edge. -/
theorem component_euler (r : ℕ) (hr : r < g.vertices)
    (h0 : PlanarityDepthFirstSearch.height g r = 0) [Nonempty (ComponentEdge g r)] :
    Fintype.card (ComponentVertex g r) +
        Fintype.card (componentRows g hp.1 r (lrRows g hp)).Face =
      Fintype.card (ComponentEdge g r) + 2 := by
  have e := planar_computed_component_euler g hp ⟨r, hr⟩ h0
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
  exact e

/-- A face potential on a component graph with an edge. -/
theorem exists_componentPotential (x : Fin g.edges.length → ZMod 2) (r : ℕ)
    (h : ComponentGood hp x r) :
    ∃ P : Dart (ComponentEdge g r) → ZMod 2,
      (∀ a, P ((componentRows g hp.1 r (lrRows g hp)).facePerm a) = P a) ∧
        ∀ e, P (e, true) - P (e, false) = x e.val := by
  obtain ⟨hr, h0, hne, hb⟩ := h
  obtain ⟨f, -, hf⟩ := (componentRows g hp.1 r (lrRows g hp)).exists_face_potential
    (Classical.arbitrary _, true) (componentGraph_connected g hp.1 ⟨r, hr⟩ h0)
    (component_euler hp r hr h0) _ hb
  exact ⟨fun a => f ((componentRows g hp.1 r (lrRows g hp)).faceOf a),
    fun a => by simp only [RotationRows.faceOf_facePerm], hf⟩

open Classical in
/-- A face potential on each component graph that has an edge; zero elsewhere. -/
noncomputable def componentPotential (x : Fin g.edges.length → ZMod 2) (r : ℕ) :
    Dart (ComponentEdge g r) → ZMod 2 :=
  if h : ComponentGood hp x r then Classical.choose (exists_componentPotential hp x r h)
  else fun _ => 0

theorem componentPotential_spec (x : Fin g.edges.length → ZMod 2) (r : ℕ)
    (h : ComponentGood hp x r) :
    (∀ a, componentPotential hp x r ((componentRows g hp.1 r (lrRows g hp)).facePerm a) =
        componentPotential hp x r a) ∧
      ∀ e, componentPotential hp x r (e, true) - componentPotential hp x r (e, false) =
          x e.val := by
  have he : componentPotential hp x r = Classical.choose (exists_componentPotential hp x r h) := by
    simp only [componentPotential, h, ↓reduceDIte]
  rw [he]
  exact Classical.choose_spec (exists_componentPotential hp x r h)

theorem lift_dartIn (r : ℕ) (b : Dart (Fin g.edges.length)) (h : dartRoot g b = r) :
    componentDartLift g r (dartIn g r b h) = b := rfl

theorem facePerm_componentRows (r : ℕ) :
    (componentRows g hp.1 r (lrRows g hp)).facePerm = componentFace g hp.1 r (lrRows g hp) := by
  unfold componentFace RotationRows.facePerm
  rw [Equiv.Perm.mul_def]

/-- **Face potentials on a planar rotation system.** On the computed rotation
system of a planar numbered multigraph, every mod-two cycle has a face
potential. -/
noncomputable def facePotentialOf (x : Fin g.edges.length → ZMod 2)
    (hx : ((g.toMultiGraph hp.1).coboundaryMatrix (ZMod 2)).transpose.mulVec x = 0) :
    FacePotential (lrRows g hp) x where
  pot a := componentPotential hp x (dartRoot g a) (dartIn g (dartRoot g a) a rfl)
  face a := by
    have key : ∀ (r : ℕ) (b : Dart (Fin g.edges.length)) (hb : dartRoot g b = r),
        componentPotential hp x (dartRoot g b) (dartIn g (dartRoot g b) b rfl) =
          componentPotential hp x r (dartIn g r b hb) := by
      intro r b hb; subst hb; rfl
    have hr := dartRoot_facePerm g hp a
    rw [key (dartRoot g a) _ hr]
    have hlift : dartIn g (dartRoot g a) ((lrRows g hp).facePerm a) hr =
        (componentRows g hp.1 (dartRoot g a) (lrRows g hp)).facePerm (dartIn g _ a rfl) := by
      apply componentDartLift_injective g (dartRoot g a)
      rw [lift_dartIn, facePerm_componentRows, componentFace_lift, lift_dartIn,
        Equiv.Perm.mul_apply, RotationRows.facePerm, Equiv.trans_apply]
    rw [hlift]
    have hspec := (componentPotential_spec hp x (dartRoot g a)
      ⟨(dartRoot_spec g hp a).1, (dartRoot_spec g hp a).2, ⟨⟨a.1, rfl⟩⟩,
        component_boundary hp _ x hx⟩).1
    exact hspec _
  cross e := by
    have hspec := (componentPotential_spec hp x (dartRoot g (e, true))
      ⟨(dartRoot_spec g hp (e, true)).1, (dartRoot_spec g hp (e, true)).2, ⟨⟨e, rfl⟩⟩,
        component_boundary hp _ x hx⟩).2 ⟨e, rfl⟩
    exact hspec

end SymPlGH.Paper.RealHadamard
