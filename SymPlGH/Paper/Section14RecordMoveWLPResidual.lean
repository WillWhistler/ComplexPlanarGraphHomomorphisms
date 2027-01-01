module

public import SymPlGH.Paper.Section14RecordSubdivide
public import SymPlGH.Paper.Section14RecordMoveWLPDeadLeaf
public import SymPlGH.Paper.Section14RecordMoveM2Op
public import SymPlGH.Paper.Section14RecordMoveM2FacesOld
public import SymPlGH.Paper.Section14RecordMoveWLPDarts
public import SymPlGH.Paper.Section14OpenUnmarkedLeafSpotHub

/-!
# The unshaded doubled leaf when the outer face is the bigon beyond the leg of `P_z` (Lemma 14.11, Lemma 14.23)

When the face beyond the leg of the corner `P_z` of the hub is the outer face and has only the two darts `P_z` and
`φ P_z`, with `P_z` on the left shore (`Record.wlpResidual`), the outer face has no white corner on the left shore
away from the hub where the move could be read. The record operation then first subdivides the edge of `φ P_z` by two
vertices of degree two (`Record.subdivide`, with corner names fresh for the record, `Record.subFresh`), makes the move
for the term there (`wlpStep`, `wlpDead`) and brings the trees to normal form, and then contracts the second new
vertex, next to the hub (`m2Op`), which restores the edge (`wlpResidualOp`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack

namespace Record

variable (r : Record) (i : ℕ)

/-- A corner name larger than every corner name of the dart code and than the two marks. -/
def subFresh : ℕ := r.graph.cornerNames.foldr max 0 + markOne + markTwo + 1

/-- **The residual configuration of the unshaded doubled leaf** at `i`: the outer face (the first face) has two
darts, among them the corner `P_z` of the hub, which lies on the left shore. -/
def wlpResidual : Bool :=
  match r.faces with
  | outer :: _ => decide (r.graph.leafKi i ∈ outer.1 ∧ outer.1.length = 2 ∧
      r.graph.shore.getD (r.graph.leafKi i) false = false)
  | [] => false

/-- The dart `φ P_z` whose edge is subdivided. -/
def wlpSubDart : ℕ := r.graph.L (r.graph.R (r.graph.leafKi i))

/-- The record with the edge of `φ P_z` subdivided. -/
def wlpSub : Record := r.subdivide (r.wlpSubDart i) r.subFresh

/-- The dart `q₂` of the second new vertex, numbered after the move. -/
def wlpSubZ : ℕ := (r.wlpSub i).graph.leafRank i (r.graph.count + 3)

end Record

/-- **The unshaded doubled leaf in the residual configuration**: the subdivision, the move for the term with the
normal form of the trees, and the contraction of the second new vertex. -/
def wlpResidualOp {K : RecordKit} {Kt' : OpenKit} {letters' : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
    (ops : KitFormOps K Kt' letters' bank Gen) (lk : LeafEmission) (normRec : Record → Record) (r₁ : Record)
    (i : ℕ) : Option Record :=
  ((wlpStep ops lk (r₁.wlpSub i) i).map fun r' => normRec (wlpDead (r₁.wlpSub i) i r')).bind fun r₂ =>
    m2Op ops r₂ (r₁.wlpSubZ i)

/-! ## The residual configuration read on the state -/

section State

variable {D : Type} [Fintype D] [DecidableEq D]

/-- A cycle list of a permutation through a dart of period two has length two. -/
theorem IsCycleList.length_two {p : Equiv.Perm D} {l : List D} (h : IsCycleList p l) {x : D} (hx : x ∈ l)
    (h₂ : p (p x) = x) (h₁ : p x ≠ x) : l.length = 2 := by
  have hsub : ∀ y ∈ l, y = x ∨ y = p x := by
    intro y hy
    obtain ⟨i, -, -, hi⟩ := Equiv.Perm.SameCycle.exists_pow_eq p (h.sameCycle_of_mem hx hy)
    rw [← hi]
    clear hi hy
    induction i with
    | zero => exact .inl rfl
    | succ i ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      rcases ih with e | e <;> rw [e]
      · exact .inr rfl
      · exact .inl h₂
  have hpx : p x ∈ l := h.apply_mem hx
  have hle : l.length ≤ 2 := by
    have : l ⊆ [x, p x] := fun y hy => by
      rcases hsub y hy with rfl | rfl <;> simp
    have := (List.subperm_of_subset h.nodup this).length_le
    simpa using this
  have hge : 2 ≤ l.length := by
    have hs : ({x, p x} : Finset D) ⊆ l.toFinset := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl <;> simp [hx, hpx]
    have h2 : ({x, p x} : Finset D).card = 2 := Finset.card_pair h₁.symm
    have := Finset.card_le_card hs
    have := List.toFinset_card_le l
    omega
  omega

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}

open SymPlGH.Paper.Section14OpenUnmarked in
/-- **The residual configuration of the state is read by the record**: when the outer face of the state is a face
of length two through the corner `P_z` of the hub, on the left shore, the record that describes the state is in the
residual configuration at the dart of the leaf. -/
theorem wlpResidual_of_state {r : Record} {nm : Naming} {Y : OState D} {e : D ≃ Fin r.graph.count}
    (hD : DenotesE Kt K r nm e Y) (hu : UInv Kt letters decs PM Y) (hI : StageInv K letters r) {ds : List D}
    (hp : Y.pieces = [.face ds]) {d : D}
    (hres : Y.S.left⁻¹ (Y.S.right d) ∈ ds ∧ Y.C.shore (Y.S.left⁻¹ (Y.S.right d)) = false ∧
      facePerm Y.S (facePerm Y.S (Y.S.left⁻¹ (Y.S.right d))) = Y.S.left⁻¹ (Y.S.right d)) :
    r.wlpResidual (e d).val = true := by
  obtain ⟨hki, hsh, hφ⟩ := hres
  obtain ⟨-, ⟨hL, hR, hSh, -, -, -, -, ⟨outer, inner, hfaces, ⟨ds₀, hp₀, hfo⟩, -⟩⟩, -⟩ := hD
  rw [hp] at hp₀
  injection hp₀ with hp₀
  injection hp₀ with hds₀
  subst hds₀
  obtain ⟨-, j, t, hds, -⟩ := hfo
  have kie : r.graph.leafKi (e d).val = (e (Y.S.left⁻¹ (Y.S.right d))).val :=
    leafKi_enum (c := r.graph) e hL hR d
  have hout : outer ∈ r.faces := by rw [hfaces]; exact List.mem_cons_self
  have hlt : ∀ i ∈ outer.1, i < r.graph.count := hI.facesNodup.2.1 outer hout
  have hmem : (e (Y.S.left⁻¹ (Y.S.right d))).val ∈ outer.1 := by
    have : Y.S.left⁻¹ (Y.S.right d) ∈ dartsOf e outer.1 := by
      rw [hds] at hki; exact (List.mem_rotate).mp hki
    exact (mem_dartsOf e).mp this
  have hlen : outer.1.length = 2 := by
    rw [← dartsOf_length e outer.1 hlt, ← List.length_rotate _ j, ← hds]
    refine IsCycleList.length_two (uinv_outer_cycle hu hp) hki hφ ?_
    intro h
    have := Y.C.shore_at_next_face (Y.S.left⁻¹ (Y.S.right d))
    rw [h] at this
    cases hc : Y.C.shore (Y.S.left⁻¹ (Y.S.right d)) <;> rw [hc] at this <;> exact absurd this (by decide)
  unfold Record.wlpResidual
  rw [hfaces]
  simp only [decide_eq_true_eq]
  rw [kie]
  refine ⟨hmem, hlen, ?_⟩
  rw [← hSh]; exact hsh

end State

end SymPlGH.Paper.Section14Record
