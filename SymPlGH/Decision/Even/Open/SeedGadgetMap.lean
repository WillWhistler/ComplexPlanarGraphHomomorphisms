module

public import SymPlGH.Decision.Even.Open.SeedJoinMap
public import SymPlGH.Decision.Even.Open.SeedCut

/-!
# A plane rotation of a gadget with its two ports on one face

See Section 42. A connected gadget with an ordered
drawing, every vertex on an edge, has a plane rotation of its darts `(e, side)` (`side = false` at the end of `e` on
`L`, `true` at its end on `R`) whose cycles are its vertices, with a face through both ports (`exists_gadgetRot`): the
gadget joined at its ports is plane (`joinSystem_plane`), and deleting the new edge keeps it plane and merges the two
faces at that edge (`erasePairedEdge_plane`, `erasePairedEdge_face_sameCycle`), since the components are kept.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.TwoSorted SymPlGH.Source SymPlGH.Source.Permutation

section Conn

variable {α V : Type} (S : PermutationSystem α) (host : α → V)

/-- **A system over a connected graph is connected**: when the rotation cycles contain the darts of one vertex and the
pairing joins the ends of edges, darts at vertices joined by a path are connected. -/
theorem connected_of_hosts [Finite α] (hcyc : ∀ x y, host x = host y → S.left.SameCycle x y)
    (hsurj : ∀ v, ∃ x, host x = v) {u v : V}
    (huv : Relation.EqvGen (fun u v => ∃ x, host x = u ∧ host (S.right x) = v) u v) :
    ∀ x y, host x = u → host y = v → S.Connected x y := by
  induction huv with
  | rel u v h =>
      obtain ⟨z, hz, hz'⟩ := h
      intro x y hx hy
      have h₁ : S.Connected x z := S.connected_of_left_sameCycle (hcyc x z (hx.trans hz.symm))
      have h₂ : S.Connected z (S.right z) := S.connected_of_right_sameCycle ⟨1, by simp⟩
      have h₃ : S.Connected (S.right z) y := S.connected_of_left_sameCycle (hcyc _ y (hz'.trans hy.symm))
      exact (h₁.trans _ _ _ h₂).trans _ _ _ h₃
  | refl u =>
      intro x y hx hy
      exact S.connected_of_left_sameCycle (hcyc x y (hx.trans hy.symm))
  | symm u v _ ih =>
      intro x y hx hy
      exact (ih y x hy hx).symm
  | trans u v w _ _ ih₁ ih₂ =>
      intro x y hx hy
      obtain ⟨z, hz⟩ := hsurj v
      exact (ih₁ x z hx hz).trans _ _ _ (ih₂ z y hz hy)

/-- A nonempty connected system has one component. -/
theorem componentCount_eq_one_of_connected (hne : Nonempty α) (h : ∀ x y, S.Connected x y) :
    S.componentCount = 1 := by
  unfold PermutationSystem.componentCount
  apply Nat.card_eq_one_iff_unique.mpr
  exact ⟨⟨fun p q => Quotient.inductionOn₂ p q fun x y => Quotient.sound (h x y)⟩, ⟨Quotient.mk _ hne.some⟩⟩

end Conn

section Gadget

variable (G : PlaneInput) (ports : Fin 2 ↪ ShoreVertices G.val)

/-- The edge relation of a gadget. -/
abbrev GadgetStep : ShoreVertices G.val → ShoreVertices G.val → Prop :=
  SymPlGH.Algorithm.Pfaffian.EndpointStep (G.val.toGraph (Classical.choose G.property)).src
    (G.val.toGraph (Classical.choose G.property)).dst

/-- The darts of the gadget are the darts of the joined code off the new edge. -/
def oldEquiv : Fin G.val.edges.length × Bool ≃ PairSurvivor (newDart G ports false) (newDart G ports true) where
  toFun x := ⟨oldDart G ports x, fun h => by
      have := congrArg (fun d => d.1.val) h
      simp only [oldDart, newDart, joinEdge_inl_val, joinEdge_inr_val] at this
      exact absurd x.1.isLt (by omega),
    fun h => by
      have := congrArg (fun d => d.1.val) h
      simp only [oldDart, newDart, joinEdge_inl_val, joinEdge_inr_val] at this
      exact absurd x.1.isLt (by omega)⟩
  invFun y := (⟨y.val.1.val, by
      have h₁ := y.val.1.isLt
      have h₂ := joinCode_length G.val (ports 0) (ports 1)
      have hne : y.val.1.val ≠ G.val.edges.length := fun h => by
        have hy : y.val.1 = joinEdge G.val (ports 0) (ports 1) (.inr ()) :=
          Fin.ext (h.trans (joinEdge_inr_val _ _ _ _).symm)
        rcases hs : y.val.2 with _ | _
        · exact y.prop.1 (Prod.ext hy hs)
        · exact y.prop.2 (Prod.ext hy hs)
      omega⟩, y.val.2)
  left_inv x := by
    rcases x with ⟨e, s⟩
    rfl
  right_inv y := by
    apply Subtype.ext
    apply Prod.ext
    · apply Fin.ext
      rfl
    · rfl

/-- The old dart equivalence sends a dart to its old dart. -/
theorem oldEquiv_val (x : Fin G.val.edges.length × Bool) : (oldEquiv G ports x).val = oldDart G ports x := rfl

/-- The reversal of the side of a dart of the gadget. -/
abbrev gadgetFlip : Equiv.Perm (Fin G.val.edges.length × Bool) := PlanarHom.PlanarityLRRealization.reversePerm _

/-- The gadget flip keeps the edge and flips the side. -/
theorem gadgetFlip_apply (x : Fin G.val.edges.length × Bool) : gadgetFlip G x = (x.1, !x.2) := rfl

/-- The two new darts differ. -/
theorem newDart_ne : newDart G ports false ≠ newDart G ports true := fun h => by
  have := congrArg Prod.snd h
  simp [newDart] at this

/-- The pairing of the join system is an involution. -/
theorem joinSystem_involutive : Function.Involutive (joinSystem G ports).right := fun x => by
  rw [joinSystem_right, joinSystem_right, Bool.not_not]

/-- The pairing of the join system has no fixed points. -/
theorem joinSystem_free (x : JoinDart G ports) : (joinSystem G ports).right x ≠ x := fun h => by
  have := congrArg Prod.snd h
  rw [joinSystem_right] at this
  exact Bool.not_ne_self _ this

/-- The rotation of the join keeps the host of a dart. -/
theorem joinHost_rot (x : JoinDart G ports) : joinHost G ports (joinRot G ports x) = joinHost G ports x :=
  ((joinRot_sameCycle G ports _ _).mp ⟨1, by simp⟩).symm

/-- **The gadget joined at its ports with the new edge deleted.** -/
def gadgetCut : PermutationSystem (PairSurvivor (newDart G ports false) (newDart G ports true)) :=
  (joinSystem G ports).erasePairedEdge _ _ (newDart_ne G ports)

/-- The left map of the gadget cut is the join rotation with the two new darts erased. -/
theorem gadgetCut_left : (gadgetCut G ports).left =
    erasePair (joinRot G ports) (newDart G ports false) (newDart G ports true) (newDart_ne G ports) := rfl

/-- The pairing of the gadget cut is the join pairing on surviving darts. -/
theorem gadgetCut_right_val (x : PairSurvivor (newDart G ports false) (newDart G ports true)) :
    ((gadgetCut G ports).right x).val = (joinSystem G ports).right x.val :=
  erasePair_paired_apply_val _ _ _ (newDart_ne G ports) rfl (joinSystem_involutive G ports) x

/-- **The rotation of the gadget**: the rotation of the joined code with the new edge bypassed. -/
def gadgetRot : Equiv.Perm (Fin G.val.edges.length × Bool) := (oldEquiv G ports).symm.permCongr (gadgetCut G ports).left

/-- The old dart equivalence carries the gadget rotation to the left map of the cut. -/
theorem oldEquiv_gadgetRot (x : Fin G.val.edges.length × Bool) :
    oldEquiv G ports (gadgetRot G ports x) = (gadgetCut G ports).left (oldEquiv G ports x) := by
  rw [gadgetRot, Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply]

/-- The old dart equivalence carries the gadget flip to the pairing of the cut. -/
theorem oldEquiv_gadgetFlip (x : Fin G.val.edges.length × Bool) :
    oldEquiv G ports (gadgetFlip G x) = (gadgetCut G ports).right (oldEquiv G ports x) := by
  apply Subtype.ext
  rw [gadgetCut_right_val]
  rfl

/-- The gadget flip is the pairing of the cut transported to the gadget darts. -/
theorem gadgetFlip_eq : gadgetFlip G = (oldEquiv G ports).symm.permCongr (gadgetCut G ports).right := by
  refine Equiv.ext fun x => ?_
  rw [Equiv.permCongr_apply, Equiv.symm_symm, ← oldEquiv_gadgetFlip, Equiv.symm_apply_apply]

/-- **The cycles of the rotation of the gadget are its vertices.** -/
theorem gadgetRot_sameCycle (x y : Fin G.val.edges.length × Bool) :
    (gadgetRot G ports).SameCycle x y ↔ gadgetHost G x = gadgetHost G y := by
  rw [gadgetRot, sameCycle_permCongr, Equiv.symm_symm, gadgetCut_left, sameCycle_erasePair_iff, joinRot_sameCycle,
    oldEquiv_val, oldEquiv_val, joinHost_oldDart, joinHost_oldDart]
  exact finSumFinEquiv.injective.eq_iff

/-- The rotation of the gadget with the reversal of the side is the cut joined code, relabelled. -/
def gadgetIso : (⟨gadgetRot G ports, gadgetFlip G⟩ : PermutationSystem _).Isomorphism (gadgetCut G ports) :=
  ⟨oldEquiv G ports, oldEquiv_gadgetRot G ports, oldEquiv_gadgetFlip G ports⟩

section Hyp

variable {G ports}
variable (hdart : ∀ v : ShoreVertices G.val, ∃ x, gadgetHost G x = v)

include hdart in
/-- The rotation moves each new dart. -/
theorem newDart_moved (s : Bool) : joinRot G ports (newDart G ports s) ≠ newDart G ports s := by
  intro hfix
  obtain ⟨x, hx⟩ := hdart (if s then ports 1 else ports 0)
  have hc : (joinRot G ports).SameCycle (newDart G ports s) (oldDart G ports x) :=
    (joinRot_sameCycle G ports _ _).mpr (by rw [joinHost_oldDart, hx, joinHost_newDart])
  have heq := hc.eq_of_left hfix
  cases s
  · exact (oldEquiv G ports x).prop.1 heq.symm
  · exact (oldEquiv G ports x).prop.2 heq.symm

/-- The two new darts have different hosts. -/
theorem joinHost_newDart_ne : joinHost G ports (newDart G ports false) ≠ joinHost G ports (newDart G ports true) := by
  rw [joinHost_newDart, joinHost_newDart]
  intro h
  exact absurd (ports.injective (finSumFinEquiv.injective h)) (by decide)

/-- The rotation does not send one new dart to the other. -/
theorem newDart_rot_ne (s : Bool) : joinRot G ports (newDart G ports s) ≠ newDart G ports (!s) := fun h => by
  have := joinHost_rot G ports (newDart G ports s)
  rw [h] at this
  cases s
  · exact joinHost_newDart_ne this.symm
  · exact joinHost_newDart_ne this

/-- The vertex of a dart of the joined code, on the shores. -/
def joinShore (x : JoinDart G ports) : ShoreVertices G.val := finSumFinEquiv.symm (joinHost G ports x)

/-- The shore of an old dart is the host of the gadget dart. -/
theorem joinShore_old (x : Fin G.val.edges.length × Bool) : joinShore (oldDart G ports x) = gadgetHost G x := by
  simp only [joinShore, joinHost_oldDart, Equiv.symm_apply_apply]

variable (hall : ∀ u v : ShoreVertices G.val, Relation.EqvGen (GadgetStep G) u v)

include hdart hall in
/-- The join system is connected. -/
theorem joinSystem_connected (x y : JoinDart G ports) : (joinSystem G ports).Connected x y := by
  refine connected_of_hosts (joinSystem G ports) joinShore (fun x y h =>
    (joinRot_sameCycle G ports x y).mpr (finSumFinEquiv.symm.injective h)) (fun v => ?_)
    ((hall (joinShore x) (joinShore y)).mono ?_) x y rfl rfl
  · obtain ⟨x, hx⟩ := hdart v
    exact ⟨oldDart G ports x, (joinShore_old x).trans hx⟩
  · rintro u v ⟨e, rfl, rfl⟩
    exact ⟨oldDart G ports (e, false), joinShore_old _, joinShore_old (e, true)⟩

include hdart hall in
/-- The gadget cut is connected. -/
theorem gadgetCut_connected (x y : PairSurvivor (newDart G ports false) (newDart G ports true)) :
    (gadgetCut G ports).Connected x y := by
  refine connected_of_hosts (gadgetCut G ports) (fun x => joinShore x.val) (fun x y h => ?_) (fun v => ?_)
    ((hall (joinShore x.val) (joinShore y.val)).mono ?_) x y rfl rfl
  · rw [gadgetCut_left, sameCycle_erasePair_iff]
    exact (joinRot_sameCycle G ports _ _).mpr (finSumFinEquiv.symm.injective h)
  · obtain ⟨x, hx⟩ := hdart v
    exact ⟨oldEquiv G ports x, (joinShore_old x).trans hx⟩
  · rintro u v ⟨e, rfl, rfl⟩
    refine ⟨oldEquiv G ports (e, false), joinShore_old _, ?_⟩
    rw [gadgetCut_right_val]
    exact joinShore_old (e, true)

include hdart hall in
/-- The gadget cut has as many components as the join system. -/
theorem gadgetCut_componentCount : (gadgetCut G ports).componentCount = (joinSystem G ports).componentCount := by
  rw [componentCount_eq_one_of_connected _ ⟨oldEquiv G ports (hdart (ports 0)).choose⟩
      (gadgetCut_connected hdart hall),
    componentCount_eq_one_of_connected _ ⟨newDart G ports false⟩ (joinSystem_connected hdart hall)]

end Hyp

/-- **A plane rotation of a gadget with its two ports on one face** (for Theorem 42.1): a connected gadget with
an ordered drawing, every vertex on an edge, has a rotation of its darts whose cycles are its vertices, plane with the
reversal of the side, and a face through both ports. -/
theorem exists_gadgetRot (order : G.HasOrderedBoundary ports)
    (hall : ∀ u v : ShoreVertices G.val, Relation.EqvGen (GadgetStep G) u v)
    (hdart : ∀ v : ShoreVertices G.val, ∃ x, gadgetHost G x = v) :
    (∀ x y, (gadgetRot G ports).SameCycle x y ↔ gadgetHost G x = gadgetHost G y) ∧
      (⟨gadgetRot G ports, gadgetFlip G⟩ : PermutationSystem _).planarEulerMeasure = 0 ∧
      ∃ x y, gadgetHost G x = ports 0 ∧ gadgetHost G y = ports 1 ∧
        (gadgetRot G ports * gadgetFlip G).SameCycle x y := by
  have ha := newDart_moved (ports := ports) hdart false
  have hb := newDart_moved (ports := ports) hdart true
  have ha' := newDart_rot_ne (G := G) (ports := ports) false
  have hb' := newDart_rot_ne (G := G) (ports := ports) true
  obtain ⟨hplane, hsep⟩ := erasePairedEdge_plane (joinSystem G ports) (newDart_ne G ports) rfl
    (joinSystem_involutive G ports) ha hb ha' hb' (joinSystem_free G ports) (gadgetCut_componentCount hdart hall)
    (joinSystem_plane G ports order)
  have hface := erasePairedEdge_face_sameCycle (joinSystem G ports) (newDart_ne G ports) rfl
    (joinSystem_involutive G ports) ha hb ha' hb' hsep
  refine ⟨gadgetRot_sameCycle G ports, (gadgetIso G ports).planarEulerMeasure_eq.trans hplane, ?_⟩
  refine ⟨(oldEquiv G ports).symm ⟨joinRot G ports (newDart G ports false), ha, ha'⟩,
    (oldEquiv G ports).symm ⟨joinRot G ports (newDart G ports true), hb', hb⟩, ?_, ?_, ?_⟩
  · apply finSumFinEquiv.injective
    rw [← joinHost_oldDart, ← oldEquiv_val, Equiv.apply_symm_apply]
    change joinHost G ports (joinRot G ports (newDart G ports false)) = _
    rw [joinHost_rot, joinHost_newDart]
    rfl
  · apply finSumFinEquiv.injective
    rw [← joinHost_oldDart, ← oldEquiv_val, Equiv.apply_symm_apply]
    change joinHost G ports (joinRot G ports (newDart G ports true)) = _
    rw [joinHost_rot, joinHost_newDart]
    rfl
  · have hmul : gadgetRot G ports * gadgetFlip G =
        (oldEquiv G ports).symm.permCongr ((gadgetCut G ports).left * (gadgetCut G ports).right) := by
      rw [gadgetFlip_eq G ports, gadgetRot]
      simp only [← Equiv.permCongrHom_coe, map_mul]
    rw [hmul, sameCycle_permCongr, Equiv.symm_symm, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact hface

end Gadget

end SymPlGH.Decision.Even.Open
