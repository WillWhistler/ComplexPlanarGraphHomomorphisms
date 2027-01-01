module

public import SymPlGH.Decision.Even.Open.SeedJoin
public import SymPlGH.Problem.Numbered.NumberedCheckerboardPortOrder
public import SymPlGH.Problem.ComputedRotationVertexOrbits
public import SymPlGH.Source.Map.MapInvariantComponentPlanarity

/-!
# The plane map of a gadget joined at its ports

The computed map of the joined code (`GraphCode.computedMap`) is plane (`GraphCode.computedMap_isPlanar`). Read on the
darts `(e, side)` of the joined code (`GraphCode.originalDartToComputedMap`), its rotation (`joinRot`) has the vertices
of the code as its cycles (`joinRot_sameCycle`), its pairing reverses the side, and the system of the two is plane
(`joinSystem_plane`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.TwoSorted SymPlGH.Source

/-- Conjugating a permutation by an equivalence conjugates its cycles. -/
theorem sameCycle_permCongr {α β : Type*} (f : α ≃ β) (p : Equiv.Perm α) (x y : β) :
    (f.permCongr p).SameCycle x y ↔ p.SameCycle (f.symm x) (f.symm y) := by
  have hz : ∀ n : ℤ, (f.permCongr p) ^ n = f.permCongr (p ^ n) := fun n => by
    rw [← Equiv.permCongrHom_coe, map_zpow]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    rw [hz, Equiv.permCongr_apply] at hn
    rw [← hn, Equiv.symm_apply_apply]
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    rw [hz, Equiv.permCongr_apply, hn, Equiv.apply_symm_apply]

section JoinMap

variable (G : PlaneInput) (ports : Fin 2 ↪ ShoreVertices G.val)

/-- The validity of the joined code. -/
abbrev joinValid : (joinCode G.val (ports 0) (ports 1)).Valid :=
  joinCode_valid G.val (Classical.choose G.property) _ _

/-- **The computed map of the gadget joined at its ports.** -/
abbrev joinMap : MapCode := (joinCode G.val (ports 0) (ports 1)).computedMap (joinValid G ports)

/-- The map of a gadget joined at ports on its boundary order is plane. -/
theorem joinMap_isPlanar (order : G.HasOrderedBoundary ports) : (joinMap G ports).IsPlanar :=
  PlanarCounting.Statement.GraphCode.computedMap_isPlanar _ _ (joinCode_isPlane G ports order)

/-- The map of a joined gadget is well formed. -/
theorem joinMap_wellFormed : (joinMap G ports).WellFormed :=
  SymPlGH.Medial.computedRotationMap_wellFormed _ _

/-- The darts of the joined code: an edge and a side, `false` at its source, `true` at its target. -/
abbrev JoinDart := Fin (joinCode G.val (ports 0) (ports 1)).edges.length × Bool

/-- The darts of the joined code numbered as in its computed map. -/
abbrev joinNumber : JoinDart G ports ≃ Fin (joinMap G ports).dartCount :=
  PlanarCounting.Statement.GraphCode.originalDartToComputedMap _ (joinValid G ports)

/-- **The rotation of the joined code** read on its darts. -/
def joinRot : Equiv.Perm (JoinDart G ports) :=
  (joinNumber G ports).symm.permCongr ((joinMap G ports).rotationPermutation (joinMap_wellFormed G ports))

/-- **The joined code as a two-permutation system**: its rotation and the reversal of the side. -/
def joinSystem : PermutationSystem (JoinDart G ports) :=
  ⟨joinRot G ports, PlanarHom.PlanarityLRRealization.reversePerm _⟩

/-- The vertex of a dart of the joined code, numbered as in the ordinary code. -/
def joinHost (x : JoinDart G ports) : Fin (G.val.leftVertices + G.val.rightVertices) :=
  (PlanarCounting.Statement.toPlanarHomGraph ((joinCode G.val (ports 0) (ports 1)).toGraph
    (joinValid G ports))).dartVertex x

/-- The numbering of the darts of the joined gadget carries its rotation to the rotation of the
    map. -/
theorem joinNumber_rot (x : JoinDart G ports) :
    joinNumber G ports (joinRot G ports x) = (joinMap G ports).rotation (joinNumber G ports x) := by
  simp [joinRot, Equiv.permCongr_apply]

/-- The joined system is the computed map read on the darts. -/
def joinIso :
    (joinSystem G ports).Isomorphism ((joinMap G ports).componentPermutationSystem (joinMap_wellFormed G ports)) where
  pointEquiv := joinNumber G ports
  left_commutes x := joinNumber_rot G ports x
  right_commutes x :=
    (PlanarCounting.Statement.GraphCode.originalDartToComputedMap_pairing _ (joinValid G ports) x).symm

/-- **The joined system is plane.** -/
theorem joinSystem_plane (order : G.HasOrderedBoundary ports) : (joinSystem G ports).planarEulerMeasure = 0 := by
  rw [(joinIso G ports).planarEulerMeasure_eq]
  exact MapCode.componentPermutationSystem_planarEulerMeasure_zero _ _ (joinMap_isPlanar G ports order)

/-- **The cycles of the joined rotation are the vertices.** -/
theorem joinRot_sameCycle (x y : JoinDart G ports) :
    (joinRot G ports).SameCycle x y ↔ joinHost G ports x = joinHost G ports y := by
  rw [joinRot, sameCycle_permCongr, Equiv.symm_symm]
  have h := SymPlGH.Medial.computedRotationMap_rotation_sameCycle_iff_host_eq
    (joinCode G.val (ports 0) (ports 1)).toPlanarHomMixedCode
    ((joinCode G.val (ports 0) (ports 1)).toPlanarHomMixedCode_valid (joinValid G ports))
    (joinNumber G ports x) (joinNumber G ports y)
  rw [PlanarCounting.Statement.GraphCode.originalDartToComputedMap_host,
    PlanarCounting.Statement.GraphCode.originalDartToComputedMap_host] at h
  exact h

/-- The right move of the join system flips the side of a dart. -/
theorem joinSystem_right (x : JoinDart G ports) : (joinSystem G ports).right x = (x.1, !x.2) := rfl

/-- An old dart of the gadget as a dart of the joined code. -/
def oldDart (x : Fin G.val.edges.length × Bool) : JoinDart G ports :=
  (joinEdge G.val (ports 0) (ports 1) (.inl x.1), x.2)

/-- A dart of the new edge. -/
def newDart (s : Bool) : JoinDart G ports := (joinEdge G.val (ports 0) (ports 1) (.inr ()), s)

/-- The vertex of a dart of the gadget: the source of its edge on `L` for the side `false`, its target on `R` for the
side `true`. -/
def gadgetHost (x : Fin G.val.edges.length × Bool) : ShoreVertices G.val :=
  (PlanarCounting.Statement.toPlanarHomGraph (G.val.toGraph (Classical.choose G.property))).dartVertex x

/-- An old dart of the join system is hosted at its gadget host. -/
theorem joinHost_oldDart (x : Fin G.val.edges.length × Bool) :
    joinHost G ports (oldDart G ports x) = finSumFinEquiv (gadgetHost G x) := by
  apply Fin.ext
  rcases x with ⟨e, _ | _⟩
  · show ((joinCode G.val (ports 0) (ports 1)).edges.get (joinEdge G.val (ports 0) (ports 1) (.inl e))).1 =
      (finSumFinEquiv (Sum.inl ⟨(G.val.edges.get e).1, ((Classical.choose G.property) e).1⟩ :
        ShoreVertices G.val) : ℕ)
    simp only [List.get_eq_getElem, joinEdge_inl_val]
    rw [joinCode_getElem_old G.val (ports 0) (ports 1) _ e.isLt]
    simp
  · show ((joinCode G.val (ports 0) (ports 1)).edges.get (joinEdge G.val (ports 0) (ports 1) (.inl e))).2 =
      (finSumFinEquiv (Sum.inr ⟨(G.val.edges.get e).2, ((Classical.choose G.property) e).2⟩ :
        ShoreVertices G.val) : ℕ)
    simp only [List.get_eq_getElem, joinEdge_inl_val]
    rw [joinCode_getElem_old G.val (ports 0) (ports 1) _ e.isLt]
    simp

/-- The new darts of the join system are hosted at the two ports. -/
theorem joinHost_newDart (s : Bool) :
    joinHost G ports (newDart G ports s) = finSumFinEquiv (if s then ports 1 else ports 0) := by
  apply Fin.ext
  cases s
  · show ((joinCode G.val (ports 0) (ports 1)).edges.get (joinEdge G.val (ports 0) (ports 1) (.inr ()))).1 =
      (finSumFinEquiv (ports 0) : ℕ)
    simp only [List.get_eq_getElem, joinEdge_inr_val]
    rw [joinCode_getElem_new G.val (ports 0) (ports 1)]
  · show ((joinCode G.val (ports 0) (ports 1)).edges.get (joinEdge G.val (ports 0) (ports 1) (.inr ()))).2 =
      (finSumFinEquiv (ports 1) : ℕ)
    simp only [List.get_eq_getElem, joinEdge_inr_val]
    rw [joinCode_getElem_new G.val (ports 0) (ports 1)]

end JoinMap

end SymPlGH.Decision.Even.Open
