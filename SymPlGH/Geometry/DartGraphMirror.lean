module

public import SymPlGH.Geometry.DartGraph

/-!
# The mirror of a plane map

Reversing the rotation at every vertex (`T.left ↦ T.left⁻¹`, the edge
involution kept) mirrors a map. Its vertices are the same orbits, its
faces are the inverses of conjugates of the old faces, and its generated
components are the same, so it keeps the Euler measure
(`planarEulerMeasure_mirror`). A plane map whose apex darts appear in the
reverse rotation order (`T.left (apexDart (i + 1)) = apexDart i`, the
order in which a face lists its corners) therefore also gives an
ordered-boundary drawing with the ports in the order `0, 1, …`
(`dartGraph_orderedBoundaryDrawing_rev`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.DartGraph

open PlanarHom PlanarHom.MultiGraph SymPlGH SymPlGH.Source SymPlGH.Source.Permutation

variable {D : Type} [Fintype D] [DecidableEq D]

/-- The mirror of a map: the rotations reversed. -/
def mirror (T : PermutationSystem D) : PermutationSystem D := ⟨T.left⁻¹, T.right⟩

/-- Mirroring keeps connectivity. -/
theorem mirror_eqvGen (T : PermutationSystem D) (a b : D) :
    (mirror T).Connected a b ↔ T.Connected a b := by
  have one : ∀ (S S' : PermutationSystem D), S'.right = S.right →
      (∀ x y, S'.left x = y → S.left y = x) → ∀ a b, S'.Connected a b → S.Connected a b := by
    intro S S' hr hl a b h
    induction h with
    | rel x y hs =>
      rcases hs with hs | hs
      · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inl (hl x y hs)))
      · exact Relation.EqvGen.rel _ _ (Or.inr (by
          change S.right x = y
          rw [← hr]; exact hs))
    | refl => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
  constructor
  · exact one T (mirror T) rfl (fun x y h => by
      change T.left⁻¹ x = y at h
      rw [← h]; simp) a b
  · exact one (mirror T) T rfl (fun x y h => by
      change T.left⁻¹ y = x
      rw [← h]; simp) a b

/-- Mirroring keeps the number of components. -/
theorem mirror_componentCount (T : PermutationSystem D) :
    (mirror T).componentCount = T.componentCount := by
  unfold PermutationSystem.componentCount PermutationSystem.ComponentQuotient
    FiniteRelation.ClosureQuotient
  have : Relation.EqvGen.setoid (mirror T).Step = Relation.EqvGen.setoid T.Step := by
    ext a b
    exact mirror_eqvGen T a b
  rw [this]

/-- **The mirror of a map has the same Euler measure.** -/
theorem planarEulerMeasure_mirror (T : PermutationSystem D) (inv : Function.Involutive T.right) :
    (mirror T).planarEulerMeasure = T.planarEulerMeasure := by
  unfold PermutationSystem.planarEulerMeasure PermutationSystem.eulerPotential
  rw [mirror_componentCount]
  have hl : orbitCount (mirror T).left = orbitCount T.left := orbitCount_inv _
  have hr : T.right⁻¹ = T.right := by
    ext x
    exact (Equiv.Perm.inv_eq_iff_eq).mpr (inv x).symm
  have hf : orbitCount ((mirror T).left * (mirror T).right) = orbitCount (T.left * T.right) := by
    change orbitCount (T.left⁻¹ * T.right) = _
    have e1 : T.left⁻¹ * T.right = (T.right * T.left)⁻¹ := by
      rw [mul_inv_rev, hr]
    rw [e1, orbitCount_inv]
    have e2 : T.right * T.left = T.right * (T.left * T.right) * T.right⁻¹ := by
      rw [hr, mul_assoc, mul_assoc]
      first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
      ext x
      simp [inv x]
    rw [e2, orbitCount_conj]
  rw [hl, hf]

variable {T : PermutationSystem D} {o : D → Bool} (inv : Function.Involutive T.right)
  (ho : ∀ z, o (T.right z) = !o z)
  {n : ℕ} [NeZero n] {W : Type} [Fintype W] {vtx : D → Option (Fin n ⊕ W)}
  (host : ∀ a b, T.left.SameCycle a b ↔ vtx a = vtx b)
  (apexDart : Fin n → D) (apex_rot : ∀ i, T.left (apexDart (i + 1)) = apexDart i)
  (apex_vtx : ∀ z, vtx z = none ↔ ∃ i, z = apexDart i)
  (apex_dst : ∀ i, vtx (T.right (apexDart i)) = some (.inl i))
  (apex_o : ∀ i, o (apexDart i) = true)

include inv ho host apex_rot apex_vtx apex_dst apex_o in
/-- **A plane map with its apex darts in the reverse rotation order is an
ordered-boundary drawing** of its graph without the apex, the ports in the
order `0, 1, …`. -/
theorem dartGraph_orderedBoundaryDrawing_rev (plane : T.planarEulerMeasure = 0) :
    Nonempty (OrderedBoundaryDrawing (apexFreeGraph (dartGraph T o vtx))) := by
  have hhost : ∀ a b, (mirror T).left.SameCycle a b ↔ vtx a = vtx b := fun a b =>
    (Equiv.Perm.sameCycle_inv).trans (host a b)
  have hrot : ∀ i, (mirror T).left (apexDart i) = apexDart (i + 1) := by
    intro i
    change T.left⁻¹ (apexDart i) = apexDart (i + 1)
    rw [Equiv.Perm.inv_eq_iff_eq, apex_rot]
  exact dartGraph_orderedBoundaryDrawing (T := mirror T) inv ho hhost apexDart hrot apex_vtx
    apex_dst apex_o ((planarEulerMeasure_mirror T inv).trans plane)

end SymPlGH.DartGraph
