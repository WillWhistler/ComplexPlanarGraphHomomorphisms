module

public import SymPlGH.Geometry.PlaneRows
public import PlanarHom.RotationRowsMarkerErasure
public import PlanarHom.FinitePermutationMarkerBalance
public import PlanarHom.FinitePermutationSwapSplit
public import PlanarHom.FisherRotationConnected
public import PlanarHom.FisherExpansionConnected
public import PlanarHom.PlanarEdgeOperations
public import SymPlGH.Source.Permutation.PermutationInvariantPartPlanarity
public import SymPlGH.Source.Permutation.PermutationOrbitQuotient

/-!
# Deleting one edge from plane rotation rows

For a connected multigraph `G` and two distinct vertices `u, v` with at
least one dart each, plane rows of `G` with one more edge `uv`
(`G.withEdge u v`) give plane rows of `G` in which the darts that follow
the new edge at `u` and at `v` lie on one face. This is the combinatorial
form of "two vertices on one face of a plane drawing".

The rows of `G` are the rows of `G.withEdge u v` with the two new darts
removed (`deleteRows`). Writing `σ`, `φ` for the rotation and face
permutation with the edge and `σ'`, `φ'` without it:

* `count σ' = count σ` (both ends keep a dart) and
  `count φ' = count (φ ∘ (x y))` with `x, y` the two new darts
  (`deleteRows_counts`, from the marker balance `removeNone_count_balance`);
* both systems are connected, so the Euler measure without the edge is
  `count φ - 1 - count (φ ∘ (x y))`; it is nonnegative, which forces `x`
  and `y` onto different faces of `φ`, and then it is zero;
* `φ ∘ (x y)` joins the two faces and sends `x ↦ σ x`, `y ↦ σ y`, so
  `σ x` and `σ y` lie on one face of `φ'`.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.EdgeDeletion

open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.PlanarityLRRealization PlanarHom.FinitePermutationCycles
open SymPlGH.Source SymPlGH.Bridge.RotationContour SymPlGH.Source.Permutation

/-! ### Same cycles under `removeNone` -/

/-- Removing `none` keeps cycle relations. -/
theorem sameCycle_removeNone {A : Type} [Finite A] (P : Equiv.Perm (Option A)) {a b : A}
    (h : P.SameCycle (some a) (some b)) : Equiv.Perm.SameCycle (Equiv.removeNone P) a b := by
  obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
  clear h
  induction k using Nat.strong_induction_on generalizing a with
  | _ k ih =>
    rcases k with _ | k
    · simp only [pow_zero, Equiv.Perm.coe_one, id_eq, Option.some.injEq] at hk
      rw [hk]
    · rw [pow_succ, Equiv.Perm.mul_apply] at hk
      cases h1 : P (some a) with
      | some c =>
        have step : Equiv.removeNone P a = c :=
          Option.some_injective _ ((Equiv.removeNone_some P ⟨c, h1⟩).trans h1)
        rw [h1] at hk
        have := ih k (Nat.lt_succ_self k) hk
        rw [← step] at this
        exact (Equiv.Perm.SameCycle.refl (Equiv.removeNone P) a).apply_right.trans this
      | none =>
        rw [h1] at hk
        rcases k with _ | k
        · simp at hk
        · rw [pow_succ, Equiv.Perm.mul_apply] at hk
          cases h2 : P none with
          | none => exact absurd (P.injective (h1.trans h2.symm)) (by simp)
          | some c =>
            have step : Equiv.removeNone P a = c :=
              Option.some_injective _ ((Equiv.removeNone_none P h1).trans h2)
            rw [h2] at hk
            have := ih k (by omega) hk
            rw [← step] at this
            exact (Equiv.Perm.SameCycle.refl (Equiv.removeNone P) a).apply_right.trans this

/-! ### The darts of the extended graph -/

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]

/-- Darts of `G.withEdge u v`: the forward new dart is `none`, the
backward new dart is `some none`, old darts are `some (some _)`. -/
def dartOpt : Dart (E ⊕ Unit) ≃ Option (Option (Dart E)) where
  toFun
    | (.inl e, b) => some (some (e, b))
    | (.inr _, true) => none
    | (.inr _, false) => some none
  invFun
    | none => (.inr (), true)
    | some none => (.inr (), false)
    | some (some (e, b)) => (.inl e, b)
  left_inv a := by
    rcases a with ⟨e | u, b⟩
    · rfl
    · cases b <;> rfl
  right_inv a := by
    rcases a with _ | _ | ⟨e, b⟩ <;> rfl

variable (G : MultiGraph V E) (u v : V)

/-- The rows of `G` obtained from rows of `G.withEdge u v` by removing the
two new darts. -/
def erasedSystem (R : RotationRows (G.withEdge u v)) : HostRowSystem V (Dart E) :=
  ((HostRowSystem.ofRotationRows (G.withEdge u v) R).relabel dartOpt).eraseNone.eraseNone

/-- The erased system keeps the hosts. -/
theorem erasedSystem_host (R : RotationRows (G.withEdge u v)) (a : Dart E) :
    (erasedSystem G u v R).host a = (G.dartPair a).1 := by
  obtain ⟨e, b⟩ := a
  cases b <;> rfl

/-- **Deleting the new edge**: rotation rows of `G`. -/
def deleteRows (R : RotationRows (G.withEdge u v)) : RotationRows G where
  row := (erasedSystem G u v R).row
  nodup := (erasedSystem G u v R).nodup
  mem w a := ((erasedSystem G u v R).mem w a).trans (by rw [erasedSystem_host])

/-- The rotation after deleting the edge `uv` is the old rotation with the two darts of that edge
    removed. -/
theorem deleteRows_rotation (R : RotationRows (G.withEdge u v)) :
    (deleteRows G u v R).rotation =
      Equiv.removeNone (Equiv.removeNone (dartOpt.permCongr R.rotation)) := by
  have h1 : (deleteRows G u v R).rotation = (erasedSystem G u v R).rotation := by
    apply Equiv.ext
    intro a
    change ((erasedSystem G u v R).row (G.dartPair a).1).formPerm a =
      ((erasedSystem G u v R).row ((erasedSystem G u v R).host a)).formPerm a
    rw [erasedSystem_host]
  rw [h1]
  unfold erasedSystem
  rw [HostRowSystem.eraseNone_rotation, HostRowSystem.eraseNone_rotation,
    HostRowSystem.relabel_rotation, HostRowSystem.ofRotationRows_rotation]

/-- **The count balance of the deletion.** -/
theorem deleteRows_counts (R : RotationRows (G.withEdge u v)) :
    count (swapInput (R.rotation * reversePerm (E ⊕ Unit)) (.inr (), true) (.inr (), false)) +
        count (deleteRows G u v R).rotation =
      count ((deleteRows G u v R).rotation * reversePerm E) + count R.rotation := by
  let P := dartOpt.permCongr R.rotation
  have b1 := removeNone_count_balance P (reversePerm E).optionCongr
  have b2 := removeNone_count_balance (Equiv.removeNone P) (reversePerm E)
  have hs : dartOpt.permCongr (swapInput (R.rotation * reversePerm (E ⊕ Unit))
      (.inr (), true) (.inr (), false)) = P * (reversePerm E).optionCongr.optionCongr := by
    apply Equiv.ext
    intro a
    rcases a with _ | _ | ⟨e, b⟩
    · simp [swapInput, P, dartOpt, reversePerm, Equiv.Perm.mul_apply]
    · simp [swapInput, P, dartOpt, reversePerm, Equiv.Perm.mul_apply]
    · cases b <;> simp [swapInput, P, dartOpt, reversePerm, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne]
  have hP : count P = count R.rotation := count_permCongr _ _
  have hS := count_permCongr (swapInput (R.rotation * reversePerm (E ⊕ Unit))
      (.inr (), true) (.inr (), false)) dartOpt
  rw [hs] at hS
  rw [deleteRows_rotation]
  change count (swapInput (R.rotation * reversePerm (E ⊕ Unit)) (.inr (), true) (.inr (), false)) +
      count (Equiv.removeNone (Equiv.removeNone P)) =
    count (Equiv.removeNone (Equiv.removeNone P) * reversePerm E) + count R.rotation
  omega

/-! ### Connected systems -/

/-- The rotation system is connected. -/
theorem rotationSystem_connected' {W F : Type} [Fintype W] [Fintype F] [DecidableEq F] {H : MultiGraph W F}
    (R : RotationRows H) (anchor : Dart F)
    (connected : ∀ a b, H.componentSetoid Finset.univ a b) (a b : Dart F) :
    (rotationSystem R).Connected a b := by
  let _ : Nonempty F := ⟨anchor.1⟩
  have incident := Fisher.incident_of_connected connected
  have reachable := Fisher.polygon_connected R incident connected a b
  induction reachable with
  | rel a b step =>
    obtain ⟨e, _, rfl, rfl⟩ := step
    cases e with
    | inl e => exact Relation.EqvGen.rel _ _ (Or.inr rfl)
    | inr e => exact Relation.EqvGen.rel _ _ (Or.inl rfl)
  | refl a => exact Relation.EqvGen.refl a
  | symm _ _ _ path => exact Relation.EqvGen.symm _ _ path
  | trans _ _ _ _ _ first second => exact Relation.EqvGen.trans _ _ _ first second

/-- A connected graph has one component. -/
theorem componentCount_one {W F : Type} [Fintype W] [Fintype F] [DecidableEq F] {H : MultiGraph W F}
    (R : RotationRows H) (anchor : Dart F)
    (connected : ∀ a b, H.componentSetoid Finset.univ a b) :
    (rotationSystem R).componentCount = 1 := by
  apply Nat.card_eq_one_iff_exists.mpr
  refine ⟨Quotient.mk _ anchor, ?_⟩
  intro orbit
  induction orbit using Quotient.inductionOn with
  | _ a => exact Quotient.sound (rotationSystem_connected' R anchor connected a anchor)

/-- The Euler measure of connected rows in counts. -/
theorem measure_eq {W F : Type} [Fintype W] [Fintype F] [DecidableEq F] {H : MultiGraph W F}
    (R : RotationRows H) (anchor : Dart F)
    (connected : ∀ a b, H.componentSetoid Finset.univ a b) :
    (rotationSystem R).planarEulerMeasure =
      2 - (count R.rotation : ℤ) - (count (R.rotation * reversePerm F) : ℤ) + Fintype.card F := by
  have one := componentCount_one R anchor connected
  have edgeCount : Fintype.card (Dart F) / 2 = Fintype.card F := by
    simp [Dart, Fintype.card_prod]
  unfold PermutationSystem.planarEulerMeasure PermutationSystem.eulerPotential
  change 2 * ((rotationSystem R).componentCount : ℤ) - (orbitCount R.rotation : ℤ) -
    (orbitCount (R.rotation * reversePerm F) : ℤ) + ((Fintype.card (Dart F) / 2 : ℕ) : ℤ) = _
  rw [one, edgeCount, ← card_orbitQuotient, ← card_orbitQuotient]
  rfl

/-- Adding an edge keeps a graph connected. -/
theorem withEdge_connected (connected : ∀ a b, G.componentSetoid Finset.univ a b) :
    ∀ a b, (G.withEdge u v).componentSetoid Finset.univ a b := by
  intro a b
  have h := connected a b
  change Relation.EqvGen _ a b at h ⊢
  induction h with
  | rel a b step =>
    obtain ⟨e, -, h1, h2⟩ := step
    exact Relation.EqvGen.rel _ _ ⟨.inl e, Finset.mem_univ _, h1, h2⟩
  | refl a => exact Relation.EqvGen.refl a
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

/-! ### The deletion theorem -/

/-- The cyclic permutation of a list of length at least two moves every entry. -/
theorem formPerm_ne_self_of_two {D : Type} [DecidableEq D] {l : List D} (hl : l.Nodup)
    {a b : D} (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) : l.formPerm a ≠ a := by
  intro h
  have := (List.formPerm_apply_mem_eq_self_iff l hl a ha).mp h
  have two : 2 ≤ l.length := by
    rcases l with _ | ⟨c, _ | ⟨d, t⟩⟩
    · simp at ha
    · simp at ha hb; exact absurd (ha.trans hb.symm) hab
    · simp
  omega

/-- **Edge deletion keeps plane rows and puts the two ends on one face.** -/
theorem deleteRows_plane (R : RotationRows (G.withEdge u v))
    (plane : (rotationSystem R).planarEulerMeasure = 0) (huv : u ≠ v)
    (connected : ∀ a b, G.componentSetoid Finset.univ a b)
    (atU : ∃ a : Dart E, (G.dartPair a).1 = u) (atV : ∃ a : Dart E, (G.dartPair a).1 = v) :
    (rotationSystem (deleteRows G u v R)).planarEulerMeasure = 0 ∧
      ∃ a b : Dart E, (G.dartPair a).1 = u ∧ (G.dartPair b).1 = v ∧
        (deleteRows G u v R).facePerm.SameCycle a b := by
  obtain ⟨a0, ha0⟩ := atU
  obtain ⟨b0, hb0⟩ := atV
  let H := G.withEdge u v
  let x : Dart (E ⊕ Unit) := (.inr (), true)
  let y : Dart (E ⊕ Unit) := (.inr (), false)
  have hxHost : (H.dartPair x).1 = u := rfl
  have hyHost : (H.dartPair y).1 = v := rfl
  have liftHost (a : Dart E) : (H.dartPair (.inl a.1, a.2)).1 = (G.dartPair a).1 := by
    obtain ⟨e, b⟩ := a; cases b <;> rfl
  -- both ends keep a dart, so the new darts are not fixed by the rotation
  have moveX : R.rotation x ≠ x := by
    change (R.row (H.dartPair x).1).formPerm x ≠ x
    refine formPerm_ne_self_of_two (R.nodup _) ((R.mem _ _).mpr rfl)
      ((R.mem _ (.inl a0.1, a0.2)).mpr ((liftHost a0).trans (ha0.trans hxHost.symm))) (by simp [x])
  have moveY : R.rotation y ≠ y := by
    change (R.row (H.dartPair y).1).formPerm y ≠ y
    refine formPerm_ne_self_of_two (R.nodup _) ((R.mem _ _).mpr rfl)
      ((R.mem _ (.inl b0.1, b0.2)).mpr ((liftHost b0).trans (hb0.trans hyHost.symm))) (by simp [y])
  have hostRot (d : Dart (E ⊕ Unit)) : (H.dartPair (R.rotation d)).1 = (H.dartPair d).1 :=
    R.rotation_host d
  have xyNe : R.rotation x ≠ y := fun h => huv (by
    have := hostRot x; rw [h] at this; exact this.symm)
  have yxNe : R.rotation y ≠ x := fun h => huv (by
    have := hostRot y; rw [h] at this; exact this)
  have _ : Nonempty E := ⟨a0.1⟩
  have connH := withEdge_connected G u v connected
  -- vertex counts
  have cG : count (deleteRows G u v R).rotation = Fintype.card V :=
    Fisher.rotation_count_of_incident (deleteRows G u v R) (Fisher.incident_of_connected connected)
  have cH : count R.rotation = Fintype.card V :=
    Fisher.rotation_count_of_incident R (Fisher.incident_of_connected connH)
  have counts := deleteRows_counts G u v R
  have mH := measure_eq R x connH
  have mG := measure_eq (deleteRows G u v R) a0 connected
  simp only [Fintype.card_sum, Fintype.card_unit] at mH
  rw [plane] at mH
  have nonneg : 0 ≤ (rotationSystem (deleteRows G u v R)).planarEulerMeasure := by
    let _ : LinearOrder (Dart E) :=
      LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
    refine PermutationSystem.planarEulerMeasure_nonnegative _ ?_ ?_
    · rintro ⟨e, b⟩; cases b <;> rfl
    · rintro ⟨e, b⟩ h; cases b <;> simp [rotationSystem, reversePerm] at h
  let φ := R.rotation * reversePerm (E ⊕ Unit)
  have separate : ¬ φ.SameCycle x y := by
    intro same
    have := count_swap_of_same φ x y (by simp [x, y]) same
    simp only [φ, x, y] at this
    push_cast at mH mG counts cG cH this
    omega
  have hsep := count_swap_of_separate φ x y separate
  have hsep' := hsep
  simp only [φ, x, y] at hsep'
  refine ⟨by push_cast at mH mG counts cG cH hsep'; omega, ?_⟩
  -- the two successors of the new darts lie on one face
  have joined := sameCycle_swap_of_separate φ x y separate
  have ψx : swapInput φ x y x = R.rotation x := by
    simp [swapInput, φ, Equiv.Perm.mul_apply, reversePerm, x, y]
  have ψy : swapInput φ x y y = R.rotation y := by
    simp [swapInput, φ, Equiv.Perm.mul_apply, reversePerm, x, y]
  have onFace : (swapInput φ x y).SameCycle (R.rotation x) (R.rotation y) := by
    rw [← ψx, ← ψy]
    exact Equiv.Perm.sameCycle_apply_left.mpr (Equiv.Perm.sameCycle_apply_right.mpr joined)
  -- the successors are old darts
  obtain ⟨a, ha⟩ : ∃ a : Dart E, R.rotation x = (.inl a.1, a.2) := by
    rcases hrx : R.rotation x with ⟨e | w, b⟩
    · exact ⟨(e, b), rfl⟩
    · cases w; cases b
      · exact absurd hrx xyNe
      · exact absurd hrx moveX
  obtain ⟨b, hb⟩ : ∃ b : Dart E, R.rotation y = (.inl b.1, b.2) := by
    rcases hry : R.rotation y with ⟨e | w, c⟩
    · exact ⟨(e, c), rfl⟩
    · cases w; cases c
      · exact absurd hry moveY
      · exact absurd hry yxNe
  refine ⟨a, b, ?_, ?_, ?_⟩
  · rw [← liftHost a, ← ha, hostRot]; exact hxHost
  · rw [← liftHost b, ← hb, hostRot]; exact hyHost
  · let P := dartOpt.permCongr R.rotation
    have hs : dartOpt.permCongr (swapInput φ x y) = P * (reversePerm E).optionCongr.optionCongr := by
      apply Equiv.ext
      intro z
      rcases z with _ | _ | ⟨e, c⟩
      · simp [swapInput, φ, P, x, y, dartOpt, reversePerm, Equiv.Perm.mul_apply]
      · simp [swapInput, φ, P, x, y, dartOpt, reversePerm, Equiv.Perm.mul_apply]
      · cases c <;> simp [swapInput, φ, P, x, y, dartOpt, reversePerm, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne]
    have t1 := (sameCycle_iff_of_step (swapInput φ x y) (dartOpt.permCongr (swapInput φ x y)) dartOpt
      (fun z => by simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply]) _ _).mp onFace
    rw [hs, ha, hb] at t1
    have t2 := sameCycle_removeNone _ t1
    rw [removeNone_mul_fixed] at t2
    have t3 := sameCycle_removeNone _ t2
    rw [removeNone_mul_fixed, ← deleteRows_rotation] at t3
    exact t3

end SymPlGH.EdgeDeletion
