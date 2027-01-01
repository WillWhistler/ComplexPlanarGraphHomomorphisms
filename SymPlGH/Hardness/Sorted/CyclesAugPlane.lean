module

public import SymPlGH.Hardness.Sorted.CyclesAugNet
public import SymPlGH.Source.Permutation.PermutationInvariantPartPlanarity

/-!
# The plane augmentation is plane

Lemma 27.8: this drawing is plane. The rotation of the
rows of the augmentation (`augRows_rotation_*`) and its face permutation
`f' = σ' ∘ ᾱ'`:

  `f' (spH d) = mu d`, `f' (mu d) = lift (f d)`, `f' (lift d) = spM d`,
  `f' (spM d) = spH (f⁻¹ d)`,

so every face of the augmentation is the quadrilateral
`spH d, mu d, lift (f d), spM (f d)` (hub, subdivision variable, old vertex,
subdivision variable). Counting: the faces are in bijection with the darts
of `N`; the vertices are at least the old vertices, the links and the faces
of `N`; the components are at most those of `N`. With `L` links,
`V' - E' + F' ≥ (V + L + F) - 4L + 2L = V - L + F` and `C' ≤ C`, so the Euler
measure, nonnegative, is at most that of `N`, which is zero
(`augRows_plane`, `planeNet_aug`).
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

noncomputable section

namespace SymPlGH.Hardness.Sorted.Cycles.Aug

open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.PlanarityLRRealization PlanarHom.FinitePermutationReturnWords
open SymPlGH.Source SymPlGH.Source.Permutation SymPlGH.Source.PermutationSystem
open SymPlGH.Bridge.RotationContour
open scoped Classical

variable {Lk Cn V : Type} [Fintype Lk] [Fintype Cn] [Fintype V] [DecidableEq Lk]
variable (N : Net Lk Cn V) (P : PlaneNet N)

/-! ### The rotation -/

/-- The rotation of the augmentation acts on lifted darts as the original rotation. -/
theorem augRows_rotation_lift (d : Dart Lk) :
    (augRows N P).rotation (lift d) = lift (P.rows.rotation d) := by
  rw [RotationRows.rotation_apply, RotationRows.rotation_apply]
  have hh := host_lift N P d
  simp only [host] at hh
  rw [hh]
  have hmem : d ∈ P.rows.row (N.graph.dartPair d).1 := (P.rows.mem _ _).mpr rfl
  rcases hx : (N.graph.dartPair d).1 with c | v
  · rw [hx] at hmem
    show ((P.rows.row (.inl c)).map lift).formPerm (lift d) = _
    exact map_formPerm_apply lift lift_injective _ (P.rows.nodup _) hmem
  · rw [hx] at hmem
    show ((P.rows.row (.inr v)).map lift).formPerm (lift d) = _
    exact map_formPerm_apply lift lift_injective _ (P.rows.nodup _) hmem

/-- The cyclic order of the middle row of `a` is `mu (a, false)`, `spM (a, true)`, `mu (a, true)`,
    `spM (a, false)`, and back to `mu (a, false)`. -/
theorem mrow_formPerm (a : Lk) :
    (mrow a).formPerm (mu (a, false)) = spM (a, true) ∧
      (mrow a).formPerm (spM (a, true)) = mu (a, true) ∧
      (mrow a).formPerm (mu (a, true)) = spM (a, false) ∧
      (mrow a).formPerm (spM (a, false)) = mu (a, false) := by
  have h := List.formPerm_apply_getElem (mrow a) (mrow_nodup a)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [mrow, nu, reversePerm] using h 0 (by simp [mrow])
  · simpa [mrow, nu, reversePerm] using h 1 (by simp [mrow])
  · simpa [mrow, nu, reversePerm] using h 2 (by simp [mrow])
  · simp [mrow, nu, reversePerm]

/-- At a middle vertex, the rotation of the augmentation is the cyclic order of its row. -/
theorem augRows_rotation_m (z : Dart (ALk Lk)) (a : Lk) (hz : host (aug N P).graph z = mv N P a) :
    (augRows N P).rotation z = (mrow a).formPerm z := by
  rw [RotationRows.rotation_apply]
  change ((augRows N P).row (host _ z)).formPerm z = _
  rw [hz]
  rfl

/-- The rotation of the augmentation sends `nu d` to `spM d`. -/
theorem augRows_rotation_nu (d : Dart Lk) : (augRows N P).rotation (nu d) = spM d := by
  rw [augRows_rotation_m N P _ d.1 (host_nu N P d)]
  rcases d with ⟨a, _ | _⟩
  · exact (mrow_formPerm a).2.2.1
  · exact (mrow_formPerm a).1

/-- The rotation of the augmentation sends `spM d` to `mu d`. -/
theorem augRows_rotation_spM (d : Dart Lk) : (augRows N P).rotation (spM d) = mu d := by
  rw [augRows_rotation_m N P _ d.1 (host_spM N P d)]
  rcases d with ⟨a, _ | _⟩
  · exact (mrow_formPerm a).2.2.2
  · exact (mrow_formPerm a).2.1

/-- The rotation of the augmentation sends a hub spoke to the hub spoke of the previous dart of the
    face. -/
theorem augRows_rotation_spH (d : Dart Lk) :
    (augRows N P).rotation (spH d) = spH ((face N P)⁻¹ d) := by
  rw [RotationRows.rotation_apply]
  change ((augRows N P).row (hub N P d)).formPerm (spH d) = _
  change (hubRow N P (Quotient.mk _ d)).formPerm (spH d) = _
  have hmem : spH d ∈ hubRow N P (Quotient.mk _ d) := (mem_hubRow N P _ d).mpr rfl
  have hmem' := hmem
  rw [hubRow, List.mem_map_of_injective spH_injective] at hmem'
  rw [hubRow, map_formPerm_apply spH spH_injective _ (orbitPrefix_nodup _ _ le_rfl) hmem',
    formPerm_orbitPrefix_period _ _ _ hmem']

/-- The face permutation of the augmentation. -/
def aface : Equiv.Perm (Dart (ALk Lk)) := (augRows N P).rotation * reversePerm (ALk Lk)

/-- The face permutation of the augmentation sends `spH d` to `mu d`. -/
theorem aface_spH (d : Dart Lk) : aface N P (spH d) = mu d := by
  rw [aface, Equiv.Perm.mul_apply, reverse_spH, augRows_rotation_spM]

/-- The face permutation of the augmentation sends `mu d` to the lift of the next face dart. -/
theorem aface_mu (d : Dart Lk) : aface N P (mu d) = lift (face N P d) := by
  rw [aface, Equiv.Perm.mul_apply, reverse_mu, augRows_rotation_lift, face, Equiv.Perm.mul_apply]

/-- The face permutation of the augmentation sends the lift of `d` to `spM d`. -/
theorem aface_lift (d : Dart Lk) : aface N P (lift d) = spM d := by
  rw [aface, Equiv.Perm.mul_apply, reverse_lift, augRows_rotation_nu]

/-- The face permutation of the augmentation sends `spM d` to the hub spoke of the previous face
    dart. -/
theorem aface_spM (d : Dart Lk) : aface N P (spM d) = spH ((face N P)⁻¹ d) := by
  rw [aface, Equiv.Perm.mul_apply, reverse_spM, augRows_rotation_spH]

/-! ### Faces -/

/-- The four darts of the face through the spoke `spH d`. -/
def quad (d : Dart Lk) : Set (Dart (ALk Lk)) :=
  {spH d, mu d, lift (face N P d), spM (face N P d)}

/-- The face permutation of the augmentation preserves each quadrilateral. -/
theorem aface_mem_quad {d : Dart Lk} {z : Dart (ALk Lk)} (hz : z ∈ quad N P d) :
    aface N P z ∈ quad N P d := by
  simp only [quad, Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢
  rcases hz with rfl | rfl | rfl | rfl
  · exact Or.inr (Or.inl (aface_spH N P d))
  · exact Or.inr (Or.inr (Or.inl (aface_mu N P d)))
  · exact Or.inr (Or.inr (Or.inr (aface_lift N P _)))
  · left
    rw [aface_spM, Equiv.Perm.inv_def, Equiv.symm_apply_apply]

/-- Every iterate of the face permutation keeps a hub spoke in its quadrilateral. -/
theorem pow_mem_quad (d : Dart Lk) (n : ℕ) : (aface N P ^ n) (spH d) ∈ quad N P d := by
  induction n with
  | zero => simp [quad]
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact aface_mem_quad N P ih

/-- The only hub spoke in the quadrilateral of `d` is `spH d`. -/
theorem spH_mem_quad {d d' : Dart Lk} (h : spH d' ∈ quad N P d) : d' = d := by
  simp only [quad, Set.mem_insert_iff, Set.mem_singleton_iff] at h
  rcases h with h | h | h | h
  · exact spH_injective h
  · exact absurd h.symm (mu_ne_spH _ _)
  · exact absurd h.symm (lift_ne_spH _ _)
  · exact absurd h (spM_ne_spH _ _).symm

/-- Two hub spokes lie on the same face of the augmentation exactly when their darts are equal. -/
theorem sameCycle_spH_iff (d d' : Dart Lk) : (aface N P).SameCycle (spH d) (spH d') ↔ d = d' := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    have := pow_mem_quad N P d n
    rw [hn] at this
    exact (spH_mem_quad N P this).symm
  · rintro rfl
    exact Equiv.Perm.SameCycle.refl _ _

/-- A dart and its image lie on the same cycle of a permutation. -/
theorem sameCycle_step {p : Equiv.Perm (Dart (ALk Lk))} {x y : Dart (ALk Lk)} (h : p x = y) :
    p.SameCycle x y := ⟨1, by simpa using h⟩

/-- Every dart of the augmentation lies on the face of some hub spoke. -/
theorem exists_spH_sameCycle (z : Dart (ALk Lk)) : ∃ d, (aface N P).SameCycle (spH d) z := by
  rcases dart_cases z with ⟨d, rfl⟩ | ⟨d, rfl⟩ | ⟨d, rfl⟩ | ⟨d, rfl⟩
  · refine ⟨(face N P)⁻¹ d, ?_⟩
    have h1 := sameCycle_step (aface_spH N P ((face N P)⁻¹ d))
    have h2 := sameCycle_step (aface_mu N P ((face N P)⁻¹ d))
    rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h2
    exact h1.trans h2
  · exact ⟨d, sameCycle_step (aface_spH N P d)⟩
  · refine ⟨(face N P)⁻¹ d, ?_⟩
    have h1 := sameCycle_step (aface_spH N P ((face N P)⁻¹ d))
    have h2 := sameCycle_step (aface_mu N P ((face N P)⁻¹ d))
    rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h2
    exact (h1.trans h2).trans (sameCycle_step (aface_lift N P d))
  · exact ⟨d, Equiv.Perm.SameCycle.refl _ _⟩

/-- **The faces of the augmentation are counted by the darts of `N`.** -/
theorem orbitCount_aface : orbitCount (aface N P) = Fintype.card (Dart Lk) := by
  rw [← card_orbitQuotient, ← Nat.card_eq_fintype_card]
  symm
  apply Nat.card_eq_of_bijective (fun d : Dart Lk => (Quotient.mk _ (spH d) : OrbitQuotient (aface N P)))
  constructor
  · intro d d' h
    exact (sameCycle_spH_iff N P d d').mp (Quotient.exact h)
  · intro q
    induction q using Quotient.inductionOn with
    | h z =>
      obtain ⟨d, hd⟩ := exists_spH_sameCycle N P z
      exact ⟨d, Quotient.sound hd⟩

/-! ### Vertices -/

/-- Two darts lie on the same rotation cycle exactly when they have the same host. -/
theorem augRows_sameCycle_iff (z z' : Dart (ALk Lk)) :
    (augRows N P).rotation.SameCycle z z' ↔ host (aug N P).graph z = host (aug N P).graph z' :=
  RotationRows.sameCycle_iff_host _ z z'

/-- **The vertices of the augmentation**: the old vertices with darts, the
subdivision variables and the hubs give distinct rotation orbits. -/
theorem orbitCount_le_augRows :
    orbitCount P.rows.rotation + Fintype.card Lk + orbitCount (face N P) ≤
      orbitCount (augRows N P).rotation := by
  rw [← card_orbitQuotient, ← card_orbitQuotient, ← card_orbitQuotient,
    ← Nat.card_eq_fintype_card (α := Lk), ← Nat.card_sum, ← Nat.card_sum]
  let Φ : (OrbitQuotient P.rows.rotation ⊕ Lk) ⊕ OrbitQuotient (face N P) →
      OrbitQuotient (augRows N P).rotation := fun x => match x with
    | .inl (.inl q) => Quotient.mk _ (lift q.out)
    | .inl (.inr a) => Quotient.mk _ (nu (a, true))
    | .inr q => Quotient.mk _ (spH q.out)
  apply Nat.card_le_card_of_injective Φ
  have hq : ∀ (z z' : Dart (ALk Lk)), (Quotient.mk _ z : OrbitQuotient (augRows N P).rotation) =
      Quotient.mk _ z' ↔ host (aug N P).graph z = host (aug N P).graph z' := fun z z' => by
    rw [← augRows_sameCycle_iff]
    exact Quotient.eq
  rintro ((q | a) | q) ((q' | a') | q') h <;> simp only [Φ, hq, host_lift, host_nu, host_spH] at h
  · have : q = q' := Quotient.out_equiv_out.mp
      (by exact (RotationRows.sameCycle_iff_host P.rows _ _).mpr (vmap_injective N P h))
    rw [this]
  · exact absurd h (vmap_ne_mv N P _ _)
  · exact absurd h (vmap_ne_hub N P _ _)
  · exact absurd h.symm (vmap_ne_mv N P _ _)
  · rw [mv_injective N P h]
  · exact absurd h (mv_ne_hub N P _ _)
  · exact absurd h.symm (vmap_ne_hub N P _ _)
  · exact absurd h.symm (mv_ne_hub N P _ _)
  · have : q = q' := Quotient.out_equiv_out.mp (by exact (hub_eq_iff N P _ _).mp h)
    rw [this]

/-! ### Components -/

/-- A step of the original rotation system connects the lifted darts. -/
theorem connected_lift_of_step {d d' : Dart Lk} (h : (rotationSystem P.rows).Step d d') :
    (rotationSystem (augRows N P)).Connected (lift d) (lift d') := by
  rcases h with h | h
  · apply Relation.EqvGen.rel
    left
    change (augRows N P).rotation (lift d) = lift d'
    rw [augRows_rotation_lift]
    exact congrArg lift h
  · change reversePerm Lk d = d' at h
    subst h
    have s1 : (rotationSystem (augRows N P)).Step (lift d) (nu d) := Or.inr (reverse_lift d)
    have s2 : (rotationSystem (augRows N P)).Step (nu d) (spM d) :=
      Or.inl (augRows_rotation_nu N P d)
    have s3 : (rotationSystem (augRows N P)).Step (spM d) (mu d) :=
      Or.inl (augRows_rotation_spM N P d)
    have s4 : (rotationSystem (augRows N P)).Step (mu d) (lift (reversePerm Lk d)) :=
      Or.inr (reverse_mu d)
    exact ((Relation.EqvGen.rel _ _ s1).trans _ _ _ (Relation.EqvGen.rel _ _ s2)).trans _ _ _
      ((Relation.EqvGen.rel _ _ s3).trans _ _ _ (Relation.EqvGen.rel _ _ s4))

/-- Connected darts of the original have connected lifts. -/
theorem connected_lift {d d' : Dart Lk} (h : (rotationSystem P.rows).Connected d d') :
    (rotationSystem (augRows N P)).Connected (lift d) (lift d') := by
  induction h with
  | rel x y h => exact connected_lift_of_step N P h
  | refl => exact Relation.EqvGen.refl _
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih1 ih2 => exact ih1.trans _ _ _ ih2

/-- Every dart of the augmentation is connected to a lifted dart. -/
theorem exists_lift_connected (z : Dart (ALk Lk)) :
    ∃ d, (rotationSystem (augRows N P)).Connected (lift d) z := by
  have hmu : ∀ d, (rotationSystem (augRows N P)).Connected (lift (reversePerm Lk d)) (mu d) :=
    fun d => Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr (reverse_mu d) :
      (rotationSystem (augRows N P)).Step (mu d) _))
  have hsp : ∀ d, (rotationSystem (augRows N P)).Connected (mu d) (spM d) :=
    fun d => Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inl (augRows_rotation_spM N P d) :
      (rotationSystem (augRows N P)).Step (spM d) (mu d)))
  have hsh : ∀ d, (rotationSystem (augRows N P)).Connected (spM d) (spH d) :=
    fun d => Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr (reverse_spH d) :
      (rotationSystem (augRows N P)).Step (spH d) (spM d)))
  rcases dart_cases z with ⟨d, rfl⟩ | ⟨d, rfl⟩ | ⟨d, rfl⟩ | ⟨d, rfl⟩
  · exact ⟨d, Relation.EqvGen.refl _⟩
  · exact ⟨_, hmu d⟩
  · exact ⟨_, (hmu d).trans _ _ _ (hsp d)⟩
  · exact ⟨_, ((hmu d).trans _ _ _ (hsp d)).trans _ _ _ (hsh d)⟩

/-- The augmentation has at most as many components as the original. -/
theorem componentCount_augRows_le :
    (rotationSystem (augRows N P)).componentCount ≤ (rotationSystem P.rows).componentCount := by
  unfold PermutationSystem.componentCount
  let Ψ : (rotationSystem P.rows).ComponentQuotient → (rotationSystem (augRows N P)).ComponentQuotient :=
    Quotient.lift (fun d => Quotient.mk _ (lift d)) fun d d' h => Quotient.sound (connected_lift N P h)
  apply Nat.card_le_card_of_surjective Ψ
  intro q
  induction q using Quotient.inductionOn with
  | h z =>
    obtain ⟨d, hd⟩ := exists_lift_connected N P z
    exact ⟨Quotient.mk _ d, Quotient.sound hd⟩

/-! ### The Euler measure -/

/-- The augmentation has four times as many darts. -/
theorem card_dart_aLk : Fintype.card (Dart (ALk Lk)) = 4 * Fintype.card (Dart Lk) := by
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_bool]
  ring

/-- **The augmentation is plane.** -/
theorem augRows_plane : (rotationSystem (augRows N P)).planarEulerMeasure = 0 := by
  have hN := P.plane
  have hC := componentCount_augRows_le N P
  have hV := orbitCount_le_augRows N P
  have hF := orbitCount_aface N P
  have hcard := card_dart_aLk (Lk := Lk)
  have hL : Fintype.card (Dart Lk) = 2 * Fintype.card Lk := by
    simp [Fintype.card_prod, Fintype.card_bool, mul_comm]
  let _ : LinearOrder (Dart (ALk Lk)) :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  have hnn := (rotationSystem (augRows N P)).planarEulerMeasure_nonnegative
    (Cycles.reversePerm_involutive' _) (Cycles.reversePerm_ne')
  unfold PermutationSystem.planarEulerMeasure PermutationSystem.eulerPotential at hN hnn ⊢
  change 2 * ((rotationSystem P.rows).componentCount : ℤ) - (orbitCount P.rows.rotation : ℤ) -
    (orbitCount (face N P) : ℤ) + ((Fintype.card (Dart Lk) / 2 : ℕ) : ℤ) = 0 at hN
  change 0 ≤ 2 * ((rotationSystem (augRows N P)).componentCount : ℤ) -
    (orbitCount (augRows N P).rotation : ℤ) - (orbitCount (aface N P) : ℤ) +
      ((Fintype.card (Dart (ALk Lk)) / 2 : ℕ) : ℤ) at hnn
  change 2 * ((rotationSystem (augRows N P)).componentCount : ℤ) -
    (orbitCount (augRows N P).rotation : ℤ) - (orbitCount (aface N P) : ℤ) +
      ((Fintype.card (Dart (ALk Lk)) / 2 : ℕ) : ℤ) = 0
  have key : Fintype.card (Dart (ALk Lk)) / 2 = 4 * Fintype.card Lk := by rw [hcard, hL]; omega
  have key2 : Fintype.card (Dart Lk) / 2 = Fintype.card Lk := by rw [hL]; omega
  have hF' : orbitCount (aface N P) = 2 * Fintype.card Lk := hF.trans hL
  rw [key, hF'] at hnn ⊢
  rw [key2] at hN
  have hC' : ((rotationSystem (augRows N P)).componentCount : ℤ) ≤
      ((rotationSystem P.rows).componentCount : ℤ) := by exact_mod_cast hC
  have hV' : (orbitCount P.rows.rotation : ℤ) + Fintype.card Lk + orbitCount (face N P) ≤
      (orbitCount (augRows N P).rotation : ℤ) := by exact_mod_cast hV
  push_cast at hnn ⊢
  omega

/-- **The plane augmentation is a plane network.** -/
def planeNet_aug : PlaneNet (aug N P) where
  rows := augRows N P
  plane := augRows_plane N P
  legs c := by
    change (P.rows.row (.inl c)).map lift = _
    rw [P.legs c, List.map_ofFn]
    rfl

end SymPlGH.Hardness.Sorted.Cycles.Aug
