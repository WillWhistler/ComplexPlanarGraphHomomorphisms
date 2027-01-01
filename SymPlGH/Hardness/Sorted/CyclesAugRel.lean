module

public import SymPlGH.Hardness.Sorted.CyclesAugCycles

/-!
# Links sharing a vertex of the augmentation are connected through cycles

Lemma 27.8, the plane augmentation. In `aug N P`, any
two links sharing a vertex are connected through simple cycles, except the
links with an end of degree one (`Exc`), whose labels vanish in every
labelling of nonzero weight (`forced_exc`).

* At an old vertex, consecutive halves in the rotation lie on a face
  quadrilateral, or are the two halves of a loop (`rel_lift_of_host`).
* At a hub, consecutive spokes lie on a face quadrilateral, or are two
  spokes to one subdivision variable (`rel_spoke_of_sameCycle`).
* At a subdivision variable `m_a`, the four links `a, spoke (a,+), a⁺,
  spoke (a,-)` are joined around its four corners (`rel_m`).
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

noncomputable section

namespace SymPlGH.Hardness.Sorted.Cycles

open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.PlanarityLRRealization
open PlanarHom.Boolean (Cube)
open SymPlGH.IsingProbes SymPlGH.Core
open scoped Classical

variable {e : ℕ} {G : Type}
variable {Lk Cn V : Type} [Fintype Lk] [Fintype Cn] [Fintype V]

/-! ### Links at a vertex with one dart -/

/-- `unary_eq_zero` at an arity equal to one. -/
theorem unary_eq_zero' {group : Fin e → G} {K : PlaneClass group} (hcut : CutBinaries K) {n : ℕ}
    (hn : n = 1) {A : (Fin n → Cube e) → ℂ}
    (hQ : ∃ Q ∈ K.mem n, A = fun α => walshL (List.ofFn α) Q) (hA : NormalFn group n A)
    (α : Fin n → Cube e) (k : Fin n) (hk : α k ≠ cube0) : A α = 0 := by
  subst hn
  have : k = 0 := Subsingleton.elim _ _
  subst this
  exact unary_eq_zero hcut hQ hA.one α hk

namespace Net

variable {N : Net Lk Cn V} [DecidableEq Lk]

/-- A dart fixed by the rotation is the only dart at its vertex. -/
theorem eq_of_fixed (R : RotationRows N.graph) {z0 : Dart Lk} (hfix : R.rotation z0 = z0)
    {z : Dart Lk} (hz : (N.graph.dartPair z).1 = (N.graph.dartPair z0).1) : z = z0 :=
  ((((RotationRows.sameCycle_iff_host R z0 z).mpr hz.symm).eq_of_left hfix)).symm

/-- The link of the only dart at a variable carries the zero label. -/
theorem forced_of_fixed_var (R : RotationRows N.graph) {z0 : Dart Lk}
    (hfix : R.rotation z0 = z0) {v : V} (hv : (N.graph.dartPair z0).1 = .inr v)
    (A : (c : Cn) → (Fin (N.ar c) → Cube e) → ℂ) (η : Lk → Cube e) (hη : N.wt A η ≠ 0) :
    η z0.1 = cube0 := by
  have hat : ∀ z : Dart Lk, (N.graph.dartPair z).1 = .inr v ↔ z = z0 := fun z =>
    ⟨fun h => eq_of_fixed R hfix (h.trans hv.symm), fun h => h ▸ hv⟩
  have hsrc : ∀ b, N.src b = .inr v ↔ (b, true) = z0 := fun b => hat (b, true)
  have htgt : ∀ b, N.tgt b = v ↔ (b, false) = z0 := fun b => by
    rw [← hat (b, false)]
    exact ⟨fun h => by rw [← h]; rfl, fun h => Sum.inr_injective h⟩
  apply N.forced_of_pendant (v := v) _ _ A η hη
  · unfold endCount
    rcases z0 with ⟨ℓ, _ | _⟩
    · have h1 : ¬ N.src ℓ = .inr v := fun h => by simpa using (hsrc ℓ).mp h
      have h2 : N.tgt ℓ = v := (htgt ℓ).mpr rfl
      simp [h1, h2]
    · have h1 : N.src ℓ = .inr v := (hsrc ℓ).mpr rfl
      have h2 : ¬ N.tgt ℓ = v := fun h => by simpa using (htgt ℓ).mp h
      simp [h1, h2]
  · intro b hb
    unfold endCount
    have h1 : ¬ N.src b = .inr v := fun h => hb (by rw [← (hsrc b).mp h])
    have h2 : ¬ N.tgt b = v := fun h => hb (by rw [← (htgt b).mp h])
    simp [h1, h2]

/-- The leg of a constraint with one dart carries the zero label. -/
theorem forced_of_fixed_con {group : Fin e → G} {K : PlaneClass group} (hcut : CutBinaries K)
    (R : RotationRows N.graph) {z0 : Dart Lk} (hfix : R.rotation z0 = z0) {c : Cn}
    (hc : (N.graph.dartPair z0).1 = .inl c) (A : (c : Cn) → (Fin (N.ar c) → Cube e) → ℂ)
    (hQ : ∃ Q ∈ K.mem (N.ar c), A c = fun α => walshL (List.ofFn α) Q)
    (hA : NormalFn group (N.ar c) (A c)) (η : Lk → Cube e) (hη : N.wt A η ≠ 0) :
    η z0.1 = cube0 := by
  have hsrc : N.src z0.1 = .inl c := by
    rcases z0 with ⟨ℓ, _ | _⟩
    · simp [Net.graph, MultiGraph.dartPair] at hc
    · exact hc
  obtain ⟨k0, hk0⟩ := N.leg_of_src z0.1 c hsrc
  have hall : ∀ k, N.leg c k = z0.1 := fun k => by
    have := eq_of_fixed R hfix (z := (N.leg c k, true))
      (by rw [hc]; exact N.src_leg c k)
    exact congrArg Prod.fst this
  have har : N.ar c = 1 := by
    have : Fintype.card (Fin (N.ar c)) = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨k0, fun k => N.leg_inj c ((hall k).trans (hall k0).symm)⟩
    simpa using this
  by_contra hz
  apply hη
  unfold wt
  split_ifs
  · refine Finset.prod_eq_zero (Finset.mem_univ c) ?_
    obtain ⟨Q, hQm, hAQ⟩ := hQ
    exact unary_eq_zero' hcut har ⟨Q, hQm, hAQ⟩ hA _ k0 (by simpa [hk0] using hz)
  · rfl

end Net

namespace Aug

open SymPlGH.Bridge.RotationContour

variable [DecidableEq Lk] (N : Net Lk Cn V) (P : PlaneNet N)

/-! ### Digons -/

/-- A loop and its middle link lie on a common cycle. -/
theorem onCycle_loop (a : Lk) (h : N.src a = .inr (N.tgt a)) :
    (aug N P).OnCycle (.inl a) (.inr (.inl a)) := by
  apply (aug N P).onCycle_of_two (x := vmap N P (N.src a)) (y := mv N P a) (vmap_ne_mv N P _ _)
    (by simp)
  · exact Or.inl ⟨rfl, rfl⟩
  · refine Or.inl ⟨rfl, ?_⟩
    rw [h]
    rfl

/-- Two spokes of consecutive face darts on the same link lie on a common cycle. -/
theorem onCycle_spokes {d : Dart Lk} (hne : face N P d ≠ d) (hl : (face N P d).1 = d.1) :
    (aug N P).OnCycle (.inr (.inr d)) (.inr (.inr (face N P d))) := by
  apply (aug N P).onCycle_of_two (x := mv N P d.1) (y := hub N P d) (mv_ne_hub N P _ _)
    (by simpa using hne.symm)
  · exact Or.inl ⟨rfl, rfl⟩
  · refine Or.inr ⟨?_, ?_⟩
    · change mv N P (face N P d).1 = mv N P d.1
      rw [hl]
    · change hub N P (face N P d) = hub N P d
      rw [hub_eq_iff]
      exact (Equiv.Perm.SameCycle.refl _ d).symm.apply_right.symm

/-! ### At an old vertex and at a hub -/

/-- The face permutation at a reversed dart is the rotation. -/
theorem face_reverse (d : Dart Lk) : face N P (reversePerm Lk d) = P.rows.rotation d := by
  rw [face, Equiv.Perm.mul_apply]
  rcases d with ⟨a, b⟩
  simp [reversePerm]

/-- A dart on the link `a` is one of its two ends. -/
theorem dart_eq_of_fst {x : Dart Lk} {a : Lk} (h : x.1 = a) : x = (a, true) ∨ x = (a, false) := by
  rcases x with ⟨b, _ | _⟩ <;> simp_all

/-- A lifted link is related to the lift of its rotation. -/
theorem rel_lift_rot (d : Dart Lk) : R N P (lift d).1 (lift (P.rows.rotation d)).1 := by
  by_cases h1 : P.rows.rotation d = d
  · rw [h1]
    exact Relation.EqvGen.refl _
  by_cases h2 : (P.rows.rotation d).1 = d.1
  · -- a loop at the host of `d`
    have hrev : P.rows.rotation d = reversePerm Lk d := by
      rcases d with ⟨a, b⟩
      rcases hσ : P.rows.rotation (a, b) with ⟨a', b'⟩
      rw [hσ] at h1 h2
      simp only at h2
      subst h2
      have : b' = !b := by
        cases b <;> cases b' <;> simp_all
      simp [reversePerm, this]
    have hhost := P.rows.next_host d
    change (N.graph.dartPair (P.rows.rotation d)).1 = _ at hhost
    rw [hrev] at hhost
    rcases d with ⟨a, _ | _⟩
    · have hl : N.src a = .inr (N.tgt a) := hhost
      rw [hrev]
      exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (onCycle_loop N P a hl))
    · have hl : N.src a = .inr (N.tgt a) := hhost.symm
      rw [hrev]
      exact Relation.EqvGen.rel _ _ (onCycle_loop N P a hl)
  · have hval : (reversePerm Lk d).1 ≠ (face N P (reversePerm Lk d)).1 := by
      rw [face_reverse]
      exact fun h => h2 h.symm
    have := onCycle_quad N P hval (i := 1) (j := 2) (by decide)
    have e1 : quadLinks N P (reversePerm Lk d) 1 = (lift d).1 := by
      change (lift (reversePerm Lk (reversePerm Lk d))).1 = _
      rcases d with ⟨a, b⟩
      simp [reversePerm]
    have e2 : quadLinks N P (reversePerm Lk d) 2 = (lift (P.rows.rotation d)).1 := by
      change (lift (face N P (reversePerm Lk d))).1 = _
      rw [face_reverse]
    rw [e1, e2] at this
    exact Relation.EqvGen.rel _ _ this

/-- Lifts of darts with the same host are related. -/
theorem rel_lift_of_host {d d' : Dart Lk} (h : host N.graph d = host N.graph d') :
    R N P (lift d).1 (lift d').1 := by
  obtain ⟨n, rfl⟩ := ((RotationRows.sameCycle_iff_host P.rows d d').mpr h).exists_nat_pow_eq
  induction n with
  | zero => exact Relation.EqvGen.refl _
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact (ih (by
      have := P.rows.rotation_iterate_host d n
      simpa [Equiv.Perm.iterate_eq_pow] using this.symm)).trans _ _ _
      (rel_lift_rot N P _)

/-- A spoke is related to the spoke of its face successor. -/
theorem rel_spoke_face (d : Dart Lk) :
    R N P (.inr (.inr d)) (.inr (.inr (face N P d))) := by
  by_cases h1 : face N P d = d
  · rw [h1]
    exact Relation.EqvGen.refl _
  by_cases h2 : (face N P d).1 = d.1
  · exact Relation.EqvGen.rel _ _ (onCycle_spokes N P h1 h2)
  · exact Relation.EqvGen.rel _ _ (onCycle_quad N P (fun h => h2 h.symm) (i := 0) (j := 3)
      (by decide))

/-- Spokes of darts on the same face are related. -/
theorem rel_spoke_of_sameCycle {d d' : Dart Lk} (h : (face N P).SameCycle d d') :
    R N P (.inr (.inr d)) (.inr (.inr d')) := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  induction n with
  | zero => exact Relation.EqvGen.refl _
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact (ih ⟨n, by simp⟩).trans _ _ _ (rel_spoke_face N P _)

/-! ### The links with an end of degree one -/

/-- The links of the augmentation with an end of degree one: the half at a
vertex of `N` with one dart, the spoke of a face of `N` with one dart. -/
def Exc : ALk Lk → Prop
  | .inl a => P.rows.rotation (a, true) = (a, true)
  | .inr (.inl a) => P.rows.rotation (a, false) = (a, false)
  | .inr (.inr d) => face N P d = d

/-! ### At a subdivision variable -/

/-- The face permutation sends the source end of a link to the rotation of its target end. -/
theorem face_true (a : Lk) : face N P (a, true) = P.rows.rotation (a, false) := by
  rw [show ((a, true) : Dart Lk) = reversePerm Lk (a, false) from rfl, face_reverse]

/-- The face permutation sends the target end of a link to the rotation of its source end. -/
theorem face_false (a : Lk) : face N P (a, false) = P.rows.rotation (a, true) := by
  rw [show ((a, false) : Dart Lk) = reversePerm Lk (a, true) from rfl, face_reverse]

/-- The first link of a quadrilateral is its spoke. -/
theorem quadLinks_zero (d : Dart Lk) : quadLinks N P d 0 = .inr (.inr d) := rfl
/-- The second link of a quadrilateral is the lift of the reversed dart. -/
theorem quadLinks_one (d : Dart Lk) : quadLinks N P d 1 = (lift (reversePerm Lk d)).1 := rfl
/-- The third link of a quadrilateral is the lift of the face successor. -/
theorem quadLinks_two (d : Dart Lk) : quadLinks N P d 2 = (lift (face N P d)).1 := rfl
/-- The fourth link of a quadrilateral is the spoke of the face successor. -/
theorem quadLinks_three (d : Dart Lk) : quadLinks N P d 3 = .inr (.inr (face N P d)) := rfl

/-- Outside the exceptional links, a link is related to its source spoke. -/
theorem corner1 (a : Lk) (h0 : ¬ Exc N P (.inl a)) (h1 : ¬ Exc N P (.inr (.inr (a, true)))) :
    R N P (.inl a) (.inr (.inr (a, true))) := by
  set x := (face N P)⁻¹ (a, true) with hx
  have hfx : face N P x = (a, true) := by rw [hx, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
  have hval : x.1 ≠ (face N P x).1 := by
    rw [hfx]
    intro hx1
    rcases dart_eq_of_fst hx1 with h | h
    · exact h1 (by change face N P (a, true) = (a, true); have := hfx; rw [h] at this; exact this)
    · apply h0
      change P.rows.rotation (a, true) = (a, true)
      rw [← face_false, ← h, hfx]
  have := onCycle_quad N P hval (i := 2) (j := 3) (by decide)
  rw [quadLinks_two, quadLinks_three, hfx] at this
  exact Relation.EqvGen.rel _ _ this

/-- Outside the exceptional links, the source spoke of a link is related to its middle link. -/
theorem corner2 (a : Lk) (h1 : ¬ Exc N P (.inr (.inr (a, true)))) (h2 : ¬ Exc N P (.inr (.inl a))) :
    R N P (.inr (.inr (a, true))) (.inr (.inl a)) := by
  have hval : ((a, true) : Dart Lk).1 ≠ (face N P (a, true)).1 := by
    intro hx1
    rcases dart_eq_of_fst hx1.symm with h | h
    · exact h1 h
    · apply h2
      change P.rows.rotation (a, false) = (a, false)
      rw [← face_true, h]
  have := onCycle_quad N P hval (i := 0) (j := 1) (by decide)
  rw [quadLinks_zero, quadLinks_one] at this
  exact Relation.EqvGen.rel _ _ this

/-- Outside the exceptional links, the middle link is related to the target spoke. -/
theorem corner3 (a : Lk) (h2 : ¬ Exc N P (.inr (.inl a))) (h3 : ¬ Exc N P (.inr (.inr (a, false)))) :
    R N P (.inr (.inl a)) (.inr (.inr (a, false))) := by
  set x := (face N P)⁻¹ (a, false) with hx
  have hfx : face N P x = (a, false) := by rw [hx, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
  have hval : x.1 ≠ (face N P x).1 := by
    rw [hfx]
    intro hx1
    rcases dart_eq_of_fst hx1 with h | h
    · apply h2
      change P.rows.rotation (a, false) = (a, false)
      rw [← face_true, ← h, hfx]
    · exact h3 (by change face N P (a, false) = (a, false); have := hfx; rw [h] at this; exact this)
  have := onCycle_quad N P hval (i := 2) (j := 3) (by decide)
  rw [quadLinks_two, quadLinks_three, hfx] at this
  exact Relation.EqvGen.rel _ _ this

/-- Outside the exceptional links, the target spoke is related to the lifted link. -/
theorem corner4 (a : Lk) (h3 : ¬ Exc N P (.inr (.inr (a, false)))) (h0 : ¬ Exc N P (.inl a)) :
    R N P (.inr (.inr (a, false))) (.inl a) := by
  have hval : ((a, false) : Dart Lk).1 ≠ (face N P (a, false)).1 := by
    intro hx1
    rcases dart_eq_of_fst hx1.symm with h | h
    · apply h0
      change P.rows.rotation (a, true) = (a, true)
      rw [← face_false, h]
    · exact h3 h
  have := onCycle_quad N P hval (i := 0) (j := 1) (by decide)
  rw [quadLinks_zero, quadLinks_one] at this
  exact Relation.EqvGen.rel _ _ this

/-- If the source spoke is exceptional, the lifted and middle links are related. -/
theorem diag02 (a : Lk) (h1 : Exc N P (.inr (.inr (a, true)))) :
    R N P (.inl a) (.inr (.inl a)) := by
  have h1' : P.rows.rotation (a, false) = (a, true) := by
    rw [← face_true]
    exact h1
  have hh := P.rows.next_host (a, false)
  change (N.graph.dartPair (P.rows.rotation (a, false))).1 = _ at hh
  rw [h1'] at hh
  exact Relation.EqvGen.rel _ _ (onCycle_loop N P a hh)

/-- If the middle link is exceptional, the two spokes are related. -/
theorem diag13 (a : Lk) (h2 : Exc N P (.inr (.inl a))) :
    R N P (.inr (.inr (a, true))) (.inr (.inr (a, false))) := by
  apply rel_spoke_of_sameCycle
  have : face N P (a, true) = (a, false) := by
    rw [face_true]
    exact h2
  exact ⟨1, by simpa using this⟩

/-- Outside the exceptional links, the lifted and middle links are related. -/
theorem rel02 (a : Lk) (h0 : ¬ Exc N P (.inl a)) (h2 : ¬ Exc N P (.inr (.inl a))) :
    R N P (.inl a) (.inr (.inl a)) := by
  by_cases h1 : Exc N P (.inr (.inr (a, true)))
  · exact diag02 N P a h1
  · exact (corner1 N P a h0 h1).trans _ _ _ (corner2 N P a h1 h2)

/-- Outside the exceptional links, the two spokes are related. -/
theorem rel13 (a : Lk) (h1 : ¬ Exc N P (.inr (.inr (a, true))))
    (h3 : ¬ Exc N P (.inr (.inr (a, false)))) :
    R N P (.inr (.inr (a, true))) (.inr (.inr (a, false))) := by
  by_cases h2 : Exc N P (.inr (.inl a))
  · exact diag13 N P a h2
  · exact (corner2 N P a h1 h2).trans _ _ _ (corner3 N P a h2 h3)

/-- **At a subdivision variable** the links other than those with an end of
degree one are connected through simple cycles. -/
theorem rel_m (a : Lk) {ℓ ℓ' : ALk Lk}
    (hℓ : ℓ = .inl a ∨ ℓ = .inr (.inr (a, true)) ∨ ℓ = .inr (.inl a) ∨ ℓ = .inr (.inr (a, false)))
    (hℓ' : ℓ' = .inl a ∨ ℓ' = .inr (.inr (a, true)) ∨ ℓ' = .inr (.inl a) ∨
      ℓ' = .inr (.inr (a, false)))
    (n : ¬ Exc N P ℓ) (n' : ¬ Exc N P ℓ') : R N P ℓ ℓ' := by
  rcases hℓ with rfl | rfl | rfl | rfl <;> rcases hℓ' with rfl | rfl | rfl | rfl <;>
    first
    | exact Relation.EqvGen.refl _
    | exact corner1 N P a n n'
    | exact Relation.EqvGen.symm _ _ (corner1 N P a n' n)
    | exact corner2 N P a n n'
    | exact Relation.EqvGen.symm _ _ (corner2 N P a n' n)
    | exact corner3 N P a n n'
    | exact Relation.EqvGen.symm _ _ (corner3 N P a n' n)
    | exact corner4 N P a n n'
    | exact Relation.EqvGen.symm _ _ (corner4 N P a n' n)
    | exact rel02 N P a n n'
    | exact Relation.EqvGen.symm _ _ (rel02 N P a n' n)
    | exact rel13 N P a n n'
    | exact Relation.EqvGen.symm _ _ (rel13 N P a n' n)

/-- **Links sharing a vertex of the augmentation**, other than those with
an end of degree one, are connected through simple cycles. -/
theorem rel_shared (x : Cn ⊕ AV N P) (ℓ ℓ' : ALk Lk) (n : ¬ Exc N P ℓ) (n' : ¬ Exc N P ℓ')
    (hi : (aug N P).Inc ℓ x) (hi' : (aug N P).Inc ℓ' x) : R N P ℓ ℓ' := by
  have hdart : ∀ m, (aug N P).Inc m x → ∃ z : Dart (ALk Lk), z.1 = m ∧ host (aug N P).graph z = x :=
    fun m h => by
      rcases h with h | h
      · exact ⟨(m, true), rfl, h⟩
      · exact ⟨(m, false), rfl, h⟩
  obtain ⟨z, rfl, hz⟩ := hdart ℓ hi
  obtain ⟨z', rfl, hz'⟩ := hdart ℓ' hi'
  have hh : host (aug N P).graph z = host (aug N P).graph z' := hz.trans hz'.symm
  have hmem : ∀ d : Dart Lk, (mu d).1 = .inl d.1 ∨ (mu d).1 = .inr (.inl d.1) := fun d => by
    rcases d with ⟨b, _ | _⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hM : ∀ (d : Dart Lk) (y : Dart (ALk Lk)), (y = mu d ∨ y = spM d) →
      (y.1 = .inl d.1 ∨ y.1 = .inr (.inr (d.1, true)) ∨ y.1 = .inr (.inl d.1) ∨
        y.1 = .inr (.inr (d.1, false))) := fun d y hy => by
    rcases hy with rfl | rfl
    · rcases hmem d with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inl h))
    · rcases d with ⟨b, _ | _⟩
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact Or.inr (Or.inl rfl)
  rcases dart_cases z with ⟨d, rfl⟩ | ⟨d, rfl⟩ | ⟨d, rfl⟩ | ⟨d, rfl⟩ <;>
    rcases dart_cases z' with ⟨d', rfl⟩ | ⟨d', rfl⟩ | ⟨d', rfl⟩ | ⟨d', rfl⟩ <;>
    simp only [host_lift, host_mu, host_spM, host_spH] at hh
  · exact rel_lift_of_host N P (vmap_injective N P hh)
  · exact absurd hh (vmap_ne_mv N P _ _)
  · exact absurd hh (vmap_ne_mv N P _ _)
  · exact absurd hh (vmap_ne_hub N P _ _)
  · exact absurd hh.symm (vmap_ne_mv N P _ _)
  · have e := mv_injective N P hh
    exact rel_m N P d.1 (hM d _ (Or.inl rfl)) (e ▸ hM d' _ (Or.inl rfl)) n n'
  · have e := mv_injective N P hh
    exact rel_m N P d.1 (hM d _ (Or.inl rfl)) (e ▸ hM d' _ (Or.inr rfl)) n n'
  · exact absurd hh (mv_ne_hub N P _ _)
  · exact absurd hh.symm (vmap_ne_mv N P _ _)
  · have e := mv_injective N P hh
    exact rel_m N P d.1 (hM d _ (Or.inr rfl)) (e ▸ hM d' _ (Or.inl rfl)) n n'
  · have e := mv_injective N P hh
    exact rel_m N P d.1 (hM d _ (Or.inr rfl)) (e ▸ hM d' _ (Or.inr rfl)) n n'
  · exact absurd hh (mv_ne_hub N P _ _)
  · exact absurd hh.symm (vmap_ne_hub N P _ _)
  · exact absurd hh.symm (mv_ne_hub N P _ _)
  · exact absurd hh.symm (mv_ne_hub N P _ _)
  · exact rel_spoke_of_sameCycle N P ((hub_eq_iff N P d d').mp hh)

end Aug

end SymPlGH.Hardness.Sorted.Cycles
