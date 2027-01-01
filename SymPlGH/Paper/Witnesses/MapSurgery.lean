module

public import SymPlGH.Paper.Witnesses.MapSurgeryRows
public import SymPlGH.Paper.Darts

/-!
# Deleting an edge between two faces: proofs

Proofs of the two statements of `Surgery`: deleting an edge whose two darts lie on different
faces merges those two faces (and keeps every other face, the connectivity and the endpoint
corners), and a connected genus-zero map with one face is a tree.

The face permutation after the deletion is the first return, to the darts off `e`, of the old face
permutation composed with the transposition of the two darts of `e`
(`keptDarts_deleteFacePerm`). The transposition merges the two faces of `e`. The merged cycle
loses only the two darts of `e`, so it survives unless it consists of them alone, which happens
exactly when `e` is a loop and the only edge at its vertex. The endpoints of `e` stay joined along
the boundary walk of the face of `(e, true)`, which does not use `e`.
-/

@[expose] public section

namespace SymPlGH.Paper.Witnesses

open Equiv PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn
  PlanarHom.PlanarityLRRealization PlanarHom.FinitePermutationCycles

variable {V E : Type*} [Fintype E] [DecidableEq E] {G : PlanarHom.MultiGraph V E}

section Basic

omit [Fintype E] in
theorem faceOf_eq_iff (R : RotationRows G) (a b : Dart E) :
    R.faceOf a = R.faceOf b ↔ R.facePerm.SameCycle a b :=
  Quotient.eq

omit [Fintype E] in
theorem facePerm_apply (R : RotationRows G) (a : Dart E) : R.facePerm a = R.rotation
    (reversePerm E a) :=
  rfl

theorem tail_facePerm [Fintype V] (R : RotationRows G) (a : Dart E) :
    (G.dartPair (R.facePerm a)).1 = (G.dartPair a).2 := by
  rw [R.facePerm_host, dartPair_reverse_fst]

omit [Fintype E] in
theorem tail_rotation (R : RotationRows G) (a : Dart E) :
    (G.dartPair (R.rotation a)).1 = (G.dartPair a).1 :=
  R.next_host a

/-- Darts with the same tail lie in one cycle of the rotation. -/
theorem rotation_sameCycle (R : RotationRows G) {a b : Dart E}
    (h : (G.dartPair a).1 = (G.dartPair b).1) : R.rotation.SameCycle a b := by
  set v := (G.dartPair a).1
  have ha : a ∈ R.row v := (R.mem v a).mpr rfl
  have hb : b ∈ R.row v := (R.mem v b).mpr h.symm
  obtain ⟨n, hn⟩ := ((R.nodup v).isCycleOn_formPerm.2 ha hb).exists_nat_pow_eq
  refine ⟨n, ?_⟩
  rw [zpow_natCast, ← hn]
  refine (pow_apply_eq_of_agree (R.row v).formPerm R.rotation (fun b => (G.dartPair b).1 = v) ?_ ?_
    a rfl n).1
  · intro u hu
    exact (R.mem v _).mp (List.formPerm_apply_mem_of_mem ((R.mem v u).mpr hu))
  · intro u hu
    rw [rotation_apply, hu]

omit [Fintype E] [DecidableEq E] in
theorem reversePerm_true (e : E) : reversePerm E (e, true) = (e, false) := rfl

omit [Fintype E] [DecidableEq E] in
theorem reversePerm_false (e : E) : reversePerm E (e, false) = (e, true) := rfl

omit [Fintype E] [DecidableEq E] in
theorem dart_of_fst {e : E} {a : Dart E} (h : a.1 = e) : a = (e, true) ∨ a = (e, false) := by
  obtain ⟨f, b⟩ := a
  simp only at h
  subst h
  cases b <;> simp

omit [Fintype E] [DecidableEq E] in
theorem ne_reversePerm (c : Dart E) : c ≠ reversePerm E c := by
  intro h
  have := congrArg Prod.snd h
  simp [reversePerm] at this

omit [Fintype E] [DecidableEq E] in
/-- The darts of the edge of `c` are `c` and its reverse. -/
theorem eq_or_eq_reversePerm {e : E} {c : Dart E} (hc : c.1 = e) {x : Dart E} (hx : x.1 = e) :
    x = c ∨ x = reversePerm E c := by
  obtain ⟨f, b⟩ := c
  simp only at hc
  subst hc
  rcases dart_of_fst hx with rfl | rfl <;> cases b <;> simp [reversePerm]

omit [Fintype E] in
theorem facePerm_reversePerm (R : RotationRows G) (c : Dart E) :
    R.facePerm (reversePerm E c) = R.rotation c := by
  rw [facePerm_apply]; congr 1; simp [reversePerm]

end Basic

section Endpoint

omit [DecidableEq E] in
/-- A cycle of two darts swapped by the rotation contains only those two darts. -/
theorem eq_of_sameCycle_pair (σ : Perm (Dart E)) {c c' x : Dart E} (h1 : σ c = c') (h2 : σ c' = c)
    (h : σ.SameCycle c x) : x = c ∨ x = c' := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply]
    rcases ih with h | h <;> rw [h]
    · exact Or.inr h1
    · exact Or.inl h2

/-- **An endpoint that keeps a dart keeps one on the merged face.** Let `c` be a dart of `e`
whose two darts lie on different faces. If some dart off `e` has the tail of `c`, then some dart
off `e` with that tail lies on the face of `c` or on the face of its reverse. -/
theorem exists_off_endpoint (R : RotationRows G) {e : E} {c : Dart E} (hc : c.1 = e)
    (_hdiff : ¬ R.facePerm.SameCycle c (reversePerm E c))
    (hkeep : ∃ a : Dart E, a.1 ≠ e ∧ (G.dartPair a).1 = (G.dartPair c).1) :
    ∃ x : Dart E, x.1 ≠ e ∧ (G.dartPair x).1 = (G.dartPair c).1 ∧
      (R.facePerm.SameCycle x c ∨ R.facePerm.SameCycle x (reversePerm E c)) := by
  set r := R.rotation
  set c' := reversePerm E c
  obtain ⟨a, hae, hat⟩ := hkeep
  have hc' : c'.1 = e := hc
  have hcc' : c ≠ c' := ne_reversePerm c
  have hon : ∀ x : Dart E, x.1 = e → x = c ∨ x = c' := fun x hx => eq_or_eq_reversePerm hc hx
  -- `φ c' = r c` and `φ c = r c'`
  have hφc' : R.facePerm c' = r c := facePerm_reversePerm R c
  have hφc : R.facePerm c = r c' := facePerm_apply R c
  have hsame : r.SameCycle c a := rotation_sameCycle R hat.symm
  by_cases h1 : (r c).1 = e
  · rcases hon _ h1 with h1 | h1
    · -- `r c = c`: the rotation cycle of `c` is `{c}`, but it contains `a`
      exfalso
      obtain ⟨n, hn⟩ := hsame.exists_nat_pow_eq
      rw [Perm.pow_apply_eq_self_of_apply_eq_self h1] at hn
      exact hae (hn ▸ hc)
    · by_cases h2 : (r c').1 = e
      · rcases hon _ h2 with h2 | h2
        · exfalso
          rcases eq_of_sameCycle_pair r h1 h2 hsame with h | h
          · exact hae (h ▸ hc)
          · exact hae (h ▸ hc')
        · exfalso
          exact hcc' (r.injective (h1.trans h2.symm))
      · refine ⟨r c', h2, ?_, Or.inl ?_⟩
        · rw [tail_rotation, ← h1, tail_rotation]
        · rw [← hφc]; exact Perm.SameCycle.rfl.apply_left
  · refine ⟨r c, h1, tail_rotation R c, Or.inr ?_⟩
    rw [← hφc']; exact Perm.SameCycle.rfl.apply_left

omit [Fintype E] in
/-- When no dart off `e` has the tail of `c`, both faces of `e` consist of a single dart. -/
theorem facePerm_fixed_of_isolated (R : RotationRows G) {e : E} {c : Dart E} (hc : c.1 = e)
    (hdiff : ¬ R.facePerm.SameCycle c (reversePerm E c))
    (hiso : ∀ a : Dart E, a.1 ≠ e → (G.dartPair a).1 ≠ (G.dartPair c).1) :
    R.facePerm c = c ∧ R.facePerm (reversePerm E c) = reversePerm E c := by
  set r := R.rotation
  set c' := reversePerm E c
  have hc' : c'.1 = e := hc
  have hcc' : c ≠ c' := ne_reversePerm c
  have hon : ∀ x : Dart E, x.1 = e → x = c ∨ x = c' := fun x hx => eq_or_eq_reversePerm hc hx
  have hφc' : R.facePerm c' = r c := facePerm_reversePerm R c
  have hφc : R.facePerm c = r c' := facePerm_apply R c
  have h1 : (r c).1 = e := by
    by_contra h
    exact hiso _ h (tail_rotation R c)
  rcases hon _ h1 with h1 | h1
  · exfalso
    apply hdiff
    rw [← h1, ← hφc']
    exact Perm.SameCycle.rfl.apply_left
  · have h2 : (r c').1 = e := by
      by_contra h
      apply hiso _ h
      rw [tail_rotation, ← h1, tail_rotation]
    rcases hon _ h2 with h2 | h2
    · exact ⟨hφc.trans h2, hφc'.trans h1⟩
    · exact absurd (r.injective (h1.trans h2.symm)) hcc'

end Endpoint

section Connectivity

/-- A dart off `e` joins its two ends in the deleted graph. -/
theorem deleteEdge_joins (e : E) (a : Dart E) (ha : a.1 ≠ e) :
    (deleteEdge G e).componentSetoid Finset.univ (G.dartPair a).1 (G.dartPair a).2 := by
  obtain ⟨f, b⟩ := a
  cases b
  · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨⟨f, ha⟩, Finset.mem_univ _, rfl, rfl⟩)
  · exact Relation.EqvGen.rel _ _ ⟨⟨f, ha⟩, Finset.mem_univ _, rfl, rfl⟩

/-- **The deleted edge is not a bridge.** The ends of `e` stay joined along the boundary walk of
the face of `(e, true)`. -/
theorem deleteEdge_ends_joined [Fintype V] (R : RotationRows G) (e : E)
    (hdiff : ¬ R.facePerm.SameCycle (e, true) (e, false)) :
    (deleteEdge G e).componentSetoid Finset.univ (G.src e) (G.dst e) := by
  set φ := R.facePerm
  set d : Dart E := (e, true)
  have hwalk : ∀ n : ℕ, (deleteEdge G e).componentSetoid Finset.univ
      (G.dartPair ((φ ^ (n + 1)) d)).1 (G.dartPair d).2 := by
    intro n
    induction n with
    | zero =>
      rw [zero_add, pow_one, tail_facePerm]
    | succ n ih =>
      set a := (φ ^ (n + 1)) d
      have hsucc : (φ ^ (n + 1 + 1)) d = φ a := by rw [pow_succ', Perm.mul_apply]
      by_cases had : a = d
      · rw [hsucc, had, tail_facePerm]
      · have hae : a.1 ≠ e := by
          intro h
          rcases dart_of_fst h with h | h
          · exact had h
          · exact hdiff (h ▸ (Perm.sameCycle_pow_right.mpr (Perm.SameCycle.refl φ d)))
        rw [hsucc, tail_facePerm]
        exact Setoid.trans' _ (Setoid.symm' _ (deleteEdge_joins e a hae)) ih
  have hord := hwalk (orderOf φ - 1)
  rw [Nat.sub_add_cancel (orderOf_pos φ), pow_orderOf_eq_one, Perm.one_apply] at hord
  exact hord

/-- Vertices joined before deleting `e` are joined after. -/
theorem deleteEdge_componentSetoid [Fintype V] (R : RotationRows G) (e : E)
    (hdiff : ¬ R.facePerm.SameCycle (e, true) (e, false)) (u v : V)
    (h : G.componentSetoid Finset.univ u v) : (deleteEdge G e).componentSetoid Finset.univ u v := by
  induction h with
  | rel u v h =>
    obtain ⟨f, -, rfl, rfl⟩ := h
    by_cases hf : f = e
    · subst hf
      exact deleteEdge_ends_joined R f hdiff
    · exact Relation.EqvGen.rel _ _ ⟨⟨f, hf⟩, Finset.mem_univ _, rfl, rfl⟩
  | refl => exact Setoid.refl' _ _
  | symm u v _ ih => exact Setoid.symm' _ ih
  | trans u v w _ _ ih₁ ih₂ => exact Setoid.trans' _ ih₁ ih₂

end Connectivity

section Faces

/-- Cycles after the deletion, in terms of the merged permutation. -/
theorem deleteFacePerm_sameCycle_iff (R : RotationRows G) (e : E) (a b : Dart {f : E // f ≠ e}) :
    (deleteRotation R e).facePerm.SameCycle a b ↔
      (mergedFacePerm R e).SameCycle (liftDart a) (liftDart b) := by
  rw [sameCycle_iff_of_intertwine _ _ (keptDarts e) (keptDarts_deleteFacePerm R e) a b,
    sameCycle_firstReturn_iff]
  rfl

theorem mergedFacePerm_sameCycle_iff (R : RotationRows G) (e : E)
    (hdiff : ¬ R.facePerm.SameCycle (e, true) (e, false)) (u w : Dart E) :
    (mergedFacePerm R e).SameCycle u w ↔
      R.facePerm.SameCycle u w ∨
        ((R.facePerm.SameCycle u (e, true) ∨ R.facePerm.SameCycle u (e, false)) ∧
          (R.facePerm.SameCycle w (e, true) ∨ R.facePerm.SameCycle w (e, false))) :=
  sameCycle_mul_swap_iff _ _ _ hdiff u w

theorem count_deleteFacePerm (R : RotationRows G) (e : E) :
    count (deleteRotation R e).facePerm =
      Nat.card {c : Quotient (Perm.SameCycle.setoid (mergedFacePerm R e)) //
        ∃ x, OffEdge e x ∧ Quotient.mk _ x = c} := by
  rw [← count_firstReturn]
  exact count_congr _ _ (keptDarts e) (sameCycle_iff_of_intertwine _ _ (keptDarts e)
    (keptDarts_deleteFacePerm R e))

/-- Splitting the cycles of the merged permutation by whether they meet the darts off `e`. -/
theorem count_mergedFacePerm_split (R : RotationRows G) (e : E) :
    count (mergedFacePerm R e) = count (deleteRotation R e).facePerm +
      Nat.card {c : Quotient (Perm.SameCycle.setoid (mergedFacePerm R e)) //
        ¬ ∃ x, OffEdge e x ∧ Quotient.mk _ x = c} := by
  classical
  rw [count_deleteFacePerm, count, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
  have := Fintype.card_subtype_le (fun c : Quotient (Perm.SameCycle.setoid (mergedFacePerm R e)) =>
    ∃ x, OffEdge e x ∧ Quotient.mk _ x = c)
  omega

/-- Every cycle of the merged permutation other than the merged one meets the darts off `e`;
the merged cycle meets them unless both faces of `e` consist of a single dart. -/
theorem card_noOff_eq (R : RotationRows G) (e : E)
    (hdiff : ¬ R.facePerm.SameCycle (e, true) (e, false)) :
    Nat.card {c : Quotient (Perm.SameCycle.setoid (mergedFacePerm R e)) //
        ¬ ∃ x, OffEdge e x ∧ Quotient.mk _ x = c} =
      if R.facePerm (e, true) = (e, true) ∧ R.facePerm (e, false) = (e, false) then 1 else 0 := by
  set ψ := mergedFacePerm R e
  have hmerged : ∀ c : Quotient (Perm.SameCycle.setoid ψ),
      (¬ ∃ x, OffEdge e x ∧ Quotient.mk _ x = c) →
      c = Quotient.mk _ (e, true) := by
    intro c hc
    induction c using Quotient.inductionOn with
    | h u =>
    by_cases hu : u.1 = e
    · rcases dart_of_fst hu with rfl | rfl
      · rfl
      · apply Quotient.sound
        exact ((mergedFacePerm_sameCycle_iff R e hdiff _ _).mpr
          (Or.inr ⟨Or.inr (Perm.SameCycle.refl _ _), Or.inl (Perm.SameCycle.refl _ _)⟩))
    · exact absurd ⟨u, hu, rfl⟩ hc
  split_ifs with hfix
  · rw [Nat.card_eq_one_iff_exists]
    refine ⟨⟨Quotient.mk _ (e, true), ?_⟩, fun c => Subtype.ext (hmerged c.1 c.2)⟩
    rintro ⟨x, hx, hxc⟩
    have hs : ψ.SameCycle x (e, true) := Quotient.exact hxc
    apply hx
    rcases (mergedFacePerm_sameCycle_iff R e hdiff _ _).mp hs with h | ⟨h | h, -⟩
    · obtain ⟨n, hn⟩ := h.symm.exists_nat_pow_eq
      rw [Perm.pow_apply_eq_self_of_apply_eq_self hfix.1] at hn
      rw [← hn]
    · obtain ⟨n, hn⟩ := h.symm.exists_nat_pow_eq
      rw [Perm.pow_apply_eq_self_of_apply_eq_self hfix.1] at hn
      rw [← hn]
    · obtain ⟨n, hn⟩ := h.symm.exists_nat_pow_eq
      rw [Perm.pow_apply_eq_self_of_apply_eq_self hfix.2] at hn
      rw [← hn]
  · rw [Nat.card_eq_zero]
    left
    constructor
    rintro ⟨c, hc⟩
    have hc' := hmerged c hc
    subst hc'
    apply hc
    -- some dart off `e` lies on one of the two faces of `e`
    by_cases hkeep : ∃ a : Dart E, a.1 ≠ e ∧ (G.dartPair a).1 = (G.dartPair (e, true)).1
    · obtain ⟨x, hx, -, hxf⟩ := exists_off_endpoint R (c := (e, true)) rfl hdiff hkeep
      refine ⟨x, hx, Quotient.sound ?_⟩
      exact (mergedFacePerm_sameCycle_iff R e hdiff _ _).mpr
        (Or.inr ⟨hxf, Or.inl (Perm.SameCycle.refl _ _)⟩)
    · push Not at hkeep
      exact absurd (facePerm_fixed_of_isolated R (c := (e, true)) rfl hdiff hkeep) hfix

/-- The exact face count after the deletion. -/
theorem card_face_deleteRotation (R : RotationRows G) (e : E)
    (hdiff : ¬ R.facePerm.SameCycle (e, true) (e, false)) :
    Fintype.card (deleteRotation R e).Face + 1 +
        (if R.facePerm (e, true) = (e, true) ∧ R.facePerm (e, false) = (e, false) then 1 else 0) =
      Fintype.card R.Face := by
  have h1 := count_mergedFacePerm_split R e
  have h2 := count_mul_swap R.facePerm (e, true) (e, false) hdiff
  rw [card_noOff_eq R e hdiff] at h1
  change count (mergedFacePerm R e) + 1 = count R.facePerm at h2
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
  change count _ + 1 + _ = count _
  omega

end Faces

/-- A dart off `e` at the tail of `(e, true)` prevents both faces of `e` from being single darts. -/
theorem not_fixed_of_keep (R : RotationRows G) (e : E)
    (hkeep : ∃ a : Dart E, a.1 ≠ e ∧ (G.dartPair a).1 = (G.dartPair (e, true)).1) :
    ¬ (R.facePerm (e, true) = (e, true) ∧ R.facePerm (e, false) = (e, false)) := by
  rintro ⟨h1, h2⟩
  obtain ⟨a, hae, hat⟩ := hkeep
  have hr1 : R.rotation (e, false) = (e, true) := h1
  have hr2 : R.rotation (e, true) = (e, false) := h2
  rcases eq_of_sameCycle_pair R.rotation hr2 hr1 (rotation_sameCycle R hat.symm) with h | h <;>
    exact hae (by rw [h])

/-- **Deleting an edge between two faces merges them** (Section 48). -/
theorem edge_deletion_merges_faces : EdgeDeletionMergesFaces := by
  intro V E _ _ _ G R e hface
  have hdiff : ¬ R.facePerm.SameCycle (e, true) (e, false) := fun h =>
    hface ((faceOf_eq_iff R _ _).mpr h)
  have hcard := card_face_deleteRotation R e hdiff
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨a, ha⟩
    rw [ite_eq_right (not_fixed_of_keep R e ⟨liftDart a, a.1.2, ha⟩)] at hcard
    exact hcard
  · intro hiso
    have hiso' : ∀ a : Dart E, a.1 ≠ e → (G.dartPair a).1 ≠ (G.dartPair (e, true)).1 :=
      fun a ha => hiso (⟨a.1, ha⟩, a.2)
    have hfix : R.facePerm (e, true) = (e, true) ∧ R.facePerm (e, false) = (e, false) :=
      facePerm_fixed_of_isolated R (c := (e, true)) rfl hdiff hiso'
    rw [ite_eq_left hfix] at hcard
    omega
  · exact deleteEdge_componentSetoid R e hdiff
  · intro a b
    simp only [faceOf_eq_iff]
    rw [deleteFacePerm_sameCycle_iff, mergedFacePerm_sameCycle_iff R e hdiff]
  · intro s hkeep
    obtain ⟨a, ha⟩ := hkeep
    obtain ⟨x, hx, hxt, hxf⟩ := exists_off_endpoint R (c := (e, s)) rfl (by cases s <;> simpa
      [reversePerm, Perm.sameCycle_comm] using hdiff) ⟨liftDart a, a.1.2, ha⟩
    refine ⟨(⟨x.1, hx⟩, x.2), hxt, ?_⟩
    simp only [faceOf_eq_iff]
    cases s
    · exact hxf.symm
    · exact hxf

/-- **The dual is connected**: in a connected multigraph, a face that is not the only face has a
dart whose reverse lies on another face. -/
theorem exists_dart_leaving_face [Fintype V] (R : RotationRows G)
    (hconn : ∀ u v, G.componentSetoid Finset.univ u v)
    (r b : Dart E) (hb : R.faceOf b ≠ R.faceOf r) :
    ∃ a, R.faceOf a = R.faceOf r ∧ R.faceOf (reversePerm E a) ≠ R.faceOf r := by
  by_contra hcon
  push Not at hcon
  let S : Dart E → Prop := fun a => R.faceOf a = R.faceOf r
  have hrot : ∀ a, S a → S (R.rotation a) := by
    intro a ha
    have : R.facePerm (reversePerm E a) = R.rotation a := by
      rw [facePerm_apply]; congr 1; obtain ⟨f, s⟩ := a; simp [reversePerm]
    change R.faceOf (R.rotation a) = _
    rw [← this, RotationRows.faceOf_facePerm]
    exact hcon a ha
  have hcyc : ∀ a c, S a → R.rotation.SameCycle a c → S c := by
    intro a c ha h
    obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
    clear h
    induction n with
    | zero => exact ha
    | succ n ih => rw [pow_succ', Perm.mul_apply]; exact hrot _ ih
  let T : V → Prop := fun v => ∃ a, S a ∧ (G.dartPair a).1 = v
  have hstep : ∀ x y, G.componentSetoid Finset.univ x y → (T x ↔ T y) := by
    intro x y h
    induction h with
    | rel x y h =>
      obtain ⟨f, -, rfl, rfl⟩ := h
      constructor
      · rintro ⟨a, ha, hat⟩
        have h1 : S (f, true) := hcyc a _ ha (rotation_sameCycle R hat)
        exact ⟨(f, false), hcon _ h1, rfl⟩
      · rintro ⟨a, ha, hat⟩
        have h1 : S (f, false) := hcyc a _ ha (rotation_sameCycle R hat)
        exact ⟨(f, true), hcon _ h1, rfl⟩
    | refl => exact Iff.rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  obtain ⟨a, ha, hat⟩ := (hstep _ _ (hconn (G.dartPair r).1 (G.dartPair b).1)).mp ⟨r, rfl, rfl⟩
  exact hb (hcyc a b ha (rotation_sameCycle R hat))

/-- **Deleting an edge between two faces keeps genus zero**, when the vertex of `(e, true)` keeps
a dart. -/
theorem deleteEdge_genusZero [Fintype V] (R : RotationRows G) (e : E)
    (hface : R.faceOf (e, true) ≠ R.faceOf (e, false))
    (hkeep : ∃ a : Dart {f : E // f ≠ e}, (G.dartPair (liftDart a)).1 = (G.dartPair (e, true)).1)
    (heuler : Fintype.card V + Fintype.card R.Face = Fintype.card E + 2) :
    Fintype.card V + Fintype.card (deleteRotation R e).Face = Fintype.card
        {f : E // f ≠ e} + 2 := by
  have hdiff : ¬ R.facePerm.SameCycle (e, true) (e, false) := fun h =>
    hface ((faceOf_eq_iff R _ _).mpr h)
  obtain ⟨a, ha⟩ := hkeep
  have h := card_face_deleteRotation R e hdiff
  rw [ite_eq_right (not_fixed_of_keep R e ⟨liftDart a, a.1.2, ha⟩)] at h
  have hE : Fintype.card {f : E // f ≠ e} + 1 = Fintype.card E := by
    simp only [ne_eq, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    have : 0 < Fintype.card E := Fintype.card_pos_iff.mpr ⟨e⟩
    omega
  omega

/-- **Every corner lies on the only face.** In a map with a single face, every vertex with a dart
has a dart on the face of any given dart `r`. -/
theorem corner_on_single_face (R : RotationRows G) (hone : Fintype.card R.Face = 1) (r : Dart E)
    {v : V} (hv : ∃ a : Dart E, (G.dartPair a).1 = v) :
    ∃ a : Dart E, (G.dartPair a).1 = v ∧ R.faceOf a = R.faceOf r := by
  obtain ⟨a, ha⟩ := hv
  exact ⟨a, ha, Fintype.card_le_one_iff.mp hone.le _ _⟩

/-- **One face makes a tree** (Section 48). -/
theorem one_face_tree : OneFaceTree := by
  intro V E _ _ _ G R _ _ heuler hone
  omega

end SymPlGH.Paper.Witnesses
