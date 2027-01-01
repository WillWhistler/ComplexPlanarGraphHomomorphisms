module

public import SymPlGH.Paper.Witnesses.MapSurgery
public import SymPlGH.Paper.Witnesses.FaceSurgeryEuler

/-!
# Deleting an apex from a genus-zero rotation system

Let `G'` be a connected multigraph on `N + 1` vertices whose last vertex, the apex, meets only the
last `k` edges, the spokes, each with one end at the apex, and whose first `m` edges form a
multigraph `G` on the other vertices. Deleting the apex from a genus-zero rotation system of `G'`
(keeping the cyclic order of the other darts at every vertex) gives a genus-zero rotation system
of `G` when `G` is connected, and all vertices joined to the apex have a corner on one face of it,
the face where the apex was (Section 48: vertices on one face are those that can be joined
to one new vertex).

The proof counts faces. Every face of `G'` without a spoke is a face of `G`. A face of `G'` with a
spoke passes through a dart leaving the apex, so there are at most `k` of them. The darts of `G`
on the faces with a spoke give at least one more face of `G`, and Euler's formula for `G'` and the
genus bound for `G` leave room for no other.
-/

@[expose] public section

namespace SymPlGH.Paper.Witnesses

open Equiv PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.PlanarityLRRealization
open PlanarHom.FinitePermutationCycles

namespace Apex

variable {N m k : ℕ} {G' : PlanarHom.MultiGraph (Fin (N + 1)) (Fin (m + k))}
  {G : PlanarHom.MultiGraph (Fin N) (Fin m)}

/-- A dart of `G` as a dart of `G'`. -/
def lift (x : Dart (Fin m)) : Dart (Fin (m + k)) := (Fin.castAdd k x.1, x.2)

theorem lift_injective : Function.Injective (lift (m := m) (k := k)) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  simp only [lift, Prod.mk.injEq] at h
  exact Prod.ext (Fin.castAdd_injective _ _ h.1) h.2

/-- The darts of the first `m` edges. -/
def Kept (a : Dart (Fin (m + k))) : Prop := a.1.val < m

instance : DecidablePred (Kept (m := m) (k := k)) := fun a => inferInstanceAs
    (Decidable (a.1.val < m))

theorem kept_lift (x : Dart (Fin m)) : Kept (lift (k := k) x) := x.1.isLt

/-- A kept dart, read as a dart of `G`. -/
def lower (a : Dart (Fin (m + k))) (h : Kept a) : Dart (Fin m) := (⟨a.1.val, h⟩, a.2)

theorem lift_lower (a : Dart (Fin (m + k))) (h : Kept a) : lift (lower a h) = a := by
  rcases a with ⟨e, b⟩
  rfl

theorem lower_lift (x : Dart (Fin m)) : lower (lift (k := k) x) (kept_lift x) = x := by
  rcases x with ⟨e, b⟩
  rfl

theorem reverse_lift (x : Dart (Fin m)) :
    reversePerm (Fin (m + k)) (lift x) = lift (reversePerm (Fin m) x) := rfl

theorem kept_reverse {a : Dart (Fin (m + k))} : Kept (reversePerm _ a) ↔ Kept a := Iff.rfl

/-- The dart of `G` in a row of `G'`, if any. -/
def keepDart (a : Dart (Fin (m + k))) : Option (Dart (Fin m)) :=
  if h : Kept a then some (lower a h) else none

theorem keepDart_eq_some {a : Dart (Fin (m + k))} {x : Dart (Fin m)} :
    keepDart a = some x ↔ a = lift x := by
  unfold keepDart
  split_ifs with h
  · constructor
    · intro e
      cases e
      exact (lift_lower a h).symm
    · rintro rfl
      exact congrArg some (lower_lift x)
  · simp only [false_iff]
    rintro rfl
    exact h (kept_lift x)

variable (hsrc : ∀ e, G'.src (Fin.castAdd k e) = (G.src e).castSucc)
  (hdst : ∀ e, G'.dst (Fin.castAdd k e) = (G.dst e).castSucc)

include hsrc hdst in
theorem dartPair_lift (x : Dart (Fin m)) :
    G'.dartPair (lift x) = ((G.dartPair x).1.castSucc, (G.dartPair x).2.castSucc) := by
  rcases x with ⟨e, b⟩
  cases b <;> simp [dartPair, lift, hsrc, hdst]

variable (R' : RotationRows G')

/-- The rows of `G`: the rows of `G'` without the spokes. -/
def row (v : Fin N) : List (Dart (Fin m)) := (R'.row v.castSucc).filterMap keepDart

theorem row_map (v : Fin N) :
    (row R' v).map lift = (R'.row v.castSucc).filter (fun a => decide (Kept a)) := by
  unfold row
  induction R'.row v.castSucc with
  | nil => rfl
  | cons a t ih =>
    by_cases h : Kept a
    · have e : keepDart a = some (lower a h) := by simp [keepDart, h]
      rw [List.filterMap_cons, e, List.filter_cons_of_pos (by simpa using h), List.map_cons, ih,
        lift_lower]
    · have e : keepDart a = none := by simp [keepDart, h]
      rw [List.filterMap_cons, e, List.filter_cons_of_neg (by simpa using h), ih]

theorem row_nodup (v : Fin N) : (row R' v).Nodup := by
  have h : ((row R' v).map (lift (k := k))).Nodup := by
    rw [row_map]
    exact (R'.nodup _).filter _
  exact List.Nodup.of_map (lift (k := k)) h

include hsrc hdst in
theorem mem_row (v : Fin N) (x : Dart (Fin m)) : x ∈ row R' v ↔ (G.dartPair x).1 = v := by
  unfold row
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨a, ha, hx⟩
    rw [keepDart_eq_some] at hx
    subst hx
    have := (R'.mem _ _).mp ha
    rw [dartPair_lift hsrc hdst] at this
    exact Fin.castSucc_injective _ this
  · intro h
    refine ⟨lift x, (R'.mem _ _).mpr ?_, keepDart_eq_some.mpr rfl⟩
    rw [dartPair_lift hsrc hdst, h]

/-- **The rotation system without the apex.** -/
def rows : RotationRows G := ⟨row R', row_nodup R', mem_row hsrc hdst R'⟩

include hsrc hdst in
/-- The rotation without the apex agrees with the old rotation where the old successor is kept. -/
theorem rows_rotation_of {x y : Dart (Fin m)} (h : R'.rotation (lift x) = lift y) :
    (rows hsrc hdst R').rotation x = y := by
  apply lift_injective
  set v := (G.dartPair x).1
  have hv : (G'.dartPair (lift x)).1 = v.castSucc := by rw [dartPair_lift hsrc hdst]
  have hxmem : x ∈ row R' v := (mem_row hsrc hdst R' v x).mpr rfl
  change lift ((row R' v).formPerm x) = lift y
  rw [← formPerm_map_apply lift lift_injective, row_map]
  have := formPerm_filter_apply (fun a => Kept a) (R'.row v.castSucc) (R'.nodup _)
    ⟨lift x, kept_lift x⟩
  rw [this, firstReturn_apply_of]
  · have hr := R'.rotation_apply (lift x)
    rw [hv] at hr
    rw [← hr, h]
  · have hr := R'.rotation_apply (lift x)
    rw [hv] at hr
    change Kept ((R'.row v.castSucc).formPerm (lift x))
    rw [← hr, h]
    exact kept_lift y

include hsrc hdst in
theorem rows_facePerm_of {x y : Dart (Fin m)} (h : R'.facePerm (lift x) = lift y) :
    (rows hsrc hdst R').facePerm x = y :=
  rows_rotation_of hsrc hdst R' (x := reversePerm _ x) h

/-! ### Faces without spokes -/

/-- A dart of `G'` whose face has no spoke. -/
def Clean (a : Dart (Fin (m + k))) : Prop := ∀ b, R'.facePerm.SameCycle a b → Kept b

theorem clean_kept {a : Dart (Fin (m + k))} (h : Clean R' a) : Kept a := h a
    (Perm.SameCycle.refl _ _)

theorem clean_facePerm {a : Dart (Fin (m + k))} (h : Clean R' a) : Clean R' (R'.facePerm a) :=
  fun b hb => h b ((Perm.SameCycle.refl _ _).apply_right.trans hb)

theorem clean_of_sameCycle {a b : Dart (Fin (m + k))} (h : Clean R' a)
    (hab : R'.facePerm.SameCycle a b) :
    Clean R' b := fun c hc => h c (hab.trans hc)

include hsrc hdst in
/-- Along a face without spokes the two face permutations agree. -/
theorem lift_facePerm_of_clean {x : Dart (Fin m)} (h : Clean R' (lift x)) :
    lift ((rows hsrc hdst R').facePerm x) = R'.facePerm (lift x) := by
  have hk := clean_kept R' (clean_facePerm R' h)
  rw [rows_facePerm_of hsrc hdst R' (y := lower _ hk) (lift_lower _ hk).symm, lift_lower]

include hsrc hdst in
theorem lift_pow_facePerm_of_clean {x : Dart (Fin m)} (h : Clean R' (lift x)) (n : ℕ) :
    lift (((rows hsrc hdst R').facePerm ^ n) x) = (R'.facePerm ^ n) (lift x) ∧
      Clean R' (lift (((rows hsrc hdst R').facePerm ^ n) x)) := by
  induction n with
  | zero => exact ⟨rfl, h⟩
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply, pow_succ', Perm.mul_apply,
        lift_facePerm_of_clean hsrc hdst R' ih.2,
      ih.1]
    exact ⟨rfl, ih.1 ▸ clean_facePerm R' (ih.1 ▸ ih.2)⟩

include hsrc hdst in
theorem sameCycle_lift_of_clean {x y : Dart (Fin m)} (h : Clean R' (lift x))
    (hxy : (rows hsrc hdst R').facePerm.SameCycle x y) : R'.facePerm.SameCycle (lift x)
        (lift y) := by
  obtain ⟨n, hn⟩ := (Perm.SameCycle.exists_nat_pow_eq hxy)
  refine ⟨n, ?_⟩
  rw [zpow_natCast, ← (lift_pow_facePerm_of_clean hsrc hdst R' h n).1, hn]

include hsrc hdst in
theorem clean_of_rows_sameCycle {x y : Dart (Fin m)} (h : Clean R' (lift x))
    (hxy : (rows hsrc hdst R').facePerm.SameCycle x y) : Clean R' (lift y) :=
  clean_of_sameCycle R' h (sameCycle_lift_of_clean hsrc hdst R' h hxy)

/-! ### Counting the faces -/

variable (spoke : ∀ j : Fin k, G'.dst (Fin.natAdd m j) = Fin.last N ∧ G'.src (Fin.natAdd m j) ≠
    Fin.last N)

theorem eq_natAdd_of_not_kept {a : Dart (Fin (m + k))} (h : ¬ Kept a) :
    ∃ j : Fin k, a.1 = Fin.natAdd m j := by
  refine ⟨⟨a.1.val - m, by have := a.1.isLt; unfold Kept at h; omega⟩, ?_⟩
  apply Fin.ext
  simp only [Fin.natAdd]
  unfold Kept at h
  omega

/-- The dart of a spoke leaving the apex. -/
def apexDart (j : Fin k) : Dart (Fin (m + k)) := (Fin.natAdd m j, false)

include spoke in
theorem apexDart_tail (j : Fin k) : (G'.dartPair (apexDart j)).1 = Fin.last N := by
  simp [apexDart, dartPair, (spoke j).1]

include spoke in
theorem apexDart_unique {a : Dart (Fin (m + k))} {j : Fin k} (h1 : a.1 = Fin.natAdd m j)
    (h2 : (G'.dartPair a).1 = Fin.last N) : a = apexDart j := by
  rcases a with ⟨e, b⟩
  simp only at h1
  subst h1
  cases b
  · rfl
  · simp [dartPair] at h2
    exact ((spoke j).2 h2).elim

include hsrc hdst spoke in
/-- Every dart leaving the apex is the apex dart of its spoke. -/
theorem eq_apexDart_of_tail {b : Dart (Fin (m + k))} (h : (G'.dartPair b).1 = Fin.last N) :
    ∃ j, b = apexDart j := by
  by_cases hb : Kept b
  · exfalso
    have e := dartPair_lift hsrc hdst (lower b hb)
    rw [lift_lower] at e
    rw [e] at h
    exact Fin.castSucc_ne_last _ h
  · obtain ⟨j, hj⟩ := eq_natAdd_of_not_kept hb
    exact ⟨j, apexDart_unique spoke hj h⟩

include hsrc hdst spoke in
/-- A face with a spoke passes through a dart leaving the apex. -/
theorem exists_apexDart {a : Dart (Fin (m + k))} (h : ¬ Kept a) :
    ∃ j, R'.facePerm.SameCycle a (apexDart j) := by
  obtain ⟨j, hj⟩ := eq_natAdd_of_not_kept h
  by_cases ht : (G'.dartPair a).1 = Fin.last N
  · exact ⟨j, by rw [apexDart_unique spoke hj ht]⟩
  · have hhead : (G'.dartPair a).2 = Fin.last N := by
      rcases a with ⟨e, b⟩
      simp only at hj
      subst hj
      cases b <;> simp_all [dartPair, (spoke j).1]
    have hface : (G'.dartPair (R'.facePerm a)).1 = Fin.last N := by
      rw [tail_facePerm, hhead]
    obtain ⟨j', hj'⟩ := eq_apexDart_of_tail hsrc hdst spoke hface
    exact ⟨j', hj' ▸ (Perm.SameCycle.refl _ _).apply_right⟩

open scoped Classical

/-- A face of `G'` without a spoke. -/
def CleanFace (c : R'.Face) : Prop := ∀ a, R'.faceOf a = c → Kept a

theorem clean_iff (a : Dart (Fin (m + k))) : Clean R' a ↔ CleanFace R' (R'.faceOf a) := by
  constructor
  · intro h b hb
    exact h b (Quotient.exact hb).symm
  · intro h b hb
    exact h b (Quotient.sound hb).symm

include hsrc hdst spoke in
/-- **At most `k` faces of `G'` have a spoke.** -/
theorem card_spokeFaces_le : Fintype.card {c : R'.Face // ¬ CleanFace R' c} ≤ k := by
  classical
  have hex : ∀ c : {c : R'.Face // ¬ CleanFace R' c}, ∃ j, R'.faceOf (apexDart j) = c.1 := by
    rintro ⟨c, hc⟩
    unfold CleanFace at hc
    push Not at hc
    obtain ⟨a, rfl, ha⟩ := hc
    obtain ⟨j, hj⟩ := exists_apexDart hsrc hdst R' spoke ha
    exact ⟨j, (Quotient.sound hj).symm⟩
  choose f hf using hex
  have inj : Function.Injective f := by
    intro c c' h
    apply Subtype.ext
    rw [← hf c, ← hf c', h]
  simpa using Fintype.card_le_of_injective f inj

theorem faceOf_lower_out {c : R'.Face} (hc : CleanFace R' c) :
    R'.faceOf (lift (lower c.out (hc _ (Quotient.out_eq c)))) = c := by
  rw [lift_lower]
  exact Quotient.out_eq c

include hsrc hdst in
/-- Faces of `G` coming from clean faces of `G'`, and the faces of two more darts. -/
theorem card_clean_add_le {s : ℕ} (x : Fin s → Dart (Fin m)) (hx : ∀ i, ¬ Clean R' (lift (x i)))
    (hdis : Function.Injective fun i => (rows hsrc hdst R').faceOf (x i)) :
    Fintype.card {c : R'.Face // CleanFace R' c} + s ≤ Fintype.card (rows hsrc hdst R').Face := by
  classical
  let f : {c : R'.Face // CleanFace R' c} ⊕ Fin s → (rows hsrc hdst R').Face :=
    Sum.elim (fun c => (rows hsrc hdst R').faceOf (lower c.1.out (c.2 _ (Quotient.out_eq c.1))))
      (fun i => (rows hsrc hdst R').faceOf (x i))
  have hclean : ∀ c : {c : R'.Face // CleanFace R' c},
      Clean R' (lift (lower c.1.out (c.2 _ (Quotient.out_eq c.1)))) := fun c =>
    (clean_iff R' _).mpr ((faceOf_lower_out R' c.2).symm ▸ c.2)
  have inj : Function.Injective f := by
    rintro (c | i) (c' | i') h
    · have h' := sameCycle_lift_of_clean hsrc hdst R' (hclean c) (Quotient.exact h)
      apply congrArg Sum.inl
      apply Subtype.ext
      rw [← faceOf_lower_out R' c.2, ← faceOf_lower_out R' c'.2]
      exact Quotient.sound h'
    · exact ((hx i') (clean_of_rows_sameCycle hsrc hdst R' (hclean c) (Quotient.exact h))).elim
    · exact ((hx i) (clean_of_rows_sameCycle hsrc hdst R' (hclean c') (Quotient.exact h.symm))).elim
    · exact congrArg Sum.inr (hdis h)
  have := Fintype.card_le_of_injective f inj
  simpa [Fintype.card_sum] using this

include hsrc hdst spoke in
/-- **Genus zero without the apex, and one face through every dart next to a spoke.** -/
theorem euler_and_central (connected : ∀ u v, G.componentSetoid Finset.univ u v)
    (euler' : (N + 1) + Fintype.card R'.Face = (m + k) + 2)
    (x₀ : Dart (Fin m)) (hx₀ : ¬ Clean R' (lift x₀)) :
    N + Fintype.card (rows hsrc hdst R').Face = m + 2 ∧
      ∀ x, ¬ Clean R' (lift x) → (rows hsrc hdst R').faceOf x = (rows hsrc hdst R').faceOf x₀ := by
  classical
  have upper0 := card_add_faceCount_le (rows hsrc hdst R') x₀ connected
  rw [Fintype.card_fin, Fintype.card_fin] at upper0
  have upper : N + Fintype.card (rows hsrc hdst R').Face ≤ m + 2 := by
    rw [← Nat.card_eq_fintype_card]
    exact upper0
  have total : Fintype.card {c : R'.Face // CleanFace R' c} +
      Fintype.card {c : R'.Face // ¬ CleanFace R' c} = Fintype.card R'.Face := by
    rw [Fintype.card_subtype_compl]
    have := Fintype.card_subtype_le (CleanFace R')
    omega
  have spokes := card_spokeFaces_le hsrc hdst R' spoke
  have one := card_clean_add_le hsrc hdst R' (s := 1) (fun _ => x₀) (fun _ => hx₀)
    (fun i j _ => Subsingleton.elim i j)
  refine ⟨by omega, fun x hx => ?_⟩
  by_contra hne
  have two := card_clean_add_le hsrc hdst R' (s := 2) ![x, x₀]
    (fun i => by fin_cases i; exacts [hx, hx₀]) (by
      intro i j h
      fin_cases i <;> fin_cases j
      · rfl
      · exact absurd h hne
      · exact absurd h.symm hne
      · rfl)
  omega

/-- A kept dart following a spoke in the rotation lies on a face with a spoke. -/
theorem not_clean_rotation {s : Dart (Fin (m + k))} (hs : ¬ Kept s) : ¬ Clean R'
    (R'.rotation s) := by
  intro hc
  have hface : R'.facePerm (reversePerm _ s) = R'.rotation s := by
    rw [RotationRows.facePerm, Equiv.trans_apply]
    rw [show reversePerm _ (reversePerm _ s) = s by rcases s with ⟨e, b⟩; simp [reversePerm]]
  have hrev : R'.facePerm.SameCycle (R'.rotation s) (reversePerm _ s) :=
    (hface ▸ (Perm.SameCycle.refl R'.facePerm (reversePerm _ s)).apply_right).symm
  exact hs (kept_reverse.mp (hc _ hrev))

include hsrc hdst in
/-- At a vertex with a spoke and an edge of `G`, some spoke is followed by a dart of `G`. -/
theorem exists_spoke_then_kept {p : Fin N} {j : Fin k}
    (hj : G'.src (Fin.natAdd m j) = p.castSucc) {y : Dart (Fin m)} (hy : (G.dartPair y).1 = p) :
    ∃ s, (G'.dartPair s).1 = p.castSucc ∧ ¬ Kept s ∧ Kept (R'.rotation s) := by
  classical
  let s : Dart (Fin (m + k)) := (Fin.natAdd m j, true)
  have hs : (G'.dartPair s).1 = p.castSucc := by simp [s, dartPair, hj]
  have hly : (G'.dartPair (lift y)).1 = p.castSucc := by rw [dartPair_lift hsrc hdst, hy]
  have hsk : ¬ Kept s := by simp [s, Kept]
  obtain ⟨n₀, hn₀⟩ := (rotation_sameCycle R' (hs.trans hly.symm)).exists_nat_pow_eq
  have hex : ∃ n, Kept ((R'.rotation ^ n) s) := ⟨n₀, hn₀ ▸ kept_lift y⟩
  have hn : Kept ((R'.rotation ^ Nat.find hex) s) := Nat.find_spec hex
  have hn0 : Nat.find hex ≠ 0 := by
    intro h
    rw [h] at hn
    exact hsk hn
  obtain ⟨n', hn'⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  have hs' : ¬ Kept ((R'.rotation ^ n') s) := Nat.find_min hex (by omega)
  have htail : ∀ t : ℕ, (G'.dartPair ((R'.rotation ^ t) s)).1 = p.castSucc := by
    intro t
    induction t with
    | zero => exact hs
    | succ t ih => rw [pow_succ', Perm.mul_apply, tail_rotation, ih]
  refine ⟨(R'.rotation ^ n') s, htail n', hs', ?_⟩
  rw [hn', pow_succ', Perm.mul_apply] at hn
  exact hn

include hsrc hdst in
/-- A vertex with a spoke and an edge of `G` has a dart of `G` next to a spoke. -/
theorem exists_dart_next_to_spoke {p : Fin N} {j : Fin k}
    (hj : G'.src (Fin.natAdd m j) = p.castSucc) {y : Dart (Fin m)} (hy : (G.dartPair y).1 = p) :
    ∃ x : Dart (Fin m), (G.dartPair x).1 = p ∧ ¬ Clean R' (lift x) := by
  obtain ⟨s, hs, hsk, hk⟩ := exists_spoke_then_kept hsrc hdst R' hj hy
  refine ⟨lower _ hk, ?_, ?_⟩
  · have e := congrArg Prod.fst (dartPair_lift hsrc hdst (lower _ hk))
    rw [lift_lower, tail_rotation, hs] at e
    exact (Fin.castSucc_injective _ e).symm
  · rw [lift_lower]
    exact not_clean_rotation R' hsk

end Apex

end SymPlGH.Paper.Witnesses
