module

public import SymPlGH.Geometry.PlaneRowsEdge

/-!
# Inserting one edge into plane rotation rows

Let `R` be plane rows of a connected multigraph `G` and `a ≠ b` two darts
on one face of `R`. Inserting a new edge whose two darts sit just before
`a` and just before `b` in the rows of their vertices (`insertRows`) gives
plane rows of `G.withEdge (host a) (host b)` (`insertRows_plane`). This is
the chord move of Lemma 29.4; it is the inverse of
`EdgeDeletion.deleteRows`, and the proof runs the count balance of the
deletion backwards.
-/

@[expose] public section

noncomputable section
set_option linter.unusedSectionVars false

namespace SymPlGH.EdgeInsertion

open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.PlanarityLRRealization PlanarHom.FinitePermutationCycles
open SymPlGH.Source SymPlGH.Bridge.RotationContour SymPlGH.EdgeDeletion

/-! ### Same cycles back through `removeNone` -/

/-- Removing `none` keeps one step of the cycle. -/
theorem sameCycle_removeNone_step {A : Type} (P : Equiv.Perm (Option A)) (a : A) :
    P.SameCycle (some a) (some (Equiv.removeNone P a)) := by
  cases h1 : P (some a) with
  | some c =>
    have : Equiv.removeNone P a = c :=
      Option.some_injective _ ((Equiv.removeNone_some P ⟨c, h1⟩).trans h1)
    rw [this, ← h1]
    exact (Equiv.Perm.SameCycle.refl _ _).apply_right
  | none =>
    have e : some (Equiv.removeNone P a) = P none := Equiv.removeNone_none P h1
    rw [e, ← h1]
    exact ((Equiv.Perm.SameCycle.refl _ _).apply_right).apply_right

/-- Cycle relations after removing `none` lift back. -/
theorem sameCycle_of_removeNone {A : Type} [Finite A] (P : Equiv.Perm (Option A)) {a b : A}
    (h : Equiv.Perm.SameCycle (Equiv.removeNone P) a b) : P.SameCycle (some a) (some b) := by
  obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction k generalizing a with
  | zero => simp only [pow_zero, Equiv.Perm.coe_one, id_eq]; exact Equiv.Perm.SameCycle.refl _ _
  | succ k ih =>
    rw [pow_succ, Equiv.Perm.mul_apply]
    exact (sameCycle_removeNone_step P a).trans ih

/-! ### The inserted rows -/

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] {G : MultiGraph V E}

/-- The new forward dart (at the host of `a`). -/
abbrev newX : Dart (E ⊕ Unit) := (.inr (), true)
/-- The new backward dart (at the host of `b`). -/
abbrev newY : Dart (E ⊕ Unit) := (.inr (), false)

/-- An old dart in the extended graph. -/
def lift (d : Dart E) : Dart (E ⊕ Unit) := (.inl d.1, d.2)

/-- Lifting old darts into the extended edge type is injective. -/
theorem lift_injective : Function.Injective (lift (E := E)) := by
  rintro ⟨e, b⟩ ⟨e', b'⟩ h
  simp only [lift, Prod.mk.injEq, Sum.inl.injEq] at h
  rw [h.1, h.2]

/-- The piece of the new row contributed by one old dart. -/
def piece (a b d : Dart E) : List (Dart (E ⊕ Unit)) :=
  (if d = a then [newX] else []) ++ (if d = b then [newY] else []) ++ [lift d]

/-- A dart lies in the inserted piece exactly when it is a new dart at the matching insertion point
    or the lift of the old dart. -/
theorem mem_piece {a b d : Dart E} {z : Dart (E ⊕ Unit)} :
    z ∈ piece a b d ↔ (z = newX ∧ d = a) ∨ (z = newY ∧ d = b) ∨ z = lift d := by
  unfold piece
  by_cases ha : d = a <;> by_cases hb : d = b <;> simp [ha, hb, eq_comm, and_comm]

variable (R : RotationRows G) (a b : Dart E)

/-- The rows with the new edge inserted before `a` and before `b`. -/
def insertRows (hab : a ≠ b) : RotationRows (G.withEdge (G.dartPair a).1 (G.dartPair b).1) where
  row w := (R.row w).flatMap (piece a b)
  nodup w := by
    rw [List.nodup_flatMap]
    refine ⟨fun d _ => ?_, ?_⟩
    · unfold piece
      by_cases ha : d = a <;> by_cases hb : d = b
      · exact absurd (ha.symm.trans hb) hab
      all_goals simp [ha, hb, lift, hab, Ne.symm hab]
    · refine (R.nodup w).imp fun {d d'} hne => ?_
      rw [Function.onFun, List.disjoint_left]
      intro z hz hz'
      rw [mem_piece] at hz hz'
      rcases hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | rfl <;> rcases hz' with ⟨h, rfl⟩ | ⟨h, rfl⟩ | h <;>
        simp_all [lift]
      exact hne (Prod.ext h.1 h.2)
  mem w z := by
    rw [List.mem_flatMap]
    constructor
    · rintro ⟨d, hd, hz⟩
      have hw := (R.mem w d).mp hd
      rw [mem_piece] at hz
      rcases hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | rfl
      · exact hw
      · exact hw
      · obtain ⟨e, s⟩ := d; cases s <;> exact hw
    · intro hz
      rcases z with ⟨e | u, s⟩
      · refine ⟨(e, s), (R.mem w _).mpr ?_, mem_piece.mpr (Or.inr (Or.inr rfl))⟩
        cases s <;> exact hz
      · cases s
        · exact ⟨b, (R.mem w _).mpr hz, mem_piece.mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
        · exact ⟨a, (R.mem w _).mpr hz, mem_piece.mpr (Or.inl ⟨rfl, rfl⟩)⟩

/-- Filtering the inserted pieces recovers the list. -/
theorem filter_piece (L : List (Dart E)) :
    (((L.flatMap (piece a b)).map dartOpt).filterMap id).filterMap id = L := by
  induction L with
  | nil => rfl
  | cons d L ih =>
    simp only [List.flatMap_cons, List.map_append, List.filterMap_append, ih]
    unfold piece
    by_cases ha : d = a <;> by_cases hb : d = b <;> simp [ha, hb, lift, dartOpt]

/-- Deleting the inserted rows recovers the rows. -/
theorem deleteRows_insertRows (hab : a ≠ b) :
    (deleteRows G (G.dartPair a).1 (G.dartPair b).1 (insertRows R a b hab)).row = R.row := by
  funext w
  exact filter_piece a b (R.row w)

/-- Deleting the inserted rows recovers the rotation. -/
theorem deleteRows_insertRows_rotation (hab : a ≠ b) :
    (deleteRows G (G.dartPair a).1 (G.dartPair b).1 (insertRows R a b hab)).rotation = R.rotation := by
  apply Equiv.ext
  intro d
  change ((deleteRows G _ _ (insertRows R a b hab)).row (G.dartPair d).1).formPerm d =
    (R.row (G.dartPair d).1).formPerm d
  rw [deleteRows_insertRows]

/-- The cyclic permutation of a list sends an entry to the next. -/
theorem formPerm_consecutive {α : Type} [DecidableEq α] {l₁ l₂ : List α} {p q : α}
    (hn : (l₁ ++ p :: q :: l₂).Nodup) : (l₁ ++ p :: q :: l₂).formPerm p = q := by
  have h1 : l₁.length + 1 < (l₁ ++ p :: q :: l₂).length := by simp
  have := List.formPerm_apply_lt_getElem _ hn l₁.length h1
  simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_cons_zero] at this
  rw [this, List.getElem_append_right (Nat.le_succ _)]
  simp

/-- After inserting rows at `a ≠ b`, the rotation sends the first new dart to the lift of `a`. -/
theorem insertRows_rotation_x (hab : a ≠ b) : (insertRows R a b hab).rotation newX = lift a := by
  have ha : a ∈ R.row (G.dartPair a).1 := (R.mem _ _).mpr rfl
  obtain ⟨pre, post, hsplit⟩ := List.append_of_mem ha
  change ((R.row (G.dartPair a).1).flatMap (piece a b)).formPerm newX = lift a
  have hrow : (R.row (G.dartPair a).1).flatMap (piece a b) =
      (pre.flatMap (piece a b) ++ (if a = b then [newY] else [])) ++ newX :: lift a :: post.flatMap (piece a b) := by
    rw [hsplit, List.flatMap_append, List.flatMap_cons]
    simp [piece, hab]
  rw [hrow]
  apply formPerm_consecutive
  rw [← hrow]
  exact (insertRows R a b hab).nodup _

/-- After inserting rows at `a ≠ b`, the rotation sends the second new dart to the lift of `b`. -/
theorem insertRows_rotation_y (hab : a ≠ b) : (insertRows R a b hab).rotation newY = lift b := by
  have hb : b ∈ R.row (G.dartPair b).1 := (R.mem _ _).mpr rfl
  obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hb
  change ((R.row (G.dartPair b).1).flatMap (piece a b)).formPerm newY = lift b
  have hrow : (R.row (G.dartPair b).1).flatMap (piece a b) =
      pre.flatMap (piece a b) ++ newY :: lift b :: post.flatMap (piece a b) := by
    rw [hsplit, List.flatMap_append, List.flatMap_cons]
    simp [piece, Ne.symm hab]
  rw [hrow]
  apply formPerm_consecutive
  rw [← hrow]
  exact (insertRows R a b hab).nodup _

/-- Transporting the swapped input along `dartOpt` gives the transported rotation times the doubly
    lifted reversal. -/
theorem permCongr_swapInput (R' : RotationRows (G.withEdge (G.dartPair a).1 (G.dartPair b).1)) :
    dartOpt.permCongr (swapInput (R'.rotation * reversePerm (E ⊕ Unit)) newX newY) =
      dartOpt.permCongr R'.rotation * (reversePerm E).optionCongr.optionCongr := by
  apply Equiv.ext
  intro z
  rcases z with _ | _ | ⟨e, c⟩
  · simp [swapInput, dartOpt, reversePerm, Equiv.Perm.mul_apply]
  · simp [swapInput, dartOpt, reversePerm, Equiv.Perm.mul_apply]
  · cases c <;> simp [swapInput, dartOpt, reversePerm, Equiv.Perm.mul_apply,
      Equiv.swap_apply_of_ne_of_ne]

/-- **The chord move keeps the rows plane** (the second move of Section 51): a new edge
between the corners before `a` and before `b`, two darts on one face. -/
theorem insertRows_plane (hab : a ≠ b) (plane : (rotationSystem R).planarEulerMeasure = 0)
    (connected : ∀ u v, G.componentSetoid Finset.univ u v) (face : R.facePerm.SameCycle a b) :
    (rotationSystem (insertRows R a b hab)).planarEulerMeasure = 0 := by
  have _ : Nonempty E := ⟨a.1⟩
  have connH := withEdge_connected G (G.dartPair a).1 (G.dartPair b).1 connected
  have counts := deleteRows_counts G (G.dartPair a).1 (G.dartPair b).1 (insertRows R a b hab)
  rw [deleteRows_insertRows_rotation] at counts
  have cG : count R.rotation = Fintype.card V :=
    Fisher.rotation_count_of_incident R (Fisher.incident_of_connected connected)
  have cH : count (insertRows R a b hab).rotation = Fintype.card V :=
    Fisher.rotation_count_of_incident _ (Fisher.incident_of_connected connH)
  have mH := measure_eq (insertRows R a b hab) newX connH
  have mG := measure_eq R a connected
  rw [plane] at mG
  simp only [Fintype.card_sum, Fintype.card_unit] at mH
  -- the two new darts lie on different faces
  have hs := permCongr_swapInput a b (insertRows R a b hab)
  have rotEq := deleteRows_rotation G (G.dartPair a).1 (G.dartPair b).1 (insertRows R a b hab)
  rw [deleteRows_insertRows_rotation] at rotEq
  have face' : Equiv.Perm.SameCycle (Equiv.removeNone (Equiv.removeNone
      (dartOpt.permCongr (insertRows R a b hab).rotation * (reversePerm E).optionCongr.optionCongr))) a b := by
    rw [removeNone_mul_fixed, removeNone_mul_fixed, ← rotEq]
    exact face
  have t1 := sameCycle_of_removeNone _ (sameCycle_of_removeNone _ face')
  rw [← hs] at t1
  have t2 := (sameCycle_iff_of_step (swapInput ((insertRows R a b hab).rotation *
      reversePerm (E ⊕ Unit)) newX newY) _ dartOpt
      (fun z => by simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply]) (lift a) (lift b)).mpr t1
  have ψx : swapInput ((insertRows R a b hab).rotation * reversePerm (E ⊕ Unit)) newX newY newX =
      lift a := by
    simp only [swapInput_a, Equiv.Perm.mul_apply]
    exact insertRows_rotation_x R a b hab
  have ψy : swapInput ((insertRows R a b hab).rotation * reversePerm (E ⊕ Unit)) newX newY newY =
      lift b := by
    simp only [swapInput_b, Equiv.Perm.mul_apply]
    exact insertRows_rotation_y R a b hab
  rw [← ψx, ← ψy] at t2
  have same := Equiv.Perm.sameCycle_apply_left.mp (Equiv.Perm.sameCycle_apply_right.mp t2)
  have sep := not_sameCycle_swap_of_same _ newX newY (by simp) same
  rw [swapInput_twice] at sep
  have hsep := count_swap_of_separate _ newX newY sep
  simp only [newX, newY] at hsep
  push_cast at mH mG counts cG cH hsep
  omega

end SymPlGH.EdgeInsertion
