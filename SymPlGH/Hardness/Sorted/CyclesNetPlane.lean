module

public import SymPlGH.Hardness.Sorted.CyclesLadderCycles
public import SymPlGH.Geometry.PlaneRowsInsert
public import SymPlGH.Source.Permutation.PermutationSelectedSubdivisionEuler

/-!
# Plane rotation rows of the networks of Cycles

`PlaneNet N` asks for rotation rows of the incidence multigraph of `N`
with Euler measure zero whose row at each constraint is its leg order.

* `oneNetRows`: the legs in order at the constraint and in reverse order
  at the variable; its faces are the `n` digons between consecutive legs
  (`planeNetOneNet`).
* `measure_eq_of_selected`: subdividing selected edges keeps the Euler
  measure (the selected subdivision, read through an
  isomorphism of permutation systems).
* `planeNetGlueNet`: the gluing network is the subdivision of every link
  of the one-constraint network.
* Ladders: the base is the one-constraint network (`planeNetBase`); the
  subdividing collar is the subdivision of the legs (`LNet.planeNetSub`);
  a rung between adjacent legs `i`, `i + 1` is an edge inserted between
  two corners of the face through the new legs `i` and `i + 1`
  (`LNet.planeNetRung`, by `insertRows_plane`); so every ladder of
  adjacent operations is plane (`planeNetLadderP`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Sorted.Cycles

open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.PlanarityLRRealization PlanarHom.FinitePermutationCycles
open SymPlGH.Source SymPlGH.Bridge.RotationContour SymPlGH.Source.Permutation
open scoped Classical

/-- The rotation along a list of distinct values. -/
theorem formPerm_ofFn_apply {α : Type} [DecidableEq α] {n : ℕ} (f : Fin n → α) (hf : Function.Injective f)
    (k : Fin n) : (List.ofFn f).formPerm (f k) = f (finRotate n k) := by
  have hnd : (List.ofFn f).Nodup := List.nodup_ofFn.mpr hf
  have hk : k.val < (List.ofFn f).length := by simp
  have h := List.formPerm_apply_getElem (List.ofFn f) hnd k.val hk
  simp only [List.getElem_ofFn, List.length_ofFn] at h
  rw [h]
  congr 1
  rcases n with _ | n
  · exact k.elim0
  · rw [finRotate_apply]
    ext
    simp [Fin.val_add, Nat.add_mod]

/-- A fixed-point-free involution has half as many orbits as points. -/
theorem two_mul_orbitCount_of_involutive' {B : Type} [Fintype B] [DecidableEq B]
    (p : Equiv.Perm B) (involutive : Function.Involutive p) (fixedFree : ∀ d, p d ≠ d) :
    2 * orbitCount p = Fintype.card B := by
  have support : p.supportFinset = Finset.univ := by
    ext d
    simp [fixedFree]
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have square : p ^ 2 = 1 := by
    rw [pow_two]
    exact Equiv.ext involutive
  have allTwo := Equiv.Perm.cycleType_of_pow_prime_eq_one square
  have card : p.cycleType.sum = Fintype.card B := by
    rw [Equiv.Perm.sum_cycleType, support, Finset.card_univ]
  have count : p.cycleType.sum = 2 * p.cycleType.card := by
    conv_lhs => rw [allTwo]
    simp [Nat.mul_comm]
  have fixed : IsEmpty {d : B // p d = d} := ⟨fun d => fixedFree d.val d.property⟩
  unfold orbitCount
  rw [Fintype.card_eq_zero, add_zero]
  exact count.symm.trans card

section OneNet

variable {n : ℕ}

/-- The rows of the one-constraint network: the legs in order at the
constraint, in reverse order at the variable. -/
def oneNetRows : RotationRows (oneNet n).graph where
  row := Sum.elim (fun _ => List.ofFn fun k => (k, true)) (fun _ => List.ofFn fun k => (Fin.rev k, false))
  nodup := by
    rintro (u | u)
    · exact List.nodup_ofFn.mpr fun a b h => by simpa using h
    · exact List.nodup_ofFn.mpr fun a b h => by simpa using h
  mem := by
    rintro (u | u) ⟨k, b⟩ <;> cases b <;>
      simp [Net.graph, oneNet, MultiGraph.dartPair, List.mem_ofFn]
    exact ⟨Fin.rev k, by simp⟩

/-- Rotation conjugated by reversal is the inverse rotation. -/
theorem finRotate_rev_finRotate_rev {n : ℕ} (k : Fin n) :
    finRotate n (Fin.rev (finRotate n (Fin.rev k))) = k := by
  rcases n with _ | m
  · exact k.elim0
  · apply Fin.ext
    have hk := k.2
    simp only [coe_finRotate, Fin.val_rev, Fin.ext_iff, Fin.val_last]
    split_ifs <;> omega

/-- The rotation of the one-constraint rows sends the source dart of leg `k` to the source dart of
    the next leg. -/
theorem oneNetRows_rotation_true (k : Fin n) :
    (oneNetRows (n := n)).rotation (k, true) = (finRotate n k, true) := by
  rw [RotationRows.rotation_apply]
  exact formPerm_ofFn_apply (fun k : Fin n => ((k, true) : Dart (Fin n))) (fun a b h => by simpa using h) k

/-- The rotation of the one-constraint rows sends the target dart of leg `k` to the target dart of
    leg `rev (rot (rev k))`, the previous leg. -/
theorem oneNetRows_rotation_false (k : Fin n) :
    (oneNetRows (n := n)).rotation (k, false) = (Fin.rev (finRotate n (Fin.rev k)), false) := by
  rw [RotationRows.rotation_apply]
  have := formPerm_ofFn_apply (fun j : Fin n => ((Fin.rev j, false) : Dart (Fin n)))
    (fun a b h => by simpa using h) (Fin.rev k)
  simp only [Fin.rev_rev] at this
  exact this

/-- The face permutation of the one-constraint rows is an involution. -/
theorem oneNetRows_face_involutive :
    Function.Involutive ((oneNetRows (n := n)).rotation * reversePerm (Fin n)) := by
  rintro ⟨k, b⟩
  cases b
  · have h1 : ((oneNetRows (n := n)).rotation * reversePerm (Fin n)) (k, false) =
        (finRotate n k, true) := oneNetRows_rotation_true k
    rw [h1]
    show (oneNetRows (n := n)).rotation (finRotate n k, false) = (k, false)
    rw [oneNetRows_rotation_false]
    congr 1
    exact (finRotate n).injective (finRotate_rev_finRotate_rev (finRotate n k))
  · have h1 : ((oneNetRows (n := n)).rotation * reversePerm (Fin n)) (k, true) =
        (Fin.rev (finRotate n (Fin.rev k)), false) := oneNetRows_rotation_false k
    rw [h1]
    show (oneNetRows (n := n)).rotation (Fin.rev (finRotate n (Fin.rev k)), true) = (k, true)
    rw [oneNetRows_rotation_true, finRotate_rev_finRotate_rev]

/-- The face permutation of the one-constraint rows has no fixed points. -/
theorem oneNetRows_face_ne (d : Dart (Fin n)) :
    ((oneNetRows (n := n)).rotation * reversePerm (Fin n)) d ≠ d := by
  rcases d with ⟨k, b⟩
  cases b
  · intro h
    have := congrArg Prod.snd (show ((oneNetRows (n := n)).rotation * reversePerm (Fin n)) (k, false) =
      (finRotate n k, true) from oneNetRows_rotation_true k)
    rw [h] at this
    simp at this
  · intro h
    have := congrArg Prod.snd (show ((oneNetRows (n := n)).rotation * reversePerm (Fin n)) (k, true) =
      (Fin.rev (finRotate n (Fin.rev k)), false) from oneNetRows_rotation_false k)
    rw [h] at this
    simp at this

/-- The one-constraint network with at least one leg is connected. -/
theorem oneNet_connected (hn : 1 ≤ n) : ∀ u v, (oneNet n).graph.componentSetoid Finset.univ u v := by
  have h : (oneNet n).graph.componentSetoid Finset.univ (.inl ()) (.inr ()) :=
    Relation.EqvGen.rel _ _ ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl, rfl⟩
  rintro (u | u) (v | v)
  · exact Relation.EqvGen.refl _
  · exact h
  · exact Relation.EqvGen.symm _ _ h
  · exact Relation.EqvGen.refl _

/-- **The one-constraint network is plane.** -/
theorem oneNetRows_plane (hn : 1 ≤ n) :
    (rotationSystem (oneNetRows (n := n))).planarEulerMeasure = 0 := by
  have hconn := oneNet_connected hn
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  rw [SymPlGH.EdgeDeletion.measure_eq oneNetRows (⟨0, by omega⟩, true) hconn]
  have hv : count (oneNetRows (n := n)).rotation = 2 := by
    rw [Fisher.rotation_count_of_incident oneNetRows (Fisher.incident_of_connected hconn)]
    rfl
  have hf : 2 * count ((oneNetRows (n := n)).rotation * reversePerm (Fin n)) = 2 * n := by
    have := two_mul_orbitCount_of_involutive' _ (oneNetRows_face_involutive (n := n)) (oneNetRows_face_ne (n := n))
    rw [← card_orbitQuotient] at this
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at this
    rw [show count ((oneNetRows (n := n)).rotation * reversePerm (Fin n)) =
      Nat.card (OrbitQuotient ((oneNetRows (n := n)).rotation * reversePerm (Fin n))) from rfl]
    linarith
  simp only [Fintype.card_fin]
  rw [hv]
  have : count ((oneNetRows (n := n)).rotation * reversePerm (Fin n)) = n := by omega
  rw [this]
  ring

/-- **The one-constraint network is a plane network.** -/
def planeNetOneNet (hn : 1 ≤ n) : PlaneNet (oneNet n) where
  rows := oneNetRows
  plane := oneNetRows_plane hn
  legs := fun _ => rfl

end OneNet


/-! ### Selected subdivision -/

section Subdivision

variable {V E : Type} [Fintype E] [DecidableEq E] {G : MultiGraph V E}

/-- Reversing darts is an involution. -/
theorem reversePerm_involutive' (E : Type) : Function.Involutive (reversePerm E) := by
  rintro ⟨e, b⟩
  cases b <;> rfl

omit [Fintype E] [DecidableEq E] in
/-- Reversing a dart never fixes it. -/
theorem reversePerm_ne' (a : Dart E) : reversePerm E a ≠ a := by
  rcases a with ⟨e, b⟩
  cases b <;> simp [reversePerm]

/-- **Subdividing selected edges keeps the Euler measure**, read through
any isomorphism of permutation systems. -/
theorem measure_eq_of_selected {β : Type} [Fintype β] [DecidableEq β] (R : RotationRows G)
    (take : Dart E → Bool) (stable : ∀ d, take (reversePerm E d) = take d)
    (T : PermutationSystem β)
    (iso : (eulerComponentSystem (selectedSubdivisionRotation take (reversePerm E) stable R.rotation)
      (selectedSubdivisionMate take (reversePerm E) stable (reversePerm_involutive' E))).Isomorphism T) :
    T.planarEulerMeasure = (rotationSystem R).planarEulerMeasure := by
  refine iso.planarEulerMeasure_eq.symm.trans ?_
  have components := Nat.card_congr (selectedSubdivisionComponentEquiv take
    (reversePerm E) stable (reversePerm_involutive' E) R.rotation)
  have euler := selectedSubdivision_euler take (reversePerm E)
    stable (reversePerm_involutive' E) R.rotation reversePerm_ne'
  change 2 * Int.ofNat (eulerComponentSystem (selectedSubdivisionRotation take (reversePerm E) stable
      R.rotation) (selectedSubdivisionMate take (reversePerm E) stable
      (reversePerm_involutive' E))).componentCount -
      (orbitCount (selectedSubdivisionRotation take (reversePerm E) stable R.rotation) : ℤ) -
      (orbitCount (selectedSubdivisionRotation take (reversePerm E) stable R.rotation *
        selectedSubdivisionMate take (reversePerm E) stable (reversePerm_involutive' E)) : ℤ) +
      (Fintype.card (SubdividedDart take) / 2 : ℕ) =
    2 * Int.ofNat (rotationSystem R).componentCount -
      (orbitCount R.rotation : ℤ) - (orbitCount (R.rotation * reversePerm E) : ℤ) +
      (Fintype.card (Dart E) / 2 : ℕ)
  change (eulerComponentSystem _ _).componentCount = (rotationSystem R).componentCount at components
  rw [components]
  linarith

end Subdivision

/-! ### The gluing network -/

section Glue

variable {n : ℕ}

/-- The rows of the gluing network: the legs in order at both
constraints, the two links at each variable. -/
def glueRows : RotationRows (glueNet n).graph where
  row := Sum.elim (fun c => cond c (List.ofFn fun k => ((Sum.inr k : Fin n ⊕ Fin n), true))
      (List.ofFn fun k => ((Sum.inl k : Fin n ⊕ Fin n), true)))
    (fun v => [(Sum.inl v, false), (Sum.inr (Fin.rev v), false)])
  nodup := by
    rintro (c | v)
    · cases c
      · exact List.nodup_ofFn.mpr fun a b h => by simpa using h
      · exact List.nodup_ofFn.mpr fun a b h => by simpa using h
    · simp
  mem := by
    rintro (c | v) ⟨a | a, b⟩ <;> cases b <;> try cases c
    all_goals simp [Net.graph, glueNet, MultiGraph.dartPair, List.mem_ofFn, eq_comm]
    exact ⟨fun h => by rw [h, Fin.rev_rev], fun h => by rw [h, Fin.rev_rev]⟩

/-- The rotation of the glued rows sends the source dart of left leg `k` to the source dart of the
    next left leg. -/
theorem glueRows_rot_inl (k : Fin n) :
    (glueRows (n := n)).rotation (Sum.inl k, true) = (Sum.inl (finRotate n k), true) := by
  rw [RotationRows.rotation_apply]
  exact formPerm_ofFn_apply (fun k : Fin n => ((Sum.inl k : Fin n ⊕ Fin n), true))
    (fun a b h => by simpa using h) k

/-- The rotation of the glued rows sends the source dart of right leg `k` to the source dart of the
    next right leg. -/
theorem glueRows_rot_inr (k : Fin n) :
    (glueRows (n := n)).rotation (Sum.inr k, true) = (Sum.inr (finRotate n k), true) := by
  rw [RotationRows.rotation_apply]
  exact formPerm_ofFn_apply (fun k : Fin n => ((Sum.inr k : Fin n ⊕ Fin n), true))
    (fun a b h => by simpa using h) k

/-- The rotation of the glued rows sends the target dart of left leg `v` to the target dart of
    right leg `rev v`. -/
theorem glueRows_rot_var_inl (v : Fin n) :
    (glueRows (n := n)).rotation (Sum.inl v, false) = (Sum.inr (Fin.rev v), false) := by
  rw [RotationRows.rotation_apply]
  change [((Sum.inl v : Fin n ⊕ Fin n), false), (Sum.inr (Fin.rev v), false)].formPerm _ = _
  simp [List.formPerm]

/-- The rotation of the glued rows sends the target dart of right leg `j` to the target dart of
    left leg `rev j`. -/
theorem glueRows_rot_var_inr (j : Fin n) :
    (glueRows (n := n)).rotation (Sum.inr j, false) = (Sum.inl (Fin.rev j), false) := by
  rw [RotationRows.rotation_apply]
  change [((Sum.inl (Fin.rev j) : Fin n ⊕ Fin n), false), (Sum.inr (Fin.rev (Fin.rev j)), false)].formPerm _ = _
  simp [List.formPerm]

/-- All darts of the one-constraint network are subdivided. -/
abbrev selAll (n : ℕ) : Dart (Fin n) → Bool := fun _ => true

/-- The darts of the subdivided one-constraint network as darts of the
gluing network. -/
def glueDarts : SubdividedDart (selAll n) ≃ Dart (Fin n ⊕ Fin n) where
  toFun
    | .inl (k, true) => (.inl k, true)
    | .inl (k, false) => (.inr (Fin.rev k), true)
    | .inr ⟨(k, true), _⟩ => (.inl k, false)
    | .inr ⟨(k, false), _⟩ => (.inr (Fin.rev k), false)
  invFun
    | (.inl k, true) => .inl (k, true)
    | (.inr j, true) => .inl (Fin.rev j, false)
    | (.inl k, false) => .inr ⟨(k, true), rfl⟩
    | (.inr j, false) => .inr ⟨(Fin.rev j, false), rfl⟩
  left_inv := by
    rintro (⟨k, b⟩ | ⟨⟨k, b⟩, h⟩) <;> cases b <;> simp
  right_inv := by
    rintro ⟨a | a, b⟩ <;> cases b <;> simp

/-- The gluing network is the subdivision of every link of the
one-constraint network. -/
def glueIso : (eulerComponentSystem
      (selectedSubdivisionRotation (selAll n) (reversePerm (Fin n)) (fun _ => rfl)
        (oneNetRows (n := n)).rotation)
      (selectedSubdivisionMate (selAll n) (reversePerm (Fin n)) (fun _ => rfl)
        (reversePerm_involutive' (Fin n)))).Isomorphism (rotationSystem (glueRows (n := n))) where
  pointEquiv := glueDarts
  left_commutes := by
    rintro (⟨k, b⟩ | ⟨⟨k, b⟩, h⟩) <;> cases b
    · change glueDarts (.inl ((oneNetRows (n := n)).rotation (k, false))) =
        (glueRows (n := n)).rotation (Sum.inr (Fin.rev k), true)
      rw [oneNetRows_rotation_false, glueRows_rot_inr]
      simp [glueDarts]
    · change glueDarts (.inl ((oneNetRows (n := n)).rotation (k, true))) =
        (glueRows (n := n)).rotation (Sum.inl k, true)
      rw [oneNetRows_rotation_true, glueRows_rot_inl]
      rfl
    · change glueDarts (.inr ⟨(k, true), rfl⟩) = (glueRows (n := n)).rotation (Sum.inr (Fin.rev k), false)
      rw [glueRows_rot_var_inr, Fin.rev_rev]
      rfl
    · change glueDarts (.inr ⟨(k, false), rfl⟩) = (glueRows (n := n)).rotation (Sum.inl k, false)
      rw [glueRows_rot_var_inl]
      rfl
  right_commutes := by
    rintro (⟨k, b⟩ | ⟨⟨k, b⟩, h⟩) <;> cases b <;> rfl

/-- **The gluing network is a plane network.** -/
def planeNetGlueNet (hn : 1 ≤ n) : PlaneNet (glueNet n) where
  rows := glueRows
  plane := by
    rw [measure_eq_of_selected oneNetRows (selAll n) (fun _ => rfl) _ (glueIso (n := n))]
    exact oneNetRows_plane hn
  legs := fun c => by cases c <;> rfl

end Glue

/-! ### Ladder networks -/

section Ladder

variable {n : ℕ}

/-- The base of the ladders is the one-constraint network. -/
def oneNetBaseIso : IncidenceEquiv (oneNet n).graph (LNet.base n).net.graph where
  vertex := Equiv.refl _
  edge := (Equiv.sumEmpty (Fin n) Empty).symm
  src_eq _ := rfl
  dst_eq _ := rfl

/-- **The base of the ladders is plane.** -/
def planeNetBase (hn : 1 ≤ n) : PlaneNet (LNet.base n).net where
  rows := oneNetRows.transport oneNetBaseIso
  plane := by
    rw [← (SymPlGH.transportRotationSystemIso oneNetRows oneNetBaseIso).planarEulerMeasure_eq]
    exact oneNetRows_plane hn
  legs := fun _ => by
    change (List.ofFn fun k => ((k, true) : Dart (Fin n))).map oneNetBaseIso.darts = _
    rw [List.map_ofFn]
    rfl

section Collar

variable (L : LNet n)

/-- The subdividing collar (no rung). -/
abbrev LNet.sub : LNet n := L.extend Empty Empty.elim

/-- An old dart read in the subdividing collar: legs become inner links
from the new variables. -/
def LNet.ren : Dart (Fin n ⊕ L.Inner) → Dart (Fin n ⊕ L.sub.Inner)
  | (.inl k, b) => (.inr (L.oldLeg Empty.elim k), b)
  | (.inr c, b) => (.inr (L.oldIn Empty.elim c), b)

/-- The renaming of darts into the subdivision is injective. -/
theorem LNet.ren_injective : Function.Injective L.ren := by
  rintro ⟨a | a, b⟩ ⟨a' | a', b'⟩ h <;> simp only [LNet.ren, Prod.mk.injEq, Sum.inr.injEq] at h
  · rw [L.oldLeg_inj Empty.elim h.1, h.2]
  · exact absurd h.1 (L.oldLeg_ne_oldIn Empty.elim _ _)
  · exact absurd h.1.symm (L.oldLeg_ne_oldIn Empty.elim _ _)
  · rw [L.oldIn_inj Empty.elim h.1, h.2]

/-- A renamed dart is an old leg dart exactly when it comes from that leg. -/
theorem LNet.ren_eq_oldLeg {d : Dart (Fin n ⊕ L.Inner)} {k : Fin n} {b : Bool} :
    L.ren d = (.inr (L.oldLeg Empty.elim k), b) ↔ d = (.inl k, b) := by
  constructor
  · intro h
    rcases d with ⟨d | d, b'⟩ <;> simp only [LNet.ren, Prod.mk.injEq, Sum.inr.injEq] at h
    · rw [L.oldLeg_inj Empty.elim h.1, h.2]
    · exact absurd h.1.symm (L.oldLeg_ne_oldIn Empty.elim _ _)
  · rintro rfl
    rfl

/-- A renamed dart is an old inner dart exactly when it comes from that inner link. -/
theorem LNet.ren_eq_oldIn {d : Dart (Fin n ⊕ L.Inner)} {c : L.Inner} {b : Bool} :
    L.ren d = (.inr (L.oldIn Empty.elim c), b) ↔ d = (.inr c, b) := by
  constructor
  · intro h
    rcases d with ⟨d | d, b'⟩ <;> simp only [LNet.ren, Prod.mk.injEq, Sum.inr.injEq] at h
    · exact absurd h.1 (L.oldLeg_ne_oldIn Empty.elim _ _)
    · rw [L.oldIn_inj Empty.elim h.1, h.2]
  · rintro rfl
    rfl

/-- The rows of the subdividing collar. -/
def LNet.subRows (P : PlaneNet L.net) : RotationRows L.sub.net.graph where
  row := Sum.elim (fun _ => List.ofFn fun k => ((.inl k : Fin n ⊕ L.sub.Inner), true))
    (fun w => Sum.elim (fun v => (P.rows.row (.inr v)).map L.ren)
      (fun k => [((.inl k : Fin n ⊕ L.sub.Inner), false), (.inr (L.oldLeg Empty.elim k), true)]) w)
  nodup := by
    rintro (u | (v | k))
    · exact List.nodup_ofFn.mpr fun a b h => by simpa using h
    · exact (P.rows.nodup _).map L.ren_injective
    · refine List.Nodup.cons (fun h => ?_) (List.nodup_singleton _)
      exact Sum.inl_ne_inr (congrArg Prod.fst (List.mem_singleton.mp h))
  mem := by
    intro x ⟨a, b⟩
    rcases a with k | ((k | c) | e)
    · -- a new leg
      cases b
      · change _ ↔ Sum.inr (L.newVar Empty.elim k) = x
        rcases x with u | (v | k')
        · simp only [Sum.elim_inl, List.mem_ofFn]
          exact ⟨fun ⟨_, h⟩ => absurd (congrArg Prod.snd h) (by simp), fun h => absurd h (by simp)⟩
        · change _ ∈ (P.rows.row (.inr v)).map L.ren ↔ _
          refine ⟨fun h => ?_, fun h => absurd h (fun h => L.newVar_ne_oldVar Empty.elim _ _
            (Sum.inr_injective h))⟩
          obtain ⟨d, -, hd⟩ := List.mem_map.mp h
          rcases d with ⟨d | d, b'⟩ <;> exact absurd (congrArg Prod.fst hd) (by simp [LNet.ren])
        · change _ ∈ [((.inl k' : Fin n ⊕ L.sub.Inner), false), (.inr (L.oldLeg Empty.elim k'), true)] ↔ _
          constructor
          · intro h
            rcases List.mem_cons.mp h with h | h
            · simp only [Prod.mk.injEq, Sum.inl.injEq] at h
              rw [h.1]
            · exact absurd (congrArg Prod.fst (List.mem_singleton.mp h)) (by simp)
          · intro h
            have hk : k = k' := by
              have h' := Sum.inr_injective h
              exact Sum.inr_injective h'
            rw [hk]
            exact List.mem_cons_self
      · change _ ↔ Sum.inl () = x
        rcases x with u | (v | k')
        · simp only [Sum.elim_inl, List.mem_ofFn]
          exact ⟨fun _ => trivial, fun _ => ⟨k, rfl⟩⟩
        · change _ ∈ (P.rows.row (.inr v)).map L.ren ↔ _
          refine ⟨fun h => ?_, fun h => absurd h (by simp)⟩
          obtain ⟨d, -, hd⟩ := List.mem_map.mp h
          rcases d with ⟨d | d, b'⟩ <;> exact absurd (congrArg Prod.fst hd) (by simp [LNet.ren])
        · change _ ∈ [((.inl k' : Fin n ⊕ L.sub.Inner), false), (.inr (L.oldLeg Empty.elim k'), true)] ↔ _
          refine ⟨fun h => ?_, fun h => absurd h (by simp)⟩
          rcases List.mem_cons.mp h with h | h
          · exact absurd (congrArg Prod.snd h) (by simp)
          · exact absurd (congrArg Prod.fst (List.mem_singleton.mp h)) (by simp)
    · -- an old leg, now an inner link from the new variable
      have notConstraint : ∀ u, (Sum.inr (L.oldLeg Empty.elim k), b) ∉
          (Sum.elim (fun _ => List.ofFn fun k => ((.inl k : Fin n ⊕ L.sub.Inner), true))
            (fun _ => ([] : List (Dart (Fin n ⊕ L.sub.Inner)))) (Sum.inl u : Unit ⊕ L.sub.V)) := by
        intro u h
        obtain ⟨j, hj⟩ := List.mem_ofFn.mp h
        exact absurd (congrArg Prod.fst hj) (by simp)
      cases b
      · change _ ↔ Sum.inr (L.oldVar Empty.elim (L.legTgt k)) = x
        rcases x with u | (v | k')
        · exact ⟨fun h => absurd h (notConstraint u), fun h => absurd h (by simp)⟩
        · change _ ∈ (P.rows.row (.inr v)).map L.ren ↔ _
          rw [List.mem_map]
          constructor
          · rintro ⟨d, hd, hdk⟩
            rw [L.ren_eq_oldLeg] at hdk
            subst hdk
            have := (P.rows.mem _ _).mp hd
            change Sum.inr (L.legTgt k) = Sum.inr v at this
            rw [Sum.inr_injective this]
          · intro h
            have hv : L.legTgt k = v := Sum.inl_injective (Sum.inr_injective h)
            exact ⟨(.inl k, false), (P.rows.mem _ _).mpr (by rw [← hv]; rfl), rfl⟩
        · change _ ∈ [((.inl k' : Fin n ⊕ L.sub.Inner), false), (.inr (L.oldLeg Empty.elim k'), true)] ↔ _
          refine ⟨fun h => ?_, fun h => absurd (Sum.inr_injective h) (L.newVar_ne_oldVar Empty.elim _ _).symm⟩
          rcases List.mem_cons.mp h with h | h
          · exact absurd (congrArg Prod.fst h) (by simp)
          · exact absurd (congrArg Prod.snd (List.mem_singleton.mp h)) (by simp)
      · change _ ↔ Sum.inr (L.newVar Empty.elim k) = x
        rcases x with u | (v | k')
        · exact ⟨fun h => absurd h (notConstraint u), fun h => absurd h (by simp)⟩
        · change _ ∈ (P.rows.row (.inr v)).map L.ren ↔ _
          rw [List.mem_map]
          refine ⟨fun ⟨d, hd, hdk⟩ => ?_, fun h => absurd (Sum.inr_injective h)
            (L.newVar_ne_oldVar Empty.elim _ _)⟩
          rw [L.ren_eq_oldLeg] at hdk
          subst hdk
          have := (P.rows.mem _ _).mp hd
          exact absurd this (by simp [Net.graph, LNet.net, MultiGraph.dartPair])
        · change _ ∈ [((.inl k' : Fin n ⊕ L.sub.Inner), false), (.inr (L.oldLeg Empty.elim k'), true)] ↔ _
          constructor
          · intro h
            rcases List.mem_cons.mp h with h | h
            · exact absurd (congrArg Prod.fst h) (by simp)
            · have h' := congrArg Prod.fst (List.mem_singleton.mp h)
              have hk : k = k' := L.oldLeg_inj Empty.elim (Sum.inr_injective h')
              rw [hk]
          · intro h
            have hk : k = k' := by
              have h' := Sum.inr_injective h
              exact Sum.inr_injective h'
            rw [hk]
            exact List.mem_cons_of_mem _ (List.mem_singleton_self _)
    · -- an old inner link
      have notConstraint : ∀ u, (Sum.inr (L.oldIn Empty.elim c), b) ∉
          (Sum.elim (fun _ => List.ofFn fun k => ((.inl k : Fin n ⊕ L.sub.Inner), true))
            (fun _ => ([] : List (Dart (Fin n ⊕ L.sub.Inner)))) (Sum.inl u : Unit ⊕ L.sub.V)) := by
        intro u h
        obtain ⟨j, hj⟩ := List.mem_ofFn.mp h
        exact absurd (congrArg Prod.fst hj) (by simp)
      have hostOld : ∀ v, (L.net.graph.dartPair ((.inr c : Fin n ⊕ L.Inner), b)).1 = Sum.inr v ↔
          (L.sub.net.graph.dartPair ((.inr (L.oldIn Empty.elim c) : Fin n ⊕ L.sub.Inner), b)).1 =
            Sum.inr (L.oldVar Empty.elim v) := by
        intro v
        cases b
        · change Sum.inr (L.tgt c) = Sum.inr v ↔ Sum.inr (L.oldVar Empty.elim (L.tgt c)) = _
          exact ⟨fun h => by rw [Sum.inr_injective h],
            fun h => congrArg Sum.inr (L.oldVar_inj Empty.elim (Sum.inr_injective h))⟩
        · change Sum.inr (L.src c) = Sum.inr v ↔ Sum.inr (L.oldVar Empty.elim (L.src c)) = _
          exact ⟨fun h => by rw [Sum.inr_injective h],
            fun h => congrArg Sum.inr (L.oldVar_inj Empty.elim (Sum.inr_injective h))⟩
      have hostNew : ∃ w, (L.sub.net.graph.dartPair
          ((.inr (L.oldIn Empty.elim c) : Fin n ⊕ L.sub.Inner), b)).1 = Sum.inr (L.oldVar Empty.elim w) := by
        cases b
        · exact ⟨L.tgt c, rfl⟩
        · exact ⟨L.src c, rfl⟩
      obtain ⟨w, hw⟩ := hostNew
      rw [hw]
      rcases x with u | (v | k')
      · exact ⟨fun h => absurd h (notConstraint u), fun h => absurd h (by simp)⟩
      · change _ ∈ (P.rows.row (.inr v)).map L.ren ↔ _
        rw [List.mem_map]
        constructor
        · rintro ⟨d, hd, hdc⟩
          rw [L.ren_eq_oldIn] at hdc
          subst hdc
          have h1 := (hostOld v).mp ((P.rows.mem _ _).mp hd)
          rw [hw] at h1
          exact h1
        · intro h
          refine ⟨(.inr c, b), (P.rows.mem _ _).mpr ((hostOld v).mpr (by rw [hw]; exact h)), rfl⟩
      · change _ ∈ [((.inl k' : Fin n ⊕ L.sub.Inner), false), (.inr (L.oldLeg Empty.elim k'), true)] ↔ _
        refine ⟨fun h => ?_, fun h => absurd (Sum.inr_injective h) (L.newVar_ne_oldVar Empty.elim _ _).symm⟩
        rcases List.mem_cons.mp h with h | h
        · exact absurd (congrArg Prod.fst h) (by simp)
        · exact absurd (congrArg Prod.fst (List.mem_singleton.mp h))
            (fun h' => L.oldLeg_ne_oldIn Empty.elim _ _ (Sum.inr_injective h').symm)
    · exact e.elim


/-- The legs are the subdivided links. -/
abbrev LNet.legSel : Dart (Fin n ⊕ L.Inner) → Bool := fun d => d.1.isLeft

/-- The darts of the subdivided network as darts of the collar. -/
def LNet.subDarts : SubdividedDart L.legSel ≃ Dart (Fin n ⊕ L.sub.Inner) where
  toFun
    | .inl (.inl k, true) => (.inl k, true)
    | .inl (.inl k, false) => (.inr (L.oldLeg Empty.elim k), false)
    | .inl (.inr c, b) => (.inr (L.oldIn Empty.elim c), b)
    | .inr ⟨(.inl k, true), _⟩ => (.inl k, false)
    | .inr ⟨(.inl k, false), _⟩ => (.inr (L.oldLeg Empty.elim k), true)
    | .inr ⟨(.inr c, b), h⟩ => absurd h (by simp)
  invFun
    | (.inl k, true) => .inl (.inl k, true)
    | (.inl k, false) => .inr ⟨(.inl k, true), rfl⟩
    | (.inr (.inl (.inl k)), true) => .inr ⟨(.inl k, false), rfl⟩
    | (.inr (.inl (.inl k)), false) => .inl (.inl k, false)
    | (.inr (.inl (.inr c)), b) => .inl (.inr c, b)
    | (.inr (.inr e), _) => e.elim
  left_inv := by
    rintro (⟨k | c, b⟩ | ⟨⟨k | c, b⟩, h⟩) <;> try cases b
    all_goals first | rfl | exact absurd h (by simp)
  right_inv := by
    rintro ⟨k | ((k | c) | e), b⟩ <;> try cases b
    all_goals first | rfl | exact e.elim

/-- A dart hosted at a variable is sent to its renaming. -/
theorem LNet.subDarts_inl_of_host {d : Dart (Fin n ⊕ L.Inner)} {v : L.V}
    (h : (L.net.graph.dartPair d).1 = .inr v) : L.subDarts (.inl d) = L.ren d := by
  rcases d with ⟨k | c, b⟩
  · cases b
    · rfl
    · exact absurd h (by simp [Net.graph, LNet.net, MultiGraph.dartPair])
  · rfl

/-- A renamed dart is hosted at the image of its old variable. -/
theorem LNet.host_ren {d : Dart (Fin n ⊕ L.Inner)} {v : L.V}
    (h : (L.net.graph.dartPair d).1 = .inr v) :
    (L.sub.net.graph.dartPair (L.ren d)).1 = .inr (L.oldVar Empty.elim v) := by
  rcases d with ⟨k | c, b⟩ <;> cases b
  · change Sum.inr (L.legTgt k) = Sum.inr v at h
    change Sum.inr (L.oldVar Empty.elim (L.legTgt k)) = _
    rw [Sum.inr_injective h]
  · exact absurd h (by simp [Net.graph, LNet.net, MultiGraph.dartPair])
  · change Sum.inr (L.tgt c) = Sum.inr v at h
    change Sum.inr (L.oldVar Empty.elim (L.tgt c)) = _
    rw [Sum.inr_injective h]
  · change Sum.inr (L.src c) = Sum.inr v at h
    change Sum.inr (L.oldVar Empty.elim (L.src c)) = _
    rw [Sum.inr_injective h]

/-- The rotation of the subdivided rows acts on renamed darts as the old rotation. -/
theorem LNet.subRows_rotation_ren (P : PlaneNet L.net) {d : Dart (Fin n ⊕ L.Inner)} {v : L.V}
    (h : (L.net.graph.dartPair d).1 = .inr v) :
    (L.subRows P).rotation (L.ren d) = L.ren (P.rows.rotation d) := by
  rw [RotationRows.rotation_apply, L.host_ren h, RotationRows.rotation_apply, h]
  exact map_formPerm_apply L.ren L.ren_injective _ (P.rows.nodup _) ((P.rows.mem _ _).mpr h)

/-- The rotation of plane rows at a leg dart moves to the next leg. -/
theorem LNet.rows_rotation_leg (P : PlaneNet L.net) (k : Fin n) :
    P.rows.rotation (.inl k, true) = (.inl (finRotate n k), true) := by
  rw [RotationRows.rotation_apply]
  change (P.rows.row (.inl ())).formPerm _ = _
  rw [P.legs ()]
  exact formPerm_ofFn_apply (fun k : Fin n => (((.inl k : Fin n ⊕ L.Inner)), true))
    (fun a b h => by simpa using h) k

/-- The rotation of the subdivided rows at a leg dart moves to the next leg. -/
theorem LNet.subRows_rotation_leg (P : PlaneNet L.net) (k : Fin n) :
    (L.subRows P).rotation (.inl k, true) = (.inl (finRotate n k), true) := by
  rw [RotationRows.rotation_apply]
  exact formPerm_ofFn_apply (fun k : Fin n => (((.inl k : Fin n ⊕ L.sub.Inner)), true))
    (fun a b h => by simpa using h) k

/-- The leg selection is invariant under dart reversal. -/
theorem LNet.legSel_stable : ∀ d, L.legSel (reversePerm _ d) = L.legSel d := fun _ => rfl

/-- The collar is the subdivision of the legs. -/
def LNet.subIso (P : PlaneNet L.net) : (eulerComponentSystem
      (selectedSubdivisionRotation L.legSel (reversePerm _) L.legSel_stable P.rows.rotation)
      (selectedSubdivisionMate L.legSel (reversePerm _) L.legSel_stable
        (reversePerm_involutive' _))).Isomorphism (rotationSystem (L.subRows P)) where
  pointEquiv := L.subDarts
  left_commutes := by
    rintro (d | ⟨⟨k | c, b⟩, h⟩)
    · change L.subDarts (.inl (P.rows.rotation d)) = (L.subRows P).rotation (L.subDarts (.inl d))
      rcases hd : (L.net.graph.dartPair d).1 with u | v
      · -- a leg at the constraint
        rcases d with ⟨k | c, b⟩
        · cases b
          · exact absurd hd (by simp [Net.graph, LNet.net, MultiGraph.dartPair])
          · rw [L.rows_rotation_leg P k]
            exact (L.subRows_rotation_leg P k).symm
        · cases b <;> exact absurd hd (by simp [Net.graph, LNet.net, MultiGraph.dartPair])
      · have hd' : (L.net.graph.dartPair (P.rows.rotation d)).1 = .inr v := by
          rw [RotationRows.rotation_host, hd]
        rw [L.subDarts_inl_of_host hd', L.subDarts_inl_of_host hd, L.subRows_rotation_ren P hd]
    · cases b
      · change ((.inl k : Fin n ⊕ L.sub.Inner), false) = (L.subRows P).rotation (.inr (L.oldLeg Empty.elim k), true)
        rw [RotationRows.rotation_apply]
        change _ = [((.inl k : Fin n ⊕ L.sub.Inner), false), (.inr (L.oldLeg Empty.elim k), true)].formPerm _
        simp [List.formPerm]
      · change (.inr (L.oldLeg Empty.elim k), true) = (L.subRows P).rotation ((.inl k : Fin n ⊕ L.sub.Inner), false)
        rw [RotationRows.rotation_apply]
        change _ = [((.inl k : Fin n ⊕ L.sub.Inner), false), (.inr (L.oldLeg Empty.elim k), true)].formPerm _
        simp [List.formPerm]
    · exact absurd h (by simp)
  right_commutes := by
    rintro (⟨k | c, b⟩ | ⟨⟨k | c, b⟩, h⟩) <;> try cases b
    all_goals first | rfl | exact absurd h (by simp)

/-- **The subdividing collar keeps a plane network plane.** -/
def LNet.planeNetSub (P : PlaneNet L.net) : PlaneNet L.sub.net where
  rows := L.subRows P
  plane := by
    rw [measure_eq_of_selected P.rows L.legSel L.legSel_stable _ (L.subIso P)]
    exact P.plane
  legs := fun _ => rfl

/-- **Collars keep a network connected.** -/
theorem LNet.connected_extend {X : Type} [Fintype X] (rung : X → Fin n × Fin n)
    (hL : ∀ u v, L.net.graph.componentSetoid Finset.univ u v) :
    ∀ u v, (L.extend X rung).net.graph.componentSetoid Finset.univ u v := by
  let C := (L.extend X rung).net.graph.componentSetoid Finset.univ
  let φ : Unit ⊕ L.V → Unit ⊕ (L.extend X rung).V := Sum.elim (fun _ => .inl ())
    (fun v => .inr (L.oldVar rung v))
  have hleg : ∀ k : Fin n, C (.inl ()) (.inr (L.newVar rung k)) := fun k =>
    Relation.EqvGen.rel _ _ ⟨.inl k, Finset.mem_univ _, rfl, rfl⟩
  have hold : ∀ k : Fin n, C (.inr (L.newVar rung k)) (.inr (L.oldVar rung (L.legTgt k))) := fun k =>
    Relation.EqvGen.rel _ _ ⟨.inr (L.oldLeg rung k), Finset.mem_univ _, rfl, rfl⟩
  have hmap : ∀ u w, L.net.graph.componentSetoid Finset.univ u w → C (φ u) (φ w) := by
    intro u w h
    change Relation.EqvGen _ u w at h
    induction h with
    | rel u w step =>
      obtain ⟨e, -, h1, h2⟩ := step
      subst h1 h2
      rcases e with k | c
      · exact C.trans (hleg k) (hold k)
      · exact Relation.EqvGen.rel _ _ ⟨.inr (L.oldIn rung c), Finset.mem_univ _, rfl, rfl⟩
    | refl _ => exact C.refl _
    | symm _ _ _ ih => exact C.symm ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact C.trans ih₁ ih₂
  have hall : ∀ x, C (.inl ()) x := by
    rintro (u | (v | k))
    · exact C.refl _
    · exact hmap (.inl ()) (.inr v) (hL _ _)
    · exact hleg k
  exact fun u v => C.trans (C.symm (hall u)) (hall v)

section Rung

open SymPlGH.EdgeInsertion in
/-- Splicing a list that avoids both pieces only lifts its darts. -/
theorem flatMap_piece_of_ne {E : Type} [DecidableEq E] {a b : Dart E} :
    ∀ l : List (Dart E), (∀ d ∈ l, d ≠ a ∧ d ≠ b) → l.flatMap (piece a b) = l.map lift
  | [], _ => rfl
  | d :: l, h => by
    rw [List.flatMap_cons, List.map_cons, flatMap_piece_of_ne l fun d' hd' => h d' (by simp [hd'])]
    have ⟨ha, hb⟩ := h d (by simp)
    simp [piece, ha, hb]

/-- Rotation sends `i` to `j` when `j = i + 1`. -/
theorem finRotate_eq_of_succ {i j : Fin n} (hij : i.val + 1 = j.val) : finRotate n i = j := by
  rcases n with _ | m
  · exact i.elim0
  · apply Fin.ext
    rw [coe_finRotate]
    have : i ≠ Fin.last m := fun h => by
      have := congrArg Fin.val h
      simp at this
      have := j.2
      omega
    rw [ite_neg_of this]
    exact hij

/-- The collar with one rung between the legs `i` and `j`. -/
abbrev LNet.rungNet (i j : Fin n) : LNet n := L.extend Unit (fun _ => (i, j))

/-- The corner of the rung at the new variable of `i`. -/
abbrev LNet.rungA (i : Fin n) : Dart (Fin n ⊕ L.sub.Inner) := (.inl i, false)
/-- The corner of the rung at the new variable of `j`. -/
abbrev LNet.rungB (j : Fin n) : Dart (Fin n ⊕ L.sub.Inner) := (.inr (L.oldLeg Empty.elim j), true)

/-- The two rung darts are distinct. -/
theorem LNet.rungA_ne_rungB (i j : Fin n) : L.rungA i ≠ L.rungB j := fun h =>
  Sum.inl_ne_inr (congrArg Prod.fst h)

/-- The rung as the inserted edge. -/
def LNet.rungEdge (i j : Fin n) : (Fin n ⊕ L.sub.Inner) ⊕ Unit ≃ Fin n ⊕ (L.rungNet i j).Inner where
  toFun
    | .inl (.inl k) => .inl k
    | .inl (.inr (.inl a)) => .inr (.inl a)
    | .inl (.inr (.inr e)) => e.elim
    | .inr () => .inr (.inr ())
  invFun
    | .inl k => .inl (.inl k)
    | .inr (.inl a) => .inl (.inr (.inl a))
    | .inr (.inr ()) => .inr ()
  left_inv := by
    rintro ((k | (a | e)) | u)
    · rfl
    · rfl
    · exact e.elim
    · rfl
  right_inv := by
    rintro (k | (a | u))
    · rfl
    · rfl
    · rfl

/-- The rung network is the subdividing collar with one more edge. -/
def LNet.rungInc (i j : Fin n) : IncidenceEquiv
    (L.sub.net.graph.withEdge (L.sub.net.graph.dartPair (L.rungA i)).1
      (L.sub.net.graph.dartPair (L.rungB j)).1) (L.rungNet i j).net.graph where
  vertex := Equiv.refl _
  edge := L.rungEdge i j
  src_eq := by
    rintro ((k | (a | e)) | u)
    · rfl
    · rfl
    · exact e.elim
    · rfl
  dst_eq := by
    rintro ((k | (a | e)) | u)
    · rfl
    · rfl
    · exact e.elim
    · rfl

/-- Two rung darts on consecutive legs lie on the same face of the subdivision. -/
theorem LNet.rung_face (P : PlaneNet L.net) {i j : Fin n} (hij : i.val + 1 = j.val) :
    (L.subRows P).facePerm.SameCycle (L.rungA i) (L.rungB j) := by
  have h1 : (L.subRows P).facePerm (L.rungA i) = ((.inl j : Fin n ⊕ L.sub.Inner), true) := by
    change (L.subRows P).rotation (.inl i, true) = _
    rw [L.subRows_rotation_leg P i, finRotate_eq_of_succ hij]
  have h2 : (L.subRows P).facePerm ((.inl j : Fin n ⊕ L.sub.Inner), true) = L.rungB j := by
    change (L.subRows P).rotation (.inl j, false) = _
    rw [RotationRows.rotation_apply]
    change [((.inl j : Fin n ⊕ L.sub.Inner), false), (.inr (L.oldLeg Empty.elim j), true)].formPerm _ = _
    simp [List.formPerm]
  have s1 := (Equiv.Perm.SameCycle.refl (L.subRows P).facePerm (L.rungA i)).apply_right
  rw [h1] at s1
  have s2 := (Equiv.Perm.SameCycle.refl (L.subRows P).facePerm
    ((.inl j : Fin n ⊕ L.sub.Inner), true)).apply_right
  rw [h2] at s2
  exact s1.trans s2

/-- **A collar with one rung between adjacent legs keeps a connected plane
network plane.** -/
def LNet.planeNetRung (P : PlaneNet L.net) (hL : ∀ u v, L.net.graph.componentSetoid Finset.univ u v)
    {i j : Fin n} (hij : i.val + 1 = j.val) : PlaneNet (L.rungNet i j).net where
  rows := (SymPlGH.EdgeInsertion.insertRows (L.subRows P) (L.rungA i) (L.rungB j)
    (L.rungA_ne_rungB i j)).transport (L.rungInc i j)
  plane := by
    rw [← (SymPlGH.transportRotationSystemIso _ (L.rungInc i j)).planarEulerMeasure_eq]
    exact SymPlGH.EdgeInsertion.insertRows_plane (L.subRows P) (L.rungA i) (L.rungB j)
      (L.rungA_ne_rungB i j) (L.planeNetSub P).plane (L.connected_extend Empty.elim hL)
      (L.rung_face P hij)
  legs := fun _ => by
    change ((List.ofFn fun k => (((.inl k : Fin n ⊕ L.sub.Inner)), true)).flatMap
      (SymPlGH.EdgeInsertion.piece (L.rungA i) (L.rungB j))).map (L.rungInc i j).darts = _
    rw [flatMap_piece_of_ne _ fun d hd => by
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hd
      exact ⟨fun h => absurd (congrArg Prod.snd h) (by simp),
        fun h => Sum.inl_ne_inr (congrArg Prod.fst h)⟩]
    rw [List.map_map, List.map_ofFn]
    rfl

end Rung

end Collar

/-- The base ladder with at least one leg is connected. -/
theorem base_connected (hn : 1 ≤ n) :
    ∀ u v, (LNet.base n).net.graph.componentSetoid Finset.univ u v := by
  have h : (LNet.base n).net.graph.componentSetoid Finset.univ (.inl ()) (.inr ()) :=
    Relation.EqvGen.rel _ _ ⟨.inl ⟨0, by omega⟩, Finset.mem_univ _, rfl, rfl⟩
  rintro (u | u) (v | v)
  · exact Relation.EqvGen.refl _
  · exact h
  · exact Relation.EqvGen.symm _ _ h
  · exact Relation.EqvGen.refl _

/-- A ladder of adjacent operations has plane rows and is connected. -/
theorem planeNet_ladderP_aux {G : Type} (ops : List (LOp n G)) (hn : 1 ≤ n)
    (hops : ∀ op ∈ ops, op.Adj) :
    Nonempty (PlaneNet (ladderP ops).L.net) ∧
      ∀ u v, (ladderP ops).L.net.graph.componentSetoid Finset.univ u v := by
  induction ops using List.reverseRecOn with
  | nil => exact ⟨⟨planeNetBase hn⟩, base_connected hn⟩
  | append_singleton ops op ih =>
    obtain ⟨⟨P⟩, hc⟩ := ih fun o ho => hops o (by simp [ho])
    have hop := hops op (by simp)
    have hL : ladderP (ops ++ [op]) = op.step (ladderP ops) := by
      simp [ladderP, List.foldl_append]
    rw [hL]
    cases op with
    | d w s g₀ =>
      exact ⟨⟨(ladderP ops).L.planeNetSub P⟩, (ladderP ops).L.connected_extend Empty.elim hc⟩
    | p i j t g₀ =>
      exact ⟨⟨(ladderP ops).L.planeNetRung P hc hop⟩,
        (ladderP ops).L.connected_extend (fun _ : Unit => (i, j)) hc⟩

/-- **Ladder networks are plane.** -/
def planeNetLadderP {G : Type} (ops : List (LOp n G)) (hn : 1 ≤ n)
    (hops : ∀ op ∈ ops, op.Adj) : PlaneNet (ladderP ops).L.net :=
  Classical.choice (planeNet_ladderP_aux ops hn hops).1

end Ladder

end SymPlGH.Hardness.Sorted.Cycles
