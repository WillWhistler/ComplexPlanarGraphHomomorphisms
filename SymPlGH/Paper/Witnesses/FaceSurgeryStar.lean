module

public import SymPlGH.Paper.Witnesses.FaceSurgeryEuler

/-!
# A star in one face

Let `G` be a connected multigraph with a genus-zero rotation system and let
`d₀, …, d_{k-1}` be darts at distinct vertices on one face, met in this order by
the walk around that face. The corner of `dᵢ` is the corner just before `dᵢ` in
the rotation at its tail. Adding a new vertex `t` and one spoke from `t` to the
tail of each `dᵢ`, the spoke drawn through the corner of `dᵢ`, gives a rotation
system of the enlarged graph: at the tail of `dᵢ` the spoke enters just before
`dᵢ`, and at `t` the spokes follow the reverse of the walk order (Section 48, pins on one face). Its
faces are the old faces other than the chosen one and one
sector for each spoke, `F + k - 1` in all, and `(V + 1) + (F + k - 1) = (E + k) + 2`.
So the enlarged graph is planar.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Witnesses

open Classical
open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.PlanarityLRRealization PlanarHom.FinitePermutationCycles
open Equiv

variable {V E : Type}

/-- **The graph `G` plus a star**: a new vertex `none` joined by one spoke to the
vertex `spoke i` for each `i`. -/
def starGraph (G : PlanarHom.MultiGraph V E) {ι : Type} (spoke : ι → V) :
    PlanarHom.MultiGraph (Option V) (E ⊕ ι) where
  src
    | .inl e => some (G.src e)
    | .inr _ => none
  dst
    | .inl e => some (G.dst e)
    | .inr i => some (spoke i)

namespace Star

variable {k : ℕ}

/-- An old dart, as a dart of the star graph. -/
def old (a : Dart E) : Dart (E ⊕ Fin k) := (.inl a.1, a.2)

/-- The dart of spoke `i` leaving the centre. -/
def outD (i : Fin k) : Dart (E ⊕ Fin k) := (.inr i, true)

/-- The dart of spoke `i` leaving the old vertex. -/
def inD (i : Fin k) : Dart (E ⊕ Fin k) := (.inr i, false)

theorem old_injective : Function.Injective (old (E := E) (k := k)) := by
  rintro ⟨e, b⟩ ⟨f, c⟩ h
  simp only [old, Prod.mk.injEq, Sum.inl.injEq] at h
  rw [h.1, h.2]

theorem inD_injective : Function.Injective (inD (E := E) (k := k)) := by
  intro i j h
  simpa [inD] using h

theorem outD_injective : Function.Injective (outD (E := E) (k := k)) := by
  intro i j h
  simpa [outD] using h

@[simp] theorem old_ne_inD (a : Dart E) (i : Fin k) : old a ≠ inD i := by
  simp [old, inD]

@[simp] theorem old_ne_outD (a : Dart E) (i : Fin k) : old a ≠ outD i := by
  simp [old, outD]

@[simp] theorem inD_ne_outD (i j : Fin k) : inD (E := E) i ≠ outD j := by
  simp [inD, outD]

@[simp] theorem outD_inj {i j : Fin k} : outD (E := E) i = outD j ↔ i = j :=
  outD_injective.eq_iff

@[simp] theorem old_inj {a b : Dart E} : old (k := k) a = old b ↔ a = b :=
  old_injective.eq_iff

variable (G : PlanarHom.MultiGraph V E) (spoke : Fin k → V)

theorem host_old (a : Dart E) :
    ((starGraph G spoke).dartPair (old a)).1 = some (G.dartPair a).1 := by
  rcases a with ⟨e, b⟩
  cases b <;> rfl

theorem host_outD (i : Fin k) : ((starGraph G spoke).dartPair (outD i)).1 = none := rfl

theorem host_inD (i : Fin k) : ((starGraph G spoke).dartPair (inD i)).1 = some (spoke i) := rfl

theorem reverse_old (a : Dart E) : reversePerm (E ⊕ Fin k) (old a) = old (reversePerm E a) := rfl

theorem reverse_outD (i : Fin k) : reversePerm (E ⊕ Fin k) (outD i) = inD i := rfl

theorem reverse_inD (i : Fin k) : reversePerm (E ⊕ Fin k) (inD i) = outD i := rfl

/-- Every dart of the star graph is old or belongs to a spoke. -/
theorem dart_cases (x : Dart (E ⊕ Fin k)) :
    (∃ a, x = old a) ∨ (∃ i, x = outD i) ∨ (∃ i, x = inD i) := by
  rcases x with ⟨(e | i), b⟩
  · exact Or.inl ⟨(e, b), rfl⟩
  · cases b
    · exact Or.inr (Or.inr ⟨i, rfl⟩)
    · exact Or.inr (Or.inl ⟨i, rfl⟩)

end Star

/-! ### The cyclic order of the spokes at the centre -/

theorem finRotate_val {k : ℕ} (i : Fin k) :
    ((finRotate k i : Fin k) : ℕ) = if (i : ℕ) + 1 < k then (i : ℕ) + 1 else 0 := by
  rcases k with _ | n
  · exact i.elim0
  · rw [coe_finRotate]
    by_cases h : i = Fin.last n
    · subst h; simp
    · have : (i : ℕ) < n := Fin.val_lt_last h
      rw [ite_eq_right h, ite_eq_left (by omega)]

theorem formPerm_ofFn_apply {α : Type} [DecidableEq α] {k : ℕ} (f : Fin k → α)
    (hf : Function.Injective f) (i : Fin k) :
    (List.ofFn f).formPerm (f i) = f (finRotate k i) := by
  have nd : (List.ofFn f).Nodup := List.nodup_ofFn_ofInjective hf
  have h := List.formPerm_apply_getElem (List.ofFn f) nd i (by simp)
  simp only [List.getElem_ofFn, List.length_ofFn] at h
  rw [h]
  congr 1
  apply Fin.ext
  rw [finRotate_val]
  split
  · show ((i : ℕ) + 1) % k = (i : ℕ) + 1
    exact Nat.mod_eq_of_lt (by omega)
  · have : (i : ℕ) + 1 = k := by omega
    show ((i : ℕ) + 1) % k = 0
    rw [this, Nat.mod_self]

/-! ### The rotation system of the star -/

namespace Star

variable {k : ℕ} [DecidableEq E] [DecidableEq V]
variable {G : PlanarHom.MultiGraph V E} (R : RotationRows G) (d : Fin k → Dart E)

/-- The tail of the corner dart `d i`. -/
def tail (i : Fin k) : V := (G.dartPair (d i)).1

/-- The spoke ending at `v`, if any. -/
def cornerAt (v : V) : Option (Fin k) :=
  if h : ∃ i, tail (G := G) d i = v then some h.choose else none

variable {d}

omit [DecidableEq E] in
theorem cornerAt_eq_some (hd : Function.Injective (tail (G := G) d)) {v : V} {i : Fin k} :
    cornerAt (G := G) d v = some i ↔ tail (G := G) d i = v := by
  unfold cornerAt
  split
  · rename_i h
    rw [Option.some.injEq]
    constructor
    · rintro rfl; exact h.choose_spec
    · intro hi; exact hd (h.choose_spec.trans hi.symm)
  · rename_i h
    simp only [reduceCtorEq, false_iff]
    exact fun hi => h ⟨i, hi⟩

omit [DecidableEq E] in
theorem cornerAt_eq_none {v : V} : cornerAt (G := G) d v = none ↔ ∀ i, tail (G := G) d i ≠ v := by
  unfold cornerAt
  split
  · rename_i h
    simp only [reduceCtorEq, false_iff, not_forall, not_not]
    exact h
  · rename_i h
    simp only [true_iff]
    exact fun i hi => h ⟨i, hi⟩

variable (d)

/-- The row at the tail of `d i`, cut open so that it starts at `d i`. -/
def cut (v : V) (i : Fin k) : List (Dart E) := (R.row v).rotate ((R.row v).idxOf (d i))

omit [DecidableEq V] in
theorem cut_nodup (v : V) (i : Fin k) : (cut R d v i).Nodup :=
  (List.nodup_rotate).mpr (R.nodup v)

omit [DecidableEq V] in
theorem mem_cut (v : V) (i : Fin k) (a : Dart E) : a ∈ cut R d v i ↔ a ∈ R.row v :=
  List.mem_rotate

omit [DecidableEq V] in
theorem formPerm_cut (v : V) (i : Fin k) : (cut R d v i).formPerm = (R.row v).formPerm :=
  List.formPerm_rotate _ (R.nodup v) _

omit [DecidableEq V] in
theorem cut_eq_cons (i : Fin k) : ∃ rest, cut R d (tail (G := G) d i) i = d i :: rest := by
  have mem : d i ∈ R.row (tail (G := G) d i) := (R.mem _ _).mpr rfl
  have ne : cut R d (tail (G := G) d i) i ≠ [] := by
    intro h
    have : d i ∈ cut R d (tail (G := G) d i) i := (mem_cut R d _ i _).mpr mem
    rw [h] at this
    exact List.not_mem_nil this
  refine ⟨(cut R d (tail (G := G) d i) i).tail, ?_⟩
  have head : (cut R d (tail (G := G) d i) i).head ne = d i := by
    rw [List.head_eq_getElem]
    simp only [cut, List.getElem_rotate, Nat.zero_add, Nat.mod_eq_of_lt
        (List.idxOf_lt_length_of_mem mem),
      List.getElem_idxOf]
  rw [← head]
  exact (List.cons_head_tail ne).symm

/-- The rows of the star: at the centre the spokes in decreasing order; at the
tail of `d i` the old row cut open at `d i`, with the spoke inserted in front. -/
def row : Option V → List (Dart (E ⊕ Fin k))
  | none => (List.ofFn outD).reverse
  | some v =>
    match cornerAt (G := G) d v with
    | none => (R.row v).map old
    | some i => inD i :: (cut R d v i).map old

theorem row_none : row R d none = (List.ofFn outD).reverse := rfl

theorem row_some_none {v : V} (h : cornerAt (G := G) d v = none) : row R d (some v) =
    (R.row v).map old := by
  simp only [row, h]

theorem row_some_some {v : V} {i : Fin k} (h : cornerAt (G := G) d v = some i) :
    row R d (some v) = inD i :: (cut R d v i).map old := by
  simp only [row, h]

variable (hd : Function.Injective (tail (G := G) d))
include hd

omit hd in
theorem row_nodup (x : Option V) : (row R d x).Nodup := by
  rcases x with _ | v
  · rw [row_none]
    exact List.nodup_reverse.mpr (List.nodup_ofFn_ofInjective outD_injective)
  · cases h : cornerAt (G := G) d v with
    | none =>
      rw [row_some_none R d h]
      exact (R.nodup v).map old_injective
    | some i =>
      rw [row_some_some R d h]
      refine List.nodup_cons.mpr ⟨?_, (cut_nodup R d v i).map old_injective⟩
      simp

theorem mem_row (x : Option V) (y : Dart (E ⊕ Fin k)) :
    y ∈ row R d x ↔ ((starGraph G (tail (G := G) d)).dartPair y).1 = x := by
  rcases dart_cases y with ⟨a, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [host_old]
    rcases x with _ | v
    · rw [row_none]
      simp [old, outD]
    · cases h : cornerAt (G := G) d v with
      | none =>
        rw [row_some_none R d h, List.mem_map_of_injective old_injective, R.mem, Option.some.injEq]
      | some i =>
        rw [row_some_some R d h, List.mem_cons, List.mem_map_of_injective old_injective,
          mem_cut, R.mem, Option.some.injEq]
        simp
  · rw [host_outD]
    rcases x with _ | v
    · rw [row_none]
      simp
    · cases h : cornerAt (G := G) d v with
      | none => rw [row_some_none R d h]; simp [old, outD]
      | some i => rw [row_some_some R d h]; simp [old, outD, inD]
  · rw [host_inD]
    rcases x with _ | v
    · rw [row_none]; simp [inD, outD]
    · cases h : cornerAt (G := G) d v with
      | none =>
        rw [row_some_none R d h]
        simp only [List.mem_map, old_ne_inD, and_false, exists_false, false_iff, Option.some.injEq]
        exact (cornerAt_eq_none.mp h) j
      | some i =>
        rw [row_some_some R d h, Option.some.injEq, ← cornerAt_eq_some hd, h, List.mem_cons,
          List.mem_map, Option.some.injEq]
        constructor
        · rintro (hji | ⟨a, -, ha⟩)
          · exact (inD_injective hji).symm
          · exact absurd ha (old_ne_inD _ _)
        · rintro rfl; exact Or.inl rfl

/-- **The rotation system of `G` plus a star in one face.** -/
def rows : RotationRows (starGraph G (tail (G := G) d)) :=
  ⟨row R d, row_nodup R d, mem_row R d hd⟩

theorem rows_rotation_outD (i : Fin k) :
    (rows R d hd).rotation (outD i) = outD ((finRotate k).symm i) := by
  rw [RotationRows.rotation_apply, host_outD]
  change (row R d none).formPerm (outD i) = _
  rw [row_none, List.formPerm_reverse]
  rw [Perm.inv_eq_iff_eq, formPerm_ofFn_apply _ outD_injective, Equiv.apply_symm_apply]

theorem rows_rotation_inD (i : Fin k) : (rows R d hd).rotation (inD i) = old (d i) := by
  rw [RotationRows.rotation_apply, host_inD]
  change (row R d (some (tail (G := G) d i))).formPerm (inD i) = _
  have h : cornerAt (G := G) d (tail (G := G) d i) = some i := (cornerAt_eq_some hd).mpr rfl
  rw [row_some_some R d h]
  obtain ⟨rest, hrest⟩ := cut_eq_cons R d i
  rw [hrest, List.map_cons]
  apply List.formPerm_apply_head
  have := row_nodup R d (some (tail (G := G) d i))
  rwa [row_some_some R d h, hrest, List.map_cons] at this

theorem rows_rotation_old (a : Dart E) :
    (rows R d hd).rotation (old a) =
      if h : ∃ i, R.rotation a = d i then inD h.choose else old (R.rotation a) := by
  rw [RotationRows.rotation_apply, host_old]
  change (row R d (some (G.dartPair a).1)).formPerm (old a) = _
  have mem : a ∈ R.row (G.dartPair a).1 := (R.mem _ _).mpr rfl
  have hρ : R.rotation a = (R.row (G.dartPair a).1).formPerm a := rfl
  cases hc : cornerAt (G := G) d (G.dartPair a).1 with
  | none =>
    rw [row_some_none R d hc, map_formPerm_apply old old_injective _ (R.nodup _) mem, ← hρ]
    rw [dite_eq_right]
    rintro ⟨i, hi⟩
    apply (cornerAt_eq_none.mp hc) i
    unfold tail
    rw [← hi]
    exact R.rotation_host a
  | some j =>
    have hj : tail (G := G) d j = (G.dartPair a).1 := (cornerAt_eq_some hd).mp hc
    rw [row_some_some R d hc]
    obtain ⟨rest, hrest⟩ := cut_eq_cons R d j
    rw [hj] at hrest
    rw [hrest, List.map_cons, List.formPerm_cons_cons, Perm.mul_apply, ← List.map_cons, ← hrest,
      map_formPerm_apply old old_injective _ (cut_nodup R d _ j) ((mem_cut R d _ j a).mpr mem),
      formPerm_cut, ← hρ]
    by_cases h : ∃ i, R.rotation a = d i
    · rw [dite_eq_left h]
      have hi := h.choose_spec
      have hji : h.choose = j := by
        apply hd
        rw [hj]
        unfold tail
        rw [← hi]
        exact R.rotation_host a
      rw [hji, hi, hji, swap_apply_right]
    · rw [dite_eq_right h]
      apply swap_apply_of_ne_of_ne
      · exact old_ne_inD _ _
      · intro he
        exact h ⟨j, old_injective he⟩

/-! ### The faces of the star -/

theorem facePerm_outD (i : Fin k) : (rows R d hd).facePerm (outD i) = old (d i) := by
  change (rows R d hd).rotation (reversePerm _ (outD i)) = _
  rw [reverse_outD, rows_rotation_inD]

theorem facePerm_inD (i : Fin k) :
    (rows R d hd).facePerm (inD i) = outD ((finRotate k).symm i) := by
  change (rows R d hd).rotation (reversePerm _ (inD i)) = _
  rw [reverse_inD, rows_rotation_outD]

theorem facePerm_old_of_ne (a : Dart E) (h : ∀ i, R.facePerm a ≠ d i) :
    (rows R d hd).facePerm (old a) = old (R.facePerm a) := by
  change (rows R d hd).rotation (reversePerm _ (old a)) = _
  rw [reverse_old, rows_rotation_old, dite_eq_right]
  · rfl
  · rintro ⟨i, hi⟩
    exact h i hi

theorem facePerm_old_of_eq (a : Dart E) (i : Fin k) (h : R.facePerm a = d i) :
    (rows R d hd).facePerm (old a) = inD i := by
  change (rows R d hd).rotation (reversePerm _ (old a)) = _
  rw [reverse_old, rows_rotation_old]
  have hex : ∃ j, R.rotation (reversePerm E a) = d j := ⟨i, h⟩
  rw [dite_eq_left hex]
  congr 1
  apply hd
  unfold tail
  rw [← hex.choose_spec]
  change (G.dartPair (R.facePerm a)).1 = _
  rw [h]

end Star

end SymPlGH.Paper.Witnesses
