module

public import SymPlGH.Paper.Witnesses.FaceSurgeryStarFaces

/-!
# Chords between consecutive corners of one face

Let `d₀, …, d_{k-1}` be darts at distinct vertices on one face of a rotation
system, met in this order by the walk around the face, and let `J` be a set of
indices `j` with `j + 1 < k`. For each `j ∈ J` draw a chord from the tail of
`dⱼ` to the tail of `dⱼ₊₁`, just inside the face (for the one-face theorem of Section 48). In the
rotation at the tail of `dⱼ` the new
darts enter the corner of `dⱼ`, just before `dⱼ`: first the chord arriving from
`dⱼ₋₁`, then the chord leaving for `dⱼ₊₁`.

This file builds that rotation system and computes its face permutation on every
dart.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Witnesses

open Classical
open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.PlanarityLRRealization PlanarHom.FinitePermutationCycles
open Equiv

variable {V E : Type}

/-- **The graph `G` with chords**: for each `j ∈ J` a new edge from `endpoint j`
to `endpoint (j + 1)`. -/
def chordGraph (G : PlanarHom.MultiGraph V E) (endpoint : ℕ → V) (J : Finset ℕ) :
    PlanarHom.MultiGraph V (E ⊕ J) where
  src
    | .inl e => G.src e
    | .inr j => endpoint j
  dst
    | .inl e => G.dst e
    | .inr j => endpoint (j.1 + 1)

/-- Composing permutations along a list: the cycle of `pre ++ y :: l` is the
cycle of `pre ++ [y]` after the cycle of `y :: l`. -/
theorem formPerm_append_cons {α : Type} [DecidableEq α] (pre : List α) (y : α) (l : List α) :
    (pre ++ y :: l).formPerm = (pre ++ [y]).formPerm * (y :: l).formPerm := by
  induction pre with
  | nil => simp
  | cons p pre ih =>
    cases pre with
    | nil => simp [List.formPerm_cons_cons]
    | cons p' pre' =>
      simp only [List.cons_append, List.formPerm_cons_cons] at ih ⊢
      rw [ih, mul_assoc]

namespace Chord

variable {J : Finset ℕ}

/-- An old dart, as a dart of the graph with chords. -/
def old (a : Dart E) : Dart (E ⊕ J) := (.inl a.1, a.2)

/-- The dart of chord `j` leaving `endpoint j`. -/
def fw (j : J) : Dart (E ⊕ J) := (.inr j, true)

/-- The dart of chord `j` leaving `endpoint (j + 1)`. -/
def bw (j : J) : Dart (E ⊕ J) := (.inr j, false)

theorem old_injective : Function.Injective (old (E := E) (J := J)) := by
  rintro ⟨e, b⟩ ⟨f, c⟩ h
  simp only [old, Prod.mk.injEq, Sum.inl.injEq] at h
  rw [h.1, h.2]

@[simp] theorem old_inj {a b : Dart E} : old (J := J) a = old b ↔ a = b := old_injective.eq_iff
@[simp] theorem old_ne_fw (a : Dart E) (j : J) : old a ≠ fw j := by simp [old, fw]
@[simp] theorem old_ne_bw (a : Dart E) (j : J) : old a ≠ bw j := by simp [old, bw]
@[simp] theorem fw_ne_bw (i j : J) : fw (E := E) i ≠ bw j := by simp [fw, bw]
@[simp] theorem fw_inj {i j : J} : fw (E := E) i = fw j ↔ i = j := by simp [fw]
@[simp] theorem bw_inj {i j : J} : bw (E := E) i = bw j ↔ i = j := by simp [bw]

variable (G : PlanarHom.MultiGraph V E) (endpoint : ℕ → V)

theorem host_old (a : Dart E) :
    ((chordGraph G endpoint J).dartPair (old a)).1 = (G.dartPair a).1 := by
  rcases a with ⟨e, b⟩
  cases b <;> rfl

theorem host_fw (j : J) : ((chordGraph G endpoint J).dartPair (fw j)).1 = endpoint j := rfl

theorem host_bw (j : J) : ((chordGraph G endpoint J).dartPair (bw j)).1 = endpoint (j.1 + 1) := rfl

theorem reverse_old (a : Dart E) : reversePerm (E ⊕ J) (old a) = old (reversePerm E a) := rfl
theorem reverse_fw (j : J) : reversePerm (E ⊕ J) (fw j) = bw j := rfl
theorem reverse_bw (j : J) : reversePerm (E ⊕ J) (bw j) = fw j := rfl

theorem dart_cases (x : Dart (E ⊕ J)) :
    (∃ a, x = old a) ∨ (∃ j, x = fw j) ∨ (∃ j, x = bw j) := by
  rcases x with ⟨(e | j), b⟩
  · exact Or.inl ⟨(e, b), rfl⟩
  · cases b
    · exact Or.inr (Or.inr ⟨j, rfl⟩)
    · exact Or.inr (Or.inl ⟨j, rfl⟩)

variable (J) in
/-- The chord darts entering the corner of `dⱼ`, in rotation order. -/
def pre (j : ℕ) : List (Dart (E ⊕ J)) :=
  (if h : 0 < j ∧ j - 1 ∈ J then [bw ⟨j - 1, h.2⟩] else []) ++
    (if h : j ∈ J then [fw ⟨j, h⟩] else [])

theorem mem_pre_fw (i : J) (j : ℕ) : fw (E := E) i ∈ pre J j ↔ i.1 = j := by
  unfold pre
  by_cases h₂ : j ∈ J
  · rw [dite_eq_left h₂]
    split_ifs <;> simp [fw, bw, Subtype.ext_iff]
  · rw [dite_eq_right h₂]
    split_ifs <;> simp [fw, bw]
    · rintro rfl; exact h₂ i.2
    · rintro rfl; exact h₂ i.2

theorem mem_pre_bw (i : J) (j : ℕ) : bw (E := E) i ∈ pre J j ↔ i.1 + 1 = j := by
  unfold pre
  by_cases h₁ : 0 < j ∧ j - 1 ∈ J
  · rw [dite_eq_left h₁]
    have := h₁.1
    split_ifs <;> simp [fw, bw, Subtype.ext_iff] <;> omega
  · rw [dite_eq_right h₁]
    split_ifs <;> simp [fw, bw]
    · rintro rfl; exact h₁ ⟨by omega, by simp⟩
    · rintro rfl; exact h₁ ⟨by omega, by simp⟩

theorem old_not_mem_pre (a : Dart E) (j : ℕ) : old a ∉ pre J j := by
  unfold pre
  split_ifs <;> simp [old, fw, bw]

theorem pre_nodup (j : ℕ) : (pre (E := E) J j).Nodup := by
  unfold pre
  split_ifs <;> simp [fw, bw]

/-! ### The rotation system with chords -/

variable [DecidableEq E] [DecidableEq V]
variable {G} (R : RotationRows G) (d : ℕ → Dart E) (k : ℕ)

/-- The tail of the corner dart `d j`. -/
def tail (j : ℕ) : V := (G.dartPair (d j)).1

/-- The corner index at `v`, if any. -/
def cornerAt (v : V) : Option ℕ :=
  if h : ∃ j, j < k ∧ tail (G := G) d j = v then some h.choose else none

variable {d k}

omit [DecidableEq E] in
theorem cornerAt_eq_some (hd : ∀ i j, i < k → j < k → tail (G := G) d i = tail (G := G) d j → i = j)
    {v : V} {j : ℕ} : cornerAt (G := G) d k v = some j ↔ j < k ∧ tail (G := G) d j = v := by
  unfold cornerAt
  split
  · rename_i h
    rw [Option.some.injEq]
    constructor
    · rintro rfl; exact h.choose_spec
    · intro hj; exact hd _ _ h.choose_spec.1 hj.1 (h.choose_spec.2.trans hj.2.symm)
  · rename_i h
    simp only [reduceCtorEq, false_iff]
    exact fun hj => h ⟨j, hj⟩

omit [DecidableEq E] in
theorem cornerAt_eq_none {v : V} : cornerAt (G := G) d k v = none ↔ ∀ j, j < k → tail (G := G) d j ≠
    v := by
  unfold cornerAt
  split
  · rename_i h
    simp only [reduceCtorEq, false_iff, not_forall, not_not]
    obtain ⟨j, hj, hv⟩ := h
    exact ⟨j, hj, hv⟩
  · rename_i h
    simp only [true_iff]
    exact fun j hj hv => h ⟨j, hj, hv⟩

variable (d)

/-- The row at `v` cut open at `d j`. -/
def cut (v : V) (j : ℕ) : List (Dart E) := (R.row v).rotate ((R.row v).idxOf (d j))

omit [DecidableEq V] in
theorem cut_nodup (v : V) (j : ℕ) : (cut R d v j).Nodup := (List.nodup_rotate).mpr (R.nodup v)

omit [DecidableEq V] in
theorem mem_cut (v : V) (j : ℕ) (a : Dart E) : a ∈ cut R d v j ↔ a ∈ R.row v := List.mem_rotate

omit [DecidableEq V] in
theorem formPerm_cut (v : V) (j : ℕ) : (cut R d v j).formPerm = (R.row v).formPerm :=
  List.formPerm_rotate _ (R.nodup v) _

omit [DecidableEq V] in
theorem cut_eq_cons (j : ℕ) : ∃ rest, cut R d (tail (G := G) d j) j = d j :: rest := by
  have mem : d j ∈ R.row (tail (G := G) d j) := (R.mem _ _).mpr rfl
  have ne : cut R d (tail (G := G) d j) j ≠ [] := by
    intro h
    have : d j ∈ cut R d (tail (G := G) d j) j := (mem_cut R d _ j _).mpr mem
    rw [h] at this
    exact List.not_mem_nil this
  refine ⟨(cut R d (tail (G := G) d j) j).tail, ?_⟩
  have head : (cut R d (tail (G := G) d j) j).head ne = d j := by
    rw [List.head_eq_getElem]
    simp only [cut, List.getElem_rotate, Nat.zero_add, Nat.mod_eq_of_lt
        (List.idxOf_lt_length_of_mem mem),
      List.getElem_idxOf]
  rw [← head]
  exact (List.cons_head_tail ne).symm

variable (k)

/-- The rows with chords. -/
def row (v : V) : List (Dart (E ⊕ J)) :=
  match cornerAt (G := G) d k v with
  | none => (R.row v).map old
  | some j => pre J j ++ (cut R d v j).map old

variable {k}

theorem row_none {v : V} (h : cornerAt (G := G) d k v = none) : row (J := J) R d k v =
    (R.row v).map old := by
  simp only [row, h]

theorem row_some {v : V} {j : ℕ} (h : cornerAt (G := G) d k v = some j) :
    row (J := J) R d k v = pre J j ++ (cut R d v j).map old := by
  simp only [row, h]

variable (hd : ∀ i j, i < k → j < k → tail (G := G) d i = tail (G := G) d j → i = j)
variable (hk : ∀ j ∈ J, j + 1 < k)
include hd hk

omit hd hk in
theorem row_nodup (v : V) : (row (J := J) R d k v).Nodup := by
  cases h : cornerAt (G := G) d k v with
  | none => rw [row_none R d h]; exact (R.nodup v).map old_injective
  | some j =>
    rw [row_some R d h]
    refine List.Nodup.append (pre_nodup j) ((cut_nodup R d v j).map old_injective) ?_
    intro x hx hy
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp hy
    exact old_not_mem_pre a j hx

theorem mem_row (v : V) (y : Dart (E ⊕ J)) :
    y ∈ row (J := J) R d k v ↔ ((chordGraph G (tail (G := G) d) J).dartPair y).1 = v := by
  rcases dart_cases y with ⟨a, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · rw [host_old]
    cases h : cornerAt (G := G) d k v with
    | none => rw [row_none R d h, List.mem_map_of_injective old_injective, R.mem]
    | some j =>
      rw [row_some R d h, List.mem_append, List.mem_map_of_injective old_injective, mem_cut, R.mem]
      simp [old_not_mem_pre]
  · rw [host_fw]
    have hi : i.1 < k := by have := hk i.1 i.2; omega
    cases h : cornerAt (G := G) d k v with
    | none =>
      rw [row_none R d h]
      simp only [List.mem_map, old_ne_fw, and_false, exists_false, false_iff]
      exact cornerAt_eq_none.mp h i.1 hi
    | some j =>
      rw [row_some R d h, List.mem_append, mem_pre_fw]
      have hj := (cornerAt_eq_some hd).mp h
      simp only [List.mem_map, old_ne_fw, and_false, exists_false, or_false]
      constructor
      · rintro rfl; exact hj.2
      · intro hv; exact hd _ _ hi hj.1 (hv.trans hj.2.symm)
  · rw [host_bw]
    have hi : i.1 + 1 < k := hk i.1 i.2
    cases h : cornerAt (G := G) d k v with
    | none =>
      rw [row_none R d h]
      simp only [List.mem_map, old_ne_bw, and_false, exists_false, false_iff]
      exact cornerAt_eq_none.mp h _ hi
    | some j =>
      rw [row_some R d h, List.mem_append, mem_pre_bw]
      have hj := (cornerAt_eq_some hd).mp h
      simp only [List.mem_map, old_ne_bw, and_false, exists_false, or_false]
      constructor
      · rintro rfl; exact hj.2
      · intro hv; exact hd _ _ hi hj.1 (hv.trans hj.2.symm)

/-- **The rotation system of `G` with chords in one face.** -/
def rows : RotationRows (chordGraph G (tail (G := G) d) J) :=
  ⟨row (J := J) R d k, row_nodup R d, mem_row R d hd hk⟩

omit hd hk in
/-- The dart following the predecessor of `dⱼ` at its tail. -/
def first (j : ℕ) : Dart (E ⊕ J) :=
  match pre J j with
  | [] => old (d j)
  | x :: _ => x

omit hd hk in
theorem formPerm_pre_last (j : ℕ) : (pre J j ++ [old (d j)]).formPerm (old (d j)) = first d j := by
  unfold first
  cases pre J j with
  | nil => simp
  | cons x xs => exact List.formPerm_cons_concat_apply_last x _ xs

theorem rows_rotation_at (j : ℕ) (hj : j < k) (y : Dart (E ⊕ J))
    (hy : ((chordGraph G (tail (G := G) d) J).dartPair y).1 = tail (G := G) d j) :
    (rows R d hd hk).rotation y =
      (pre J j ++ [old (d j)]).formPerm (((cut R d (tail (G := G) d j) j).map old).formPerm y) := by
  rw [RotationRows.rotation_apply, hy]
  change (row (J := J) R d k (tail (G := G) d j)).formPerm y = _
  have h : cornerAt (G := G) d k (tail (G := G) d j) = some j := (cornerAt_eq_some hd).mpr ⟨hj, rfl⟩
  rw [row_some R d h]
  obtain ⟨rest, hrest⟩ := cut_eq_cons R d j
  rw [hrest, List.map_cons, formPerm_append_cons, Perm.mul_apply]

theorem rows_rotation_old (a : Dart E) :
    (rows R d hd hk).rotation (old a) =
      if h : ∃ j, j < k ∧ R.rotation a = d j then first d h.choose else old (R.rotation a) := by
  have mem : a ∈ R.row (G.dartPair a).1 := (R.mem _ _).mpr rfl
  have hρ : R.rotation a = (R.row (G.dartPair a).1).formPerm a := rfl
  cases hc : cornerAt (G := G) d k (G.dartPair a).1 with
  | none =>
    rw [RotationRows.rotation_apply, host_old]
    change (row (J := J) R d k (G.dartPair a).1).formPerm (old a) = _
    rw [row_none R d hc, map_formPerm_apply old old_injective _ (R.nodup _) mem, ← hρ,
        dite_eq_right]
    rintro ⟨i, hi, hia⟩
    apply cornerAt_eq_none.mp hc i hi
    unfold tail
    rw [← hia]
    exact R.rotation_host a
  | some j =>
    have hj := (cornerAt_eq_some hd).mp hc
    have mem' : a ∈ cut R d (tail (G := G) d j) j := (mem_cut R d _ j a).mpr
        (by rw [hj.2]; exact mem)
    rw [rows_rotation_at R d hd hk j hj.1 _ (by rw [host_old]; exact hj.2.symm),
      map_formPerm_apply old old_injective _ (cut_nodup R d _ j) mem', formPerm_cut, hj.2, ← hρ]
    by_cases h : ∃ i, i < k ∧ R.rotation a = d i
    · rw [dite_eq_left h]
      have hi := h.choose_spec
      have hji : h.choose = j := by
        apply hd _ _ hi.1 hj.1
        rw [hj.2]
        unfold tail
        rw [← hi.2]
        exact R.rotation_host a
      have hρj : R.rotation a = d j := hji ▸ hi.2
      rw [hji, hρj]
      exact formPerm_pre_last d j
    · rw [dite_eq_right h]
      apply List.formPerm_apply_of_notMem
      rw [List.mem_append, List.mem_singleton, old_inj]
      rintro (hm | he)
      · exact old_not_mem_pre _ _ hm
      · exact h ⟨j, hj.1, he⟩

theorem rows_rotation_fw (i : J) : (rows R d hd hk).rotation (fw i) = old (d i) := by
  have hi : i.1 < k := by have := hk i.1 i.2; omega
  rw [rows_rotation_at R d hd hk i hi _ rfl]
  rw [List.formPerm_apply_of_notMem (l := (cut R d _ _).map old) (x := fw i) (by simp [old, fw])]
  unfold pre
  rw [dite_eq_left i.2]
  split_ifs
  · simp only [List.cons_append, List.nil_append, Subtype.coe_eta]
    rw [List.formPerm_cons_cons, Perm.mul_apply, List.formPerm_pair, swap_apply_left,
      swap_apply_of_ne_of_ne (by simp [old, bw]) (by simp [old, fw])]
  · simp only [List.cons_append, List.nil_append, Subtype.coe_eta]
    rw [List.formPerm_pair, swap_apply_left]

theorem rows_rotation_bw (i : J) :
    (rows R d hd hk).rotation (bw i) =
      if h : i.1 + 1 ∈ J then fw ⟨i.1 + 1, h⟩ else old (d (i.1 + 1)) := by
  rw [rows_rotation_at R d hd hk (i.1 + 1) (hk i.1 i.2) _ rfl]
  rw [List.formPerm_apply_of_notMem (l := (cut R d _ _).map old) (x := bw i) (by simp [old, bw])]
  unfold pre
  rw [dite_eq_left ⟨Nat.succ_pos _, by simp⟩]
  have hb : (⟨i.1 + 1 - 1, by simp⟩ : J) = i := Subtype.ext (by simp)
  rw [hb]
  split_ifs with h
  · simp only [List.cons_append, List.nil_append]
    exact List.formPerm_apply_head _ _ _ (by simp [old, fw, bw])
  · simp only [List.cons_append, List.nil_append, List.append_nil]
    exact List.formPerm_apply_head _ _ _ (by simp [old, bw])

/-! ### The face permutation with chords -/

theorem facePerm_fw (i : J) :
    (rows R d hd hk).facePerm (fw i) =
      if h : i.1 + 1 ∈ J then fw ⟨i.1 + 1, h⟩ else old (d (i.1 + 1)) := by
  change (rows R d hd hk).rotation (reversePerm _ (fw i)) = _
  rw [reverse_fw, rows_rotation_bw]

theorem facePerm_bw (i : J) : (rows R d hd hk).facePerm (bw i) = old (d i) := by
  change (rows R d hd hk).rotation (reversePerm _ (bw i)) = _
  rw [reverse_bw, rows_rotation_fw]

theorem facePerm_old_of_ne (a : Dart E) (h : ∀ j, j < k → R.facePerm a ≠ d j) :
    (rows R d hd hk).facePerm (old a) = old (R.facePerm a) := by
  change (rows R d hd hk).rotation (reversePerm _ (old a)) = _
  rw [reverse_old, rows_rotation_old, dite_eq_right]
  · rfl
  · rintro ⟨j, hj, he⟩
    exact h j hj he

theorem facePerm_old_of_eq (a : Dart E) (j : ℕ) (hj : j < k) (h : R.facePerm a = d j) :
    (rows R d hd hk).facePerm (old a) = first d j := by
  change (rows R d hd hk).rotation (reversePerm _ (old a)) = _
  rw [reverse_old, rows_rotation_old]
  have hex : ∃ i, i < k ∧ R.rotation (reversePerm E a) = d i := ⟨j, hj, h⟩
  rw [dite_eq_left hex]
  congr 1
  apply hd _ _ hex.choose_spec.1 hj
  unfold tail
  rw [← hex.choose_spec.2]
  change (G.dartPair (R.facePerm a)).1 = _
  rw [h]

omit hd hk [DecidableEq E] in
theorem first_succ (i : J) : first (J := J) d (i.1 + 1) = bw i := by
  unfold first pre
  rw [dite_eq_left ⟨Nat.succ_pos _, by simp⟩]
  have hb : (⟨i.1 + 1 - 1, by simp⟩ : J) = i := Subtype.ext (by simp)
  rw [hb]
  split_ifs <;> rfl

end Chord

end SymPlGH.Paper.Witnesses
