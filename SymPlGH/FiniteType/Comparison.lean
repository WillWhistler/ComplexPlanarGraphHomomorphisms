module

public import SymPlGH.FiniteType.Powers

/-!
# The comparison disks as plane boundary tensors

Lemma 7.9. Mode independent, over an
arbitrary set of tensors closed under the ordered contour operations.

* `seamDisk`: the disk of two words after the last `j` adjacent caps,
  `X a b = ∑_c F (a ++ c) * conj (G (b ++ c))`. It starts at
  `pairDisk F G` and `capLast` moves one slot into the capped part.
* `diag_cross`, `diagPairs`: a four-mark ordered value read on the
  diagonals `(x,y,y,x)` and `(x,x,y,y)` is a two-mark ordered value
  (rotation, COPY gathering and reflection).
* `readings_pairing`: the pairing of two tensors at the word
  `(a, x, y, rev b)` summed over `a, b` is the seam contraction after a
  block rotation, read on one of these diagonals.
-/

@[expose] public section

set_option linter.unusedSimpArgs false

noncomputable section

namespace SymPlGH.FiniteType

open PlanarHom SymPlGH
open scoped BigOperators ComplexConjugate

section FinWords

variable {α : Type*}

/-- The value of an appended tuple at `i` is read from the first part when `i < a` and from the
    second part otherwise. -/
theorem append_apply_val {a b : ℕ} (u : Fin a → α) (v : Fin b → α) (i : Fin (a + b)) :
    Fin.append u v i = if h : (i : ℕ) < a then u ⟨i, h⟩ else v ⟨i - a, by omega⟩ := by
  refine Fin.addCases (fun k => ?_) (fun k => ?_) i
  · simp only [Fin.append_left, Fin.val_castAdd, k.isLt, dite_true]
  · have hk : ¬ ((Fin.natAdd a k : ℕ) < a) := by simp
    simp only [hk, dite_false, Fin.append_right]
    congr 1
    ext
    simp

/-- The tuple `Fin.snoc p x` at `i` is `p i` for `i < n` and `x` at the last position. -/
theorem snoc_apply_val {n : ℕ} (p : Fin n → α) (x : α) (i : Fin (n + 1)) :
    (Fin.snoc (α := fun _ => α) p x i : α) = if h : (i : ℕ) < n then p ⟨i, h⟩ else x := by
  simp only [Fin.snoc, cast_eq]
  rfl

/-- The value of a cons tuple at `i` is the head at zero and the tail at `i - 1` otherwise. -/
theorem cons_apply_val {n : ℕ} (x : α) (p : Fin n → α) (i : Fin (n + 1)) :
    (Fin.cons (α := fun _ => α) x p i : α) =
      if h : (i : ℕ) = 0 then x else p ⟨i - 1, by omega⟩ := by
  refine Fin.cases ?_ (fun k => ?_) i
  · simp
  · have hk : ((Fin.succ k : Fin (n + 1)) : ℕ) ≠ 0 := by simp
    simp only [hk, dite_false, Fin.cons_succ]
    congr 1

/-- Flipping an index of `Fin (a + b)` adds `b` to indices below `a` and subtracts `a` from the
    others. -/
theorem finAddFlip_val {a b : ℕ} (i : Fin (a + b)) :
    ((finAddFlip i : Fin (b + a)) : ℕ) = if (i : ℕ) < a then i + b else i - a := by
  refine Fin.addCases (fun k => ?_) (fun k => ?_) i
  · simp [finAddFlip_apply_castAdd, Nat.add_comm]
  · simp [finAddFlip_apply_natAdd]

end FinWords

section Sums

variable {C : Type*} [Fintype C] {M : Type*} [AddCommMonoid M]

/-- A sum over tuples of length `j + 1` splits as a sum over the head and the tail. -/
theorem sum_cons {j : ℕ} (f : (Fin (j + 1) → C) → M) :
    ∑ x, f x = ∑ c : C, ∑ a : Fin j → C, f (Fin.cons c a) := by
  rw [← (Fin.consEquiv (fun _ => C)).sum_comp, Fintype.sum_prod_type]
  rfl

/-- Two words of length `m` as one word of length `m + m`, the first
read backwards and placed last. -/
def revAppendEquiv (m : ℕ) : (Fin m → C) × (Fin m → C) ≃ (Fin (m + m) → C) :=
  (Equiv.prodComm _ _).trans
    ((Equiv.prodCongr ((Fin.revPerm (n := m)).arrowCongr (Equiv.refl C)) (Equiv.refl _)).trans
      (Fin.appendEquiv m m))

omit [Fintype C] in
/-- The reverse append equivalence sends `(a, b)` to `b` read in reverse order followed by `a`. -/
theorem revAppendEquiv_apply (m : ℕ) (a b : Fin m → C) :
    revAppendEquiv m (a, b) = Fin.append (b ∘ Fin.rev) a := by
  simp only [revAppendEquiv, Equiv.trans_apply, Equiv.prodComm_apply, Prod.swap_prod_mk,
    Equiv.prodCongr_apply, Prod.map, Equiv.arrowCongr_apply, Equiv.refl_symm, Equiv.coe_refl,
    Fin.appendEquiv_apply]
  rfl

end Sums

section Disks

variable {C : Type*} [Fintype C]

/-- The comparison disk after the last `j` adjacent caps (Theorem 26.5). -/
def seamDisk {w : ℕ} (F G : (Fin w → C) → ℂ) (m j : ℕ) (hw : m + j = w) : Disk C m :=
  fun a b => ∑ c : Fin j → C,
    F (Fin.append a c ∘ Fin.cast hw.symm) * conj (G (Fin.append b c ∘ Fin.cast hw.symm))

/-- The seam disk with a seam of width `0` is the pair disk of `F` and `G`. -/
theorem seamDisk_zero {w : ℕ} (F G : (Fin w → C) → ℂ) :
    seamDisk F G w 0 (Nat.add_zero w) = pairDisk F G := by
  funext a b
  simp only [seamDisk, Fintype.sum_unique, pairDisk]
  have h (u : Fin w → C) (c : Fin 0 → C) : Fin.append u c ∘ Fin.cast (Nat.add_zero w).symm = u := by
    funext i
    simp only [Function.comp_apply, append_apply_val, Fin.val_cast, i.isLt, dite_true]
  rw [h, h]

omit [Fintype C] in
/-- Appending after a `snoc` is appending before a `cons`. -/
theorem append_snoc_cast {m j w : ℕ} (hw : m + 1 + j = w) (hw' : m + (j + 1) = w)
    (a : Fin m → C) (c0 : C) (c : Fin j → C) :
    Fin.append (Fin.snoc (α := fun _ => C) a c0) c ∘ Fin.cast hw.symm =
      Fin.append a (Fin.cons (α := fun _ => C) c0 c) ∘ Fin.cast hw'.symm := by
  funext i
  simp only [Function.comp_apply, append_apply_val, snoc_apply_val, cons_apply_val, Fin.val_cast]
  by_cases h1 : (i : ℕ) < m
  · have h2 : (i : ℕ) < m + 1 := by omega
    simp [h1, h2]
  · by_cases h3 : (i : ℕ) = m
    · have h2 : (i : ℕ) < m + 1 := by omega
      simp [h1, h2, h3]
    · have h2 : ¬ (i : ℕ) < m + 1 := by omega
      have h4 : (i : ℕ) - m ≠ 0 := by omega
      simp only [h1, h2, h4, dite_false]
      congr 1

/-- Capping the last port of the seam disk with `m + 1` free ports gives the seam disk with `m`
    free ports and `j + 1` capped ones. -/
theorem capLast_seamDisk {w : ℕ} (F G : (Fin w → C) → ℂ) (m j : ℕ) (hw : m + 1 + j = w) :
    capLast (seamDisk F G (m + 1) j hw) = seamDisk F G m (j + 1) (by omega) := by
  funext a b
  simp only [capLast, seamDisk]
  rw [sum_cons]
  refine Finset.sum_congr rfl fun c0 _ => Finset.sum_congr rfl fun c _ => ?_
  rw [append_snoc_cast hw (by omega), append_snoc_cast hw (by omega)]

end Disks

section Diagonals

variable {C K : Type} [Fintype C] [Field K]

/-- A four-mark ordered value on the diagonal `(x, y, y, x)`. -/
theorem diag_cross (tables : Set (Matrix C C K)) {S : (Fin 4 → C) → K}
    (hS : S ∈ orderedBoundaryGraphValues tables 4) :
    (fun v : Fin 2 → C => S ![v 0, v 1, v 1, v 0]) ∈ orderedBoundaryGraphValues tables 2 := by
  have h2 := rotateBoundaryTensor_actual (a := 2) tables hS
  have h3 := copyGatherTensor_actual (a := 2) (b := 1) tables h2
  have h4 := rotateBoundaryTensor_actual (a := 1) tables h3
  have h5 := copyGatherTensor_actual (a := 1) (b := 1) tables h4
  have h6 := reflectBoundaryTensor_actual tables h5
  convert h6 using 1
  funext v
  congr 1
  funext i
  fin_cases i <;> rfl

/-- A four-mark ordered value on the diagonal `(x, x, y, y)`. -/
theorem diagPairs (tables : Set (Matrix C C K)) {S : (Fin 4 → C) → K}
    (hS : S ∈ orderedBoundaryGraphValues tables 4) :
    (fun v : Fin 2 → C => S ![v 0, v 0, v 1, v 1]) ∈ orderedBoundaryGraphValues tables 2 := by
  have h3 := copyGatherTensor_actual (a := 2) (b := 1) tables hS
  have h4 := rotateBoundaryTensor_actual (a := 1) tables h3
  have h5 := copyGatherTensor_actual (a := 1) (b := 1) tables h4
  have h6 := reflectBoundaryTensor_actual tables h5
  convert h6 using 1
  funext v
  congr 1
  funext i
  fin_cases i <;> rfl

/-- The word `(a, x, y, rev b)` of a disk entry `X (snoc a x) (snoc b y)`. -/
def diskWord {m : ℕ} (a : Fin m → C) (x y : C) (b : Fin m → C) : Fin (m + 1 + (m + 1)) → C :=
  Fin.append (Fin.snoc (α := fun _ => C) a x) (Fin.snoc (α := fun _ => C) b y ∘ Fin.rev)

omit [Fintype C] in
/-- The block rotation of a disk word: `(x, y, rev b, a)`. -/
theorem diskWord_rotate {m : ℕ} (a : Fin m → C) (x y : C) (b : Fin m → C) :
    Fin.append ![x, y] (Fin.append (b ∘ Fin.rev) a) ∘
        (Fin.cast (by omega : m + 2 + m = 2 + (m + m))) ∘ finAddFlip ∘
          Fin.cast (by omega : m + 1 + (m + 1) = m + (m + 2)) =
      diskWord a x y b := by
  funext i
  simp only [diskWord, Function.comp_apply, append_apply_val, snoc_apply_val, Fin.val_cast,
    finAddFlip_val, Fin.val_rev]
  have hi := i.isLt
  by_cases h1 : (i : ℕ) < m
  · have h2 : ¬ ((i : ℕ) + (m + 2) < 2) := by omega
    have h3 : ¬ ((i : ℕ) + (m + 2) - 2 < m) := by omega
    have h4 : (i : ℕ) < m + 1 := by omega
    simp only [h1, h2, h3, h4, dite_true, dite_false, ite_true]
    congr 1
    ext
    simp only
    omega
  · by_cases h5 : (i : ℕ) = m
    · have h4 : (i : ℕ) < m + 1 := by omega
      have h6 : (i : ℕ) - m < 2 := by omega
      simp only [h1, h4, h5, h6, dite_true, dite_false, ite_false]
      simp
    · by_cases h7 : (i : ℕ) = m + 1
      · have h4 : ¬ (i : ℕ) < m + 1 := by omega
        have h6 : (i : ℕ) - m < 2 := by omega
        have h8 : ¬ (m + 1 - (↑i - (m + 1) + 1) < m) := by omega
        simp only [h1, h4, h6, h8, dite_true, dite_false, ite_false]
        have : (⟨(i : ℕ) - m, h6⟩ : Fin 2) = 1 := by ext; simp; omega
        rw [this]
        rfl
      · have h4 : ¬ (i : ℕ) < m + 1 := by omega
        have h6 : ¬ (i : ℕ) - m < 2 := by omega
        have h8 : m + 1 - (↑i - (m + 1) + 1) < m := by omega
        have h9 : (i : ℕ) - m - 2 < m := by omega
        simp only [h1, h4, h6, h8, h9, dite_true, dite_false, ite_false, Function.comp_apply,
          Fin.val_rev]
        congr 1
        ext
        simp only [Fin.val_rev]
        omega

/-- **The pairing of two disk tensors** at all words `(a, x, y, rev b)`.
Both are rotated by blocks to `(x, y, rev b, a)` and seamed along
`(rev b, a)`; the result is read on a diagonal. -/
theorem pairing_seam (tables : Set (Matrix C C K)) {m : ℕ}
    {f g : (Fin (m + 1 + (m + 1)) → C) → K}
    (hf : f ∈ orderedBoundaryGraphValues tables (m + 1 + (m + 1)))
    (hg : g ∈ orderedBoundaryGraphValues tables (m + 1 + (m + 1))) :
    ∃ S ∈ orderedBoundaryGraphValues tables 4, ∀ x y x' y' : C,
      S ![x, y, y', x'] = ∑ a : Fin m → C, ∑ b : Fin m → C,
        f (diskWord a x y b) * g (diskWord a x' y' b) := by
  let L := OrderedTensorLibrary.ordinary tables
  have hf1 := L.cast (by omega : m + 1 + (m + 1) = m + (m + 2)) hf
  have hg1 := L.cast (by omega : m + 1 + (m + 1) = m + (m + 2)) hg
  have hf2 := L.rotateBlocks hf1
  have hg2 := L.rotateBlocks hg1
  have hf3 := L.cast (by omega : m + 2 + m = 2 + (m + m)) hf2
  have hg3 := L.cast (by omega : m + 2 + m = 2 + (m + m)) hg2
  refine ⟨_, L.joinSeam hf3 hg3, fun x y x' y' => ?_⟩
  simp only [boundarySeamContraction]
  rw [← (revAppendEquiv (C := C) m).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [revAppendEquiv_apply]
  have e1 : (fun i : Fin 2 => (![x, y, y', x'] : Fin (2 + 2) → C) (Fin.castAdd 2 i)) = ![x, y] := by
    funext i; fin_cases i <;> rfl
  have e2 : (fun j : Fin 2 => (![x, y, y', x'] : Fin (2 + 2) → C) (Fin.natAdd 2 j.rev)) =
      ![x', y'] := by
    funext i; fin_cases i <;> rfl
  rw [e1, e2, ← diskWord_rotate, ← diskWord_rotate]
  rfl

end Diagonals

end SymPlGH.FiniteType
