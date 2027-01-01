module

public import SymPlGH.Evaluation.Odd.Record.Tree.TreeSteps
public import SymPlGH.Evaluation.Odd.Record.Cap.CapLegNorm

/-!
# The key positions of the steps of a tree state

Lemmas 12.7 and 12.8 (the key `κ` is a fixed projection onto boundedly many label positions),
Lemma 15.23.

The labels of an expression are coded in pre-order (`Expr.encode`): the label of a composite or of a juxtaposition,
then the labels of its parts. The key of a step (`treeKeyList`) lists the positions of the labels its move reads: the
label of a coupon or a reader; for the layer of a composite, the label of the composite, the top label of its state
(the first label of the state) and the labels of the layer; for the check of a juxtaposition, its label and the top
labels of its parts. The positions lie in the word of codes (`treeKeyList_lt`). On a flat tree state a key has at most
eight positions (`length_treeKeyList_le`), the window of a move is empty or one letter (`treeMove_window`), the keys
cover every position (`treeKeyList_cover`), so they read every label (`eq_of_agreeAt_treeKeyList`), a move reads only
its key (`treeMove_local`) and the partial tree before a step reads only the keys of the earlier steps
(`treePart_local`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)

/-! ### Codes of a node -/

section Lists

variable {α : Type}

/-- Reading past the head reads the first part. -/
theorem getD_cons_append_succ (c : α) (A B : List α) (dflt : α) {p : ℕ} (hp : p < A.length) :
    (c :: (A ++ B)).getD (p + 1) dflt = A.getD p dflt := by
  rw [List.getD_cons_succ, List.getD_append _ _ _ _ hp]

/-- Reading past the head and a block of length `n` reads the second part. -/
theorem getD_cons_append_shift (c : α) (A B : List α) (dflt : α) (p : ℕ) {n : ℕ} (hA : A.length = n) :
    (c :: (A ++ B)).getD (p + (1 + n)) dflt = B.getD p dflt := by
  subst hA
  rw [show p + (1 + A.length) = (A.length + p) + 1 by omega, List.getD_cons_succ,
    List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left]

/-- Two lists of the same length with the same entries are equal. -/
theorem eq_of_getD_eq {A B : List α} (dflt : α) (hl : A.length = B.length)
    (h : ∀ p < A.length, A.getD p dflt = B.getD p dflt) : A = B := by
  refine List.ext_getElem hl fun p h1 h2 => ?_
  have := h p h1
  rwa [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at this

end Lists

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L)

/-! ### The keys -/

/-- **The key positions of the `j`-th step** in the word of codes of an expression: the label of a coupon, the labels
of a reader, the steps of the state of a composite and then the label of the composite, the top label of the state
and the labels of the layer, the steps of the right part of a juxtaposition, those of the left part and then the
label of the juxtaposition and the top labels of its parts. -/
def treeKeyList : ∀ {u v : List (Fin R.letters)}, Expr R.signature u v → ℕ → List ℕ
  | _, _, .coupon _, _ => [0]
  | _, _, .id _, _ => []
  | _, _, .read _, _ => [0, 1]
  | _, _, .comp s L, j =>
      if j < R.treeStepCount s then (treeKeyList s j).map (· + 1)
      else 0 :: 1 :: (List.range (Expr.arity L)).map (· + (1 + Expr.arity s))
  | _, _, .tensor f g, j =>
      if j < R.treeStepCount g then (treeKeyList g j).map (· + (1 + Expr.arity f))
      else if j < R.treeStepCount g + R.treeStepCount f then
        (treeKeyList f (j - R.treeStepCount g)).map (· + 1)
      else [0, 1, 1 + Expr.arity f]

/-- Below the steps of `s`, the key list of `s ∘ L` is that of `s` shifted by one. -/
theorem treeKeyList_comp_of_lt {u v' v : List (Fin R.letters)} (s : Expr R.signature u v')
    (L : Expr R.signature v' v) {j : ℕ} (h : j < R.treeStepCount s) :
    R.treeKeyList (Expr.comp s L) j = (R.treeKeyList s j).map (· + 1) := by
  simp only [treeKeyList, h, ↓reduceIte]

/-- At the step count of `s`, the key list of `s ∘ L` lists the positions of `L`. -/
theorem treeKeyList_comp_count {u v' v : List (Fin R.letters)} (s : Expr R.signature u v')
    (L : Expr R.signature v' v) :
    R.treeKeyList (Expr.comp s L) (R.treeStepCount s) =
      0 :: 1 :: (List.range (Expr.arity L)).map (· + (1 + Expr.arity s)) := by
  simp only [treeKeyList, lt_irrefl, ↓reduceIte]

/-- Below the steps of `g`, the key list of `f ⊗ g` is that of `g` shifted past `f`. -/
theorem treeKeyList_tensor_of_lt {u v u' v' : List (Fin R.letters)} (f : Expr R.signature u v)
    (g : Expr R.signature u' v') {j : ℕ} (h : j < R.treeStepCount g) :
    R.treeKeyList (Expr.tensor f g) j = (R.treeKeyList g j).map (· + (1 + Expr.arity f)) := by
  simp only [treeKeyList, h, ↓reduceIte]

/-- Past the steps of `g`, the key list of `f ⊗ g` is that of `f` shifted by one. -/
theorem treeKeyList_tensor_of_le {u v u' v' : List (Fin R.letters)} (f : Expr R.signature u v)
    (g : Expr R.signature u' v') {j : ℕ} (h1 : R.treeStepCount g ≤ j)
    (h2 : j < R.treeStepCount g + R.treeStepCount f) :
    R.treeKeyList (Expr.tensor f g) j = (R.treeKeyList f (j - R.treeStepCount g)).map (· + 1) := by
  simp only [treeKeyList, show ¬ j < R.treeStepCount g by omega, h2, ↓reduceIte]

/-- At the final step, the key list of `f ⊗ g` is `[0, 1, 1 + arity f]`. -/
theorem treeKeyList_tensor_check {u v u' v' : List (Fin R.letters)} (f : Expr R.signature u v)
    (g : Expr R.signature u' v') :
    R.treeKeyList (Expr.tensor f g) (R.treeStepCount g + R.treeStepCount f) = [0, 1, 1 + Expr.arity f] := by
  simp only [treeKeyList, show ¬ R.treeStepCount g + R.treeStepCount f < R.treeStepCount g by omega, lt_irrefl,
    ↓reduceIte]

/-- **The key positions lie in the word of codes.** -/
theorem treeKeyList_lt : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v) (j p : ℕ),
    p ∈ R.treeKeyList e j → p < Expr.arity e
  | _, _, .coupon _, _, p, h => by
    simp only [treeKeyList, List.mem_singleton] at h
    subst h
    exact Nat.one_pos
  | _, _, .id _, _, _, h => by simp [treeKeyList] at h
  | _, _, .read _, _, p, h => by
    simp only [treeKeyList, List.mem_cons, List.not_mem_nil, or_false] at h
    simp only [Expr.arity]
    omega
  | _, _, .comp s L, j, p, h => by
    simp only [treeKeyList] at h
    simp only [Expr.arity]
    split_ifs at h
    · obtain ⟨p', hp', rfl⟩ := List.mem_map.mp h
      have := treeKeyList_lt s j p' hp'
      omega
    · have := R.arity_pos s
      simp only [List.mem_cons, List.mem_map, List.mem_range] at h
      rcases h with rfl | rfl | ⟨i, hi, rfl⟩ <;> omega
  | _, _, .tensor f g, j, p, h => by
    simp only [treeKeyList] at h
    simp only [Expr.arity]
    split_ifs at h
    · obtain ⟨p', hp', rfl⟩ := List.mem_map.mp h
      have := treeKeyList_lt g j p' hp'
      omega
    · obtain ⟨p', hp', rfl⟩ := List.mem_map.mp h
      have := treeKeyList_lt f _ p' hp'
      omega
    · have := R.arity_pos f
      have := R.arity_pos g
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      omega

/-- Casting keeps the arity. -/
theorem arity_cast {u u' v : List (Fin R.letters)} (hu : u = u') (X : Expr R.signature u v) :
    Expr.arity (hu ▸ X) = Expr.arity X := by
  subst hu
  rfl

/-- Casting keeps the key lists. -/
theorem treeKeyList_cast {u u' v : List (Fin R.letters)} (hu : u = u') (X : Expr R.signature u v) (j : ℕ) :
    R.treeKeyList (hu ▸ X) j = R.treeKeyList X j := by
  subst hu
  rfl

/-- Casting keeps the moved state. -/
theorem treeMove_cast_x {u u' v : List (Fin R.letters)} (hu : u = u') (X : Expr R.signature u v) (j : ℕ) :
    (R.treeMove (hu ▸ X) j).x = (R.treeMove X j).x := by
  subst hu
  rfl

/-- Past its steps, the part of a composite is the whole composite. -/
theorem treePart_comp_of_gt {u v' v : List (Fin R.letters)} (s : Expr R.signature u v') (L : Expr R.signature v' v)
    {j : ℕ} (h : R.treeStepCount s < j) : R.treePart (Expr.comp s L) j = ⟨v, Expr.comp s L, id⟩ := by
  simp only [treePart, show ¬ j ≤ R.treeStepCount s by omega, ↓reduceIte]

/-- Past its steps, the part of a tensor product is the whole tensor product. -/
theorem treePart_tensor_of_gt {vf vg : List (Fin R.letters)} (f : Expr R.signature [] vf)
    (g : Expr R.signature [] vg) {j : ℕ} (h : R.treeStepCount g + R.treeStepCount f < j) :
    R.treePart (Expr.tensor f g) j = ⟨vf ++ vg, Expr.tensor f g, id⟩ := by
  simp only [treePart, show ¬ j < R.treeStepCount g by omega,
    show ¬ j ≤ R.treeStepCount g + R.treeStepCount f by omega, ↓reduceIte]

open Bend

/-- **A key of a flat tree state has at most eight positions**: a layer has at most six labels. -/
theorem length_treeKeyList_le {v : List (Fin R.letters)} {e : Expr R.signature [] v} (he : IsFlatTreeState e) :
    ∀ j, (R.treeKeyList e j).length ≤ 8 := by
  induction he with
  | state k h =>
    intro j
    rw [R.treeKeyList_cast h]
    simp [treeKeyList]
  | insert s k h _ ih =>
    intro j
    simp only [treeKeyList]
    split_ifs
    · rw [List.length_map]
      exact ih j
    · simp only [List.length_cons, List.length_map, List.length_range, Expr.arity, R.arity_cast h]
      omega
  | read s _ ih =>
    intro j
    simp only [treeKeyList]
    split_ifs
    · rw [List.length_map]
      exact ih j
    · simp only [List.length_cons, List.length_map, List.length_range, Expr.arity]
      omega
  | juxtapose s s' _ _ ih ih' =>
    intro j
    simp only [treeKeyList]
    split_ifs
    · rw [List.length_map]
      exact ih' j
    · rw [List.length_map]
      exact ih _
    · simp

/-- **The window of a move of a flat tree state** is empty or one letter: a coupon on the empty word, a reader on one
letter, a check on the empty word. -/
theorem treeMove_window {v : List (Fin R.letters)} {e : Expr R.signature [] v} (he : IsFlatTreeState e) :
    ∀ j < R.treeStepCount e, (R.treeMove e j).x = [] ∨ ∃ a, (R.treeMove e j).x = [a] := by
  induction he with
  | state k h =>
    intro j _
    rw [R.treeMove_cast_x h]
    exact Or.inl h
  | insert s k h _ ih =>
    intro j hj
    change j < R.treeStepCount s + 1 at hj
    rcases Nat.lt_or_ge j (R.treeStepCount s) with hlt | hge
    · rw [R.treeMove_comp_of_lt s _ hlt]
      exact ih j hlt
    · rw [show j = R.treeStepCount s by omega, R.treeMove_comp_count]
      exact Or.inl rfl
  | @read l r a s _ ih =>
    intro j hj
    change j < R.treeStepCount s + 1 at hj
    rcases Nat.lt_or_ge j (R.treeStepCount s) with hlt | hge
    · rw [R.treeMove_comp_of_lt s _ hlt]
      exact ih j hlt
    · rw [show j = R.treeStepCount s by omega, R.treeMove_comp_count]
      exact Or.inr ⟨a, rfl⟩
  | juxtapose s s' _ _ ih ih' =>
    intro j hj
    change j < R.treeStepCount s' + R.treeStepCount s + 1 at hj
    rcases Nat.lt_or_ge j (R.treeStepCount s') with h1 | h1
    · rw [R.treeMove_tensor_of_lt s s' h1]
      exact ih' j h1
    · rcases Nat.lt_or_ge j (R.treeStepCount s' + R.treeStepCount s) with h2 | h2
      · rw [R.treeMove_tensor_of_le s s' h1 h2]
        exact ih _ (by omega)
      · rw [show j = R.treeStepCount s' + R.treeStepCount s by omega, R.treeMove_tensor_check]
        exact Or.inl rfl

/-- The keys of a composite after a state whose keys cover its positions cover its positions. -/
theorem treeKeyList_cover_comp {u v' v : List (Fin R.letters)} (s : Expr R.signature u v')
    (L : Expr R.signature v' v) (hs : ∀ p < Expr.arity s, ∃ j < R.treeStepCount s, p ∈ R.treeKeyList s j) :
    ∀ p < Expr.arity (Expr.comp s L), ∃ j < R.treeStepCount (Expr.comp s L), p ∈ R.treeKeyList (Expr.comp s L) j := by
  intro p hp
  change p < 1 + Expr.arity s + Expr.arity L at hp
  have hcount : R.treeStepCount (Expr.comp s L) = R.treeStepCount s + 1 := rfl
  rcases Nat.lt_or_ge p 1 with h0 | h0
  · refine ⟨R.treeStepCount s, by rw [hcount]; omega, ?_⟩
    rw [R.treeKeyList_comp_count, show p = 0 by omega]
    simp
  · rcases Nat.lt_or_ge p (1 + Expr.arity s) with h1 | h1
    · obtain ⟨j, hj, hmem⟩ := hs (p - 1) (by omega)
      refine ⟨j, by rw [hcount]; omega, ?_⟩
      rw [R.treeKeyList_comp_of_lt s L hj]
      exact List.mem_map.mpr ⟨p - 1, hmem, by omega⟩
    · refine ⟨R.treeStepCount s, by rw [hcount]; omega, ?_⟩
      rw [R.treeKeyList_comp_count]
      simp only [List.mem_cons, List.mem_map, List.mem_range]
      exact Or.inr (Or.inr ⟨p - (1 + Expr.arity s), by omega, by omega⟩)

/-- The keys of a juxtaposition of parts whose keys cover their positions cover its positions. -/
theorem treeKeyList_cover_tensor {u v u' v' : List (Fin R.letters)} (f : Expr R.signature u v)
    (g : Expr R.signature u' v') (hf : ∀ p < Expr.arity f, ∃ j < R.treeStepCount f, p ∈ R.treeKeyList f j)
    (hg : ∀ p < Expr.arity g, ∃ j < R.treeStepCount g, p ∈ R.treeKeyList g j) :
    ∀ p < Expr.arity (Expr.tensor f g),
      ∃ j < R.treeStepCount (Expr.tensor f g), p ∈ R.treeKeyList (Expr.tensor f g) j := by
  intro p hp
  change p < 1 + Expr.arity f + Expr.arity g at hp
  have hcount : R.treeStepCount (Expr.tensor f g) = R.treeStepCount g + R.treeStepCount f + 1 := rfl
  rcases Nat.lt_or_ge p 1 with h0 | h0
  · refine ⟨R.treeStepCount g + R.treeStepCount f, by rw [hcount]; omega, ?_⟩
    rw [R.treeKeyList_tensor_check, show p = 0 by omega]
    simp
  · rcases Nat.lt_or_ge p (1 + Expr.arity f) with h1 | h1
    · obtain ⟨j, hj, hmem⟩ := hf (p - 1) (by omega)
      refine ⟨R.treeStepCount g + j, by rw [hcount]; omega, ?_⟩
      rw [R.treeKeyList_tensor_of_le f g (by omega) (by omega),
        show R.treeStepCount g + j - R.treeStepCount g = j by omega]
      exact List.mem_map.mpr ⟨p - 1, hmem, by omega⟩
    · obtain ⟨j, hj, hmem⟩ := hg (p - (1 + Expr.arity f)) (by omega)
      refine ⟨j, by rw [hcount]; omega, ?_⟩
      rw [R.treeKeyList_tensor_of_lt f g hj]
      exact List.mem_map.mpr ⟨p - (1 + Expr.arity f), hmem, by omega⟩

/-- **The keys of a flat tree state cover its positions.** -/
theorem treeKeyList_cover {v : List (Fin R.letters)} {e : Expr R.signature [] v} (he : IsFlatTreeState e) :
    ∀ p < Expr.arity e, ∃ j < R.treeStepCount e, p ∈ R.treeKeyList e j := by
  induction he with
  | state k h =>
    have key : ∀ {u' : List (Fin R.letters)} (hu : R.signature.input k = u') (p : ℕ),
        p < Expr.arity (hu ▸ Expr.coupon k : Expr R.signature u' (R.signature.output k)) →
        ∃ j < R.treeStepCount (hu ▸ Expr.coupon k : Expr R.signature u' (R.signature.output k)),
          p ∈ R.treeKeyList (hu ▸ Expr.coupon k : Expr R.signature u' (R.signature.output k)) j := by
      intro u' hu p hp
      subst hu
      refine ⟨0, Nat.one_pos, ?_⟩
      change p < 1 at hp
      rw [show p = 0 by omega]
      exact List.mem_singleton_self 0
    exact key h
  | insert s k h _ ih => exact R.treeKeyList_cover_comp s _ ih
  | read s _ ih => exact R.treeKeyList_cover_comp s _ ih
  | juxtapose s s' _ _ ih ih' => exact R.treeKeyList_cover_tensor s s' ih ih'

/-! ### Agreement of labellings at positions -/

section Agree

variable {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d)

/-- **Two labellings agree at the positions of a list**: their codes there are equal. -/
def AgreeAt {u v : List (Fin R.letters)} (e : Expr R.signature u v) (ℓ ℓ' : Expr.Labels R.Perms R.readerCount e)
    (S : List ℕ) : Prop :=
  ∀ p ∈ S, (Expr.encode code hr e ℓ).getD p (code 1) = (Expr.encode code hr e ℓ').getD p (code 1)

/-- Agreement at a composite restricts to the first factor. -/
theorem agreeAt_comp_left {u v' v : List (Fin R.letters)} {s : Expr R.signature u v'} {L : Expr R.signature v' v}
    {ℓ ℓ' : Expr.Labels R.Perms R.readerCount (Expr.comp s L)} {S : List ℕ} (hS : ∀ p ∈ S, p < Expr.arity s)
    (h : R.AgreeAt code hr (Expr.comp s L) ℓ ℓ' (S.map (· + 1))) : R.AgreeAt code hr s ℓ.2.1 ℓ'.2.1 S := by
  intro p hp
  have e := h (p + 1) (List.mem_map.mpr ⟨p, hp, rfl⟩)
  have h1 : p < (Expr.encode code hr s ℓ.2.1).length := by rw [Expr.length_encode]; exact hS p hp
  have h2 : p < (Expr.encode code hr s ℓ'.2.1).length := by rw [Expr.length_encode]; exact hS p hp
  change (code ℓ.1 :: (Expr.encode code hr s ℓ.2.1 ++ Expr.encode code hr L ℓ.2.2)).getD (p + 1) (code 1) =
    (code ℓ'.1 :: (Expr.encode code hr s ℓ'.2.1 ++ Expr.encode code hr L ℓ'.2.2)).getD (p + 1) (code 1) at e
  rwa [getD_cons_append_succ _ _ _ _ h1, getD_cons_append_succ _ _ _ _ h2] at e

/-- Agreement at a composite restricts to the second factor. -/
theorem agreeAt_comp_right {u v' v : List (Fin R.letters)} {s : Expr R.signature u v'} {L : Expr R.signature v' v}
    {ℓ ℓ' : Expr.Labels R.Perms R.readerCount (Expr.comp s L)} {S : List ℕ}
    (h : R.AgreeAt code hr (Expr.comp s L) ℓ ℓ' (S.map (· + (1 + Expr.arity s)))) :
    R.AgreeAt code hr L ℓ.2.2 ℓ'.2.2 S := by
  intro p hp
  have e := h (p + (1 + Expr.arity s)) (List.mem_map.mpr ⟨p, hp, rfl⟩)
  change (code ℓ.1 :: (Expr.encode code hr s ℓ.2.1 ++ Expr.encode code hr L ℓ.2.2)).getD (p + (1 + Expr.arity s))
      (code 1) = (code ℓ'.1 :: (Expr.encode code hr s ℓ'.2.1 ++ Expr.encode code hr L ℓ'.2.2)).getD
      (p + (1 + Expr.arity s)) (code 1) at e
  rwa [getD_cons_append_shift _ _ _ _ _ (Expr.length_encode code hr s ℓ.2.1),
    getD_cons_append_shift _ _ _ _ _ (Expr.length_encode code hr s ℓ'.2.1)] at e

/-- Agreement at a tensor product restricts to the first factor. -/
theorem agreeAt_tensor_left {u v u' v' : List (Fin R.letters)} {f : Expr R.signature u v} {g : Expr R.signature u' v'}
    {ℓ ℓ' : Expr.Labels R.Perms R.readerCount (Expr.tensor f g)} {S : List ℕ} (hS : ∀ p ∈ S, p < Expr.arity f)
    (h : R.AgreeAt code hr (Expr.tensor f g) ℓ ℓ' (S.map (· + 1))) : R.AgreeAt code hr f ℓ.2.1 ℓ'.2.1 S := by
  intro p hp
  have e := h (p + 1) (List.mem_map.mpr ⟨p, hp, rfl⟩)
  have h1 : p < (Expr.encode code hr f ℓ.2.1).length := by rw [Expr.length_encode]; exact hS p hp
  have h2 : p < (Expr.encode code hr f ℓ'.2.1).length := by rw [Expr.length_encode]; exact hS p hp
  change (code ℓ.1 :: (Expr.encode code hr f ℓ.2.1 ++ Expr.encode code hr g ℓ.2.2)).getD (p + 1) (code 1) =
    (code ℓ'.1 :: (Expr.encode code hr f ℓ'.2.1 ++ Expr.encode code hr g ℓ'.2.2)).getD (p + 1) (code 1) at e
  rwa [getD_cons_append_succ _ _ _ _ h1, getD_cons_append_succ _ _ _ _ h2] at e

/-- Agreement at a tensor product restricts to the second factor. -/
theorem agreeAt_tensor_right {u v u' v' : List (Fin R.letters)} {f : Expr R.signature u v} {g : Expr R.signature u' v'}
    {ℓ ℓ' : Expr.Labels R.Perms R.readerCount (Expr.tensor f g)} {S : List ℕ}
    (h : R.AgreeAt code hr (Expr.tensor f g) ℓ ℓ' (S.map (· + (1 + Expr.arity f)))) :
    R.AgreeAt code hr g ℓ.2.2 ℓ'.2.2 S := by
  intro p hp
  have e := h (p + (1 + Expr.arity f)) (List.mem_map.mpr ⟨p, hp, rfl⟩)
  change (code ℓ.1 :: (Expr.encode code hr f ℓ.2.1 ++ Expr.encode code hr g ℓ.2.2)).getD (p + (1 + Expr.arity f))
      (code 1) = (code ℓ'.1 :: (Expr.encode code hr f ℓ'.2.1 ++ Expr.encode code hr g ℓ'.2.2)).getD
      (p + (1 + Expr.arity f)) (code 1) at e
  rwa [getD_cons_append_shift _ _ _ _ _ (Expr.length_encode code hr f ℓ.2.1),
    getD_cons_append_shift _ _ _ _ _ (Expr.length_encode code hr f ℓ'.2.1)] at e

/-- Labellings agreeing at every position are equal. -/
theorem eq_of_agreeAt_range {u v : List (Fin R.letters)} (e : Expr R.signature u v)
    {ℓ ℓ' : Expr.Labels R.Perms R.readerCount e} (h : R.AgreeAt code hr e ℓ ℓ' (List.range (Expr.arity e))) :
    ℓ = ℓ' :=
  R.encode_inj code hr e (eq_of_getD_eq (code 1) (by rw [Expr.length_encode, Expr.length_encode])
    fun p hp => h p (List.mem_range.mpr (by rwa [Expr.length_encode] at hp)))

/-- Labellings agreeing at the first position have the same top label. -/
theorem topLabel_eq_of_agreeAt {u v : List (Fin R.letters)} {e : Expr R.signature u v}
    {ℓ ℓ' : Expr.Labels R.Perms R.readerCount e} {S : List ℕ} (h : R.AgreeAt code hr e ℓ ℓ' S) (h0 : 0 ∈ S) :
    R.topLabel e ℓ = R.topLabel e ℓ' :=
  R.topLabel_eq_of_getD_zero code hr (h 0 h0)

/-- Labellings of a composite agreeing at the second position have the same top label of the state. -/
theorem topLabel_left_eq_of_agreeAt {u v' v : List (Fin R.letters)} {s : Expr R.signature u v'}
    {L : Expr R.signature v' v} {ℓ ℓ' : Expr.Labels R.Perms R.readerCount (Expr.comp s L)} {S : List ℕ}
    (h : R.AgreeAt code hr (Expr.comp s L) ℓ ℓ' S) (h1 : 1 ∈ S) : R.topLabel s ℓ.2.1 = R.topLabel s ℓ'.2.1 := by
  have h' := R.agreeAt_comp_left code hr (S := [0]) (fun p hp => by
    rw [List.mem_singleton] at hp
    subst hp
    exact R.arity_pos s) (fun p hp => h p (by
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hp
      subst hp
      exact h1))
  exact R.topLabel_eq_of_agreeAt code hr h' (List.mem_singleton_self 0)

/-- Labellings of a composite agreeing after the state have the same top label of the layer. -/
theorem topLabel_right_eq_of_agreeAt {u v' v : List (Fin R.letters)} {s : Expr R.signature u v'}
    {L : Expr R.signature v' v} {ℓ ℓ' : Expr.Labels R.Perms R.readerCount (Expr.comp s L)} {S : List ℕ}
    (h : R.AgreeAt code hr (Expr.comp s L) ℓ ℓ' S) (h1 : 1 + Expr.arity s ∈ S) :
    R.topLabel L ℓ.2.2 = R.topLabel L ℓ'.2.2 := by
  have h' := R.agreeAt_comp_right code hr (S := [0]) (fun p hp => h p (by
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hp
      subst hp
      simpa only [Nat.zero_add] using h1))
  exact R.topLabel_eq_of_agreeAt code hr h' (List.mem_singleton_self 0)

/-- Labellings of a juxtaposition agreeing at the second position have the same top label of the left part. -/
theorem topLabel_tensor_left_eq_of_agreeAt {u v u' v' : List (Fin R.letters)} {f : Expr R.signature u v}
    {g : Expr R.signature u' v'} {ℓ ℓ' : Expr.Labels R.Perms R.readerCount (Expr.tensor f g)} {S : List ℕ}
    (h : R.AgreeAt code hr (Expr.tensor f g) ℓ ℓ' S) (h1 : 1 ∈ S) : R.topLabel f ℓ.2.1 = R.topLabel f ℓ'.2.1 := by
  have h' := R.agreeAt_tensor_left code hr (S := [0]) (fun p hp => by
    rw [List.mem_singleton] at hp
    subst hp
    exact R.arity_pos f) (fun p hp => h p (by
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hp
      subst hp
      exact h1))
  exact R.topLabel_eq_of_agreeAt code hr h' (List.mem_singleton_self 0)

/-- Labellings of a juxtaposition agreeing after the left part have the same top label of the right part. -/
theorem topLabel_tensor_right_eq_of_agreeAt {u v u' v' : List (Fin R.letters)} {f : Expr R.signature u v}
    {g : Expr R.signature u' v'} {ℓ ℓ' : Expr.Labels R.Perms R.readerCount (Expr.tensor f g)} {S : List ℕ}
    (h : R.AgreeAt code hr (Expr.tensor f g) ℓ ℓ' S) (h1 : 1 + Expr.arity f ∈ S) :
    R.topLabel g ℓ.2.2 = R.topLabel g ℓ'.2.2 := by
  have h' := R.agreeAt_tensor_right code hr (S := [0]) (fun p hp => h p (by
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hp
      subst hp
      simpa only [Nat.zero_add] using h1))
  exact R.topLabel_eq_of_agreeAt code hr h' (List.mem_singleton_self 0)

/-- **The keys of a flat tree state read every label**: labellings agreeing at the keys of all steps are equal. -/
theorem eq_of_agreeAt_treeKeyList {v : List (Fin R.letters)} {e : Expr R.signature [] v} (he : IsFlatTreeState e) :
    ∀ ℓ ℓ' : Expr.Labels R.Perms R.readerCount e,
      (∀ j < R.treeStepCount e, R.AgreeAt code hr e ℓ ℓ' (R.treeKeyList e j)) → ℓ = ℓ' := fun ℓ ℓ' H =>
  R.eq_of_agreeAt_range code hr e fun p hp => by
    obtain ⟨j, hj, hmem⟩ := R.treeKeyList_cover he p (List.mem_range.mp hp)
    exact H j hj p hmem

/-! ### A move reads only its key -/

/-- The moves of a composite after a state whose moves read only their keys read only their keys. -/
theorem treeMove_local_comp {u v' v : List (Fin R.letters)} (s : Expr R.signature u v') (L : Expr R.signature v' v)
    (hs : ∀ j < R.treeStepCount s, ∀ ℓ ℓ' : Expr.Labels R.Perms R.readerCount s,
      R.AgreeAt code hr s ℓ ℓ' (R.treeKeyList s j) →
        (R.treeMove s j).labX ℓ = (R.treeMove s j).labX ℓ' ∧
          ((R.treeMove s j).cond ℓ ↔ (R.treeMove s j).cond ℓ')) :
    ∀ j < R.treeStepCount (Expr.comp s L), ∀ ℓ ℓ' : Expr.Labels R.Perms R.readerCount (Expr.comp s L),
      R.AgreeAt code hr _ ℓ ℓ' (R.treeKeyList (Expr.comp s L) j) →
        (R.treeMove (Expr.comp s L) j).labX ℓ = (R.treeMove (Expr.comp s L) j).labX ℓ' ∧
          ((R.treeMove (Expr.comp s L) j).cond ℓ ↔ (R.treeMove (Expr.comp s L) j).cond ℓ') := by
  intro j hj ℓ ℓ' H
  rcases Nat.lt_or_ge j (R.treeStepCount s) with hlt | hge
  · rw [R.treeKeyList_comp_of_lt s L hlt] at H
    rw [R.treeMove_comp_of_lt s L hlt]
    exact hs j hlt ℓ.2.1 ℓ'.2.1 (R.agreeAt_comp_left code hr (fun p hp => R.treeKeyList_lt s j p hp) H)
  · have hj' : j = R.treeStepCount s := by change j < R.treeStepCount s + 1 at hj; omega
    subst hj'
    rw [R.treeKeyList_comp_count] at H
    rw [R.treeMove_comp_count]
    have h1 : R.topLabel (Expr.comp s L) ℓ = R.topLabel (Expr.comp s L) ℓ' :=
      R.topLabel_eq_of_agreeAt code hr H (by simp)
    have h2 : R.topLabel s ℓ.2.1 = R.topLabel s ℓ'.2.1 := R.topLabel_left_eq_of_agreeAt code hr H (by simp)
    have h3 : ℓ.2.2 = ℓ'.2.2 := R.eq_of_agreeAt_range code hr L (R.agreeAt_comp_right code hr fun p hp => H p (by
      simp only [List.mem_cons]
      exact Or.inr (Or.inr hp)))
    have e : ((ℓ.1, R.topLabel s ℓ.2.1, ℓ.2.2) : R.Perms × R.Perms × Expr.Labels R.Perms R.readerCount L) =
        (ℓ'.1, R.topLabel s ℓ'.2.1, ℓ'.2.2) := by
      change ℓ.1 = ℓ'.1 at h1
      rw [h1, h2, h3]
    show (R.layerMoveCore L).labX (ℓ.1, R.topLabel s ℓ.2.1, ℓ.2.2) =
        (R.layerMoveCore L).labX (ℓ'.1, R.topLabel s ℓ'.2.1, ℓ'.2.2) ∧
      ((R.layerMoveCore L).cond (ℓ.1, R.topLabel s ℓ.2.1, ℓ.2.2) ↔
        (R.layerMoveCore L).cond (ℓ'.1, R.topLabel s ℓ'.2.1, ℓ'.2.2))
    rw [e]
    exact ⟨rfl, Iff.rfl⟩

/-- The moves of a juxtaposition of states whose moves read only their keys read only their keys. -/
theorem treeMove_local_tensor {vf vg : List (Fin R.letters)} (f : Expr R.signature [] vf)
    (g : Expr R.signature [] vg)
    (hf : ∀ j < R.treeStepCount f, ∀ ℓ ℓ' : Expr.Labels R.Perms R.readerCount f,
      R.AgreeAt code hr f ℓ ℓ' (R.treeKeyList f j) →
        (R.treeMove f j).labX ℓ = (R.treeMove f j).labX ℓ' ∧
          ((R.treeMove f j).cond ℓ ↔ (R.treeMove f j).cond ℓ'))
    (hg : ∀ j < R.treeStepCount g, ∀ ℓ ℓ' : Expr.Labels R.Perms R.readerCount g,
      R.AgreeAt code hr g ℓ ℓ' (R.treeKeyList g j) →
        (R.treeMove g j).labX ℓ = (R.treeMove g j).labX ℓ' ∧
          ((R.treeMove g j).cond ℓ ↔ (R.treeMove g j).cond ℓ')) :
    ∀ j < R.treeStepCount (Expr.tensor f g), ∀ ℓ ℓ' : Expr.Labels R.Perms R.readerCount (Expr.tensor f g),
      R.AgreeAt code hr _ ℓ ℓ' (R.treeKeyList (Expr.tensor f g) j) →
        (R.treeMove (Expr.tensor f g) j).labX ℓ = (R.treeMove (Expr.tensor f g) j).labX ℓ' ∧
          ((R.treeMove (Expr.tensor f g) j).cond ℓ ↔ (R.treeMove (Expr.tensor f g) j).cond ℓ') := by
  intro j hj ℓ ℓ' H
  change j < R.treeStepCount g + R.treeStepCount f + 1 at hj
  rcases Nat.lt_or_ge j (R.treeStepCount g) with h1 | h1
  · rw [R.treeKeyList_tensor_of_lt f g h1] at H
    rw [R.treeMove_tensor_of_lt f g h1]
    exact hg j h1 ℓ.2.2 ℓ'.2.2 (R.agreeAt_tensor_right code hr H)
  · rcases Nat.lt_or_ge j (R.treeStepCount g + R.treeStepCount f) with h2 | h2
    · rw [R.treeKeyList_tensor_of_le f g h1 h2] at H
      rw [R.treeMove_tensor_of_le f g h1 h2]
      exact hf _ (by omega) ℓ.2.1 ℓ'.2.1
        (R.agreeAt_tensor_left code hr (fun p hp => R.treeKeyList_lt f _ p hp) H)
    · have hj' : j = R.treeStepCount g + R.treeStepCount f := by omega
      subst hj'
      rw [R.treeKeyList_tensor_check] at H
      rw [R.treeMove_tensor_check]
      have h0 : R.topLabel (Expr.tensor f g) ℓ = R.topLabel (Expr.tensor f g) ℓ' :=
        R.topLabel_eq_of_agreeAt code hr H (by simp)
      have hft : R.topLabel f ℓ.2.1 = R.topLabel f ℓ'.2.1 := R.topLabel_tensor_left_eq_of_agreeAt code hr H (by simp)
      have hgt : R.topLabel g ℓ.2.2 = R.topLabel g ℓ'.2.2 :=
        R.topLabel_tensor_right_eq_of_agreeAt code hr H (by simp)
      refine ⟨rfl, ?_⟩
      change ℓ.1 = ℓ'.1 at h0
      show R.topLabel f ℓ.2.1 * R.topLabel g ℓ.2.2 = ℓ.1 ↔ R.topLabel f ℓ'.2.1 * R.topLabel g ℓ'.2.2 = ℓ'.1
      rw [h0, hft, hgt]

/-- **A move of a flat tree state reads only its key**: labellings agreeing at the key of a step have the same labels
of the map of the move and the same conditions. -/
theorem treeMove_local {v : List (Fin R.letters)} {e : Expr R.signature [] v} (he : IsFlatTreeState e) :
    ∀ j < R.treeStepCount e, ∀ ℓ ℓ' : Expr.Labels R.Perms R.readerCount e,
      R.AgreeAt code hr e ℓ ℓ' (R.treeKeyList e j) →
        (R.treeMove e j).labX ℓ = (R.treeMove e j).labX ℓ' ∧ ((R.treeMove e j).cond ℓ ↔ (R.treeMove e j).cond ℓ') := by
  induction he with
  | state k h =>
    have key : ∀ {u' : List (Fin R.letters)} (hu : R.signature.input k = u'),
        ∀ j < R.treeStepCount (hu ▸ Expr.coupon k : Expr R.signature u' (R.signature.output k)),
        ∀ ℓ ℓ' : Expr.Labels R.Perms R.readerCount
          (hu ▸ Expr.coupon k : Expr R.signature u' (R.signature.output k)),
        R.AgreeAt code hr _ ℓ ℓ'
            (R.treeKeyList (hu ▸ Expr.coupon k : Expr R.signature u' (R.signature.output k)) j) →
          (R.treeMove (hu ▸ Expr.coupon k : Expr R.signature u' (R.signature.output k)) j).labX ℓ =
              (R.treeMove (hu ▸ Expr.coupon k : Expr R.signature u' (R.signature.output k)) j).labX ℓ' ∧
            ((R.treeMove (hu ▸ Expr.coupon k : Expr R.signature u' (R.signature.output k)) j).cond ℓ ↔
              (R.treeMove (hu ▸ Expr.coupon k : Expr R.signature u' (R.signature.output k)) j).cond ℓ') := by
      intro u' hu j _ ℓ ℓ' H
      subst hu
      exact ⟨R.topLabel_eq_of_agreeAt code hr H (List.mem_singleton_self 0), Iff.rfl⟩
    exact key h
  | insert s k h _ ih => exact R.treeMove_local_comp code hr s _ ih
  | read s _ ih => exact R.treeMove_local_comp code hr s _ ih
  | juxtapose s s' _ _ ih ih' => exact R.treeMove_local_tensor code hr s s' ih ih'

/-! ### A partial tree reads only the keys of the earlier steps -/

/-- The partial trees of a composite after a state whose partial trees read only the earlier keys read only the
earlier keys. -/
theorem treePart_local_comp {u v' v : List (Fin R.letters)} (s : Expr R.signature u v') (L : Expr R.signature v' v)
    (hs : ∀ j (ℓ ℓ' : Expr.Labels R.Perms R.readerCount s),
      (∀ j' < j, j' < R.treeStepCount s → R.AgreeAt code hr s ℓ ℓ' (R.treeKeyList s j')) →
        (R.treePart s j).lab ℓ = (R.treePart s j).lab ℓ')
    (hcov : ∀ ℓ ℓ' : Expr.Labels R.Perms R.readerCount (Expr.comp s L),
      (∀ j < R.treeStepCount (Expr.comp s L), R.AgreeAt code hr _ ℓ ℓ' (R.treeKeyList (Expr.comp s L) j)) →
        ℓ = ℓ') :
    ∀ j (ℓ ℓ' : Expr.Labels R.Perms R.readerCount (Expr.comp s L)),
      (∀ j' < j, j' < R.treeStepCount (Expr.comp s L) →
        R.AgreeAt code hr _ ℓ ℓ' (R.treeKeyList (Expr.comp s L) j')) →
        (R.treePart (Expr.comp s L) j).lab ℓ = (R.treePart (Expr.comp s L) j).lab ℓ' := by
  intro j ℓ ℓ' H
  rcases Nat.lt_or_ge (R.treeStepCount s) j with hlt | hle
  · rw [R.treePart_comp_of_gt s L hlt]
    exact hcov ℓ ℓ' fun j' hj' => H j' (by change j' < R.treeStepCount s + 1 at hj'; omega) hj'
  · rw [R.treePart_comp_of_le s L hle]
    exact hs j ℓ.2.1 ℓ'.2.1 fun j' hj' hj's => by
      have h := H j' hj' (Nat.lt_succ_of_lt hj's)
      rw [R.treeKeyList_comp_of_lt s L hj's] at h
      exact R.agreeAt_comp_left code hr (fun p hp => R.treeKeyList_lt s j' p hp) h

/-- The partial trees of a juxtaposition of states whose partial trees read only the earlier keys read only the
earlier keys. -/
theorem treePart_local_tensor {vf vg : List (Fin R.letters)} (f : Expr R.signature [] vf)
    (g : Expr R.signature [] vg)
    (hf : ∀ j (ℓ ℓ' : Expr.Labels R.Perms R.readerCount f),
      (∀ j' < j, j' < R.treeStepCount f → R.AgreeAt code hr f ℓ ℓ' (R.treeKeyList f j')) →
        (R.treePart f j).lab ℓ = (R.treePart f j).lab ℓ')
    (hg : ∀ j (ℓ ℓ' : Expr.Labels R.Perms R.readerCount g),
      (∀ j' < j, j' < R.treeStepCount g → R.AgreeAt code hr g ℓ ℓ' (R.treeKeyList g j')) →
        (R.treePart g j).lab ℓ = (R.treePart g j).lab ℓ')
    (hcovg : ∀ ℓ ℓ' : Expr.Labels R.Perms R.readerCount g,
      (∀ j < R.treeStepCount g, R.AgreeAt code hr g ℓ ℓ' (R.treeKeyList g j)) → ℓ = ℓ')
    (hcov : ∀ ℓ ℓ' : Expr.Labels R.Perms R.readerCount (Expr.tensor f g),
      (∀ j < R.treeStepCount (Expr.tensor f g), R.AgreeAt code hr _ ℓ ℓ' (R.treeKeyList (Expr.tensor f g) j)) →
        ℓ = ℓ') :
    ∀ j (ℓ ℓ' : Expr.Labels R.Perms R.readerCount (Expr.tensor f g)),
      (∀ j' < j, j' < R.treeStepCount (Expr.tensor f g) →
        R.AgreeAt code hr _ ℓ ℓ' (R.treeKeyList (Expr.tensor f g) j')) →
        (R.treePart (Expr.tensor f g) j).lab ℓ = (R.treePart (Expr.tensor f g) j).lab ℓ' := by
  intro j ℓ ℓ' H
  have hcount : R.treeStepCount (Expr.tensor f g) = R.treeStepCount g + R.treeStepCount f + 1 := rfl
  rcases Nat.lt_or_ge j (R.treeStepCount g) with h1 | h1
  · rw [R.treePart_tensor_of_lt f g h1]
    have e := hg j ℓ.2.2 ℓ'.2.2 fun j' hj' hj'g => by
      have h := H j' hj' (by rw [hcount]; omega)
      rw [R.treeKeyList_tensor_of_lt f g hj'g] at h
      exact R.agreeAt_tensor_right code hr h
    show (R.topLabel (R.treePart g j).P ((R.treePart g j).lab ℓ.2.2), (1 : R.Perms), (R.treePart g j).lab ℓ.2.2) =
      (R.topLabel (R.treePart g j).P ((R.treePart g j).lab ℓ'.2.2), (1 : R.Perms), (R.treePart g j).lab ℓ'.2.2)
    rw [e]
  · rcases Nat.lt_or_ge (R.treeStepCount g + R.treeStepCount f) j with h2 | h2
    · rw [R.treePart_tensor_of_gt f g h2]
      exact hcov ℓ ℓ' fun j' hj' => H j' (by rw [hcount] at hj'; omega) hj'
    · rw [R.treePart_tensor_of_le f g h1 h2]
      have eg : ℓ.2.2 = ℓ'.2.2 := hcovg _ _ fun j' hj' => by
        have h := H j' (by omega) (by rw [hcount]; omega)
        rw [R.treeKeyList_tensor_of_lt f g hj'] at h
        exact R.agreeAt_tensor_right code hr h
      have ef := hf (j - R.treeStepCount g) ℓ.2.1 ℓ'.2.1 fun j'' hj'' hj''f => by
        have h := H (R.treeStepCount g + j'') (by omega) (by rw [hcount]; omega)
        rw [R.treeKeyList_tensor_of_le f g (by omega) (by omega),
          show R.treeStepCount g + j'' - R.treeStepCount g = j'' by omega] at h
        exact R.agreeAt_tensor_left code hr (fun p hp => R.treeKeyList_lt f j'' p hp) h
      show (R.topLabel (R.treePart f (j - R.treeStepCount g)).P
            ((R.treePart f (j - R.treeStepCount g)).lab ℓ.2.1) * R.topLabel g ℓ.2.2,
          (R.treePart f (j - R.treeStepCount g)).lab ℓ.2.1, ℓ.2.2) =
        (R.topLabel (R.treePart f (j - R.treeStepCount g)).P
            ((R.treePart f (j - R.treeStepCount g)).lab ℓ'.2.1) * R.topLabel g ℓ'.2.2,
          (R.treePart f (j - R.treeStepCount g)).lab ℓ'.2.1, ℓ'.2.2)
      rw [ef, eg]

/-- **A partial tree of a flat tree state reads only the keys of the earlier steps**: labellings agreeing at the keys
of the steps before the `j`-th have the same labels of the partial tree before it. -/
theorem treePart_local {v : List (Fin R.letters)} {e : Expr R.signature [] v} (he : IsFlatTreeState e) :
    ∀ j (ℓ ℓ' : Expr.Labels R.Perms R.readerCount e),
      (∀ j' < j, j' < R.treeStepCount e → R.AgreeAt code hr e ℓ ℓ' (R.treeKeyList e j')) →
        (R.treePart e j).lab ℓ = (R.treePart e j).lab ℓ' := by
  induction he with
  | state k h =>
    have key : ∀ {u' : List (Fin R.letters)} (hu : R.signature.input k = u') (j : ℕ)
        (ℓ ℓ' : Expr.Labels R.Perms R.readerCount
          (hu ▸ Expr.coupon k : Expr R.signature u' (R.signature.output k))),
        (∀ j' < j, j' < R.treeStepCount (hu ▸ Expr.coupon k : Expr R.signature u' (R.signature.output k)) →
          R.AgreeAt code hr _ ℓ ℓ'
            (R.treeKeyList (hu ▸ Expr.coupon k : Expr R.signature u' (R.signature.output k)) j')) →
          (R.treePart (hu ▸ Expr.coupon k : Expr R.signature u' (R.signature.output k)) j).lab ℓ =
            (R.treePart (hu ▸ Expr.coupon k : Expr R.signature u' (R.signature.output k)) j).lab ℓ' := by
      intro u' hu j ℓ ℓ' H
      subst hu
      cases j with
      | zero => rfl
      | succ j =>
        exact R.topLabel_eq_of_agreeAt code hr (H 0 (Nat.succ_pos j) Nat.one_pos) (List.mem_singleton_self 0)
    exact key h
  | insert s k h hs ih =>
    exact R.treePart_local_comp code hr s _ ih (R.eq_of_agreeAt_treeKeyList code hr (IsFlatTreeState.insert s k h hs))
  | read s hs ih =>
    exact R.treePart_local_comp code hr s _ ih (R.eq_of_agreeAt_treeKeyList code hr (IsFlatTreeState.read s hs))
  | juxtapose s s' hs hs' ih ih' =>
    exact R.treePart_local_tensor code hr s s' ih ih' (R.eq_of_agreeAt_treeKeyList code hr hs')
      (R.eq_of_agreeAt_treeKeyList code hr (IsFlatTreeState.juxtapose s s' hs hs'))

end Agree

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
