module

public import SymPlGH.Evaluation.Ordinary.Record.StrandConcrete

/-!
# One step on list states by list operations

Lemma 17.27: the symbolic step written with list operations on the stored lists:
an exchange of two entries, a map over the slots with their positions, two inserted or two removed
slots, and the replacement or addition of one arc or curve (`CState.stepL`). The parameters of a
step are finitely many entries of the stored lists. The arc of a closed curve and the second
arc of a join have no slots afterwards; their entries are cleared, so the total length of the
stored words grows by at most two letters per move. On the current slots and their arcs the
result agrees with the symbolic step (`agree_stepL`), so the list states computed this way carry
the closed curves and the constant (`value_eq_stepL`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open scoped BigOperators Matrix

namespace Strand

variable {K : Type} [CommRing K] {d : ℕ} [NeZero d] (par : Fin d → ZMod 2)
variable {m : ℕ} (T : Fin m → Matrix (Fin d) (Fin d) K)

/-- Exchange the entries at `i` and `i + 1`. -/
def swapList {α : Type} (w : List α) (i : ℕ) : List α :=
  match w[i]?, w[i + 1]? with
  | some x, some y => (w.set i y).set (i + 1) x
  | _, _ => w

/-- The entries of a list after swapping positions `i` and `i + 1`. -/
theorem getElem?_swapList {α : Type} (w : List α) {i : ℕ} (hi : i + 1 < w.length) (j : ℕ) :
    (swapList w i)[j]? = w[Equiv.swap i (i + 1) j]? := by
  have h0 : w[i]? = some w[i] := List.getElem?_eq_getElem (by omega)
  have h1 : w[i + 1]? = some w[i + 1] := List.getElem?_eq_getElem hi
  simp only [swapList, h0, h1, List.getElem?_set]
  rcases eq_or_ne j (i + 1) with rfl | hj1
  · simp [Equiv.swap_apply_right, hi, h0]
  · rcases eq_or_ne j i with rfl | hj0
    · simp [Equiv.swap_apply_left, show j < w.length by omega, h1]
    · rw [Equiv.swap_apply_of_ne_of_ne hj0 hj1]
      simp [Ne.symm hj0, Ne.symm hj1]

/-- Swapping preserves the length. -/
theorem length_swapList {α : Type} (w : List α) (i : ℕ) : (swapList w i).length = w.length := by
  unfold swapList
  split <;> simp

/-- The pair coefficient of the slot `j` (arc `x`) with the slot `i` (arc `I`). -/
def pairCoefL (i I j x : ℕ) : ZMod 2 :=
  (if i < j ∧ I < x then 1 else 0) + (if j < i ∧ x < I then 1 else 0)

/-- The coefficient of a remaining slot `k` (arc `x`) with the capped slot `i` (arc `I`). -/
def edgeCoefL (i I k x : ℕ) : ZMod 2 :=
  (if k < i ∧ x < I then 1 else 0) + (if ¬ k < i ∧ I < x then 1 else 0)

/-- The linear correction of a remaining slot `k` (arc `x`) at a cap joining two arcs. -/
def mergeCoefL (i P Q b' k x : ℕ) (sP sQ sA : ZMod 2) : ZMod 2 :=
  posCoef i P (ins2 i k) x * sP + posCoef (i + 1) Q (ins2 i k) x * (sP + sA) +
    (posCoef b' P k x + posCoef b' Q k x) * (sP + sA + sQ)

namespace CState

/-- **One step on lists.** -/
def stepL (c : CState m) : SMove m × ZMod 2 → CState m
  | (.cross i, _) =>
    let v := c.view
    if v.partner i = i + 1 then
      ((swapList c.1 i).set i ((c.1.getD (i + 1) (0, 0)).1,
          (c.1.getD (i + 1) (0, 0)).2 + (1 + v.shift (v.ids i))),
        c.2.1.set (v.ids i) (flipWord (v.mat (v.ids i)), v.shift (v.ids i)), c.2.2.1, c.2.2.2)
    else (swapList c.1 i, c.2.1, c.2.2.1, c.2.2.2)
  | (.mat i a, sA) =>
    let v := c.view
    let I := v.ids i
    (c.1.mapIdx fun j e => if j = i then e else (e.1, e.2 + sA * pairCoefL i I j e.1),
      c.2.1.set I (if i < v.partner i then v.mat I ++ [some (a, true)] else some (a, false) :: v.mat I,
        v.shift I + sA),
      c.2.2.1, c.2.2.2 + v.lin i * sA)
  | (.cup i a, sA) =>
    ((c.1.take i).map (fun e => (e.1, e.2 + sA)) ++ (c.2.1.length, 0) :: (c.2.1.length, 0) :: c.1.drop i,
      c.2.1 ++ [([some (a, false)], sA)], c.2.2.1, c.2.2.2)
  | (.cap i a, sA) =>
    let v := c.view
    let I := v.ids i
    if v.partner i = i + 1 then
      ((eraseTwo c.1 i).mapIdx fun k e => (e.1, e.2 + v.shift I * edgeCoefL i I k e.1),
        c.2.1.set I ([], 0), c.2.2.1 ++ [(v.closeWord i a, v.lin (i + 1) * v.shift I)], c.2.2.2)
    else
      let a' := del2 i (v.partner i)
      let b' := del2 i (v.partner (i + 1))
      let Q := v.ids (i + 1)
      let sP := v.shift I
      let sQ := v.shift Q
      let C := v.wordQ i ++ some (a, false) :: v.wordP i
      let lam := (v.skel (d := d)).mergeLam i sA
      ((eraseTwo c.1 i).mapIdx fun k e => (if k = b' then I else e.1,
          e.2 + mergeCoefL i I Q b' k e.1 sP sQ sA + (if k = a' then lam else 0)),
        (c.2.1.set I (if v.partner i < v.partner (i + 1) then C else flipWord C, sP + sA + sQ)).set Q
          ([], 0),
        c.2.2.1, c.2.2.2 + v.lin i * sP + v.lin (i + 1) * (sP + sA) + (if I < Q then sP + sP * sA else 0))

end CState

/-- `getD` through `getElem?`. -/
theorem getD_eq {α : Type} (w : List α) (j : ℕ) (z : α) : w.getD j z = (w[j]?).getD z :=
  List.getD_eq_getElem?_getD

/-- The entries after erasing two adjacent entries. -/
theorem getElem?_eraseTwo {α : Type} (w : List α) {i : ℕ} (hi : i + 2 ≤ w.length) (k : ℕ) :
    (eraseTwo w i)[k]? = w[ins2 i k]? := by
  simp only [eraseTwo, List.getElem?_append, List.length_take, min_eq_left (show i ≤ w.length by omega),
    List.getElem?_take, List.getElem?_drop, ins2]
  by_cases hk : k < i
  · simp [hk]
  · simp only [hk, ↓reduceIte]
    congr 1
    omega

/-- Erasing two entries reduces the length by two. -/
theorem length_eraseTwo' {α : Type} (w : List α) {i : ℕ} (hi : i + 2 ≤ w.length) :
    (eraseTwo w i).length = w.length - 2 := by
  simp only [eraseTwo, List.length_append, List.length_take, List.length_drop]
  omega

/-- The edge coefficient between adjacent legs. -/
theorem edgeCoef_eq (ids : ℕ → ℕ) (i k : ℕ) :
    edgeCoef ids i i k = edgeCoefL i (ids i) k (ids (ins2 i k)) := by
  simp only [edgeCoef, edgeCoefL]
  have h1 : ins2 i k < i ↔ k < i := by simp only [ins2]; split_ifs <;> omega
  have h2 : i < ins2 i k ↔ ¬ k < i := by simp only [ins2]; split_ifs <;> omega
  simp only [h1, h2]

/-- The partner of a leg has the same arc identifier. -/
theorem partnerOf_spec {S : List (ℕ × ZMod 2)} {i j : ℕ} (h : partnerOf S i = j) (hij : j ≠ i) :
    (S.getD j (0, 0)).1 = (S.getD i (0, 0)).1 := by
  have := (SymPlGH.Algorithm.ListEdit.firstOtherIndex_spec h hij).2
  rwa [keys_getD, keys_getD] at this

/-- The entries after setting an entry. -/
theorem getD_set' {α : Type} (w : List α) (I b : ℕ) (x z : α) (hb : b < w.length) :
    (w.set I x).getD b z = if b = I then x else w.getD b z := by
  rw [getD_eq, getD_eq, List.getElem?_set]
  by_cases h : b = I
  · subst h; simp [hb]
  · simp [Ne.symm h, h]

/-- The entry of an index-mapped list at a valid position. -/
theorem getD_mapIdx' {α β : Type} (w : List α) (f : ℕ → α → β) (j : ℕ) (z : β) (z' : α)
    (hj : j < w.length) : (w.mapIdx f).getD j z = f j (w.getD j z') := by
  rw [getD_eq, getD_eq, List.getElem?_mapIdx, List.getElem?_eq_getElem hj]
  rfl

/-- The entries of an index map after erasing two entries. -/
theorem getD_eraseTwo_mapIdx {α β : Type} (w : List α) {i : ℕ} (hi : i + 2 ≤ w.length) (f : ℕ → α → β)
    (k : ℕ) (z : β) (z' : α) (hk : k < w.length - 2) :
    ((eraseTwo w i).mapIdx f).getD k z = f k (w.getD (ins2 i k) z') := by
  have hins : ins2 i k < w.length := by have := ArcState.ins2_lt_len (i := i) hk; omega
  rw [getD_eq, getD_eq, List.getElem?_mapIdx, getElem?_eraseTwo w hi, List.getElem?_eq_getElem hins]
  rfl

/-- The entries after appending one element. -/
theorem getD_append_single {α : Type} (w : List α) (x z : α) (b : ℕ) (hb : b < w.length + 1) :
    (w ++ [x]).getD b z = if b = w.length then x else w.getD b z := by
  rw [getD_eq, getD_eq, List.getElem?_append]
  by_cases h : b = w.length
  · subst h; simp
  · simp [h, show b < w.length by omega]

/-- Setting one entry leaves the others unchanged. -/
theorem getD_set_ne {α : Type} (w : List α) {I b : ℕ} (x z : α) (h : b ≠ I) :
    (w.set I x).getD b z = w.getD b z := by
  rw [getD_eq, getD_eq, List.getElem?_set_ne (Ne.symm h)]

/-- Setting an entry gives the new value there. -/
theorem getD_set_self {α : Type} (w : List α) {I : ℕ} (x z : α) (h : I < w.length) :
    (w.set I x).getD I z = x := by
  rw [getD_eq, List.getElem?_set_self h]; rfl

/-- Symbolic states with the same components agree. -/
theorem SymState.Agree.of_strong {τ₁ τ₂ : SymState m} (hlen : τ₁.len = τ₂.len)
    (hfresh : τ₁.fresh = τ₂.fresh) (hcurves : τ₁.curves = τ₂.curves) (hconst : τ₁.const = τ₂.const)
    (hids : ∀ j < τ₂.len, τ₁.ids j = τ₂.ids j) (hlin : ∀ j < τ₂.len, τ₁.lin j = τ₂.lin j)
    (hmat : ∀ b < τ₂.fresh, τ₁.mat b = τ₂.mat b) (hshift : ∀ b < τ₂.fresh, τ₁.shift b = τ₂.shift b)
    (hlt : ∀ j < τ₂.len, τ₂.ids j < τ₂.fresh) : SymState.Agree τ₁ τ₂ :=
  ⟨hlen, hfresh, hcurves, hconst, hids, hlin, fun j hj => hmat _ (hlt j hj),
    fun j hj => hshift _ (hlt j hj)⟩

/-- The slots after a cup. -/
theorem getD_cupList (S : List (ℕ × ZMod 2)) {i : ℕ} (hi : i ≤ S.length) (F : ℕ) (sA : ZMod 2) (j : ℕ) :
    ((S.take i).map (fun e => (e.1, e.2 + sA)) ++ (F, 0) :: (F, 0) :: S.drop i).getD j (0, 0) =
      if j < i then ((S.getD j (0, 0)).1, (S.getD j (0, 0)).2 + sA) else if j = i ∨ j = i + 1 then
        (F, 0) else S.getD (j - 2) (0, 0) := by
  rw [getD_eq, List.getElem?_append]
  simp only [List.length_map, List.length_take, min_eq_left hi]
  by_cases h1 : j < i
  · simp only [h1, ↓reduceIte, List.getElem?_map, List.getElem?_take, getD_eq,
      List.getElem?_eq_getElem (show j < S.length by omega), Option.map_some, Option.getD_some]
  · simp only [h1, ↓reduceIte]
    rcases Nat.lt_or_ge j (i + 2) with h2 | h2
    · rcases (show j = i ∨ j = i + 1 by omega) with h3 | h3
      · subst h3; simp
      · subst h3; simp [show i + 1 - i = 1 by omega]
    · have h4 : ¬ (j = i ∨ j = i + 1) := by omega
      simp only [h4, ↓reduceIte, getD_eq]
      obtain ⟨t, rfl⟩ : ∃ t, j = i + 2 + t := ⟨j - (i + 2), by omega⟩
      simp only [show i + 2 + t - i = t + 2 by omega, List.getElem?_cons_succ, List.getElem?_drop,
        show i + 2 + t - 2 = i + t by omega]

/-- **The list step agrees with the symbolic step** on the current slots and arcs. -/
theorem agree_stepL (c : CState m) (μ : SMove m × ZMod 2) (hμ : c.view.InRangeMove μ)
    (hwf : (c.view.skel (d := d)).WF) :
    SymState.Agree (c.stepL (d := d) μ).view (c.view.advance (d := d) μ) := by
  obtain ⟨S, A, C, κ⟩ := c
  have hidlt : ∀ j < S.length, (S.getD j (0, 0)).1 < A.length := fun j hj => hwf.ids_lt j hj
  obtain ⟨mv, sA⟩ := μ
  cases mv with
  | cross i =>
    change i + 1 < S.length at hμ
    have hx : S.getD i (0, 0) = S[i] := by rw [getD_eq, List.getElem?_eq_getElem (by omega)]; rfl
    have hy : S.getD (i + 1) (0, 0) = S[i + 1] := by rw [getD_eq, List.getElem?_eq_getElem hμ]; rfl
    by_cases hq : partnerOf S i = i + 1
    · have hid := partnerOf_spec hq (by omega)
      rw [hx, hy] at hid
      have hq' : (CState.view (S, A, C, κ)).partner i = i + 1 := hq
      simp only [CState.stepL, SymState.advance, hq', ↓reduceIte]
      have hent : ∀ (t : ZMod 2) (j : ℕ), ((swapList S i).set i (S[i + 1].1, S[i + 1].2 + t))[j]? =
          if j = i then some (S[i + 1].1, S[i + 1].2 + t) else S[Equiv.swap i (i + 1) j]? := by
        intro t j
        rw [List.getElem?_set, length_swapList, getElem?_swapList S hμ]
        by_cases h0 : j = i
        · subst h0; simp [show j < S.length by omega]
        · simp [Ne.symm h0, h0]
      have hsw : ∀ j, j ≠ i → j ≠ i + 1 → Equiv.swap i (i + 1) j = j := fun j h0 h1 =>
        Equiv.swap_apply_of_ne_of_ne h0 h1
      refine SymState.Agree.of_strong (by simp [CState.view, SymState.crossSame, length_swapList])
        (by simp [CState.view, SymState.crossSame]) rfl rfl (fun j hj => ?_) (fun j hj => ?_)
        (fun b hb => ?_) (fun b hb => ?_) (fun j hj => hidlt j hj)
      · simp only [CState.view, SymState.crossSame, hx, hy] at hj ⊢
        rw [getD_eq, getD_eq, hent]
        by_cases h0 : j = i
        · subst h0; simp [show j < S.length by omega, hid]
        · by_cases h1 : j = i + 1
          · subst h1
            simp [Equiv.swap_apply_right, List.getElem?_eq_getElem hμ,
              List.getElem?_eq_getElem (show i < S.length by omega), hid]
          · simp [h0, hsw j h0 h1]
      · simp only [CState.view, SymState.crossSame, hx, hy] at hj ⊢
        rw [getD_eq, getD_eq, hent]
        by_cases h0 : j = i
        · subst h0; simp [Equiv.swap_apply_left, List.getElem?_eq_getElem hμ]
        · simp [h0]
      · simp only [CState.view, SymState.crossSame, hx] at hb ⊢
        rw [getD_eq, getD_eq, List.getElem?_set]
        by_cases hb' : b = S[i].1
        · have hlt : S[i].1 < A.length := hb' ▸ hb
          rw [hb']; simp [hlt]
        · simp [Ne.symm hb', hb']
      · simp only [CState.view, SymState.crossSame, hx] at hb ⊢
        rw [getD_eq, getD_eq, List.getElem?_set]
        by_cases hb' : b = S[i].1
        · have hlt : S[i].1 < A.length := hb' ▸ hb
          rw [hb']; simp [hlt]
        · simp [Ne.symm hb']
    · have hq' : ¬ (CState.view (S, A, C, κ)).partner i = i + 1 := hq
      simp only [CState.stepL, SymState.advance, hq', ↓reduceIte]
      refine SymState.Agree.of_strong (by simp [CState.view, SymState.crossNe, length_swapList]) rfl
        rfl rfl (fun j hj => ?_) (fun j hj => ?_) (fun b _ => rfl) (fun b _ => rfl)
        (fun j hj => hidlt _ (ArcState.swap_lt_len hμ hj))
      · simp only [CState.view, SymState.crossNe, Function.comp, getD_eq, getElem?_swapList S hμ]
      · simp only [CState.view, SymState.crossNe, Function.comp, getD_eq, getElem?_swapList S hμ]
  | mat i a =>
    change i < S.length at hμ
    simp only [CState.stepL, SymState.advance]
    refine SymState.Agree.of_strong (by simp [CState.view, SymState.matState])
      (by simp [CState.view, SymState.matState]) rfl rfl (fun j hj => ?_) (fun j hj => ?_)
      (fun b hb => ?_) (fun b hb => ?_) (fun j hj => hidlt j hj)
    · simp only [CState.view, SymState.matState] at hj ⊢
      rw [getD_mapIdx' _ _ _ _ (0, 0) hj]
      by_cases h0 : j = i
      · simp only [h0, ↓reduceIte]
      · simp only [h0, ↓reduceIte]
    · simp only [CState.view, SymState.matState] at hj ⊢
      rw [getD_mapIdx' _ _ _ _ (0, 0) hj]
      by_cases h0 : j = i
      · subst h0; simp only [↓reduceIte]
      · simp only [h0, ↓reduceIte, SymState.skel, ArcState.pairCoef, pairCoefL]
        rfl
    · simp only [CState.view, SymState.matState] at hb ⊢
      rw [getD_set' _ _ _ _ _ hb]
      by_cases hb' : b = (S.getD i (0, 0)).1
      · simp only [hb', ↓reduceIte, Function.update_self]
      · simp only [hb', ↓reduceIte, Function.update_of_ne hb']
    · simp only [CState.view, SymState.matState] at hb ⊢
      rw [getD_set' _ _ _ _ _ hb]
      by_cases hb' : b = (S.getD i (0, 0)).1
      · simp only [hb', ↓reduceIte, Function.update_self]
      · simp only [hb', ↓reduceIte, Function.update_of_ne hb']
  | cup i a =>
    change i ≤ S.length at hμ
    simp only [CState.stepL, SymState.advance]
    refine SymState.Agree.of_strong (by simp [CState.view, SymState.cupState]; omega)
      (by simp [CState.view, SymState.cupState]) rfl rfl (fun j hj => ?_) (fun j hj => ?_)
      (fun b hb => ?_) (fun b hb => ?_) (fun j hj => ?_)
    · simp only [CState.view, SymState.cupState] at hj ⊢
      rw [getD_cupList S hμ]
      by_cases h1 : j < i
      · simp only [h1, ↓reduceIte]
      · by_cases h2 : j = i ∨ j = i + 1
        · simp only [h1, h2, ↓reduceIte]
        · simp only [h1, h2, ↓reduceIte]
    · simp only [CState.view, SymState.cupState] at hj ⊢
      rw [getD_cupList S hμ]
      by_cases h1 : j < i
      · simp only [h1, ↓reduceIte]
      · by_cases h2 : j = i ∨ j = i + 1
        · simp only [h1, h2, ↓reduceIte]
        · simp only [h1, h2, ↓reduceIte]
    · simp only [CState.view, SymState.cupState, List.length_append, List.length_singleton] at hb ⊢
      rw [getD_append_single _ _ _ _ hb]
      by_cases hb' : b = A.length
      · simp only [hb', ↓reduceIte, Function.update_self]
      · simp only [hb', ↓reduceIte, Function.update_of_ne hb']
    · simp only [CState.view, SymState.cupState, List.length_append, List.length_singleton] at hb ⊢
      rw [getD_append_single _ _ _ _ hb]
      by_cases hb' : b = A.length
      · simp only [hb', ↓reduceIte, Function.update_self]
      · simp only [hb', ↓reduceIte, Function.update_of_ne hb']
    · simp only [CState.view, SymState.cupState] at hj ⊢
      by_cases h1 : j < i
      · simp only [h1, ↓reduceIte]; have := hidlt j (by omega); omega
      · by_cases h2 : j = i ∨ j = i + 1
        · simp only [h1, h2, ↓reduceIte]; omega
        · simp only [h1, h2, ↓reduceIte]; have := hidlt (j - 2) (by omega); omega
  | cap i a =>
    change i + 1 < S.length at hμ
    have hlen : (eraseTwo S i).length = S.length - 2 := length_eraseTwo' S (by omega)
    have hins : ∀ k < S.length - 2, ins2 i k < S.length := fun k hk => by
      have := ArcState.ins2_lt_len (i := i) hk; omega
    by_cases hq : partnerOf S i = i + 1
    · have hq' : (CState.view (S, A, C, κ)).partner i = i + 1 := hq
      simp only [CState.stepL, SymState.advance, hq', ↓reduceIte]
      have hsep : ∀ k < S.length - 2, (S.getD (ins2 i k) (0, 0)).1 ≠ (S.getD i (0, 0)).1 := by
        intro k hk he
        rcases hwf.ids_eq i (show i < S.length by omega) (ins2 i k) (hins k hk) he with h1 | h1
        · simp only [ins2] at h1; split_ifs at h1 <;> omega
        · change ins2 i k = partnerOf S i at h1
          rw [hq] at h1; simp only [ins2] at h1; split_ifs at h1 <;> omega
      refine ⟨by simp [CState.view, SymState.capClose, hlen], by simp [CState.view, SymState.capClose],
        rfl, rfl, fun k hk => ?_,
        fun k hk => ?_, fun k hk => ?_, fun k hk => ?_⟩
      · simp only [CState.view, SymState.capClose] at hk ⊢
        rw [getD_eraseTwo_mapIdx S (by omega) _ _ _ (0, 0) hk]
      · simp only [CState.view, SymState.capClose] at hk ⊢
        rw [getD_eraseTwo_mapIdx S (by omega) _ _ _ (0, 0) hk, edgeCoef_eq]
      · simp only [CState.view, SymState.capClose] at hk ⊢
        rw [getD_set_ne _ _ _ (hsep k hk)]
      · simp only [CState.view, SymState.capClose] at hk ⊢
        rw [getD_set_ne _ _ _ (hsep k hk)]
    · have hq' : ¬ (CState.view (S, A, C, κ)).partner i = i + 1 := hq
      simp only [CState.stepL, SymState.advance, hq', ↓reduceIte]
      have hIlt := hidlt i (by omega)
      have hIQ : (S.getD i (0, 0)).1 ≠ (S.getD (i + 1) (0, 0)).1 := by
        intro he
        rcases hwf.ids_eq i (show i < S.length by omega) (i + 1) hμ he.symm with h1 | h1
        · omega
        · exact hq h1.symm
      have hyQ : ∀ k < S.length - 2, k ≠ del2 i (partnerOf S (i + 1)) →
          (S.getD (ins2 i k) (0, 0)).1 ≠ (S.getD (i + 1) (0, 0)).1 := by
        intro k hk hkb he
        rcases hwf.ids_eq (i + 1) hμ (ins2 i k) (hins k hk) he with h1 | h1
        · simp only [ins2] at h1; split_ifs at h1 <;> omega
        · apply hkb
          change ins2 i k = partnerOf S (i + 1) at h1
          rw [← h1, del2_ins2]
      refine ⟨by simp [CState.view, SymState.capMerge, hlen], by simp [CState.view, SymState.capMerge],
        rfl, rfl, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_⟩
      · simp only [CState.view, SymState.capMerge] at hk ⊢
        rw [getD_eraseTwo_mapIdx S (by omega) _ _ _ (0, 0) hk]
        by_cases hkb : k = del2 i (partnerOf S (i + 1))
        · simp only [hkb, ↓reduceIte, Function.update_self]
        · simp only [hkb, ↓reduceIte, Function.update_of_ne hkb]
      · simp only [CState.view, SymState.capMerge] at hk ⊢
        rw [getD_eraseTwo_mapIdx S (by omega) _ _ _ (0, 0) hk]
        simp only [ArcState.mergeE, ArcState.mergeG, SymState.skel, mergeCoefL]
      · simp only [CState.view, SymState.capMerge] at hk ⊢
        by_cases hkb : k = del2 i (partnerOf S (i + 1))
        · simp only [hkb, Function.update_self]
          rw [getD_set_ne _ _ _ hIQ, getD_set_self _ _ _ hIlt]
        · simp only [Function.update_of_ne hkb]
          rw [getD_set_ne _ _ _ (hyQ k hk hkb)]
          by_cases hb' : (S.getD (ins2 i k) (0, 0)).1 = (S.getD i (0, 0)).1
          · rw [hb', getD_set_self _ _ _ hIlt, Function.update_self]
          · rw [getD_set_ne _ _ _ hb', Function.update_of_ne hb']
      · simp only [CState.view, SymState.capMerge] at hk ⊢
        by_cases hkb : k = del2 i (partnerOf S (i + 1))
        · simp only [hkb, Function.update_self]
          rw [getD_set_ne _ _ _ hIQ, getD_set_self _ _ _ hIlt]
        · simp only [Function.update_of_ne hkb]
          rw [getD_set_ne _ _ _ (hyQ k hk hkb)]
          by_cases hb' : (S.getD (ins2 i k) (0, 0)).1 = (S.getD i (0, 0)).1
          · rw [hb', getD_set_self _ _ _ hIlt, Function.update_self]
          · rw [getD_set_ne _ _ _ hb', Function.update_of_ne hb']

/-- Being in range depends only on the length. -/
theorem inRangeMove_congr {τ₁ τ₂ : SymState m} (h : τ₁.len = τ₂.len) {μ : SMove m × ZMod 2}
    (hμ : τ₂.InRangeMove μ) : τ₁.InRangeMove μ := by
  obtain ⟨mv, s⟩ := μ
  cases mv <;> simpa only [SymState.InRangeMove, h] using hμ

/-- A list state agreeing with a well-formed symbolic state stores a well-formed state. -/
theorem view_wf {c : CState m} {τ : SymState m} (h : SymState.Agree c.view τ)
    (hwf : (τ.skel (d := d)).WF) : (c.view.skel (d := d)).WF := by
  have hl : c.view.len = τ.len := h.len
  have hP : ∀ j < τ.len, c.view.partner j = τ.partner j := fun j hj => partnerOf_eq h hwf hj
  have hτ : ∀ j < τ.len, τ.partner j < τ.len := fun j hj => hwf.partner_lt j hj
  refine ⟨fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj k hk he => ?_,
    fun j hj => ?_⟩
  · change j < c.view.len at hj
    change c.view.partner j < c.view.len
    rw [hl] at hj ⊢; rw [hP j hj]; exact hτ j hj
  · change j < c.view.len at hj
    change c.view.partner j ≠ j
    rw [hl] at hj; rw [hP j hj]; exact hwf.partner_ne j hj
  · change j < c.view.len at hj
    change c.view.partner (c.view.partner j) = j
    rw [hl] at hj; rw [hP j hj, hP _ (hτ j hj)]; exact hwf.partner_partner j hj
  · change j < c.view.len at hj
    change c.view.ids (c.view.partner j) = c.view.ids j
    rw [hl] at hj; rw [hP j hj, h.ids _ (hτ j hj), h.ids j hj]; exact hwf.ids_partner j hj
  · change j < c.view.len at hj
    change k < c.view.len at hk
    change c.view.ids k = c.view.ids j at he
    change k = j ∨ k = c.view.partner j
    rw [hl] at hj hk; rw [h.ids k hk, h.ids j hj] at he; rw [hP j hj]
    exact hwf.ids_eq j hj k hk he
  · change j < c.view.len at hj
    change c.view.ids j < c.view.fresh
    rw [hl] at hj; rw [h.ids j hj, h.fresh]; exact hwf.ids_lt j hj

/-- The list steps agree with the symbolic steps along a program. -/
theorem agree_foldl_stepL : ∀ (ms : List (SMove m × ZMod 2)) (τ : SymState m) (c : CState m),
    (τ.interp par T).WF → (τ.interp par T).Homog par →
    ValidProg (par := par) (τ.interp par T) (ms.map fun μ => (μ.1.toMove T, μ.2)) →
    SymState.Agree c.view τ →
    SymState.Agree (ms.foldl (fun c μ => c.stepL (d := d) μ) c).view
      (ms.foldl (fun σ μ => σ.advance (d := d) μ) τ)
  | [], _, _, _, _, _, h => h
  | μ :: ms, τ, c, hwf, hh, ⟨hv, hrest⟩, h => by
    obtain ⟨_, hwf', hh'⟩ := (τ.interp par T).step_advance hwf hh _ hv
    rw [← SymState.interp_advance] at hwf' hh' hrest
    have hskel := SymState.skel_wf par T hwf
    have hμ := inRangeMove_of_valid par T hv
    have hstep : SymState.Agree (c.stepL (d := d) μ).view (τ.advance (d := d) μ) :=
      (agree_stepL c μ (inRangeMove_congr h.len hμ) (view_wf h hskel)).trans
        (SymState.agree_advance h (fun j hj => partnerOf_eq h hskel hj) hskel μ hμ)
    exact agree_foldl_stepL ms _ _ hwf' hh' hrest hstep

/-- **The value of a valid closed symbolic program from the list steps** (Lemma 17.27, matrix summands). -/
theorem value_eq_stepL (ms : List (SMove m × ZMod 2))
    (hv : ValidProg (par := par) ((SymState.empty (m := m)).interp par T)
      (ms.map fun μ => (μ.1.toMove T, μ.2)))
    (hclosed : (ms.foldl (fun σ μ => σ.advance (d := d) μ) SymState.empty).len = 0) :
    value par (ms.map fun μ => μ.1.toMove T) =
      ((ms.foldl (fun c μ => c.stepL (d := d) μ) CState.empty).2.2.1.map (curveVal par T)).prod *
        bitSign (ms.foldl (fun c μ => c.stepL (d := d) μ) CState.empty).2.2.2 := by
  have h0 : SymState.Agree (CState.empty (m := m)).view SymState.empty :=
    ⟨rfl, rfl, rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _)⟩
  have hA := agree_foldl_stepL par T ms _ _ (SymState.interp_empty_wf par T)
    (SymState.interp_empty_homog par T) hv h0
  rw [value_eq_curves par T ms hv hclosed]
  have hc : (ms.foldl (fun c μ => c.stepL (d := d) μ) CState.empty).2.2.1 =
      (ms.foldl (fun σ μ => σ.advance (d := d) μ) SymState.empty).curves := hA.curves
  have hk : (ms.foldl (fun c μ => c.stepL (d := d) μ) CState.empty).2.2.2 =
      (ms.foldl (fun σ μ => σ.advance (d := d) μ) SymState.empty).const := hA.const
  rw [hc, hk]

end Strand

end SymPlGH.Evaluation.Ordinary.TypedRecord
