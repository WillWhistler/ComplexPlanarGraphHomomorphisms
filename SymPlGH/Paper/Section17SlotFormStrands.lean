module

public import SymPlGH.Paper.Section17SlotFormMoves
public import SymPlGH.Evaluation.Ordinary.Record.Flatten

@[expose] public section

attribute [local simp] Function.swap

/-!
# Section 17: strand programs are programs on slots

A strand program acts on words of indices with parities `par : Fin d → ZMod 2`. A strand is a slot whose indices
have parities, the sum of its even and its odd part. So a word of `k` strands is a sum, over the parity patterns
`π`, of rows of printed slots, the slot `pslot par b` of the indices of parity `b` (`superRow`, with the
coordinates `superEquiv`). Read in this way, a move of the program is a composite of at most two printed moves: a
matrix on a strand is a fixed matrix on one slot, a crossing is an exchange of two slots with the sign of their
parities, a cap is a fixed matrix followed by a cap, and a cup is a cup followed by a fixed matrix.

**Every array of a strand program has slot form** (`slotForm_kern`). Let the program take `k` strands to `k'`
strands, with homogeneous moves, and let all its caps come before its cups (`CapsFirst`). Then each block of its
matrix, between a parity pattern of its input and one of its output, is one composite of at most `2 |P| + k`
printed moves. The fixed matrices of the composite are blocks between parity slots of the matrices of the moves,
of their transposes, and of the parity projections (`strandTable`). The patterns between the moves are read
forwards from the input through the caps, and backwards from the output through the cups. A closed program is a
program on slots with the same value (`exists_slotProgram`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedVariables false

namespace SymPlGH.Paper.Section17Slots

open Matrix SymPlGH.Evaluation.Ordinary.TypedRecord.Strand
open SymPlGH.Evaluation.Ordinary.TypedRecord (bitSign)

local notation "SMove" => SymPlGH.Evaluation.Ordinary.TypedRecord.Move

variable {K : Type} [CommRing K] {d : ℕ} [NeZero d] (par : Fin d → ZMod 2)

/-! ## Parities and parity slots -/

/-- The parity of a bit. -/
def bitOf (b : Bool) : ZMod 2 := if b then 1 else 0

/-- The bit of a parity. -/
def boolOf (z : ZMod 2) : Bool := decide (z = 1)

theorem bitOf_boolOf (z : ZMod 2) : bitOf (boolOf z) = z := by
  have key : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases key z with rfl | rfl <;> decide

theorem boolOf_bitOf (b : Bool) : boolOf (bitOf b) = b := by cases b <;> decide

/-- The indices of parity `b`. -/
def pcls (b : Bool) : Finset (Fin d) := Finset.univ.filter fun x => par x = bitOf b

/-- **The parity slot** `b`: the indices of parity `b`, a slot of parity `b`. -/
def pslot (b : Bool) : Slot := ⟨(pcls par b).card, b⟩

/-- The index of a coordinate of a parity slot. -/
def pe (b : Bool) (a : Fin (pslot par b).dim) : Fin d := ((pcls par b).equivFin.symm a).1

theorem par_pe (b : Bool) (a : Fin (pslot par b).dim) : par (pe par b a) = bitOf b := by
  have h := ((pcls par b).equivFin.symm a).2
  simp only [pcls, Finset.mem_filter, Finset.mem_univ, true_and] at h
  exact h

theorem boolOf_par_pe (b : Bool) (a : Fin (pslot par b).dim) : boolOf (par (pe par b a)) = b := by
  rw [par_pe par b a, boolOf_bitOf]

theorem pe_injective (b : Bool) : Function.Injective (pe par b) := fun a a' h =>
  (pcls par b).equivFin.symm.injective (Subtype.ext h)

theorem exists_pe (b : Bool) (x : Fin d) (hx : boolOf (par x) = b) : ∃ a, pe par b a = x := by
  have hm : x ∈ pcls par b := by
    simp only [pcls, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← hx, bitOf_boolOf]
  exact ⟨(pcls par b).equivFin ⟨x, hm⟩, by simp [pe]⟩

/-- **The block of a matrix between two parity slots.** -/
def pblk (A : Matrix (Fin d) (Fin d) K) (b b' : Bool) : Matrix (Fin (pslot par b').dim) (Fin (pslot par b).dim) K :=
  fun a' a => A (pe par b' a') (pe par b a)

/-- The projection on the indices of parity `b`. -/
def pproj (b : Bool) : Matrix (Fin d) (Fin d) K := Matrix.diagonal fun x => if par x = bitOf b then 1 else 0

/-! ## Rows of parity slots and their words -/

/-- **The row of parity slots of a parity pattern.** -/
abbrev prow (π : List Bool) : List Slot := π.map (pslot par)

/-- **The word of a coordinate of a row of parity slots.** -/
def slotWord : (π : List Bool) → RowIdx (prow par π) → List (Fin d)
  | [], _ => []
  | b :: π, j => pe par b j.1 :: slotWord π j.2

theorem slotWord_cons (b : Bool) (π : List Bool) (a : Fin (pslot par b).dim) (j : RowIdx (prow par π)) :
    slotWord par (b :: π) (a, j) = pe par b a :: slotWord par π j := rfl

theorem length_pw : ∀ (π : List Bool) (j : RowIdx (prow par π)), (slotWord par π j).length = π.length
  | [], _ => rfl
  | _ :: π, j => by simp [slotWord, length_pw π j.2]

theorem pattern_pw : ∀ (π : List Bool) (j : RowIdx (prow par π)), (slotWord par π j).map (boolOf ∘ par) = π
  | [], _ => rfl
  | b :: π, j => by simp [slotWord, pattern_pw π j.2, boolOf_par_pe]

theorem slotWord_injective : ∀ (π : List Bool), Function.Injective (slotWord par π)
  | [], _, _, _ => rfl
  | b :: π, (a, j), (a', j'), h => by
    simp only [slotWord, List.cons.injEq] at h
    rw [pe_injective par b h.1, slotWord_injective π h.2]

theorem exists_pw : ∀ (π : List Bool) (w : List (Fin d)), w.map (boolOf ∘ par) = π → ∃ j, slotWord par π j = w
  | [], [], _ => ⟨(), rfl⟩
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | b :: π, x :: w, h => by
    simp only [List.map_cons, List.cons.injEq, Function.comp] at h
    obtain ⟨a, ha⟩ := exists_pe par b x h.1
    obtain ⟨j, hj⟩ := exists_pw π w h.2
    exact ⟨(a, j), by rw [slotWord_cons, ha, hj]⟩

/-- **The word of a coordinate of a row of two parts.** -/
theorem slotWord_append : ∀ (πl πr : List Bool) (h : RowIdx (prow par (πl ++ πr)) = RowIdx (prow par πl ++ prow par πr))
    (j : RowIdx (prow par (πl ++ πr))),
    slotWord par (πl ++ πr) j = slotWord par πl (rowAppend _ _ (Equiv.cast h j)).1 ++ slotWord par πr (rowAppend _ _ (Equiv.cast h j)).2
  | [], πr, h, j => by
    rw [cast_self]
    rfl
  | b :: πl, πr, h, (a, j) => by
    have hc : Equiv.cast h (a, j) = (a, Equiv.cast (congrArg RowIdx (List.map_append ..)) j) :=
      cast_cons_pair (pslot par b) (List.map_append ..) h a j
    show pe par b a :: slotWord par (πl ++ πr) j = _
    erw [hc, rowAppend_cons, slotWord_append πl πr _ j]
    rfl

theorem slotWord_append₁ (πl πr : List Bool) (b : Bool)
    (h : RowIdx (prow par (πl ++ b :: πr)) = RowIdx (prow par πl ++ pslot par b :: prow par πr))
    (j : RowIdx (prow par (πl ++ b :: πr))) :
    slotWord par (πl ++ b :: πr) j = slotWord par πl (rowAppend _ (pslot par b :: prow par πr) (Equiv.cast h j)).1 ++
      pe par b (rowAppend _ (pslot par b :: prow par πr) (Equiv.cast h j)).2.1 ::
        slotWord par πr (rowAppend _ (pslot par b :: prow par πr) (Equiv.cast h j)).2.2 :=
  slotWord_append par πl (b :: πr) h j

theorem slotWord_append₂ (πl πr : List Bool) (b b' : Bool)
    (h : RowIdx (prow par (πl ++ b :: b' :: πr)) = RowIdx (prow par πl ++ pslot par b :: pslot par b' :: prow par πr))
    (j : RowIdx (prow par (πl ++ b :: b' :: πr))) :
    slotWord par (πl ++ b :: b' :: πr) j =
      slotWord par πl (rowAppend _ (pslot par b :: pslot par b' :: prow par πr) (Equiv.cast h j)).1 ++
      pe par b (rowAppend _ (pslot par b :: pslot par b' :: prow par πr) (Equiv.cast h j)).2.1 ::
      pe par b' (rowAppend _ (pslot par b :: pslot par b' :: prow par πr) (Equiv.cast h j)).2.2.1 ::
        slotWord par πr (rowAppend _ (pslot par b :: pslot par b' :: prow par πr) (Equiv.cast h j)).2.2.2 :=
  slotWord_append par πl (b :: b' :: πr) h j

theorem prow_append (πl πr : List Bool) : prow par πl ++ prow par πr = prow par (πl ++ πr) := by
  simp [prow]

/-! ## The matrices of the strand moves -/

theorem kern_single (m : SMove K d) (y x : List (Fin d)) : kern par [m] y x = step par m (delta x) y := rfl

theorem set_mid (wl wr : List (Fin d)) (e z : Fin d) : (wl ++ e :: wr).set wl.length z = wl ++ z :: wr := by
  simp

theorem append_cons_inj {wl vl wr vr : List (Fin d)} {e z : Fin d} (h : wl.length = vl.length) :
    wl ++ e :: wr = vl ++ z :: vr ↔ wl = vl ∧ e = z ∧ wr = vr := by
  constructor
  · intro he
    obtain ⟨h1, h2⟩ := List.append_inj he h
    simp only [List.cons.injEq] at h2
    exact ⟨h1, h2⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

/-- **The matrix of a strand matrix** on words split at its strand. -/
theorem kern_mat (A : Matrix (Fin d) (Fin d) K) (wl wr vl vr : List (Fin d)) (e e' : Fin d)
    (hl : vl.length = wl.length) :
    kern par [.mat wl.length A] (wl ++ e' :: wr) (vl ++ e :: vr) =
      if wl = vl ∧ wr = vr then A e' e else 0 := by
  rw [kern_single]
  simp only [step]
  rw [if_pos (by simp)]
  have hat : at' (wl ++ e' :: wr) wl.length = e' := by simp [at']
  rw [hat]
  simp only [set_mid, delta, append_cons_inj hl.symm, mul_ite, mul_one, mul_zero]
  by_cases h : wl = vl ∧ wr = vr
  · rw [if_pos h, Finset.sum_eq_single e]
    · simp [h]
    · intro z _ hz; simp [hz]
    · simp
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun z _ => ?_
    rw [if_neg]
    rintro ⟨h1, -, h3⟩
    exact h ⟨h1, h3⟩

theorem append_inj_iff {wl vl wr vr : List (Fin d)} (h : wl.length = vl.length) :
    wl ++ wr = vl ++ vr ↔ wl = vl ∧ wr = vr :=
  ⟨fun he => List.append_inj he h, fun ⟨h1, h2⟩ => by rw [h1, h2]⟩

theorem swapAt_mid (wl wr : List (Fin d)) (a b : Fin d) :
    swapAt (wl ++ a :: b :: wr) wl.length = wl ++ b :: a :: wr := by
  have e1 : (wl ++ a :: b :: wr).getD (wl.length + 1) default = b := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]
  have e2 : (wl ++ a :: b :: wr).getD wl.length default = a := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]
  simp only [swapAt, e1, e2]
  rw [List.set_append_right _ _ (le_refl _), Nat.sub_self, List.set_append_right _ _ (by simp)]
  simp

theorem insertTwo_mid (wl wr : List (Fin d)) (a b : Fin d) : insertTwo (wl ++ wr) wl.length a b = wl ++ a :: b :: wr := by
  simp [insertTwo]

theorem eraseTwo_mid (wl wr : List (Fin d)) (a b : Fin d) : eraseTwo (wl ++ a :: b :: wr) wl.length = wl ++ wr := by
  simp [eraseTwo]

/-- **The matrix of a strand crossing.** -/
theorem kern_cross (wl wr vl vr : List (Fin d)) (a b a' b' : Fin d) (hl : vl.length = wl.length) :
    kern (K := K) par [.cross wl.length] (wl ++ a :: b :: wr) (vl ++ a' :: b' :: vr) =
      if wl = vl ∧ b = a' ∧ a = b' ∧ wr = vr then bitSign (par a * par b) else 0 := by
  rw [kern_single]
  simp only [step]
  rw [if_pos (by simp)]
  have h1 : at' (wl ++ a :: b :: wr) wl.length = a := by simp [at']
  have h2 : at' (wl ++ a :: b :: wr) (wl.length + 1) = b := by
    simp [at', List.getD_eq_getElem?_getD, List.getElem?_append_right]
  rw [h1, h2, swapAt_mid]
  simp only [delta, append_cons_inj hl.symm, List.cons.injEq, mul_ite, mul_one, mul_zero]

/-- **The matrix of a strand cap.** -/
theorem kern_cap (A : Matrix (Fin d) (Fin d) K) (wl wr vl vr : List (Fin d)) (x y : Fin d)
    (hl : vl.length = wl.length) :
    kern par [.cap wl.length A] (wl ++ wr) (vl ++ x :: y :: vr) = if wl = vl ∧ wr = vr then A y x else 0 := by
  rw [kern_single]
  simp only [step]
  rw [if_pos (by simp)]
  simp only [insertTwo_mid, delta, append_cons_inj hl.symm, List.cons.injEq, mul_ite, mul_one, mul_zero]
  by_cases h : wl = vl ∧ wr = vr
  · rw [if_pos h, Finset.sum_eq_single x, Finset.sum_eq_single y]
    · simp [h]
    · intro z _ hz; simp [hz]
    · simp
    · intro z _ hz
      exact Finset.sum_eq_zero fun u _ => by simp [hz]
    · simp
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun z _ => Finset.sum_eq_zero fun u _ => ?_
    rw [if_neg]
    rintro ⟨h1, -, -, h3⟩
    exact h ⟨h1, h3⟩

/-- **The matrix of a strand cup.** -/
theorem kern_cup (A : Matrix (Fin d) (Fin d) K) (wl wr vl vr : List (Fin d)) (x y : Fin d)
    (hl : vl.length = wl.length) :
    kern par [.cup wl.length A] (wl ++ x :: y :: wr) (vl ++ vr) = if wl = vl ∧ wr = vr then A y x else 0 := by
  rw [kern_single]
  simp only [step]
  rw [if_pos (by simp)]
  have h1 : at' (wl ++ x :: y :: wr) wl.length = x := by simp [at']
  have h2 : at' (wl ++ x :: y :: wr) (wl.length + 1) = y := by
    simp [at', List.getD_eq_getElem?_getD, List.getElem?_append_right]
  rw [h1, h2, eraseTwo_mid]
  simp only [delta, append_inj_iff hl.symm, mul_ite, mul_one, mul_zero]

/-- A nonzero entry of a strand matrix: the output word with the new index replaced is the input word. -/
theorem exists_of_kern_mat_ne {n : ℕ} {A : Matrix (Fin d) (Fin d) K} {y x : List (Fin d)}
    (h : kern par [.mat n A] y x ≠ 0) : ∃ z, n < y.length ∧ A (at' y n) z ≠ 0 ∧ y.set n z = x := by
  rw [kern_single] at h
  simp only [step] at h
  split_ifs at h with hn
  · obtain ⟨z, -, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    refine ⟨z, hn, left_ne_zero_of_mul hz, ?_⟩
    by_contra hne
    simp [delta, hne] at hz
  · exact absurd rfl h

theorem exists_of_kern_cap_ne {n : ℕ} {A : Matrix (Fin d) (Fin d) K} {y x : List (Fin d)}
    (h : kern par [.cap n A] y x ≠ 0) : ∃ a c, n ≤ y.length ∧ insertTwo y n a c = x := by
  rw [kern_single] at h
  simp only [step] at h
  split_ifs at h with hn
  · obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
    refine ⟨a, c, hn, ?_⟩
    by_contra hne
    simp [delta, hne] at hc
  · exact absurd rfl h

theorem exists_of_kern_cup_ne {n : ℕ} {A : Matrix (Fin d) (Fin d) K} {y x : List (Fin d)}
    (h : kern par [.cup n A] y x ≠ 0) : n + 1 < y.length ∧ eraseTwo y n = x := by
  rw [kern_single] at h
  simp only [step] at h
  split_ifs at h with hn
  · refine ⟨hn, ?_⟩
    by_contra hne
    simp [delta, hne] at h
  · exact absurd rfl h

theorem exists_of_kern_cross_ne {n : ℕ} {y x : List (Fin d)}
    (h : kern (K := K) par [.cross n] y x ≠ 0) : n + 1 < y.length ∧ swapAt y n = x := by
  rw [kern_single] at h
  simp only [step] at h
  split_ifs at h with hn
  · refine ⟨hn, ?_⟩
    by_contra hne
    simp [delta, hne] at h
  · exact absurd rfl h

/-! ## The printed moves of the strand moves -/

/-- **A composite of moves represents a matrix on words** between two parity patterns: its entries are those of the
matrix at the words of the coordinates. -/
def SlotRep (F : List (Fin d) → List (Fin d) → K) (π π' : List Bool) (c : Moves K (prow par π) (prow par π')) : Prop :=
  ∀ j i, c.eval j i = F (slotWord par π' j) (slotWord par π i)

theorem bitSign_bitOf_mul (b b' : Bool) : bitSign (K := K) (bitOf b * bitOf b') = exchSign b b' := by
  cases b <;> cases b' <;> simp [bitOf, exchSign, bitSign]

/-- The printed matrix on one slot of a strand matrix. -/
def matSlots (πl πr : List Bool) (b b' : Bool) (A : Matrix (Fin d) (Fin d) K) :
    Moves K (prow par (πl ++ b :: πr)) (prow par (πl ++ b' :: πr)) :=
  (Moves.single (Move.mat (prow par πl) (prow par πr) (pblk par A b b'))).castRows
    (prow_append par πl (b :: πr)) (prow_append par πl (b' :: πr))

theorem rep_matC (πl πr : List Bool) (b b' : Bool) (A : Matrix (Fin d) (Fin d) K) :
    SlotRep par (kern par [.mat πl.length A]) (πl ++ b :: πr) (πl ++ b' :: πr) (matSlots par πl πr b b' A) := by
  intro j i
  rw [matSlots, Moves.eval_castRows, Moves.eval_single, Move.eval_mat,
    slotWord_append₁ par πl πr b' (congrArg RowIdx (prow_append par πl (b' :: πr)).symm) j,
    slotWord_append₁ par πl πr b (congrArg RowIdx (prow_append par πl (b :: πr)).symm) i]
  generalize rowAppend (prow par πl) (pslot par b' :: prow par πr) (Equiv.cast _ j) = J
  generalize rowAppend (prow par πl) (pslot par b :: prow par πr) (Equiv.cast _ i) = I
  obtain ⟨jl, x, jr⟩ := J
  obtain ⟨il, y, ir⟩ := I
  simp only
  rw [← length_pw par πl jl, kern_mat par A _ _ _ _ _ _ (by rw [length_pw, length_pw])]
  simp only [(slotWord_injective par πl).eq_iff, (slotWord_injective par πr).eq_iff, pblk]

/-- The printed exchange of a strand crossing. -/
def crossSlots (πl πr : List Bool) (b b' : Bool) :
    Moves K (prow par (πl ++ b :: b' :: πr)) (prow par (πl ++ b' :: b :: πr)) :=
  (Moves.single (Move.exch (prow par πl) (prow par πr) (pslot par b) (pslot par b'))).castRows
    (prow_append par πl (b :: b' :: πr)) (prow_append par πl (b' :: b :: πr))

theorem rep_crossC (πl πr : List Bool) (b b' : Bool) :
    SlotRep par (kern (K := K) par [.cross πl.length]) (πl ++ b :: b' :: πr) (πl ++ b' :: b :: πr)
      (crossSlots par πl πr b b') := by
  intro j i
  rw [crossSlots, Moves.eval_castRows, Moves.eval_single, Move.eval_exch,
    slotWord_append₂ par πl πr b' b (congrArg RowIdx (prow_append par πl (b' :: b :: πr)).symm) j,
    slotWord_append₂ par πl πr b b' (congrArg RowIdx (prow_append par πl (b :: b' :: πr)).symm) i]
  generalize rowAppend (prow par πl) (pslot par b' :: pslot par b :: prow par πr) (Equiv.cast _ j) = J
  generalize rowAppend (prow par πl) (pslot par b :: pslot par b' :: prow par πr) (Equiv.cast _ i) = I
  obtain ⟨jl, x, x', jr⟩ := J
  obtain ⟨il, y, y', ir⟩ := I
  simp only
  rw [← length_pw par πl jl, kern_cross par _ _ _ _ _ _ _ _ (by rw [length_pw, length_pw])]
  simp only [(slotWord_injective par πl).eq_iff, (slotWord_injective par πr).eq_iff, (pe_injective par _).eq_iff, par_pe,
    bitSign_bitOf_mul]
  have hs : exchSign (K := K) b' b = exchSign b b' := by cases b <;> cases b' <;> rfl
  rw [hs]
  show (if _ then exchSign (K := K) b b' else 0) = _
  by_cases h : jl = il ∧ x' = y ∧ x = y' ∧ jr = ir
  · rw [if_pos h, if_pos ⟨h.1, h.2.2.2, h.2.2.1, h.2.1⟩]
  · rw [if_neg h, if_neg]
    rintro ⟨h1, h2, h3, h4⟩
    exact h ⟨h1, h4, h3, h2⟩

theorem Moves.eval_pair {ρ ρ' ρ'' : List Slot} (m : Move K ρ ρ') (m' : Move K ρ' ρ'') :
    (Moves.cons m (Moves.single m')).eval = m'.eval * m.eval := by
  simp [Moves.eval, Moves.single]

theorem rowAppend_symm_apply' (l ρ : List Slot) (p : RowIdx l × RowIdx ρ) :
    rowAppend l ρ ((rowAppend l ρ).symm p) = p := Equiv.apply_symm_apply _ _

/-- A coordinate of a row with a first slot. -/
def rcons {s : Slot} {ρ : List Slot} (x : Fin s.dim) (j : RowIdx ρ) : RowIdx (s :: ρ) := (x, j)

@[simp] theorem rcons_fst {s : Slot} {ρ : List Slot} (x : Fin s.dim) (j : RowIdx ρ) :
    Prod.fst (α := Fin s.dim) (β := RowIdx ρ) (rcons x j) = x := rfl

@[simp] theorem rcons_snd {s : Slot} {ρ : List Slot} (x : Fin s.dim) (j : RowIdx ρ) :
    Prod.snd (α := Fin s.dim) (β := RowIdx ρ) (rcons x j) = j := rfl

theorem rcons_eq_iff {s : Slot} {ρ : List Slot} (x x' : Fin s.dim) (j j' : RowIdx ρ) :
    rcons x j = rcons x' j' ↔ x = x' ∧ j = j' := Prod.mk.injEq _ _ _ _ ▸ Iff.rfl

theorem pair_eq_iff {s : Slot} {ρ : List Slot} (x x' : Fin s.dim) (j j' : RowIdx ρ) :
    @Eq (RowIdx (s :: ρ)) (x, j) (x', j') ↔ x = x' ∧ j = j' := Prod.mk.injEq _ _ _ _ ▸ Iff.rfl

theorem sum_rowIdx_cons {M : Type} [AddCommMonoid M] (s : Slot) (ρ : List Slot) (g : RowIdx (s :: ρ) → M) :
    ∑ y, g y = ∑ x : Fin s.dim, ∑ y : RowIdx ρ, g (rcons x y) :=
  Fintype.sum_prod_type g

theorem sum_rowAppend₂ {M : Type} [AddCommMonoid M] (l r : List Slot) (s s' : Slot)
    (f : RowIdx (l ++ s :: s' :: r) → M) :
    ∑ k, f k = ∑ kl, ∑ x, ∑ y, ∑ kr, f ((rowAppend l (s :: s' :: r)).symm (kl, rcons x (rcons y kr))) := by
  rw [← (rowAppend l (s :: s' :: r)).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun kl _ => ?_
  rw [sum_rowIdx_cons]
  exact Finset.sum_congr rfl fun x _ => sum_rowIdx_cons s' r _

/-- The printed matrix and cap of a strand cap. -/
def capSlots (πl πr : List Bool) (b b' : Bool) (A : Matrix (Fin d) (Fin d) K) :
    Moves K (prow par (πl ++ b :: b' :: πr)) (prow par (πl ++ πr)) :=
  (Moves.cons (Move.mat (prow par πl) (pslot par b' :: prow par πr) (pblk par A b b'))
    (Moves.single (Move.cap (prow par πl) (prow par πr) (pslot par b')))).castRows
    (prow_append par πl (b :: b' :: πr)) (prow_append par πl πr)

theorem rep_capC (πl πr : List Bool) (b b' : Bool) (A : Matrix (Fin d) (Fin d) K) :
    SlotRep par (kern par [.cap πl.length A]) (πl ++ b :: b' :: πr) (πl ++ πr) (capSlots par πl πr b b' A) := by
  intro j i
  rw [capSlots, Moves.eval_castRows, Moves.eval_pair, Matrix.mul_apply, sum_rowAppend₂]
  simp only [Move.eval_cap, Move.eval_mat, rowAppend_symm_apply']
  rw [slotWord_append par πl πr (congrArg RowIdx (prow_append par πl πr).symm) j,
    slotWord_append₂ par πl πr b b' (congrArg RowIdx (prow_append par πl (b :: b' :: πr)).symm) i]
  generalize rowAppend (prow par πl) (prow par πr) (Equiv.cast _ j) = J
  generalize rowAppend (prow par πl) (pslot par b :: pslot par b' :: prow par πr) (Equiv.cast _ i) = I
  obtain ⟨jl, jr⟩ := J
  obtain ⟨il, y, y', ir⟩ := I
  simp only
  rw [← length_pw par πl jl, kern_cap par A _ _ _ _ _ _ (by rw [length_pw, length_pw])]
  simp only [(slotWord_injective par πl).eq_iff, (slotWord_injective par πr).eq_iff, pblk, Prod.mk.injEq, ite_and, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [rcons_fst, rcons_snd]
  by_cases h1 : jl = il <;> by_cases h2 : jr = ir <;> simp [h1, h2, rcons, pair_eq_iff]

/-- The printed cup and matrix of a strand cup. -/
def cupSlots (πl πr : List Bool) (b b' : Bool) (A : Matrix (Fin d) (Fin d) K) :
    Moves K (prow par (πl ++ πr)) (prow par (πl ++ b :: b' :: πr)) :=
  (Moves.cons (Move.cup (prow par πl) (prow par πr) (pslot par b'))
    (Moves.single (Move.mat (prow par πl) (pslot par b' :: prow par πr) (pblk par Aᵀ b' b)))).castRows
    (prow_append par πl πr) (prow_append par πl (b :: b' :: πr))

theorem rep_cupC (πl πr : List Bool) (b b' : Bool) (A : Matrix (Fin d) (Fin d) K) :
    SlotRep par (kern par [.cup πl.length A]) (πl ++ πr) (πl ++ b :: b' :: πr) (cupSlots par πl πr b b' A) := by
  intro j i
  rw [cupSlots, Moves.eval_castRows, Moves.eval_pair, Matrix.mul_apply, sum_rowAppend₂]
  simp only [Move.eval_cup, Move.eval_mat, rowAppend_symm_apply']
  rw [slotWord_append par πl πr (congrArg RowIdx (prow_append par πl πr).symm) i,
    slotWord_append₂ par πl πr b b' (congrArg RowIdx (prow_append par πl (b :: b' :: πr)).symm) j]
  generalize rowAppend (prow par πl) (prow par πr) (Equiv.cast _ i) = I
  generalize rowAppend (prow par πl) (pslot par b :: pslot par b' :: prow par πr) (Equiv.cast _ j) = J
  obtain ⟨il, ir⟩ := I
  obtain ⟨jl, x, x', jr⟩ := J
  simp only
  rw [← length_pw par πl jl, kern_cup par A _ _ _ _ _ _ (by rw [length_pw, length_pw])]
  simp only [(slotWord_injective par πl).eq_iff, (slotWord_injective par πr).eq_iff, pblk, transpose_apply, Prod.mk.injEq,
    ite_and, mul_ite, ite_mul, one_mul, zero_mul, mul_zero, mul_one, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  simp only [rcons_fst, rcons_snd]
  by_cases h1 : jl = il <;> by_cases h2 : jr = ir <;> simp [h1, h2, rcons, pair_eq_iff]

/-! ## Where the nonzero entries of the strand moves lie -/

/-- The parity pattern of a word. -/
abbrev pat (w : List (Fin d)) : List Bool := w.map (boolOf ∘ par)

theorem exists_pw_iff (π : List Bool) (w : List (Fin d)) : (∃ j, w = slotWord par π j) ↔ pat par w = π :=
  ⟨fun ⟨j, hj⟩ => hj ▸ pattern_pw par π j, fun h => (exists_pw par π w h).imp fun _ hj => hj.symm⟩

theorem pat_append_cons (wl wr : List (Fin d)) (e : Fin d) :
    pat par (wl ++ e :: wr) = pat par wl ++ boolOf (par e) :: pat par wr := by simp [pat]

theorem exists_split₀ {α : Type} (y : List α) {n : ℕ} (hn : n ≤ y.length) : ∃ yl yr, y = yl ++ yr ∧ yl.length = n :=
  ⟨y.take n, y.drop n, (List.take_append_drop n y).symm, by simp [hn]⟩

theorem exists_split₁ {α : Type} (y : List α) {n : ℕ} (hn : n < y.length) :
    ∃ yl a yr, y = yl ++ a :: yr ∧ yl.length = n := by
  refine ⟨y.take n, y[n], y.drop (n + 1), ?_, by simp [hn.le]⟩
  rw [← List.drop_eq_getElem_cons hn, List.take_append_drop]

theorem exists_split₂ {α : Type} (y : List α) {n : ℕ} (hn : n + 1 < y.length) :
    ∃ yl a c yr, y = yl ++ a :: c :: yr ∧ yl.length = n := by
  refine ⟨y.take n, y[n], y[n + 1], y.drop (n + 2), ?_, by simp; omega⟩
  rw [← List.drop_eq_getElem_cons hn, ← List.drop_eq_getElem_cons (by omega), List.take_append_drop]

theorem slotWord_mid₁ (πl πr : List Bool) (b : Bool) (i : RowIdx (prow par (πl ++ b :: πr))) :
    ∃ xl e xr, slotWord par (πl ++ b :: πr) i = xl ++ e :: xr ∧ pat par xl = πl ∧ boolOf (par e) = b ∧
      pat par xr = πr ∧ xl.length = πl.length := by
  rw [slotWord_append₁ par πl πr b (congrArg RowIdx (prow_append par πl (b :: πr)).symm) i]
  exact ⟨_, _, _, rfl, pattern_pw par _ _, boolOf_par_pe par _ _, pattern_pw par _ _, length_pw par _ _⟩

theorem slotWord_mid₂ (πl πr : List Bool) (b b' : Bool) (i : RowIdx (prow par (πl ++ b :: b' :: πr))) :
    ∃ xl e e' xr, slotWord par (πl ++ b :: b' :: πr) i = xl ++ e :: e' :: xr ∧ pat par xl = πl ∧ boolOf (par e) = b ∧
      boolOf (par e') = b' ∧ pat par xr = πr ∧ xl.length = πl.length := by
  rw [slotWord_append₂ par πl πr b b' (congrArg RowIdx (prow_append par πl (b :: b' :: πr)).symm) i]
  exact ⟨_, _, _, _, rfl, pattern_pw par _ _, boolOf_par_pe par _ _, boolOf_par_pe par _ _, pattern_pw par _ _,
    length_pw par _ _⟩

theorem slotWord_mid₀ (πl πr : List Bool) (i : RowIdx (prow par (πl ++ πr))) :
    ∃ xl xr, slotWord par (πl ++ πr) i = xl ++ xr ∧ pat par xl = πl ∧ pat par xr = πr ∧ xl.length = πl.length := by
  rw [slotWord_append par πl πr (congrArg RowIdx (prow_append par πl πr).symm) i]
  exact ⟨_, _, rfl, pattern_pw par _ _, pattern_pw par _ _, length_pw par _ _⟩

/-- **The outputs of a strand matrix**, read forwards. -/
theorem supp_mat_fwd (πl πr : List Bool) (b b' : Bool) (A : Matrix (Fin d) (Fin d) K)
    (hA : ∀ u z, A u z ≠ 0 → boolOf (par z) = b → boolOf (par u) = b') (i : RowIdx (prow par (πl ++ b :: πr)))
    (y : List (Fin d)) (h : kern par [.mat πl.length A] y (slotWord par (πl ++ b :: πr) i) ≠ 0) :
    ∃ j, y = slotWord par (πl ++ b' :: πr) j := by
  obtain ⟨z, hn, hz, hset⟩ := exists_of_kern_mat_ne par h
  obtain ⟨xl, e, xr, hx, hxl, he, hxr, hlx⟩ := slotWord_mid₁ par πl πr b i
  obtain ⟨yl, a, yr, rfl, hly⟩ := exists_split₁ y hn
  rw [hx, ← hly, set_mid, append_cons_inj (by rw [hly, hlx])] at hset
  obtain ⟨rfl, rfl, rfl⟩ := hset
  have hat : at' (yl ++ a :: yr) πl.length = a := by rw [← hly]; simp [at']
  rw [hat] at hz
  rw [exists_pw_iff, pat_append_cons, hxl, hxr, hA a z hz he]

/-- **The inputs of a strand matrix**, read backwards. -/
theorem supp_mat_bwd (πl πr : List Bool) (b b' : Bool) (A : Matrix (Fin d) (Fin d) K)
    (hA : ∀ u z, A u z ≠ 0 → boolOf (par u) = b' → boolOf (par z) = b) (j : RowIdx (prow par (πl ++ b' :: πr)))
    (x : List (Fin d)) (h : kern par [.mat πl.length A] (slotWord par (πl ++ b' :: πr) j) x ≠ 0) :
    ∃ i, x = slotWord par (πl ++ b :: πr) i := by
  obtain ⟨z, hn, hz, hset⟩ := exists_of_kern_mat_ne par h
  obtain ⟨yl, e, yr, hy, hyl, he, hyr, hly⟩ := slotWord_mid₁ par πl πr b' j
  rw [hy] at hz hset
  have hat : at' (yl ++ e :: yr) πl.length = e := by rw [← hly]; simp [at']
  rw [hat] at hz
  rw [← hly, set_mid] at hset
  rw [← hset, exists_pw_iff, pat_append_cons, hyl, hyr, hA e z hz he]

theorem supp_cross_fwd (πl πr : List Bool) (b b' : Bool) (i : RowIdx (prow par (πl ++ b :: b' :: πr)))
    (y : List (Fin d)) (h : kern (K := K) par [.cross πl.length] y (slotWord par (πl ++ b :: b' :: πr) i) ≠ 0) :
    ∃ j, y = slotWord par (πl ++ b' :: b :: πr) j := by
  obtain ⟨hn, hsw⟩ := exists_of_kern_cross_ne par h
  obtain ⟨xl, e, e', xr, hx, hxl, he, he', hxr, hlx⟩ := slotWord_mid₂ par πl πr b b' i
  obtain ⟨yl, a, c, yr, rfl, hly⟩ := exists_split₂ y hn
  rw [hx, ← hly, swapAt_mid, append_cons_inj (by rw [hly, hlx]), List.cons.injEq] at hsw
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hsw
  rw [exists_pw_iff, pat_append_cons, hxl]
  simp [he, he', ← hxr]

theorem supp_cross_bwd (πl πr : List Bool) (b b' : Bool) (j : RowIdx (prow par (πl ++ b' :: b :: πr)))
    (x : List (Fin d)) (h : kern (K := K) par [.cross πl.length] (slotWord par (πl ++ b' :: b :: πr) j) x ≠ 0) :
    ∃ i, x = slotWord par (πl ++ b :: b' :: πr) i := by
  obtain ⟨-, hsw⟩ := exists_of_kern_cross_ne par h
  obtain ⟨yl, e, e', yr, hy, hyl, he, he', hyr, hly⟩ := slotWord_mid₂ par πl πr b' b j
  rw [hy, ← hly, swapAt_mid] at hsw
  rw [← hsw, exists_pw_iff, pat_append_cons, hyl]
  simp [he, he', ← hyr]

theorem supp_cap_fwd (πl πr : List Bool) (b b' : Bool) (A : Matrix (Fin d) (Fin d) K)
    (i : RowIdx (prow par (πl ++ b :: b' :: πr))) (y : List (Fin d))
    (h : kern par [.cap πl.length A] y (slotWord par (πl ++ b :: b' :: πr) i) ≠ 0) : ∃ j, y = slotWord par (πl ++ πr) j := by
  obtain ⟨a, c, hn, hins⟩ := exists_of_kern_cap_ne par h
  obtain ⟨xl, e, e', xr, hx, hxl, -, -, hxr, hlx⟩ := slotWord_mid₂ par πl πr b b' i
  obtain ⟨yl, yr, rfl, hly⟩ := exists_split₀ y hn
  rw [hx, ← hly, insertTwo_mid, append_cons_inj (by rw [hly, hlx]), List.cons.injEq] at hins
  obtain ⟨rfl, -, -, rfl⟩ := hins
  rw [exists_pw_iff, pat, List.map_append, ← pat, ← pat, hxl, hxr]

theorem supp_cup_bwd (πl πr : List Bool) (b b' : Bool) (A : Matrix (Fin d) (Fin d) K)
    (j : RowIdx (prow par (πl ++ b :: b' :: πr))) (x : List (Fin d))
    (h : kern par [.cup πl.length A] (slotWord par (πl ++ b :: b' :: πr) j) x ≠ 0) : ∃ i, x = slotWord par (πl ++ πr) i := by
  obtain ⟨-, her⟩ := exists_of_kern_cup_ne par h
  obtain ⟨yl, e, e', yr, hy, hyl, -, -, hyr, hly⟩ := slotWord_mid₂ par πl πr b b' j
  rw [hy, ← hly, eraseTwo_mid] at her
  rw [← her, exists_pw_iff, pat, List.map_append, ← pat, ← pat, hyl, hyr]

/-! ## Composites of the moves of a program -/

theorem ofFn_getElem_pw (π : List Bool) {n : ℕ} (hn : π.length = n) (k : RowIdx (prow par π)) :
    List.ofFn (fun t : Fin n => (slotWord par π k)[t.1]'(by rw [length_pw, hn]; exact t.2)) = slotWord par π k :=
  List.ext_getElem (by simp [length_pw, hn]) (by simp)

/-- A sum over the words of a length of a function supported on the words of a parity pattern is the sum over
the coordinates of its row. -/
theorem sum_fn_pw (π : List Bool) {n : ℕ} (hn : π.length = n) (f : List (Fin d) → K)
    (hf : ∀ w, w.length = n → f w ≠ 0 → ∃ k, w = slotWord par π k) :
    ∑ z : Fin n → Fin d, f (List.ofFn z) = ∑ k, f (slotWord par π k) := by
  symm
  refine Finset.sum_bij_ne_zero (fun k _ _ t => (slotWord par π k)[t.1]'(by rw [length_pw, hn]; exact t.2))
    (fun _ _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro k _ _ k' _ _ he
    have h1 := ofFn_getElem_pw par π hn k
    have h2 := ofFn_getElem_pw par π hn k'
    rw [he] at h1
    exact slotWord_injective par π (h1.symm.trans h2)
  · intro z _ hz
    obtain ⟨k, hk⟩ := hf _ (List.length_ofFn) hz
    refine ⟨k, Finset.mem_univ _, by rw [← hk]; exact hz, ?_⟩
    funext t
    simp only [← hk, List.getElem_ofFn]
  · intro k _ _
    rw [ofFn_getElem_pw par π hn k]

/-- **The composite of two represented programs** represents their concatenation, when the entries of the
product are supported on the words of the middle pattern. -/
theorem rep_append {P Q : List (SMove K d)} {π π₁ π₂ : List Bool} {c : Moves K (prow par π) (prow par π₁)}
    {c' : Moves K (prow par π₁) (prow par π₂)} (hP : SlotRep par (kern par P) π π₁ c)
    (hQ : SlotRep par (kern par Q) π₁ π₂ c') (hR : InRange P π.length) (hw : widthOut P π.length = π₁.length)
    (hS : ∀ j i w, w.length = π₁.length → kern par Q (slotWord par π₂ j) w * kern par P w (slotWord par π i) ≠ 0 →
      ∃ k, w = slotWord par π₁ k) :
    SlotRep par (kern par (P ++ Q)) π π₂ (c.append c') := by
  intro j i
  rw [Moves.eval_append, Matrix.mul_apply, kern_append par P Q _ _ (by rw [length_pw]; exact hR),
    sum_fn_pw par π₁ (by rw [length_pw, hw]) _ (fun w hw' => hS j i w (by rw [hw', length_pw, hw]))]
  exact Finset.sum_congr rfl fun k _ => by rw [hP, hQ]

/-- A move that is a cup. -/
def IsCupMove : SMove K d → Prop
  | .cup _ _ => True
  | _ => False

/-- A move that is a cap. -/
def IsCapMove : SMove K d → Prop
  | .cap _ _ => True
  | _ => False

/-- **All the caps of a program come before all its cups.** -/
def CapsFirst (P : List (SMove K d)) : Prop :=
  ∃ P₁ P₂, P = P₁ ++ P₂ ∧ (∀ m ∈ P₁, ¬ IsCupMove m) ∧ (∀ m ∈ P₂, ¬ IsCapMove m)

/-- The matrices of a move that its printed moves use in blocks: of a matrix and of a cap its matrix, of a cup the
transpose of its matrix. -/
def moveMats : SMove K d → List (Matrix (Fin d) (Fin d) K)
  | .mat _ A => [A]
  | .cap _ A => [A]
  | .cup _ A => [Aᵀ]
  | .cross _ => []

/-- **The table of blocks** of a set of matrices between parity slots, as fixed data of printed moves. -/
def blkTable (Ms : Set (Matrix (Fin d) (Fin d) K)) : Set (Σ μ μ' : List Slot, Matrix (RowIdx μ') (RowIdx μ) K) :=
  {x | ∃ M ∈ Ms, ∃ b b' : Bool, x = ⟨[pslot par b], [pslot par b'], moveSlotMat (pblk par M b b')⟩}

theorem rep_nil (π : List Bool) : SlotRep par (kern (K := K) par []) π π (Moves.nil (prow par π)) := by
  intro j i
  simp only [Moves.eval, Matrix.one_apply, kern, run, List.foldl_nil, delta, (slotWord_injective par π).eq_iff]

theorem supp_nil (π : List Bool) (i : RowIdx (prow par π)) (y : List (Fin d))
    (h : kern (K := K) par [] y (slotWord par π i) ≠ 0) : ∃ j, y = slotWord par π j := by
  simp only [kern, run, List.foldl_nil, delta] at h
  split_ifs at h with hy
  · exact ⟨i, hy⟩
  · exact absurd rfl h

theorem matSlots_length (πl πr : List Bool) (b b' : Bool) (A : Matrix (Fin d) (Fin d) K) :
    (matSlots par πl πr b b' A).length = 1 := by
  rw [matSlots, Moves.length_castRows]; rfl

theorem matSlots_data (πl πr : List Bool) (b b' : Bool) (A : Matrix (Fin d) (Fin d) K) :
    (matSlots par πl πr b b' A).data = [⟨[pslot par b], [pslot par b'], moveSlotMat (pblk par A b b')⟩] := by
  rw [matSlots, Moves.data_castRows]; rfl

theorem crossSlots_length (πl πr : List Bool) (b b' : Bool) : (crossSlots (K := K) par πl πr b b').length = 1 := by
  rw [crossSlots, Moves.length_castRows]; rfl

theorem crossSlots_data (πl πr : List Bool) (b b' : Bool) : (crossSlots (K := K) par πl πr b b').data = [] := by
  rw [crossSlots, Moves.data_castRows]; rfl

theorem capSlots_length (πl πr : List Bool) (b b' : Bool) (A : Matrix (Fin d) (Fin d) K) :
    (capSlots par πl πr b b' A).length = 2 := by
  rw [capSlots, Moves.length_castRows]; rfl

theorem capSlots_data (πl πr : List Bool) (b b' : Bool) (A : Matrix (Fin d) (Fin d) K) :
    (capSlots par πl πr b b' A).data = [⟨[pslot par b], [pslot par b'], moveSlotMat (pblk par A b b')⟩] := by
  rw [capSlots, Moves.data_castRows]; rfl

theorem cupSlots_length (πl πr : List Bool) (b b' : Bool) (A : Matrix (Fin d) (Fin d) K) :
    (cupSlots par πl πr b b' A).length = 2 := by
  rw [cupSlots, Moves.length_castRows]; rfl

theorem cupSlots_data (πl πr : List Bool) (b b' : Bool) (A : Matrix (Fin d) (Fin d) K) :
    (cupSlots par πl πr b b' A).data = [⟨[pslot par b'], [pslot par b], moveSlotMat (pblk par Aᵀ b' b)⟩] := by
  rw [cupSlots, Moves.data_castRows]; rfl

theorem bitOf_eq_of_boolOf {z : ZMod 2} {b : Bool} (h : boolOf z = b) : z = bitOf b := by
  rw [← h, bitOf_boolOf]

/-- **One move of a program without cups, read forwards.** -/
theorem single_fwd (Ms : Set (Matrix (Fin d) (Fin d) K)) (m : SMove K d) (π : List Bool)
    (hR : MoveInRange m π.length) (hc : ¬ IsCupMove m) (hH : ∃ s, MoveHomog par (m, s))
    (hM : ∀ M ∈ moveMats m, M ∈ Ms) :
    ∃ (π₁ : List Bool) (c : Moves K (prow par π) (prow par π₁)), π₁.length = widthAfter m π.length ∧
      SlotRep par (kern par [m]) π π₁ c ∧ c.length ≤ 2 ∧ (∀ x ∈ c.data, x ∈ blkTable par Ms) ∧
      (∀ i y, kern par [m] y (slotWord par π i) ≠ 0 → ∃ j, y = slotWord par π₁ j) := by
  cases m with
  | mat n A =>
    obtain ⟨s, hs⟩ := hH
    obtain ⟨πl, b, πr, rfl, rfl⟩ := exists_split₁ π hR
    refine ⟨πl ++ boolOf (bitOf b + s) :: πr, matSlots par πl πr b _ A, by simp [widthAfter], rep_matC par πl πr b _ A,
      by rw [matSlots_length]; omega, ?_, ?_⟩
    · intro x hx
      rw [matSlots_data, List.mem_singleton] at hx
      exact ⟨A, hM A (by simp [moveMats]), b, _, hx⟩
    · refine supp_mat_fwd par πl πr b _ A fun u z hu hz => ?_
      rw [hs z u hu, bitOf_eq_of_boolOf hz]
  | cross n =>
    obtain ⟨πl, b, b', πr, rfl, rfl⟩ := exists_split₂ π hR
    refine ⟨πl ++ b' :: b :: πr, crossSlots par πl πr b b', by simp [widthAfter], rep_crossC par πl πr b b',
      by rw [crossSlots_length]; omega, ?_, supp_cross_fwd par πl πr b b'⟩
    intro x hx
    rw [crossSlots_data] at hx
    exact absurd hx (List.not_mem_nil)
  | cap n A =>
    obtain ⟨πl, b, b', πr, rfl, rfl⟩ := exists_split₂ π hR
    refine ⟨πl ++ πr, capSlots par πl πr b b' A, by simp [widthAfter]; omega, rep_capC par πl πr b b' A,
      by rw [capSlots_length], ?_, supp_cap_fwd par πl πr b b' A⟩
    intro x hx
    rw [capSlots_data, List.mem_singleton] at hx
    exact ⟨A, hM A (by simp [moveMats]), b, b', hx⟩
  | cup n A => exact absurd trivial hc

/-- **One move of a program without caps, read backwards.** -/
theorem single_bwd (Ms : Set (Matrix (Fin d) (Fin d) K)) (m : SMove K d) (k : ℕ) (π' : List Bool)
    (hR : MoveInRange m k) (hk : π'.length = widthAfter m k) (hc : ¬ IsCapMove m)
    (hH : ∃ s, MoveHomog par (m, s)) (hM : ∀ M ∈ moveMats m, M ∈ Ms) :
    ∃ (π₀ : List Bool) (c : Moves K (prow par π₀) (prow par π')), π₀.length = k ∧
      SlotRep par (kern par [m]) π₀ π' c ∧ c.length ≤ 2 ∧ (∀ x ∈ c.data, x ∈ blkTable par Ms) ∧
      (∀ j x, kern par [m] (slotWord par π' j) x ≠ 0 → ∃ i, x = slotWord par π₀ i) := by
  cases m with
  | mat n A =>
    obtain ⟨s, hs⟩ := hH
    simp only [widthAfter, MoveInRange] at hk hR
    obtain ⟨πl, b', πr, rfl, rfl⟩ := exists_split₁ π' (hk ▸ hR)
    refine ⟨πl ++ boolOf (bitOf b' - s) :: πr, matSlots par πl πr _ b' A, by simpa using hk,
      rep_matC par πl πr _ b' A, by rw [matSlots_length]; omega, ?_, ?_⟩
    · intro x hx
      rw [matSlots_data, List.mem_singleton] at hx
      exact ⟨A, hM A (by simp [moveMats]), _, b', hx⟩
    · refine supp_mat_bwd par πl πr _ b' A fun u z hu hz => ?_
      have e := hs z u hu
      rw [bitOf_eq_of_boolOf hz] at e
      rw [e]
      ring_nf
  | cross n =>
    simp only [widthAfter, MoveInRange] at hk hR
    obtain ⟨πl, b', b, πr, rfl, rfl⟩ := exists_split₂ π' (hk ▸ hR)
    refine ⟨πl ++ b :: b' :: πr, crossSlots par πl πr b b', by simpa using hk, rep_crossC par πl πr b b',
      by rw [crossSlots_length]; omega, ?_, supp_cross_bwd par πl πr b b'⟩
    intro x hx
    rw [crossSlots_data] at hx
    exact absurd hx (List.not_mem_nil)
  | cup n A =>
    simp only [widthAfter, MoveInRange] at hk hR
    obtain ⟨πl, b, b', πr, rfl, rfl⟩ := exists_split₂ π' (n := n) (by omega)
    refine ⟨πl ++ πr, cupSlots par πl πr b b' A, by simp at hk ⊢; omega, rep_cupC par πl πr b b' A,
      by rw [cupSlots_length], ?_, supp_cup_bwd par πl πr b b' A⟩
    intro x hx
    rw [cupSlots_data, List.mem_singleton] at hx
    exact ⟨Aᵀ, hM Aᵀ (by simp [moveMats]), b', b, hx⟩
  | cap n A => exact absurd trivial hc

/-! ## The two phases of a program whose caps come first -/

theorem exists_mid_of_kern_append_ne {P Q : List (SMove K d)} {y x : List (Fin d)} (hR : InRange P x.length)
    (h : kern par (P ++ Q) y x ≠ 0) :
    ∃ w, w.length = widthOut P x.length ∧ kern par Q y w ≠ 0 ∧ kern par P w x ≠ 0 := by
  rw [kern_append par P Q _ _ hR] at h
  obtain ⟨z, -, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨_, List.length_ofFn, left_ne_zero_of_mul hz, right_ne_zero_of_mul hz⟩

/-- **The forward phase**: a program without cups, read forwards from a parity pattern. -/
theorem fwd_phase (Ms : Set (Matrix (Fin d) (Fin d) K)) :
    ∀ (P : List (SMove K d)) (π : List Bool), InRange P π.length → (∀ m ∈ P, ¬ IsCupMove m) →
      (∀ m ∈ P, ∃ s, MoveHomog par (m, s)) → (∀ m ∈ P, ∀ M ∈ moveMats m, M ∈ Ms) →
      ∃ (π₁ : List Bool) (c : Moves K (prow par π) (prow par π₁)), π₁.length = widthOut P π.length ∧
        SlotRep par (kern par P) π π₁ c ∧ c.length ≤ 2 * P.length ∧ (∀ x ∈ c.data, x ∈ blkTable par Ms) ∧
        (∀ i y, kern par P y (slotWord par π i) ≠ 0 → ∃ j, y = slotWord par π₁ j)
  | [], π, _, _, _, _ => ⟨π, Moves.nil _, rfl, rep_nil par π, le_refl _, by simp [Moves.data], supp_nil par π⟩
  | m :: P, π, ⟨hm, hP⟩, hc, hH, hM => by
    obtain ⟨π₁, c₁, hl₁, hr₁, hn₁, hd₁, hs₁⟩ := single_fwd par Ms m π hm (hc m List.mem_cons_self)
      (hH m List.mem_cons_self) (hM m List.mem_cons_self)
    obtain ⟨π₂, c₂, hl₂, hr₂, hn₂, hd₂, hs₂⟩ := fwd_phase Ms P π₁ (hl₁ ▸ hP)
      (fun m' h => hc m' (List.mem_cons_of_mem _ h)) (fun m' h => hH m' (List.mem_cons_of_mem _ h))
      (fun m' h => hM m' (List.mem_cons_of_mem _ h))
    refine ⟨π₂, c₁.append c₂, by rw [hl₂, hl₁]; rfl, ?_, ?_, ?_, ?_⟩
    · exact rep_append par (P := [m]) hr₁ hr₂ ⟨hm, trivial⟩ hl₁.symm
        fun j i w _ hw => hs₁ i w (right_ne_zero_of_mul hw)
    · rw [Moves.length_append]; simp only [List.length_cons]; omega
    · intro x hx
      rw [Moves.data_append, List.mem_append] at hx
      exact hx.elim (hd₁ x) (hd₂ x)
    · intro i y hy
      obtain ⟨w, -, hw₁, hw₂⟩ := exists_mid_of_kern_append_ne par (P := [m]) (Q := P)
        (by rw [length_pw]; exact ⟨hm, trivial⟩) hy
      obtain ⟨k, rfl⟩ := hs₁ i w hw₂
      exact hs₂ k y hw₁

/-- **The backward phase**: a program without caps, read backwards from a parity pattern of its output. -/
theorem bwd_phase (Ms : Set (Matrix (Fin d) (Fin d) K)) :
    ∀ (P : List (SMove K d)) (k : ℕ) (π' : List Bool), InRange P k → widthOut P k = π'.length →
      (∀ m ∈ P, ¬ IsCapMove m) → (∀ m ∈ P, ∃ s, MoveHomog par (m, s)) → (∀ m ∈ P, ∀ M ∈ moveMats m, M ∈ Ms) →
      ∃ (π₀ : List Bool) (c : Moves K (prow par π₀) (prow par π')), π₀.length = k ∧
        SlotRep par (kern par P) π₀ π' c ∧ c.length ≤ 2 * P.length ∧ (∀ x ∈ c.data, x ∈ blkTable par Ms) ∧
        (∀ j x, x.length = k → kern par P (slotWord par π' j) x ≠ 0 → ∃ i, x = slotWord par π₀ i)
  | [], k, π', _, hw, _, _, _ => ⟨π', Moves.nil _, hw.symm, rep_nil par π', le_refl _, by simp [Moves.data],
      fun j x _ hx => by
        simp only [kern, run, List.foldl_nil, delta] at hx
        split_ifs at hx with h
        · exact ⟨j, h.symm⟩
        · exact absurd rfl hx⟩
  | m :: P, k, π', ⟨hm, hP⟩, hw, hc, hH, hM => by
    obtain ⟨π₁, c₂, hl₁, hr₂, hn₂, hd₂, hs₂⟩ := bwd_phase Ms P (widthAfter m k) π' hP hw
      (fun m' h => hc m' (List.mem_cons_of_mem _ h)) (fun m' h => hH m' (List.mem_cons_of_mem _ h))
      (fun m' h => hM m' (List.mem_cons_of_mem _ h))
    obtain ⟨π₀, c₁, hl₀, hr₁, hn₁, hd₁, hs₁⟩ := single_bwd par Ms m k π₁ hm hl₁ (hc m List.mem_cons_self)
      (hH m List.mem_cons_self) (hM m List.mem_cons_self)
    refine ⟨π₀, c₁.append c₂, hl₀, ?_, ?_, ?_, ?_⟩
    · exact rep_append par (P := [m]) hr₁ hr₂ ⟨hl₀ ▸ hm, trivial⟩ (by rw [hl₀, hl₁]; rfl)
        fun j i w hwl hw => hs₂ j w (by rw [hwl, hl₁]) (left_ne_zero_of_mul hw)
    · rw [Moves.length_append]; simp only [List.length_cons]; omega
    · intro x hx
      rw [Moves.data_append, List.mem_append] at hx
      exact hx.elim (hd₁ x) (hd₂ x)
    · intro j x hxl hx
      obtain ⟨w, hwl, hw₁, hw₂⟩ := exists_mid_of_kern_append_ne par (P := [m]) (Q := P)
        (by rw [hxl]; exact ⟨hm, trivial⟩) hx
      obtain ⟨i, rfl⟩ := hs₂ j w (by rw [hwl, hxl]; rfl) hw₁
      exact hs₁ i x hw₂

/-! ## The zero composite between two parity patterns -/

/-- A move with a slot added on the left of its row. -/
def Move.consSlot (s : Slot) : {ρ ρ' : List Slot} → Move K ρ ρ' → Move K (s :: ρ) (s :: ρ')
  | _, _, .mat l r A => .mat (s :: l) r A
  | _, _, .vec l r v => .vec (s :: l) r v
  | _, _, .num ρ c => .num (s :: ρ) c
  | _, _, .cup l r t => .cup (s :: l) r t
  | _, _, .cap l r t => .cap (s :: l) r t
  | _, _, .exch l r t t' => .exch (s :: l) r t t'

theorem Move.data_consSlot (s : Slot) : ∀ {ρ ρ' : List Slot} (m : Move K ρ ρ'), (m.consSlot s).data = m.data
  | _, _, .mat _ _ _ => rfl
  | _, _, .vec _ _ _ => rfl
  | _, _, .num _ _ => rfl
  | _, _, .cup _ _ _ => rfl
  | _, _, .cap _ _ _ => rfl
  | _, _, .exch _ _ _ _ => rfl

/-- A composite of moves with a slot added on the left of its rows. -/
def Moves.consSlot (s : Slot) : {ρ ρ' : List Slot} → Moves K ρ ρ' → Moves K (s :: ρ) (s :: ρ')
  | _, _, .nil ρ => .nil (s :: ρ)
  | _, _, .cons m ms => .cons (m.consSlot s) (ms.consSlot s)

theorem Moves.length_consSlot (s : Slot) : ∀ {ρ ρ' : List Slot} (p : Moves K ρ ρ'), (p.consSlot s).length = p.length
  | _, _, .nil _ => rfl
  | _, _, .cons _ ms => by simp only [Moves.consSlot, Moves.length, Moves.length_consSlot s ms]

theorem Moves.data_consSlot (s : Slot) : ∀ {ρ ρ' : List Slot} (p : Moves K ρ ρ'), (p.consSlot s).data = p.data
  | _, _, .nil _ => rfl
  | _, _, .cons m ms => by simp only [Moves.consSlot, Moves.data, Move.data_consSlot, Moves.data_consSlot s ms]

/-- **A composite of zero matrices** between two parity patterns of one length. -/
def zeroSlots : (π₁ π₀ : List Bool) → π₁.length = π₀.length → Moves K (prow par π₁) (prow par π₀)
  | [], [], _ => .nil []
  | b :: π₁, b' :: π₀, h => .cons (Move.mat [] (prow par π₁) (pblk par 0 b b'))
      ((zeroSlots π₁ π₀ (by simpa using h)).consSlot (pslot par b'))
  | [], _ :: _, h => absurd h (by simp)
  | _ :: _, [], h => absurd h (by simp)

theorem zeroSlots_eval (π₁ π₀ : List Bool) (h : π₁.length = π₀.length) (hne : π₁ ≠ π₀) :
    (zeroSlots (K := K) par π₁ π₀ h).eval = 0 := by
  match π₁, π₀, h with
  | [], [], _ => exact absurd rfl hne
  | b :: π₁, b' :: π₀, h =>
    have e : (Move.mat (K := K) [] (prow par π₁) (pblk par 0 b b')).eval = 0 := by
      funext j i
      rw [Move.eval_mat]
      simp [pblk]
    simp only [zeroSlots, Moves.eval, e, Matrix.mul_zero]

theorem zeroSlots_length : ∀ (π₁ π₀ : List Bool) (h : π₁.length = π₀.length),
    (zeroSlots (K := K) par π₁ π₀ h).length = π₀.length
  | [], [], _ => rfl
  | b :: π₁, b' :: π₀, h => by
    simp only [zeroSlots, Moves.length, Moves.length_consSlot, zeroSlots_length π₁ π₀, List.length_cons]

theorem zeroSlots_data (Ms : Set (Matrix (Fin d) (Fin d) K)) (h0 : (0 : Matrix (Fin d) (Fin d) K) ∈ Ms) :
    ∀ (π₁ π₀ : List Bool) (h : π₁.length = π₀.length), ∀ x ∈ (zeroSlots (K := K) par π₁ π₀ h).data, x ∈ blkTable par Ms
  | [], [], _ => by simp [zeroSlots, Moves.data]
  | b :: π₁, b' :: π₀, h => by
    intro x hx
    simp only [zeroSlots, Moves.data, Moves.data_consSlot, List.mem_append] at hx
    rcases hx with hx | hx
    · simp only [Move.data, Option.toList_some, List.mem_singleton] at hx
      exact ⟨0, h0, b, b', hx⟩
    · exact zeroSlots_data Ms h0 π₁ π₀ _ x hx

/-! ## Every block of a program whose caps come first -/

theorem inRange_append_iff : ∀ (P Q : List (SMove K d)) (L : ℕ),
    InRange (P ++ Q) L → InRange P L ∧ InRange Q (widthOut P L)
  | [], _, _, h => ⟨trivial, h⟩
  | _ :: P, Q, _, ⟨hm, h⟩ => ⟨⟨hm, (inRange_append_iff P Q _ h).1⟩, (inRange_append_iff P Q _ h).2⟩

theorem widthOut_le_of_noCup : ∀ (P : List (SMove K d)) (L : ℕ), (∀ m ∈ P, ¬ IsCupMove m) → widthOut P L ≤ L
  | [], _, _ => le_refl _
  | m :: P, L, h => by
    have ih := widthOut_le_of_noCup P (widthAfter m L) fun m' hm' => h m' (List.mem_cons_of_mem _ hm')
    have hm := h m List.mem_cons_self
    change widthOut P (widthAfter m L) ≤ L
    cases m with
    | mat _ _ => exact ih
    | cross _ => exact ih
    | cap _ _ => exact ih.trans (Nat.sub_le _ _)
    | cup _ _ => exact absurd trivial hm

/-- **Every block of a program whose caps come first is one composite of printed moves**: between a parity pattern
of its input and one of its output, at most `2 |P| + k` moves, with fixed data from the blocks of the matrices of
the moves and of zero. -/
theorem block_exists (Ms : Set (Matrix (Fin d) (Fin d) K)) (h0 : (0 : Matrix (Fin d) (Fin d) K) ∈ Ms)
    (P : List (SMove K d)) (k : ℕ) (hR : InRange P k) (hH : ∀ m ∈ P, ∃ s, MoveHomog par (m, s))
    (hM : ∀ m ∈ P, ∀ M ∈ moveMats m, M ∈ Ms) (hC : CapsFirst P) (π : List Bool) (hπ : π.length = k)
    (π' : List Bool) (hπ' : π'.length = widthOut P k) :
    ∃ c : Moves K (prow par π) (prow par π'), c.length ≤ 2 * P.length + k ∧
      (∀ x ∈ c.data, x ∈ blkTable par Ms) ∧ SlotRep par (kern par P) π π' c := by
  obtain ⟨P₁, P₂, rfl, h₁, h₂⟩ := hC
  obtain ⟨hR₁, hR₂⟩ := inRange_append_iff P₁ P₂ k hR
  have hH₁ := fun m hm => hH m (List.mem_append_left _ hm)
  have hH₂ := fun m hm => hH m (List.mem_append_right _ hm)
  have hM₁ := fun m hm => hM m (List.mem_append_left _ hm)
  have hM₂ := fun m hm => hM m (List.mem_append_right _ hm)
  obtain ⟨π₁, c₁, hl₁, hr₁, hn₁, hd₁, hs₁⟩ := fwd_phase par Ms P₁ π (hπ ▸ hR₁) h₁ hH₁ hM₁
  obtain ⟨π₀, c₂, hl₀, hr₂, hn₂, hd₂, hs₂⟩ := bwd_phase par Ms P₂ (widthOut P₁ k) π' hR₂
    (by rw [hπ', widthOut_append]) h₂ hH₂ hM₂
  have hwk := widthOut_le_of_noCup P₁ k h₁
  have hlen : π₁.length = π₀.length := by rw [hl₁, hl₀, hπ]
  have hdata : ∀ x ∈ c₁.data ++ c₂.data, x ∈ blkTable par Ms := fun x hx =>
    (List.mem_append.mp hx).elim (hd₁ x) (hd₂ x)
  by_cases he : π₁ = π₀
  · subst he
    refine ⟨c₁.append c₂, ?_, by rw [Moves.data_append]; exact hdata, ?_⟩
    · rw [Moves.length_append, List.length_append]; omega
    · exact rep_append par hr₁ hr₂ (hπ ▸ hR₁) (by rw [hl₁])
        fun j i w _ hw => hs₁ i w (right_ne_zero_of_mul hw)
  · refine ⟨c₁.append ((zeroSlots par π₁ π₀ hlen).append c₂), ?_, ?_, ?_⟩
    · rw [Moves.length_append, Moves.length_append, zeroSlots_length, List.length_append]; omega
    · intro x hx
      rw [Moves.data_append, Moves.data_append, List.mem_append, List.mem_append] at hx
      rcases hx with hx | hx | hx
      · exact hd₁ x hx
      · exact zeroSlots_data par Ms h0 π₁ π₀ hlen x hx
      · exact hd₂ x hx
    · intro j i
      rw [Moves.eval_append, Moves.eval_append, zeroSlots_eval par π₁ π₀ hlen he, Matrix.mul_zero, Matrix.zero_mul,
        Matrix.zero_apply, kern_append par P₁ P₂ _ _ (by rw [length_pw, hπ]; exact hR₁)]
      refine (Finset.sum_eq_zero fun z _ => ?_).symm
      by_contra hz
      obtain ⟨a, ha⟩ := hs₁ i _ (right_ne_zero_of_mul hz)
      obtain ⟨a', ha'⟩ := hs₂ j _ (by rw [List.length_ofFn, length_pw, hπ]) (left_ne_zero_of_mul hz)
      apply he
      rw [← pattern_pw par π₁ a, ← pattern_pw par π₀ a', ← ha, ← ha']

/-! ## Words of strands as sums of rows of parity slots -/

/-- **A word of `k` strands as a sum of rows of slots**: one row of parity slots for every parity pattern. -/
abbrev superRow (k : ℕ) : SumRow where
  ι := List.Vector Bool k
  row π := prow par π.1

/-- The word of strands of a coordinate of the sum of rows of parity slots. -/
def superInv (k : ℕ) (p : SumRowIdx (superRow par k)) : Fin k → Fin d :=
  fun t => (slotWord par p.1.1 p.2)[t.1]'(by rw [length_pw, p.1.2]; exact t.2)

theorem ofFn_superInv (k : ℕ) (p : SumRowIdx (superRow par k)) : List.ofFn (superInv par k p) = slotWord par p.1.1 p.2 :=
  ofFn_getElem_pw par p.1.1 p.1.2 p.2

theorem superInv_bijective (k : ℕ) : Function.Bijective (superInv par k) := by
  constructor
  · rintro ⟨π, j⟩ ⟨π', j'⟩ h
    have hw : slotWord par π.1 j = slotWord par π'.1 j' := by
      rw [← ofFn_superInv par k ⟨π, j⟩, ← ofFn_superInv par k ⟨π', j'⟩, h]
    have hπ : π = π' := Subtype.ext (by rw [← pattern_pw par π.1 j, ← pattern_pw par π'.1 j', hw])
    subst hπ
    rw [slotWord_injective par π.1 hw]
  · intro z
    let π : List.Vector Bool k := ⟨pat par (List.ofFn z), by simp⟩
    obtain ⟨j, hj⟩ := exists_pw par π.1 (List.ofFn z) rfl
    refine ⟨⟨π, j⟩, funext fun t => ?_⟩
    simp only [superInv, hj, List.getElem_ofFn]

/-- **The coordinates of a word of strands as the sum of rows of parity slots.** -/
def superEquiv (k : ℕ) : (Fin k → Fin d) ≃ SumRowIdx (superRow par k) :=
  (Equiv.ofBijective (superInv par k) (superInv_bijective par k)).symm

theorem ofFn_superEquiv_symm (k : ℕ) (p : SumRowIdx (superRow par k)) :
    List.ofFn ((superEquiv par k).symm p) = slotWord par p.1.1 p.2 := ofFn_superInv par k p

/-- The matrices of a program used in its blocks, and zero. -/
def strandMats (P : List (SMove K d)) : Set (Matrix (Fin d) (Fin d) K) := {M | M = 0 ∨ ∃ m ∈ P, M ∈ moveMats m}

/-- **The table of a program**: the blocks between parity slots of the matrices of its moves (of the transposes
for its cups) and of zero. -/
def strandTable (P : List (SMove K d)) : Set (Σ μ μ' : List Slot, Matrix (RowIdx μ') (RowIdx μ) K) :=
  blkTable par (strandMats P)

theorem blkTable_finite {Ms : Set (Matrix (Fin d) (Fin d) K)} (hMs : Ms.Finite) : (blkTable par Ms).Finite := by
  refine ((hMs.prod (Set.finite_univ (α := Bool × Bool))).image
    fun t => (⟨[pslot par t.2.1], [pslot par t.2.2], moveSlotMat (pblk par t.1 t.2.1 t.2.2)⟩ :
      Σ μ μ' : List Slot, Matrix (RowIdx μ') (RowIdx μ) K)).subset ?_
  rintro x ⟨M, hM, b, b', rfl⟩
  exact ⟨(M, b, b'), ⟨hM, Set.mem_univ _⟩, rfl⟩

open Classical in
/-- **The table of a program is finite.** -/
theorem strandTable_finite (P : List (SMove K d)) : (strandTable (K := K) par P).Finite := by
  refine blkTable_finite par (((0 :: P.flatMap moveMats).toFinset.finite_toSet).subset ?_)
  rintro M (rfl | ⟨m, hm, hM⟩)
  · simp
  · simp only [Finset.coe_insert, List.toFinset_cons, Set.mem_insert_iff, Finset.mem_coe, List.mem_toFinset,
      List.mem_flatMap]
    exact Or.inr ⟨m, hm, hM⟩

/-- **Every array of a strand program has slot form** (Lemma 17.27, "Every array has slot form", for matrix
summands with a parity): for a program of homogeneous moves from `k` strands whose caps come before its cups, its
matrix, read on the sums of rows of parity slots of its input and of its output, has slot form with at most
`2 |P| + k` moves and fixed data from its finite table `strandTable`. -/
theorem slotForm_kern (P : List (SMove K d)) (k : ℕ) (hR : InRange P k) (hH : ∀ m ∈ P, ∃ s, MoveHomog par (m, s))
    (hC : CapsFirst P) :
    SlotForm (2 * P.length + k) (strandTable par P) (superRow par k) (superRow par (widthOut P k))
      (superEquiv par k) (superEquiv par (widthOut P k))
      (fun (y : Fin (widthOut P k) → Fin d) (x : Fin k → Fin d) => kern par P (List.ofFn y) (List.ofFn x)) := by
  intro π π'
  obtain ⟨c, hl, hd, hr⟩ := block_exists par (strandMats P) (Or.inl rfl) P k hR hH
    (fun m hm M hM => Or.inr ⟨m, hm, hM⟩) hC π.1 π.2 π'.1 π'.2
  refine ⟨c, hl, hd, fun i i' => ?_⟩
  rw [hr i' i]
  exact (congr (congrArg (kern par P) (ofFn_superEquiv_symm par _ ⟨π', i'⟩))
    (ofFn_superEquiv_symm par k ⟨π, i⟩)).symm

/-- **A closed strand program is a program on slots** (Lemma 17.27, "is a program on slots"): a closed program
of homogeneous moves whose caps come before its cups has the value of a program on slots of at most `2 |P|` moves
with fixed data from its finite table. -/
theorem exists_slotProgram (P : List (SMove K d)) (hR : InRange P 0) (hw : widthOut P 0 = 0)
    (hH : ∀ m ∈ P, ∃ s, MoveHomog par (m, s)) (hC : CapsFirst P) :
    ∃ p : SlotProgram K, p.length ≤ 2 * P.length ∧ (∀ x ∈ p.data, x ∈ strandTable par P) ∧
      p.value = value par P := by
  obtain ⟨c, hl, hd, hr⟩ := block_exists par (strandMats P) (Or.inl rfl) P 0 hR hH
    (fun m hm M hM => Or.inr ⟨m, hm, hM⟩) hC [] rfl [] hw.symm
  refine ⟨c, by simpa using hl, hd, ?_⟩
  rw [SlotProgram.value, hr () ()]
  have e : (delta [] : List (Fin d) → K) = start := by
    funext w
    simp [delta, start]
  simp only [kern, value, slotWord, e]

/-! ## Every closed program: a sum over the parities of its cups -/

open Classical in
/-- **The entry of a composite at a word**: its entry at the coordinate of the word, zero off its pattern. -/
def slotEv {π π₁ : List Bool} (c : Moves K (prow par π) (prow par π₁)) (y : List (Fin d)) (i : RowIdx (prow par π)) : K :=
  if h : ∃ j, y = slotWord par π₁ j then c.eval h.choose i else 0

theorem slotEv_pw {π π₁ : List Bool} (c : Moves K (prow par π) (prow par π₁)) (j : RowIdx (prow par π₁))
    (i : RowIdx (prow par π)) : slotEv par c (slotWord par π₁ j) i = c.eval j i := by
  have h : ∃ j', slotWord par π₁ j = slotWord par π₁ j' := ⟨j, rfl⟩
  rw [slotEv, dif_pos h, ← slotWord_injective par π₁ h.choose_spec]

theorem slotEv_of_not {π π₁ : List Bool} (c : Moves K (prow par π) (prow par π₁)) {y : List (Fin d)}
    (h : ¬ ∃ j, y = slotWord par π₁ j) (i : RowIdx (prow par π)) : slotEv par c y i = 0 := by
  rw [slotEv, dif_neg h]

theorem slotEv_eq_of_rep {F : List (Fin d) → List (Fin d) → K} {π π₁ : List Bool} {c : Moves K (prow par π) (prow par π₁)}
    (hr : SlotRep par F π π₁ c) (hs : ∀ i y, F y (slotWord par π i) ≠ 0 → ∃ j, y = slotWord par π₁ j) (i : RowIdx (prow par π))
    (y : List (Fin d)) : F y (slotWord par π i) = slotEv par c y i := by
  by_cases h : ∃ j, y = slotWord par π₁ j
  · obtain ⟨j, rfl⟩ := h
    rw [slotEv_pw, hr]
  · rw [slotEv_of_not par c h]
    by_contra hne
    exact h (hs i y hne)

theorem slotEv_append {π π₁ π₂ : List Bool} (c : Moves K (prow par π) (prow par π₁))
    (c' : Moves K (prow par π₁) (prow par π₂)) (y : List (Fin d)) (i : RowIdx (prow par π)) :
    slotEv par (c.append c') y i = ∑ k, slotEv par c' y k * c.eval k i := by
  by_cases h : ∃ j, y = slotWord par π₂ j
  · obtain ⟨j, rfl⟩ := h
    simp only [slotEv_pw, Moves.eval_append, Matrix.mul_apply]
  · simp only [slotEv_of_not par _ h, zero_mul, Finset.sum_const_zero]

theorem sum_list_comm {α ι : Type} [Fintype ι] (L : List α) (f : α → ι → K) :
    ∑ t, (L.map fun a => f a t).sum = (L.map fun a => ∑ t, f a t).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [Finset.sum_add_distrib, ih]

theorem sum_flatMap {α β : Type} (L : List α) (h : α → List β) (g : β → K) :
    ((L.flatMap h).map g).sum = (L.map fun a => ((h a).map g).sum).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [List.flatMap_cons, ih]

/-- **The outputs of a strand cup**: a homogeneous cup puts an arc of some parity `b` on two neighbouring strands. -/
theorem supp_cup_fwd (πl πr : List Bool) (A : Matrix (Fin d) (Fin d) K) (sh : ZMod 2) (hA : HomogMat par A sh)
    (i : RowIdx (prow par (πl ++ πr))) (y : List (Fin d)) (h : kern par [.cup πl.length A] y (slotWord par (πl ++ πr) i) ≠ 0) :
    ∃ b j, y = slotWord par (πl ++ b :: boolOf (bitOf b + sh) :: πr) j := by
  obtain ⟨hn, -⟩ := exists_of_kern_cup_ne par h
  obtain ⟨xl, xr, hx, hxl, hxr, hlx⟩ := slotWord_mid₀ par πl πr i
  obtain ⟨yl, a, c, yr, rfl, hly⟩ := exists_split₂ y hn
  rw [hx, ← hly, kern_cup par A _ _ _ _ _ _ (by rw [hly, hlx])] at h
  by_cases he : yl = xl ∧ yr = xr
  swap
  · rw [if_neg he] at h; exact absurd rfl h
  rw [if_pos he] at h
  obtain ⟨rfl, rfl⟩ := he
  refine ⟨boolOf (par a), ?_⟩
  have hc : pat par (c :: yr) = boolOf (par c) :: πr := by rw [← hxr]; rfl
  rw [exists_pw_iff, pat_append_cons, hxl, hc, hA a c h, bitOf_boolOf]

/-- **One move, read forwards, as a sum**: one composite, or for a cup one composite for each parity of its arc. -/
theorem single_all (Ms : Set (Matrix (Fin d) (Fin d) K)) (m : SMove K d) (π : List Bool)
    (hR : MoveInRange m π.length) (hH : ∃ s, MoveHomog par (m, s)) (hM : ∀ M ∈ moveMats m, M ∈ Ms) :
    ∃ L : List (Σ π₁ : List Bool, Moves K (prow par π) (prow par π₁)), L.length ≤ 2 ∧
      (∀ x ∈ L, x.1.length = widthAfter m π.length ∧ x.2.length ≤ 2 ∧ ∀ e ∈ x.2.data, e ∈ blkTable par Ms) ∧
      ∀ i y, kern par [m] y (slotWord par π i) = (L.map fun x => slotEv par x.2 y i).sum := by
  by_cases hc : IsCupMove m
  · cases m with
    | cup n A =>
      obtain ⟨sh, hsh⟩ := hH
      obtain ⟨πl, πr, rfl, rfl⟩ := exists_split₀ π (n := n) hR
      let cb : Bool → Σ π₁ : List Bool, Moves K (prow par (πl ++ πr)) (prow par π₁) := fun b =>
        ⟨πl ++ b :: boolOf (bitOf b + sh) :: πr, cupSlots par πl πr b _ A⟩
      refine ⟨[cb false, cb true], by simp, ?_, ?_⟩
      · intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;>
        · refine ⟨by simp [cb, widthAfter]; omega, by simp [cb, cupSlots_length], fun e he => ?_⟩
          simp only [cb, cupSlots_data, List.mem_singleton] at he
          exact ⟨Aᵀ, hM Aᵀ (by simp [moveMats]), _, _, he⟩
      · intro i y
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, cb]
        have key : ∀ b, ∀ j, kern par [.cup πl.length A] (slotWord par (πl ++ b :: boolOf (bitOf b + sh) :: πr) j)
            (slotWord par (πl ++ πr) i) = slotEv par (cupSlots par πl πr b _ A) (slotWord par (πl ++ b :: boolOf (bitOf b + sh) :: πr) j) i :=
          fun b j => by rw [slotEv_pw, rep_cupC]
        have other : ∀ b b', b ≠ b' → ∀ j, slotEv par (cupSlots par πl πr b' (boolOf (bitOf b' + sh)) A)
            (slotWord par (πl ++ b :: boolOf (bitOf b + sh) :: πr) j) i = 0 := by
          intro b b' hb j
          refine slotEv_of_not par _ (fun ⟨j', hj'⟩ => hb ?_) i
          have := congrArg (fun w => pat par w) hj'
          simp only [pattern_pw] at this
          have := congrArg (fun l => l.getD πl.length false) this
          simpa using this
        by_cases hy : ∃ b j, y = slotWord par (πl ++ b :: boolOf (bitOf b + sh) :: πr) j
        · obtain ⟨b, j, rfl⟩ := hy
          cases b
          · rw [key false j, other false true (by decide) j, add_zero]
          · rw [key true j, other true false (by decide) j, zero_add]
        · have h0 : kern par [.cup πl.length A] y (slotWord par (πl ++ πr) i) = 0 := by
            by_contra hne
            exact hy (supp_cup_fwd par πl πr A sh hsh i y hne)
          rw [h0, slotEv_of_not par _ (fun ⟨j, hj⟩ => hy ⟨false, j, hj⟩),
            slotEv_of_not par _ (fun ⟨j, hj⟩ => hy ⟨true, j, hj⟩), add_zero]
    | mat _ _ => exact absurd hc id
    | cap _ _ => exact absurd hc id
    | cross _ => exact absurd hc id
  · obtain ⟨π₁, c, hl, hr, hn, hd, hs⟩ := single_fwd par Ms m π hR hc hH hM
    refine ⟨[⟨π₁, c⟩], by simp, ?_, fun i y => ?_⟩
    · intro x hx
      simp only [List.mem_singleton] at hx
      subst hx
      exact ⟨hl, hn, hd⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      exact slotEv_eq_of_rep par hr hs i y

/-- **Every program, read forwards from a parity pattern, is a sum of composites of printed moves**, one for each
choice of the parities of the arcs of its cups. -/
theorem fwd_all (Ms : Set (Matrix (Fin d) (Fin d) K)) :
    ∀ (P : List (SMove K d)) (π : List Bool), InRange P π.length → (∀ m ∈ P, ∃ s, MoveHomog par (m, s)) →
      (∀ m ∈ P, ∀ M ∈ moveMats m, M ∈ Ms) →
      ∃ L : List (Σ π₁ : List Bool, Moves K (prow par π) (prow par π₁)), L.length ≤ 2 ^ P.length ∧
        (∀ x ∈ L, x.1.length = widthOut P π.length ∧ x.2.length ≤ 2 * P.length ∧
          ∀ e ∈ x.2.data, e ∈ blkTable par Ms) ∧
        ∀ i y, kern par P y (slotWord par π i) = (L.map fun x => slotEv par x.2 y i).sum
  | [], π, _, _, _ => by
    refine ⟨[⟨π, Moves.nil _⟩], by simp, by simp [Moves.length, Moves.data, widthOut], fun i y => ?_⟩
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    exact slotEv_eq_of_rep par (rep_nil par π) (supp_nil par π) i y
  | m :: P, π, ⟨hm, hP⟩, hH, hM => by
    obtain ⟨Lm, hLm, hxm, hkm⟩ := single_all par Ms m π hm (hH m List.mem_cons_self) (hM m List.mem_cons_self)
    have ih : ∀ π₁ : List Bool, ∃ L : List (Σ π₂ : List Bool, Moves K (prow par π₁) (prow par π₂)),
        InRange P π₁.length → L.length ≤ 2 ^ P.length ∧
          (∀ x ∈ L, x.1.length = widthOut P π₁.length ∧ x.2.length ≤ 2 * P.length ∧
            ∀ e ∈ x.2.data, e ∈ blkTable par Ms) ∧
          ∀ i y, kern par P y (slotWord par π₁ i) = (L.map fun x => slotEv par x.2 y i).sum := by
      intro π₁
      by_cases hr : InRange P π₁.length
      · obtain ⟨L, hL⟩ := fwd_all Ms P π₁ hr (fun m' h => hH m' (List.mem_cons_of_mem _ h))
          (fun m' h => hM m' (List.mem_cons_of_mem _ h))
        exact ⟨L, fun _ => hL⟩
      · exact ⟨[], fun h => absurd h hr⟩
    choose Lf hLf using ih
    let L := Lm.flatMap fun x => (Lf x.1).map fun y =>
      (⟨y.1, x.2.append y.2⟩ : Σ π₂ : List Bool, Moves K (prow par π) (prow par π₂))
    have hRx : ∀ x ∈ Lm, InRange P x.1.length := fun x hx => by rw [(hxm x hx).1]; exact hP
    refine ⟨L, ?_, ?_, ?_⟩
    · simp only [L, List.length_flatMap, List.length_map]
      calc (Lm.map fun x => (Lf x.1).length).sum ≤ (Lm.map fun _ => 2 ^ P.length).sum :=
            List.sum_le_sum fun x hx => (hLf x.1 (hRx x hx)).1
        _ = Lm.length * 2 ^ P.length := by simp
        _ ≤ 2 * 2 ^ P.length := Nat.mul_le_mul_right _ hLm
        _ = 2 ^ (m :: P).length := by rw [List.length_cons, pow_succ]; ring
    · intro z hz
      simp only [L, List.mem_flatMap, List.mem_map] at hz
      obtain ⟨x, hx, y, hy, rfl⟩ := hz
      obtain ⟨-, hy', -⟩ := hLf x.1 (hRx x hx)
      obtain ⟨h1, h2, h3⟩ := hy' y hy
      obtain ⟨g1, g2, g3⟩ := hxm x hx
      refine ⟨by rw [h1, g1]; rfl, ?_, ?_⟩
      · rw [Moves.length_append, List.length_cons]; omega
      · intro e he
        rw [Moves.data_append, List.mem_append] at he
        exact he.elim (g3 e) (h3 e)
    · intro i y
      rw [show m :: P = [m] ++ P from rfl, kern_append par [m] P _ _ (by rw [length_pw]; exact ⟨hm, trivial⟩)]
      simp only [hkm i, ← List.sum_map_mul_left]
      rw [sum_list_comm]
      simp only [L, sum_flatMap, List.map_map]
      refine congrArg List.sum (List.map_congr_left fun x hx => ?_)
      obtain ⟨-, hlx, hkx⟩ := hLf x.1 (hRx x hx)
      have hw : x.1.length = widthOut [m] (slotWord par π i).length := by rw [(hxm x hx).1, length_pw]; rfl
      rw [sum_fn_pw par x.1 hw (fun w => kern par P y w * slotEv par x.2 w i) (fun w _ hw0 => by
        by_contra hno
        exact hw0 (by rw [slotEv_of_not par x.2 hno, mul_zero]))]
      simp only [slotEv_pw, hkx, ← List.sum_map_mul_right]
      rw [sum_list_comm]
      refine congrArg List.sum (List.map_congr_left fun z _ => ?_)
      simp only [Function.comp_apply, slotEv_append]

/-- A composite from the empty row to a row of parity slots, as a program on slots when the row is empty. -/
def toProg : (Σ π₁ : List Bool, Moves K (prow par []) (prow par π₁)) → SlotProgram K
  | ⟨[], c⟩ => c
  | ⟨_ :: _, _⟩ => .cons (.num [] 0) (.nil [])

/-- **A closed strand program is a sum of programs on slots** (Lemma 17.27, "is a program on slots", for
matrix summands with a parity; the entry is a sum over the parities of the index curves): a closed program of
homogeneous moves has the value of the sum of at most `2 ^ |P|` programs on slots, one for each choice of the
parities of the arcs of its cups, each of at most `2 |P|` moves with fixed data from its finite table. -/
theorem exists_slotPrograms (P : List (SMove K d)) (hR : InRange P 0) (hw : widthOut P 0 = 0)
    (hH : ∀ m ∈ P, ∃ s, MoveHomog par (m, s)) :
    ∃ ps : List (SlotProgram K), ps.length ≤ 2 ^ P.length ∧
      (∀ p ∈ ps, p.length ≤ 2 * P.length ∧ ∀ x ∈ p.data, x ∈ strandTable par P) ∧
      (ps.map SlotProgram.value).sum = value par P := by
  obtain ⟨L, hL, hx, hk⟩ := fwd_all par (strandMats P) P [] hR hH (fun m hm M hM => Or.inr ⟨m, hm, hM⟩)
  have hnil : ∀ x ∈ L, x.1 = [] := fun x hxL => List.eq_nil_of_length_eq_zero (by rw [(hx x hxL).1]; exact hw)
  refine ⟨L.map (toProg par), by simpa using hL, ?_, ?_⟩
  · intro p hp
    simp only [List.mem_map] at hp
    obtain ⟨⟨π₁, c⟩, hc, rfl⟩ := hp
    obtain rfl := hnil _ hc
    exact ⟨(hx _ hc).2.1, (hx _ hc).2.2⟩
  · have e : (delta [] : List (Fin d) → K) = start := by
      funext w
      simp [delta, start]
    have hv : value par P = kern par P (slotWord par [] ()) (slotWord par [] ()) := by simp only [kern, value, slotWord, e]
    rw [hv, hk () (slotWord par [] ()), List.map_map]
    refine congrArg List.sum (List.map_congr_left fun x hxL => ?_)
    obtain ⟨π₁, c⟩ := x
    obtain rfl := hnil _ hxL
    simp only [Function.comp_apply, toProg, SlotProgram.value, slotEv_pw]
    rfl

/-- The composite of an element of a sum, at an output pattern: itself where its output pattern is that pattern. -/
def atPat {π : List Bool} (π' : List Bool) (x : Σ π₁ : List Bool, Moves K (prow par π) (prow par π₁)) :
    Option (Moves K (prow par π) (prow par π')) :=
  if h : x.1 = π' then some (x.2.castRows rfl (congrArg (prow par) h)) else none

theorem slotEv_atPat {π π' : List Bool} (x : Σ π₁ : List Bool, Moves K (prow par π) (prow par π₁))
    (j : RowIdx (prow par π')) (i : RowIdx (prow par π)) :
    slotEv par x.2 (slotWord par π' j) i = (atPat par π' x).elim 0 fun c => c.eval j i := by
  obtain ⟨π₁, c⟩ := x
  by_cases h : π₁ = π'
  · subst h
    simp only [atPat, dif_pos rfl, slotEv_pw]
    rfl
  · simp only [atPat, dif_neg h]
    refine slotEv_of_not par c (fun ⟨j', hj'⟩ => h ?_) i
    rw [← pattern_pw par π₁ j', ← hj', pattern_pw]

theorem sum_filterMap {α β : Type} (L : List α) (f : α → Option β) (g : β → K) :
    ((L.filterMap f).map g).sum = (L.map fun x => (f x).elim 0 g).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.filterMap_cons]
    rcases hfa : f a with _ | c <;> simp [ih, hfa]

/-- **Every array of a strand program is a sum of composites of printed moves** (Lemma 17.27, "Every array has
slot form", for matrix summands with a parity, without an order of its caps and cups): every block of the matrix of
a program of homogeneous moves, between parity patterns of its input and of its output, is the sum of at most
`2 ^ |P|` composites of at most `2 |P|` printed moves with fixed data from its finite table, one for each choice of
the parities of the arcs of its cups. -/
theorem exists_slotSums (P : List (SMove K d)) (k : ℕ) (hR : InRange P k) (hH : ∀ m ∈ P, ∃ s, MoveHomog par (m, s))
    (π : List.Vector Bool k) (π' : List.Vector Bool (widthOut P k)) :
    ∃ cs : List (Moves K (prow par π.1) (prow par π'.1)), cs.length ≤ 2 ^ P.length ∧
      (∀ c ∈ cs, c.length ≤ 2 * P.length ∧ ∀ x ∈ c.data, x ∈ strandTable par P) ∧
      ∀ i i', (cs.map fun c => c.eval i' i).sum =
        kern par P (List.ofFn ((superEquiv par (widthOut P k)).symm ⟨π', i'⟩))
          (List.ofFn ((superEquiv par k).symm ⟨π, i⟩)) := by
  obtain ⟨L, hL, hx, hk⟩ := fwd_all par (strandMats P) P π.1 (by rw [π.2]; exact hR) hH (fun m hm M hM => Or.inr ⟨m, hm, hM⟩)
  refine ⟨L.filterMap (atPat par π'.1), (List.length_filterMap_le _ _).trans hL, ?_, fun i i' => ?_⟩
  · intro c hc
    obtain ⟨x, hxL, hxc⟩ := List.mem_filterMap.mp hc
    simp only [atPat] at hxc
    split_ifs at hxc with h
    obtain rfl := Option.some.inj hxc
    rw [Moves.length_castRows, Moves.data_castRows]
    exact ⟨(hx x hxL).2.1, (hx x hxL).2.2⟩
  · have h1 : List.ofFn ((superEquiv par (widthOut P k)).symm ⟨π', i'⟩) = slotWord par π'.1 i' :=
      ofFn_superEquiv_symm par _ ⟨π', i'⟩
    have h2 : List.ofFn ((superEquiv par k).symm ⟨π, i⟩) = slotWord par π.1 i := ofFn_superEquiv_symm par _ ⟨π, i⟩
    rw [h1, h2, hk i, sum_filterMap]
    refine congrArg List.sum (List.map_congr_left fun x _ => ?_)
    exact (slotEv_atPat par x i' i).symm

end SymPlGH.Paper.Section17Slots
