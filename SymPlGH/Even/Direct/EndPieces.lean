module

public import SymPlGH.Even.Direct.EndCoords

/-!
# The pieces of the joins of a recipe

Lemma 14.37 with the interval calculation on the doubled ends: the partner of
an end through a join (`Expr.joinPartner`) is given on the numbers of the ends off the rails by polynomially many
pieces. A table of list `1` contributes the pieces of its source function (`TablePieces`), clipped to the inputs and to
the outputs and carried to the numbers of the letters off the rails (`Expr.tableEndPieces`): corresponding intervals of
letters with the same rails have corresponding intervals of numbers (`Expr.retBefore_corr`, `Expr.corrPiece`). A
composite pairs the target ends of its first arm with the source ends of its second in order, scanning the runs of
numbers of the two lists (`Expr.srcRuns_spec`, `Expr.tgtRuns_spec`, `pairRuns`). Every value of a piece is the number of
the partner of the end of the number, and every end off the rails with a partner lies in a piece
(`Expr.joinPieces_agree`, `Expr.joinPieces_cover`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Algorithm.Bands

/-- **Pieces of the source functions of the tables of list `1`**: at the table `l` with `n` input and `m` output
letters, every value of a piece at an output below `m` is its source, and every output with a source among the inputs
and outputs lies in a piece. -/
structure TablePieces (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) where
  pieces : ℕ → ℕ → ℕ → List Piece
  agree : ∀ l n m, listOne l = true → ∀ p ∈ pieces l n m, ∀ j i, pieceAt j p = some i → j < m →
    tsrc l n m j = some i
  cover : ∀ l n m, listOne l = true → ∀ j < m, ∀ i, tsrc l n m j = some i → i < n + m →
    ∃ p ∈ pieces l n m, InIv j (p.1, p.2.2.1)

/-! ## Two lists with matching marks -/

section Filter

variable {α : Type} (P : α → Bool)

/-- **An index of two lists with the same marks at every common index** is an index of the two marked sublists. -/
theorem filter_index_of_index : ∀ (A B : List α), (∀ i (hA : i < A.length) (hB : i < B.length), P A[i] = P B[i]) →
    ∀ i (hA : i < A.length) (hB : i < B.length), P A[i] = true →
      ∃ k, k < (A.filter P).length ∧ k < (B.filter P).length ∧ (A.filter P)[k]? = some A[i] ∧
        (B.filter P)[k]? = some B[i]
  | [], _, _, _, hA, _, _ => absurd hA (Nat.not_lt_zero _)
  | _ :: _, [], _, _, _, hB, _ => absurd hB (Nat.not_lt_zero _)
  | a :: A, b :: B, hAB, i, hA, hB, hP => by
      have h0 : P a = P b := hAB 0 (Nat.succ_pos _) (Nat.succ_pos _)
      have hAB' : ∀ i (hA : i < A.length) (hB : i < B.length), P A[i] = P B[i] := fun i hA hB =>
        hAB (i + 1) (by simp; omega) (by simp; omega)
      cases i with
      | zero =>
          simp only [List.getElem_cons_zero] at hP ⊢
          rw [List.filter_cons_of_pos hP, List.filter_cons_of_pos (h0 ▸ hP)]
          exact ⟨0, by simp, by simp, rfl, rfl⟩
      | succ i =>
          simp only [List.getElem_cons_succ] at hP ⊢
          obtain ⟨k, hk1, hk2, hk3, hk4⟩ := filter_index_of_index A B hAB' i (by simpa using hA) (by simpa using hB) hP
          by_cases ha : P a = true
          · rw [List.filter_cons_of_pos ha, List.filter_cons_of_pos (h0 ▸ ha)]
            exact ⟨k + 1, by simpa using hk1, by simpa using hk2, by simpa using hk3, by simpa using hk4⟩
          · have hb : P b = false := by rw [← h0]; simpa using ha
            rw [List.filter_cons_of_neg ha, List.filter_cons_of_neg (by simp [hb])]
            exact ⟨k, hk1, hk2, hk3, hk4⟩

/-- **An index of the two marked sublists** is a common index of the two lists. -/
theorem index_of_filter_index : ∀ (A B : List α), (∀ i (hA : i < A.length) (hB : i < B.length), P A[i] = P B[i]) →
    ∀ k, k < (A.filter P).length → k < (B.filter P).length →
      ∃ i, ∃ (hA : i < A.length) (hB : i < B.length), (A.filter P)[k]? = some A[i] ∧ (B.filter P)[k]? = some B[i]
  | [], _, _, _, h1, _ => by simp at h1
  | _ :: _, [], _, _, _, h2 => by simp at h2
  | a :: A, b :: B, hAB, k, h1, h2 => by
      have h0 : P a = P b := hAB 0 (Nat.succ_pos _) (Nat.succ_pos _)
      have hAB' : ∀ i (hA : i < A.length) (hB : i < B.length), P A[i] = P B[i] := fun i hA hB =>
        hAB (i + 1) (by simp; omega) (by simp; omega)
      by_cases ha : P a = true
      · rw [List.filter_cons_of_pos ha] at h1 ⊢
        rw [List.filter_cons_of_pos (h0 ▸ ha)] at h2 ⊢
        cases k with
        | zero => exact ⟨0, Nat.succ_pos _, Nat.succ_pos _, rfl, rfl⟩
        | succ k =>
            obtain ⟨i, hA, hB, e1, e2⟩ := index_of_filter_index A B hAB' k (by simpa using h1) (by simpa using h2)
            exact ⟨i + 1, by simp; omega, by simp; omega, by simpa using e1, by simpa using e2⟩
      · have hb : P b = false := by rw [← h0]; simpa using ha
        rw [List.filter_cons_of_neg ha] at h1 ⊢
        rw [List.filter_cons_of_neg (by simp [hb])] at h2 ⊢
        obtain ⟨i, hA, hB, e1, e2⟩ := index_of_filter_index A B hAB' k h1 h2
        exact ⟨i + 1, by simp; omega, by simp; omega, e1, e2⟩

end Filter

namespace Expr

/-! ## Corresponding intervals of words -/

section Corr

variable {ws : WordProgram} {rail : Letter → Bool}

/-- The retained count before the next position adds one exactly at an off-rail letter. -/
theorem retBefore_succ' (r : SymPlGH.Record.Direct.Expr) {w j : ℕ} (hj : j < (ws.word w).length) :
    retBefore ws rail r w (j + 1) = retBefore ws rail r w j + if rail (letterOf ws (w, j)) then 0 else 1 := by
  unfold retBefore
  rw [countProgram_take_succ_of_lt _ _ hj, ← letterOf_eq hj]
  cases rail (letterOf ws (w, j))
  · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true]
    omega
  · simp only [Bool.not_true, ↓reduceIte, Bool.false_eq_true]
    omega

/-- The retained counts along two stretches with the same rails differ by a constant. -/
theorem retBefore_shift (r : SymPlGH.Record.Direct.Expr) {t s a b : ℕ} : ∀ k, a + k ≤ (ws.word t).length →
    b + k ≤ (ws.word s).length → (∀ d < k, rail (letterOf ws (t, a + d)) = rail (letterOf ws (s, b + d))) →
    retBefore ws rail r t (a + k) - retBefore ws rail r t a = retBefore ws rail r s (b + k) - retBefore ws rail r s b
  | 0, _, _, _ => by simp
  | k + 1, ha, hb, h => by
      have ih := retBefore_shift r k (by omega) (by omega) (fun d hd => h d (by omega))
      have e1 : retBefore ws rail r t (a + (k + 1)) = retBefore ws rail r t (a + k) +
          if rail (letterOf ws (t, a + k)) then 0 else 1 := by
        rw [show a + (k + 1) = a + k + 1 by omega]
        exact retBefore_succ' r (by omega)
      have e2 : retBefore ws rail r s (b + (k + 1)) = retBefore ws rail r s (b + k) +
          if rail (letterOf ws (t, a + k)) then 0 else 1 := by
        rw [show b + (k + 1) = b + k + 1 by omega, h k (by omega)]
        exact retBefore_succ' r (by omega)
      have m1 := retBefore_mono (ws := ws) (rail := rail) r t (show a ≤ a + k by omega)
      have m2 := retBefore_mono (ws := ws) (rail := rail) r s (show b ≤ b + k by omega)
      split_ifs at e1 e2 <;> omega

/-- The retained counts along a stretch and a reversed stretch with the same rails are mirrored. -/
theorem retBefore_rev (r : SymPlGH.Record.Direct.Expr) {t s a b k : ℕ} (ha : a + k ≤ (ws.word t).length)
    (hb : b + k ≤ (ws.word s).length)
    (h : ∀ d < k, rail (letterOf ws (t, a + d)) = rail (letterOf ws (s, b + (k - 1 - d)))) :
    ∀ d ≤ k, retBefore ws rail r t (a + d) - retBefore ws rail r t a =
      retBefore ws rail r s (b + k) - retBefore ws rail r s (b + (k - d))
  | 0, _ => by simp
  | d + 1, hd => by
      have ih := retBefore_rev r ha hb h d (by omega)
      have e1 : retBefore ws rail r t (a + (d + 1)) = retBefore ws rail r t (a + d) +
          if rail (letterOf ws (t, a + d)) then 0 else 1 := by
        rw [show a + (d + 1) = a + d + 1 by omega]
        exact retBefore_succ' r (by omega)
      have e2 : retBefore ws rail r s (b + (k - d)) = retBefore ws rail r s (b + (k - (d + 1))) +
          if rail (letterOf ws (t, a + d)) then 0 else 1 := by
        rw [show b + (k - d) = b + (k - (d + 1)) + 1 by omega, h d (by omega),
          show b + (k - 1 - d) = b + (k - (d + 1)) by omega]
        exact retBefore_succ' r (by omega)
      have m1 := retBefore_mono (ws := ws) (rail := rail) r t (show a ≤ a + d by omega)
      have m2 := retBefore_mono (ws := ws) (rail := rail) r s (show b + (k - d) ≤ b + k by omega)
      split_ifs at e1 e2 <;> omega

/-- **Corresponding intervals of two words**: when the letters of `[a, a + L)` in the word at `t` and of `[b, b + L)` in
the word at `s` correspond in order (or reversed) with the same rails, the two intervals have equally many letters off
the rails, and the number of a letter off the rails is carried to that of its corresponding letter. -/
theorem retBefore_corr (r : SymPlGH.Record.Direct.Expr) {t s a b L : ℕ} (rv : Bool)
    (ha : a + L ≤ (ws.word t).length) (hb : b + L ≤ (ws.word s).length)
    (hcor : ∀ d < L, rail (letterOf ws (t, a + d)) = rail (letterOf ws (s, b + if rv then L - 1 - d else d)))
    {j : ℕ} (hj1 : a ≤ j) (hj2 : j < a + L) (hr : rail (letterOf ws (t, j)) = false) :
    retBefore ws rail r t (a + L) - retBefore ws rail r t a =
        retBefore ws rail r s (b + L) - retBefore ws rail r s b ∧
      retBefore ws rail r s (b + if rv then L - 1 - (j - a) else j - a) = retBefore ws rail r s b +
        if rv then retBefore ws rail r t (a + L) - retBefore ws rail r t a - 1 -
          (retBefore ws rail r t j - retBefore ws rail r t a)
        else retBefore ws rail r t j - retBefore ws rail r t a := by
  have m3 := retBefore_mono (ws := ws) (rail := rail) r t hj1
  cases rv
  · simp only [Bool.false_eq_true, ↓reduceIte] at hcor ⊢
    have h1 := retBefore_shift r L ha hb hcor
    have h2 := retBefore_shift r (j - a) (by omega) (by omega) (fun d hd => hcor d (by omega))
    rw [show a + (j - a) = j by omega] at h2
    have m1 := retBefore_mono (ws := ws) (rail := rail) r s (show b ≤ b + (j - a) by omega)
    exact ⟨h1, by omega⟩
  · simp only [↓reduceIte] at hcor ⊢
    have h1 := retBefore_rev r ha hb hcor L le_rfl
    have h2 := retBefore_rev r ha hb hcor (j - a + 1) (by omega)
    rw [show a + (j - a + 1) = j + 1 by omega, show b + (L - (j - a + 1)) = b + (L - 1 - (j - a)) by omega,
      retBefore_succ r (by omega) hr] at h2
    rw [show b + (L - L) = b by omega] at h1
    have m1 := retBefore_mono (ws := ws) (rail := rail) r s (show b + (L - 1 - (j - a)) ≤ b + L by omega)
    have m2 := retBefore_mono (ws := ws) (rail := rail) r s (show b ≤ b + (L - 1 - (j - a)) by omega)
    have m4 := retBefore_mono (ws := ws) (rail := rail) r t (show j + 1 ≤ a + L by omega)
    have m5 := retBefore_succ (ws := ws) (rail := rail) r (show j < (ws.word t).length by omega) hr
    exact ⟨h1, by omega⟩

variable (ws rail) in
/-- **The piece of two corresponding intervals of words** on numbers offset by `X` and `Y`. -/
def corrPiece (r0 : SymPlGH.Record.Direct.Expr) (X Y t s a b L : ℕ) (rv : Bool) : Piece :=
  (X + retBefore ws rail r0 t a, Y + retBefore ws rail r0 s b,
    retBefore ws rail r0 t (a + L) - retBefore ws rail r0 t a, rv)

/-- The piece at a corresponding stretch is the corresponding piece. -/
theorem pieceAt_corrPiece (r0 : SymPlGH.Record.Direct.Expr) {X Y t s a b L : ℕ} {rv : Bool}
    (ha : a + L ≤ (ws.word t).length) (hb : b + L ≤ (ws.word s).length)
    (hcor : ∀ d < L, rail (letterOf ws (t, a + d)) = rail (letterOf ws (s, b + if rv then L - 1 - d else d)))
    {j : ℕ} (hj1 : a ≤ j) (hj2 : j < a + L) (hr : rail (letterOf ws (t, j)) = false) :
    pieceAt (X + retBefore ws rail r0 t j) (corrPiece ws rail r0 X Y t s a b L rv) =
      some (Y + retBefore ws rail r0 s (b + if rv then L - 1 - (j - a) else j - a)) := by
  obtain ⟨-, h2⟩ := retBefore_corr r0 rv ha hb hcor hj1 hj2 hr
  obtain ⟨m1, m2⟩ := retBefore_mem_interval (ws := ws) (rail := rail) r0 hj1 hj2 (by omega) hr
  refine pieceAt_eq_some_iff.mpr ⟨?_, ?_⟩
  · simp only [corrPiece, InIv]
    omega
  · rw [h2]
    simp only [corrPiece]
    cases rv
    · simp only [Bool.false_eq_true, ↓reduceIte]
      omega
    · simp only [↓reduceIte]
      omega

/-- The corresponding piece satisfies the piece invariant. -/
theorem corrPiece_inv (r0 : SymPlGH.Record.Direct.Expr) {X Y t s a b L : ℕ} {rv : Bool} (ht : t ∈ r0.addresses)
    (ha : a + L ≤ (ws.word t).length) (hb : b + L ≤ (ws.word s).length)
    (hcor : ∀ d < L, rail (letterOf ws (t, a + d)) = rail (letterOf ws (s, b + if rv then L - 1 - d else d)))
    {x y : ℕ} (h : pieceAt x (corrPiece ws rail r0 X Y t s a b L rv) = some y) :
    ∃ j, a ≤ j ∧ j < a + L ∧ rail (letterOf ws (t, j)) = false ∧ x = X + retBefore ws rail r0 t j ∧
      y = Y + retBefore ws rail r0 s (b + if rv then L - 1 - (j - a) else j - a) := by
  have hx := (pieceAt_eq_some_iff.mp h).1
  simp only [corrPiece, InIv] at hx
  have m := retBefore_mono (ws := ws) (rail := rail) r0 t (show a ≤ a + L by omega)
  obtain ⟨j, hj1, hj2, hjl, hr, -, hidx⟩ := exists_retained_of_retBefore (ws := ws) (rail := rail) (a := a)
    (b := a + L) (c := x - X) ht (by omega) (by omega)
  rw [idxOf_retained ht hjl hr] at hidx
  refine ⟨j, hj1, hj2, hr, by omega, ?_⟩
  have := pieceAt_corrPiece (X := X) (Y := Y) r0 ha hb hcor hj1 hj2 hr
  rw [show X + retBefore ws rail r0 t j = x by omega, h] at this
  exact Option.some.inj this

/-- A piece of two corresponding intervals with a point has a positive length. -/
theorem corrPiece_len_pos {r0 : SymPlGH.Record.Direct.Expr} {X Y t s a b L : ℕ} {rv : Bool} {x y : ℕ}
    (h : pieceAt x (corrPiece ws rail r0 X Y t s a b L rv) = some y) : 0 < L := by
  have hx := (pieceAt_eq_some_iff.mp h).1
  simp only [corrPiece, InIv] at hx
  by_contra hL
  rw [show L = 0 by omega, Nat.add_zero] at hx
  omega

end Corr

/-- **The partners through the joins of a recipe keep the rails.** -/
def RailPres (ws : WordProgram) (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (rail : Letter → Bool)
    (r : SymPlGH.Record.Direct.Expr) : Prop :=
  ∀ e e', joinPartner ws listOne tsrc r e = some e' → rail (letterOf ws e.1) = rail (letterOf ws e'.1)

variable (ws : WordProgram) (rail : Letter → Bool) {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ}
  (TP : TablePieces listOne tsrc)

/-! ## The pieces -/

/-- The part of a piece of a table with values among the inputs. -/
def inClip (s t : ℕ) (p : Piece) : Piece := clipPiece (ws.word t).length 0 (ws.word s).length p

/-- The part of a piece of a table with values among the outputs. -/
def outClip (s t : ℕ) (p : Piece) : Piece :=
  clipPiece (ws.word t).length (ws.word s).length ((ws.word s).length + (ws.word t).length) p

/-- **The pieces on the numbers of the ends of a piece of a table** between the words at `s` and `t`: the outputs
joined to inputs, the inputs joined to outputs, and the outputs joined to outputs. -/
def tablePieceEnds (r0 : SymPlGH.Record.Direct.Expr) (s t : ℕ) (p : Piece) : List Piece :=
  [corrPiece ws rail r0 0 (retained ws rail r0).length t s (inClip ws s t p).1 (inClip ws s t p).2.1
      (inClip ws s t p).2.2.1 (inClip ws s t p).2.2.2,
    corrPiece ws rail r0 (retained ws rail r0).length 0 s t (inClip ws s t p).2.1 (inClip ws s t p).1
      (inClip ws s t p).2.2.1 (inClip ws s t p).2.2.2,
    corrPiece ws rail r0 0 0 t t (outClip ws s t p).1 ((outClip ws s t p).2.1 - (ws.word s).length)
      (outClip ws s t p).2.2.1 (outClip ws s t p).2.2.2]

/-- **The pieces of a table** of list `1` between the words at `s` and `t`, on the numbers of the ends of `r0`. -/
def tableEndPieces (r0 : SymPlGH.Record.Direct.Expr) (l s t : ℕ) : List Piece :=
  (TP.pieces l (ws.word s).length (ws.word t).length).flatMap (tablePieceEnds ws rail r0 s t)

/-- **The runs of numbers of the source ends off the rails of a recipe**, on the numbers of the ends of `r0`. -/
def srcRuns (r0 : SymPlGH.Record.Direct.Expr) : SymPlGH.Record.Direct.Expr → List Run
  | .coupon _ s _ => [(retBefore ws rail r0 s 0, (ws.word s).countP (fun c => !rail c), false)]
  | .identity w => [(retBefore ws rail r0 w 0, (ws.word w).countP (fun c => !rail c), false)]
  | .cup _ => []
  | .cap w => [((retained ws rail r0).length + retBefore ws rail r0 w 0, (ws.word w).countP (fun c => !rail c), true),
      (retBefore ws rail r0 w 0, (ws.word w).countP (fun c => !rail c), false)]
  | .comp f _ => srcRuns r0 f
  | .tensor f g => srcRuns r0 f ++ srcRuns r0 g

/-- **The runs of numbers of the target ends off the rails of a recipe**, on the numbers of the ends of `r0`. -/
def tgtRuns (r0 : SymPlGH.Record.Direct.Expr) : SymPlGH.Record.Direct.Expr → List Run
  | .coupon _ _ t => [((retained ws rail r0).length + retBefore ws rail r0 t 0, (ws.word t).countP (fun c => !rail c),
      false)]
  | .identity w => [((retained ws rail r0).length + retBefore ws rail r0 w 0, (ws.word w).countP (fun c => !rail c),
      false)]
  | .cup w => [((retained ws rail r0).length + retBefore ws rail r0 w 0, (ws.word w).countP (fun c => !rail c), false),
      (retBefore ws rail r0 w 0, (ws.word w).countP (fun c => !rail c), true)]
  | .cap _ => []
  | .comp _ g => tgtRuns r0 g
  | .tensor f g => tgtRuns r0 f ++ tgtRuns r0 g

/-- **The pieces of the joins of a recipe**, on the numbers of the ends of `r0`: the tables of list `1`, and at a
composite the pairing of the target ends of the first arm with the source ends of the second, both ways. -/
def joinPieces (r0 : SymPlGH.Record.Direct.Expr) : SymPlGH.Record.Direct.Expr → List Piece
  | .coupon l s t => if listOne l = true then tableEndPieces ws rail TP r0 l s t else []
  | .identity _ => []
  | .cup _ => []
  | .cap _ => []
  | .comp f g => joinPieces r0 f ++ joinPieces r0 g ++ pairRuns (tgtRuns ws rail r0 f) (srcRuns ws rail r0 g) ++
      pairRuns (srcRuns ws rail r0 g) (tgtRuns ws rail r0 f)
  | .tensor f g => joinPieces r0 f ++ joinPieces r0 g

variable {ws rail}

/-! ## The runs of the exposed ends -/

/-- The coordinates of the off-rail letters of an address are a consecutive range. -/
theorem offLetters_coords {r0 : SymPlGH.Record.Direct.Expr} {w : ℕ} (hw : w ∈ r0.addresses) :
    (offLetters ws rail w).map (fun x => (retained ws rail r0).idxOf x) =
      List.range' (retBefore ws rail r0 w 0) ((ws.word w).countP fun c => !rail c) := by
  refine List.ext_getElem (by simp [length_offLetters]) fun k h1 h2 => ?_
  simp only [List.length_map] at h1
  rw [List.getElem_map, List.getElem_range']
  set x := (offLetters ws rail w)[k] with hx
  have hxm : x ∈ offLetters ws rail w := List.getElem_mem h1
  obtain ⟨hx1, hx2, hx3⟩ := mem_offLetters.mp hxm
  have hxe : x = (w, x.2) := Prod.ext hx1 rfl
  have hidx : (offLetters ws rail w).idxOf x = k := idxOf_getElem_of_nodup (nodup_offLetters w) h1
  rw [hxe, idxOf_offLetters hx2 (by rw [← hxe]; exact hx3)] at hidx
  rw [hxe, idxOf_retained hw hx2 (by rw [← hxe]; exact hx3)]
  unfold retBefore
  simp only [List.take_zero, List.countP_nil, Nat.add_zero]
  omega

/-- The coordinates of the off-rail ends of an address are a consecutive range. -/
theorem ends_coords {r0 : SymPlGH.Record.Direct.Expr} {w : ℕ} (hw : w ∈ r0.addresses) (b : Bool) :
    (((posWord ws w).map fun x => (x, b)).filter fun e => !rail (letterOf ws e.1)).map (endCoord ws rail r0) =
      List.range' ((if b then (retained ws rail r0).length else 0) + retBefore ws rail r0 w 0)
        ((ws.word w).countP fun c => !rail c) := by
  rw [List.filter_map, List.map_map]
  have h1 : ((posWord ws w).filter ((fun e : (ℕ × ℕ) × Bool => !rail (letterOf ws e.1)) ∘ fun x => (x, b))) =
      offLetters ws rail w := rfl
  have h2 : (endCoord ws rail r0 ∘ fun x => (x, b)) =
      (fun c => (if b then (retained ws rail r0).length else 0) + c) ∘ fun x => (retained ws rail r0).idxOf x := rfl
  rw [h1, h2, ← List.map_map, offLetters_coords hw, List.map_add_range']

/-- The run list of one forward run is its range. -/
theorem runsList_single (st len : ℕ) : runsList [(st, len, false)] = List.range' st len := by
  rw [runsList, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.range'_eq_map_range]
  rfl

/-- The run list of one backward run is its reversed range. -/
theorem runsList_single_rev (st len : ℕ) : runsList [(st, len, true)] = (List.range' st len).reverse := by
  rw [runsList, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.reverse_range']
  rfl

/-- The run list of a concatenation is the concatenation of run lists. -/
theorem runsList_append (as bs : List Run) : runsList (as ++ bs) = runsList as ++ runsList bs :=
  List.flatMap_append

/-- The run list of two runs is the concatenation of their run lists. -/
theorem runsList_pair (a b : Run) : runsList [a, b] = runsList [a] ++ runsList [b] := runsList_append [a] [b]

/-- **The numbers of the source ends off the rails are the coordinates of the source runs.** -/
theorem srcRuns_spec {r0 : SymPlGH.Record.Direct.Expr} : ∀ r : SymPlGH.Record.Direct.Expr,
    (∀ w ∈ r.addresses, w ∈ r0.addresses) →
    ((srcEnds ws r).filter fun e => !rail (letterOf ws e.1)).map (endCoord ws rail r0) =
      runsList (srcRuns ws rail r0 r)
  | .coupon _ s _, hsub => by
      simp only [srcEnds, srcPos, srcRuns]
      rw [ends_coords (hsub s (by simp [addresses])) false, runsList_single]
      simp
  | .identity w, hsub => by
      simp only [srcEnds, srcPos, srcRuns]
      rw [ends_coords (hsub w (by simp [addresses])) false, runsList_single]
      simp
  | .cup _, _ => by simp [srcEnds, srcPos, srcRuns, runsList]
  | .cap w, hsub => by
      simp only [srcEnds, srcPos, srcRuns]
      rw [List.filter_append, List.map_append, List.filter_reverse, List.map_reverse,
        ends_coords (hsub w (by simp [addresses])) true, ends_coords (hsub w (by simp [addresses])) false,
        runsList_pair, runsList_single_rev, runsList_single]
      simp
  | .comp f _, hsub => by
      simp only [srcEnds, srcPos, srcRuns]
      exact srcRuns_spec f fun w hw => hsub w (List.mem_append_left _ hw)
  | .tensor f g, hsub => by
      have hf := srcRuns_spec f fun w hw => hsub w (List.mem_append_left _ hw)
      have hg := srcRuns_spec g fun w hw => hsub w (List.mem_append_right _ hw)
      simp only [srcEnds] at hf hg
      simp only [srcEnds, srcPos, srcRuns, List.filter_append, List.map_append, runsList_append, hf, hg]

/-- **The numbers of the target ends off the rails are the coordinates of the target runs.** -/
theorem tgtRuns_spec {r0 : SymPlGH.Record.Direct.Expr} : ∀ r : SymPlGH.Record.Direct.Expr,
    (∀ w ∈ r.addresses, w ∈ r0.addresses) →
    ((tgtEnds ws r).filter fun e => !rail (letterOf ws e.1)).map (endCoord ws rail r0) =
      runsList (tgtRuns ws rail r0 r)
  | .coupon _ _ t, hsub => by
      simp only [tgtEnds, tgtPos, tgtRuns, List.map_map]
      rw [show ((fun xb : (ℕ × ℕ) × Bool => (xb.1, !xb.2)) ∘ fun x => (x, false)) = fun x => (x, true) from rfl,
        ends_coords (hsub t (by simp [addresses])) true, runsList_single]
      simp
  | .identity w, hsub => by
      simp only [tgtEnds, tgtPos, tgtRuns, List.map_map]
      rw [show ((fun xb : (ℕ × ℕ) × Bool => (xb.1, !xb.2)) ∘ fun x => (x, false)) = fun x => (x, true) from rfl,
        ends_coords (hsub w (by simp [addresses])) true, runsList_single]
      simp
  | .cup w, hsub => by
      simp only [tgtEnds, tgtPos, tgtRuns, List.map_append, List.map_map, List.map_reverse]
      rw [show ((fun xb : (ℕ × ℕ) × Bool => (xb.1, !xb.2)) ∘ fun x => (x, false)) = fun x => (x, true) from rfl,
        show ((fun xb : (ℕ × ℕ) × Bool => (xb.1, !xb.2)) ∘ fun x => (x, true)) = fun x => (x, false) from rfl,
        List.filter_append, List.map_append, List.filter_reverse, List.map_reverse,
        ends_coords (hsub w (by simp [addresses])) true, ends_coords (hsub w (by simp [addresses])) false,
        runsList_pair, runsList_single_rev, runsList_single]
      simp
  | .cap _, _ => by simp [tgtEnds, tgtPos, tgtRuns, runsList]
  | .comp _ g, hsub => by
      simp only [tgtEnds, tgtPos, tgtRuns]
      exact tgtRuns_spec g fun w hw => hsub w (List.mem_append_right _ hw)
  | .tensor f g, hsub => by
      have hf := tgtRuns_spec f fun w hw => hsub w (List.mem_append_left _ hw)
      have hg := tgtRuns_spec g fun w hw => hsub w (List.mem_append_right _ hw)
      simp only [tgtEnds] at hf hg
      simp only [tgtEnds, tgtPos, tgtRuns, List.map_append, List.filter_append, runsList_append, hf, hg]

end Expr

end SymPlGH.Record.Direct
