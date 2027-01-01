module

public import SymPlGH.Evaluation.Odd.Record.StrandSumBlind
public import SymPlGH.Even.Direct.Compile.CompileMoves

/-!
# The data of the nodes of the elimination

Lemma 14.23 (the elimination: rotations by snakes, fusions and caps of ribbons) and Lemma 14.34
(every strand has one start; its position at a piece is its variable carried along the
strand, moved across a branch of the reference by the list of the branch).

The data of a node of the elimination (`NodeData`: the pieces of its turn slots, the maps of positions at its slots,
its row, its steps and its starts) and their forms under the rotation, the tensor product and the cap of a ribbon
(`rotData`, `tensData`, `capData`); the pieces of a row (`pieceOf`, `rowLen`), the owned sides and the ranges of the
data, the lengths and read caps of the rows (`LenFits`, `CapsRead`), the steps of a cap (`capLinks`) and the ribbons of
the elimination (`stepRibbon`, `elimRibbons`); the shape of the turn slots and the text at the identities, cups, caps,
composites and tensor products; values linked injectively along the steps agree along a strand (`eqvGen_agree`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.NativeOwner
open SymPlGH.Record.Direct (CExpr CompressedExpansion WordProgram OExpr Letter Word dualLetter readsOn readsPos
  portWordAt idRow Forced)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- Values linked injectively along the steps agree along a strand as soon as they agree at one node. -/
theorem eqvGen_agree {N : Type} {Step : N → N → Prop} (mL mR : N → N → ℕ → ℕ)
    (hL : ∀ p q, Step p q → Function.Injective (mL p q)) (hR : ∀ p q, Step p q → Function.Injective (mR p q))
    (val val' : N → ℕ) (hv : ∀ p q, Step p q → mL p q (val p) = mR p q (val q))
    (hv' : ∀ p q, Step p q → mL p q (val' p) = mR p q (val' q))
    {a b : N} (h : Relation.EqvGen Step a b) : (val a = val' a ↔ val b = val' b) := by
  induction h with
  | rel p q hpq =>
      constructor
      · intro e
        apply hR p q hpq
        rw [← hv p q hpq, ← hv' p q hpq, e]
      · intro e
        apply hL p q hpq
        rw [hv p q hpq, hv' p q hpq, e]
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-! ## Reader layers -/

section Reads

variable (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)

/-- The output of a reader layer on the empty word: its slots, one letter each. -/
theorem length_outSel_readsOn_nil : ∀ (ls : List (Fin R.letters))
    (ℓ : Expr.Labels R.Perms R.readerCount (readsOn (S := R.signature) ls)),
    (outSel couponOut (readsOn ls) ℓ []).length = ls.length
  | [], _ => rfl
  | a :: ls, ℓ => by
      change (([⟨a, ℓ.2.1.2⟩] : SelWord R) ++
          outSel couponOut (readsOn ls) ℓ.2.2 (([] : SelWord R).drop [a].length)).length =
        (a :: ls).length
      rw [List.drop_nil, List.length_append, length_outSel_readsOn_nil ls ℓ.2.2]
      simp [Nat.add_comm]

/-- The positions of the output of a reader layer on the empty word are its slots. -/
theorem posOf_outSel_readsOn_nil : ∀ (ls : List (Fin R.letters))
    (ℓ : Expr.Labels R.Perms R.readerCount (readsOn (S := R.signature) ls)),
    R.posOf (outSel couponOut (readsOn ls) ℓ []) = readsPos ls ℓ
  | [], _ => by
      funext k
      change (Option.map (fun s => (s.2 : ℕ)) (([] : SelWord R)[k]?)).getD 0 = 0
      simp
  | a :: ls, ℓ => by
      change R.posOf (([⟨a, ℓ.2.1.2⟩] : SelWord R) ++
          outSel couponOut (readsOn ls) ℓ.2.2 (([] : SelWord R).drop [a].length)) = _
      rw [List.drop_nil]
      funext k
      cases k with
      | zero => simp [RecordDatum.posOf, readsPos]
      | succ k =>
          have := congrFun (posOf_outSel_readsOn_nil ls ℓ.2.2) k
          simpa [RecordDatum.posOf, readsPos] using this

variable {d : ℕ}

/-- The slots of a reader layer read from a tuple are its entries. -/
theorem readsPos_of_readsLabels : ∀ (ls : List (Fin R.letters)) (t : List (Fin d))
    (ℓ : Expr.Labels R.Perms R.readerCount (readsOn (S := R.signature) ls)), readsLabels ls t = some ℓ →
      ls.length ≤ t.length ∧ ∀ k (hk : k < t.length), k < ls.length → readsPos ls ℓ k = (t.get ⟨k, hk⟩).val
  | [], t, _, _ => ⟨Nat.zero_le _, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | _ :: _, [], _, h => by simp [readsLabels] at h
  | a :: ls, t0 :: t, ℓ, h => by
      unfold readsLabels at h
      split_ifs at h with ht
      obtain ⟨ℓw, hw, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨hlen, hpos⟩ := readsPos_of_readsLabels ls t ℓw hw
      refine ⟨by simpa using hlen, fun k hk hkl => ?_⟩
      cases k with
      | zero => rfl
      | succ k =>
          exact hpos k (by simpa using hk) (by simpa using hkl)

end Reads

/-! ## Identities -/

section Identities

variable {d : ℕ} (code : R.Perms ↪ Fin d) (X : CompressedExpansion R.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (carries : Fin R.signature.coupons → Bool) (isStrip : ℕ → Bool) (e0 : ℕ) (addr : ℕ → ℕ)

/-- An identity row has no variables. -/
theorem nVars_idRow : ∀ row : List (ℕ × Bool), nVars (idRow (S := R.signature) e0 addr row) = 0
  | [] => rfl
  | _ :: row => by
      change (CExpr.varKinds (CExpr.identity (S := R.signature) _) ++ CExpr.varKinds (idRow e0 addr row)).length = 0
      have := nVars_idRow row
      simp only [nVars] at this
      simp [CExpr.varKinds, this]

/-- An identity row has no turns. -/
theorem nTurns_idRow : ∀ row : List (ℕ × Bool), nTurns X ws letterCup (idRow (S := R.signature) e0 addr row) = 0
  | [] => rfl
  | _ :: row => by
      have := nTurns_idRow row
      simp only [nTurns] at this ⊢
      simp [idRow, wordCoords, turnCoords, this]

end Identities

/-! ## The shape of the turn slots -/

section Shape

variable (X : CompressedExpansion R.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])

/-- The turns of a composite are the sum of the turns of its factors. -/
theorem nTurns_comp (f g : CExpr R.signature) :
    nTurns X ws letterCup (.comp f g) = nTurns X ws letterCup f + nTurns X ws letterCup g := by
  simp [nTurns, wordCoords]

/-- The turns of a tensor product are the sum of the turns of its factors. -/
theorem nTurns_tensor (f g : CExpr R.signature) :
    nTurns X ws letterCup (.tensor f g) = nTurns X ws letterCup f + nTurns X ws letterCup g := by
  simp [nTurns, wordCoords]

/-- An identity has no turns. -/
theorem nTurns_identity (q : ℕ × Bool) : nTurns X ws letterCup (.identity q) = 0 := rfl

/-- A cup has as many turns as the two words at its port. -/
theorem nTurns_cup (q : ℕ × Bool) :
    nTurns X ws letterCup (.cup q) = (portWordAt ws q).length + (portWordAt ws q).length := by
  simp [nTurns, wordCoords, turnCoords, SymPlGH.Record.Direct.length_readsSlots,
    SymPlGH.Record.Direct.length_dualWord]

/-- **The turns of the cap of a word** when the caps of the expansion are unread at the rail words (`wordCapAt`,
Lemmas 14.23 and 14.37): none at a rail word, two per letter elsewhere, when the caps of the letters are forced. -/
theorem nTurns_cap_wordCapAt
    {letterCap : ∀ a : Letter, OExpr R.signature [X.letterOf (dualLetter a), X.letterOf a] []} {rail : Letter → Bool}
    (hcapX : ∀ w, X.cap w = some (SymPlGH.Record.Direct.wordCapAt X.letterOf letterCap rail w))
    (hFcap : ∀ a, Forced R laws (letterCap a)) (q : ℕ × Bool) :
    nTurns X ws letterCup (.cap q) = if SymPlGH.Record.Direct.railWord rail (portWordAt ws q) then 0
      else (portWordAt ws q).length + (portWordAt ws q).length := by
  have h := turnCoords_cap_wordCapAt (letterCup := letterCup) (ws := ws) hcapX hFcap q
  split_ifs at h ⊢ <;>
    simp [nTurns, wordCoords, h, SymPlGH.Record.Direct.length_readsSlots, SymPlGH.Record.Direct.length_dualWord]

/-- The variables of a composite are the sum of the variables of its factors. -/
theorem nVars_comp (f g : CExpr R.signature) : nVars (.comp f g) = nVars f + nVars g := by
  simp [nVars, CExpr.varKinds]

/-- The variables of a tensor product are the sum of the variables of its factors. -/
theorem nVars_tensor (f g : CExpr R.signature) : nVars (.tensor f g) = nVars f + nVars g := by
  simp [nVars, CExpr.varKinds]

end Shape

/-- The value of a tuple at an index (`0` past its end). -/
def slotVal {d : ℕ} (t : List (Fin d)) (k : ℕ) : ℕ := ((t[k]?).map Fin.val).getD 0

/-! ## The snake -/

section Snake

variable {d : ℕ} (code : R.Perms ↪ Fin d) (X : CompressedExpansion R.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (carries : Fin R.signature.coupons → Bool) (isStrip : ℕ → Bool) (e0 : ℕ) (addr : ℕ → ℕ)

/-- The position at an index of the first selected word in a concatenation is its position there. -/
theorem posOf_append_left (s₁ s₂ : SelWord R) {k : ℕ} (hk : k < s₁.length) :
    R.posOf (s₁ ++ s₂) k = R.posOf s₁ k := by
  simp [RecordDatum.posOf, List.getElem?_append_left hk]

/-- The position at a shifted index of the second selected word in a concatenation is its position
there. -/
theorem posOf_append_right (s₁ s₂ : SelWord R) (k : ℕ) : R.posOf (s₁ ++ s₂) (s₁.length + k) = R.posOf s₂ k := by
  simp [RecordDatum.posOf, List.getElem?_append_right]

/-- The positions of a suffix are the shifted positions. -/
theorem posOf_drop' (s : SelWord R) (n k : ℕ) : R.posOf (s.drop n) k = R.posOf s (n + k) := by
  simp [RecordDatum.posOf, List.getElem?_drop]

/-- The positions of a prefix agree below its length. -/
theorem posOf_take' (s : SelWord R) {n k : ℕ} (hk : k < n) : R.posOf (s.take n) k = R.posOf s k := by
  simp [RecordDatum.posOf, hk]

/-- Moving a selected word keeps its length. -/
theorem length_selMove (h : R.Perms) : ∀ s : SelWord R, (SelWord.move h s).length = s.length
  | [] => rfl
  | _ :: s => by simp [SelWord.move, length_selMove h s]
/-- The letters of the output of a reader layer on the empty word. -/
theorem fst_outSel_readsOn_nil (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R) :
    ∀ (ls : List (Fin R.letters)) (ℓ : Expr.Labels R.Perms R.readerCount (readsOn (S := R.signature) ls))
      (k : ℕ) (hk : k < (outSel couponOut (readsOn ls) ℓ []).length),
      ((outSel couponOut (readsOn ls) ℓ [])[k]'hk).1 =
        ls[k]'(by rw [← length_outSel_readsOn_nil couponOut ls ℓ]; exact hk)
  | [], ℓ, k, hk => absurd hk (by rw [length_outSel_readsOn_nil]; exact Nat.not_lt_zero _)
  | a :: ls, ℓ, k, hk => by
      have e : outSel couponOut (readsOn (a :: ls)) ℓ [] =
          ((⟨a, ℓ.2.1.2⟩ : Σ a : Fin R.letters, Fin (R.readerCount a)) :: outSel couponOut (readsOn ls) ℓ.2.2 []) := by
        change (([⟨a, ℓ.2.1.2⟩] : SelWord R) ++
            outSel couponOut (readsOn ls) ℓ.2.2 (([] : SelWord R).drop [a].length)) = _
        rfl
      cases k with
      | zero => simp only [e, List.getElem_cons_zero]
      | succ k =>
          simp only [e, List.getElem_cons_succ]
          exact fst_outSel_readsOn_nil couponOut ls ℓ.2.2 k _


/-- The slot value at a position is the value of the entry there. -/
theorem slotVal_eq {d : ℕ} (t : List (Fin d)) (k : ℕ) (hk : k < t.length) : slotVal t k = (t.get ⟨k, hk⟩).val := by
  simp [slotVal, List.getElem?_eq_getElem hk]

/-- The slot values of a suffix are the shifted slot values. -/
theorem slotVal_drop {d : ℕ} (t : List (Fin d)) (n k : ℕ) : slotVal (t.drop n) k = slotVal t (n + k) := by
  simp [slotVal, List.getElem?_drop]

/-- The slot values of a prefix agree below its length. -/
theorem slotVal_take {d : ℕ} (t : List (Fin d)) {n k : ℕ} (hk : k < n) : slotVal (t.take n) k = slotVal t k := by
  simp [slotVal, hk]

/-- The slots of a reader layer read from a tuple are its values. -/
theorem readsPos_eq_slotVal {d : ℕ} {ls : List (Fin R.letters)} {t : List (Fin d)}
    {ℓ : Expr.Labels R.Perms R.readerCount (readsOn (S := R.signature) ls)} (h : readsLabels ls t = some ℓ) {k : ℕ}
    (hk : k < ls.length) : readsPos ls ℓ k = slotVal t k := by
  obtain ⟨hlen, hpos⟩ := readsPos_of_readsLabels ls t ℓ h
  rw [hpos k (lt_of_lt_of_le hk hlen) hk, slotVal_eq]

/-- An identity has no variables. -/
theorem nVars_identity (q : ℕ × Bool) : nVars (CExpr.identity (S := R.signature) q) = 0 := rfl
/-- A cup has no variables. -/
theorem nVars_cup (q : ℕ × Bool) : nVars (CExpr.cup (S := R.signature) q) = 0 := rfl
/-- A cap has no variables. -/
theorem nVars_cap (q : ℕ × Bool) : nVars (CExpr.cap (S := R.signature) q) = 0 := rfl
/-- Splitting the snake: the middle part of `A ++ F ++ B` after `L + L` entries is `F` with `L`
entries dropped. -/
theorem snake_split {α : Type} (A F B : List α) {L r : ℕ} (hA : A.length = L) (hF : F.length = L + r) :
    List.take r (List.drop (L + L) (A ++ F ++ B)) = F.drop L := by
  rw [List.append_assoc, show L + L = A.length + L by omega, ← List.drop_drop, List.drop_left' rfl,
    List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by rw [List.length_drop]; omega),
    List.take_of_length_le (by rw [List.length_drop]; omega)]

/-- Dropping `L + L + r` entries of `A ++ F ++ B` leaves `B`. -/
theorem snake_rest {α : Type} (A F B : List α) {L r : ℕ} (hA : A.length = L) (hF : F.length = L + r) :
    List.drop (L + L + r) (A ++ F ++ B) = B :=
  List.drop_left' (by rw [List.length_append, hA, hF]; omega)

end Snake

/-! ## The values at the end pieces -/

section Pieces

/-- **A slot permutation moves the positions of a letter by a bijection of ℕ** (the identity past its slots). -/
def moveAtEquiv (h : R.Perms) (a : Fin R.letters) : ℕ ≃ ℕ where
  toFun := R.moveAt h a
  invFun := R.moveAt h⁻¹ a
  left_inv v := by
    unfold RecordDatum.moveAt
    by_cases hv : v < R.readerCount a
    · simp [hv]
    · simp [hv]
  right_inv v := by
    unfold RecordDatum.moveAt
    by_cases hv : v < R.readerCount a
    · simp [hv]
    · simp [hv]

/-- **The end piece of a letter of a row** (side, ribbon, position): the letter `i` of the port `(e, b)` is the
position `i` of the ribbon `e` read from the end `false`, the position `|W e| - 1 - i` read from the end `true`. -/
def pieceOf (len : ℕ → ℕ) : List (ℕ × Bool) → ℕ → Bool × ℕ × ℕ
  | [], _ => (false, 0, 0)
  | (e, b) :: row, j =>
      if j < len e then (b, e, if b then len e - 1 - j else j) else pieceOf len row (j - len e)

/-- The number of letters of a row. -/
def rowLen (len : ℕ → ℕ) (row : List (ℕ × Bool)) : ℕ := (row.map fun p => len p.1).sum

/-- The pieces of a concatenated row at positions of the first row are those of the first row. -/
theorem pieceOf_append_left (len : ℕ → ℕ) : ∀ (row row' : List (ℕ × Bool)) (j : ℕ), j < rowLen len row →
    pieceOf len (row ++ row') j = pieceOf len row j
  | [], _, _, h => absurd h (by simp [rowLen])
  | (e, b) :: row, row', j, h => by
      by_cases hj : j < len e
      · simp [pieceOf, hj]
      · have h' : j < len e + rowLen len row := by simpa [rowLen] using h
        simp only [List.cons_append, pieceOf, hj, ↓reduceIte]
        exact pieceOf_append_left len row row' (j - len e) (by omega)

/-- The pieces of a concatenated row past the first row are those of the second row. -/
theorem pieceOf_append_right (len : ℕ → ℕ) : ∀ (row row' : List (ℕ × Bool)) (j : ℕ),
    pieceOf len (row ++ row') (rowLen len row + j) = pieceOf len row' j
  | [], _, j => by simp [rowLen]
  | (e, b) :: row, row', j => by
      have hr : rowLen len ((e, b) :: row) = len e + rowLen len row := by simp [rowLen]
      simp only [List.cons_append, pieceOf, hr, show ¬(len e + rowLen len row + j < len e) by omega, ↓reduceIte,
        show len e + rowLen len row + j - len e = rowLen len row + j by omega]
      exact pieceOf_append_right len row row' j

/-- The pieces of `p :: row` past the head are those of `row`. -/
theorem pieceOf_cons_add (len : ℕ → ℕ) (p : ℕ × Bool) (row : List (ℕ × Bool)) (j : ℕ) :
    pieceOf len (p :: row) (len p.1 + j) = pieceOf len row j := by
  obtain ⟨e, b⟩ := p
  simp [pieceOf]

/-- The pieces at positions within the head agree for rows with the same head. -/
theorem pieceOf_cons_lt (len : ℕ → ℕ) (p : ℕ × Bool) (row row' : List (ℕ × Bool)) {j : ℕ} (hj : j < len p.1) :
    pieceOf len (p :: row) j = pieceOf len (p :: row') j := by
  obtain ⟨e, b⟩ := p
  simp only at hj
  simp [pieceOf, hj]

end Pieces

/-! ## The invariant of a node of the elimination -/

section Invariant

/-- **The data of a node of the elimination** (Lemma 14.34): the piece and the map of every turn slot, the map of
every letter of the row, the steps realised inside the node with their moves, and the starts read inside it with
their values. -/
structure NodeData (d : ℕ) where
  nd : ℕ → Bool × ℕ × ℕ
  sm : List (Fin d) → ℕ → ℕ ≃ ℕ
  pm : List (Fin d) → ℕ → ℕ ≃ ℕ
  links : List ((Bool × ℕ × ℕ) × (Bool × ℕ × ℕ))
  mv : List (Fin d) → Bool × ℕ × ℕ → Bool × ℕ × ℕ → ℕ ≃ ℕ
  starts : List (Bool × ℕ × ℕ)
  startVal : List (Fin d) → Bool × ℕ × ℕ → ℕ

variable {d : ℕ} (code : R.Perms ↪ Fin d) (X : CompressedExpansion R.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (carries : Fin R.signature.coupons → Bool) (isStrip : ℕ → Bool) (len : ℕ → ℕ)

end Invariant

/-- A slot permutation at an optional letter (the identity at none). -/
def moveAtOpt (h : R.Perms) (o : Option (Fin R.letters)) : ℕ ≃ ℕ := o.elim (Equiv.refl ℕ) (moveAtEquiv h)

/-- Moving a filled optional letter is moving the letter. -/
theorem moveAtOpt_some (h : R.Perms) (a : Fin R.letters) (v : ℕ) : moveAtOpt h (some a) v = R.moveAt h a v := rfl

/-- **The data of a rotated node**: the cup slots and the cap slots of the snake read the moved port, the
cup slots and the moved port through the inverse of the move by the top label `g` of the state. -/
def rotData {d : ℕ} (D : NodeData d) (L m n r : ℕ) (g : List (Fin d) → R.Perms) (lt : List (Fin R.letters))
    (pc : ℕ → Bool × ℕ × ℕ) : NodeData d where
  nd k := if k < L then pc (L - 1 - k) else if k < L + L then pc (k - L) else if k < L + L + m then D.nd (k - (L + L))
    else if k < L + L + m + L then pc (L - 1 - (k - (L + L + m))) else pc (k - (L + L + m + L))
  sm y k := if k < L then (D.pm (y.take n) (L - 1 - k)).trans (moveAtOpt (g y) lt[k]?).symm
    else if k < L + L then (D.pm (y.take n) (k - L)).trans (moveAtOpt (g y) lt[L - 1 - (k - L)]?).symm
    else if k < L + L + m then D.sm (y.take n) (k - (L + L))
    else if k < L + L + m + L then D.pm (y.take n) (L - 1 - (k - (L + L + m)))
    else D.pm (y.take n) (k - (L + L + m + L))
  pm y j := if j < r then D.pm (y.take n) (L + j)
    else (D.pm (y.take n) (j - r)).trans (moveAtOpt (g y) lt[L - 1 - (j - r)]?).symm
  links := D.links
  mv y := D.mv (y.take n)
  starts := D.starts
  startVal y := D.startVal (y.take n)

section Rotation

variable {d : ℕ} (code : R.Perms ↪ Fin d) (X : CompressedExpansion R.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (carries : Fin R.signature.coupons → Bool) (isStrip : ℕ → Bool) (len : ℕ → ℕ) (e0 : ℕ) (addr : ℕ → ℕ)

/-- The input length of an identity row is the total length of its port words. -/
theorem inLen_idRow (hempty : (portWordAt ws (e0, false)).length = 0) :
    ∀ row : List (ℕ × Bool), inLen ws (idRow (S := R.signature) e0 addr row) =
      (row.map fun q => (portWordAt ws (SymPlGH.Record.Direct.portAt addr q)).length).sum
  | [] => hempty
  | q :: row => by
      change (portWordAt ws (SymPlGH.Record.Direct.portAt addr q)).length + inLen ws (idRow e0 addr row) = _
      rw [inLen_idRow hempty row]
      simp

end Rotation

/-! ## Owned sides and the tensor product of two nodes -/

section Tensor

/-- The side and ribbon of an end piece. -/
def sideOf (q : Bool × ℕ × ℕ) : Bool × ℕ := (q.1, q.2.1)

/-- **The sides owned by a node** contain those of its ports and of every piece named by its data. -/
def NodeData.Owned {d : ℕ} (D : NodeData d) (own : List (Bool × ℕ)) (nT : ℕ) (row : List (ℕ × Bool)) : Prop :=
  (∀ q ∈ row, (q.2, q.1) ∈ own) ∧ (∀ k < nT, sideOf (D.nd k) ∈ own) ∧
    (∀ pq ∈ D.links, sideOf pq.1 ∈ own ∧ sideOf pq.2 ∈ own) ∧ (∀ s ∈ D.starts, sideOf s ∈ own)

/-- The side of each piece of a row is the side of its port. -/
theorem sideOf_pieceOf (len : ℕ → ℕ) : ∀ (row : List (ℕ × Bool)) (j : ℕ), j < rowLen len row →
    ∃ q ∈ row, sideOf (pieceOf len row j) = (q.2, q.1)
  | [], _, h => absurd h (by simp [rowLen])
  | (e, b) :: row, j, h => by
      by_cases hj : j < len e
      · exact ⟨(e, b), List.mem_cons_self, by simp [pieceOf, hj, sideOf]⟩
      · have h' : j < len e + rowLen len row := by simpa [rowLen] using h
        obtain ⟨q, hq, hs⟩ := sideOf_pieceOf len row (j - len e) (by omega)
        exact ⟨q, List.mem_cons_of_mem _ hq, by simp only [pieceOf, hj, ↓reduceIte]; exact hs⟩

/-- The side of each piece of a row lies in the owned sides. -/
theorem sideOf_pieceOf_mem (len : ℕ → ℕ) {row : List (ℕ × Bool)} {own : List (Bool × ℕ)}
    (h : ∀ q ∈ row, (q.2, q.1) ∈ own) {j : ℕ} (hj : j < rowLen len row) : sideOf (pieceOf len row j) ∈ own := by
  obtain ⟨q, hq, hs⟩ := sideOf_pieceOf len row j hj
  rw [hs]; exact h q hq

/-- **The pieces named by the turn slots of a node lie on their ribbons**: the position of every such piece is
below the length of its ribbon. -/
def NodeData.InRange {d : ℕ} (D : NodeData d) (len : ℕ → ℕ) (nT : ℕ) : Prop :=
  ∀ k < nT, (D.nd k).2.2 < len (D.nd k).2.1

/-- The position of each piece of a row is below the length of its port. -/
theorem pieceOf_pos_lt (len : ℕ → ℕ) : ∀ (row : List (ℕ × Bool)) (j : ℕ), j < rowLen len row →
    (pieceOf len row j).2.2 < len (pieceOf len row j).2.1
  | [], _, h => absurd h (by simp [rowLen])
  | (e, b) :: row, j, h => by
      by_cases hj : j < len e
      · simp only [pieceOf, hj, ↓reduceIte]
        split_ifs <;> omega
      · have h' : j < len e + rowLen len row := by simpa [rowLen] using h
        simp only [pieceOf, hj, ↓reduceIte]
        exact pieceOf_pos_lt len row (j - len e) (by omega)

/-- **The data of the tensor product of two nodes.** -/
def tensData {d : ℕ} (Dx Dy : NodeData d) (nx mx rx : ℕ) : NodeData d where
  nd k := if k < mx then Dx.nd k else Dy.nd (k - mx)
  sm y k := if k < mx then Dx.sm (y.take nx) k else Dy.sm (y.drop nx) (k - mx)
  pm y j := if j < rx then Dx.pm (y.take nx) j else Dy.pm (y.drop nx) (j - rx)
  links := Dx.links ++ Dy.links
  mv y p q := if (p, q) ∈ Dx.links then Dx.mv (y.take nx) p q else Dy.mv (y.drop nx) p q
  starts := Dx.starts ++ Dy.starts
  startVal y s := if s ∈ Dx.starts then Dx.startVal (y.take nx) s else Dy.startVal (y.drop nx) s

variable {d : ℕ} (code : R.Perms ↪ Fin d) (X : CompressedExpansion R.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (carries : Fin R.signature.coupons → Bool) (isStrip : ℕ → Bool) (len : ℕ → ℕ)

end Tensor

/-! ## The cap of a ribbon -/

section Cap

/-- A tensor product is not a read node. -/
theorem occReadNode_tensor (carries : Fin R.signature.coupons → Bool) (c f g : CExpr R.signature) :
    occReadNode carries c (.tensor f g) = false := by
  cases c <;> rfl

/-- A tensor product with a cap on the left is not a read leg. -/
theorem occReadLeg_tensor_cap (carries : Fin R.signature.coupons → Bool) (c : CExpr R.signature) (q : ℕ × Bool)
    (g : CExpr R.signature) : occReadLeg carries c (.tensor (.cap q) g) = false := by
  cases c <;> cases g <;> rfl

/-- The index in the row `(e, b) :: (e, !b) :: row` of the letter at the ribbon position `j` of the side `s`. -/
def capIdx (L : ℕ) (b s : Bool) (j : ℕ) : ℕ :=
  if s = b then (if b then L - 1 - j else j) else L + (if !b then L - 1 - j else j)

/-- **The data of a node after the cap of the ribbon of its first two ports** (E2, E3): the cap slots read the
letters of the two ports; the two sides of every position of the ribbon are linked through the port maps. -/
def capData {d : ℕ} (D : NodeData d) (e L m n : ℕ) (b : Bool) (pc : ℕ → Bool × ℕ × ℕ) : NodeData d where
  nd k := if k < m then D.nd k else pc (k - m)
  sm y k := if k < m then D.sm (y.take n) k else D.pm (y.take n) (k - m)
  pm y j := D.pm (y.take n) (L + L + j)
  links := D.links ++ (List.range L).map fun j => ((false, e, j), (true, e, j))
  mv y p q := if (p, q) ∈ D.links then D.mv (y.take n) p q
    else (D.pm (y.take n) (capIdx L b false p.2.2)).trans (D.pm (y.take n) (capIdx L b true q.2.2)).symm
  starts := D.starts
  startVal y := D.startVal (y.take n)

/-- The pieces of the head port are its positions, reversed on the true side. -/
theorem pieceOf_head (len : ℕ → ℕ) (e : ℕ) (b : Bool) (rest : List (ℕ × Bool)) {i : ℕ} (hi : i < len e) :
    pieceOf len ((e, b) :: rest) i = (b, e, if b then len e - 1 - i else i) := by
  simp [pieceOf, hi]

/-- The piece at a cap index is the cap position. -/
theorem pieceOf_capIdx (len : ℕ → ℕ) (e : ℕ) (b s : Bool) (row : List (ℕ × Bool)) {j : ℕ} (hj : j < len e) :
    pieceOf len ((e, b) :: (e, !b) :: row) (capIdx (len e) b s j) = (s, e, j) := by
  have hc := pieceOf_cons_add len (e, b) ((e, !b) :: row)
  simp only at hc
  cases b <;> cases s
  · rw [show capIdx (len e) false false j = j by simp [capIdx], pieceOf_head len e false _ hj]
    simp
  · rw [show capIdx (len e) false true j = len e + (len e - 1 - j) by simp [capIdx], hc,
      pieceOf_head len e _ _ (by omega)]
    simp only [Bool.not_false, ↓reduceIte, Prod.mk.injEq, true_and]
    omega
  · rw [show capIdx (len e) true false j = len e + j by simp [capIdx], hc, pieceOf_head len e _ _ hj]
    simp
  · rw [show capIdx (len e) true true j = len e - 1 - j by simp [capIdx], pieceOf_head len e true _ (by omega)]
    simp only [↓reduceIte, Prod.mk.injEq, true_and]
    omega

end Cap

/-! ## The elimination -/

section Elimination

variable {d : ℕ} (code : R.Perms ↪ Fin d) (X : CompressedExpansion R.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (carries : Fin R.signature.coupons → Bool) (isStrip : ℕ → Bool) (len : ℕ → ℕ) (e0 : ℕ) (addr : ℕ → ℕ)

/-- The lengths `len` are those of the words at the ports of a row. -/
def LenFits (row : List (ℕ × Bool)) : Prop :=
  ∀ q ∈ row, len q.1 = (portWordAt ws (SymPlGH.Record.Direct.portAt addr q)).length

/-- **The caps at the ports of a row are read**: the cap at a port has the turn coordinates of the read cap of its
word, two for each letter (the ports of the ribbons; Lemma 14.37: only the caps on rail words are unread). -/
def CapsRead (row : List (ℕ × Bool)) : Prop :=
  ∀ q ∈ row, nTurns X ws letterCup (.cap (SymPlGH.Record.Direct.portAt addr q)) =
    (portWordAt ws (SymPlGH.Record.Direct.portAt addr q)).length +
      (portWordAt ws (SymPlGH.Record.Direct.portAt addr q)).length

/-- Rotating keeps the row within its lengths. -/
theorem lenFits_rotK (row : List (ℕ × Bool)) (c : CExpr R.signature) (k : ℕ) (h : LenFits ws len addr row) :
    LenFits ws len addr (SymPlGH.Record.Direct.rotK e0 addr k (row, c)).1 := by
  intro q hq
  rw [SymPlGH.Record.Direct.rotK_fst] at hq
  exact h q (List.mem_rotate.mp hq)

/-- Rotating keeps the caps read. -/
theorem capsRead_rotK (row : List (ℕ × Bool)) (c : CExpr R.signature) (k : ℕ)
    (h : CapsRead X ws letterCup addr row) :
    CapsRead X ws letterCup addr (SymPlGH.Record.Direct.rotK e0 addr k (row, c)).1 := by
  intro q hq
  rw [SymPlGH.Record.Direct.rotK_fst] at hq
  exact h q (List.mem_rotate.mp hq)

/-- The links of the cap of a ribbon: the two sides of each of its positions. -/
def capLinks (e L : ℕ) : List ((Bool × ℕ × ℕ) × (Bool × ℕ × ℕ)) :=
  (List.range L).map fun j => ((false, e, j), (true, e, j))

/-- The data of the empty product. -/
def emptyData (d : ℕ) : NodeData d where
  nd _ := (false, 0, 0)
  sm _ _ := Equiv.refl ℕ
  pm _ _ := Equiv.refl ℕ
  links := []
  mv _ _ _ := Equiv.refl ℕ
  starts := []
  startVal _ _ := 0

end Elimination

/-! ## The elimination steps -/

section Steps

/-- A relation between lists is transported along a permutation of the right list. -/
theorem forall₂_perm_right {α β : Type} {P : α → β → Prop} :
    ∀ {l : List α} {m m' : List β}, List.Forall₂ P l m → m.Perm m' → ∃ l', l.Perm l' ∧ List.Forall₂ P l' m'
  | l, m, m', h, hp => by
      induction hp generalizing l with
      | nil => exact ⟨l, List.Perm.refl _, h⟩
      | cons x _ ih =>
          cases h with
          | cons ha hr =>
              obtain ⟨l', hp', h'⟩ := ih _ hr
              exact ⟨_, hp'.cons _, List.Forall₂.cons ha h'⟩
      | swap x y _ =>
          cases h with
          | cons ha hr =>
              cases hr with
              | cons hb hr' => exact ⟨_, List.Perm.swap _ _ _, List.Forall₂.cons hb (List.Forall₂.cons ha hr')⟩
      | trans _ _ ih₁ ih₂ =>
          obtain ⟨l₁, p₁, h₁⟩ := ih₁ _ h
          obtain ⟨l₂, p₂, h₂⟩ := ih₂ _ h₁
          exact ⟨l₂, p₁.trans p₂, h₂⟩

variable {d : ℕ} (code : R.Perms ↪ Fin d) (X : CompressedExpansion R.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (carries : Fin R.signature.coupons → Bool) (isStrip : ℕ → Bool) (len : ℕ → ℕ) (e0 : ℕ) (addr : ℕ → ℕ)

/-- The data of the nodes of a state of the elimination: owned sides, links and starts. -/
abbrev ElimData := List (List (Bool × ℕ) × List ((Bool × ℕ × ℕ) × (Bool × ℕ × ℕ)) × List (Bool × ℕ × ℕ))

/-- The ribbon removed by one step of the elimination. -/
def stepRibbon (nodes : List (List (ℕ × Bool) × CExpr R.signature)) : List ℕ :=
  match SymPlGH.Record.Direct.fuseSplit nodes with
  | some (p, _, _, _) => [p.1]
  | none =>
    match SymPlGH.Record.Direct.capSplit nodes with
    | some (p, _, _) => [p.1]
    | none => []

/-- Every port of a fused row comes from one of the two rows. -/
theorem fuseNodes_row (e : ℕ) (b : Bool) (x y : List (ℕ × Bool) × CExpr R.signature) (q : ℕ × Bool)
    (hq : q ∈ (SymPlGH.Record.Direct.fuseNodes e0 addr e b x y).1) : q ∈ x.1 ∨ q ∈ y.1 := by
  unfold SymPlGH.Record.Direct.fuseNodes at hq
  simp only at hq
  have h1 := List.mem_of_mem_drop hq
  rw [SymPlGH.Record.Direct.rotK_fst] at h1
  rcases List.mem_append.mp (List.mem_rotate.mp h1) with h | h
  · rw [SymPlGH.Record.Direct.rotK_fst] at h; exact Or.inl (List.mem_rotate.mp h)
  · rw [SymPlGH.Record.Direct.rotK_fst] at h; exact Or.inr (List.mem_rotate.mp h)

/-- Every port of a cap loop row comes from the row. -/
theorem capLoop_row (e : ℕ) (b : Bool) (x : List (ℕ × Bool) × CExpr R.signature) (q : ℕ × Bool)
    (hq : q ∈ (SymPlGH.Record.Direct.capLoop e0 addr e b x).1) : q ∈ x.1 := by
  unfold SymPlGH.Record.Direct.capLoop at hq
  simp only at hq
  have h1 := List.mem_of_mem_drop hq
  rw [SymPlGH.Record.Direct.rotK_fst] at h1
  exact List.mem_rotate.mp h1

/-- Disjointness of the ports of two rows is symmetric. -/
theorem pairwise_disj_symm (a b : List (Bool × ℕ) × List ((Bool × ℕ × ℕ) × (Bool × ℕ × ℕ)) × List (Bool × ℕ × ℕ))
    (h : ∀ q ∈ a.1, q ∉ b.1) : ∀ q ∈ b.1, q ∉ a.1 := fun q hb ha => h q ha hb

/-- The ribbons removed by `k` steps of the elimination. -/
def elimRibbons (e0 : ℕ) (addr : ℕ → ℕ) : ℕ → List (List (ℕ × Bool) × CExpr R.signature) → List ℕ
  | 0, _ => []
  | k + 1, nodes => stepRibbon nodes ++ elimRibbons e0 addr k (SymPlGH.Record.Direct.elimStep e0 addr nodes)

end Steps

end SymPlGH.Evaluation.Odd.Record
