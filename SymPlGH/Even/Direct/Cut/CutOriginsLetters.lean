module

public import SymPlGH.Even.Direct.Cut.CutOrigins
public import SymPlGH.Even.Direct.Cut.CutGraphPathSol
public import SymPlGH.Even.Direct.Cut.CutOwnerTablesRoute

/-!
# The letters read at a key are the letters of its pieces

Lemmas 14.22 and 14.23. Every solution of the equations
of the cut graph of a terminal state carries the letters of the decorated program at the ends: the letter at an end is
the letter of the program there, at the starting ends by their starting values, across a letter unchanged, and across a
join of an owner or a ribbon dualized exactly when the program's letters there are (`endLetter_aPartner`,
`endLetter_bPartner`, `letters_pathSol`). Hence the letters read at a key of the oracle of the instrumented elimination
are the letters of the pieces at its origin: a stretch of the word of a node of the decorated program read forward or
as its dual, rails included, or the literal letters of a table (`keyLetters_terminal`, `inputLetters_terminal`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Algorithm.Bands
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

namespace CutGraph

/-! ## Stretches of lists -/

section Lists

/-- Mapping over the range of `m` reads the first `m` entries. -/
theorem range_map_getD_eq_take {α β : Type} (W : List α) (d : α) (f : α → β) {m : ℕ} (hm : m ≤ W.length) :
    (List.range m).map (fun j => f (W.getD j d)) = (W.map f).take m := by
  refine List.ext_getElem (by simp only [List.length_map, List.length_range, List.length_take]; omega)
    fun i h1 h2 => ?_
  simp only [List.length_map, List.length_range] at h1
  simp only [List.getElem_map, List.getElem_range, List.getElem_take]
  have hi : i < W.length := by omega
  rw [List.getD_eq_getElem W d hi]

/-- Taking one entry after dropping `j` gives the entry at `j`. -/
theorem take_one_drop {α : Type} (l : List α) {j : ℕ} (h : j < l.length) : (l.drop j).take 1 = [l[j]] := by
  rw [List.drop_eq_getElem_cons h]
  rfl

/-- A stretch of the reversed list is the reversed mirrored stretch. -/
theorem mirror_stretch {α : Type} (M : List α) {n s e : ℕ} (hn : M.length = n) (hse : s ≤ e) (he : e ≤ n) :
    ((M.reverse).drop (n - e)).take ((n - s) - (n - e)) = ((M.drop s).take (e - s)).reverse := by
  subst hn
  refine List.ext_getElem (by simp only [List.length_take, List.length_drop, List.length_reverse]; omega)
    fun i h1 h2 => ?_
  simp only [List.length_take, List.length_drop, List.length_reverse] at h1 h2
  simp only [List.getElem_take, List.getElem_drop, List.getElem_reverse, List.length_take, List.length_drop]
  congr 1
  omega

/-- The stretches of consecutive runs concatenate to the stretch of all runs. -/
theorem stretches_runStarts {α : Type} (W : List α) : ∀ (c : ℕ) (rs : List Run),
    (rs.zip (runStarts c rs)).flatMap (fun x => (W.drop x.2).take (x.2 + x.1.2.1 - x.2)) =
      (W.drop c).take (rs.map fun a => a.2.1).sum
  | c, [] => by simp [runStarts]
  | c, a :: rs => by
      rw [runStarts, List.zip_cons_cons, List.flatMap_cons, stretches_runStarts W (c + a.2.1) rs, List.map_cons,
        List.sum_cons, List.take_add, List.drop_drop, Nat.add_sub_cancel_left]

/-- The starts of consecutive runs lie between `c` and `c` plus the total run length. -/
theorem mem_zip_runStarts_le : ∀ (c : ℕ) (rs : List Run), ∀ x ∈ rs.zip (runStarts c rs),
    c ≤ x.2 ∧ x.2 + x.1.2.1 ≤ c + (rs.map fun a => a.2.1).sum
  | c, [], x, hx => by simp at hx
  | c, a :: rs, x, hx => by
      rw [runStarts, List.zip_cons_cons, List.mem_cons] at hx
      rcases hx with rfl | hx
      · simp only [List.map_cons, List.sum_cons]
        omega
      · obtain ⟨h1, h2⟩ := mem_zip_runStarts_le (c + a.2.1) rs x hx
        simp only [List.map_cons, List.sum_cons]
        omega

/-- The run list has the total length of the runs. -/
theorem length_runsList (rs : List Run) : (runsList rs).length = (rs.map fun a => a.2.1).sum := by
  unfold runsList
  rw [List.length_flatMap]
  simp

end Lists

/-! ## The letters of the pieces and of the reads -/

section Letters

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **The datum letters of a raw piece** over a decorated program. -/
def rawPieceLetters (lo : Letter → Fin R.letters) (P₀ : DecoProgram) : RawPiece R → List (Fin R.letters)
  | .inl s => s.map Sigma.fst
  | .inr (w, b, s, e, _) => ((((decoWordAt P₀ w b).map Prod.fst).map lo).drop s).take (e - s)

/-- Numbering pieces does not change their letters. -/
theorem flatMap_pieceLetters_numberPieces (lo : Letter → Fin R.letters) (P₀ : DecoProgram) :
    ∀ (i : ℕ) (ps : List (RawPiece R)),
      (numberPieces i ps).flatMap (pieceLetters lo P₀) = ps.flatMap (rawPieceLetters lo P₀)
  | _, [] => rfl
  | i, .inl s :: ps => by
      rw [numberPieces, List.flatMap_cons, List.flatMap_cons, flatMap_pieceLetters_numberPieces lo P₀ i ps]
      rfl
  | i, .inr (w, b, s, e, true) :: ps => by
      rw [numberPieces, List.flatMap_cons, List.flatMap_cons, flatMap_pieceLetters_numberPieces lo P₀ (i + 1) ps]
      rfl
  | i, .inr (w, b, s, e, false) :: ps => by
      rw [numberPieces, List.flatMap_cons, List.flatMap_cons, flatMap_pieceLetters_numberPieces lo P₀ i ps]
      rfl

/-- The letters of the word in the other orientation are the reversed dual letters. -/
theorem letters_decoWordAt_false (P₀ : DecoProgram) (a : ℕ) :
    (decoWordAt P₀ a false).map Prod.fst = ((decoWordAt P₀ a true).map fun x => dualLetter x.1).reverse := by
  simp only [decoWordAt, Bool.false_eq_true, ↓reduceIte, List.map_reverse, List.map_map]
  rfl

/-- The letters of the word in the flipped orientation are the reversed dual letters. -/
theorem letters_decoWordAt_not (P₀ : DecoProgram) (a : ℕ) (b : Bool) :
    (decoWordAt P₀ a (!b)).map Prod.fst = ((decoWordAt P₀ a b).map fun x => dualLetter x.1).reverse := by
  rw [decoWordAt_not]
  simp only [List.map_reverse, List.map_map]
  rfl

variable (Dd : ReplayDeco) (p : MacroState)

/-- **The datum letters of a read item**, the letter at an end the letter of the decorated program there. -/
def itemLetters (lo : Letter → Fin R.letters) : ReadItem R → List (Fin R.letters)
  | .letter e d _ => [lo (if d then dualLetter (endLetter Dd p e).1 else (endLetter Dd p e).1)]
  | .lit s => [s.1]

variable {Dd p}

/-- The letters of an item are symmetric under reversal. -/
theorem reverse_itemLetters (lo : Letter → Fin R.letters) (it : ReadItem R) :
    (itemLetters Dd p lo it).reverse = itemLetters Dd p lo it := by
  cases it <;> rfl

/-- The letters of a reversed list of items are reversed. -/
theorem flatMap_reverse_itemLetters (lo : Letter → Fin R.letters) (l : List (ReadItem R)) :
    l.reverse.flatMap (itemLetters Dd p lo) = (l.flatMap (itemLetters Dd p lo)).reverse := by
  rw [List.flatMap_reverse]
  congr 1
  exact List.flatMap_congr fun it _ => reverse_itemLetters lo it

/-- The letters of the word items are the letters of the decorated word. -/
theorem wordItems_letters (lo : Letter → Fin R.letters) (t m : ℕ) (b d : Bool)
    (hm : m ≤ (decoWordAt (Dd.prog p) (Dd.raOf p t) true).length) :
    (wordItems (R := R) t m b d).flatMap (itemLetters Dd p lo) =
      ((decoWordAt (Dd.prog p) (Dd.raOf p t) true).map fun x => lo (if d then dualLetter x.1 else x.1)).take m := by
  unfold wordItems
  rw [List.flatMap_map, ← range_map_getD_eq_take _ ((0, false), (0, 0), []) _ hm]
  rw [List.map_eq_flatMap]
  rfl

/-- The letters of literal items are their letters. -/
theorem lits_letters (lo : Letter → Fin R.letters) (l : SelWord R) :
    (l.map ReadItem.lit).flatMap (itemLetters Dd p lo) = l.map Sigma.fst := by
  rw [List.flatMap_map, List.map_eq_flatMap]
  rfl

/-- **A read item carries the letters of the program**, when the values at its ends do. -/
theorem readItem_letters (D : DecoReading R) (leaf : ℕ → R.Perms) {v : CEnd → CutVal R} (it : ReadItem R)
    (hv : ∀ e d g, it = .letter e d g → (v e).1 = (endLetter Dd p e).1) :
    (readItem D leaf v it).map Sigma.fst = itemLetters Dd p D.lo it := by
  cases it with
  | letter e d g =>
      simp only [readItem, List.map_cons, List.map_nil, itemLetters, DecoReading.selOf, hv e d g rfl]
  | lit s => rfl

end Letters

/-! ## The letters of the word nodes of an owner -/

section Owner

variable {L : ExactFieldPresentation} {R : RecordDatum L} {X : CompressedExpansion R.signature}
  {NT : NodeTables R.signature} {Dd : ReplayDeco} {hpos : ∀ a, 0 < R.readerCount a} {transportLabel : ℕ}
  {coreOf : ℕ → Option CoreKind} {rail : Letter → Bool} {p : MacroState}

/-- The letters of a letter piece are its letter. -/
theorem letterPiece_letters (lo : Letter → Fin R.letters) {t j : ℕ} (d : Bool)
    (hlen : (decoWordAt (Dd.prog p) (Dd.raOf p t) true).length = (Dd.segsAt p (Dd.raOf p t)).length)
    (hj : j < (decoWordAt (Dd.prog p) (Dd.raOf p t) true).length) :
    rawPieceLetters (R := R) lo (Dd.prog p) (letterPiece Dd rail p t j d) =
      [lo (if d then dualLetter ((decoWordAt (Dd.prog p) (Dd.raOf p t) true)[j]).1
        else ((decoWordAt (Dd.prog p) (Dd.raOf p t) true)[j]).1)] := by
  unfold letterPiece
  cases d with
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, rawPieceLetters, Nat.add_sub_cancel_left]
      have hj2 : j < (((decoWordAt (Dd.prog p) (Dd.raOf p t) true).map Prod.fst).map lo).length := by
        simpa using hj
      rw [take_one_drop _ hj2]
      simp
  | true =>
      simp only [↓reduceIte, rawPieceLetters]
      rw [letters_decoWordAt_false, List.map_reverse, List.map_map]
      have hM : ((decoWordAt (Dd.prog p) (Dd.raOf p t) true).map (lo ∘ fun x => dualLetter x.1)).length =
          (Dd.segsAt p (Dd.raOf p t)).length := by rw [List.length_map, hlen]
      have hj' : j < (Dd.segsAt p (Dd.raOf p t)).length := by rw [← hlen]; exact hj
      have hj3 : j < ((decoWordAt (Dd.prog p) (Dd.raOf p t) true).map (lo ∘ fun x => dualLetter x.1)).length := by
        simpa using hj
      rw [show (Dd.segsAt p (Dd.raOf p t)).length - 1 - j = (Dd.segsAt p (Dd.raOf p t)).length - (j + 1) by omega,
        mirror_stretch _ hM (Nat.le_add_right j 1) (by omega), Nat.add_sub_cancel_left, take_one_drop _ hj3]
      simp

variable (X NT Dd hpos transportLabel coreOf rail p) in
/-- **The read items at the word nodes of a subrecipe carry the letters of its pieces**, key by key, when the words of
its addresses have one segment per letter and the targets of its transports are not empty. -/
theorem passReads_pieceLetters (lo : Letter → Fin R.letters) : ∀ (r' : Recipe),
    (∀ a ∈ r'.addresses, (decoWordAt (Dd.prog p) (Dd.raOf p a) true).length = (Dd.segsAt p (Dd.raOf p a)).length) →
    (∀ l s t, Expr.coupon l s t ∈ leavesOf r' → NT.listOne l = true → l = transportLabel →
      Dd.segsAt p (Dd.raOf p t) ≠ []) → ∀ offW : ℕ,
    (passReads X NT Dd hpos transportLabel coreOf rail p r' offW).map
        (fun x => (x.1, x.2.flatMap (itemLetters Dd p lo))) =
      (passPieces X NT Dd hpos transportLabel coreOf rail p r' offW).map
        (fun x => (x.1, x.2.flatMap (rawPieceLetters lo (Dd.prog p))))
  | .coupon l s t, hlen, htr, offW => by
      have ht := hlen t (by simp [Expr.addresses])
      simp only [passReads, passPieces]
      by_cases hl1 : NT.listOne l = true
      · rw [ite_eq_left hl1, ite_eq_left hl1]
        by_cases htl : l = transportLabel
        · rw [ite_eq_left htl, ite_eq_left htl]
          have hne := htr l s t (by simp [leavesOf]) hl1 htl
          have h0 : 0 < (decoWordAt (Dd.prog p) (Dd.raOf p t) true).length := by
            rw [ht]
            exact List.length_pos_of_ne_nil hne
          simp only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
            letterPiece_letters lo false ht h0]
          simp only [itemLetters, endLetter, Bool.false_eq_true, ↓reduceIte,
            List.getD_eq_getElem _ _ h0]
        · rw [ite_eq_right htl, ite_eq_right htl]
          cases hco : coreOf l with
          | none =>
              cases X.table l (portWordAt (Dd.words p) (Dd.raOf p s, false))
                (portWordAt (Dd.words p) (Dd.raOf p t, false)) with
              | none => rfl
              | some e =>
                  simp only [Option.map_some, Option.toList_some, List.map_cons, List.map_nil, lits_letters,
                    List.flatMap_cons, List.flatMap_nil, List.append_nil]
                  rfl
          | some k =>
              cases k with
              | sl sg =>
                  have hk : ((Dd.segsAt p (Dd.raOf p t)).length - (Dd.segsAt p (Dd.raOf p s)).length) / 2 ≤
                      (decoWordAt (Dd.prog p) (Dd.raOf p t) true).length := by
                    rw [ht]
                    omega
                  have hM : ((decoWordAt (Dd.prog p) (Dd.raOf p t) true).map (lo ∘ fun x => dualLetter x.1)).length =
                      (Dd.segsAt p (Dd.raOf p t)).length := by rw [List.length_map, ht]
                  simp only [List.map_cons, List.map_nil, List.flatMap_append, flatMap_reverse_itemLetters,
                    wordItems_letters lo t _ true false hk, wordItems_letters lo t _ true true hk,
                    List.flatMap_cons, List.flatMap_nil, List.append_nil, rawPieceLetters, List.drop_zero,
                    Nat.sub_zero, Bool.false_eq_true, ↓reduceIte, letters_decoWordAt_false, List.map_reverse,
                    List.map_map]
                  rw [show (Dd.segsAt p (Dd.raOf p t)).length - ((Dd.segsAt p (Dd.raOf p t)).length -
                        ((Dd.segsAt p (Dd.raOf p t)).length - (Dd.segsAt p (Dd.raOf p s)).length) / 2) =
                      ((Dd.segsAt p (Dd.raOf p t)).length - 0) - ((Dd.segsAt p (Dd.raOf p t)).length -
                        ((Dd.segsAt p (Dd.raOf p t)).length - (Dd.segsAt p (Dd.raOf p s)).length) / 2) by omega,
                    mirror_stretch _ hM (s := 0)
                      (e := ((Dd.segsAt p (Dd.raOf p t)).length - (Dd.segsAt p (Dd.raOf p s)).length) / 2)
                      (Nat.zero_le _) (by omega)]
                  simp only [List.drop_zero, Nat.sub_zero]
                  rfl
              | dl sg =>
                  simp only [List.map_cons, List.map_nil, List.flatMap_assoc, Prod.mk.injEq, true_and,
                    List.cons.injEq, and_true]
                  refine List.flatMap_congr fun j hj => ?_
                  have hj' : j < (decoWordAt (Dd.prog p) (Dd.raOf p t) true).length := by
                    rw [ht]
                    exact List.mem_range.mp hj
                  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, itemLetters, endLetter,
                    letterPiece_letters lo _ ht hj', List.getD_eq_getElem _ _ hj', Bool.false_eq_true, ↓reduceIte]
              | _ =>
                  cases X.table l (portWordAt (Dd.words p) (Dd.raOf p s, false))
                    (portWordAt (Dd.words p) (Dd.raOf p t, false)) with
                  | none => rfl
                  | some e =>
                      simp only [Option.map_some, Option.toList_some, List.map_cons, List.map_nil, lits_letters,
                        List.flatMap_cons, List.flatMap_nil, List.append_nil]
                      rfl
      · rw [ite_eq_right hl1, ite_eq_right hl1]
        rfl
  | .identity _, _, _, _ => rfl
  | .cup w, hlen, _, offW => by
      have hw := hlen w (by simp [Expr.addresses])
      have hle : (Dd.segsAt p (Dd.raOf p w)).length ≤ (decoWordAt (Dd.prog p) (Dd.raOf p w) true).length := by
        rw [hw]
      simp only [passReads, passPieces, List.map_cons, List.map_nil, List.flatMap_append, flatMap_reverse_itemLetters,
        wordItems_letters lo w _ true false hle, wordItems_letters lo w _ false true hle, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, rawPieceLetters, List.drop_zero, Nat.sub_zero, letters_decoWordAt_false,
        List.map_reverse, List.map_map, Bool.false_eq_true, ↓reduceIte]
      simp only [List.take_of_length_le, List.length_map, List.length_reverse, hw, le_refl]
      rfl
  | .cap w, hlen, _, offW => by
      have hw := hlen w (by simp [Expr.addresses])
      have hle : (Dd.segsAt p (Dd.raOf p w)).length ≤ (decoWordAt (Dd.prog p) (Dd.raOf p w) true).length := by
        rw [hw]
      simp only [passReads, passPieces]
      split_ifs
      · rfl
      · simp only [List.map_cons, List.map_nil, List.flatMap_append, flatMap_reverse_itemLetters,
          wordItems_letters lo w _ true true hle, wordItems_letters lo w _ false false hle, List.flatMap_cons,
          List.flatMap_nil, List.append_nil, rawPieceLetters, List.drop_zero, Nat.sub_zero, letters_decoWordAt_false,
          List.map_reverse, List.map_map, Bool.false_eq_true, ↓reduceIte]
        simp only [List.take_of_length_le, List.length_map, List.length_reverse, hw, le_refl]
        rfl
  | .comp f g, hlen, htr, offW => by
      simp only [passReads, passPieces, List.map_append]
      rw [passReads_pieceLetters lo f (fun a ha => hlen a (by simp [Expr.addresses, ha]))
          (fun l s t h => htr l s t (by simp [leavesOf, h])) offW,
        passReads_pieceLetters lo g (fun a ha => hlen a (by simp [Expr.addresses, ha]))
          (fun l s t h => htr l s t (by simp [leavesOf, h])) _]
  | .tensor f g, hlen, htr, offW => by
      simp only [passReads, passPieces, List.map_append]
      rw [passReads_pieceLetters lo f (fun a ha => hlen a (by simp [Expr.addresses, ha]))
          (fun l s t h => htr l s t (by simp [leavesOf, h])) offW,
        passReads_pieceLetters lo g (fun a ha => hlen a (by simp [Expr.addresses, ha]))
          (fun l s t h => htr l s t (by simp [leavesOf, h])) _]

end Owner

/-! ## The letters of the program along the partners -/

section Partners

variable {L : ExactFieldPresentation} {R : RecordDatum L} {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K)
  (carries : Fin R.signature.coupons → Bool) (tableSrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (stripL : ℕ → Bool)
  (hpos : ∀ a, 0 < R.readerCount a) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (chartL listOne : ℕ → Bool)
  (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (rail : Letter → Bool) (p : MacroState)

/-- The dual letter map is injective. -/
theorem dualLetter_inj {a b : Letter} (h : dualLetter a = dualLetter b) : a = b := by
  have h' := congrArg dualLetter h
  simpa [dualLetter] using h'

/-- **Across a letter the program's letter is unchanged.** -/
theorem endLetter_aPartner {Dd : ReplayDeco} {e e' : CEnd} (h : aPartner listOne tsrc rail p e = some e') :
    endLetter Dd p e' = endLetter Dd p e := by
  cases e with
  | own x b =>
      simp only [aPartner] at h
      rcases hown : ownerOf p x.1 with _ | ⟨i, r⟩
      · simp [hown] at h
      · simp only [hown] at h
        split_ifs at h
        obtain rfl := Option.some.inj h
        rfl
  | term v k i => simp [aPartner] at h

include T hpos in
/-- **The program's letters at the two ends of a ribbon letter**: the letter at the far end is the letter at the near
end, dualized when the end bits agree (the letter part of `cross_final`, at the values read off the starting nodes). -/
theorem endLetter_cross
    (hB : BaseFacts X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p)
    {v k i : ℕ} (hv : v < p.1.2.2.length) (hk : k < (vertexAt p v).2.length) (hi : i < portLen p (portOf p v k))
    {e' : CEnd} (hc : crossPartner NT (termDeco NT listOne tsrc rail p) p v k i = some e') :
    (endLetter (termDeco NT listOne tsrc rail p) p e').1 =
      if endBit (exposedEnd p v k i) == endBit e' then
        dualLetter (endLetter (termDeco NT listOne tsrc rail p) p (exposedEnd p v k i)).1
      else (endLetter (termDeco NT listOne tsrc rail p) p (exposedEnd p v k i)).1 := by
  have hPL := portLetters_wOf X NT T carries tableSrc stripL hpos transportLabel coreOf chartL listOne tsrc rail p
    (fun _ => (1 : R.Perms)) (fun _ _ _ => (1 : R.Perms)) hB
  set w := wOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p
    (fun _ => (1 : R.Perms)) (fun _ _ _ => (1 : R.Perms)) with hw
  unfold crossPartner at hc
  split_ifs at hc with hrd
  obtain ⟨⟨u, k'⟩, hq', he'⟩ := Option.map_eq_some_iff.mp hc
  subst he'
  set q := portOf p v k with hqdef
  have hqv : portVertex p q = some (v, k) := portVertex_eq hB.ports hv hk
  have hpos' : ribbonPos p (q.1, !q.2) (ribbonPos p q i) = portLen p q - 1 - i := ribbonPos_dual q i
  simp only [hpos']
  have he : portEnd p q i = exposedEnd p v k i := by simp [portEnd, hqv]
  have he' : portEnd p (q.1, !q.2) (portLen p q - 1 - i) = exposedEnd p u k' (portLen p q - 1 - i) := by
    simp [portEnd, hq']
  obtain ⟨hlen, hlet⟩ := hPL q (v, k) hqv
  obtain ⟨-, hlet'⟩ := hPL (q.1, !q.2) (u, k') hq'
  have hn : portLen p (q.1, !q.2) = portLen p q := portLen_dual p q
  have hi' : portLen p q - 1 - i < portLen p (q.1, !q.2) := by rw [hn]; omega
  have h1 := hlet i hi
  have h2 := hlet' (portLen p q - 1 - i) hi'
  have hg : ((termDeco NT listOne tsrc rail p).portSegs p (q.1, !q.2)).getD (portLen p q - 1 - i)
      (0, false, false, 0) =
        dualSeg (((termDeco NT listOne tsrc rail p).portSegs p q).getD i (0, false, false, 0)) := by
    rw [portSegs_flip, ← hlen]
    exact getD_dualSegs _ (by rw [hlen]; exact hi)
  rw [hg, he'] at h2
  rw [he] at h1
  obtain ⟨l, hl⟩ : ∃ l, ((termDeco NT listOne tsrc rail p).prog p).node
      (((termDeco NT listOne tsrc rail p).portSegs p q).getD i (0, false, false, 0)).1 = .letter l := by
    have hjs : i < ((termDeco NT listOne tsrc rail p).portSegs p q).length := by rw [hlen]; exact hi
    obtain ⟨x, hx, hsx⟩ := mem_portSegs_terminal (List.getElem_mem hjs)
    obtain ⟨-, l, hl⟩ := DecoProgram.occs_letter _ _ x hx
    refine ⟨l, ?_⟩
    rw [List.getD_eq_getElem _ _ hjs, hsx]
    exact hl
  rw [decoWordAt_of_letter hl] at h1
  have h2' : decoWordAt ((termDeco NT listOne tsrc rail p).prog p)
      (dualSeg (((termDeco NT listOne tsrc rail p).portSegs p q).getD i (0, false, false, 0))).1
      (dualSeg (((termDeco NT listOne tsrc rail p).portSegs p q).getD i (0, false, false, 0))).2.1 =
      [orientedLetter ((termDeco NT listOne tsrc rail p).prog p)
        (((termDeco NT listOne tsrc rail p).portSegs p q).getD i (0, false, false, 0))].reverse.map
        DecoLetter.dual := by
    have e1 : (dualSeg (((termDeco NT listOne tsrc rail p).portSegs p q).getD i (0, false, false, 0))).1 =
        (((termDeco NT listOne tsrc rail p).portSegs p q).getD i (0, false, false, 0)).1 := rfl
    have e2 : (dualSeg (((termDeco NT listOne tsrc rail p).portSegs p q).getD i (0, false, false, 0))).2.1 =
        !(((termDeco NT listOne tsrc rail p).portSegs p q).getD i (0, false, false, 0)).2.1 := rfl
    rw [e1, e2, decoWordAt_not, decoWordAt_of_letter hl]
  rw [h2'] at h2
  have h2s : [DecoLetter.dual (orientedLetter ((termDeco NT listOne tsrc rail p).prog p)
      (((termDeco NT listOne tsrc rail p).portSegs p q).getD i (0, false, false, 0)))] =
      [(if endBit (exposedEnd p u k' (portLen p q - 1 - i)) then (w (exposedEnd p u k' (portLen p q - 1 - i))).1
        else dualLetter (w (exposedEnd p u k' (portLen p q - 1 - i))).1,
        (w (exposedEnd p u k' (portLen p q - 1 - i))).2.1, [])] := by
    simpa using h2
  obtain ⟨hL1, -⟩ := letter_cross h1 h2s (by simp)
  exact hL1

include T hpos in
/-- **Across a join the program's letter is dualized exactly when the end bits agree**: at a join of an owner, and
across the ribbon at a target end of an owner or at an end of a coupon node. -/
theorem endLetter_bPartner
    (hB : BaseFacts X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p)
    {e e' : CEnd} (he : e ∈ endsOf (fun _ => false) p)
    (hb : bPartner NT (termDeco NT listOne tsrc rail p) listOne tsrc p e = some e') :
    (endLetter (termDeco NT listOne tsrc rail p) p e').1 =
      if endBit e == endBit e' then dualLetter (endLetter (termDeco NT listOne tsrc rail p) p e).1
      else (endLetter (termDeco NT listOne tsrc rail p) p e).1 := by
  have hPF := portFacts_terminal hB.segs hB.opp hB.ports hB.once
  cases e with
  | own x b =>
      rcases hown : ownerOf p x.1 with _ | ⟨i, r⟩
      · simp [bPartner, hown] at hb
      · rcases hj : Expr.joinPartner p.1.1 listOne tsrc r (x, b) with _ | e''
        · simp only [bPartner, hown, hj] at hb
          rcases hrp : recPort p x b with _ | ⟨v, k, i'⟩
          · simp [hrp] at hb
          · simp only [hrp, Option.bind_some] at hb
            obtain ⟨r', hown', hk, hi', hget⟩ := recPort_spec hrp
            rw [hown] at hown'
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hown')
            obtain ⟨hi, hr, -⟩ := ownerOf_spec hown
            obtain ⟨hlt, hex⟩ := exposedEnd_owner hPF hi hr hk hi'
            have hxb : (Expr.tgtEnds p.1.1 r)[portOffset p i k + i'] = (x, b) := by
              rw [List.getElem?_eq_getElem hlt] at hget
              exact Option.some.inj hget
            have hc := endLetter_cross X NT T carries tableSrc stripL hpos transportLabel coreOf chartL listOne tsrc
              rail p hB hi hk hi' hb
            rw [hex, hxb] at hc
            exact hc
        · simp only [bPartner, hown, hj] at hb
          obtain rfl := Option.some.inj hb
          obtain ⟨hi, hr, -⟩ := ownerOf_spec hown
          exact (endLetter_join X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p hB
            (vertexAt_mem p hi) hr hj).1
  | term v k i =>
      obtain ⟨hv, ⟨l, hl⟩, hk, hi, -⟩ := mem_endsOf_term.mp he
      have hc := endLetter_cross X NT T carries tableSrc stripL hpos transportLabel coreOf chartL listOne tsrc rail p hB
        hv hk hi hb
      rw [exposedEnd_inl hl] at hc
      exact hc

/-- **Linked ends agree on carrying the program's letters.** -/
theorem letters_linked
    (hB : BaseFacts X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p)
    {G : Type} [Group G] {leaf : ℕ → G} {v : CEnd → CutValG G}
    (hv : PathSol X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p leaf v)
    {e s : CEnd} (h : Linked NT (termDeco NT listOne tsrc rail p) rail listOne tsrc p e s) :
    ((v e).1 = (endLetter (termDeco NT listOne tsrc rail p) p e).1 ↔
      (v s).1 = (endLetter (termDeco NT listOne tsrc rail p) p s).1) := by
  unfold Linked at h
  induction h with
  | rel x y hxy =>
      obtain ⟨hx, ha | hb⟩ := hxy
      · rw [hv.letter x hx y ha, endLetter_aPartner listOne tsrc rail p ha]
      · rw [hv.join x hx y hb, endLetter_bPartner X NT T carries tableSrc stripL hpos transportLabel coreOf chartL
          listOne tsrc rail p hB hx hb]
        dsimp only
        split_ifs
        · exact ⟨fun h' => by rw [h'], fun h' => dualLetter_inj h'⟩
        · exact Iff.rfl
  | refl x => exact Iff.rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- **Every solution of the cut graph carries the program's letters at the ends** (Lemma 14.34): every end is linked to
a starting end, whose value carries its letter of the program. -/
theorem letters_pathSol
    (hB : BaseFacts X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p)
    (hstarts : ∀ e ∈ endsOf (fun _ => false) p, ∃ s ∈ endsOf (fun _ => false) p,
      CutStart NT (termDeco NT listOne tsrc rail p) rail listOne tsrc p s ∧
        Linked NT (termDeco NT listOne tsrc rail p) rail listOne tsrc p e s)
    {G : Type} [Group G] {leaf : ℕ → G} {v : CEnd → CutValG G}
    (hv : PathSol X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p leaf v) :
    ∀ e ∈ endsOf (fun _ => false) p, (v e).1 = (endLetter (termDeco NT listOne tsrc rail p) p e).1 := by
  intro e he
  obtain ⟨s, hs, hst, hl⟩ := hstarts e he
  refine (letters_linked X NT T carries tableSrc stripL hpos transportLabel coreOf chartL listOne tsrc rail p hB hv
    hl).mpr ?_
  rw [hv.start s hs hst]
  rfl

end Partners

/-! ## The letters read at the keys and at the inputs -/

section Keys

variable {L : ExactFieldPresentation} {R : RecordDatum L} {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K)
  (carries : Fin R.signature.coupons → Bool) (tableSrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (stripL : ℕ → Bool)
  (hpos : ∀ a, 0 < R.readerCount a) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (chartL listOne : ℕ → Bool)
  (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (rail : Letter → Bool) (p : MacroState)

/-- **The words of an owner have one segment per letter.** -/
theorem length_decoWordAt_owner
    (hB : BaseFacts X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p) {i : ℕ}
    (hi : i < p.1.2.2.length) {r : Recipe} (hr : (vertexAt p i).1 = .inr r) {a : ℕ} (ha : a ∈ r.addresses) :
    (decoWordAt ((termDeco NT listOne tsrc rail p).prog p) ((termDeco NT listOne tsrc rail p).raOf p a) true).length =
      ((termDeco NT listOne tsrc rail p).segsAt p ((termDeco NT listOne tsrc rail p).raOf p a)).length := by
  have hvm := vertexAt_mem p hi
  have hone := hB.laws.oneLetter _ hvm r hr
  have hw : decoWordAt ((termDeco NT listOne tsrc rail p).prog p) ((termDeco NT listOne tsrc rail p).raOf p a) true =
      ((termDeco NT listOne tsrc rail p).segsAt p ((termDeco NT listOne tsrc rail p).raOf p a)).map
        (orientedLetter ((termDeco NT listOne tsrc rail p).prog p)) := by
    simp only [decoWordAt, ↓reduceIte]
    rw [← wordsOK_atom r (hB.laws.owners _ hvm r hr).1 a ha, segDecoWord_of_letters (hone a ha)]
  rw [hw, List.length_map]

/-- **The target of a transport is not empty.** -/
theorem transport_segs_ne_nil
    (hB : BaseFacts X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p) {i : ℕ}
    (hi : i < p.1.2.2.length) {r : Recipe} (hr : (vertexAt p i).1 = .inr r) {l s t : ℕ}
    (hc : Expr.coupon l s t ∈ leavesOf r) (hl1 : NT.listOne l = true) (htl : l = transportLabel) :
    (termDeco NT listOne tsrc rail p).segsAt p ((termDeco NT listOne tsrc rail p).raOf p t) ≠ [] :=
  (tableVals_terminal X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p hB hi hr
    (fun _ => (1 : R.Perms)) (fun _ => 1)).transports (l, s, t) (triple_of_coupon_mem_leavesOf hc) hl1 htl

include T hpos in
/-- **The word of a port, read in its orientation, carries the letters at its exposed ends**, dualized at an end of
end bit `false`. -/
theorem portWord_endLetters
    (hB : BaseFacts X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p) {q : ℕ × Bool}
    {vk : ℕ × ℕ} (hq : portVertex p q = some vk) :
    (decoWordAt ((termDeco NT listOne tsrc rail p).prog p) ((termDeco NT listOne tsrc rail p).addrOf p q.1)
        (!q.2)).map Prod.fst =
      (List.range (portLen p q)).map fun j =>
        if endBit (exposedEnd p vk.1 vk.2 j) then
          (endLetter (termDeco NT listOne tsrc rail p) p (exposedEnd p vk.1 vk.2 j)).1
        else dualLetter (endLetter (termDeco NT listOne tsrc rail p) p (exposedEnd p vk.1 vk.2 j)).1 := by
  obtain ⟨u, k⟩ := vk
  obtain ⟨hu, hk, rfl⟩ := portVertex_spec hq
  have hvm := vertexAt_mem p hu
  have hPL := portLetters_wOf X NT T carries tableSrc stripL hpos transportLabel coreOf chartL listOne tsrc rail p
    (fun _ => (1 : R.Perms)) (fun _ _ _ => (1 : R.Perms)) hB
  obtain ⟨hlenq, hlet⟩ := hPL (portOf p u k) (u, k) hq
  have hletq : ∀ s ∈ (termDeco NT listOne tsrc rail p).portSegs p (portOf p u k),
      ∃ l, ((termDeco NT listOne tsrc rail p).prog p).node s.1 = .letter l := by
    intro s hs
    obtain ⟨x, hx, hsx⟩ := mem_portSegs_terminal hs
    obtain ⟨-, l, hl⟩ := DecoProgram.occs_letter _ _ x hx
    exact ⟨l, by rw [hsx]; exact hl⟩
  have hrib := derivedDeco_ribbons NT (fun _ => terminalDatum listOne tsrc rail NT p) p (vertexAt p u) hvm
    (portOf p u k) (portOf_mem p hk)
  have hw := segDecoWord_portSegs (termDeco NT listOne tsrc rail p) p (portOf p u k) hrib
  rw [← hw, segDecoWord_of_letters hletq, List.map_map]
  refine List.ext_getElem (by simp [hlenq]) fun j h1 h2 => ?_
  have hj : j < portLen p (portOf p u k) := by simpa [hlenq] using h1
  have hjs : j < ((termDeco NT listOne tsrc rail p).portSegs p (portOf p u k)).length := by rw [hlenq]; exact hj
  obtain ⟨l, hl⟩ := hletq _ (List.getElem_mem hjs)
  have h := hlet j hj
  rw [List.getD_eq_getElem _ _ hjs, decoWordAt_of_letter hl] at h
  have hpe : portEnd p (portOf p u k) j = exposedEnd p u k j := by simp [portEnd, hq]
  rw [hpe] at h
  have h' := congrArg Prod.fst (List.cons.inj h).1
  simp only [List.getElem_map, List.getElem_range, Function.comp_apply]
  exact h'

include T hpos in
/-- The port word at a terminal port has the length of its ribbon word. -/
theorem length_portWord_terminal
    (hB : BaseFacts X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p) {q : ℕ × Bool}
    {vk : ℕ × ℕ} (hq : portVertex p q = some vk) :
    (decoWordAt ((termDeco NT listOne tsrc rail p).prog p) ((termDeco NT listOne tsrc rail p).addrOf p q.1)
      (!q.2)).length = portLen p q := by
  have h := congrArg List.length (portWord_endLetters X NT T carries tableSrc stripL hpos transportLabel coreOf chartL
    listOne tsrc rail p hB hq)
  simpa using h

include T hpos in
/-- **The exposed ends of a port carry the letters of its word**, dualized when flagged. -/
theorem portItems_letters
    (hB : BaseFacts X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p)
    (lo : Letter → Fin R.letters) (q : ℕ × Bool) (d : Bool) (g : AccTerm) :
    (portItems (R := R) p q d g).flatMap (itemLetters (termDeco NT listOne tsrc rail p) p lo) =
      match portVertex p q with
      | some _ => (decoWordAt ((termDeco NT listOne tsrc rail p).prog p)
          ((termDeco NT listOne tsrc rail p).addrOf p q.1) (!q.2)).map fun x => lo (if d then dualLetter x.1 else x.1)
      | none => [] := by
  unfold portItems
  cases hq : portVertex p q with
  | none => rfl
  | some vk =>
      dsimp only
      have hw := portWord_endLetters X NT T carries tableSrc stripL hpos transportLabel coreOf chartL listOne tsrc rail
        p hB hq
      have hm : (decoWordAt ((termDeco NT listOne tsrc rail p).prog p) ((termDeco NT listOne tsrc rail p).addrOf p q.1)
          (!q.2)).map (fun x => lo (if d then dualLetter x.1 else x.1)) =
          ((decoWordAt ((termDeco NT listOne tsrc rail p).prog p) ((termDeco NT listOne tsrc rail p).addrOf p q.1)
            (!q.2)).map Prod.fst).map (fun a => lo (if d then dualLetter a else a)) := by
        rw [List.map_map]
        rfl
      rw [hm, hw, List.map_map, List.flatMap_map, List.map_eq_flatMap]
      refine List.flatMap_congr fun j _ => ?_
      simp only [itemLetters, Function.comp_apply]
      cases d <;> cases endBit (exposedEnd p vk.1 vk.2 j) <;> simp [dualLetter]

include T hpos in
/-- **The pieces of a port read the letters of its word.** -/
theorem portPieces_letters
    (hB : BaseFacts X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p)
    (hRl : RailFacts listOne tsrc rail p) (hpr : PortsOff rail p) (lo : Letter → Fin R.letters) (q : ℕ × Bool) :
    (portPieces (R := R) (termDeco NT listOne tsrc rail p) rail p q).flatMap
        (rawPieceLetters lo ((termDeco NT listOne tsrc rail p).prog p)) =
      match portVertex p q with
      | some _ => (decoWordAt ((termDeco NT listOne tsrc rail p).prog p)
          ((termDeco NT listOne tsrc rail p).addrOf p q.1) (!q.2)).map fun x => lo x.1
      | none => [] := by
  have hF := portFacts_terminal hB.segs hB.opp hB.ports hB.once
  unfold portPieces
  cases hq : portVertex p q with
  | none => rfl
  | some vk =>
      obtain ⟨v, k⟩ := vk
      obtain ⟨hv, hk, hqe⟩ := portVertex_spec hq
      dsimp only
      rw [List.flatMap_map]
      have hst := stretches_runStarts (((decoWordAt ((termDeco NT listOne tsrc rail p).prog p)
        ((termDeco NT listOne tsrc rail p).addrOf p q.1) (!q.2)).map Prod.fst).map lo) 0 (portRunsCut rail p v k)
      simp only [rawPieceLetters]
      rw [hst, List.drop_zero]
      have hsum : ((portRunsCut rail p v k).map fun a => a.2.1).sum = portLen p q := by
        rw [← length_runsList, portRunsCut, runsList_refineRuns, runsList_portRuns hF hRl hpr hv hk, hqe]
        simp
      rw [hsum, List.take_of_length_le (by simp [length_portWord_terminal X NT T carries tableSrc stripL hpos
        transportLabel coreOf chartL listOne tsrc rail p hB hq]), List.map_map]
      rfl

include T hpos in
/-- **The pieces of a port read in the other orientation and reversed read the dual letters of its word,
reversed.** -/
theorem portPieces_mirror_letters
    (hB : BaseFacts X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p)
    (hRl : RailFacts listOne tsrc rail p) (hpr : PortsOff rail p) (lo : Letter → Fin R.letters) (q : ℕ × Bool) :
    (((portPieces (R := R) (termDeco NT listOne tsrc rail p) rail p q).map (mirrorPiece (portLen p q))).reverse).flatMap
        (rawPieceLetters lo ((termDeco NT listOne tsrc rail p).prog p)) =
      match portVertex p q with
      | some _ => ((decoWordAt ((termDeco NT listOne tsrc rail p).prog p)
          ((termDeco NT listOne tsrc rail p).addrOf p q.1) (!q.2)).map fun x => lo (dualLetter x.1)).reverse
      | none => [] := by
  have hF := portFacts_terminal hB.segs hB.opp hB.ports hB.once
  unfold portPieces
  cases hq : portVertex p q with
  | none => rfl
  | some vk =>
      obtain ⟨v, k⟩ := vk
      obtain ⟨hv, hk, hqe⟩ := portVertex_spec hq
      dsimp only
      set W := decoWordAt ((termDeco NT listOne tsrc rail p).prog p) ((termDeco NT listOne tsrc rail p).addrOf p q.1)
        (!q.2) with hW
      set M := W.map fun x => lo (dualLetter x.1) with hM
      have hWlen : W.length = portLen p q :=
        length_portWord_terminal X NT T carries tableSrc stripL hpos transportLabel coreOf chartL listOne tsrc rail p hB
          hq
      have hsum : ((portRunsCut rail p v k).map fun a => a.2.1).sum = portLen p q := by
        rw [← length_runsList, portRunsCut, runsList_refineRuns, runsList_portRuns hF hRl hpr hv hk, hqe]
        simp
      rw [List.flatMap_reverse, List.map_map, List.flatMap_map]
      simp only [Function.comp_apply]
      have hpiece : ∀ x ∈ (portRunsCut rail p v k).zip (runStarts 0 (portRunsCut rail p v k)),
          (rawPieceLetters (R := R) lo ((termDeco NT listOne tsrc rail p).prog p)
            (mirrorPiece (portLen p q) (.inr ((termDeco NT listOne tsrc rail p).addrOf p q.1, !q.2, x.2,
              x.2 + x.1.2.1, true)))).reverse = (M.drop x.2).take (x.2 + x.1.2.1 - x.2) := by
        intro x hx
        obtain ⟨-, hle⟩ := mem_zip_runStarts_le 0 _ x hx
        rw [hsum, Nat.zero_add] at hle
        simp only [mirrorPiece, rawPieceLetters, Bool.not_not]
        have hdual : ((decoWordAt ((termDeco NT listOne tsrc rail p).prog p)
            ((termDeco NT listOne tsrc rail p).addrOf p q.1) q.2).map Prod.fst).map lo = M.reverse := by
          have h := letters_decoWordAt_not ((termDeco NT listOne tsrc rail p).prog p)
            ((termDeco NT listOne tsrc rail p).addrOf p q.1) (!q.2)
          rw [Bool.not_not] at h
          rw [h, List.map_reverse, List.map_map]
          rfl
        have hMl : M.length = portLen p q := by rw [hM, List.length_map, hWlen]
        rw [hdual, mirror_stretch M (s := x.2) (e := x.2 + x.1.2.1) hMl (by omega) (by omega), List.reverse_reverse]
      rw [List.flatMap_congr hpiece, stretches_runStarts, List.drop_zero, hsum,
        List.take_of_length_le (by rw [hM, List.length_map, hWlen])]

include T hpos in
/-- **The letters read at an origin are the letters of its pieces.** -/
theorem originRead_letters
    (hB : BaseFacts X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p)
    (hRl : RailFacts listOne tsrc rail p) (hpr : PortsOff rail p) (lo : Letter → Fin R.letters) (o : KeyOrigin) :
    (originRead X NT (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p o).flatMap
        (itemLetters (termDeco NT listOne tsrc rail p) p lo) =
      (originPieces X NT (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p o).flatMap
        (pieceLetters lo ((termDeco NT listOne tsrc rail p).prog p)) := by
  cases o with
  | word v k =>
      dsimp only [originRead, originPieces]
      cases hvt : (vertexAt p v).1 with
      | inl c => rfl
      | inr r =>
          dsimp only
          have hvi := lt_of_vertexAt_inr hvt
          rw [flatMap_pieceLetters_numberPieces]
          have key := congrArg (fun l => l.lookup k) (passReads_pieceLetters X NT (termDeco NT listOne tsrc rail p) hpos
            transportLabel coreOf rail p lo r
            (fun a ha => length_decoWordAt_owner X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc
              rail p hB hvi hvt ha)
            (fun l s t hc hl1 htl => transport_segs_ne_nil X NT carries tableSrc stripL transportLabel coreOf chartL
              listOne tsrc rail p hB hvi hvt hc hl1 htl) 0)
          simp only [lookup_map_snd] at key
          cases h1 : (passReads X NT (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p r 0).lookup
              k <;>
            cases h2 : (passPieces X NT (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p r 0).lookup
              k <;> simp_all
  | rotCup q P =>
      simp only [originRead, originPieces, List.flatMap_append, flatMap_reverse_itemLetters,
        flatMap_pieceLetters_numberPieces,
        portItems_letters X NT T carries tableSrc stripL hpos transportLabel coreOf chartL listOne tsrc rail p hB,
        portPieces_letters X NT T carries tableSrc stripL hpos transportLabel coreOf chartL listOne tsrc rail p hB hRl
          hpr,
        portPieces_mirror_letters X NT T carries tableSrc stripL hpos transportLabel coreOf chartL listOne tsrc rail p
          hB hRl hpr]
      cases portVertex p q <;> simp
  | rotCap q P =>
      simp only [originRead, originPieces, List.flatMap_append, flatMap_reverse_itemLetters,
        flatMap_pieceLetters_numberPieces,
        portItems_letters X NT T carries tableSrc stripL hpos transportLabel coreOf chartL listOne tsrc rail p hB,
        portPieces_letters X NT T carries tableSrc stripL hpos transportLabel coreOf chartL listOne tsrc rail p hB hRl
          hpr,
        portPieces_mirror_letters X NT T carries tableSrc stripL hpos transportLabel coreOf chartL listOne tsrc rail p
          hB hRl hpr]
      cases portVertex p q <;> simp
  | ribCap q₀ P₀ q₁ P₁ =>
      simp only [originRead, originPieces, List.flatMap_append, flatMap_pieceLetters_numberPieces,
        portItems_letters X NT T carries tableSrc stripL hpos transportLabel coreOf chartL listOne tsrc rail p hB,
        portPieces_letters X NT T carries tableSrc stripL hpos transportLabel coreOf chartL listOne tsrc rail p hB hRl
          hpr]
      cases portVertex p q₀ <;> cases portVertex p q₁ <;> simp

/-- **(i) The letters of the value of a key of the oracle are the letters of the pieces at its
origin** (Lemma 14.34), at
every reading and every leaf assignment, rails included: a stretch of the word of a node of the decorated program read
forward or as its dual, or the literal letters of a table. -/
theorem keyLetters_terminal
    (hB : BaseFacts X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p)
    (hC : CutGraphCorrect X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p)
    (hRl : RailFacts listOne tsrc rail p) (hpr : PortsOff rail p) {off : ℕ} {σ : DecoSel R AccTerm}
    (hσ : (decoFinalW X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p).2.2.1.lookup off =
      some σ) (D : DecoReading R) (leaf : ℕ → R.Perms) :
    (DecoSel.den ((termDeco NT listOne tsrc rail p).prog p) D (σ.map (AccTerm.eval leaf (fun _ => 1)))).map
        Sigma.fst =
      ((((finalKt X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p).2.2.1.lookup off).map
        (originPieces X NT (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p)).getD []).flatMap
          (pieceLetters D.lo ((termDeco NT listOne tsrc rail p).prog p)) := by
  obtain ⟨v, hv⟩ := hC.sol leaf
  have hlet := letters_pathSol X NT T carries tableSrc stripL hpos transportLabel coreOf chartL listOne tsrc rail p hB
    (fun e he => by
      obtain ⟨s, hs, hst, hl, -⟩ := hC.starts e he
      exact ⟨s, hs, hst, hl⟩) hv
  rw [hC.keys leaf v hv off σ hσ D, List.map_flatMap]
  rw [List.flatMap_congr fun it hit => readItem_letters D leaf it fun e d g h =>
    hlet e (hC.reads.1 off e d g (List.mem_append_left _ (h ▸ hit)))]
  unfold keyRead
  cases (finalKt X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p).2.2.1.lookup off with
  | none => rfl
  | some o =>
      exact originRead_letters X NT T carries tableSrc stripL hpos transportLabel coreOf chartL listOne tsrc rail p hB
        hRl hpr D.lo o

end Keys

end CutGraph

end SymPlGH.Record.Direct
