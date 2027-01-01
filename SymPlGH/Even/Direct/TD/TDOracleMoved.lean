module

public import SymPlGH.Even.Direct.TD.TDOracleTransfer
public import SymPlGH.Even.Direct.TD.TDOracleShort
public import SymPlGH.Even.Direct.Elim.ElimMergeTyping
public import SymPlGH.Even.Direct.MapAddrFlow
public import SymPlGH.Even.Direct.Route.RouteMemoHandle
public import SymPlGH.Even.Direct.Route.RouteTransports
public import SymPlGH.Even.Direct.Compile.CompileRotate
public import SymPlGH.Even.Direct.TD.TDOracleRuns
public import SymPlGH.Even.Direct.Route.RouteNormP
public import SymPlGH.Even.Direct.RouteWalk.RouteWalkPairs
public import SymPlGH.Evaluation.Odd.Record.TypedMemoHandle

/-!
# The typed oracle along the address map, and the read caps

Lemmas 14.23 and 14.34 (every stored word has an immutable address, and the
compilation reads its words at the addresses of a compressed program carrying the same decorated words) and
Lemmas 14.36 and 14.37, at the typed datum of Lemmas 14.24 and 14.37.

The walk of the route runs on the compressed program `compactProg S Pc`; its statements are made over the decorated
replay `compactProg S P₀`. The merged value of a key over the compressed program has its pieces moved to nodes with
the same words (`movePiece`), its compact value placed after the compressed program. Typed at one list of lifts:

* the two typed merged values select one word (`den_mergedOracle_moved`): their data read the same letters
  (`selDataM_mergedOracle_compact`), so the value over the compressed program is typed with the value over the
  replay, and two typed values whose data read the same letters select one word (`den_typedSelL_of_sameData`);
* their references have one port word (`refPortWord_mergedOracle_moved`): a value with a rail is a concatenation on
  both programs, a value without one is the compact value placed after either program, whose references read nodes
  with one word (`refPortWord_typedSelL_of_termsAlong`);
* they keep the outputs of the strips alike (`stripsAlike_mergedOracle_moved`): the two parts of each concatenation
  select one word, part by part (`selDataM_pieceTerm_movePiece`, `stripsAlike_of_termsAlong`);
* off the keys both values are empty, so these hold at every offset (`den_tdOracleL_moved`,
  `refPortWord_tdOracleL_moved`, `stripsAlike_tdOracleL_moved`).

A whole port of rails, with its rails put back, is one reference under the unit (`pieceTerm_wholeRail`); a read cap
or read cup whose pure pieces carry a rail references its two whole runs (`refs_mergeKey_wholePair`), so its split
segments spell its port word. A cap list typed from a lift is the cap list of its typed
segments (`typedSelZ_capSegs`): the genuine dual of every segment is read at the lift at the end of the segment, so the
two references of a segment reach one typed node; the segments of the typed cap list spell the typed word of the
segments at their left lift (`segWord_typedPortSegs`). So a merged value at a read cap typed at lifts running from the
right lift of the cap has the shape of the oracle values at the typed datum (`oracleShapeT_cap_of_capSegs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## Two values whose data read the same letters -/

section SameData

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} [RT.PrincipalReaders] {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ)
  (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) {lo : Letter → Fin R₀.letters} {tl : Letter → H → Letter}
  {loT : Letter → Fin RT.letters}

/-- **A value whose data read those of a typed value selects the same word** (Lemma 14.37 at the typed datum,
Lemmas 14.34 and 14.37), the two values read over two programs, each with its own typing table: the second
value is typed
with the first (its data are those of a typed value), and two typed values whose data read the same letters select
one word. -/
theorem den_typedSelL_of_sameData (st : ℕ × ℕ → H × Fin R₀.letters) (hpos : ∀ a, 0 < R₀.readerCount a)
    (hlo : ∀ x l, loT (tl x l) = T.lo l (lo x))
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
    (hsd : ∀ y, RT.letterSort (loT (dualLetter y)) = RT.letterSort (loT y)) (D₀ : DecoReading R₀)
    (untyped : Fin RT.letters → Fin R₀.letters) (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a)
    {P P' : DecoProgram} {κ κ' : ℕ → H}
    (hκ : ∀ i u, TypesNode T lo st (fun h => (pv h).right) P i u → TypesNode T lo st (fun h => (pv h).right) P i (κ i))
    (hκ' : ∀ i u, TypesNode T lo st (fun h => (pv h).right) P' i u →
      TypesNode T lo st (fun h => (pv h).right) P' i (κ' i))
    {σ σ' : DecoSel R₀ (RT.Perms ⋊[actHom hτ.act hτ.mul] H)} {ls : List H} (hσ : TypedSelM hτ pv lo P st σ ls)
    (hd : List.Forall₂ (SameDatum hτ (loT := loT)) (selDataM hτ pv lo tl P σ ls) (selDataM hτ pv lo tl P' σ' ls)) :
    DecoSel.den (typedDecoProgram T lo tl P') (tdReading D₀ loT untyped hcount (fun h => (pv h).left) P' act κ')
        (typedSelL T lo hreaders P' (σ'.map fun x => x.left) ls) =
      DecoSel.den (typedDecoProgram T lo tl P) (tdReading D₀ loT untyped hcount (fun h => (pv h).left) P act κ)
        (typedSelL T lo hreaders P (σ.map fun x => x.left) ls) := by
  have hσ' : TypedSelM hτ pv lo P' st σ' ls :=
    typedSelM_of_sameData hτ pv P' st hpos hlo hsd (fun _ => false) P σ' σ ls ls hσ
      (by
        simp only [Bool.not_false, List.filter_true]
        exact hd.flip.imp fun _ _ h => sameDatum_symm hτ h)
      fun _ _ h => (Bool.false_ne_true h).elim
  exact den_typedSelL_eq_of_data hτ pv st hpos hlo hdual hsd D₀ untyped hcount hκ hκ' hσ hσ' hd

/-- **Terms reading the same words select the same word**, typed at one list of lifts over two programs. -/
theorem den_typedSelL_of_termsAlong (st : ℕ × ℕ → H × Fin R₀.letters) (hpos : ∀ a, 0 < R₀.readerCount a)
    (hlo : ∀ x l, loT (tl x l) = T.lo l (lo x)) (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
    (hsd : ∀ y, RT.letterSort (loT (dualLetter y)) = RT.letterSort (loT y)) (D₀ : DecoReading R₀)
    (untyped : Fin RT.letters → Fin R₀.letters) (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a)
    {P P' : DecoProgram} {κ κ' : ℕ → H}
    (hκ : ∀ i u, TypesNode T lo st (fun h => (pv h).right) P i u → TypesNode T lo st (fun h => (pv h).right) P i (κ i))
    (hκ' : ∀ i u, TypesNode T lo st (fun h => (pv h).right) P' i u →
      TypesNode T lo st (fun h => (pv h).right) P' i (κ' i))
    {σ σ' : DecoSel R₀ (RT.Perms ⋊[actHom hτ.act hτ.mul] H)} (h : TermsAlong P P' σ σ') {ls : List H}
    (hσ : TypedSelM hτ pv lo P st σ ls) :
    DecoSel.den (typedDecoProgram T lo tl P') (tdReading D₀ loT untyped hcount (fun h => (pv h).left) P' act κ')
        (typedSelL T lo hreaders P' (σ'.map fun x => x.left) ls) =
      DecoSel.den (typedDecoProgram T lo tl P) (tdReading D₀ loT untyped hcount (fun h => (pv h).left) P act κ)
        (typedSelL T lo hreaders P (σ.map fun x => x.left) ls) :=
  den_typedSelL_of_sameData hτ pv st hpos hlo hdual hsd D₀ untyped hcount hκ hκ' hσ
    (selDataM_of_termsAlong hτ pv (loT := loT) hmate hdual h ls)

end SameData

/-! ## The merged values over the compressed program -/

section Moved

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} [RT.PrincipalReaders] {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ)
  (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) {lo : Letter → Fin R₀.letters} {tl : Letter → H → Letter}
  {loT : Letter → Fin RT.letters}

/-- **The merged values of a key over the two compact programs select one word** (Lemmas 14.34, 14.36 and 14.37 at
the typed datum): the pieces moved to nodes with the same words, the compact value placed after either program, at
lifts running along the merged letters or with stretches of at most one letter, the value over the replay typed. -/
theorem den_mergedOracle_moved (st : ℕ × ℕ → H × Fin R₀.letters) (hpos : ∀ a, 0 < R₀.readerCount a)
    (hlo : ∀ x l, loT (tl x l) = T.lo l (lo x)) (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
    (hsd : ∀ y, RT.letterSort (loT (dualLetter y)) = RT.letterSort (loT y)) (D₀ : DecoReading R₀)
    (untyped : Fin RT.letters → Fin R₀.letters) (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a)
    (rail : Letter → Bool) (S : SharedPositions R₀) {P₀ Pc : DecoProgram} (ψ : ℕ → ℕ)
    (cv : List (ℕ × DecoSel R₀ ℕ)) (origins : ℕ → List (KeyPiece R₀)) {κ κ' : ℕ → H}
    (hκ : ∀ i u, TypesNode T lo st (fun h => (pv h).right) (compactProg S P₀) i u →
      TypesNode T lo st (fun h => (pv h).right) (compactProg S P₀) i (κ i))
    (hκ' : ∀ i u, TypesNode T lo st (fun h => (pv h).right) (compactProg S Pc) i u →
      TypesNode T lo st (fun h => (pv h).right) (compactProg S Pc) i (κ' i))
    (off : ℕ) (ls : List H)
    (hmv : ∀ w b s e p, (.inr (w, b, s, e, p) : KeyPiece R₀) ∈ origins off →
      w < P₀.length ∧ ψ w < Pc.length ∧ Pc.word (ψ w) = P₀.word w)
    (hrun : RunsAlong T ls (decoSelLetters lo (compactProg S P₀)
      (mergedOracle (compactProg S P₀) pv rail (cv.map fun t => (t.1, t.2.shiftRefs P₀.length)) origins off)) ∨
      PiecesShort lo (compactProg S P₀) (origins off))
    (hty : TypedSelM hτ pv lo (compactProg S P₀) st
      (mergedOracle (compactProg S P₀) pv rail (cv.map fun t => (t.1, t.2.shiftRefs P₀.length)) origins off) ls) :
    DecoSel.den (typedDecoProgram T lo tl (compactProg S Pc))
        (tdReading D₀ loT untyped hcount (fun h => (pv h).left) (compactProg S Pc) act κ')
        (typedSelL T lo hreaders (compactProg S Pc)
          ((mergedOracle (compactProg S Pc) pv rail (cv.map fun t => (t.1, t.2.shiftRefs Pc.length))
            (fun k => (origins k).map (movePiece ψ)) off).map fun x => x.left) ls) =
      DecoSel.den (typedDecoProgram T lo tl (compactProg S P₀))
        (tdReading D₀ loT untyped hcount (fun h => (pv h).left) (compactProg S P₀) act κ)
        (typedSelL T lo hreaders (compactProg S P₀)
          ((mergedOracle (compactProg S P₀) pv rail (cv.map fun t => (t.1, t.2.shiftRefs P₀.length)) origins
            off).map fun x => x.left) ls) :=
  den_typedSelL_of_sameData hτ pv st hpos hlo hdual hsd D₀ untyped hcount hκ hκ' hty
    (selDataM_mergedOracle_compact_or hτ pv ψ hmate hdual rail S cv origins off ls hmv hrun)

/-- **Off the keys the merged value is empty**: no compact value and no piece. -/
theorem mergedOracle_off (P : DecoProgram) {G : Type} [Group G] (dv : ℕ → G) (rail : Letter → Bool)
    (cv : List (ℕ × DecoSel R₀ ℕ)) (n : ℕ) (origins : ℕ → List (KeyPiece R₀)) (off : ℕ) (hcv : cv.lookup off = none)
    (ho : origins off = []) :
    mergedOracle P dv rail (cv.map fun t => (t.1, t.2.shiftRefs n)) origins off = .lit [] := by
  simp only [mergedOracle, lookup_map_snd, hcv, ho, Option.map_none, Option.getD_none, mergeKey, List.any_nil,
    Bool.false_eq_true, ↓reduceIte]
  rfl

end Moved

/-! ## The read caps on a word with a rail -/

section CapPair

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} {G : Type} [Group G] (P : DecoProgram) (dv : ℕ → G)

/-- **A whole port carries a letter off the rails in one orientation exactly when it does in the other**, the rails
being closed under the duals. -/
theorem offIn_whole_not (rail : Letter → Bool) (hrail : ∀ a, rail (dualLetter a) = rail a) (w : ℕ) (b : Bool) :
    offIn P rail w (!b) 0 (P.len w) = offIn P rail w b 0 (P.len w) := by
  have key : ∀ b', offIn P rail w b' 0 (P.len w) = (P.word w).any fun t => !rail t.1 := by
    intro b'
    have hl : (decoWordAt P w b').length = P.len w := length_decoWordAt P w b'
    simp only [offIn, List.drop_zero, Nat.sub_zero]
    rw [← hl, List.take_length]
    cases b'
    · simp only [decoWordAt, Bool.false_eq_true, ↓reduceIte, List.any_map, List.any_reverse]
      congr 1
      funext t
      simp only [Function.comp_apply, DecoLetter.dual]
      exact congrArg (fun x => !x) (hrail t.1)
    · rfl
  rw [key, key]

/-- **A whole port of rails, with its rails put back, is one reference under the unit**, the empty word at a node
without letters. -/
theorem pieceTerm_wholeRail (rail : Letter → Bool) (τ : DecoSel R₀ ℕ) (w : ℕ) (b : Bool) (p : Option ℕ)
    (hoff : offIn P rail w b 0 (P.len w) = false) :
    pieceTerm P dv rail τ (.inr (w, b, 0, P.len w, p)) =
      if P.len w = 0 then catTerms [] else catTerms [.ref w 1 b] := by
  have hall : ∀ t ∈ ((decoWordAt P w b).drop 0).take (P.len w - 0), rail t.1 = true := by
    intro t ht
    rw [offIn, List.any_eq_false] at hoff
    simpa using hoff t ht
  have hlen : (((decoWordAt P w b).drop 0).take (P.len w - 0)).length = P.len w := by
    rw [List.drop_zero, Nat.sub_zero, List.length_take, length_decoWordAt, Nat.min_self]
  simp only [pieceTerm]
  rw [railBlocks_of_pure rail _ 0 (P.len w) hall]
  by_cases h0 : P.len w = 0
  · have he : ((decoWordAt P w b).drop 0).take (P.len w - 0) = [] := List.eq_nil_of_length_eq_zero (hlen.trans h0)
    rw [ite_eq_left he, ite_eq_left h0]
    rfl
  · have he : ((decoWordAt P w b).drop 0).take (P.len w - 0) ≠ [] := fun h => h0 (by rw [← hlen, h, List.length_nil])
    simp only [he, h0, ↓reduceIte, List.map_cons, List.map_nil, blockTerm, hlen, Nat.zero_add, refSliceM_whole]

end CapPair

/-! ## Cap lists typed from a lift -/

section Caps

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} [RT.PrincipalReaders] {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a) (Q : DecoProgram)

/-- **The letters of a segment** `(j, b, g)`: the letters of its port word, the decorated word of `j` read in the
orientation `!b`. -/
def portSegLetters (k : ℕ × Bool × RT.Perms) : List (Fin R₀.letters) :=
  ((decoWordAt Q k.1 (!k.2.1)).map Prod.fst).map lo

/-- **The typed segment of a segment read from a lift**: the typed copy of its port at the lift (at `1` without
letters), with its orientation and its member. -/
def typedPortSeg (k : ℕ × Bool × RT.Perms) (l : H) : ℕ × Bool × RT.Perms :=
  ((typedDecoPort T lo Q (k.1, !k.2.1) (refLiftZ Q k.1 (!k.2.1) l)).1, k.2.1, k.2.2)

/-- **The typed segments of a list of segments read from a lift**, each from the lift after the letters of the
segments before it. -/
def typedPortSegs : List (ℕ × Bool × RT.Perms) → H → List (ℕ × Bool × RT.Perms)
  | [], _ => []
  | k :: ks, l => typedPortSeg T lo Q k l :: typedPortSegs ks (wordPerm T.σ (portSegLetters lo Q k) * l)

/-- **Terms typed from a lift one after the other**, each from the lift after the letters of the terms before it. -/
def typedSelsZ : List (DecoSel R₀ RT.Perms) → H → List (DecoSel RT RT.Perms)
  | [], _ => []
  | x :: xs, l => typedSelZ T lo hreaders Q x l :: typedSelsZ xs (wordPerm T.σ (decoSelLetters lo Q x) * l)

/-- A concatenation of terms typed from a lift is the concatenation of the terms typed one after the other. -/
theorem typedSelZ_catAll : ∀ (xs : List (DecoSel R₀ RT.Perms)) (l : H),
    typedSelZ T lo hreaders Q (DecoSel.catAll xs) l = DecoSel.catAll (typedSelsZ T lo hreaders Q xs l)
  | [], _ => rfl
  | x :: xs, l => by
      simp only [DecoSel.catAll, typedSelZ, typedSelsZ, typedSelZ_catAll xs]

/-- The typed selections of a concatenation are those of the parts, the second at the advanced lift. -/
theorem typedSelsZ_append : ∀ (xs ys : List (DecoSel R₀ RT.Perms)) (l : H),
    typedSelsZ T lo hreaders Q (xs ++ ys) l = typedSelsZ T lo hreaders Q xs l ++
      typedSelsZ T lo hreaders Q ys (wordPerm T.σ ((xs.map (decoSelLetters lo Q)).flatten) * l)
  | [], ys, l => by simp [typedSelsZ]
  | x :: xs, ys, l => by
      simp only [List.cons_append, typedSelsZ, typedSelsZ_append xs ys, List.map_cons, List.flatten_cons,
        wordPerm_append, mul_assoc]

omit [Fintype H] in
/-- **The permutation of a port in one orientation is the inverse of that in the other.** -/
theorem wordPerm_decoWordAt_not (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹) (j : ℕ) (b : Bool) :
    wordPerm T.σ (((decoWordAt Q j b).map Prod.fst).map lo) =
      (wordPerm T.σ (((decoWordAt Q j (!b)).map Prod.fst).map lo))⁻¹ := by
  have h := wordPerm_decoWordAt_false Q (T := T) (lo := lo) hmate j
  cases b
  · simpa [decoWordAt] using h
  · simp only [Bool.not_true]
    rw [h, inv_inv]
    rfl

/-- **The genuine dual of a segment read from the lift at the end of the segment reaches the typed node of the
segment**: the two references of a segment of a cap list, typed from one run, land on one typed node. -/
theorem typedPortSeg_dual (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹) (k : ℕ × Bool × RT.Perms) (l : H) :
    (typedDecoPort T lo Q (k.1, k.2.1) (refLiftZ Q k.1 k.2.1 (wordPerm T.σ (portSegLetters lo Q k) * l))).1 =
      (typedPortSeg T lo Q k l).1 := by
  obtain ⟨j, b, g⟩ := k
  have hW := wordPerm_decoWordAt_not T lo Q hmate j b
  simp only [typedPortSeg, typedDecoPort, refLiftZ, portSegLetters, length_decoWordAt]
  by_cases he : Q.len j = 0
  · have hw : Q.word j = [] := List.eq_nil_of_length_eq_zero he
    cases b <;> simp [he, hw]
  · cases b
    · simp only [he, ↓reduceIte, Bool.not_false, Bool.false_eq_true, decoWordAt]
      rw [inv_mul_cancel_left]
    · simp only [he, ↓reduceIte, Bool.not_true, Bool.false_eq_true] at hW ⊢
      simp only [decoWordAt, Bool.false_eq_true, ↓reduceIte] at hW ⊢
      rw [hW, inv_inv]

/-- **The segments of a cap list typed from a lift**: the references to the segments, typed from the left lift of the
segments, are the references to the typed segments. -/
theorem typedSelsZ_segs : ∀ (ks : List (ℕ × Bool × RT.Perms)) (l : H),
    typedSelsZ T lo hreaders Q (ks.map fun k => DecoSel.ref k.1 k.2.2 (!k.2.1)) l =
      (typedPortSegs T lo Q ks l).map fun k => DecoSel.ref k.1 k.2.2 (!k.2.1)
  | [], _ => rfl
  | k :: ks, l => by
      simp only [List.map_cons, typedSelsZ, typedPortSegs]
      rw [typedSelsZ_segs ks]
      rfl

omit [Fintype H] in
/-- The permutation of the genuine duals of the segments, in the reverse order, is the inverse of that of the
segments. -/
theorem wordPerm_duals (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹) :
    ∀ ks : List (ℕ × Bool × RT.Perms),
      wordPerm T.σ ((ks.reverse.map fun k => ((decoWordAt Q k.1 k.2.1).map Prod.fst).map lo).flatten) =
        (wordPerm T.σ ((ks.map (portSegLetters lo Q)).flatten))⁻¹
  | [] => by simp
  | k :: ks => by
      have hk := wordPerm_decoWordAt_not T lo Q hmate k.1 k.2.1
      rw [List.reverse_cons, List.map_append, List.flatten_append, wordPerm_append, wordPerm_duals hmate ks]
      simp only [List.map_singleton, List.flatten_singleton, List.map_cons, List.flatten_cons, wordPerm_append,
        mul_inv_rev]
      rw [hk]
      simp only [List.map_nil, List.flatten_nil, wordPerm_nil, one_mul]
      rfl

/-- **The genuine duals of the segments of a cap list typed from a lift**: read from the right lift `ρ` in the reverse
order, they reach the typed segments read from the left lift of the segments. -/
theorem typedSelsZ_duals (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹) :
    ∀ (ks : List (ℕ × Bool × RT.Perms)) (ρ : H),
      typedSelsZ T lo hreaders Q (ks.reverse.map fun k => DecoSel.ref k.1 k.2.2 k.2.1) ρ =
        (typedPortSegs T lo Q ks (leftLift T.σ ((ks.map (portSegLetters lo Q)).flatten) ρ)).reverse.map
          fun k => DecoSel.ref k.1 k.2.2 k.2.1
  | [], _ => rfl
  | k :: ks, ρ => by
      rw [List.reverse_cons, List.map_append, typedSelsZ_append, typedSelsZ_duals hmate ks ρ]
      have hlift : leftLift T.σ ((ks.map (portSegLetters lo Q)).flatten) ρ =
          wordPerm T.σ (portSegLetters lo Q k) *
            leftLift T.σ ((portSegLetters lo Q k :: ks.map (portSegLetters lo Q)).flatten) ρ := by
        simp only [leftLift, List.flatten_cons, wordPerm_append, mul_inv_rev, mul_assoc, mul_inv_cancel_left]
      have hdu : (List.map (decoSelLetters lo Q) (ks.reverse.map fun k => DecoSel.ref k.1 k.2.2 k.2.1)).flatten =
          (ks.reverse.map fun k => ((decoWordAt Q k.1 k.2.1).map Prod.fst).map lo).flatten := by
        rw [List.map_map]
        rfl
      simp only [typedPortSegs, List.reverse_cons, List.map_append, List.map_cons, List.map_nil]
      rw [← hlift]
      congr 1
      simp only [List.map_cons, List.map_nil, typedSelsZ, List.cons.injEq, and_true]
      show DecoSel.ref (typedDecoPort T lo Q (k.1, k.2.1) (refLiftZ Q k.1 k.2.1 _)).1 k.2.2 k.2.1 = _
      rw [hdu, wordPerm_duals T lo Q hmate ks]
      congr 1
      rw [← typedPortSeg_dual T lo Q hmate k]
      rw [show (wordPerm T.σ (List.map (portSegLetters lo Q) ks).flatten)⁻¹ * ρ = _ from hlift]

/-- **A cap list typed from a lift is the cap list of its typed segments** (Lemma 14.34 at the typed
datum, Lemma 14.24): read from the right lift `ρ`, the genuine dual of every segment is read at the
lift at the end of the
segment
and the segment at its left lift, so both reach one typed node; the typed segments are read from the left lift of all
the segments. -/
theorem typedSelZ_capSegs (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (ks : List (ℕ × Bool × RT.Perms)) (ρ : H) :
    typedSelZ T lo hreaders Q (capSegs ks) ρ =
      capSegs (typedPortSegs T lo Q ks (leftLift T.σ ((ks.map (portSegLetters lo Q)).flatten) ρ)) := by
  unfold capSegs
  rw [typedSelZ_catAll, typedSelsZ_append, typedSelsZ_duals T lo hreaders Q hmate, typedSelsZ_segs]
  have hdu : (List.map (decoSelLetters lo Q) (ks.reverse.map fun k => DecoSel.ref k.1 k.2.2 k.2.1)).flatten =
      (ks.reverse.map fun k => ((decoWordAt Q k.1 k.2.1).map Prod.fst).map lo).flatten := by
    rw [List.map_map]
    rfl
  rw [hdu, wordPerm_duals T lo Q hmate ks]
  rfl

omit [Fintype H] in
/-- The letters of the segments of a list are the letters of its word. -/
theorem flatten_portSegLetters (ks : List (ℕ × Bool × RT.Perms)) :
    (ks.map (portSegLetters lo Q)).flatten = (segWord Q ks).map lo := by
  simp only [segWord, List.map_flatten, List.map_map]
  congr 1
  refine List.map_congr_left fun k _ => ?_
  simp only [Function.comp_apply, portSegLetters, pw_erase]

/-- **The typed segments spell the typed word of the segments** at their left lift (Lemma 13.25). -/
theorem segWord_typedPortSegs (tl : Letter → H → Letter) (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l)) :
    ∀ (ks : List (ℕ × Bool × RT.Perms)) (l : H),
      segWord (typedDecoProgram T lo tl Q) (typedPortSegs T lo Q ks l) = typedWordAt T lo tl (segWord Q ks) l
  | [], _ => rfl
  | k :: ks, l => by
      have hk : pw (eraseDecorated (typedDecoProgram T lo tl Q)) (typedPortSeg T lo Q k l).1
          (typedPortSeg T lo Q k l).2.1 =
          typedWordAt T lo tl (pw (eraseDecorated Q) k.1 k.2.1) l := by
        show pw _ (typedDecoPort T lo Q (k.1, !k.2.1) (refLiftZ Q k.1 (!k.2.1) l)).1 k.2.1 = _
        rw [pw_typedDecoProgram hmate hdual Q k.1 k.2.1]
        unfold refLiftZ
        split_ifs with he
        · have h0 : pw (eraseDecorated Q) k.1 k.2.1 = [] := by
            apply List.eq_nil_of_length_eq_zero
            rw [length_pw_erase]
            rwa [length_decoWordAt] at he
          rw [h0]
          rfl
        · rfl
      have hletters : (pw (eraseDecorated Q) k.1 k.2.1).map lo = portSegLetters lo Q k := by
        simp only [portSegLetters, pw_erase]
      simp only [segWord, typedPortSegs, List.map_cons, List.flatten_cons] at hk ⊢
      rw [hk, typedWordAt_append, hletters]
      congr 1
      exact segWord_typedPortSegs tl hmate hdual ks _

end Caps

/-! ## The read caps of the route -/

section CapLists

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L}

/-- The word of a list of segments does not read their members. -/
theorem segWord_map_members {G G' : Type} (P : DecoProgram) (f : G → G') (ks : List (ℕ × Bool × G)) :
    segWord P (ks.map fun k => (k.1, k.2.1, f k.2.2)) = segWord P ks := by
  simp only [segWord, List.map_map]
  rfl

/-- The word of a list of segments of the standalone nodes placed after a program is their word. -/
theorem segWord_compactProg {G : Type} (S : SharedPositions R₀) (P : DecoProgram) (ks : List (ℕ × Bool × G)) :
    segWord (compactProg S P) (ks.map fun k => (k.1 + P.length, k.2)) = segWord S.extra ks := by
  simp only [segWord, List.map_map]
  congr 1
  refine List.map_congr_left fun k _ => ?_
  simp only [Function.comp_apply, pw_erase, compactProg, decoWordAt_append_shiftRefs]

/-- **A whole port carries a rail in one orientation exactly when it does in the other**, the rails being closed under
the duals. -/
theorem railIn_whole_not (P : DecoProgram) (rail : Letter → Bool) (hrail : ∀ a, rail (dualLetter a) = rail a)
    (w : ℕ) (b : Bool) : railIn P rail w (!b) 0 (P.len w) = railIn P rail w b 0 (P.len w) := by
  have key : ∀ b', railIn P rail w b' 0 (P.len w) = (P.word w).any fun t => rail t.1 := by
    intro b'
    have hl : (decoWordAt P w b').length = P.len w := length_decoWordAt P w b'
    simp only [railIn, List.drop_zero, Nat.sub_zero]
    rw [← hl, List.take_length]
    cases b'
    · simp only [decoWordAt, Bool.false_eq_true, ↓reduceIte, List.any_map, List.any_reverse]
      congr 1
      funext t
      simp only [Function.comp_apply, DecoLetter.dual]
      exact hrail t.1
    · rfl
  rw [key, key]

end CapLists

/-! ## The inputs of the transports carry no rail -/

section Inputs

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L}

end Inputs

/-! ## Cup lists typed from a lift, and the letters of cup and cap lists -/

section CupLists

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} [RT.PrincipalReaders] {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a) (Q : DecoProgram)

/-- **The genuine duals of the segments of a cup list typed after the segments**: read from the lift after all the
segments, in the reverse order, they reach the typed segments read from the left lift `l`. -/
theorem typedSelsZ_dualsAfter (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹) :
    ∀ (ks : List (ℕ × Bool × RT.Perms)) (l : H),
      typedSelsZ T lo hreaders Q (ks.reverse.map fun k => DecoSel.ref k.1 k.2.2 k.2.1)
          (wordPerm T.σ ((ks.map (portSegLetters lo Q)).flatten) * l) =
        (typedPortSegs T lo Q ks l).reverse.map fun k => DecoSel.ref k.1 k.2.2 k.2.1
  | [], _ => rfl
  | k :: ks, l => by
      have e₁ : wordPerm T.σ (((k :: ks).map (portSegLetters lo Q)).flatten) * l =
          wordPerm T.σ ((ks.map (portSegLetters lo Q)).flatten) * (wordPerm T.σ (portSegLetters lo Q k) * l) := by
        simp only [List.map_cons, List.flatten_cons, wordPerm_append, mul_assoc]
      have hdu : (List.map (decoSelLetters lo Q) (ks.reverse.map fun k => DecoSel.ref k.1 k.2.2 k.2.1)).flatten =
          (ks.reverse.map fun k => ((decoWordAt Q k.1 k.2.1).map Prod.fst).map lo).flatten := by
        rw [List.map_map]
        rfl
      rw [List.reverse_cons, List.map_append, typedSelsZ_append, e₁, typedSelsZ_dualsAfter hmate ks, hdu,
        wordPerm_duals T lo Q hmate ks, ← mul_assoc, inv_mul_cancel, one_mul]
      simp only [typedPortSegs, List.reverse_cons, List.map_append, List.map_cons, List.map_nil, typedSelsZ]
      congr 2
      show DecoSel.ref (typedDecoPort T lo Q (k.1, k.2.1) (refLiftZ Q k.1 k.2.1 _)).1 k.2.2 k.2.1 = _
      rw [typedPortSeg_dual T lo Q hmate k l]
      rfl

/-- **A cup list typed from a lift is the cup list of its typed segments** (Lemma 14.34 at the typed
datum, Lemma 14.24): read from the left lift `ρ` of the output, every segment is read at its own
left lift, and its genuine dual,
read after all the segments in the reverse order, at the lift at the end of the segment, so both reach one typed
node. -/
theorem typedSelZ_cupSegs (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (ks : List (ℕ × Bool × RT.Perms)) (ρ : H) :
    typedSelZ T lo hreaders Q (cupSegs ks) ρ = cupSegs (typedPortSegs T lo Q ks ρ) := by
  unfold cupSegs
  have hs : (List.map (decoSelLetters lo Q) (ks.map fun k => DecoSel.ref k.1 k.2.2 (!k.2.1))).flatten =
      (ks.map (portSegLetters lo Q)).flatten := by
    rw [List.map_map]
    rfl
  rw [typedSelZ_catAll, typedSelsZ_append, typedSelsZ_segs, hs, typedSelsZ_dualsAfter T lo hreaders Q hmate]

end CupLists

section Letters

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- The genuine dual of a concatenation of words is the concatenation of their duals in the reverse order. -/
theorem dualWord_flatten : ∀ ws : List Word, WordNode.dualWord ws.flatten = (ws.reverse.map WordNode.dualWord).flatten
  | [] => rfl
  | w :: ws => by
      rw [List.flatten_cons, WordNode.dualWord_append, dualWord_flatten ws, List.reverse_cons, List.map_append,
        List.flatten_append]
      simp

/-- The letters of a concatenation of terms are the letters of the terms in order. -/
theorem letters_den_catAll (P : DecoProgram) (D : DecoReading R) (xs : List (DecoSel R R.Perms)) :
    SelWord.letters (DecoSel.den P D (DecoSel.catAll xs)) =
      (xs.map fun x => SelWord.letters (DecoSel.den P D x)).flatten := by
  rw [DecoSel.den_catAll]
  simp only [SelWord.letters, List.map_flatten, List.map_map]
  rfl

/-- **The letters of a cap list are the genuine dual of the word of its segments followed by that word.** -/
theorem letters_den_capSegs (P : DecoProgram) (D : DecoReading R) (ks : List (ℕ × Bool × R.Perms)) :
    SelWord.letters (DecoSel.den P D (capSegs ks)) =
      (WordNode.dualWord (segWord P ks) ++ segWord P ks).map D.lo := by
  have hdu : ∀ k : ℕ × Bool × R.Perms, SelWord.letters (DecoSel.den P D (DecoSel.ref k.1 k.2.2 k.2.1)) =
      (WordNode.dualWord (pw (eraseDecorated P) k.1 k.2.1)).map D.lo := by
    intro k
    rw [den_ref_letters, portWordAt_flip]
  have hsg : ∀ k : ℕ × Bool × R.Perms, SelWord.letters (DecoSel.den P D (DecoSel.ref k.1 k.2.2 (!k.2.1))) =
      (pw (eraseDecorated P) k.1 k.2.1).map D.lo := by
    intro k
    rw [den_ref_letters, Bool.not_not]
  unfold capSegs
  rw [letters_den_catAll, List.map_append, List.flatten_append, List.map_map, List.map_map]
  simp only [Function.comp_def, hdu, hsg]
  rw [segWord, dualWord_flatten]
  simp only [List.map_append, List.map_flatten, List.map_reverse, List.map_map, Function.comp_def]

/-- **The letters of a cup list are the word of its segments followed by its genuine dual.** -/
theorem letters_den_cupSegs (P : DecoProgram) (D : DecoReading R) (ks : List (ℕ × Bool × R.Perms)) :
    SelWord.letters (DecoSel.den P D (cupSegs ks)) =
      (segWord P ks ++ WordNode.dualWord (segWord P ks)).map D.lo := by
  have hdu : ∀ k : ℕ × Bool × R.Perms, SelWord.letters (DecoSel.den P D (DecoSel.ref k.1 k.2.2 k.2.1)) =
      (WordNode.dualWord (pw (eraseDecorated P) k.1 k.2.1)).map D.lo := by
    intro k
    rw [den_ref_letters, portWordAt_flip]
  have hsg : ∀ k : ℕ × Bool × R.Perms, SelWord.letters (DecoSel.den P D (DecoSel.ref k.1 k.2.2 (!k.2.1))) =
      (pw (eraseDecorated P) k.1 k.2.1).map D.lo := by
    intro k
    rw [den_ref_letters, Bool.not_not]
  unfold cupSegs
  rw [letters_den_catAll, List.map_append, List.flatten_append, List.map_map, List.map_map]
  simp only [Function.comp_def, hdu, hsg]
  rw [segWord, dualWord_flatten]
  simp only [List.map_append, List.map_flatten, List.map_reverse, List.map_map, Function.comp_def]

end Letters

section Combined

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} [RT.PrincipalReaders] {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}

/-- **The shapes of the oracle values at a word node of the route**: at a read cup, and at a read cap accepted by
`capOK`, the value is a cup or cap list spelling the port word, the lifts of the turn coordinates running from the
left lift of the output along its letters; at a transport the input value is a reference whose port word is the typed
source word at its left lift. -/
def ShapeAt (X : CompressedExpansion R₀.signature) (tl : Letter → H → Letter) (P : DecoProgram)
    (wp : CExpr R₀.signature → List ℕ) (trLabel : ℕ) (capOK : ℕ × Bool → Prop) (Ob : ℕ → DecoSel R₀ RT.Perms)
    (Ir : ℕ → DecoSel RT RT.Perms) (ρ : H) (J : CExpr R₀.signature) (off : ℕ) : Prop :=
  (∀ q, J = .cup q → ∃ ks, Ob off = cupSegs ks ∧ segWord P ks = portWordAt (eraseDecorated P) q) ∧
  (∀ q, J = .cap q → capOK q → ∃ ks, Ob off = capSegs ks ∧ segWord P ks = portWordAt (eraseDecorated P) q) ∧
  (∀ q, J = .cup q ∨ (J = .cap q ∧ capOK q) →
    (nodeSlotLifts T X (eraseDecorated P) wp ρ J).take (decoSelLetters X.letterOf P (Ob off)).length =
      runLifts (leftLift T.σ (outLettersC X (eraseDecorated P) J) ρ)
        ((decoSelLetters X.letterOf P (Ob off)).map T.σ)) ∧
  (∀ l s t, J = .table l s t → l = trLabel → ∃ i g fb, Ir off = .ref i g fb ∧
    pw (eraseDecorated (typedDecoProgram T X.letterOf tl P)) i (!fb) =
      typedWordAt T X.letterOf tl (portWordAt (eraseDecorated P) s)
        (leftLift T.σ ((portWordAt (eraseDecorated P) s).map X.letterOf) ρ))

/-- **The oracle values of the route have the letters of their typed reader layers and the shapes of the oracle
values at the typed datum at every word node** (Lemmas 14.34 and 14.37; `TurnLettersT`, `OracleShapeT`, no
strips): the oracle
read at the lifts of the turn coordinates of the expression, its values with the shapes of `ShapeAt` at every word
node. -/
theorem wordNodesFit_turnLettersT_oracleShapeT (tl : Letter → H → Letter) (X : CompressedExpansion R₀.signature)
    (hmate : ∀ x, T.σ (X.letterOf (dualLetter x)) = (T.σ (X.letterOf x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (X.letterOf x) * l) = dualLetter (tl x l)) (trLabel : ℕ)
    (capOK : ℕ × Bool → Prop) (Ir : ℕ → DecoSel RT RT.Perms) (P : DecoProgram) (D : DecoReading RT)
    (wp : CExpr R₀.signature → List ℕ) (Ob : ℕ → DecoSel R₀ RT.Perms) (c : CExpr R₀.signature)
    (hshape : WordNodesFit T X (eraseDecorated P) (ShapeAt (T := T) X tl P wp trLabel capOK Ob Ir) 1 c 0) :
    WordNodesFit T X (eraseDecorated P) (fun ρ J off => (∀ q, J = .cap q → capOK q) →
      TurnLettersT T X.letterOf tl (eraseDecorated P) D.lo (typedDecoProgram T X.letterOf tl P) D J ρ
          (tdOracleL T X.letterOf hreaders P Ob
            (slotLiftsC T X (eraseDecorated P) wp (EvenProg.outPC T X (eraseDecorated P)) 1 c) off) ∧
        OracleShapeT T X.letterOf tl (eraseDecorated P) (typedDecoProgram T X.letterOf tl P) trLabel (fun _ => false)
          Ir J ρ off (tdOracleL T X.letterOf hreaders P Ob
            (slotLiftsC T X (eraseDecorated P) wp (EvenProg.outPC T X (eraseDecorated P)) 1 c) off)) 1 c 0 := by
  have hnode := wordNodesFit_nodeSlotLifts X (eraseDecorated P) wp (T := T)
    (slotLiftsC T X (eraseDecorated P) wp (EvenProg.outPC T X (eraseDecorated P)) 1 c) (nWord c) c 1 0
    (fun k _ => by rw [Nat.zero_add]) (by omega)
  have hcupP : ∀ (u : Word) (ρ : H), leftLift T.σ ((u ++ WordNode.dualWord u).map X.letterOf) ρ = ρ := by
    intro u ρ
    rw [leftLift, List.map_append, wordPerm_append, wordPerm_dualWord hmate, inv_mul_cancel, inv_one, one_mul]
  refine WordNodesFit.mono (fun ρ J off h hok => ?_) 1 c 0 (WordNodesFit.and 1 c 0 hshape hnode)
  obtain ⟨⟨hcup, hcap, hlifts, htr⟩, hget, -⟩ := h
  simp only [tdOracleL]
  rw [hget]
  cases J with
  | cup q =>
      obtain ⟨ks, hOb, hseg⟩ := hcup q rfl
      have hl := hlifts q (Or.inl rfl)
      rw [hOb] at hl ⊢
      simp only [outLettersC, hcupP] at hl
      rw [typedSelL_eq_typedSelZ T X.letterOf hreaders P _ _ ρ hl, typedSelZ_cupSegs T X.letterOf hreaders P hmate]
      have hw := segWord_typedPortSegs T X.letterOf P tl hmate hdual ks ρ
      rw [hseg] at hw
      refine ⟨?_, by dsimp only [OracleShapeT]; exact ⟨_, rfl, hw⟩⟩
      show SelWord.letters (DecoSel.den _ D _) = _
      rw [letters_den_cupSegs, hw]
  | cap q =>
      have hq : capOK q := hok q rfl
      obtain ⟨ks, hOb, hseg⟩ := hcap q rfl hq
      have hl := hlifts q (Or.inr ⟨rfl, hq⟩)
      rw [hOb] at hl ⊢
      simp only [outLettersC, leftLift_nil] at hl
      rw [typedSelL_eq_typedSelZ T X.letterOf hreaders P _ _ ρ hl, typedSelZ_capSegs T X.letterOf hreaders P hmate]
      have hw := segWord_typedPortSegs T X.letterOf P tl hmate hdual ks
        (leftLift T.σ ((ks.map (portSegLetters X.letterOf P)).flatten) ρ)
      rw [flatten_portSegLetters, hseg] at hw
      refine ⟨?_, ?_⟩
      · show SelWord.letters (DecoSel.den _ D _) = _
        rw [letters_den_capSegs, flatten_portSegLetters, hseg, hw]
      · dsimp only [OracleShapeT]
        refine ⟨_, rfl, ?_⟩
        rw [flatten_portSegLetters, hseg]
        exact hw
  | table l s t => exact ⟨trivial, by dsimp only [OracleShapeT]; exact ⟨rfl, htr l s t rfl⟩⟩
  | identity q => exact ⟨trivial, trivial⟩
  | occ k => exact ⟨trivial, trivial⟩
  | read a => exact ⟨trivial, trivial⟩
  | select ls => exact ⟨trivial, trivial⟩
  | comp f g => exact ⟨trivial, trivial⟩
  | tensor f g => exact ⟨trivial, trivial⟩

end Combined

/-! ## The shapes of the merged values of the route -/

section Producers

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} [RT.PrincipalReaders] {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}

variable (T) in
omit [Fintype H] in
/-- **The input lifts read every word node at the left lift of its input**: at the positions of the word nodes of an
expression in a list of lifts, and below a bound on the offsets. -/
theorem wordNodesFit_inLifts (X : CompressedExpansion R₀.signature) (ws : WordProgram) (lifts : List (List H))
    (N : ℕ) : ∀ (c : CExpr R₀.signature) (ρ : H) (off : ℕ),
    (∀ k < nWord c, lifts.getD (off + k) [] =
      (inLiftsC (EvenProg.inPC T X ws) (EvenProg.outPC T X ws) ρ c).getD k []) → off + nWord c ≤ N →
      WordNodesFit T X ws (fun ρ J o => lifts.getD o [] = [permLift (EvenProg.inPC T X ws J) ρ] ∧ o < N) ρ c off
  | .table _ _ _, ρ, off, hl, hN => ⟨by simpa [inLiftsC] using hl 0 (by simp [nWord]), by simp [nWord] at hN; omega⟩
  | .identity _, ρ, off, hl, hN => ⟨by simpa [inLiftsC] using hl 0 (by simp [nWord]), by simp [nWord] at hN; omega⟩
  | .cup _, ρ, off, hl, hN => ⟨by simpa [inLiftsC] using hl 0 (by simp [nWord]), by simp [nWord] at hN; omega⟩
  | .cap _, ρ, off, hl, hN => ⟨by simpa [inLiftsC] using hl 0 (by simp [nWord]), by simp [nWord] at hN; omega⟩
  | .occ _, _, _, _, _ => trivial
  | .read _, _, _, _, _ => trivial
  | .select _, _, _, _, _ => trivial
  | .comp f g, ρ, off, hl, hN => by
      have hN' : off + (nWord f + nWord g) ≤ N := hN
      refine ⟨wordNodesFit_inLifts X ws lifts N f ρ off (fun k hk => ?_) (by omega),
        wordNodesFit_inLifts X ws lifts N g ρ (off + nWord f) (fun k hk => ?_) (by omega)⟩
      · rw [hl k (by simp only [nWord]; omega), inLiftsC,
          List.getD_append _ _ _ _ (by rw [length_inLiftsC]; exact hk)]
      · rw [Nat.add_assoc, hl (nWord f + k) (by simp only [nWord]; omega), inLiftsC,
          List.getD_append_right _ _ _ _ (by rw [length_inLiftsC]; omega), length_inLiftsC,
          Nat.add_sub_cancel_left]
  | .tensor f g, ρ, off, hl, hN => by
      have hN' : off + (nWord f + nWord g) ≤ N := hN
      refine ⟨wordNodesFit_inLifts X ws lifts N f _ off (fun k hk => ?_) (by omega),
        wordNodesFit_inLifts X ws lifts N g ρ (off + nWord f) (fun k hk => ?_) (by omega)⟩
      · rw [hl k (by simp only [nWord]; omega), inLiftsC,
          List.getD_append _ _ _ _ (by rw [length_inLiftsC]; exact hk)]
      · rw [Nat.add_assoc, hl (nWord f + k) (by simp only [nWord]; omega), inLiftsC,
          List.getD_append_right _ _ _ _ (by rw [length_inLiftsC]; omega), length_inLiftsC,
          Nat.add_sub_cancel_left]

/-- **At an input key without a rail the merged input of a transport is its compact input reference** (Lemma 14.37): the
reference into the standalone nodes of the compact program read off the shared inputs. -/
theorem mergedOracle_input_ref {G : Type} [Group G] (pv : ℕ → G) (f : G → RT.Perms) (S : SharedPositions R₀)
    (P₀ : DecoProgram) (rail : Letter → Bool) (origI : ℕ → List (KeyPiece R₀)) (off : ℕ)
    (hfree : (origI off).any (pieceHasRail (compactProg S P₀) rail) = false) {j g : ℕ} {b : Bool}
    (hlk : S.inputs.lookup off = some (.ref j g b)) :
    (mergedOracle (compactProg S P₀) pv rail (compactInputs S P₀.length) origI off).map f =
      .ref (j + P₀.length) (f (pv g)) b := by
  unfold mergedOracle mergeKey
  rw [hfree]
  simp only [Bool.false_eq_true, ↓reduceIte, compactInputs, lookup_map_snd, hlk, Option.map_some, Option.getD_some]
  rfl

/-- **The typed input value of a transport is a reference to its typed source word** (Lemma 14.37 at the typed datum;
the transport clause of `OracleShapeT`): at an input key without a rail the merged value is the compact input value,
a reference into the standalone nodes reading the source port word of the transport; typed at one lift `l`, it is the
reference to the typed port, whose port word is the typed source word at `l`. -/
theorem typedSelL_input_shape (tl : Letter → H → Letter) (X : CompressedExpansion R₀.signature)
    (hmate : ∀ x, T.σ (X.letterOf (dualLetter x)) = (T.σ (X.letterOf x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (X.letterOf x) * l) = dualLetter (tl x l)) {G : Type} [Group G]
    (pv : ℕ → G) (f : G → RT.Perms) (S : SharedPositions R₀) (P₀ : DecoProgram) (rail : Letter → Bool)
    (origI : ℕ → List (KeyPiece R₀)) (off : ℕ) (s : ℕ × Bool) (l : H)
    (hfree : (origI off).any (pieceHasRail (compactProg S P₀) rail) = false)
    (hin : ∃ j g b, S.inputs.lookup off = some (.ref j g b) ∧
      pw (eraseDecorated S.extra) j (!b) = portWordAt (eraseDecorated (compactProg S P₀)) s) :
    ∃ i g fb, typedSelL T X.letterOf hreaders (compactProg S P₀)
        ((mergedOracle (compactProg S P₀) pv rail (compactInputs S P₀.length) origI off).map f) [l] = .ref i g fb ∧
      pw (eraseDecorated (typedDecoProgram T X.letterOf tl (compactProg S P₀))) i (!fb) =
        typedWordAt T X.letterOf tl (portWordAt (eraseDecorated (compactProg S P₀)) s) l := by
  obtain ⟨j, g, b, hlk, hpw⟩ := hin
  have hval := mergedOracle_input_ref pv f S P₀ rail origI off hfree hlk
  have hw : pw (eraseDecorated (compactProg S P₀)) (j + P₀.length) (!b) =
      portWordAt (eraseDecorated (compactProg S P₀)) s := by
    rw [← hpw, pw_erase, pw_erase]
    simp only [compactProg, decoWordAt_append_shiftRefs]
  rw [hval]
  refine ⟨_, _, _, rfl, ?_⟩
  have e := pw_typedDecoProgram (T := T) (lo := X.letterOf) (tl := tl) hmate hdual (compactProg S P₀) (j + P₀.length)
    (!b) (refLiftL (compactProg S P₀) (j + P₀.length) b [l])
  rw [Bool.not_not] at e
  show pw _ (typedDecoPort T X.letterOf (compactProg S P₀) (j + P₀.length, b)
    (refLiftL (compactProg S P₀) (j + P₀.length) b [l])).1 (!b) = _
  rw [e, hw]
  unfold refLiftL
  split_ifs with he
  · have h0 : portWordAt (eraseDecorated (compactProg S P₀)) s = [] := by
      rw [← hw]
      apply List.eq_nil_of_length_eq_zero
      rw [length_pw_erase]
      rwa [length_decoWordAt] at he
    rw [h0]
    rfl
  · rfl

end Producers

/-! ## The values split at the read cups and read caps along the address map -/

section SplitAlong

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} {P P' : DecoProgram} {M : Type}

/-- Pointwise related lists with related images have equal images. -/
theorem forall₂_map_eq_map {α β γ : Type} {r : α → β → Prop} {f : α → γ} {g : β → γ}
    (hfg : ∀ a b, r a b → f a = g b) : ∀ {l : List α} {l' : List β}, List.Forall₂ r l l' → l.map f = l'.map g
  | _, _, .nil => rfl
  | _, _, .cons h hs => by rw [List.map_cons, List.map_cons, hfg _ _ h, forall₂_map_eq_map hfg hs]

/-- **The references of two terms reading the same words pair off**: one member and one orientation, nodes with one
word. -/
theorem refs_forall₂_of_termsAlong {σ σ' : DecoSel R₀ M} (h : TermsAlong P P' σ σ') :
    List.Forall₂ (fun r r' => r.2 = r'.2 ∧ P.word r.1 = P'.word r'.1) σ.refs σ'.refs := by
  induction h with
  | lit s => exact .nil
  | ref x b hw => exact .cons ⟨rfl, hw⟩ .nil
  | cat _ _ ihx ihy => exact List.rel_append ihx ihy
  | dupRef s x b hw => exact .nil

/-- **Two terms reading the same words have one letter midpoint.** -/
theorem midRefs_termsAlong {σ σ' : DecoSel R₀ M} (h : TermsAlong P P' σ σ') :
    midRefs P.len σ = midRefs P'.len σ' := by
  have hr := refs_forall₂_of_termsAlong h
  have hl : ∀ (r r' : ℕ × M × Bool), (r.2 = r'.2 ∧ P.word r.1 = P'.word r'.1) → P.len r.1 = P'.len r'.1 := by
    intro r r' hrr
    simp only [DecoProgram.len, hrr.2]
  unfold midRefs
  rw [forall₂_map_eq_map hl hr]
  exact refsWithin_congr _ (hr.imp hl)

/-- References at keys with equal members and words run along each other. -/
theorem termsAlong_ref_of_key {k k' : ℕ × Bool × M} (hk : k.2 = k'.2 ∧ P.word k.1 = P'.word k'.1)
    (f : Bool → Bool) : TermsAlong (R₀ := R₀) P P' (.ref k.1 k.2.2 (f k.2.1)) (.ref k'.1 k'.2.2 (f k'.2.1)) := by
  obtain ⟨k1, kb, km⟩ := k
  obtain ⟨k1', kb', km'⟩ := k'
  obtain ⟨h2, hw⟩ := hk
  simp only [Prod.mk.injEq] at h2
  obtain ⟨rfl, rfl⟩ := h2
  exact .ref km (f kb) hw

/-- Concatenations of terms running along each other run along each other. -/
theorem termsAlong_catAll : ∀ {xs ys : List (DecoSel R₀ M)}, List.Forall₂ (TermsAlong P P') xs ys →
    TermsAlong P P' (DecoSel.catAll xs) (DecoSel.catAll ys)
  | _, _, .nil => .lit []
  | _, _, .cons h hs => .cat h (termsAlong_catAll hs)

/-- Term concatenations of terms running along each other run along each other. -/
theorem termsAlong_catTerms : ∀ {xs ys : List (DecoSel R₀ M)}, List.Forall₂ (TermsAlong P P') xs ys →
    TermsAlong P P' (catTerms xs) (catTerms ys)
  | _, _, .nil => .lit []
  | _, _, .cons h hs => .cat h (termsAlong_catTerms hs)

/-- **Key lists pairing off give cap lists reading the same words.** -/
theorem termsAlong_capSegs {ks ks' : List (ℕ × Bool × M)}
    (h : List.Forall₂ (fun k k' => k.2 = k'.2 ∧ P.word k.1 = P'.word k'.1) ks ks') :
    TermsAlong P P' (capSegs (R := R₀) ks) (capSegs ks') := by
  unfold capSegs
  refine termsAlong_catAll (List.rel_append ?_ ?_)
  · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact (List.forall₂_reverse_iff.mpr h).imp fun k k' hk => termsAlong_ref_of_key hk id
  · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact h.imp fun k k' hk => termsAlong_ref_of_key hk fun x => !x

/-- **Key lists pairing off give cup lists reading the same words.** -/
theorem termsAlong_cupSegs {ks ks' : List (ℕ × Bool × M)}
    (h : List.Forall₂ (fun k k' => k.2 = k'.2 ∧ P.word k.1 = P'.word k'.1) ks ks') :
    TermsAlong P P' (cupSegs (R := R₀) ks) (cupSegs ks') := by
  unfold cupSegs
  refine termsAlong_catAll (List.rel_append ?_ ?_)
  · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact h.imp fun k k' hk => termsAlong_ref_of_key hk fun x => !x
  · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact (List.forall₂_reverse_iff.mpr h).imp fun k k' hk => termsAlong_ref_of_key hk id

/-- The cap midpoint keys of terms running along each other are related. -/
theorem capMidKeys_forall₂ {σ σ' : DecoSel R₀ M} (h : TermsAlong P P' σ σ') :
    List.Forall₂ (fun k k' => k.2 = k'.2 ∧ P.word k.1 = P'.word k'.1) (capMidKeys P.len σ) (capMidKeys P'.len σ') := by
  unfold capMidKeys
  rw [midRefs_termsAlong h, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  exact (List.forall₂_drop _ (refs_forall₂_of_termsAlong h)).imp fun r r' hr => ⟨by rw [hr.1], hr.2⟩

/-- The cup midpoint keys of terms running along each other are related. -/
theorem cupMidKeys_forall₂ {σ σ' : DecoSel R₀ M} (h : TermsAlong P P' σ σ') :
    List.Forall₂ (fun k k' => k.2 = k'.2 ∧ P.word k.1 = P'.word k'.1) (cupMidKeys P.len σ) (cupMidKeys P'.len σ') := by
  unfold cupMidKeys
  rw [midRefs_termsAlong h, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  exact (List.forall₂_take _ (refs_forall₂_of_termsAlong h)).imp fun r r' hr => ⟨by rw [hr.1], hr.2⟩

/-- **References pairing off concatenate to terms reading the same words.** -/
theorem termsAlong_refsCat {rs rs' : List (ℕ × M × Bool)}
    (h : List.Forall₂ (fun r r' => r.2 = r'.2 ∧ P.word r.1 = P'.word r'.1) rs rs') :
    TermsAlong P P' (refsCat (R := R₀) rs) (refsCat rs') := by
  unfold refsCat
  refine termsAlong_catAll ?_
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  refine h.imp fun r r' hr => ?_
  obtain ⟨i, m, b⟩ := r
  obtain ⟨i', m', b'⟩ := r'
  obtain ⟨h2, hw⟩ := hr
  simp only [Prod.mk.injEq] at h2
  obtain ⟨rfl, rfl⟩ := h2
  exact .ref m b hw

/-- **Two terms reading the same words, split as strip values, read the same words.** -/
theorem termsAlong_stripNorm {σ σ' : DecoSel R₀ M} (h : TermsAlong P P' σ σ') :
    TermsAlong P P' (stripNorm P.len σ) (stripNorm P'.len σ') := by
  have hr := refs_forall₂_of_termsAlong h
  have hnil : σ.refs = [] ↔ σ'.refs = [] := by
    rw [← List.length_eq_zero_iff, ← List.length_eq_zero_iff, hr.length_eq]
  unfold stripNorm
  by_cases h0 : σ.refs = []
  · rw [ite_eq_left h0, ite_eq_left (hnil.mp h0)]
    exact h
  · rw [ite_eq_right h0, ite_eq_right (fun h' => h0 (hnil.mpr h')), midRefs_termsAlong h]
    exact .cat (termsAlong_refsCat (List.forall₂_take _ hr)) (termsAlong_refsCat (List.forall₂_drop _ hr))

/-- **Two terms reading the same words, split at their letter midpoints, read the same words.** -/
theorem termsAlong_normAt (k : ℕ) {σ σ' : DecoSel R₀ M} (h : TermsAlong P P' σ σ') :
    TermsAlong P P' (normAt P.len k σ) (normAt P'.len k σ') := by
  unfold normAt
  split_ifs
  · exact termsAlong_cupSegs (cupMidKeys_forall₂ h)
  · exact termsAlong_capSegs (capMidKeys_forall₂ h)
  · exact termsAlong_stripNorm h
  · exact h

/-- Normalizing at a kind other than one, two or three leaves the selection unchanged. -/
theorem normAt_of_ne {G : Type} (len : ℕ → ℕ) {k : ℕ} (h1 : k ≠ 1) (h2 : k ≠ 2) (h3 : k ≠ 3) (σ : DecoSel R₀ G) :
    normAt len k σ = σ := by
  simp only [normAt, h1, h2, h3, ↓reduceIte]

end SplitAlong

section SplitMoved

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} [RT.PrincipalReaders] {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ)
  (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) {lo : Letter → Fin R₀.letters} {tl : Letter → H → Letter}
  {loT : Letter → Fin RT.letters}

omit [Fintype H] in
/-- **A whole run of rails moved to a node with the same word is one reference on both programs**, under the unit. -/
theorem termsAlong_pieceTerm_whole (rail : Letter → Bool) {P P' : DecoProgram} (ψ : ℕ → ℕ) {σ σ' : DecoSel R₀ ℕ}
    (q : KeyPiece R₀)
    (hw : ∀ w b s e p, q = .inr (w, b, s, e, p) → s = 0 ∧ e = P.len w ∧ offIn P rail w b 0 (P.len w) = false)
    (hmv : PiecesMoved P P' ψ [q]) :
    TermsAlong P P' (pieceTerm P pv rail σ q) (pieceTerm P' pv rail σ' (movePiece ψ q)) := by
  rcases q with s | ⟨w, b, s, e, p⟩
  · exact .lit s
  · obtain ⟨rfl, rfl, hoff⟩ := hw w b s e p rfl
    have hwd : P.word w = P'.word (ψ w) := hmv w b 0 (P.len w) p (List.mem_singleton_self _)
    have hl : P.len w = P'.len (ψ w) := by simp only [DecoProgram.len, hwd]
    have hoff' : offIn P' rail (ψ w) b 0 (P'.len (ψ w)) = false := by
      rw [← hl, ← offIn_congr_word hwd]
      exact hoff
    simp only [movePiece]
    rw [pieceTerm_wholeRail P pv rail σ w b p hoff, hl, pieceTerm_wholeRail P' pv rail σ' (ψ w) b p hoff']
    split_ifs
    · exact .lit []
    · exact .cat (.ref _ b hwd) (.lit [])

omit [Fintype H] in
/-- **The merged values of a key over the two compact programs read the same words** when the key carries no rail,
or when its pieces are whole runs. -/
theorem termsAlong_mergedOracle_whole (rail : Letter → Bool) (S : SharedPositions R₀) {P₀ Pc : DecoProgram}
    (ψ : ℕ → ℕ) (cv : List (ℕ × DecoSel R₀ ℕ)) (origins : ℕ → List (KeyPiece R₀)) (off : ℕ)
    (hmv : ∀ w b s e p, (.inr (w, b, s, e, p) : KeyPiece R₀) ∈ origins off →
      w < P₀.length ∧ ψ w < Pc.length ∧ Pc.word (ψ w) = P₀.word w)
    (hwhole : (origins off).any (pieceHasRail (compactProg S P₀) rail) = true →
      ∀ w b s e p, (.inr (w, b, s, e, p) : KeyPiece R₀) ∈ origins off → s = 0 ∧ e = (compactProg S P₀).len w ∧
        offIn (compactProg S P₀) rail w b 0 ((compactProg S P₀).len w) = false) :
    TermsAlong (compactProg S P₀) (compactProg S Pc)
      (mergedOracle (compactProg S P₀) pv rail (cv.map fun t => (t.1, t.2.shiftRefs P₀.length)) origins off)
      (mergedOracle (compactProg S Pc) pv rail (cv.map fun t => (t.1, t.2.shiftRefs Pc.length))
        (fun k => (origins k).map (movePiece ψ)) off) := by
  have hpm := piecesMoved_compactProg S ψ (origins off) hmv
  have hany := any_pieceHasRail_movePiece ψ rail (origins off) hpm
  by_cases h : (origins off).any (pieceHasRail (compactProg S P₀) rail) = true
  · have e₀ : mergedOracle (compactProg S P₀) pv rail (cv.map fun t => (t.1, t.2.shiftRefs P₀.length)) origins off =
        catTerms ((origins off).map (pieceTerm (compactProg S P₀) pv rail
          (((cv.map fun t => (t.1, t.2.shiftRefs P₀.length)).lookup off).getD (.lit [])))) := by
      simp only [mergedOracle, mergeKey, h, ↓reduceIte]
    have ec : mergedOracle (compactProg S Pc) pv rail (cv.map fun t => (t.1, t.2.shiftRefs Pc.length))
        (fun k => (origins k).map (movePiece ψ)) off =
        catTerms ((origins off).map fun q => pieceTerm (compactProg S Pc) pv rail
          (((cv.map fun t => (t.1, t.2.shiftRefs Pc.length)).lookup off).getD (.lit [])) (movePiece ψ q)) := by
      simp only [mergedOracle, mergeKey, hany, h, ↓reduceIte, List.map_map, Function.comp_def]
    rw [e₀, ec]
    refine termsAlong_catTerms ?_
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    refine List.forall₂_same.mpr fun q hq => ?_
    refine termsAlong_pieceTerm_whole hτ pv rail ψ q (fun w b s e p hqe => hwhole h w b s e p (hqe ▸ hq)) ?_
    intro w b s e p hm
    exact hpm w b s e p (by rw [List.mem_singleton.mp hm]; exact hq)
  · have h' : (origins off).any (pieceHasRail (compactProg S P₀) rail) = false := by simpa using h
    have e₀ : mergedOracle (compactProg S P₀) pv rail (cv.map fun t => (t.1, t.2.shiftRefs P₀.length)) origins off =
        (((cv.lookup off).map (DecoSel.shiftRefs P₀.length)).getD (.lit [])).map pv := by
      simp only [mergedOracle, mergeKey, h', Bool.false_eq_true, ↓reduceIte, lookup_map_snd]
    have ec : mergedOracle (compactProg S Pc) pv rail (cv.map fun t => (t.1, t.2.shiftRefs Pc.length))
        (fun k => (origins k).map (movePiece ψ)) off =
        (((cv.lookup off).map (DecoSel.shiftRefs Pc.length)).getD (.lit [])).map pv := by
      simp only [mergedOracle, mergeKey, hany, h', Bool.false_eq_true, ↓reduceIte, lookup_map_snd]
    rw [e₀, ec]
    exact termsAlong_compactValue S P₀ Pc pv (cv.lookup off)

/-- **The split typed merged tables over the two compact programs select one word at every offset**
(Lemmas 14.34, 14.36 and 14.37 at the typed datum): at a read cup, read cap or strip key the two
split values read the same
words, the
value over the replay typed; at any other key as in `den_mergedOracle_moved`; off the keys both values are empty. -/
theorem den_tdOracleL_split (st : ℕ × ℕ → H × Fin R₀.letters) (hpos : ∀ a, 0 < R₀.readerCount a)
    (hlo : ∀ x l, loT (tl x l) = T.lo l (lo x)) (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
    (hsd : ∀ y, RT.letterSort (loT (dualLetter y)) = RT.letterSort (loT y)) (D₀ : DecoReading R₀)
    (untyped : Fin RT.letters → Fin R₀.letters) (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a)
    (rail : Letter → Bool) (S : SharedPositions R₀) {P₀ Pc : DecoProgram} (ψ : ℕ → ℕ)
    (cv : List (ℕ × DecoSel R₀ ℕ)) (origins : ℕ → List (KeyPiece R₀)) (kinds : List ℕ) {κ κ' : ℕ → H}
    (hκ : ∀ i u, TypesNode T lo st (fun h => (pv h).right) (compactProg S P₀) i u →
      TypesNode T lo st (fun h => (pv h).right) (compactProg S P₀) i (κ i))
    (hκ' : ∀ i u, TypesNode T lo st (fun h => (pv h).right) (compactProg S Pc) i u →
      TypesNode T lo st (fun h => (pv h).right) (compactProg S Pc) i (κ' i))
    (K : ℕ → Prop) (lifts : List (List H)) (hK : ∀ off, ¬ K off → cv.lookup off = none ∧ origins off = [])
    (hmv : ∀ off, K off → ∀ w b s e p, (.inr (w, b, s, e, p) : KeyPiece R₀) ∈ origins off →
      w < P₀.length ∧ ψ w < Pc.length ∧ Pc.word (ψ w) = P₀.word w)
    (hrun : ∀ off, K off → kinds.getD off 0 ≠ 1 → kinds.getD off 0 ≠ 2 → kinds.getD off 0 ≠ 3 →
      RunsAlong T (lifts.getD off []) (decoSelLetters lo (compactProg S P₀)
        (mergedOracle (compactProg S P₀) pv rail (cv.map fun t => (t.1, t.2.shiftRefs P₀.length)) origins off)) ∨
        PiecesShort lo (compactProg S P₀) (origins off))
    (hwhole : ∀ off, K off → (kinds.getD off 0 = 1 ∨ kinds.getD off 0 = 2 ∨ kinds.getD off 0 = 3) →
      (origins off).any (pieceHasRail (compactProg S P₀) rail) = true →
      ∀ w b s e p, (.inr (w, b, s, e, p) : KeyPiece R₀) ∈ origins off → s = 0 ∧ e = (compactProg S P₀).len w ∧
        offIn (compactProg S P₀) rail w b 0 ((compactProg S P₀).len w) = false)
    (hty : ∀ off, K off → TypedSelM hτ pv lo (compactProg S P₀) st
      (normAt (compactProg S P₀).len (kinds.getD off 0)
        (mergedOracle (compactProg S P₀) pv rail (cv.map fun t => (t.1, t.2.shiftRefs P₀.length)) origins off))
      (lifts.getD off [])) (off : ℕ) :
    DecoSel.den (typedDecoProgram T lo tl (compactProg S Pc))
        (tdReading D₀ loT untyped hcount (fun h => (pv h).left) (compactProg S Pc) act κ')
        (tdOracleL T lo hreaders (compactProg S Pc) (fun k => (normAt (compactProg S Pc).len (kinds.getD k 0)
          (mergedOracle (compactProg S Pc) pv rail (cv.map fun t => (t.1, t.2.shiftRefs Pc.length))
            (fun k => (origins k).map (movePiece ψ)) k)).map fun x => x.left) lifts off) =
      DecoSel.den (typedDecoProgram T lo tl (compactProg S P₀))
        (tdReading D₀ loT untyped hcount (fun h => (pv h).left) (compactProg S P₀) act κ)
        (tdOracleL T lo hreaders (compactProg S P₀) (fun k => (normAt (compactProg S P₀).len (kinds.getD k 0)
          (mergedOracle (compactProg S P₀) pv rail (cv.map fun t => (t.1, t.2.shiftRefs P₀.length)) origins
            k)).map fun x => x.left) lifts off) := by
  by_cases hk : K off
  · by_cases hc : kinds.getD off 0 = 1 ∨ kinds.getD off 0 = 2 ∨ kinds.getD off 0 = 3
    · simp only [tdOracleL]
      exact den_typedSelL_of_termsAlong hτ pv st hpos hlo hmate hdual hsd D₀ untyped hcount hκ hκ'
        (termsAlong_normAt _ (termsAlong_mergedOracle_whole hτ pv rail S ψ cv origins off (hmv off hk)
          (hwhole off hk hc))) (hty off hk)
    · simp only [not_or] at hc
      have hty' := hty off hk
      rw [normAt_of_ne _ hc.1 hc.2.1 hc.2.2] at hty'
      simp only [tdOracleL]
      rw [normAt_of_ne _ hc.1 hc.2.1 hc.2.2, normAt_of_ne _ hc.1 hc.2.1 hc.2.2]
      exact den_mergedOracle_moved hτ pv st hpos hlo hmate hdual hsd D₀ untyped hcount rail S ψ cv origins hκ hκ' off
        _ (hmv off hk) (hrun off hk hc.1 hc.2.1 hc.2.2) hty'
  · obtain ⟨hcv, ho⟩ := hK off hk
    have ho' : (fun k => (origins k).map (movePiece ψ)) off = [] := by
      show (origins off).map (movePiece ψ) = []
      rw [ho]
      rfl
    simp only [tdOracleL]
    rw [mergedOracle_off _ pv rail cv _ origins off hcv ho, mergedOracle_off _ pv rail cv _ _ off hcv ho',
      normAt_lit_nil, normAt_lit_nil]
    rfl

end SplitMoved

/-! ## The shapes of the split values at the read cups and read caps -/

section SplitShapes

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L}

/-- **Segments on nodes without letters spell the empty word.** -/
theorem segWord_eq_nil {G : Type} (P : DecoProgram) (ks : List (ℕ × Bool × G)) (h : ∀ k ∈ ks, P.len k.1 = 0) :
    segWord P ks = [] := by
  simp only [segWord, List.flatten_eq_nil_iff, List.mem_map]
  rintro _ ⟨k, hk, rfl⟩
  exact List.eq_nil_of_length_eq_zero (by rw [length_pw_erase]; exact h k hk)

/-- **The keys of a split value lie on the nodes of its references.** -/
theorem capMidKeys_nodes {G : Type} (len : ℕ → ℕ) (σ : DecoSel R₀ G) :
    ∀ k ∈ capMidKeys len σ, ∃ r ∈ σ.refs, k.1 = r.1 := by
  intro k hk
  simp only [capMidKeys, List.mem_map] at hk
  obtain ⟨r, hr, rfl⟩ := hk
  exact ⟨r, List.mem_of_mem_drop hr, rfl⟩

/-- Every cup midpoint key is at a reference of the selection. -/
theorem cupMidKeys_nodes {G : Type} (len : ℕ → ℕ) (σ : DecoSel R₀ G) :
    ∀ k ∈ cupMidKeys len σ, ∃ r ∈ σ.refs, k.1 = r.1 := by
  intro k hk
  simp only [cupMidKeys, List.mem_map] at hk
  obtain ⟨r, hr, rfl⟩ := hk
  exact ⟨r, List.mem_of_mem_take hr, rfl⟩

/-- **A read cap value of two whole runs of a node splits into the second run**, whose segment spells the port word
of the first. -/
theorem segWord_capMidKeys_wholePair {G : Type} (P : DecoProgram) (w : ℕ) (b : Bool) (m₀ m₁ : G) :
    segWord P (capMidKeys P.len (catTerms [.ref w m₀ b, .ref w m₁ (!b)] : DecoSel R₀ G)) =
      pw (eraseDecorated P) w b := by
  by_cases h : P.len w = 0
  · rw [segWord_eq_nil P _ fun k hk => ?_]
    · exact (List.eq_nil_of_length_eq_zero (by rw [length_pw_erase]; exact h)).symm
    · obtain ⟨r, hr, hkr⟩ := capMidKeys_nodes P.len _ k hk
      simp only [catTerms, DecoSel.refs, List.mem_append, List.mem_singleton, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> rw [hkr] <;> exact h
  · rw [capMidKeys_of_halves (xs := [(w, m₀, b)]) (ys := [(w, m₁, !b)]) rfl rfl
      (by simpa using Nat.pos_of_ne_zero h)]
    simp [segWord]

/-- **A read cup value of two whole runs of a node splits into the first run**, whose segment spells the port word of
the second. -/
theorem segWord_cupMidKeys_wholePair {G : Type} (P : DecoProgram) (w : ℕ) (b : Bool) (m₀ m₁ : G) :
    segWord P (cupMidKeys P.len (catTerms [.ref w m₀ (!b), .ref w m₁ b] : DecoSel R₀ G)) =
      pw (eraseDecorated P) w b := by
  by_cases h : P.len w = 0
  · rw [segWord_eq_nil P _ fun k hk => ?_]
    · exact (List.eq_nil_of_length_eq_zero (by rw [length_pw_erase]; exact h)).symm
    · obtain ⟨r, hr, hkr⟩ := cupMidKeys_nodes P.len _ k hk
      simp only [catTerms, DecoSel.refs, List.mem_append, List.mem_singleton, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> rw [hkr] <;> exact h
  · rw [cupMidKeys_of_halves (xs := [(w, m₀, !b)]) (ys := [(w, m₁, b)]) rfl rfl
      (by simpa using Nat.pos_of_ne_zero h)]
    simp [segWord]

variable {G : Type} [Group G]

/-- The keys of a split read cap or cup are read off the references alone. -/
theorem capMidKeys_congr_refs {G' : Type} (len : ℕ → ℕ) {σ σ' : DecoSel R₀ G'} (h : σ.refs = σ'.refs) :
    capMidKeys len σ = capMidKeys len σ' := by
  unfold capMidKeys midRefs
  rw [h]

/-- The cup midpoint keys depend only on the references. -/
theorem cupMidKeys_congr_refs {G' : Type} (len : ℕ → ℕ) {σ σ' : DecoSel R₀ G'} (h : σ.refs = σ'.refs) :
    cupMidKeys len σ = cupMidKeys len σ' := by
  unfold cupMidKeys midRefs
  rw [h]

/-- **A key whose pieces are two whole ports of rails of one node**, with its rails put back, references the two runs
under the unit. -/
theorem refs_mergeKey_wholePair (P : DecoProgram) (dv : ℕ → G) (rail : Letter → Bool) (τ : DecoSel R₀ ℕ) (w : ℕ)
    (b b' : Bool) (p₀ p₁ : Option ℕ) (hne : P.len w ≠ 0) (hoff₀ : offIn P rail w b 0 (P.len w) = false)
    (hoff₁ : offIn P rail w b' 0 (P.len w) = false)
    (hr : ([.inr (w, b, 0, P.len w, p₀), .inr (w, b', 0, P.len w, p₁)] : List (KeyPiece R₀)).any
      (pieceHasRail P rail) = true) :
    (mergeKey P dv rail τ [.inr (w, b, 0, P.len w, p₀), .inr (w, b', 0, P.len w, p₁)]).refs =
      (catTerms [.ref w (1 : G) b, .ref w 1 b'] : DecoSel R₀ G).refs := by
  simp only [mergeKey, hr, ↓reduceIte, List.map_cons, List.map_nil, pieceTerm_wholeRail P dv rail τ w b p₀ hoff₀,
    pieceTerm_wholeRail P dv rail τ w b' p₁ hoff₁, hne, catTerms, DecoSel.refs, List.append_nil]

/-- **A pure piece of a whole port with a rail is all rails, in both orientations.** -/
theorem offIn_of_pure_rail (P : DecoProgram) (rail : Letter → Bool) (hrail : ∀ a, rail (dualLetter a) = rail a)
    (w : ℕ) (b : Bool) (p : Option ℕ) (hp : PiecePure (R₀ := R₀) P rail (.inr (w, b, 0, P.len w, p)))
    (hrl : railIn P rail w b 0 (P.len w) = true) :
    P.len w ≠ 0 ∧ offIn P rail w b 0 (P.len w) = false ∧ offIn P rail w (!b) 0 (P.len w) = false := by
  have h := (stretchPure_iff rail _ 0 (P.len w)).mp hp
  have hoff : offIn P rail w b 0 (P.len w) = false := by
    cases ho : offIn P rail w b 0 (P.len w) with
    | false => rfl
    | true => exact absurd ⟨hrl, ho⟩ h
  refine ⟨fun h0 => ?_, hoff, by rw [offIn_whole_not P rail hrail w b, hoff]⟩
  rw [railIn, h0, List.any_eq_true] at hrl
  obtain ⟨t, ht, _⟩ := hrl
  simp at ht

/-- **At a read cap key of two whole runs the split segments spell the port word of the cap.** -/
theorem segWord_capMidKeys_merged_pair (S : SharedPositions R₀) (P₀ : DecoProgram) (pv : ℕ → G) (rail : Letter → Bool)
    (origins : ℕ → List (KeyPiece R₀)) (off : ℕ) (q : ℕ × Bool) (p₀ p₁ : Option ℕ)
    (hrail : ∀ a, rail (dualLetter a) = rail a)
    (ho : origins off = [.inr (q.1, q.2, 0, (compactProg S P₀).len q.1, p₀),
      .inr (q.1, !q.2, 0, (compactProg S P₀).len q.1, p₁)])
    (hpure : ∀ x ∈ origins off, PiecePure (compactProg S P₀) rail x)
    (hr : (origins off).any (pieceHasRail (compactProg S P₀) rail) = true) :
    segWord (compactProg S P₀) (capMidKeys (compactProg S P₀).len
      (mergedOracle (compactProg S P₀) pv rail (compactTurns S P₀.length) origins off)) =
        portWordAt (eraseDecorated (compactProg S P₀)) q := by
  have hp := hpure _ (by rw [ho]; exact List.mem_cons_self)
  rw [ho] at hr
  have hrl : railIn (compactProg S P₀) rail q.1 q.2 0 ((compactProg S P₀).len q.1) = true := by
    simp only [List.any_cons, List.any_nil, pieceHasRail, Bool.or_false] at hr
    rcases Bool.or_eq_true_iff.mp hr with h | h
    · exact h
    · rwa [railIn_whole_not (compactProg S P₀) rail hrail q.1 q.2] at h
  obtain ⟨hne, hoff₀, hoff₁⟩ := offIn_of_pure_rail (compactProg S P₀) rail hrail q.1 q.2 p₀ hp hrl
  unfold mergedOracle
  rw [ho, capMidKeys_congr_refs _ (refs_mergeKey_wholePair _ pv rail _ q.1 q.2 (!q.2) p₀ p₁ hne hoff₀ hoff₁ hr)]
  exact segWord_capMidKeys_wholePair _ q.1 q.2 _ _

/-- **At a read cup key of two whole runs the split segments spell the port word of the cup.** -/
theorem segWord_cupMidKeys_merged_pair (S : SharedPositions R₀) (P₀ : DecoProgram) (pv : ℕ → G) (rail : Letter → Bool)
    (origins : ℕ → List (KeyPiece R₀)) (off : ℕ) (q : ℕ × Bool) (p₀ p₁ : Option ℕ)
    (hrail : ∀ a, rail (dualLetter a) = rail a)
    (ho : origins off = [.inr (q.1, !q.2, 0, (compactProg S P₀).len q.1, p₀),
      .inr (q.1, q.2, 0, (compactProg S P₀).len q.1, p₁)])
    (hpure : ∀ x ∈ origins off, PiecePure (compactProg S P₀) rail x)
    (hr : (origins off).any (pieceHasRail (compactProg S P₀) rail) = true) :
    segWord (compactProg S P₀) (cupMidKeys (compactProg S P₀).len
      (mergedOracle (compactProg S P₀) pv rail (compactTurns S P₀.length) origins off)) =
        portWordAt (eraseDecorated (compactProg S P₀)) q := by
  have hp := hpure _ (by rw [ho]; exact List.mem_cons_self)
  rw [ho] at hr
  have hrl : railIn (compactProg S P₀) rail q.1 (!q.2) 0 ((compactProg S P₀).len q.1) = true := by
    simp only [List.any_cons, List.any_nil, pieceHasRail, Bool.or_false] at hr
    rcases Bool.or_eq_true_iff.mp hr with h | h
    · exact h
    · rwa [← railIn_whole_not (compactProg S P₀) rail hrail q.1 q.2] at h
  obtain ⟨hne, hoff₀, hoff₁⟩ := offIn_of_pure_rail (compactProg S P₀) rail hrail q.1 (!q.2) p₀ hp hrl
  rw [Bool.not_not] at hoff₁
  unfold mergedOracle
  rw [ho, cupMidKeys_congr_refs _ (refs_mergeKey_wholePair _ pv rail _ q.1 (!q.2) q.2 p₀ p₁ hne hoff₀ hoff₁ hr)]
  exact segWord_cupMidKeys_wholePair _ q.1 q.2 _ _

/-- **At a key without rails the split segments over the compact program are those of the compact value.** -/
theorem segWord_capMidKeys_merged_free (S : SharedPositions R₀) (P₀ : DecoProgram) (pv : ℕ → G) (rail : Letter → Bool)
    (origins : ℕ → List (KeyPiece R₀)) (off : ℕ)
    (hr : (origins off).any (pieceHasRail (compactProg S P₀) rail) = false) :
    segWord (compactProg S P₀) (capMidKeys (compactProg S P₀).len
      (mergedOracle (compactProg S P₀) pv rail (compactTurns S P₀.length) origins off)) =
        segWord S.extra (capMidKeys S.extra.len ((S.turns.lookup off).getD (.lit []))) := by
  unfold mergedOracle mergeKey
  rw [hr]
  simp only [Bool.false_eq_true, ↓reduceIte, compactTurns, lookup_map_snd]
  cases S.turns.lookup off with
  | none => rfl
  | some τ =>
      simp only [Option.map_some, Option.getD_some]
      rw [capMidKeys_map, capMidKeys_shiftRefs P₀.length (len_compactProg S P₀), segWord_map_members,
        segWord_compactProg]

/-- The segment word of the cup midpoint keys of a free merged key, in closed form. -/
theorem segWord_cupMidKeys_merged_free (S : SharedPositions R₀) (P₀ : DecoProgram) (pv : ℕ → G) (rail : Letter → Bool)
    (origins : ℕ → List (KeyPiece R₀)) (off : ℕ)
    (hr : (origins off).any (pieceHasRail (compactProg S P₀) rail) = false) :
    segWord (compactProg S P₀) (cupMidKeys (compactProg S P₀).len
      (mergedOracle (compactProg S P₀) pv rail (compactTurns S P₀.length) origins off)) =
        segWord S.extra (cupMidKeys S.extra.len ((S.turns.lookup off).getD (.lit []))) := by
  unfold mergedOracle mergeKey
  rw [hr]
  simp only [Bool.false_eq_true, ↓reduceIte, compactTurns, lookup_map_snd]
  cases S.turns.lookup off with
  | none => rfl
  | some τ =>
      simp only [Option.map_some, Option.getD_some]
      rw [cupMidKeys_map, cupMidKeys_shiftRefs P₀.length (len_compactProg S P₀), segWord_map_members,
        segWord_compactProg]

omit [Group G] in
/-- **A split read cap value is a cap list whose segments spell its word**, its members read through a map. -/
theorem capNorm_shape {M : Type} (P : DecoProgram) (f : G → M) (σ : DecoSel R₀ G) (u : Word)
    (hu : segWord P (capMidKeys P.len σ) = u) :
    ∃ ks : List (ℕ × Bool × M), (normAt P.len 2 σ).map f = capSegs ks ∧ segWord P ks = u :=
  ⟨(capMidKeys P.len σ).map fun k => (k.1, k.2.1, f k.2.2), by rw [normAt_cap, capNorm, map_capSegs],
    by rw [segWord_map_members, hu]⟩

omit [Group G] in
/-- **A split read cup value is a cup list whose segments spell its word**, its members read through a map. -/
theorem cupNorm_shape {M : Type} (P : DecoProgram) (f : G → M) (σ : DecoSel R₀ G) (u : Word)
    (hu : segWord P (cupMidKeys P.len σ) = u) :
    ∃ ks : List (ℕ × Bool × M), (normAt P.len 1 σ).map f = cupSegs ks ∧ segWord P ks = u :=
  ⟨(cupMidKeys P.len σ).map fun k => (k.1, k.2.1, f k.2.2), by rw [normAt_cup, cupNorm, map_cupSegs],
    by rw [segWord_map_members, hu]⟩

end SplitShapes

section SplitProducers

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} [RT.PrincipalReaders] {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}

end SplitProducers

end SymPlGH.Record.Direct
