module

public import SymPlGH.Even.Direct.Lifted.LiftedTableReadFold
public import SymPlGH.Even.Direct.MemberReadingSegs
public import SymPlGH.Even.Direct.RecipeRunFlow
public import SymPlGH.Even.Direct.Elim.ElimTypedState
public import SymPlGH.Even.Direct.Route.RouteStripsKeep
public import SymPlGH.Even.Direct.Elim.ElimPositions
public import SymPlGH.Even.Direct.Elim.ElimOwnerTurns

/-!
# The value of a strip read by the members from a lift

Lemma 14.37 (the strip reads the far word and the reversed dual word),
Lemma 14.37, read at the lifts (Lemmas 14.24 and 14.37).

The value of a strip is its far segments `F`, of one letter each, under their members, followed by the dual segments
of `F` under members agreeing in reverse order (`stripLetterVal`, `StripMirror`). Read by the members from a lift, by
the dual step law the dual segment of the far segment `j` is read at the lift after the letter `j` (`after_dualRev`), so
by the dual law it reads the slot of the letter `j`: the value is on the diagonal (`turnDiag_den_strip`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section StripDiag

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} (rd : MemberReading R₀ RT)

namespace MemberReading

/-- **A word followed by its reversed dual word returns to its lift** under the dual step law. -/
theorem after_dualRev (hS : rd.StepDual) : ∀ (l : rd.Lift) (ts : List DecoLetter),
    rd.after (rd.after l ((ts.map Prod.fst).map rd.lo)) (((ts.reverse.map DecoLetter.dual).map Prod.fst).map rd.lo) = l
  | _, [] => rfl
  | l, t :: ts => by
      have e : rd.after l (((t :: ts).map Prod.fst).map rd.lo) =
          rd.after (rd.step l (rd.lo t.1)) ((ts.map Prod.fst).map rd.lo) := rfl
      rw [e, List.reverse_cons, List.map_append, List.map_append, List.map_append, rd.after_append,
        after_dualRev hS _ ts]
      exact hS l t

/-- **The value of a strip read by the members from a lift is on the diagonal** (Lemmas 14.24 and 14.37): the far
segments of one letter under their members, then their dual segments under the members in reverse order, by the dual
law and the dual step law of the reading. -/
theorem turnDiag_den_strip (hD : rd.DualLaw) (hS : rd.StepDual) (P : DecoProgram) (ev : AccTerm → rd.M)
    (l0 : rd.Lift) {F : List (ℕ × Bool × Bool × ℕ)} (hone : ∀ s ∈ F, P.len s.1 = 1) (ms₁ ms₂ : List AccTerm)
    (h₁ : ms₁.length = F.length) (h₂ : ms₂.length = F.length)
    (hb : ∀ j < F.length, ev (ms₂.getD (F.length - 1 - j) .one) = ev (ms₁.getD j .one)) :
    TurnDiag F.length (RT.posOf (rd.den P l0
      ((DecoSel.cat (segSel (R := R₀) F ms₁) (segSel (dualSegs F) ms₂)).map ev))) := by
  have hone' : ∀ s ∈ dualSegs F, P.len s.1 = 1 := fun s hs => by
    simp only [dualSegs, List.mem_reverse, List.mem_map] at hs
    obtain ⟨s', hs', rfl⟩ := hs
    exact hone s' hs'
  have hd₂ : (dualSegs F).length = ms₂.length := by rw [h₂]; simp [dualSegs]
  set l1 := rd.after l0 (((segDecoWord P F).map Prod.fst).map rd.lo) with hl1
  have hcat : rd.den P l0 ((DecoSel.cat (segSel (R := R₀) F ms₁) (segSel (dualSegs F) ms₂)).map ev) =
      rd.den P l0 ((segSel (R := R₀) F ms₁).map ev) ++ rd.den P l1 ((segSel (R := R₀) (dualSegs F) ms₂).map ev) := by
    show rd.den P l0 (DecoSel.cat ((segSel (R := R₀) F ms₁).map ev) ((segSel (R := R₀) (dualSegs F) ms₂).map ev)) = _
    rw [rd.den_cat, segSel_map, rd.termLetters_segSel P F _ (by rw [List.length_map, h₁])]
  have hA : (rd.den P l0 ((segSel (R := R₀) F ms₁).map ev)).length = F.length := by
    rw [rd.length_den_segSel_reading P l0 F ms₁ ev h₁.symm, length_segDecoWord_of_single hone]
  intro j hj
  rw [hcat]
  have hi : F.length - 1 - j < (dualSegs F).length := by simp [dualSegs]; omega
  have hidx : F.length + F.length - 1 - j = F.length + (F.length - 1 - j) := by omega
  rw [posOf_append_left _ _ (by rw [hA]; exact hj), hidx, posOf_append_right_of hA,
    rd.posOf_den_segSel_of_single P ev l0 F ms₁ hone h₁.symm hj,
    rd.posOf_den_segSel_of_single P ev l1 (dualSegs F) ms₂ hone' hd₂ hi]
  -- the dual segment of the far segment `j`
  have hdj : (dualSegs F).getD (F.length - 1 - j) default = (F[j].1, !F[j].2.1, !F[j].2.2.1, F[j].2.2.2) := by
    rw [List.getD_eq_getElem _ _ hi]
    simp only [dualSegs, List.getElem_reverse, List.getElem_map, List.length_map]
    have e : F.length - 1 - (F.length - 1 - j) = j := by omega
    simp only [e]
  rw [hdj, segDecoLetter_dual (hone _ (List.getElem_mem hj))]
  -- its lift: the lift after the letter `j`
  have hsplit : F = F.take j ++ (F[j] :: F.drop (j + 1)) := by
    conv_lhs => rw [← List.take_append_drop j F]
    rw [List.drop_eq_getElem_cons hj]
  have hdtake : (dualSegs F).take (F.length - 1 - j) = dualSegs (F.drop (j + 1)) := by
    have e : dualSegs F = dualSegs (F.drop (j + 1)) ++ dualSegs (F.take (j + 1)) := by
      rw [← dualSegs_append, List.take_append_drop]
    rw [e, List.take_left' (by simp [dualSegs]; omega)]
  have htj : segDecoWord P (F.take (j + 1)) = segDecoWord P (F.take j) ++ [segDecoLetter P F[j]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some, segDecoWord_append, segDecoWord_single,
      decoWordAt_segDecoLetter (hone _ (List.getElem_mem hj))]
  have hlift : rd.after l1 (((segDecoWord P ((dualSegs F).take (F.length - 1 - j))).map Prod.fst).map rd.lo) =
      rd.step (rd.after l0 (((segDecoWord P (F.take j)).map Prod.fst).map rd.lo)) (rd.lo (segDecoLetter P F[j]).1) := by
    have e1 : l1 = rd.after (rd.after l0 (((segDecoWord P (F.take (j + 1))).map Prod.fst).map rd.lo))
        (((segDecoWord P (F.drop (j + 1))).map Prod.fst).map rd.lo) := by
      rw [hl1, ← rd.after_append, ← List.map_append, ← List.map_append, ← segDecoWord_append, List.take_append_drop]
    rw [hdtake, segDecoWord_dualSegs, e1, rd.after_dualRev hS, htj, List.map_append, List.map_append,
      rd.after_append]
    rfl
  rw [hlift, hD, hb j hj, List.getD_eq_getElem _ _ hj]

/-- **The value of a strip read from a lift is the strip of its target at its far letters** (Lemma 14.37): at a target
of segments of one letter, the far segments `F`, the source `S` and the dual of `F`, the value reads the far letter `k`
where the target reads it, under the member of the target segment. -/
theorem posOf_den_strip_far (P : DecoProgram) (ev : AccTerm → rd.M) (l0 : rd.Lift)
    {F S : List (ℕ × Bool × Bool × ℕ)} (h1 : ∀ s ∈ F ++ (S ++ dualSegs F), P.len s.1 = 1) (ms : List AccTerm)
    (hl : (F ++ (S ++ dualSegs F)).length = ms.length) {k : ℕ} (hk : k < F.length) :
    RT.posOf (rd.den P l0 ((segSel (R := R₀) (F ++ (S ++ dualSegs F)) ms).map ev)) k =
      RT.posOf (rd.den P l0 ((DecoSel.cat (segSel (R := R₀) F (ms.take F.length))
        (segSel (dualSegs F) (ms.drop (F.length + S.length)))).map ev)) k := by
  have hF : ∀ s ∈ F, P.len s.1 = 1 := fun s hs => h1 s (List.mem_append_left _ hs)
  have hT : (F ++ (S ++ dualSegs F)).length = F.length + (S.length + F.length) := by simp [dualSegs]
  have hmF : (ms.take F.length).length = F.length := by
    rw [List.length_take]; omega
  have hcat : rd.den P l0 ((DecoSel.cat (segSel (R := R₀) F (ms.take F.length))
      (segSel (dualSegs F) (ms.drop (F.length + S.length)))).map ev) =
      rd.den P l0 ((segSel (R := R₀) F (ms.take F.length)).map ev) ++
        rd.den P (rd.after l0 (((segDecoWord P F).map Prod.fst).map rd.lo))
          ((segSel (R := R₀) (dualSegs F) (ms.drop (F.length + S.length))).map ev) := by
    show rd.den P l0 (DecoSel.cat ((segSel (R := R₀) F (ms.take F.length)).map ev)
      ((segSel (R := R₀) (dualSegs F) (ms.drop (F.length + S.length))).map ev)) = _
    rw [rd.den_cat, segSel_map, rd.termLetters_segSel P F _ (by rw [List.length_map, hmF])]
  have hA : (rd.den P l0 ((segSel (R := R₀) F (ms.take F.length)).map ev)).length = F.length := by
    rw [rd.length_den_segSel_reading P l0 F _ ev hmF.symm, length_segDecoWord_of_single hF]
  rw [hcat, posOf_append_left _ _ (by rw [hA]; exact hk),
    rd.posOf_den_segSel_of_single P ev l0 _ ms h1 hl (by omega),
    rd.posOf_den_segSel_of_single P ev l0 F _ hF hmF.symm hk, List.take_append_of_le_length hk.le]
  have e1 : (F ++ (S ++ dualSegs F)).getD k default = F.getD k default := by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hk]
  have e2 : (ms.take F.length).getD k .one = ms.getD k .one := by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hk]
  rw [e1, e2, List.getD_eq_getElem _ _ hk]

/-- **The value of a strip read from a lift is the strip of its target at its dual letters** (Lemma 14.37): when the
letters of the source do not move the lift, the value reads the dual letter `k` where the target reads its letter
`|F| + |S| + k`, under the member of that target segment. -/
theorem posOf_den_strip_dual (P : DecoProgram) (ev : AccTerm → rd.M) (l0 : rd.Lift)
    {F S : List (ℕ × Bool × Bool × ℕ)} (h1 : ∀ s ∈ F ++ (S ++ dualSegs F), P.len s.1 = 1) (ms : List AccTerm)
    (hl : (F ++ (S ++ dualSegs F)).length = ms.length)
    (hS : ∀ l, rd.after l (((segDecoWord P S).map Prod.fst).map rd.lo) = l) {k : ℕ} (hk : k < F.length) :
    RT.posOf (rd.den P l0 ((segSel (R := R₀) (F ++ (S ++ dualSegs F)) ms).map ev)) (F.length + S.length + k) =
      RT.posOf (rd.den P l0 ((DecoSel.cat (segSel (R := R₀) F (ms.take F.length))
        (segSel (dualSegs F) (ms.drop (F.length + S.length)))).map ev)) (F.length + k) := by
  have hF : ∀ s ∈ F, P.len s.1 = 1 := fun s hs => h1 s (List.mem_append_left _ hs)
  have hD : ∀ s ∈ dualSegs F, P.len s.1 = 1 := fun s hs => h1 s (List.mem_append_right _ (List.mem_append_right _ hs))
  have hdl : (dualSegs F).length = F.length := by simp [dualSegs]
  have hT : (F ++ (S ++ dualSegs F)).length = F.length + (S.length + F.length) := by simp [dualSegs]
  have hmF : (ms.take F.length).length = F.length := by
    rw [List.length_take]; omega
  have hmD : (ms.drop (F.length + S.length)).length = F.length := by
    rw [List.length_drop]; omega
  have hcat : rd.den P l0 ((DecoSel.cat (segSel (R := R₀) F (ms.take F.length))
      (segSel (dualSegs F) (ms.drop (F.length + S.length)))).map ev) =
      rd.den P l0 ((segSel (R := R₀) F (ms.take F.length)).map ev) ++
        rd.den P (rd.after l0 (((segDecoWord P F).map Prod.fst).map rd.lo))
          ((segSel (R := R₀) (dualSegs F) (ms.drop (F.length + S.length))).map ev) := by
    show rd.den P l0 (DecoSel.cat ((segSel (R := R₀) F (ms.take F.length)).map ev)
      ((segSel (R := R₀) (dualSegs F) (ms.drop (F.length + S.length))).map ev)) = _
    rw [rd.den_cat, segSel_map, rd.termLetters_segSel P F _ (by rw [List.length_map, hmF])]
  have hA : (rd.den P l0 ((segSel (R := R₀) F (ms.take F.length)).map ev)).length = F.length := by
    rw [rd.length_den_segSel_reading P l0 F _ ev hmF.symm, length_segDecoWord_of_single hF]
  have hidx : F.length + S.length + k < (F ++ (S ++ dualSegs F)).length := by omega
  rw [hcat, posOf_append_right_of hA, rd.posOf_den_segSel_of_single P ev l0 _ ms h1 hl hidx,
    rd.posOf_den_segSel_of_single P ev _ (dualSegs F) _ hD (by rw [hdl, hmD]) (by rw [hdl]; exact hk)]
  have htake : (F ++ (S ++ dualSegs F)).take (F.length + S.length + k) = F ++ (S ++ (dualSegs F).take k) := by
    rw [Nat.add_assoc, List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left,
      List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left]
  have hget : (F ++ (S ++ dualSegs F)).getD (F.length + S.length + k) default = (dualSegs F).getD k default := by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, Nat.add_assoc,
      List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_append_right (by omega),
      Nat.add_sub_cancel_left]
  have hms : ms.getD (F.length + S.length + k) .one = (ms.drop (F.length + S.length)).getD k .one := by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]
  rw [htake, hget, hms, segDecoWord_append, segDecoWord_append, List.map_append, List.map_append, List.map_append,
    List.map_append, rd.after_append, rd.after_append, hS]

end MemberReading

end StripDiag

/-! ## The typing of the value of a strip -/

section StripTyped

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] (T : LiftedLetters RT R₀.letters H)
  (lo : Letter → Fin R₀.letters)
  (st : ℕ × ℕ → H × Fin R₀.letters) (tw : ℕ → H) (P : DecoProgram)

/-- The selection of a list of segments under members is the concatenation of their references. -/
alias segSel_eq_catSels := SymPlGH.Record.Direct.segSel_eq_pairs

/-- The letters of the selection of a list of segments are the letters of its segments. -/
theorem decoSelLetters_segSel_pairs {G : Type} :
    ∀ (l : List (ℕ × Bool × Bool × ℕ)) (ms : List G), l.length = ms.length →
    decoSelLetters lo P (segSel (R := R₀) l ms) = segsLetters lo P (segPairs l)
  | [], [], _ => rfl
  | s :: l, m :: ms, h => by
      have ih := decoSelLetters_segSel_pairs l ms (by simpa using h)
      simp only [segSel, List.zipWith_cons_cons, catSels, decoSelLetters] at ih ⊢
      rw [ih]
      rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

/-- **The value of a strip is typed at a lift** (Lemmas 14.24 and 14.37) when its target is typed there segment by
segment under the twists of the members, the letters of the source not moving the lift: the far segments as the first
segments of the target, the dual segments as its last segments. -/
theorem typedSelH_strip {F S : List (ℕ × Bool × Bool × ℕ)} (hs : List H)
    (hlen : hs.length = (F ++ (S ++ dualSegs F)).length) (hS : wordPerm T.σ (segsLetters lo P (segPairs S)) = 1)
    (l0 : H) (hty : ∀ i < hs.length,
      SegTyped T lo st tw P (segPairs (F ++ (S ++ dualSegs F))) l0 i (hs.getD i 1)) :
    TypedSelH T lo st tw P (DecoSel.cat (segSel (R := R₀) F (hs.take F.length))
      (segSel (dualSegs F) (hs.drop (F.length + S.length)))) l0 := by
  have hdl : (dualSegs F).length = F.length := by simp [dualSegs]
  have hT : (F ++ (S ++ dualSegs F)).length = F.length + (S.length + F.length) := by simp [dualSegs]
  have hmF : (hs.take F.length).length = F.length := by
    rw [List.length_take]; omega
  have hmD : (hs.drop (F.length + S.length)).length = F.length := by
    rw [List.length_drop]; omega
  refine ⟨?_, ?_⟩
  · rw [segSel_eq_catSels, typedSelH_segs T lo st tw P _ _ _ (by simp [segPairs, hmF])]
    intro i hi
    have hiF : i < F.length := by simpa [segPairs] using hi
    have h := hty i (by omega)
    simp only [SegTyped] at h ⊢
    have e1 : (segPairs (F ++ (S ++ dualSegs F))).getD i (0, false) = (segPairs F).getD i (0, false) := by
      simp only [segPairs, List.map_append, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left (by simpa using hiF)]
    have e2 : (segPairs (F ++ (S ++ dualSegs F))).take i = (segPairs F).take i := by
      simp only [segPairs, List.map_append]
      exact List.take_append_of_le_length (by simp only [List.length_map]; omega)
    have e3 : (hs.take F.length).getD i 1 = hs.getD i 1 := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hiF]
    rw [e1, e2] at h
    rw [e3]
    exact h
  · rw [decoSelLetters_segSel_pairs lo P F _ hmF.symm, segSel_eq_catSels,
      typedSelH_segs T lo st tw P _ _ _ (by simp [segPairs, hmD, hdl])]
    intro k hk
    have hkF : k < F.length := by simpa [segPairs, hdl] using hk
    have h := hty (F.length + S.length + k) (by omega)
    simp only [SegTyped] at h ⊢
    have e1 : (segPairs (F ++ (S ++ dualSegs F))).getD (F.length + S.length + k) (0, false) =
        (segPairs (dualSegs F)).getD k (0, false) := by
      simp only [segPairs, List.map_append, List.getD_eq_getElem?_getD]
      rw [Nat.add_assoc, List.getElem?_append_right (by simp only [List.length_map]; omega), List.length_map,
        Nat.add_sub_cancel_left, List.getElem?_append_right (by simp), List.length_map, Nat.add_sub_cancel_left]
    have e2 : (segPairs (F ++ (S ++ dualSegs F))).take (F.length + S.length + k) =
        segPairs F ++ (segPairs S ++ (segPairs (dualSegs F)).take k) := by
      simp only [segPairs, List.map_append]
      rw [Nat.add_assoc, List.take_append, List.take_of_length_le (by simp), List.length_map,
        Nat.add_sub_cancel_left, List.take_append, List.take_of_length_le (by simp), List.length_map,
        Nat.add_sub_cancel_left]
    have e3 : (hs.drop (F.length + S.length)).getD k 1 = hs.getD (F.length + S.length + k) 1 := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]
    rw [e1, e2, segsLetters_append, segsLetters_append, wordPerm_append, wordPerm_append, hS, mul_one] at h
    rw [e3, ← mul_assoc]
    exact h

end StripTyped

/-! ## Selections of segments and the typed gates -/

section Gates

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L}

/-- The read letters of an expression retyped at its target are its read letters. -/
theorem readLetters_castTargetR {n : ℕ} {S : CouponSignature n} {u v v' : List (Fin n)} (h : v = v')
    (e : OExpr S u v) : Expr.readLetters (castTarget h e) = Expr.readLetters e := by
  subst h
  rfl

variable {H : Type} [Group H] (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters) (P : DecoProgram)

/-- The letters of the pairs of a list of segments are the letters of its decorated word. -/
theorem segsLetters_segPairsW (l : List (ℕ × Bool × Bool × ℕ)) :
    segsLetters lo P (segPairs l) = ((segDecoWord P l).map Prod.fst).map lo := by
  induction l with
  | nil => rfl
  | cons s l ih =>
      rw [show segPairs (s :: l) = (s.1, s.2.1) :: segPairs l from rfl, segsLetters_cons, ih, segDecoWord_cons,
        List.map_append, List.map_append]

variable {T} {leg : List (Fin R₀.letters) → Prop} {good : Fin R₀.letters → Prop} {lineT : Fin RT.letters → Bool}
  {ℓ₀T : Fin RT.letters} {far dualL : Fin R₀.letters → Fin R₀.letters}
  {nextPort : Fin R₀.letters → List (Fin R₀.letters) → List (Fin R₀.letters)}
  {gate : ∀ (a : Fin R₀.letters) (Q : List (Fin R₀.letters)),
    OExpr R₀.signature Q ([far a] ++ (nextPort a Q ++ [dualL a]))}
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}

/-- **The typed gates have no readers** when the gates have none: at a matched pair the typed image of a gate, at any
other pair the cup extension of the port. -/
theorem readSlots_typedGate (laws : TypedGateLaws T leg good lineT far dualL nextPort gate) (I : T.CouponImage mat)
    (hgR : ∀ a Q, readSlots (gate a Q) = []) (a' : Fin RT.letters) (Q' : List (Fin RT.letters)) :
    readSlots (typedGate T leg good lineT ℓ₀T far dualL nextPort gate laws I a' Q') = [] := by
  unfold typedGate
  split
  · exact (readSlots_castSourceO _ _).trans ((readSlots_castTargetO _ _).trans
      ((readSlots_typedImage _ _ _ _).trans (hgR _ _)))
  · refine (readSlots_castTargetO _ _).trans ?_
    unfold cupGate datumCupE
    simp only [readSlots_castSource, readSlots_castTarget, readSlots, List.map_nil, List.nil_append]

end Gates

end SymPlGH.Record.Direct
