module

public import SymPlGH.Even.Direct.Elim.ElimEntryOwner
public import SymPlGH.Even.Direct.Elim.ElimReads
public import SymPlGH.Even.Direct.Typed.TypedRecipeCoupons
public import SymPlGH.Even.Direct.TD.TDCarriedTypedLists

/-!
# The atoms of a recipe have the lifts of their variables

Lemmas 14.34, 14.36 and 14.37, at the lifts of Lemma 13.25.

The reader of the letter `j` of a selected word read at the right lift `ρ'` sits at the left lift of the word from `j`
on (`getElem?_selectLifts`), so a block of selected readers in the variables of an expression gives the lifts of the
readers of a segment list read from the left lift of the word (`annotLifts_carriedAtL_block`). An occurrence reads its
source and target so (`annotLifts_occExpr`); a decoder reads its target but the leg beside the identity of the leg, at
the left lift of the leg (`annotLifts_decoderExpr`). The readers of the fresh pieces of a table read their letters at
the left lift of the word from the offset of the piece on (`varLifts_freshRead`), the offset of the fresh segment
reading the same letter (`annotLifts_freshCarriedL`). The reader of a cut of a cap reads its letter at the left lift of
the letter and the suffix (`varLifts_cutCap_some`), the lift after the prefix of the word (`annotLifts_cap`).
By induction on the recipe the carried positions of a recipe at a right lift have the lifts of their variables
(`annotLifts_passCarriedLL`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.EvenProg
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

section Blocks

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {X : CompressedExpansion R₀.signature} {ws : WordProgram} {P : DecoProgram}

/-- **Entries read at the lifts of their variables have the lifts of their variables.** -/
theorem annotLifts_of_getElem {c : CExpr R₀.signature} {ρ : H} {offV : ℕ}
    {es : List ((AccTerm × (ℕ × ℕ × Bool) × ℕ) × H)}
    (h : ∀ p ∈ es, ∀ t' : DecoLetter, decoWordAt P p.1.2.1.1 p.1.2.1.2.2 = [t'] → p.1.2.1.2.1 = 0 ∧
      ∃ i, p.1.2.2 = offV + i ∧ (varLifts T X ws c ρ)[i]? = some (some (X.letterOf t'.1), p.2)) :
    AnnotLifts T X ws P c ρ offV es := by
  intro p hp t' ht'
  obtain ⟨h0, i, he, hi⟩ := h p hp t' ht'
  have hlt : i < (varLifts T X ws c ρ).length := (List.getElem?_eq_some_iff.mp hi).1
  rw [length_varLifts, length_liftVarKinds] at hlt
  refine ⟨h0, i, hlt, he, fun a l hal => ?_⟩
  rw [hi] at hal
  simp only [Option.some.injEq, Prod.mk.injEq] at hal
  obtain ⟨rfl, rfl⟩ := hal
  rfl

variable (T) in
/-- **The reader of the letter `j` of a selected word read at `ρ'`** sits at the left lift of the word from `j` on. -/
theorem getElem?_selectLifts (w : List (Fin R₀.letters)) (ρ' : H) {j : ℕ} {a : Fin R₀.letters}
    (hj : w[j]? = some a) :
    ((selectOffsets T w).map fun x => (x.1, x.2 * ρ'))[j]? = some (some a, leftLift T.σ (w.drop j) ρ') := by
  obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp hj
  have hd : w.drop j = a :: w.drop (j + 1) := by rw [List.drop_eq_getElem_cons hlt, hget]
  rw [List.getElem?_map, selectOffsets_drop T w j a _ hd, hd]
  rfl

/-- **A block of selected readers in the variables of an expression**: the readers of the word `w` read at `ρ'`
after the variables `A`. -/
theorem selectBlock_get {c : CExpr R₀.signature} {ρ ρ' : H} (A B : List (Option (Fin R₀.letters) × H))
    (w : List (Fin R₀.letters))
    (hV : varLifts T X ws c ρ = A ++ ((selectOffsets T w).map fun x => (x.1, x.2 * ρ')) ++ B) :
    ∀ j < w.length, A.length + 0 + j < nVars c ∧ ∀ a, w[j]? = some a →
      (varLifts T X ws c ρ)[A.length + 0 + j]? = some (some a, leftLift T.σ (w.drop j) ρ') := by
  intro j hj
  have hn : nVars c = (varLifts T X ws c ρ).length := by rw [length_varLifts, length_liftVarKinds]
  refine ⟨?_, fun a ha => ?_⟩
  · rw [hn, hV]
    simp only [List.length_append, List.length_map, length_selectOffsets]
    omega
  · rw [hV, List.append_assoc, Nat.add_zero, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_append_left (by simp only [List.length_map, length_selectOffsets]; exact hj)]
    exact getElem?_selectLifts T w ρ' ha

/-- **The variables of an occurrence**: the readers of its input, the occurrence, the readers of its output. -/
theorem varLifts_occExpr (k : Fin R₀.signature.coupons) (ρ : H) :
    varLifts T X ws (occExpr k) ρ = ((selectOffsets T (R₀.signature.input k)).map fun x => (x.1, x.2 * ρ)) ++
      ([(none, ρ)] ++ ((selectOffsets T (R₀.signature.output k)).map fun x => (x.1, x.2 * ρ))) := by
  simp [varLifts, occExpr, CExpr.liftOffsets]

/-- **The variables of a decoder**: the readers of its input, the occurrence, the readers of its output but the last
letter at the left lift of the leg. -/
theorem varLifts_decoderExpr (k : Fin R₀.signature.coupons) (r : ℕ) (ρ : H) :
    varLifts T X ws (decoderExpr k r) ρ = ((selectOffsets T (R₀.signature.input k)).map fun x => (x.1, x.2 * ρ)) ++
      ([(none, ρ)] ++ ((selectOffsets T (R₀.signature.output k).dropLast).map fun x =>
        (x.1, x.2 * leftLift T.σ ((portWordAt ws (r, false)).map X.letterOf) ρ))) := by
  simp [varLifts, decoderExpr, CExpr.liftOffsets, outLettersC, leftLift, mul_assoc]


/-- **The reader of a cut of a cap** reads the letter of the cut at the left lift of the letter and the suffix. -/
theorem varLifts_cutCap_some (letter : ℕ × Bool → Fin R₀.letters) (A' : ℕ) (ρ : H) :
    ∀ (ts : List (ℕ × ℕ × ℕ)) (i : ℕ) (t : ℕ × ℕ × ℕ), ts[i]? = some t →
      (varLifts T X ws (cutCap letter A' ts) ρ)[i]? = some (some (letter (t.2.1, false)),
        leftLift T.σ (letter (t.2.1, false) :: (portWordAt ws (t.2.2, false)).map X.letterOf) ρ)
  | [], _, _, h => by simp at h
  | t₀ :: ts, i, t, h => by
      have hl : varLifts T X ws (cutLayer (S := R₀.signature) (letter (t₀.2.1, false)) A' t₀) ρ =
          [(some (letter (t₀.2.1, false)),
            leftLift T.σ (letter (t₀.2.1, false) :: (portWordAt ws (t₀.2.2, false)).map X.letterOf) ρ)] := by
        rw [cutLayer, varLifts_tensor, varLifts_readPiece]
        simp [varLifts, CExpr.liftOffsets]
      rw [cutCap, varLifts_comp, hl]
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at h
          subst h
          rfl
      | succ i =>
          rw [List.getElem?_cons_succ] at h
          rw [List.singleton_append, List.getElem?_cons_succ]
          exact varLifts_cutCap_some letter A' ρ ts i t h


/-- **The readers of the fresh pieces of a word** (Lemma 14.34): the reader of the `i`-th fresh
piece reads the letter at
its offset `k` in the word of the pieces, at the left lift of the word from `k` on. -/
theorem varLifts_freshRead (rl : Letter → Fin R₀.letters) (hrl : ∀ a, rl a = X.letterOf a) (ρ : H) :
    ∀ (fl : List Bool) (ps : List ℕ) (r : CExpr R₀.signature), fl.length = ps.length →
      (∀ j c, ps[j]? = some c → fl.getD j false = true → (ws.word c).length = 1) →
      tensorList (List.zipWith (freshPiece rl ws) fl ps) = some r →
      ∀ i k : ℕ, (freshOffsets (ps.map fun c => (ws.word c).length) fl 0)[i]? = some k →
        ∃ a, ((ps.flatMap ws.word).map X.letterOf)[k]? = some a ∧
          (varLifts T X ws r ρ)[i]? = some (some a, leftLift T.σ (((ps.flatMap ws.word).map X.letterOf).drop k) ρ)
  | [], [], _, _, _, h, _, _, _ => by simp [tensorList] at h
  | [b], [c], r, _, h1, h, i, k, hik => by
      have h' : tensorList (List.zipWith (freshPiece (S := R₀.signature) rl ws) [b] [c]) =
          some (freshPiece rl ws b c) := rfl
      rw [h', Option.some.injEq] at h
      subst h
      cases b
      · have e : freshOffsets ([c].map fun c => (ws.word c).length) [false] 0 = [] := rfl
        rw [e, List.getElem?_nil] at hik
        exact absurd hik (by simp)
      · obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp (h1 0 c rfl rfl)
        have e : freshOffsets ([c].map fun c => (ws.word c).length) [true] 0 = [0] := rfl
        rw [e] at hik
        rcases i with _ | i
        · simp only [List.getElem?_cons_zero, Option.some.injEq] at hik
          subst hik
          refine ⟨X.letterOf x, by simp [hx], ?_⟩
          simp [freshPiece, varLifts, CExpr.liftOffsets, hx, hrl, leftLift]
        · simp at hik
  | b :: b' :: fl, c :: c' :: ps, r, hl, h1, h, i, k, hik => by
      rw [List.zipWith_cons_cons, tensorList_cons_of_ne_nil _ (by simp)] at h
      obtain ⟨r', hr', rfl⟩ := Option.map_eq_some_iff.mp h
      have h1' : ∀ j c₀, (c' :: ps)[j]? = some c₀ → (b' :: fl).getD j false = true → (ws.word c₀).length = 1 :=
        fun j c₀ hj hb => h1 (j + 1) c₀ (by simpa using hj) (by simpa using hb)
      have hout := outLettersC_tensorFresh X ws rl hrl (b' :: fl) (c' :: ps) (by simpa using hl) h1' r' hr'
      have ih := varLifts_freshRead rl hrl ρ (b' :: fl) (c' :: ps) r' (by simpa using hl) h1' hr'
      have hW : ((c :: c' :: ps).flatMap ws.word).map X.letterOf =
          (ws.word c).map X.letterOf ++ ((c' :: ps).flatMap ws.word).map X.letterOf := by
        rw [List.flatMap_cons, List.map_append]
      rw [List.map_cons, freshOffsets_cons] at hik
      rw [varLifts_tensor, hout, hW]
      cases b
      · have hv0 : varLifts T X ws (freshPiece (S := R₀.signature) rl ws false c)
            (leftLift T.σ (((c' :: ps).flatMap ws.word).map X.letterOf) ρ) = [] := by
          simp [freshPiece, varLifts, CExpr.liftOffsets]
        rw [hv0, List.nil_append]
        simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append, List.getElem?_map] at hik
        obtain ⟨k', hk', rfl⟩ := Option.map_eq_some_iff.mp hik
        obtain ⟨a, ha, hv⟩ := ih i k' hk'
        have hlen : ((ws.word c).map X.letterOf).length = (ws.word c).length := List.length_map _
        refine ⟨a, ?_, ?_⟩
        · rw [List.getElem?_append_right (by omega), hlen, Nat.add_sub_cancel]
          exact ha
        · rw [hv, show k' + (ws.word c).length = ((ws.word c).map X.letterOf).length + k' by omega,
            List.drop_length_add_append]
      · obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp (h1 0 c rfl rfl)
        have hv0 : varLifts T X ws (freshPiece (S := R₀.signature) rl ws true c)
            (leftLift T.σ (((c' :: ps).flatMap ws.word).map X.letterOf) ρ) =
            [(some (X.letterOf x), leftLift T.σ (X.letterOf x :: ((c' :: ps).flatMap ws.word).map X.letterOf) ρ)] := by
          simp [freshPiece, varLifts, CExpr.liftOffsets, hx, hrl, leftLift, mul_assoc]
        rw [hv0, hx]
        rcases i with _ | i
        · simp only [↓reduceIte, List.singleton_append, List.getElem?_cons_zero, Option.some.injEq] at hik
          subst hik
          exact ⟨X.letterOf x, rfl, rfl⟩
        · simp only [↓reduceIte, List.singleton_append, List.getElem?_cons_succ, List.getElem?_map] at hik
          obtain ⟨k', hk', rfl⟩ := Option.map_eq_some_iff.mp hik
          obtain ⟨a, ha, hv⟩ := ih i k' hk'
          refine ⟨a, ?_, ?_⟩
          · rw [hx]
            simp only [List.map_cons, List.map_nil, List.singleton_append, List.length_singleton,
              List.getElem?_cons_succ]
            exact ha
          · rw [List.singleton_append, List.getElem?_cons_succ, hv, hx]
            simp
  | [], _ :: _, _, hl, _, _, _, _, _ => absurd hl (by simp)
  | _ :: _, [], _, hl, _, _, _, _, _ => absurd hl (by simp)
  | [_], _ :: _ :: _, _, hl, _, _, _, _, _ => absurd hl (by simp)
  | _ :: _ :: _, [_], _, hl, _, _, _, _, _ => absurd hl (by simp)


omit [Group H] in
/-- The decorated word of a segment list has the letters of its segments. -/
theorem length_segDecoWord_sum (l : List (ℕ × Bool × Bool × ℕ)) :
    (segDecoWord P l).length = (l.map fun σ => P.len σ.1).sum := by
  simp [segDecoWord, List.length_flatten, Function.comp_def]

omit [Group H] in
/-- **The decorated word of a segment list split at a segment `j`**: the segments before, the word of `j`, the
segments after. -/
theorem segDecoWord_split (l : List (ℕ × Bool × Bool × ℕ)) {j : ℕ} (hj : j < l.length) :
    segDecoWord P l = segDecoWord P (l.take j) ++
      (decoWordAt P (l.getD j (0, false, false, 0)).1 (l.getD j (0, false, false, 0)).2.1 ++
        segDecoWord P (l.drop (j + 1))) := by
  have e : segDecoWord P l = segDecoWord P (l.take j) ++ segDecoWord P (l.drop j) := by
    rw [← segDecoWord_append, List.take_append_drop]
  rw [e, List.drop_eq_getElem_cons hj, List.getD_eq_getElem _ _ hj]
  rfl

end Blocks

section Atoms

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {tl : Letter → H → Letter} {loT : Letter → Fin RT.letters} {A : H → Matrix RT.Reg RT.Reg L.K}
  {act : H → RT.Perms → RT.Perms} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} {hτ : SlotTwist T A act R₀.readerCount hreaders τ}
  {pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H} {D₀ : DecoReading R₀}
  {untyped : Fin RT.letters → Fin R₀.letters} {hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a}
  {P : DecoProgram} {κ : ℕ → H}

local notation "𝓡" => rdTD T X.letterOf tl loT hτ pv D₀ untyped hcount P κ

/-- **The readers of a segment list read from the left lift of a block of selected readers** have the lifts of their
variables. -/
theorem annotLifts_carriedAtL_block {c : CExpr R₀.signature} {ρ ρ' : H} (offV : ℕ)
    (V B : List (Option (Fin R₀.letters) × H)) (w : List (Fin R₀.letters))
    (hV : varLifts T X ws c ρ = V ++ ((selectOffsets T w).map fun x => (x.1, x.2 * ρ')) ++ B)
    (l : List (ℕ × Bool × Bool × ℕ)) (ms : List AccTerm) (hw : w = segsLetters X.letterOf P (segPairs l)) :
    AnnotLifts T X ws P c ρ offV ((𝓡).carriedAtL P (leftLift T.σ w ρ' : H) (offV + V.length) l ms) :=
  annotLifts_carriedAtL (c := c) (ρ := ρ) (ρ' := ρ') offV V.length _ l ms w 0 rfl hw
    (selectBlock_get V B w hV)

/-- **An occurrence reads its source and its target at the left lifts of its input and its output**, its target
readers after its input readers and the occurrence. -/
theorem annotLifts_occExpr (k : Fin R₀.signature.coupons) (ρ : H) (offV : ℕ) (ls lt : List (ℕ × Bool × Bool × ℕ))
    (ms mt : List AccTerm) (hs : R₀.signature.input k = segsLetters X.letterOf P (segPairs ls))
    (ht : R₀.signature.output k = segsLetters X.letterOf P (segPairs lt)) :
    AnnotLifts T X ws P (occExpr k) ρ offV
      ((𝓡).carriedAtL P (leftLift T.σ (R₀.signature.input k) ρ : H) offV ls ms ++
        (𝓡).carriedAtL P (leftLift T.σ (R₀.signature.output k) ρ : H)
          (offV + (R₀.signature.input k).length + 1) lt mt) := by
  refine annotLifts_append
    (annotLifts_carriedAtL_block offV []
      ([(none, ρ)] ++ ((selectOffsets T (R₀.signature.output k)).map fun x => (x.1, x.2 * ρ)))
      (R₀.signature.input k) (by rw [varLifts_occExpr, List.nil_append]) ls ms hs) ?_
  have e : offV + (R₀.signature.input k).length + 1 =
      offV + (((selectOffsets T (R₀.signature.input k)).map fun x : Option (Fin R₀.letters) × H =>
        (x.1, x.2 * ρ)) ++ [(none, ρ)]).length := by
    simp only [List.length_append, List.length_map, length_selectOffsets, List.length_singleton, Nat.add_assoc]
  rw [e]
  exact annotLifts_carriedAtL_block offV
    (((selectOffsets T (R₀.signature.input k)).map fun x => (x.1, x.2 * ρ)) ++ [(none, ρ)]) []
    (R₀.signature.output k) (by rw [varLifts_occExpr, List.append_nil, List.append_assoc]) lt mt ht

/-- **A decoder reads its source at the left lift of its input and its target but the leg at the left lift of its
output** (Lemma 14.37), the letters but the last read beside the identity of the leg. -/
theorem annotLifts_decoderExpr (k : Fin R₀.signature.coupons) (r : ℕ) (ρ : H) (offV : ℕ)
    (ls lt : List (ℕ × Bool × Bool × ℕ)) (ms mt : List AccTerm)
    (hs : R₀.signature.input k = segsLetters X.letterOf P (segPairs ls))
    (ht : (R₀.signature.output k).dropLast = segsLetters X.letterOf P (segPairs lt))
    (hleg : (R₀.signature.output k).dropLast ++ (portWordAt ws (r, false)).map X.letterOf = R₀.signature.output k) :
    AnnotLifts T X ws P (decoderExpr k r) ρ offV
      ((𝓡).carriedAtL P (leftLift T.σ (R₀.signature.input k) ρ : H) offV ls ms ++
        (𝓡).carriedAtL P (leftLift T.σ (R₀.signature.output k) ρ : H)
          (offV + (R₀.signature.input k).length + 1) lt mt) := by
  refine annotLifts_append
    (annotLifts_carriedAtL_block offV []
      ([(none, ρ)] ++ ((selectOffsets T (R₀.signature.output k).dropLast).map fun x =>
        (x.1, x.2 * leftLift T.σ ((portWordAt ws (r, false)).map X.letterOf) ρ)))
      (R₀.signature.input k) (by rw [varLifts_decoderExpr, List.nil_append]) ls ms hs) ?_
  have e : offV + (R₀.signature.input k).length + 1 =
      offV + (((selectOffsets T (R₀.signature.input k)).map fun x : Option (Fin R₀.letters) × H =>
        (x.1, x.2 * ρ)) ++ [(none, ρ)]).length := by
    simp only [List.length_append, List.length_map, length_selectOffsets, List.length_singleton, Nat.add_assoc]
  have e2 : (leftLift T.σ (R₀.signature.output k) ρ : H) = leftLift T.σ (R₀.signature.output k).dropLast
      (leftLift T.σ ((portWordAt ws (r, false)).map X.letterOf) ρ) := by
    rw [← leftLift_append, hleg]
  rw [e, e2]
  exact annotLifts_carriedAtL_block offV
    (((selectOffsets T (R₀.signature.input k)).map fun x => (x.1, x.2 * ρ)) ++ [(none, ρ)]) []
    (R₀.signature.output k).dropLast (by rw [varLifts_decoderExpr, List.append_nil, List.append_assoc]) lt mt ht


variable (NT : NodeTables R₀.signature) in
/-- **The readers of the cuts of a cap have the lifts of their variables** (Lemma 14.34): the reader of a
cut reads its letter at the left lift of the letter and the suffix, the lift after the prefix of the word read from
the left lift of the word. -/
theorem annotLifts_cap (hws : ∀ a, (P.word a).map Prod.fst = ws.word a)
    (hrl : ∀ a, NT.readLetter a = X.letterOf a) (cuts : List (ℕ × ℕ × ℕ × ℕ)) (W : ℕ)
    (segsW : List (ℕ × Bool × Bool × ℕ)) (hW : segDecoWord P segsW = P.word W)
    (hcut : ∀ c ∈ cuts, c.1 < segsW.length ∧ segDecoWord P (segsW.take c.1) = P.word c.2.1 ∧
      segDecoWord P [segsW.getD c.1 (0, false, false, 0)] = P.word c.2.2.1 ∧
      segDecoWord P (segsW.drop (c.1 + 1)) = P.word c.2.2.2 ∧ (P.word c.2.2.1).length = 1)
    (A' : ℕ) (ρ l0 : H) (hl0 : l0 = leftLift T.σ ((ws.word W).map X.letterOf) ρ) (offV : ℕ) (ms : List AccTerm) :
    AnnotLifts T X ws P (cutCap (readLetterAt NT ws) A' (cuts.map Prod.snd)) ρ offV
      (cuts.zipIdx.map fun ci =>
        (((ms.drop segsW.length).getD ci.1.1 .one,
          ((segsW.getD ci.1.1 (0, false, false, 0)).1, 0, (segsW.getD ci.1.1 (0, false, false, 0)).2.1),
          offV + ci.2),
          (𝓡).after l0 (((segDecoWord P (segsW.take ci.1.1)).map Prod.fst).map X.letterOf))) := by
  refine annotLifts_of_getElem fun p hp t' ht' => ?_
  obtain ⟨ci, hci, rfl⟩ := List.mem_map.mp hp
  refine ⟨rfl, ci.2, rfl, ?_⟩
  have hget : cuts[ci.2]? = some ci.1 := List.mem_zipIdx_iff_getElem?.mp hci
  obtain ⟨hlt, hpre, hlet, hsuf, -⟩ := hcut ci.1 (List.mem_of_getElem? hget)
  have hts : (cuts.map Prod.snd)[ci.2]? = some ci.1.2 := by rw [List.getElem?_map, hget]; rfl
  rw [varLifts_cutCap_some _ _ ρ _ _ _ hts]
  dsimp only at ht'
  have hlw : P.word ci.1.2.2.1 = [t'] := by
    rw [← hlet, ← ht']
    simp [segDecoWord]
  have hwl : ws.word ci.1.2.2.1 = [t'.1] := by rw [← hws, hlw]; rfl
  have hrd : readLetterAt NT ws (ci.1.2.2.1, false) = X.letterOf t'.1 := by
    simp [readLetterAt, portWordAt, hwl, hrl]
  have hsplit : segsW = segsW.take ci.1.1 ++ [segsW.getD ci.1.1 (0, false, false, 0)] ++ segsW.drop (ci.1.1 + 1) := by
    rw [List.getD_eq_getElem _ _ hlt, List.append_assoc, List.singleton_append, ← List.drop_eq_getElem_cons hlt,
      List.take_append_drop]
  have hword : ws.word W = ws.word ci.1.2.1 ++ ([t'.1] ++ ws.word ci.1.2.2.2) := by
    rw [← hws, ← hW, hsplit, segDecoWord_append, segDecoWord_append, hpre, hlet, hsuf, hlw, ← hws, ← hws]
    simp
  rw [hrd, after_rdTD T X.letterOf tl loT hτ pv D₀ untyped hcount P κ, hl0, hword, hpre, hws, List.map_append,
    wordPerm_mul_leftLift_append]
  simp [portWordAt]


/-- **The readers of the fresh segments of a table have the lifts of their variables** (Lemma 14.34): the
`i`-th fresh segment, at the offset of the `i`-th fresh piece of its word, is read by the reader of that piece, at
the left lift of the word from that offset on, the lift after the segments before it. -/
theorem annotLifts_freshCarriedL {c : CExpr R₀.signature} {ρ : H} (offV i₀ : ℕ)
    (rl : Letter → Fin R₀.letters) (hrl : ∀ a, rl a = X.letterOf a)
    (fl : List Bool) (ps : List ℕ) (r : CExpr R₀.signature) (hfl : fl.length = ps.length)
    (h1 : ∀ j c, ps[j]? = some c → fl.getD j false = true → (ws.word c).length = 1)
    (hr : tensorList (List.zipWith (freshPiece rl ws) fl ps) = some r)
    (hvar : ∀ i x, (varLifts T X ws r ρ)[i]? = some x → (varLifts T X ws c ρ)[i₀ + i]? = some x)
    (segsT : List (ℕ × Bool × Bool × ℕ)) (msT : List AccTerm) (flS : List Bool) (hlen : segsT.length = msT.length)
    (hoff : freshOffsets (ps.map fun c => (ws.word c).length) fl 0 =
      freshOffsets (segsT.map fun σ => P.len σ.1) flS 0)
    (hW : (ps.flatMap ws.word).map X.letterOf = ((segDecoWord P segsT).map Prod.fst).map X.letterOf)
    (l0 : H) (hl0 : l0 = leftLift T.σ ((ps.flatMap ws.word).map X.letterOf) ρ) :
    AnnotLifts T X ws P c ρ offV ((𝓡).freshCarriedL P l0 (offV + i₀) segsT msT fun j => flS.getD j false) := by
  refine annotLifts_of_getElem fun p hp t' ht' => ?_
  rw [freshCarriedL_eq_td (T := T) (lo := X.letterOf) (tl := tl) (loT := loT) (hτ := hτ) (pv := pv) (D₀ := D₀)
    (untyped := untyped) (hcount := hcount) (P := P) (κ := κ)] at hp
  obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp hp
  have hmin : min segsT.length msT.length = segsT.length := by rw [← hlen, Nat.min_self]
  set j := ((List.range (min segsT.length msT.length)).filter fun j => flS.getD j false)[i] with hjdef
  have hjm := List.getElem_mem hi
  rw [List.mem_filter, List.mem_range] at hjm
  have hj : j < segsT.length := hmin ▸ hjm.1
  have hfe : ((List.range segsT.length).filter fun j => flS.getD j false) =
      (List.range (min segsT.length msT.length)).filter fun j => flS.getD j false := by rw [hmin]
  have hk : (freshOffsets (segsT.map fun σ => P.len σ.1) flS 0)[i]? =
      some (((segsT.map fun σ => P.len σ.1).take j).sum) := by
    rw [freshOffsets_eq_range, List.getElem?_map, List.length_map, hfe, List.getElem?_eq_getElem hi]
    simp [hjdef]
  obtain ⟨a, ha, hv⟩ := varLifts_freshRead rl hrl ρ fl ps r hfl h1 hr i _ (by rw [hoff]; exact hk)
  refine ⟨rfl, i₀ + i, by simp only; omega, ?_⟩
  rw [hvar _ _ hv]
  dsimp only at ht'
  have hWs : (ps.flatMap ws.word).map X.letterOf = ((segDecoWord P (segsT.take j)).map Prod.fst).map X.letterOf ++
      (X.letterOf t'.1 :: ((segDecoWord P (segsT.drop (j + 1))).map Prod.fst).map X.letterOf) := by
    rw [hW, segDecoWord_split segsT hj, ht']
    simp
  have hk' : ((segsT.map fun σ => P.len σ.1).take j).sum =
      (((segDecoWord P (segsT.take j)).map Prod.fst).map X.letterOf).length := by
    rw [List.length_map, List.length_map, length_segDecoWord_sum, List.map_take]
  rw [hWs, hk', List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero,
    Option.some.injEq] at ha
  subst ha
  rw [hWs, hk', List.drop_left, after_rdTD T X.letterOf tl loT hτ pv D₀ untyped hcount P κ, hl0, hWs,
    wordPerm_mul_leftLift_append]

end Atoms

section Recipes

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {tl : Letter → H → Letter} {loT : Letter → Fin RT.letters} {A : H → Matrix RT.Reg RT.Reg L.K}
  {act : H → RT.Perms → RT.Perms} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} {hτ : SlotTwist T A act R₀.readerCount hreaders τ}
  {pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H} {D₀ : DecoReading R₀}
  {untyped : Fin RT.letters → Fin R₀.letters} {hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a}
  {P : DecoProgram} {κ : ℕ → H}
  (NT : NodeTables R₀.signature) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))
  (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (cw cv : ℕ → List AccTerm) (pl : H → ℕ × Bool → H)
  (tabV : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R₀ AccTerm)) (rail : Letter → Bool)
  (carries : Fin R₀.signature.coupons → Bool)
  (TableOK : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R₀ AccTerm) → Prop)

local notation "𝓡" => rdTD T X.letterOf tl loT hτ pv D₀ untyped hcount P κ

variable (hws : ∀ a, (P.word a).map Prod.fst = ws.word a) (hrl : ∀ a, NT.readLetter a = X.letterOf a)
  (hpl : ∀ (ρ : H) (a : ℕ), pl ρ (a, false) = leftLift T.σ ((ws.word a).map X.letterOf) ρ)
  (hsl : ∀ l : List (ℕ × Bool × Bool × ℕ),
    segsLetters X.letterOf P (segPairs l) = ((segDecoWord P l).map Prod.fst).map X.letterOf)

omit [Fintype H] in
/-- **A table of list `1` reading no fresh piece reads no fresh segment**: a fresh segment gives a fresh piece at its
offset. -/
theorem freshReadOf_isSome {l s t : ℕ} (hfa : FreshAligned NT ws P segs l s t) {j : ℕ} (hj : j < (segs t).length)
    (hf : segFresh NT segs l s t j = true) : (freshReadOf NT ws l s t).isSome := by
  have hne : freshOffsets ((segs t).map fun σ => P.len σ.1) (segFlags NT segs l s t) 0 ≠ [] := by
    rw [freshOffsets_eq_range, List.length_map]
    refine List.ne_nil_of_mem (List.mem_map_of_mem (List.mem_filter.mpr ⟨List.mem_range.mpr hj, hf⟩))
  rw [← hfa.offsets, freshOffsets_eq_range, List.length_map, ne_eq, List.map_eq_nil_iff] at hne
  obtain ⟨j', hj'⟩ := List.exists_mem_of_ne_nil _ hne
  rw [List.mem_filter, List.mem_range] at hj'
  have hlt : j' < (pieceFlags NT ws l s t).length := by rw [hfa.flags]; exact hj'.1
  have hany : (pieceFlags NT ws l s t).any id = true := by
    refine List.any_eq_true.mpr ⟨_, List.getElem_mem hlt, ?_⟩
    have := hj'.2
    rw [List.getD_eq_getElem _ _ hlt] at this
    exact this
  unfold freshReadOf
  rw [ite_eq_left hany, Option.isSome_iff_ne_none]
  refine tensorList_ne_none _ fun h => ?_
  have := congrArg List.length h
  rw [List.length_zipWith, hfa.flags, Nat.min_self, List.length_nil] at this
  rw [hfa.flags] at hlt
  omega

include hws hrl hpl hsl in
/-- **A coupon of a recipe has the lifts of its variables** (Lemmas 14.34 and 14.37): an
occurrence or a decoder reads its source and target at the left lifts of their words, a table of list `1` the read
inputs and fresh outputs at the readers of their pieces. -/
theorem annotLifts_coupon (l s t offW offV : ℕ) (ms : List AccTerm) (ρ : H)
    (hW : WordsOK NT ws ra cutsAt segs P X carries (.coupon l s t))
    (hA : AtomsOK NT ws ra cutsAt segs cw cv tabV rail TableOK (.coupon l s t) offW offV ms)
    (hl : ms.length = (segs (ra s)).length) :
    AnnotLifts T X ws P (couponExpr NT ws l (ra s) (ra t)) ρ offV
      (passCarriedLL NT ws ra cutsAt segs cw cv 𝓡 P (outPC T X ws) pl ρ (.coupon l s t) offW offV ms) := by
  obtain ⟨hWs, hWt, hocc, hfa⟩ := hW
  have hlet : ∀ a, segDecoWord P (segs a) = P.word a →
      segsLetters X.letterOf P (segPairs (segs a)) = (ws.word a).map X.letterOf := fun a h => by
    rw [hsl, h, hws]
  cases hL : NT.listOne l
  · obtain ⟨k, hk, hin, hout, -, hdec⟩ := hocc hL
    simp only [AtomsOK, hL, Bool.false_eq_true, ↓reduceIte] at hA
    simp only [passCarriedLL, couponExpr, hL, Bool.false_eq_true, ↓reduceIte, hk]
    rw [hpl, hpl, ← hin, ← hout]
    have hs : R₀.signature.input k = segsLetters X.letterOf P (segPairs (segs (ra s))) := by
      rw [hlet _ hWs, hin]
    cases hd : decoderLeg NT ws l (ra t) k with
    | none =>
        exact annotLifts_occExpr k ρ offV _ _ ms (cv offV) hs (by rw [hlet _ hWt, hout])
    | some r =>
        obtain ⟨sz, sl, hsz, hsl1⟩ := hdec r hd
        have hleg := dropLast_append_decoderLeg hd X.letterOf hout
        have ht : (R₀.signature.output k).dropLast = segsLetters X.letterOf P (segPairs (segs (ra t)).dropLast) := by
          have h2 : R₀.signature.output k = segsLetters X.letterOf P (segPairs sz) ++
              segsLetters X.letterOf P (segPairs [sl]) := by
            rw [hout, ← hlet _ hWt, hsz]
            simp [segPairs, segsLetters]
          have h1 : (segsLetters X.letterOf P (segPairs [sl])).length = 1 := by
            rw [hsl, List.length_map, List.length_map, hsl1]
          obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp h1
          rw [h2, hx, List.dropLast_concat, hsz, List.dropLast_concat]
        exact annotLifts_decoderExpr k r ρ offV _ _ ms (cv offV) hs ht hleg
  · have hF := hfa hL
    simp only [AtomsOK, hL, ↓reduceIte] at hA
    obtain ⟨hcw, -⟩ := hA
    simp only [passCarriedLL, couponExpr, hL, ↓reduceIte]
    rw [hpl, hpl]
    have hlenT : (segs (ra t)).length = (cw (offW + inWords NT ws l (ra s) (ra t))).length := hcw.symm
    have hWt' : (((spinePieces ws (ra t)).flatMap ws.word).map X.letterOf) =
        ((segDecoWord P (segs (ra t))).map Prod.fst).map X.letterOf := by
      rw [flatMap_spinePieces, hWt, hws]
    have hWs' : (((spinePieces ws (ra s)).flatMap ws.word).map X.letterOf) =
        ((segDecoWord P (segs (ra s))).map Prod.fst).map X.letterOf := by
      rw [flatMap_spinePieces, hWs, hws]
    -- the fresh outputs, read after the variables `i₀` of the read inputs
    have hfresh : ∀ (c : CExpr R₀.signature) (i₀ : ℕ),
        (∀ r, freshReadOf NT ws l (ra s) (ra t) = some r → ∀ i x, (varLifts T X ws r ρ)[i]? = some x →
          (varLifts T X ws c ρ)[i₀ + i]? = some x) →
        AnnotLifts T X ws P c ρ offV ((𝓡).freshCarriedL P
          (leftLift T.σ ((ws.word (ra t)).map X.letterOf) ρ : H) (offV + i₀) (segs (ra t))
          (cw (offW + inWords NT ws l (ra s) (ra t))) (segFresh NT segs l (ra s) (ra t))) := by
      intro c i₀ hvar
      cases hr : freshReadOf NT ws l (ra s) (ra t) with
      | some r =>
          obtain ⟨-, htr⟩ := freshReadOf_some hr
          exact annotLifts_freshCarriedL offV i₀ NT.readLetter hrl _ _ r hF.flags hF.piece htr (hvar r hr)
            (segs (ra t)) _ (segFlags NT segs l (ra s) (ra t)) hlenT hF.offsets hWt'
            _ (by rw [← flatMap_spinePieces ws (ra t)])
      | none =>
          intro p hp
          exfalso
          rw [freshCarriedL_eq_td (T := T) (lo := X.letterOf) (tl := tl) (loT := loT) (hτ := hτ) (pv := pv)
            (D₀ := D₀) (untyped := untyped) (hcount := hcount) (P := P) (κ := κ)] at hp
          obtain ⟨i, hi, -⟩ := List.mem_mapIdx.mp hp
          have hjm := List.getElem_mem hi
          rw [List.mem_filter, List.mem_range] at hjm
          have h := freshReadOf_isSome NT segs hF (lt_of_lt_of_le hjm.1 (min_le_left _ _)) hjm.2
          rw [hr] at h
          exact absurd h (by simp)
    cases hi : inReadOf NT ws l (ra s) (ra t) with
    | none =>
        simp only [List.nil_append]
        have hi0 : inVars NT ws l (ra s) (ra t) = 0 := by simp [inVars, hi]
        rw [hi0, Nat.add_zero]
        refine (show offV = offV + 0 from rfl) ▸ hfresh _ 0 fun r hr i x hx => ?_
        rw [tableExpr_of_some hr, varLifts_comp, Nat.zero_add]
        simpa [varLifts, CExpr.liftOffsets] using hx
    | some ri =>
        obtain ⟨⟨r, hr⟩, -, hri⟩ := inReadOf_some hi
        have hiv : inVars NT ws l (ra s) (ra t) = nVars ri := by simp [inVars, hi]
        have hlri : (varLifts T X ws ri ρ).length = nVars ri := by rw [length_varLifts, length_liftVarKinds]
        refine annotLifts_append ?_ ?_
        · refine annotLifts_freshCarriedL offV 0 NT.readLetter hrl _ _ ri (by simp [pieceInFlags])
            (hF.inPiece (by rw [hi]; rfl)) hri (fun i x hx => ?_) (segs (ra s)) ms (segInFlags NT segs l (ra s) (ra t))
            hl.symm (hF.inOffsets (by rw [hi]; rfl)) hWs' _ (by rw [← flatMap_spinePieces ws (ra s)])
          rw [varLifts_comp, Nat.zero_add, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hx).1]
          exact hx
        · rw [hiv]
          refine hfresh _ (nVars ri) fun r' hr' i x hx => ?_
          rw [varLifts_comp, List.getElem?_append_right (by omega), hlri, Nat.add_sub_cancel_left,
            tableExpr_of_some hr', varLifts_comp]
          simpa [varLifts, CExpr.liftOffsets] using hx

include hws hrl hpl hsl in
/-- **The carried positions of a recipe at a right lift have the lifts of their variables**
Lemmas 13.25, 14.34, 14.36 and 14.37: its coupons and the cuts of its caps do, a composite reads its
arms at its right lift and a tensor product
its first arm at the left lift of the output of the second (`annotLifts_comp`, `annotLifts_tensor`). -/
theorem annotLifts_passCarriedLL : ∀ (ρ : H) (r : Recipe) (offW offV : ℕ) (ms : List AccTerm),
    WordsOK NT ws ra cutsAt segs P X carries r →
    AtomsOK NT ws ra cutsAt segs cw cv tabV rail TableOK r offW offV ms →
    ms.length = (r.segSrc segs ra).length →
    AnnotLifts T X ws P (recipeC NT ws ra cutsAt r) ρ offV
      (passCarriedLL NT ws ra cutsAt segs cw cv 𝓡 P (outPC T X ws) pl ρ r offW offV ms)
  | ρ, .coupon l s t, offW, offV, ms, hW, hA, hl =>
      annotLifts_coupon NT ra cutsAt segs cw cv pl tabV rail carries TableOK hws hrl hpl hsl l s t offW offV ms ρ
        hW hA hl
  | _, .identity _, _, _, _, _, _, _ => fun p hp => absurd hp List.not_mem_nil
  | _, .cup _, _, _, _, _, _, _ => fun p hp => absurd hp List.not_mem_nil
  | ρ, .cap w, _, offV, ms, hW, _, _ =>
      annotLifts_cap NT hws hrl (cutsAt w) (ra w) (segs (ra w)) hW.1 hW.2 (ra w) ρ (pl ρ (ra w, false))
        (hpl ρ (ra w)) offV ms
  | ρ, .comp f g, offW, offV, ms, hW, hA, hl => by
      obtain ⟨hWf, hWg, ht⟩ := hW
      exact annotLifts_comp (annotLifts_passCarriedLL ρ f offW offV ms hWf hA.1 hl)
        (annotLifts_passCarriedLL ρ g _ _ _ hWg hA.2
          (by rw [length_memOut NT ws ra cutsAt segs cw cv tabV rail P X carries _ f offW offV ms hWf hA.1 hl,
            length_eq_of_key ht]))
  | ρ, .tensor f g, offW, offV, ms, hW, hA, hl => by
      simp only [Expr.segSrc, List.length_append] at hl
      exact annotLifts_tensor (annotLifts_passCarriedLL _ f _ _ _ hW.1 hA.1 (by simp [armIn]; omega))
        (annotLifts_passCarriedLL ρ g _ _ _ hW.2 hA.2 (by simp; omega))

end Recipes

/-! ## The carried positions of an owner at the sorts of their variables -/

section Bridge

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {tl : Letter → H → Letter} {loT : Letter → Fin RT.letters} {A : H → Matrix RT.Reg RT.Reg L.K}
  {act : H → RT.Perms → RT.Perms} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} {hτ : SlotTwist T A act R₀.readerCount hreaders τ}
  {pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H} {D₀ : DecoReading R₀}
  {untyped : Fin RT.letters → Fin R₀.letters} {hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a}
  {P : DecoProgram} {κ : ℕ → H} {st : ℕ × ℕ → H × Fin R₀.letters}

omit [Fintype H] in
/-- **The reads of a node keep the lifts of its variables.** -/
theorem varLifts_withReads_lt (letter : ℕ × Bool → Fin R₀.letters) (endOf : ℕ → Bool) (e0 : ℕ) (addr : ℕ → ℕ)
    (row : List (ℕ × Bool)) (pieces : List (StrandStart × (ℕ × ℕ × ℕ))) (c : CExpr R₀.signature) (ρ : H) {i : ℕ}
    (hi : i < nVars c) :
    (varLifts T X ws (withReads letter endOf e0 addr row pieces c) ρ)[i]? = (varLifts T X ws c ρ)[i]? := by
  rw [varLifts, varLifts, List.getElem?_map, List.getElem?_map,
    liftOffsets_withReads_lt T X ws letter endOf e0 addr row pieces c i hi]

variable (hsortR : ∀ (l₁ l₂ : H) (a b : Fin R₀.letters) (v : H), RT.letterSort (T.lo l₁ a) = RT.letterSort (T.lo l₂ b) →
    RT.letterSort (T.lo (l₁ * v) a) = RT.letterSort (T.lo (l₂ * v) b))
  (hone : ∀ (j : ℕ) (b : Bool) (u : H) (t' : DecoLetter), decoWordAt P j b = [t'] →
    TypesPort T X.letterOf st (fun h => (pv h).right) P (j, b) u →
      RT.letterSort (T.lo ((st t'.2.1).1 * u⁻¹) (st t'.2.1).2) = RT.letterSort (T.lo 1 (X.letterOf t'.1)))

include hsortR hone in
/-- **Typed entries with the lifts of their variables are at the sorts of their variables** (Lemmas 13.27 and 14.37),
in an expression `c` reading the variables of `c'` at the same lifts: every entry whose member has the twist of its
member read at the leaves of the occurrences of `c` at `ρ` and the frames at `ν`. -/
theorem entSortAt_of_annotLifts {ev : AccTerm → RT.Perms ⋊[actHom hτ.act hτ.mul] H} {c c' : CExpr R₀.signature}
    {ρ : H} {ν : ℕ → H} {es : List ((AccTerm × (ℕ × ℕ × Bool) × ℕ) × H)}
    (hc : ∀ i < nVars c', (varLifts T X ws c ρ)[i]? = (varLifts T X ws c' ρ)[i]?)
    (hA : AnnotLifts T X ws P c' ρ 0 es)
    (hT : ∀ p ∈ es, EntryTyped T X.letterOf tl loT hτ pv D₀ untyped hcount P κ st ev p)
    (hev : ∀ p ∈ es, (ev p.1.1).right = p.1.1.eval (leafTwAt T X ws c ρ) ν) :
    ∀ p ∈ es, EntSortAt T X ws st P ν c ρ p.1 := fun p hp =>
  entSortAt_of_entryTyped hsortR hone (hT p hp) (hev p hp) (fun t' ht' => (hA p hp t' ht').1)
    fun t' ht' a l hal => by
      obtain ⟨-, i, hi, he, hl⟩ := hA p hp t' ht'
      rw [he, Nat.zero_add, hc i hi] at hal
      exact hl a l hal

end Bridge

end SymPlGH.Record.Direct
