module

public import SymPlGH.Even.Direct.Route.RouteTDKappaP
public import SymPlGH.Even.Direct.RouteCore.RouteCoreSummed
public import SymPlGH.Even.Direct.Table.TableFlowCore
public import SymPlGH.Evaluation.Odd.Record.Even.EvenStripRead
public import SymPlGH.Evaluation.Odd.Record.StrandTurnCoords
public import SymPlGH.Evaluation.Odd.Record.LiftedStrandLive
/-!
# The kinds of the turn coordinates at the lifts of the readers

Lemma 14.37, at the typed datum (Lemma 14.24). The readers of an expression read at a
right lift have lifts (`LiftedLetters.readLifts`), the lifts of the labels at its reader slots (`readLifts_eq`); along a
reader layer they are the running lifts of its word from its left lift (`readLifts_readsOn`).

A term follows the lifts of its letters (`SelLiftsFollow`) when the letters of every reference sit at the running lifts
of its word from the lift of its first letter. A term at the running lifts of its own letters follows them
(`selLiftsFollow_of_run`), and so does a term whose references have at most one letter
(`selLiftsFollow_of_oneLetter`).
The typed letters of the data of a term following the lifts of its letters are its letters typed at their lifts
(`map_slotLetter_selDataL`). So a word node whose turn coordinates carry the readers of the letters of its oracle value
(`NodeLetterFit`), its value following the lifts of the turn coordinates (`NodeLiftsFollow`), has at every turn
coordinate the kind of the typed letter of its datum (`nodeKindFit_of_follow`), and the tuple read from the typed
oracle of the route carries the kind of every turn slot (`turnsAtValuesK_route`).

At the route the value of every word node follows the lifts of its turn coordinates (`routeLiftsFollow`): a read cup
or a read cap reads its read word in one run (`readsInRun_readCup`, `readsInRun_wordCapAt`), a strip entry reads two
runs of equal length (`readsInTwoRuns_readFold`, Lemma 14.37) and its value is the pair of the two runs of one
node, and the values of the other tables have references of at most one letter (`TableRefShape`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (readsOn readsSlots runLifts castSource castTarget)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S : CouponSignature n} {H : Type} [Group H]

namespace LiftedLetters

variable (T : LiftedLetters R n H)

/-- **The lifts of the readers of an expression read at a right lift**, in the order of `readSlots`: the left lift of
its letter at a reader; a composite reads both arms at the right lift, a tensor product its first arm at the right lift
after the output of the second. -/
def readLifts : H → ∀ {u v : List (Fin n)}, Expr S u v → List H
  | _, _, _, .coupon _ => []
  | _, _, _, .id _ => []
  | ρ, _, _, .read a => [leftLift T.σ [a] ρ]
  | ρ, _, _, .comp f g => readLifts ρ f ++ readLifts ρ g
  | ρ, _, _, .tensor (v' := v') f g => readLifts (leftLift T.σ v' ρ) f ++ readLifts ρ g

/-- **The lifts of the readers are the lifts of the labels at the reader slots.** -/
theorem readLifts_eq : ∀ (ρ : H) {u v : List (Fin n)} (e : Expr S u v),
    T.readLifts ρ e = (readSlots e).map fun p => (T.liftLifts ρ e).getD p 1
  | _, _, _, .coupon _ => rfl
  | _, _, _, .id _ => rfl
  | _, _, _, .read _ => rfl
  | ρ, _, _, .comp f g => by
      rw [readLifts, readLifts_eq ρ f, readLifts_eq ρ g]
      simp only [readSlots, liftLifts, List.map_append, List.map_map]
      congr 1
      · refine List.map_congr_left fun p hp => ?_
        simp only [Function.comp_apply, List.getD_cons_succ]
        rw [List.getD_append _ _ _ _ (by rw [T.length_liftLifts]; exact readSlots_lt f p hp)]
      · refine List.map_congr_left fun p hp => ?_
        simp only [Function.comp_apply]
        rw [show p + (1 + Expr.arity f) = (Expr.arity f + p) + 1 by omega, List.getD_cons_succ,
          List.getD_append_right _ _ _ _ (by rw [T.length_liftLifts]; omega), T.length_liftLifts,
          Nat.add_sub_cancel_left]
  | ρ, _, _, .tensor f g => by
      rw [readLifts, readLifts_eq _ f, readLifts_eq ρ g]
      simp only [readSlots, liftLifts, List.map_append, List.map_map]
      congr 1
      · refine List.map_congr_left fun p hp => ?_
        simp only [Function.comp_apply, List.getD_cons_succ]
        rw [List.getD_append _ _ _ _ (by rw [T.length_liftLifts]; exact readSlots_lt f p hp)]
      · refine List.map_congr_left fun p hp => ?_
        simp only [Function.comp_apply]
        rw [show p + (1 + Expr.arity f) = (Expr.arity f + p) + 1 by omega, List.getD_cons_succ,
          List.getD_append_right _ _ _ _ (by rw [T.length_liftLifts]; omega), T.length_liftLifts,
          Nat.add_sub_cancel_left]

/-- There is one read lift per read slot. -/
theorem length_readLifts (ρ : H) {u v : List (Fin n)} (e : Expr S u v) :
    (T.readLifts ρ e).length = (readSlots e).length := by
  rw [readLifts_eq, List.length_map]

/-- Casting the source does not change the read lifts. -/
theorem readLifts_castSource {u u' v : List (Fin n)} (h : u = u') (ρ : H) (e : Expr S u v) :
    T.readLifts ρ (castSource h e) = T.readLifts ρ e := by
  subst h
  rfl

/-- **Along a reader layer the lifts of the readers are the running lifts of its word from its left lift.** -/
theorem readLifts_readsOn : ∀ (w : List (Fin n)) (ρ : H),
    T.readLifts ρ (readsOn (S := S) w) = runLifts (leftLift T.σ w ρ) (w.map T.σ)
  | [], _ => rfl
  | a :: w, ρ => by
      change T.readLifts ρ (castSource _ (Expr.tensor (Expr.read (S := S) a) (readsOn w))) = _
      rw [readLifts_castSource]
      simp only [readLifts, readLifts_readsOn w ρ, List.map_cons, runLifts, List.singleton_append]
      congr 1
      · rw [← leftLift_append]
        rfl
      · congr 1
        simp [leftLift, mul_assoc]

end LiftedLetters

end SymPlGH.Evaluation.Odd.Record

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The running lifts of a word -/

section Run

variable {n : ℕ} {H : Type} [Group H] (σ : Fin n → H)

/-- The running lifts along the permutations of a concatenation: those of the first word, then those of the second
from the lift after the first. -/
theorem runLifts_map_append : ∀ (u v : List (Fin n)) (l : H),
    runLifts l ((u ++ v).map σ) = runLifts l (u.map σ) ++ runLifts (wordPerm σ u * l) (v.map σ)
  | [], v, l => by simp [runLifts]
  | a :: u, v, l => by
      simp only [List.cons_append, List.map_cons, runLifts, runLifts_map_append u v, wordPerm_cons, mul_assoc]

/-- **The typed word of a word read from a left lift is its letters typed at their running lifts.** -/
theorem word_eq_zipWith {L : ExactFieldPresentation} {R : RecordDatum L} (T : LiftedLetters R n H) :
    ∀ (w : List (Fin n)) (l : H), T.word w l = List.zipWith (fun l a => T.lo l a) (runLifts l (w.map T.σ)) w
  | [], _ => rfl
  | a :: w, l => by
      simp only [LiftedLetters.word, List.map_cons, runLifts, List.zipWith_cons_cons, word_eq_zipWith T w]

end Run

section Lists

variable {α β γ : Type}

/-- A list zipped with a list reads only as many entries of the first as the second has. -/
theorem zipWith_take_left (f : α → β → γ) : ∀ (ls : List α) (w : List β),
    List.zipWith f (ls.take w.length) w = List.zipWith f ls w
  | _, [] => by simp
  | [], _ :: _ => by simp
  | _ :: ls, _ :: w => by simp [zipWith_take_left f ls w]

/-- Mapping after an indexed map is an indexed map of the composite. -/
theorem map_mapIdx_comp (g : β → γ) : ∀ (l : List α) (f : ℕ → α → β),
    (l.mapIdx f).map g = l.mapIdx fun i a => g (f i a)
  | [], _ => rfl
  | a :: l, f => by simp only [List.mapIdx_cons, List.map_cons, map_mapIdx_comp g l]

/-- An indexed map reading a longer list is a zip with a function. -/
theorem mapIdx_getD_eq_zipWith (g : α → β → γ) (d : α) : ∀ (s : List β) (ls : List α),
    s.length ≤ ls.length → s.mapIdx (fun k x => g (ls.getD k d) x) = List.zipWith g ls s
  | [], _, _ => by simp
  | _ :: _, [], h => by simp at h
  | x :: s, l :: ls, h => by
      simp only [List.mapIdx_cons, List.getD_cons_zero, List.getD_cons_succ, List.zipWith_cons_cons]
      rw [mapIdx_getD_eq_zipWith g d s ls (by simpa using h)]

end Lists

/-! ## The terms following the lifts of their letters -/

section Follow

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters) (P : DecoProgram)

/-- **A term follows the lifts of its letters** (Lemma 13.25): the letters of every reference sit at the running lifts
of its word from the lift of its first letter, the second part of a concatenation at the lifts after the letters of the
first. -/
def SelLiftsFollow {G : Type} : DecoSel R₀ G → List H → Prop
  | .lit _, _ => True
  | .ref j _ b, ls => ls.take (decoWordAt P j b).length =
      runLifts (ls.headD 1) ((((decoWordAt P j b).map Prod.fst).map lo).map T.σ)
  | .cat x y, ls => SelLiftsFollow x ls ∧ SelLiftsFollow y (ls.drop (decoSelLetters lo P x).length)
  | .dupRef _ _ _ _, _ => True

/-- **A term at the running lifts of its letters follows the lifts of its letters.** -/
theorem selLiftsFollow_of_run {G : Type} : ∀ (σs : DecoSel R₀ G) (ls : List H) (l : H),
    ls.take (decoSelLetters lo P σs).length = runLifts l ((decoSelLetters lo P σs).map T.σ) →
      SelLiftsFollow T lo P σs ls
  | .lit _, _, _, _ => trivial
  | .ref j m b, ls, l, h => by
      simp only [decoSelLetters, List.length_map] at h
      show ls.take (decoWordAt P j b).length = runLifts (ls.headD 1) _
      rcases hw : decoWordAt P j b with _ | ⟨t, w⟩
      · simp [runLifts]
      · rw [hw] at h
        have hl : ls.headD 1 = l := by
          cases ls with
          | nil => simp [runLifts] at h
          | cons x ls' =>
              simp only [List.length_cons, List.take_succ_cons, List.map_cons, runLifts, List.cons.injEq] at h
              simp [h.1]
        rw [hl]
        exact h
  | .cat x y, ls, l, h => by
      rw [decoSelLetters, List.length_append, runLifts_map_append] at h
      refine ⟨selLiftsFollow_of_run x ls l ?_, selLiftsFollow_of_run y _ (wordPerm T.σ (decoSelLetters lo P x) * l) ?_⟩
      · have h' := congrArg (List.take (decoSelLetters lo P x).length) h
        rwa [List.take_take, Nat.min_eq_left (by omega),
          List.take_left' (by rw [length_runLifts, List.length_map])] at h'
      · have h' := congrArg (List.drop (decoSelLetters lo P x).length) h
        rwa [List.drop_take, Nat.add_sub_cancel_left,
          List.drop_left' (by rw [length_runLifts, List.length_map])] at h'
  | .dupRef _ _ _ _, _, _, _ => trivial

/-- **The references of a term have at most one letter.** -/
def RefsOneLetter {G : Type} : DecoSel R₀ G → Prop
  | .lit _ => True
  | .ref j _ b => (decoWordAt P j b).length ≤ 1
  | .cat x y => RefsOneLetter x ∧ RefsOneLetter y
  | .dupRef _ _ _ _ => True

/-- **A term whose references have at most one letter follows the lifts of its letters**, at lifts for all its
letters. -/
theorem selLiftsFollow_of_oneLetter {G : Type} : ∀ (σs : DecoSel R₀ G) (ls : List H), RefsOneLetter P σs →
    (decoSelLetters lo P σs).length ≤ ls.length → SelLiftsFollow T lo P σs ls
  | .lit _, _, _, _ => trivial
  | .ref j m b, ls, h, hl => by
      simp only [decoSelLetters, List.length_map] at hl
      show ls.take (decoWordAt P j b).length = runLifts (ls.headD 1) _
      have h' : (decoWordAt P j b).length ≤ 1 := h
      rcases hw : decoWordAt P j b with _ | ⟨t, w⟩
      · simp [runLifts]
      · rw [hw] at h' hl
        have hw1 : w.length = 0 := by
          simp only [List.length_cons] at h'
          omega
        have hw0 : w = [] := List.eq_nil_of_length_eq_zero hw1
        subst hw0
        cases ls with
        | nil => simp at hl
        | cons x ls' => simp [runLifts]
  | .cat x y, ls, h, hl => by
      simp only [decoSelLetters, List.length_append] at hl
      exact ⟨selLiftsFollow_of_oneLetter x ls h.1 (by omega),
        selLiftsFollow_of_oneLetter y _ h.2 (by rw [List.length_drop]; omega)⟩
  | .dupRef _ _ _ _, _, _, _ => trivial

end Follow

/-! ## The typed letters of the data of a term -/

section Data

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter)
  (loT : Letter → Fin RT.letters) (hreaders₀ : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  (P : DecoProgram)

/-- **The typed letters of the data of a term following the lifts of its letters are its letters typed at their
lifts** (Lemma 13.25). -/
theorem map_slotLetter_selDataL (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
    (hlo : ∀ x l, loT (tl x l) = T.lo l (lo x)) :
    ∀ (σs : DecoSel R₀ ℕ) (ls : List H), SelLiftsFollow T lo P σs ls →
      (decoSelLetters lo P σs).length ≤ ls.length →
        (selDataL T lo tl hreaders₀ P σs ls).map (slotLetter loT) =
          List.zipWith (fun l a => T.lo l a) ls (decoSelLetters lo P σs)
  | .lit s, ls, _, hl => by
      simp only [decoSelLetters, List.length_map] at hl
      simp only [selDataL, LiftedLetters.selWordL, map_mapIdx_comp, slotLetter, decoSelLetters,
        List.zipWith_map_right]
      exact mapIdx_getD_eq_zipWith (fun l (x : Σ a : Fin R₀.letters, Fin (R₀.readerCount a)) => T.lo l x.1) 1 s ls hl
  | .ref j m b, ls, h, hl => by
      have h' : ls.take (decoWordAt P j b).length =
          runLifts (ls.headD 1) ((((decoWordAt P j b).map Prod.fst).map lo).map T.σ) := h
      have e1 : (selDataL T lo tl hreaders₀ P (.ref j m b) ls).map (slotLetter loT) =
          ((typedDecoPortWord T lo tl P j b (ls.headD 1)).map Prod.fst).map loT := by
        simp only [selDataL, List.map_map]
        rfl
      rw [e1, map_fst_typedDecoPortWord hmate hdual, map_typedWordAt T lo tl loT hlo, word_eq_zipWith, ← h',
        show (decoWordAt P j b).length = (((decoWordAt P j b).map Prod.fst).map lo).length by simp,
        zipWith_take_left]
      rfl
  | .cat x y, ls, h, hl => by
      simp only [decoSelLetters, List.length_append] at hl
      have hx := map_slotLetter_selDataL hmate hdual hlo x ls h.1 (by omega)
      have hy := map_slotLetter_selDataL hmate hdual hlo y _ h.2 (by rw [List.length_drop]; omega)
      simp only [selDataL, List.map_append, decoSelLetters]
      rw [hx, hy]
      conv_rhs => rw [← List.take_append_drop (decoSelLetters lo P x).length ls]
      rw [List.zipWith_append (by rw [List.length_take]; omega), zipWith_take_left]
  | .dupRef _ _ _ _, _, _, _ => by simp [selDataL, decoSelLetters]

end Data

/-! ## The kinds of the turn coordinates from the letters of the oracle values -/

section Kinds

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (wp : CExpr R₀.signature → List ℕ) (turns : List (ℕ × DecoSel R₀ ℕ)) (P : DecoProgram)

/-- **The turn coordinates of a word node carry the readers of the letters of its oracle value** (the untyped letter
fit, Lemma 14.37): at the expansion of the node, the kind of every turn coordinate is the reader of the corresponding
letter of the listed value at the offset of the node. -/
def NodeLetterFit (J : CExpr R₀.signature) (off : ℕ) : Prop :=
  ∀ (E : Σ u v, OExpr R₀.signature u v) (ps : List ℕ), CExpr.expandVars X ws J = some (E, ps) →
    List.Forall₂ (fun p a => (Expr.kindIdx E.2.2).getD p 0 = a.succ) (wp J)
      (decoSelLetters X.letterOf P ((turns.lookup off).getD (.lit [])))

/-- **The listed value of a word node follows the lifts of its turn coordinates**, the node read at a right lift. -/
def NodeLiftsFollow (ρ : H) (J : CExpr R₀.signature) (off : ℕ) : Prop :=
  SelLiftsFollow T X.letterOf P ((turns.lookup off).getD (.lit [])) (nodeSlotLifts T X ws wp ρ J)

/-- **A reader slot has at the lifts the kind of the typed letter of its letter at the lift of the slot.** -/
theorem liftKind_of_kindIdx (ρ : H) {u v : List (Fin R₀.letters)} (e : OExpr R₀.signature u v) {p : ℕ}
    {a : Fin R₀.letters} (h : (Expr.kindIdx e).getD p 0 = a.succ) :
    (T.liftKinds ρ e).getD p .unit = .reader (T.lo ((T.liftLifts ρ e).getD p 1) a) := by
  have hp : p < (Expr.kindIdx e).length := by
    by_contra hp
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hp), Option.getD_none] at h
    exact Fin.succ_ne_zero a h.symm
  have hk : (Expr.kindIdx e)[p]? = some a.succ := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp, Option.getD_some] at h
    rw [List.getElem?_eq_getElem hp, h]
  have hp' : p < (T.liftLifts ρ e).length := by rw [T.length_liftLifts, ← Expr.length_kindIdx]; exact hp
  have hl : (T.liftLifts ρ e)[p]? = some ((T.liftLifts ρ e).getD p 1) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp', Option.getD_some]
  rw [T.liftKinds_eq_zipWith, List.getD_eq_getElem?_getD, List.getElem?_zipWith, hk, hl]
  rfl

variable [Fintype H] (tl : Letter → H → Letter) (loT : Letter → Fin RT.letters)
  (hreaders₀ : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)

/-- **The kinds of the turn coordinates of a word node fit the typed letters of its data** (Lemmas 14.24 and 14.37)
when its turn coordinates carry the readers of the letters of its value and the value follows their lifts. -/
theorem nodeKindFit_of_follow (hmate : ∀ x, T.σ (X.letterOf (dualLetter x)) = (T.σ (X.letterOf x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (X.letterOf x) * l) = dualLetter (tl x l))
    (hlo : ∀ x l, loT (tl x l) = T.lo l (X.letterOf x)) (ρ : H) (J : CExpr R₀.signature) (off : ℕ)
    (hlet : NodeLetterFit X ws wp turns P J off) (hsf : NodeLiftsFollow T X ws wp turns P ρ J off) :
    NodeKindFit T X ws wp tl loT hreaders₀ turns P ρ J off := by
  intro E ps hE
  have hls : nodeSlotLifts T X ws wp ρ J = (wp J).map fun p => (T.liftLifts ρ E.2.2).getD p 1 := by
    simp only [nodeSlotLifts, hE]
  have hF := hlet E ps hE
  have hsf' : SelLiftsFollow T X.letterOf P ((turns.lookup off).getD (.lit [])) (nodeSlotLifts T X ws wp ρ J) := hsf
  have hmap := map_slotLetter_selDataL T X.letterOf tl loT hreaders₀ P hmate hdual hlo _ _ hsf'
    (by rw [hls, List.length_map, hF.length_eq])
  refine (List.forall₂_map_right_iff (R := fun p x => (T.liftKinds ρ E.2.2).getD p .unit = .reader x)
    (f := slotLetter loT)).mp ?_
  rw [hmap, hls]
  clear hmap hsf' hsf hls
  generalize decoSelLetters X.letterOf P ((turns.lookup off).getD (.lit [])) = Ls at hF ⊢
  generalize wp J = cs at hF ⊢
  induction hF with
  | nil => exact List.Forall₂.nil
  | cons hpa _ ih => exact List.Forall₂.cons (liftKind_of_kindIdx T ρ E.2.2 hpa) ih

/-- **The kinds fit at every word node** whose turn coordinates carry the readers of the letters of its value, the value
following their lifts. -/
theorem kindsFitC_of_follow (hmate : ∀ x, T.σ (X.letterOf (dualLetter x)) = (T.σ (X.letterOf x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (X.letterOf x) * l) = dualLetter (tl x l))
    (hlo : ∀ x l, loT (tl x l) = T.lo l (X.letterOf x)) (ρ : H) (c : CExpr R₀.signature) (off : ℕ)
    (hlet : WordNodesFit T X ws (fun _ J off => NodeLetterFit X ws wp turns P J off) ρ c off)
    (hsf : WordNodesFit T X ws (NodeLiftsFollow T X ws wp turns P) ρ c off) :
    KindsFitC T X ws wp tl loT hreaders₀ turns P ρ c off :=
  WordNodesFit.mono (fun ρ J off h => nodeKindFit_of_follow T X ws wp turns P tl loT hreaders₀ hmate hdual hlo ρ J off
    h.1 h.2) ρ c off (WordNodesFit.and ρ c off hlet hsf)

end Kinds

/-! ## The readers of the expansions of the word nodes -/

section Readers

variable {n : ℕ} {S : CouponSignature n}

/-- An entry equal to a successor lies inside the list. -/
theorem lt_of_getD_succ {l : List (Fin (n + 1))} {p : ℕ} {a : Fin n} (h : l.getD p 0 = a.succ) : p < l.length := by
  by_contra hp
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hp), Option.getD_none] at h
  exact Fin.succ_ne_zero a h.symm

/-- **The kind of every reader slot of an expression is the reader of its read letter.** -/
theorem kindIdx_readSlots : ∀ {u v : List (Fin n)} (e : OExpr S u v),
    List.Forall₂ (fun p a => (Expr.kindIdx e).getD p 0 = a.succ) (readSlots e) (Expr.readLetters e)
  | _, _, .coupon _ => .nil
  | _, _, .id _ => .nil
  | _, _, .read _ => .cons rfl .nil
  | _, _, .comp f g => by
      refine List.rel_append ?_ ?_
      · rw [List.forall₂_map_left_iff]
        refine (kindIdx_readSlots f).imp fun p a h => ?_
        change (0 :: (Expr.kindIdx f ++ Expr.kindIdx g)).getD (p + 1) 0 = a.succ
        rw [List.getD_cons_succ, List.getD_append _ _ _ _ (lt_of_getD_succ h)]
        exact h
      · rw [List.forall₂_map_left_iff]
        refine (kindIdx_readSlots g).imp fun p a h => ?_
        change (0 :: (Expr.kindIdx f ++ Expr.kindIdx g)).getD (p + (1 + Expr.arity f)) 0 = a.succ
        rw [show p + (1 + Expr.arity f) = (Expr.arity f + p) + 1 by omega, List.getD_cons_succ,
          List.getD_append_right _ _ _ _ (by rw [Expr.length_kindIdx]; omega), Expr.length_kindIdx,
          Nat.add_sub_cancel_left]
        exact h
  | _, _, .tensor f g => by
      refine List.rel_append ?_ ?_
      · rw [List.forall₂_map_left_iff]
        refine (kindIdx_readSlots f).imp fun p a h => ?_
        change (0 :: (Expr.kindIdx f ++ Expr.kindIdx g)).getD (p + 1) 0 = a.succ
        rw [List.getD_cons_succ, List.getD_append _ _ _ _ (lt_of_getD_succ h)]
        exact h
      · rw [List.forall₂_map_left_iff]
        refine (kindIdx_readSlots g).imp fun p a h => ?_
        change (0 :: (Expr.kindIdx f ++ Expr.kindIdx g)).getD (p + (1 + Expr.arity f)) 0 = a.succ
        rw [show p + (1 + Expr.arity f) = (Expr.arity f + p) + 1 by omega, List.getD_cons_succ,
          List.getD_append_right _ _ _ _ (by rw [Expr.length_kindIdx]; omega), Expr.length_kindIdx,
          Nat.add_sub_cancel_left]
        exact h

/-- Coordinates carrying the readers of two lists of letters carry the same letters. -/
theorem eq_of_forall₂_kindIdx {K : List (Fin (n + 1))} : ∀ {ps : List ℕ} {l₁ l₂ : List (Fin n)},
    List.Forall₂ (fun p a => K.getD p 0 = a.succ) ps l₁ → List.Forall₂ (fun p a => K.getD p 0 = a.succ) ps l₂ →
      l₁ = l₂
  | _, _, _, .nil, .nil => rfl
  | _, _, _, .cons h₁ t₁, .cons h₂ t₂ => by rw [Fin.succ_inj.mp (h₁.symm.trans h₂), eq_of_forall₂_kindIdx t₁ t₂]

/-- The reader slots of the cup of a word whose letter cups read no slot are none. -/
theorem readSlots_wordCup_of {lo : Letter → Fin n} {letterCup : ∀ a : Letter, OExpr S [] [lo a, lo (dualLetter a)]}
    (h : ∀ a, readSlots (letterCup a) = []) : ∀ w : Word, readSlots (wordCup lo letterCup w) = []
  | [] => rfl
  | a :: w => by
      simp only [wordCup, readSlots_castTarget, readSlots, h a, readSlots_wordCup_of h w, List.map_nil,
        List.append_nil]

end Readers

/-! ## The readers of the entries in runs of a word -/

section Runs

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H)

/-- An expression without read slots has no read lifts. -/
theorem readLifts_eq_nil {u v : List (Fin R₀.letters)} {e : OExpr R₀.signature u v} (h : readSlots e = []) (ρ : H) :
    T.readLifts ρ e = [] :=
  List.eq_nil_of_length_eq_zero (by rw [T.length_readLifts, h, List.length_nil])

/-- An expression without read slots reads no letters. -/
theorem readLetters_eq_nil {u v : List (Fin R₀.letters)} {e : OExpr R₀.signature u v} (h : readSlots e = []) :
    Expr.readLetters e = [] :=
  List.eq_nil_of_length_eq_zero (by rw [length_readLetters, h, List.length_nil])

/-- **The readers of an expression lie on one run of its read word** at every right lift: their lifts are the running
lifts of the read word from a lift. -/
def ReadsInRun {u v : List (Fin R₀.letters)} (e : OExpr R₀.signature u v) : Prop :=
  ∀ ρ : H, ∃ l, T.readLifts ρ e = runLifts l ((Expr.readLetters e).map T.σ)

/-- **The readers of an expression lie on two runs of equal length** at every right lift: the read word is two words of
equal length, the lifts of their readers the running lifts of each from a lift. -/
def ReadsInTwoRuns {u v : List (Fin R₀.letters)} (e : OExpr R₀.signature u v) : Prop :=
  ∃ u₁ u₂ : List (Fin R₀.letters), u₁.length = u₂.length ∧ Expr.readLetters e = u₁ ++ u₂ ∧
    ∀ ρ : H, ∃ l₁ l₂, T.readLifts ρ e = runLifts l₁ (u₁.map T.σ) ++ runLifts l₂ (u₂.map T.σ)

/-- An expression without read slots reads in one run. -/
theorem readsInRun_of_readSlots {u v : List (Fin R₀.letters)} {e : OExpr R₀.signature u v} (h : readSlots e = []) :
    ReadsInRun T e := fun ρ => ⟨1, by rw [readLifts_eq_nil T h, readLetters_eq_nil h]; rfl⟩

/-- **The read cup of a word reads it in one run.** -/
theorem readsInRun_readCup (lo : Letter → Fin R₀.letters)
    (letterCup : ∀ a : Letter, OExpr R₀.signature [] [lo a, lo (dualLetter a)]) (h : ∀ a, readSlots (letterCup a) = [])
    (w : Word) : ReadsInRun T (readCup lo letterCup w) := by
  intro ρ
  have h0 := readSlots_wordCup_of h w
  refine ⟨leftLift T.σ ((w ++ WordNode.dualWord w).map lo) ρ, ?_⟩
  change T.readLifts ρ (wordCup lo letterCup w) ++ T.readLifts ρ (readsOn _) =
    runLifts _ ((Expr.readLetters (wordCup lo letterCup w) ++ Expr.readLetters (readsOn _)).map T.σ)
  rw [readLifts_eq_nil T h0, readLetters_eq_nil h0, T.readLifts_readsOn, readLetters_readsOn, List.nil_append,
    List.nil_append]

/-- **The cap of a word in the expansion reads it in one run**: the read cap in one run, the genuine cap of a rail word
in none. -/
theorem readsInRun_wordCapAt (lo : Letter → Fin R₀.letters)
    (letterCap : ∀ a : Letter, OExpr R₀.signature [lo (dualLetter a), lo a] []) (h : ∀ a, readSlots (letterCap a) = [])
    (rail : Letter → Bool) (w : Word) : ReadsInRun T (wordCapAt lo letterCap rail w) := by
  have h0 := readSlots_wordCap_of h w
  unfold wordCapAt
  split_ifs
  · exact readsInRun_of_readSlots T h0
  · intro ρ
    refine ⟨leftLift T.σ ((WordNode.dualWord w ++ w).map lo) ρ, ?_⟩
    change T.readLifts ρ (readsOn _) ++ T.readLifts ρ (wordCap lo letterCap w) =
      runLifts _ ((Expr.readLetters (readsOn _) ++ Expr.readLetters (wordCap lo letterCap w)).map T.σ)
    rw [readLifts_eq_nil T h0, readLetters_eq_nil h0, T.readLifts_readsOn, readLetters_readsOn, List.append_nil,
      List.append_nil]

/-- **The read gate of a word subdivision reads two runs of equal length** (Lemma 14.37): the far word, from the
left lift of the whole output, and the dual word, from the left lift of the dual word. -/
theorem readsInTwoRuns_readFold (far dualL : Fin R₀.letters → Fin R₀.letters)
    (nextPort : Fin R₀.letters → List (Fin R₀.letters) → List (Fin R₀.letters))
    (gate : ∀ (a : Fin R₀.letters) (Q : List (Fin R₀.letters)),
      OExpr R₀.signature Q ([far a] ++ (nextPort a Q ++ [dualL a])))
    (hgR : ∀ a Q, readSlots (gate a Q) = []) (W Q : List (Fin R₀.letters)) :
    ReadsInTwoRuns T (readFold far dualL nextPort gate W Q) := by
  have h0 : readSlots (castTarget (stripOut_eq far dualL nextPort W Q (innerPort nextPort W Q))
      (gateFold far dualL nextPort gate W Q)) = [] := by
    rw [readSlots_castTarget, readSlots_gateFold far dualL nextPort gate hgR]
  refine ⟨W.map far, (W.map dualL).reverse, by simp, ?_, fun ρ =>
    ⟨leftLift T.σ (W.map far) (leftLift T.σ (innerPort nextPort W Q ++ (W.map dualL).reverse) ρ),
      leftLift T.σ (W.map dualL).reverse ρ, ?_⟩⟩
  · change Expr.readLetters (castTarget _ (gateFold far dualL nextPort gate W Q)) ++
      (Expr.readLetters (readsOn (W.map far)) ++ ([] ++ Expr.readLetters (readsOn (W.map dualL).reverse))) = _
    rw [readLetters_eq_nil h0, readLetters_readsOn, readLetters_readsOn, List.nil_append, List.nil_append]
  · change T.readLifts ρ (castTarget _ (gateFold far dualL nextPort gate W Q)) ++
      (T.readLifts _ (readsOn (W.map far)) ++ ([] ++ T.readLifts ρ (readsOn (W.map dualL).reverse))) = _
    rw [readLifts_eq_nil T h0, T.readLifts_readsOn, T.readLifts_readsOn, List.nil_append, List.nil_append]

/-- Casting the source keeps reading in two runs. -/
theorem readsInTwoRuns_castSource {u u' v : List (Fin R₀.letters)} (h : u = u') {e : OExpr R₀.signature u v}
    (he : ReadsInTwoRuns T e) : ReadsInTwoRuns T (castSource h e) := by
  subst h
  exact he

/-- Casting the target keeps reading in two runs. -/
theorem readsInTwoRuns_castTarget {u v v' : List (Fin R₀.letters)} (h : v = v') {e : OExpr R₀.signature u v}
    (he : ReadsInTwoRuns T e) : ReadsInTwoRuns T (castTarget h e) := by
  subst h
  exact he

end Runs

/-! ## The values of the word nodes following the lifts of their turn coordinates -/

section NodeFollow

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (wp : CExpr R₀.signature → List ℕ) (turns : List (ℕ × DecoSel R₀ ℕ)) (P : DecoProgram)

variable {T X ws wp turns P}

/-- The slot lifts of a node are the read lifts of its expansion. -/
theorem nodeSlotLifts_eq_readLifts {ρ : H} {J : CExpr R₀.signature} {E : Σ u v, OExpr R₀.signature u v}
    {ps : List ℕ} (hE : CExpr.expandVars X ws J = some (E, ps)) (hwp : wp J = readSlots E.2.2) :
    nodeSlotLifts T X ws wp ρ J = T.readLifts ρ E.2.2 := by
  simp only [nodeSlotLifts, hE]
  rw [hwp, T.readLifts_eq]

/-- The letters of a node with fitting letters are the read letters of its expansion. -/
theorem letters_eq_readLetters {J : CExpr R₀.signature} {off : ℕ} {E : Σ u v, OExpr R₀.signature u v}
    {ps : List ℕ} (hE : CExpr.expandVars X ws J = some (E, ps)) (hwp : wp J = readSlots E.2.2)
    (hlet : NodeLetterFit X ws wp turns P J off) :
    decoSelLetters X.letterOf P ((turns.lookup off).getD (.lit [])) = Expr.readLetters E.2.2 := by
  have h := hlet E ps hE
  rw [hwp] at h
  exact eq_of_forall₂_kindIdx h (kindIdx_readSlots E.2.2)

/-- **A value whose turn coordinates carry the readers of its letters, at a node reading one run, follows the lifts of
the turn coordinates.** -/
theorem nodeLiftsFollow_of_run {ρ : H} {J : CExpr R₀.signature} {off : ℕ} {E : Σ u v, OExpr R₀.signature u v}
    {ps : List ℕ} (hE : CExpr.expandVars X ws J = some (E, ps)) (hwp : wp J = readSlots E.2.2)
    (hlet : NodeLetterFit X ws wp turns P J off) (hrun : ReadsInRun T E.2.2) :
    NodeLiftsFollow T X ws wp turns P ρ J off := by
  obtain ⟨l, hl⟩ := hrun ρ
  unfold NodeLiftsFollow
  rw [nodeSlotLifts_eq_readLifts hE hwp]
  refine selLiftsFollow_of_run T X.letterOf P _ _ l ?_
  rw [letters_eq_readLetters hE hwp hlet, hl, List.take_of_length_le (by rw [length_runLifts, List.length_map])]

/-- **A pair of values whose turn coordinates carry the readers of their letters, at a node reading two runs of the
length of each, follows the lifts of the turn coordinates.** -/
theorem nodeLiftsFollow_of_twoRuns {ρ : H} {J : CExpr R₀.signature} {off : ℕ} {E : Σ u v, OExpr R₀.signature u v}
    {ps : List ℕ} (hE : CExpr.expandVars X ws J = some (E, ps)) (hwp : wp J = readSlots E.2.2)
    (hlet : NodeLetterFit X ws wp turns P J off) {x y : DecoSel R₀ ℕ}
    (hv : (turns.lookup off).getD (.lit []) = .cat x y)
    (hxy : (decoSelLetters X.letterOf P x).length = (decoSelLetters X.letterOf P y).length)
    (hruns : ReadsInTwoRuns T E.2.2) : NodeLiftsFollow T X ws wp turns P ρ J off := by
  obtain ⟨u₁, u₂, hu, hletters, hl⟩ := hruns
  obtain ⟨l₁, l₂, hrun⟩ := hl ρ
  have hL := letters_eq_readLetters hE hwp hlet
  rw [hv, decoSelLetters, hletters] at hL
  have hx₁ : (decoSelLetters X.letterOf P x).length = u₁.length := by
    have := congrArg List.length hL
    simp only [List.length_append] at this
    omega
  obtain ⟨hx, hy⟩ := List.append_inj hL hx₁
  unfold NodeLiftsFollow
  rw [hv, nodeSlotLifts_eq_readLifts hE hwp, hrun]
  refine ⟨selLiftsFollow_of_run T X.letterOf P x _ l₁ ?_, selLiftsFollow_of_run T X.letterOf P y _ l₂ ?_⟩
  · rw [hx, List.take_left' (by rw [length_runLifts, List.length_map])]
  · rw [hx, List.drop_left' (by rw [length_runLifts, List.length_map]), hy,
      List.take_of_length_le (by rw [length_runLifts, List.length_map])]

/-- **A value with references of at most one letter, whose turn coordinates carry the readers of its letters, follows
the lifts of the turn coordinates.** -/
theorem nodeLiftsFollow_of_oneLetter {ρ : H} {J : CExpr R₀.signature} {off : ℕ} {E : Σ u v, OExpr R₀.signature u v}
    {ps : List ℕ} (hE : CExpr.expandVars X ws J = some (E, ps)) (hlet : NodeLetterFit X ws wp turns P J off)
    (hone : RefsOneLetter P ((turns.lookup off).getD (.lit []))) : NodeLiftsFollow T X ws wp turns P ρ J off := by
  have hls : nodeSlotLifts T X ws wp ρ J = (wp J).map fun p => (T.liftLifts ρ E.2.2).getD p 1 := by
    simp only [nodeSlotLifts, hE]
  exact selLiftsFollow_of_oneLetter T X.letterOf P _ _ hone
    (le_of_eq (by rw [hls, List.length_map, (hlet E ps hE).length_eq]))

end NodeFollow

/-! ## The values of the word nodes of the route following the lifts of their turn coordinates -/

section RouteFollow

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (turns : List (ℕ × DecoSel R₀ ℕ)) (P : DecoProgram) (isStrip : ℕ → Bool)

/-- **The references of the value of a table node** (Lemma 14.37): at a strip label two parts of as many
letters, each with one reference, the two runs of one node; at every other label references of at most one letter (the
segments of the table coupons). -/
def TableRefShape (J : CExpr R₀.signature) (off : ℕ) : Prop :=
  match J with
  | .table l _ _ =>
      (isStrip l = true → ∃ (x y : DecoSel R₀ ℕ) (j g g' : ℕ) (b : Bool), (turns.lookup off).getD (.lit []) = .cat x y ∧
        x.refs = [(j, g, b)] ∧ y.refs = [(j, g', !b)] ∧
        ∀ lo : Letter → Fin R₀.letters, (decoSelLetters lo P x).length = (decoSelLetters lo P y).length) ∧
        (isStrip l = false → RefsOneLetter P ((turns.lookup off).getD (.lit [])))
  | _ => True

/-- **Every word node of an expression with an expansion has an expansion.** -/
theorem wordNodesFit_expands : ∀ (c : CExpr R₀.signature) (ρ : H) (off : ℕ) {E : Σ u v, OExpr R₀.signature u v}
    {ps : List ℕ}, CExpr.expandVars X ws c = some (E, ps) →
      WordNodesFit T X ws (fun _ J _ => ∃ E ps, CExpr.expandVars X ws J = some (E, ps)) ρ c off
  | .comp f g, ρ, off, E, ps, h => by
      simp only [CExpr.expandVars] at h
      split at h
      · rename_i u v e pf v' w e' pg hf hg
        exact ⟨wordNodesFit_expands f ρ off hf, wordNodesFit_expands g ρ _ hg⟩
      · exact absurd h (by simp)
  | .tensor f g, ρ, off, E, ps, h => by
      simp only [CExpr.expandVars] at h
      split at h
      · rename_i u v e pf u' v' e' pg hf hg
        exact ⟨wordNodesFit_expands f _ off hf, wordNodesFit_expands g ρ _ hg⟩
      · exact absurd h (by simp)
  | .table _ _ _, _, _, _, _, h => ⟨_, _, h⟩
  | .identity _, _, _, _, _, h => ⟨_, _, h⟩
  | .cup _, _, _, _, _, h => ⟨_, _, h⟩
  | .cap _, _, _, _, _, h => ⟨_, _, h⟩
  | .occ _, _, _, _, _, _ => trivial
  | .read _, _, _, _, _, _ => trivial
  | .select _, _, _, _, _, _ => trivial

/-- **The strip keys of an expression are its word nodes at strip labels**: a condition at the keys of its strip entries
holds at every word node of a strip label. -/
theorem wordNodesFit_of_stripAt (Qs : ℕ → Prop) : ∀ (c : CExpr R₀.signature) (ρ : H) (off₀ : ℕ),
    (∀ off l s t, StripAt isStrip c off l s t → Qs (off₀ + off)) →
      WordNodesFit T X ws (fun _ J off => ∀ l s t, J = .table l s t → isStrip l = true → Qs off) ρ c off₀
  | .comp f g, ρ, off₀, h =>
      ⟨wordNodesFit_of_stripAt Qs f ρ off₀ fun off l s t hs => h off l s t (Or.inl hs),
        wordNodesFit_of_stripAt Qs g ρ _ fun off l s t hs => by
          have := h (off + wordCount f) l s t
            (Or.inr ⟨Nat.le_add_left _ _, by rwa [Nat.add_sub_cancel]⟩)
          rwa [← nWord_eq_wordCount, Nat.add_comm off (nWord f), ← Nat.add_assoc] at this⟩
  | .tensor f g, ρ, off₀, h =>
      ⟨wordNodesFit_of_stripAt Qs f _ off₀ fun off l s t hs => h off l s t (Or.inl hs),
        wordNodesFit_of_stripAt Qs g ρ _ fun off l s t hs => by
          have := h (off + wordCount f) l s t
            (Or.inr ⟨Nat.le_add_left _ _, by rwa [Nat.add_sub_cancel]⟩)
          rwa [← nWord_eq_wordCount, Nat.add_comm off (nWord f), ← Nat.add_assoc] at this⟩
  | .table l s t, _, off₀, h => fun l' s' t' hJ hst => by
      cases hJ
      simpa using h 0 l s t ⟨rfl, rfl, rfl, rfl, hst⟩
  | .identity _, _, _, _ => fun _ _ _ hJ => by cases hJ
  | .cup _, _, _, _ => fun _ _ _ hJ => by cases hJ
  | .cap _, _, _, _ => fun _ _ _ hJ => by cases hJ
  | .occ _, _, _, _ => trivial
  | .read _, _, _, _ => trivial
  | .select _, _, _, _ => trivial

/-- **The references of the values of the tables**: the pairs of runs at the strip keys of the expression (the strip
clause of an output with sharing), references of at most one letter at the other table nodes. -/
theorem wordNodesFit_tableRefShape (c : CExpr R₀.signature) (ρ : H)
    (hstrip : ∀ off l s t, StripAt isStrip c off l s t →
      ∃ (x y : DecoSel R₀ ℕ) (j g g' : ℕ) (b : Bool), (turns.lookup off).getD (.lit []) = .cat x y ∧
        x.refs = [(j, g, b)] ∧ y.refs = [(j, g', !b)] ∧
        ∀ lo : Letter → Fin R₀.letters, (decoSelLetters lo P x).length = (decoSelLetters lo P y).length)
    (hone : WordNodesFit T X ws (fun _ J off => ∀ l s t, J = .table l s t → isStrip l = false →
      RefsOneLetter P ((turns.lookup off).getD (.lit []))) ρ c 0) :
    WordNodesFit T X ws (fun _ J off => TableRefShape turns P isStrip J off) ρ c 0 := by
  refine WordNodesFit.mono (fun ρ J off h => ?_) ρ c 0 (WordNodesFit.and ρ c 0
    (wordNodesFit_of_stripAt T X ws isStrip
      (fun off => ∃ (x y : DecoSel R₀ ℕ) (j g g' : ℕ) (b : Bool), (turns.lookup off).getD (.lit []) = .cat x y ∧
        x.refs = [(j, g, b)] ∧ y.refs = [(j, g', !b)] ∧
        ∀ lo : Letter → Fin R₀.letters, (decoSelLetters lo P x).length = (decoSelLetters lo P y).length) c ρ 0
      fun off l s t hs => by simpa using hstrip off l s t hs) hone)
  cases J
  case table l s t => exact ⟨fun hst => h.1 l s t rfl hst, fun hst => h.2 l s t rfl hst⟩
  all_goals trivial

variable (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (letterCap : ∀ a : Letter, OExpr R₀.signature [X.letterOf (dualLetter a), X.letterOf a] []) (rail : Letter → Bool)

/-- **The value of a word node of the route follows the lifts of its turn coordinates** (Lemma 13.25): at a read cup
or cap one run of the read word, at a strip entry two runs read by the two runs of one node, at every other table
references of at most one letter, and no turn coordinate elsewhere. -/
theorem nodeLiftsFollow_route (hcupX : ∀ w, X.cup w = some (readCup X.letterOf letterCup w))
    (hcapX : ∀ w, X.cap w = some (wordCapAt X.letterOf letterCap rail w))
    (hcup_r : ∀ a, readSlots (letterCup a) = []) (hcapR : ∀ a, readSlots (letterCap a) = [])
    (hstripE : ∀ l s t e, isStrip l = true → X.table l (portWordAt ws s) (portWordAt ws t) = some e →
      ReadsInTwoRuns T e) (ρ : H) :
    ∀ (J : CExpr R₀.signature) (off : ℕ), (∃ E ps, CExpr.expandVars X ws J = some (E, ps)) →
      NodeLetterFit X ws (turnCoords X letterCup ws) turns P J off → TableRefShape turns P isStrip J off →
        NodeLiftsFollow T X ws (turnCoords X letterCup ws) turns P ρ J off
  | .table l s t, off, ⟨E, ps, hE⟩, hlet, hshape => by
      have hE' := hE
      simp only [CExpr.expandVars, Option.map_eq_some_iff] at hE'
      obtain ⟨e, he, hEe⟩ := hE'
      cases hEe
      have hwp : turnCoords X letterCup ws (.table l s t) = readSlots e := by simp only [turnCoords, he]
      cases hst : isStrip l
      · exact nodeLiftsFollow_of_oneLetter hE hlet (hshape.2 hst)
      · obtain ⟨x, y, -, -, -, -, hv, -, -, hxy⟩ := hshape.1 hst
        exact nodeLiftsFollow_of_twoRuns hE hwp hlet hv (hxy X.letterOf) (hstripE l s t e hst he)
  | .identity q, off, ⟨E, ps, hE⟩, hlet, _ => by
      have hE' := hE
      simp only [CExpr.expandVars, Option.some.injEq] at hE'
      cases hE'
      exact nodeLiftsFollow_of_run hE rfl hlet (readsInRun_of_readSlots T rfl)
  | .cup q, off, ⟨E, ps, hE⟩, hlet, _ => by
      have hE' := hE
      simp only [CExpr.expandVars, hcupX, Option.map_some, Option.some.injEq] at hE'
      cases hE'
      refine nodeLiftsFollow_of_run hE ?_ hlet (readsInRun_readCup T X.letterOf letterCup hcup_r _)
      change _ = (readSlots (wordCup X.letterOf letterCup (portWordAt ws q))).map (· + 1) ++ _
      rw [readSlots_wordCup_of hcup_r, readSlots_readsOn]
      rfl
  | .cap q, off, ⟨E, ps, hE⟩, hlet, _ => by
      have hE' := hE
      simp only [CExpr.expandVars, hcapX, Option.map_some, Option.some.injEq] at hE'
      cases hE'
      exact nodeLiftsFollow_of_run hE (turnCoords_cap_of (hcapX _)) hlet
        (readsInRun_wordCapAt T X.letterOf letterCap hcapR rail _)
  | .comp f g, off, ⟨E, ps, hE⟩, hlet, _ => by
      have h := hlet E ps hE
      rw [show turnCoords X letterCup ws (.comp f g) = [] from rfl, List.forall₂_nil_left_iff] at h
      exact selLiftsFollow_of_run T X.letterOf P _ _ 1 (by rw [h]; rfl)
  | .tensor f g, off, ⟨E, ps, hE⟩, hlet, _ => by
      have h := hlet E ps hE
      rw [show turnCoords X letterCup ws (.tensor f g) = [] from rfl, List.forall₂_nil_left_iff] at h
      exact selLiftsFollow_of_run T X.letterOf P _ _ 1 (by rw [h]; rfl)
  | .occ k, off, ⟨E, ps, hE⟩, hlet, _ => by
      have h := hlet E ps hE
      rw [show turnCoords X letterCup ws (.occ k) = [] from rfl, List.forall₂_nil_left_iff] at h
      exact selLiftsFollow_of_run T X.letterOf P _ _ 1 (by rw [h]; rfl)
  | .read a, off, ⟨E, ps, hE⟩, hlet, _ => by
      have h := hlet E ps hE
      rw [show turnCoords X letterCup ws (.read a) = [] from rfl, List.forall₂_nil_left_iff] at h
      exact selLiftsFollow_of_run T X.letterOf P _ _ 1 (by rw [h]; rfl)
  | .select ls, off, ⟨E, ps, hE⟩, hlet, _ => by
      have h := hlet E ps hE
      rw [show turnCoords X letterCup ws (.select ls) = [] from rfl, List.forall₂_nil_left_iff] at h
      exact selLiftsFollow_of_run T X.letterOf P _ _ 1 (by rw [h]; rfl)

/-- **The values of the word nodes of the route follow the lifts of their turn coordinates** (Lemma 13.25), from the
letters of the values at the turn coordinates (`NodeLetterFit`) and the references of the values of the tables
(`TableRefShape`), at an expression with an expansion. -/
theorem routeLiftsFollow (hcupX : ∀ w, X.cup w = some (readCup X.letterOf letterCup w))
    (hcapX : ∀ w, X.cap w = some (wordCapAt X.letterOf letterCap rail w))
    (hcup_r : ∀ a, readSlots (letterCup a) = []) (hcapR : ∀ a, readSlots (letterCap a) = [])
    (hstripE : ∀ l s t e, isStrip l = true → X.table l (portWordAt ws s) (portWordAt ws t) = some e →
      ReadsInTwoRuns T e)
    (c : CExpr R₀.signature) (ρ : H) (off : ℕ) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars X ws c = some (E, ps))
    (hlet : WordNodesFit T X ws (fun _ J off => NodeLetterFit X ws (turnCoords X letterCup ws) turns P J off) ρ c off)
    (hshape : WordNodesFit T X ws (fun _ J off => TableRefShape turns P isStrip J off) ρ c off) :
    WordNodesFit T X ws (NodeLiftsFollow T X ws (turnCoords X letterCup ws) turns P) ρ c off :=
  WordNodesFit.mono (fun ρ J off h => nodeLiftsFollow_route T X ws turns P isStrip letterCup letterCap rail hcupX hcapX
      hcup_r hcapR hstripE ρ J off h.1.1 h.1.2 h.2) ρ c off
    (WordNodesFit.and ρ c off (WordNodesFit.and ρ c off (wordNodesFit_expands T X ws c ρ off hE) hlet) hshape)

end RouteFollow

/-! ## The kinds of the turn slots of the route -/

section Route

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} {tl : Letter → H → Letter} {loT : Letter → Fin RT.letters}
  {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms} {readers : Fin R₀.letters → ℕ}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a} {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))}
  (hτ : SlotTwist T A act readers hreaders τ) (X : CompressedExpansion R₀.signature) (ws : WordProgram)

/-- **The turn tuple of the typed oracle of the route is at the values of the group words, every turn slot at the
kind of its turn coordinate** (Lemmas 14.24 and 14.37): `turnsAtValues_route` with the kinds of the
expansion of the closed expression at the root lift `1`, when the kinds fit at every word node (`KindsFitC`, from
`kindsFitC_of_follow`), at the reference data `refOff` accepts. -/
theorem turnsAtValuesK_route [RT.PrincipalReaders] {d : ℕ} (hr : ∀ a, RT.readerCount a ≤ d) (hpos : ∀ a, 0 < readers a)
    (hreaders₀ : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
    (hlo : ∀ x l, loT (tl x l) = T.lo l (X.letterOf x))
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (X.letterOf x) * l) = dualLetter (tl x l))
    (hsd : ∀ y, RT.letterSort (loT (dualLetter y)) = RT.letterSort (loT y)) (D₀ : DecoReading R₀)
    (untyped : Fin RT.letters → Fin R₀.letters) (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a)
    (code : RT.Perms ↪ Fin d) (c : CExpr R₀.signature) (mk : StartMarks) (words : List GroupWordNode)
    (turns : List (ℕ × DecoSel R₀ ℕ)) (P : DecoProgram) (wp : CExpr R₀.signature → List ℕ)
    (hbase : words[0]? = some .one)
    (htyped : TypedRefsL T X.letterOf (routeStart T X ws c mk (labelDefault X P)) (routeWordTw T X ws c words) P turns
      (slotLiftsC T X ws wp (EvenProg.outPC T X ws) 1 c) c)
    {e : OExpr R₀.signature [] []} {ps : List ℕ}
    (hE : CExpr.expandVars X ws c = some (⟨[], [], e⟩, ps))
    (hfit : KindsFitC T X ws wp tl loT hreaders₀ turns P 1 c 0)
    (y : List (Fin d))
    (hlen : (routeTurnData T tl X ws hreaders₀ c turns P wp).length = (wordCoords ws X wp c).length)
    (refOff : ℕ × DecoLetter → Bool)
    (hstart : ∀ m dl, (routeTurnData T tl X ws hreaders₀ c turns P wp)[m]? = some (.inl dl) → refOff dl = true →
      (T.liftKinds 1 e).getD (ps.getD (turnStartVar mk.1 (routeTurnData T tl X ws hreaders₀ c turns P wp) m) 0)
          .unit = .reader (T.lo (routeStart T X ws c mk (labelDefault X P) dl.2.2.1).1
            (routeStart T X ws c mk (labelDefault X P) dl.2.2.1).2) ∧
        (y[turnStartVar mk.1 (routeTurnData T tl X ws hreaders₀ c turns P wp) m]?).map Fin.val =
          some (D₀.start dl.2.2.1 (untyped (loT dl.2.1))).val) :
    TurnValuesAtK (TurnRefOK refOff (routeTurnData T tl X ws hreaders₀ c turns P wp))
      (fun j => (T.liftKinds 1 e).getD j .unit) (wordCoords ws X wp c) ps
      (turnStartVar mk.1 (routeTurnData T tl X ws hreaders₀ c turns P wp))
      (turnValue H τ words P (routeTurnData T tl X ws hreaders₀ c turns P wp)
        (liftLeaf T code (EvenProg.outPC T X ws) c y))
      (turnLit (routeTurnData T tl X ws hreaders₀ c turns P wp)) y
      (oracleTurns hr (decoAlg (typedDecoProgram T X.letterOf tl P)
          (tdReading D₀ loT untyped hcount
            (fun h => (pairValue hτ.act hτ.mul words (liftLeaf T code (EvenProg.outPC T X ws) c y) h).left)
            P act (routeKappaL T X ws c mk words P)))
        (fun off => tdOracleL T X.letterOf hreaders₀ P
          (tableOracle turns
            fun m => (pairValue hτ.act hτ.mul words (liftLeaf T code (EvenProg.outPC T X ws) c y) m).left)
          (slotLiftsC T X ws wp (EvenProg.outPC T X ws) 1 c) off)
        c 0) := by
  have htw := pairValue_right_route T X ws hτ.act hτ.mul code c y words
  have hκ : ∀ i u, TypesNode T X.letterOf (routeStart T X ws c mk (labelDefault X P))
      (fun h => (pairValue hτ.act hτ.mul words (liftLeaf T code (EvenProg.outPC T X ws) c y) h).right) P i u →
      TypesNode T X.letterOf (routeStart T X ws c mk (labelDefault X P))
        (fun h => (pairValue hτ.act hτ.mul words (liftLeaf T code (EvenProg.outPC T X ws) c y) h).right) P i
        (routeKappaL T X ws c mk words P i) := by
    rw [htw]
    exact routeKappaL_types T X ws c mk words P
  have htyped' : TypedRefsL T X.letterOf (routeStart T X ws c mk (labelDefault X P))
      (fun h => (pairValue hτ.act hτ.mul words (liftLeaf T code (EvenProg.outPC T X ws) c y) h).right) P turns
      (slotLiftsC T X ws wp (EvenProg.outPC T X ws) 1 c) c := by
    rw [htw]
    exact htyped
  exact turnValuesAtK_typed hτ (routeStart T X ws c mk (labelDefault X P)) hr hpos hreaders₀ hlo hdual hsd D₀ untyped
    hcount P words hbase (liftLeaf T code (EvenProg.outPC T X ws) c y) (routeKappaL T X ws c mk words P) hκ turns
    (slotLiftsC T X ws wp (EvenProg.outPC T X ws) 1 c) c htyped' _ _ ps _ y hlen
    (hkind_route T X ws wp tl loT hreaders₀ turns P hE hfit) refOff hstart

end Route

end SymPlGH.Record.Direct
