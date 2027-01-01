module

public import SymPlGH.Paper.Section14PlusDiscC1Arr
public import SymPlGH.Paper.Section14PlusDiscFamilyTokens
public import SymPlGH.Paper.Section14PlusValueFold

/-!
# The code of the arrangement of a body read off its tokens (proof of Lemma 14.36)

The code of the arrangement of the body of a construction (C1) (`arrOf`, with no words at the discs and the legs)
lists, from the left, a hole with the port and the front of every disc and a leg with the words of the letters of
every leg. Read from right to left, the tokens of a symbolic body leave on a stack, for every disc, its port and its
front cut at `N` letters, and for every body its items cut at `Dn` items of bounded words and its front
(`arrFold_disc`, `arrFold_body`); the composites leave the stack unchanged (`arrFold_term`). The stack has finitely
many letters, so the reading is a stack machine with finitely many stack letters.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Paper.Section14Composite SymPlGH.Record.Direct SymPlGH.NativeOwner

attribute [local instance] Classical.propDecidable

/-! ## Words and items cut at a bound -/

section Cut

variable (n N Dn : ℕ)

/-- A word of at most `N` letters; none for a longer word. -/
abbrev ArrBW : Type := Option (BoundedList (Fin n) N)

/-- An item of bounded words. -/
abbrev ArrBItem : Type := {x : ArrItem n // x.Bnd N}

noncomputable instance arrBItem_fintype : Fintype (ArrBItem n N) :=
  haveI := finite_arrItem (n := n) N
  Fintype.ofFinite _

/-- At most `Dn` items of bounded words; none otherwise. -/
abbrev ArrBItems : Type := Option (BoundedList (ArrBItem n N) Dn)

variable {n N Dn}

/-- A word cut at `N` letters. -/
def arrClip (w : List (Fin n)) : ArrBW n N := if h : w.length ≤ N then some ⟨w, h⟩ else none

/-- The juxtaposition of two cut words, cut again. -/
def arrApp : ArrBW n N → ArrBW n N → ArrBW n N
  | some a, some b => arrClip (a.1 ++ b.1)
  | _, _ => none

theorem arrApp_clip (u v : List (Fin n)) : arrApp (arrClip (N := N) u) (arrClip v) = arrClip (u ++ v) := by
  by_cases hu : u.length ≤ N
  · by_cases hv : v.length ≤ N
    · simp only [arrClip, hu, hv, dite_true, arrApp]
    · have h : ¬ (u ++ v).length ≤ N := by rw [List.length_append]; omega
      simp only [arrClip, hu, hv, h, dite_true, dite_false, arrApp]
  · have h : ¬ (u ++ v).length ≤ N := by rw [List.length_append]; omega
    simp only [arrClip, hu, h, dite_false, arrApp]

/-- An item cut at bounded words. -/
def itemClip (x : ArrItem n) : Option (ArrBItem n N) := if h : x.Bnd N then some ⟨x, h⟩ else none

/-- An item before a list of items, cut at `Dn` items. -/
def itemsCons : Option (ArrBItem n N) → ArrBItems n N Dn → ArrBItems n N Dn
  | some x, some l => if h : l.1.length + 1 ≤ Dn then some ⟨x :: l.1, by simpa using h⟩ else none
  | _, _ => none

/-- A list of items cut at bounded words and `Dn` items. -/
def itemsClip : List (ArrItem n) → ArrBItems n N Dn
  | [] => some ⟨[], Nat.zero_le _⟩
  | x :: l => itemsCons (itemClip x) (itemsClip l)

theorem itemsClip_eq_some : ∀ {l : List (ArrItem n)} {L : BoundedList (ArrBItem n N) Dn},
    itemsClip l = some L → L.1.map Subtype.val = l
  | [], L, h => by
      simp only [itemsClip] at h
      cases Option.some.inj h
      rfl
  | x :: l, L, h => by
      simp only [itemsClip] at h
      cases hx : itemClip (N := N) x with
      | none => rw [hx] at h; simp [itemsCons] at h
      | some x' =>
        cases hl : itemsClip (N := N) (Dn := Dn) l with
        | none => rw [hx, hl] at h; simp [itemsCons] at h
        | some l' =>
          rw [hx, hl] at h
          simp only [itemsCons] at h
          split_ifs at h with hlen
          cases Option.some.inj h
          have h1 := itemsClip_eq_some hl
          unfold itemClip at hx
          split_ifs at hx with hb
          cases Option.some.inj hx
          simp [h1]

theorem itemsClip_isSome : ∀ (l : List (ArrItem n)), (∀ x ∈ l, x.Bnd N) → l.length ≤ Dn →
    ∃ L : BoundedList (ArrBItem n N) Dn, itemsClip l = some L
  | [], _, _ => ⟨_, rfl⟩
  | x :: l, hb, hl => by
      obtain ⟨L, hL⟩ := itemsClip_isSome l (fun y hy => hb y (List.mem_cons_of_mem _ hy))
        (by simp at hl; omega)
      have hx : itemClip (N := N) x = some ⟨x, hb x (by simp)⟩ := by
        simp [itemClip, hb x (by simp)]
      have hlen : L.1.length + 1 ≤ Dn := by
        have := congrArg List.length (itemsClip_eq_some hL)
        simp only [List.length_map] at this
        simp at hl
        omega
      refine ⟨⟨⟨x, hb x (by simp)⟩ :: L.1, by simpa using hlen⟩, ?_⟩
      simp only [itemsClip, hx, hL, itemsCons, hlen, dite_true]

end Cut

/-! ## The stack machine -/

section Machine

variable (n N Dn : ℕ)

/-- **A stack letter**: a disc with its port and front, or a body with its items and front. -/
abbrev ArrVal : Type := (ArrBW n N × ArrBW n N) ⊕ (ArrBItems n N Dn × ArrBW n N)

/-- **A token read by the machine**: its tag and its strings (the first, the second, the dual of the second, the
fourth) spelled and cut. -/
abbrev ArrFTok : Type := Fin 13 × ArrBW n N × ArrBW n N × ArrBW n N × ArrBW n N

variable {n N Dn}

/-- The front of a stack letter. -/
def ArrVal.front : ArrVal n N Dn → ArrBW n N
  | .inl p => p.2
  | .inr p => p.2

/-- The port of a stack letter of a disc. -/
def ArrVal.port : ArrVal n N Dn → ArrBW n N
  | .inl p => p.1
  | .inr _ => none

/-- The items of a stack letter of a body. -/
def ArrVal.items : ArrVal n N Dn → ArrBItems n N Dn
  | .inl _ => none
  | .inr p => p.1

/-- The hole of a disc with a cut port and front. -/
def holeItem : ArrBW n N → ArrBW n N → Option (ArrBItem n N)
  | some u, some v => itemClip (.hole u.1 v.1 [] [])
  | _, _ => none

/-- The leg of a cut word. -/
def legItem : ArrBW n N → Option (ArrBItem n N)
  | some w => itemClip (.leg (leafCode w.1) [])
  | none => none

theorem length_leafCode_ge : ∀ w : List (Fin n), w.length ≤ (leafCode w).length
  | [] => by simp [leafCode]
  | [_] => by simp [leafCode]
  | a :: b :: w => by
      have := length_leafCode_ge (b :: w)
      simp only [leafCode, List.length_cons] at this ⊢
      omega

theorem holeItem_clip (u v : List (Fin n)) :
    holeItem (arrClip (N := N) u) (arrClip v) = itemClip (.hole u v [] []) := by
  by_cases hu : u.length ≤ N
  · by_cases hv : v.length ≤ N
    · simp only [arrClip, hu, hv, dite_true, holeItem]
    · have hb : ¬ (ArrItem.hole u v [] []).Bnd N := fun h => hv h.2.1
      simp only [arrClip, hu, hv, dite_true, dite_false, holeItem, itemClip, hb]
  · have hb : ¬ (ArrItem.hole u v [] []).Bnd N := fun h => hu h.1
    simp only [arrClip, hu, dite_false, holeItem, itemClip, hb]

theorem legItem_clip (w : List (Fin n)) :
    legItem (arrClip (N := N) w) = itemClip (.leg (leafCode w) []) := by
  by_cases hw : w.length ≤ N
  · simp only [arrClip, hw, dite_true, legItem]
  · have hb : ¬ (ArrItem.leg (leafCode w) ([] : List (Fin n))).Bnd N := fun h => by
      have := h.1.1
      have := length_leafCode_ge w
      omega
    simp only [arrClip, hw, dite_false, legItem, itemClip, hb]

variable (n N Dn) in
/-- The stack letter read where the stack is too short. -/
def arrDflt : ArrVal n N Dn := .inl (none, none)

variable (n N Dn) in
/-- **The step of the machine** at a token and the two top letters: the number of letters popped and the letter
pushed. -/
def arrDelta (t : ArrFTok n N × (ArrVal n N Dn × ArrVal n N Dn)) : Fin 3 × Option (ArrVal n N Dn) :=
  let k := t.1.1.val
  let f0 := t.1.2.1
  let f1 := t.1.2.2.1
  let f1d := t.1.2.2.2.1
  let f3 := t.1.2.2.2.2
  let a := t.2.1
  let b := t.2.2
  if k = 0 ∨ k = 1 then (1, some (.inl (f0, a.front)))
  else if k = 2 then (1, some (.inl (f0, arrApp f1 (arrApp a.front f1d))))
  else if k = 3 then (0, some (.inl (arrClip [], arrApp f1 f1d)))
  else if k = 4 then (1, some (.inl (a.port, arrApp f1 f3)))
  else if k = 5 then (1, some (.inl (f0, arrApp a.front f1d)))
  else if k = 6 then (0, some (.inr (some ⟨[], Nat.zero_le _⟩, arrClip [])))
  else if k = 7 then (2, some (.inr (itemsCons (holeItem a.port a.front) b.items, arrApp a.front b.front)))
  else if k = 8 then (1, some (.inr (itemsCons (legItem f0) a.items, arrApp f0 a.front)))
  else (0, none)

variable (n N Dn) in
/-- One step of the machine on a stack. -/
abbrev arrStep : List (ArrVal n N Dn) → ArrFTok n N → List (ArrVal n N Dn) :=
  finStackStep (arrDflt n N Dn) (arrDelta n N Dn)

end Machine

/-! ## The tokens of a symbolic disc -/

section Tokens

variable {n N Dn : ℕ} {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram) (lo : Letter → Fin n)

/-- The string `i` of a token, spelled, read in the letters and cut. -/
def arrStr (t : DTok P) (i : ℕ) : ArrBW n N := arrClip ((spellW Cat ws (t.2.1.getD i [])).map lo)

/-- The dual of the string `i` of a token, spelled, read in the letters and cut. -/
def arrDualStr (t : DTok P) (i : ℕ) : ArrBW n N :=
  arrClip ((dualStr (plusKinds Cat ws) (spellW Cat ws (t.2.1.getD i []))).map lo)

/-- **The token read by the machine** of a token. -/
def arrFTok (t : DTok P) : ArrFTok n N :=
  (⟨min t.1 12, by omega⟩, arrStr Cat ws lo t 0, arrStr Cat ws lo t 1, arrDualStr Cat ws lo t 1,
    arrStr Cat ws lo t 3)

/-- **The items of the arrangement of a body**, from the left: a hole with the port and front of every disc, a leg
with the words of the letters of every leg. -/
def arrBodyItems : Body Letter (Piece P) → List (ArrItem n)
  | .nil => []
  | .disc d r => .hole (d.port.map lo) ((Disc.front (plusKinds Cat ws) d).map lo) [] [] :: arrBodyItems r
  | .leg w r => .leg (leafCode (w.map lo)) [] :: arrBodyItems r

/-- The stack letter of a disc. -/
def arrDiscVal (d : Disc Letter (Piece P)) : ArrVal n N Dn :=
  .inl (arrClip (d.port.map lo), arrClip ((Disc.front (plusKinds Cat ws) d).map lo))

/-- The stack letter of a body. -/
def arrBodyVal (b : Body Letter (Piece P)) : ArrVal n N Dn :=
  .inr (itemsClip (arrBodyItems Cat ws lo b), arrClip ((Body.front (plusKinds Cat ws) b).map lo))

private theorem arr_fold_cons (a : DTok P) (ts : List (DTok P)) (s : List (ArrVal n N Dn)) :
    ((a :: ts).map (arrFTok (N := N) Cat ws lo)).reverse.foldl (arrStep n N Dn) s =
      arrStep n N Dn (((ts.map (arrFTok Cat ws lo)).reverse.foldl (arrStep n N Dn) s)) (arrFTok Cat ws lo a) := by
  rw [List.map_cons, List.reverse_cons, List.foldl_append]
  rfl

private theorem arr_fold_append (ts us : List (DTok P)) (s : List (ArrVal n N Dn)) :
    ((ts ++ us).map (arrFTok (N := N) Cat ws lo)).reverse.foldl (arrStep n N Dn) s =
      (ts.map (arrFTok Cat ws lo)).reverse.foldl (arrStep n N Dn)
        ((us.map (arrFTok Cat ws lo)).reverse.foldl (arrStep n N Dn) s) := by
  rw [List.map_append, List.reverse_append, List.foldl_append]

/-- A composite leaves the stack unchanged. -/
theorem arrFold_term : ∀ (t : STerm P) (s : List (ArrVal n N Dn)),
    ((Term.stoks t).map (arrFTok (N := N) Cat ws lo)).reverse.foldl (arrStep n N Dn) s = s
  | .atom _, s => by
      simp [Term.stoks, arrStep, finStackStep, arrDelta, arrFTok, pushOf]
  | .ident _, s => by
      simp [Term.stoks, arrStep, finStackStep, arrDelta, arrFTok, pushOf]
  | .comp f g, s => by
      rw [Term.stoks, arr_fold_cons, arr_fold_append, arrFold_term g, arrFold_term f]
      simp [arrStep, finStackStep, arrDelta, arrFTok, pushOf]
  | .tensor f g, s => by
      rw [Term.stoks, arr_fold_cons, arr_fold_append, arrFold_term g, arrFold_term f]
      simp [arrStep, finStackStep, arrDelta, arrFTok, pushOf]

mutual
/-- **A disc leaves its port and front on the stack.** -/
theorem arrFold_disc : ∀ (d : SDisc P) (d' : Disc Letter (Piece P)), DRel Cat ws d d' → ∀ s : List (ArrVal n N Dn),
    ((Disc.stoks Cat ws d).map (arrFTok (N := N) Cat ws lo)).reverse.foldl (arrStep n N Dn) s =
      arrDiscVal Cat ws lo d' :: s
  | .local p none b, .local p' none b', h, s => by
      rw [Disc.stoks, arr_fold_cons, arrFold_body b b' h.2]
      simp [arrStep, finStackStep, arrDelta, arrFTok, arrStr, pushOf, arrBodyVal, arrDiscVal, ArrVal.front, h.1,
        Disc.port, Disc.front]
  | .local p (some l) b, .local p' (some l') b', h, s => by
      rw [Disc.stoks, arr_fold_cons, arr_fold_append, arrFold_term, arrFold_body b b' h.2.2]
      simp [arrStep, finStackStep, arrDelta, arrFTok, arrStr, pushOf, arrBodyVal, arrDiscVal, ArrVal.front, h.1,
        Disc.port, Disc.front]
  | .wrap p X chi d, .wrap p' X' chi' d', h, s => by
      rw [Disc.stoks, arr_fold_cons, arr_fold_append, arrFold_term, arrFold_disc d d' h.2.2.2]
      simp [arrStep, finStackStep, arrDelta, arrFTok, arrStr, arrDualStr, pushOf, arrDiscVal, ArrVal.front, h.1,
        h.2.1, Disc.port, Disc.front, arrApp_clip]
  | .bend X, .bend X', h, s => by
      have h' : spellW Cat ws X = X' := h
      rw [Disc.stoks]
      simp [arrStep, finStackStep, arrDelta, arrFTok, arrStr, arrDualStr, pushOf, arrDiscVal, h', Disc.port,
        Disc.front, arrApp_clip]
  | .pairing d L Y R a, .pairing d' L' Y' R' a', h, s => by
      rw [Disc.stoks, arr_fold_cons, arrFold_disc d d' h.1]
      simp [arrStep, finStackStep, arrDelta, arrFTok, arrStr, pushOf, arrDiscVal, ArrVal.port, h.2.1, h.2.2.2.1,
        Disc.port, Disc.front, arrApp_clip]
  | .bendFront p d X, .bendFront p' d' X', h, s => by
      rw [Disc.stoks, arr_fold_cons, arrFold_disc d d' h.2.1]
      simp [arrStep, finStackStep, arrDelta, arrFTok, arrStr, arrDualStr, pushOf, arrDiscVal, ArrVal.front, h.1,
        h.2.2, Disc.port, Disc.front, arrApp_clip]
  | .local _ none _, .local _ (some _) _, h, _ => h.elim
  | .local _ (some _) _, .local _ none _, h, _ => h.elim
  | .local _ _ _, .wrap _ _ _ _, h, _ => by cases ‹Option _› <;> exact h.elim
  | .local _ _ _, .bend _, h, _ => by cases ‹Option _› <;> exact h.elim
  | .local _ _ _, .pairing _ _ _ _ _, h, _ => by cases ‹Option _› <;> exact h.elim
  | .local _ _ _, .bendFront _ _ _, h, _ => by cases ‹Option _› <;> exact h.elim
  | .wrap _ _ _ _, .local _ _ _, h, _ => by cases h
  | .wrap _ _ _ _, .bend _, h, _ => h.elim
  | .wrap _ _ _ _, .pairing _ _ _ _ _, h, _ => h.elim
  | .wrap _ _ _ _, .bendFront _ _ _, h, _ => h.elim
  | .bend _, .local _ _ _, h, _ => by cases h
  | .bend _, .wrap _ _ _ _, h, _ => h.elim
  | .bend _, .pairing _ _ _ _ _, h, _ => h.elim
  | .bend _, .bendFront _ _ _, h, _ => h.elim
  | .pairing _ _ _ _ _, .local _ _ _, h, _ => by cases h
  | .pairing _ _ _ _ _, .wrap _ _ _ _, h, _ => h.elim
  | .pairing _ _ _ _ _, .bend _, h, _ => h.elim
  | .pairing _ _ _ _ _, .bendFront _ _ _, h, _ => h.elim
  | .bendFront _ _ _, .local _ _ _, h, _ => by cases h
  | .bendFront _ _ _, .wrap _ _ _ _, h, _ => h.elim
  | .bendFront _ _ _, .bend _, h, _ => h.elim
  | .bendFront _ _ _, .pairing _ _ _ _ _, h, _ => h.elim

/-- **A body leaves its items and front on the stack.** -/
theorem arrFold_body : ∀ (b : SBody P) (b' : Body Letter (Piece P)),
    BodyRel (spellW Cat ws) (PieceRep Cat ws) (LocalRep Cat ws) b b' → ∀ s : List (ArrVal n N Dn),
    ((Body.stoks Cat ws b).map (arrFTok (N := N) Cat ws lo)).reverse.foldl (arrStep n N Dn) s =
      arrBodyVal Cat ws lo b' :: s
  | .nil, .nil, _, s => by
      rw [Body.stoks]
      simp [arrStep, finStackStep, arrDelta, arrFTok, pushOf, arrBodyVal, arrBodyItems, itemsClip, Body.front]
  | .disc d r, .disc d' r', h, s => by
      rw [Body.stoks, arr_fold_cons, arr_fold_append, arrFold_body r r' h.2, arrFold_disc d d' h.1]
      simp [arrStep, finStackStep, arrDelta, arrFTok, pushOf, arrBodyVal, arrDiscVal, arrBodyItems, itemsClip,
        ArrVal.front, ArrVal.port, ArrVal.items, Body.front, holeItem_clip, arrApp_clip]
  | .leg w r, .leg w' r', h, s => by
      rw [Body.stoks, arr_fold_cons, arrFold_body r r' h.2]
      simp [arrStep, finStackStep, arrDelta, arrFTok, arrStr, pushOf, arrBodyVal, arrBodyItems, itemsClip,
        ArrVal.front, ArrVal.items, Body.front, legItem_clip, arrApp_clip, h.1]
  | .nil, .disc _ _, h, _ => h.elim
  | .nil, .leg _ _, h, _ => h.elim
  | .disc _ _, .nil, h, _ => h.elim
  | .disc _ _, .leg _ _, h, _ => h.elim
  | .leg _ _, .nil, h, _ => h.elim
  | .leg _ _, .disc _ _, h, _ => h.elim
end

end Tokens

end SymPlGH.Paper.Section14Record
