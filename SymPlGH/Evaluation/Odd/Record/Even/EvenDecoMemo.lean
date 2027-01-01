module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenDecoHandles

/-!
# The read cups over the decorated program, by their memoisation keys

See Lemma 14.37.

The turn slots of the read cup of the port `(j, b)` are, at the live labelling, the decorated word of the port under an
accumulated member `g` followed by its genuine dual (`cupSel`). The read cup is therefore a function of the key
`(j, b, g)`, the twist and the column alone (`readCupM`): at a concatenation the split step calls the keys of the two
children with the same `g`, at a decoration the child with `g` times the decoration. Its specification
(`readCupM_spec`) is that of the split step at the slots `cupSel (j, b) g`. It is proved through
`readCupStep_rep`, applied to the handle that reads a key where the slots are those of the key and the
letter-by-letter handle elsewhere: the split step only passes the slots of the children's keys.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.NativeOwner
open SymPlGH.Record.Direct (DecoProgram DecoNode DecoLetter DecoWord Letter Word WordProgram OExpr Forced
  readCup readCap dualLetter portWordAt cupRep capRep eraseDecorated)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}

/-! ## The slots of the read cups of the children -/

section Slots

variable {P : DecoProgram} (D : DecoReading R)

/-- The word of node `i` of the erased program has length `P.len i`. -/
theorem length_pw_erase (i : ℕ) (b : Bool) : (pw (eraseDecorated P) i b).length = P.len i := by
  rw [pw_erase, List.length_map, length_decoWordAt]

/-- The selected word of a reference to node `i` has length `P.len i`. -/
theorem length_den_ref (i : ℕ) (g : R.Perms) (b : Bool) : (DecoSel.den P D (.ref i g b)).length = P.len i := by
  simp [DecoSel.den]

/-- The selected word of the cup selection at `q` is the reference to node `q.1` in both orientations. -/
theorem den_cupSel (q : ℕ × Bool) (g : R.Perms) :
    DecoSel.den P D (cupSel q g) = DecoSel.den P D (.ref q.1 g (!q.2)) ++ DecoSel.den P D (.ref q.1 g q.2) := rfl

/-- A list with four parts of known lengths splits back into them by `take` and `drop`. -/
theorem split4 {α : Type} (A B C E : List α) {n m : ℕ} (hA : A.length = n) (hB : B.length = m)
    (hC : C.length = m) :
    ((A ++ B) ++ (C ++ E)).take n ++ ((A ++ B) ++ (C ++ E)).drop (n + (m + m)) = A ++ E ∧
      (((A ++ B) ++ (C ++ E)).drop n).take (m + m) = B ++ C := by
  subst hA hB
  have e : (A ++ B) ++ (C ++ E) = A ++ ((B ++ C) ++ E) := by simp
  rw [e]
  constructor
  · have h2 : A ++ (B ++ C ++ E) = (A ++ (B ++ C)) ++ E := by simp
    have h3 : A.length + (B.length + B.length) = (A ++ (B ++ C)).length := by simp [hC]
    rw [List.take_left' rfl, h3, h2, List.drop_left' rfl]
  · rw [List.drop_left' rfl, show B.length + B.length = (B ++ C).length by simp [hC], List.take_left' rfl]

/-- **The slots of the read cups of the two parts of a concatenation**: the split step passes the slots of the keys of
the children. -/
theorem den_cupSel_split {i l r : ℕ} (hn : P.node i = .cat l r) (hl : l < i) (hr : r < i) (g : R.Perms) (b : Bool) :
    DecoSel.den P D (DecoSel.cat (DecoSel.take P D (P.len (if b then r else l)) (cupSel (i, b) g))
        (DecoSel.drop P D (P.len (if b then r else l) + (P.len (if b then l else r) + P.len (if b then l else r)))
          (cupSel (i, b) g))) = DecoSel.den P D (cupSel ((if b then r else l), b) g) ∧
      DecoSel.den P D (DecoSel.take P D (P.len (if b then l else r) + P.len (if b then l else r))
        (DecoSel.drop P D (P.len (if b then r else l)) (cupSel (i, b) g))) =
        DecoSel.den P D (cupSel ((if b then l else r), b) g) := by
  have W0 := decoWordAt_cat hn hl hr
  simp only [DecoSel.den_cat, DecoSel.den_take, DecoSel.den_drop, den_cupSel, DecoSel.den_ref]
  cases b
  · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte]
    rw [W0 true, W0 false]
    simp only [↓reduceIte, Bool.false_eq_true, List.map_append]
    exact split4 _ _ _ _ (by simp) (by simp) (by simp)
  · simp only [Bool.not_true, ↓reduceIte]
    rw [W0 true, W0 false]
    simp only [↓reduceIte, Bool.false_eq_true, List.map_append]
    exact split4 _ _ _ _ (by simp) (by simp) (by simp)

end Slots

/-! ## The read cup by its key -/

section ReadCup

variable (lo : Letter → Fin R.letters) (letterCup : ∀ a : Letter, OExpr R.signature [] [lo a, lo (dualLetter a)])
  (P : DecoProgram) (D : DecoReading R) (T : EvenTables M hsize Λ val)
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (carries : Fin R.signature.coupons → Bool)
  (leaf : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v), Expr.Labels R.Perms R.readerCount e →
    R.Perms → SelWord R → Fin M.blocks → T.Entry)
  (letterH : Letter → R.Perms → (decoAlg P D).Sel → Fin M.blocks → T.Entry)
  (idF : R.Perms → (decoAlg P D).Sel → Fin M.blocks → T.Entry)

/-- **The read cup of the port `(j, b)` by its key** `(j, b, g)` (Lemma 14.37): its slots are `cupSel (j, b) g`; a
concatenation is the split step of the keys of its children, a dual the child in the other orientation, a decoration
the child with the decoration composed into `g`, otherwise letter by letter. -/
def readCupM (j : ℕ) (b : Bool) (g h : R.Perms) (col : Fin M.blocks) : T.Entry :=
  match P.node j with
  | .cat l r =>
      if _hl : l < j then
        if _hr : r < j then
          if b then
            readCupStep (decoAlg P D) T (P.len r) (P.len l) (fun h' _ c' => readCupM r true g h' c')
              (fun h' _ c' => readCupM l true g h' c') idF idF h (cupSel (j, true) g) col
          else
            readCupStep (decoAlg P D) T (P.len l) (P.len r) (fun h' _ c' => readCupM l false g h' c')
              (fun h' _ c' => readCupM r false g h' c') idF idF h (cupSel (j, false) g) col
        else readCupM l b g h col
      else if _hr : r < j then readCupM r b g h col
      else readCupL lo letterCup (decoAlg P D) T couponOut carries leaf letterH (pw (eraseDecorated P) j b) h
        (cupSel (j, b) g) col
  | .dual i =>
      if _hi : i < j then readCupM i (!b) g h col
      else readCupL lo letterCup (decoAlg P D) T couponOut carries leaf letterH (pw (eraseDecorated P) j b) h
        (cupSel (j, b) g) col
  | .deco k i =>
      if _hi : i < j then readCupM i b (g * D.decoVal k) h col
      else readCupL lo letterCup (decoAlg P D) T couponOut carries leaf letterH (pw (eraseDecorated P) j b) h
        (cupSel (j, b) g) col
  | _ => readCupL lo letterCup (decoAlg P D) T couponOut carries leaf letterH (pw (eraseDecorated P) j b) h
      (cupSel (j, b) g) col
termination_by j
decreasing_by all_goals assumption

open Classical in
/-- The read cup reading the key `(j, b, g)` at its slots and letter by letter elsewhere. -/
def readCupC (j : ℕ) (b : Bool) (g : R.Perms) (h : R.Perms) (τ : (decoAlg P D).Sel) (col : Fin M.blocks) : T.Entry :=
  if (decoAlg P D).den τ = (decoAlg P D).den (cupSel (j, b) g) then
    readCupM lo letterCup P D T couponOut carries leaf letterH idF j b g h col
  else readCupL lo letterCup (decoAlg P D) T couponOut carries leaf letterH (pw (eraseDecorated P) j b) h τ col

end ReadCup

/-- The split step depends on its handles only at the slots it passes them. -/
theorem readCupStep_congr {A : SelAlg R} {T : EvenTables M hsize Λ val} (nx ny : ℕ)
    {FX FX' FY FY' : R.Perms → A.Sel → Fin M.blocks → T.Entry} (idx idxv : R.Perms → A.Sel → Fin M.blocks → T.Entry)
    (h : R.Perms) (τ : A.Sel) (col : Fin M.blocks)
    (hX : ∀ c', FX h (A.cat (A.take nx τ) (A.drop (nx + (ny + ny)) τ)) c' =
      FX' h (A.cat (A.take nx τ) (A.drop (nx + (ny + ny)) τ)) c')
    (hY : ∀ c', FY 1 (A.take (ny + ny) (A.drop nx τ)) c' = FY' 1 (A.take (ny + ny) (A.drop nx τ)) c') :
    readCupStep A T nx ny FX FY idx idxv h τ col = readCupStep A T nx ny FX' FY' idx idxv h τ col := by
  unfold readCupStep
  rw [hX]
  simp only [hY]

section ReadCupSpec

variable {lo : Letter → Fin R.letters} {letterCup : ∀ a : Letter, OExpr R.signature [] [lo a, lo (dualLetter a)]}
  {P : DecoProgram} {D : DecoReading R} {T : EvenTables M hsize Λ val}
  {couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R}
  {carries : Fin R.signature.coupons → Bool}
  {leaf : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v), Expr.Labels R.Perms R.readerCount e →
    R.Perms → SelWord R → Fin M.blocks → T.Entry}
  {letterH : Letter → R.Perms → (decoAlg P D).Sel → Fin M.blocks → T.Entry}
  {idF : R.Perms → (decoAlg P D).Sel → Fin M.blocks → T.Entry}

/-- **The read cup by its key represents the read cup of the port at the slots of the key**, through the handle
reading the key at its slots and letter by letter elsewhere (Lemmas 14.23 and 14.37), when the leaves represent their
full rows at their output words on line letters. -/
theorem readCupC_rep_out (W : WordLines M)
    (couponLetters : ∀ k g (su : SelWord R), su.letters = R.signature.input k →
      (couponOut k g su).letters = R.signature.output k)
    (couponSel : CouponSelL laws couponOut carries M.isLine)
    (hFcup : ∀ a, Forced R laws (letterCup a))
    (cups : ∀ a, SymPlGH.Record.Direct.MapRep R.letterDim R.signatureMat (letterCup a) (cupRep 1))
    (hbank : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v) (ℓ : Expr.Labels R.Perms R.readerCount e)
      (h : R.Perms) (su sv : SelWord R) (eu : su.letters = u) (ev : sv.letters = v) (c : Fin M.blocks),
      R.ConsistentNode laws e ℓ → KeepsSel laws couponOut e → LineExpr M e →
      sv = outSel couponOut e ℓ (SelWord.move h su) → InLines T.rep (W.fullRowOf hsize e ℓ h su sv eu ev c))
    (hleaf : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v) (ℓ : Expr.Labels R.Perms R.readerCount e)
      (h : R.Perms) (su sv : SelWord R) (eu : su.letters = u) (ev : sv.letters = v) (c : Fin M.blocks),
      e.IsLeaf carries → R.ConsistentNode laws e ℓ → LineExpr M e → sv = outSel couponOut e ℓ (SelWord.move h su) →
      T.Represents (leaf e ℓ h su c) (W.fullRowOf hsize e ℓ h su sv eu ev c))
    (hletter : ∀ a,
      ReadCupRep (laws := laws) (hsize := hsize) lo letterCup (decoAlg P D) T couponOut (letterH a) W [a])
    (hid : ∀ w, IdRep (decoAlg P D) T idF W w) :
    ∀ (j : ℕ) (b : Bool) (g : R.Perms),
      ReadCupRep (laws := laws) (hsize := hsize) lo letterCup (decoAlg P D) T couponOut
        (fun h τ col => readCupC lo letterCup P D T couponOut carries leaf letterH idF j b g h τ col) W
        (pw (eraseDecorated P) j b) := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j IH =>
  intro b g
  have fb := readCupL_spec_out W couponLetters couponSel hFcup cups hbank hleaf hletter (pw (eraseDecorated P) j b)
  intro hl ℓ h h' hc hh τ hτ su eu sv ev col hsv
  beta_reduce
  unfold readCupC
  split_ifs with hd
  swap
  · exact fb hl ℓ h h' hc hh τ hτ su eu sv ev col hsv
  -- the slots are those of the key
  have hτk : (decoAlg P D).den (cupSel (j, b) g) =
      outSel couponOut (readCup lo letterCup (pw (eraseDecorated P) j b)) ℓ [] :=
    hd.symm.trans hτ
  -- a key with the same slots and port word
  have same : ∀ (i : ℕ) (b' : Bool) (g' : R.Perms), i < j → pw (eraseDecorated P) j b = pw (eraseDecorated P) i b' →
      DecoSel.den P D (cupSel (j, b) g) = DecoSel.den P D (cupSel (i, b') g') →
      T.Represents (readCupM lo letterCup P D T couponOut carries leaf letterH idF i b' g' h col)
        (W.fullRowOf hsize (readCup lo letterCup (pw (eraseDecorated P) j b)) ℓ h' su sv eu ev col) := by
    intro i b' g' hi hw hdd
    have rep := ReadCupRep.congr lo letterCup (decoAlg P D) T couponOut hw (IH i hi b' g')
    have k := rep hl ℓ h h' hc hh (cupSel (j, b) g) hτk su eu sv ev col hsv
    unfold readCupC at k
    beta_reduce at k
    simp only [show (decoAlg P D).den (cupSel (j, b) g) = (decoAlg P D).den (cupSel (i, b') g') from hdd,
      ↓reduceIte] at k
    exact k
  rw [readCupM]
  generalize hn : P.node j = nd
  cases nd with
  | cat l r =>
      by_cases hl' : l < j
      · by_cases hr' : r < j
        · simp only [hl', hr', ↓reduceDIte]
          have hW0 := pwE_cat hn hl' hr' b
          have hs := den_cupSel_split D hn hl' hr' g b
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte] at hW0 hs ⊢
            have rep := ReadCupRep.congr lo letterCup (decoAlg P D) T couponOut hW0
              (readCupStep_rep W couponLetters hFcup cups hbank _ _ (IH l hl' false g) (IH r hr' false g)
                (hid _) (hid _))
            have k := rep hl ℓ h h' hc hh (cupSel (j, false) g) hτk su eu sv ev col hsv
            rw [length_pw_erase, length_pw_erase] at k
            rw [readCupStep_congr (A := decoAlg P D) (T := T) _ _ idF idF h
              (show (decoAlg P D).Sel from cupSel (j, false) g) col (fun c' => ?_) (fun c' => ?_)] at k
            · exact k
            · unfold readCupC; split_ifs with hcd
              · rfl
              · exact (hcd hs.1).elim
            · unfold readCupC; split_ifs with hcd
              · rfl
              · exact (hcd hs.2).elim
          · simp only [↓reduceIte] at hW0 hs ⊢
            have rep := ReadCupRep.congr lo letterCup (decoAlg P D) T couponOut hW0
              (readCupStep_rep W couponLetters hFcup cups hbank _ _ (IH r hr' true g) (IH l hl' true g)
                (hid _) (hid _))
            have k := rep hl ℓ h h' hc hh (cupSel (j, true) g) hτk su eu sv ev col hsv
            rw [length_pw_erase, length_pw_erase] at k
            rw [readCupStep_congr (A := decoAlg P D) (T := T) _ _ idF idF h
              (show (decoAlg P D).Sel from cupSel (j, true) g) col (fun c' => ?_) (fun c' => ?_)] at k
            · exact k
            · unfold readCupC; split_ifs with hcd
              · rfl
              · exact (hcd hs.1).elim
            · unfold readCupC; split_ifs with hcd
              · rfl
              · exact (hcd hs.2).elim
        · simp only [hl', hr', ↓reduceDIte]
          exact same l b g hl' (pwE_left hn hl' hr' b)
            (by simp only [den_cupSel, DecoSel.den_ref, decoWordAt_cat_left hn hl' hr'])
      · by_cases hr' : r < j
        · simp only [hl', hr', ↓reduceDIte]
          exact same r b g hr' (pwE_right hn hl' hr' b)
            (by simp only [den_cupSel, DecoSel.den_ref, decoWordAt_cat_right hn hl' hr'])
        · simp only [hl', hr', ↓reduceDIte]
          exact fb hl ℓ h h' hc hh _ hτk su eu sv ev col hsv
  | dual i =>
      by_cases hi : i < j
      · simp only [hi, ↓reduceDIte]
        refine same i (!b) g hi (pwE_dual hn hi b) ?_
        simp only [den_cupSel, DecoSel.den_ref, decoWordAt_dual hn hi, Bool.not_not]
      · simp only [hi, ↓reduceDIte]
        exact fb hl ℓ h h' hc hh _ hτk su eu sv ev col hsv
  | deco k i =>
      by_cases hi : i < j
      · simp only [hi, ↓reduceDIte]
        refine same i b (g * D.decoVal k) hi (pwE_deco hn hi b) ?_
        simp only [den_cupSel, DecoSel.den_ref, map_decoWordAt_deco D hn hi]
      · simp only [hi, ↓reduceDIte]
        exact fb hl ℓ h h' hc hh _ hτk su eu sv ev col hsv
  | empty => exact fb hl ℓ h h' hc hh _ hτk su eu sv ev col hsv
  | letter p => exact fb hl ℓ h h' hc hh _ hτk su eu sv ev col hsv

end ReadCupSpec

/-! ## The read cap by its key -/

section CapSlots

variable {P : DecoProgram} (D : DecoReading R)

/-- The selected word of the cap selection at `q` is the reference to node `q.1` in both orientations. -/
theorem den_capSel (q : ℕ × Bool) (g : R.Perms) :
    DecoSel.den P D (capSel q g) = DecoSel.den P D (.ref q.1 g q.2) ++ DecoSel.den P D (.ref q.1 g (!q.2)) := rfl

/-- Moving the cap selection by `h` is the cap selection at the moved label. -/
theorem den_move_capSel (q : ℕ × Bool) (g h : R.Perms) :
    DecoSel.den P D (DecoSel.move h (capSel q g)) = DecoSel.den P D (capSel q (h * g)) := by
  rw [DecoSel.den_move, den_capSel, den_capSel, SelWord.move_append]
  simp only [DecoSel.den_ref, D.move_map_selOf]

/-- `(l.take (n + m)).drop n = (l.drop n).take m`. -/
theorem take_drop_take {α : Type} (l : List α) (n m : ℕ) : (l.take (n + m)).drop n = (l.drop n).take m := by
  rw [List.drop_take]; congr 1; omega

/-- **The slots and inputs of the read caps of the two parts of a concatenation**. -/
theorem den_capSel_split {i l r : ℕ} (hn : P.node i = .cat l r) (hl : l < i) (hr : r < i) (g : R.Perms) (b : Bool) :
    let x := if b then r else l
    let y := if b then l else r
    DecoSel.den P D (DecoSel.take P D (P.len x + P.len x) (DecoSel.drop P D (P.len y) (capSel (i, b) g))) =
        DecoSel.den P D (capSel (x, b) g) ∧
      DecoSel.den P D (DecoSel.cat (DecoSel.take P D (P.len y) (capSel (i, b) g))
        (DecoSel.drop P D (P.len y + (P.len x + P.len x)) (capSel (i, b) g))) = DecoSel.den P D (capSel (y, b) g) := by
  intro x y
  have W0 := decoWordAt_cat hn hl hr
  simp only [DecoSel.den_cat, DecoSel.den_take, DecoSel.den_drop, den_capSel, DecoSel.den_ref]
  cases b
  · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, x, y]
    rw [W0 true, W0 false]
    simp only [↓reduceIte, Bool.false_eq_true, List.map_append]
    obtain ⟨h1, h2⟩ := split4 (List.map (D.selOf g) (decoWordAt P r false))
      (List.map (D.selOf g) (decoWordAt P l false)) (List.map (D.selOf g) (decoWordAt P l true))
      (List.map (D.selOf g) (decoWordAt P r true)) (n := P.len r) (m := P.len l) (by simp) (by simp) (by simp)
    exact ⟨h2, h1⟩
  · simp only [Bool.not_true, ↓reduceIte, x, y]
    rw [W0 true, W0 false]
    simp only [↓reduceIte, Bool.false_eq_true, List.map_append]
    obtain ⟨h1, h2⟩ := split4 (List.map (D.selOf g) (decoWordAt P l true))
      (List.map (D.selOf g) (decoWordAt P r true)) (List.map (D.selOf g) (decoWordAt P r false))
      (List.map (D.selOf g) (decoWordAt P l false)) (n := P.len l) (m := P.len r) (by simp) (by simp) (by simp)
    exact ⟨h2, h1⟩

end CapSlots

section ReadCap

variable (lo : Letter → Fin R.letters) (letterCap : ∀ a : Letter, OExpr R.signature [lo (dualLetter a), lo a] [])
  (hF : ∀ a, Forced R laws (letterCap a)) (P : DecoProgram) (D : DecoReading R) (T : EvenTables M hsize Λ val)
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (carries : Fin R.signature.coupons → Bool)
  (leaf : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v), Expr.Labels R.Perms R.readerCount e →
    R.Perms → SelWord R → Fin M.blocks → T.Entry)
  (idF : R.Perms → (decoAlg P D).Sel → Fin M.blocks → T.Entry)

/-- **The read cap of the port `(j, b)` by its key** `(j, b, g)` at the twist `h` (Lemma 14.37): its slots are
`capSel (j, b) g` and its input is `capSel (j, b) (h⁻¹ * g)`, the slots moved back by the twist. -/
def readCapM (j : ℕ) (b : Bool) (g h : R.Perms) (col : Fin M.blocks) : T.Entry :=
  match P.node j with
  | .cat l r =>
      if _hl : l < j then
        if _hr : r < j then
          if b then
            readCapStep (decoAlg P D) T (P.len r) (P.len l) (fun h' _ _ c' => readCapM r true g h' c')
              (fun h' _ _ c' => readCapM l true g h' c') idF idF h (capSel (j, true) (h⁻¹ * g)) (capSel (j, true) g) col
          else
            readCapStep (decoAlg P D) T (P.len l) (P.len r) (fun h' _ _ c' => readCapM l false g h' c')
              (fun h' _ _ c' => readCapM r false g h' c') idF idF h (capSel (j, false) (h⁻¹ * g)) (capSel (j, false) g)
              col
        else readCapM l b g h col
      else if _hr : r < j then readCapM r b g h col
      else capFallback lo letterCap hF (decoAlg P D) T couponOut carries leaf (pw (eraseDecorated P) j b) h
        (capSel (j, b) (h⁻¹ * g)) (capSel (j, b) g) col
  | .dual i =>
      if _hi : i < j then readCapM i (!b) g h col
      else capFallback lo letterCap hF (decoAlg P D) T couponOut carries leaf (pw (eraseDecorated P) j b) h
        (capSel (j, b) (h⁻¹ * g)) (capSel (j, b) g) col
  | .deco k i =>
      if _hi : i < j then readCapM i b (g * D.decoVal k) h col
      else capFallback lo letterCap hF (decoAlg P D) T couponOut carries leaf (pw (eraseDecorated P) j b) h
        (capSel (j, b) (h⁻¹ * g)) (capSel (j, b) g) col
  | _ => capFallback lo letterCap hF (decoAlg P D) T couponOut carries leaf (pw (eraseDecorated P) j b) h
      (capSel (j, b) (h⁻¹ * g)) (capSel (j, b) g) col
termination_by j
decreasing_by all_goals assumption

open Classical in
/-- The read cap reading the key `(j, b, g)` at its slots and inputs, and through its expansion elsewhere. -/
def readCapC (j : ℕ) (b : Bool) (g : R.Perms) (h : R.Perms) (σ τ : (decoAlg P D).Sel) (col : Fin M.blocks) : T.Entry :=
  if (decoAlg P D).den τ = (decoAlg P D).den (capSel (j, b) g) ∧
      (decoAlg P D).den σ = (decoAlg P D).den (capSel (j, b) (h⁻¹ * g)) then
    readCapM lo letterCap hF P D T couponOut carries leaf idF j b g h col
  else capFallback lo letterCap hF (decoAlg P D) T couponOut carries leaf (pw (eraseDecorated P) j b) h σ τ col

end ReadCap

/-- The cap split step depends on its handles only at the inputs and slots it passes them. -/
theorem readCapStep_congr {A : SelAlg R} {T : EvenTables M hsize Λ val} (nx ny : ℕ)
    {FX FX' FY FY' : R.Perms → A.Sel → A.Sel → Fin M.blocks → T.Entry}
    (idy idyv : R.Perms → A.Sel → Fin M.blocks → T.Entry) (h : R.Perms) (σ τ : A.Sel) (col : Fin M.blocks)
    (hX : ∀ c', FX h (A.drop ny (A.take (ny + (nx + nx)) σ)) (A.take (nx + nx) (A.drop ny τ)) c' =
      FX' h (A.drop ny (A.take (ny + (nx + nx)) σ)) (A.take (nx + nx) (A.drop ny τ)) c')
    (hY : ∀ c', FY 1 (A.cat (A.take ny (A.move h σ)) (A.drop (ny + (nx + nx)) (A.move h σ)))
        (A.cat (A.take ny τ) (A.drop (ny + (nx + nx)) τ)) c' =
      FY' 1 (A.cat (A.take ny (A.move h σ)) (A.drop (ny + (nx + nx)) (A.move h σ)))
        (A.cat (A.take ny τ) (A.drop (ny + (nx + nx)) τ)) c') :
    readCapStep A T nx ny FX FY idy idyv h σ τ col = readCapStep A T nx ny FX' FY' idy idyv h σ τ col := by
  unfold readCapStep
  simp only [hX, hY]

section ReadCapSpec

variable {lo : Letter → Fin R.letters} {letterCap : ∀ a : Letter, OExpr R.signature [lo (dualLetter a), lo a] []}
  {hF : ∀ a, Forced R laws (letterCap a)} {P : DecoProgram} {D : DecoReading R} {T : EvenTables M hsize Λ val}
  {couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R}
  {carries : Fin R.signature.coupons → Bool}
  {leaf : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v), Expr.Labels R.Perms R.readerCount e →
    R.Perms → SelWord R → Fin M.blocks → T.Entry}
  {idF : R.Perms → (decoAlg P D).Sel → Fin M.blocks → T.Entry}

/-- The input of the second part of a cap split, moved by the twist, is the input of its key at twist `1`. -/
theorem den_capSplit_moved (σ : DecoSel R R.Perms) (nx ny : ℕ) (h : R.Perms) (s : SelWord R)
    (hs : DecoSel.den P D (DecoSel.cat (DecoSel.take P D ny σ) (DecoSel.drop P D (ny + (nx + nx)) σ)) = s) :
    (decoAlg P D).den ((decoAlg P D).cat ((decoAlg P D).take ny ((decoAlg P D).move h σ))
      ((decoAlg P D).drop (ny + (nx + nx)) ((decoAlg P D).move h σ))) = SelWord.move h s := by
  change DecoSel.den P D (DecoSel.cat (DecoSel.take P D ny (DecoSel.move h σ))
    (DecoSel.drop P D (ny + (nx + nx)) (DecoSel.move h σ))) = _
  rw [← hs]
  simp only [DecoSel.den_cat, DecoSel.den_take, DecoSel.den_drop, DecoSel.den_move]
  rw [SelWord.move_append, SelWord.move_take, SelWord.move_drop]

/-- **The read cap by its key represents the read cap of the port at the slots and inputs of the key**
(Lemmas 14.23 and 14.37), when the leaves represent their full rows at their output words on line letters. -/
theorem readCapC_rep_out (W : WordLines M)
    (couponLetters : ∀ k g (su : SelWord R), su.letters = R.signature.input k →
      (couponOut k g su).letters = R.signature.output k)
    (couponSel : CouponSelL laws couponOut carries M.isLine)
    (hsel : ∀ a, Expr.SelNodes carries (letterCap a))
    (caps : ∀ a, SymPlGH.Record.Direct.MapRep R.letterDim R.signatureMat (letterCap a) (capRep 1))
    (hbank : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v) (ℓ : Expr.Labels R.Perms R.readerCount e)
      (h : R.Perms) (su sv : SelWord R) (eu : su.letters = u) (ev : sv.letters = v) (c : Fin M.blocks),
      R.ConsistentNode laws e ℓ → KeepsSel laws couponOut e → LineExpr M e →
      sv = outSel couponOut e ℓ (SelWord.move h su) → InLines T.rep (W.fullRowOf hsize e ℓ h su sv eu ev c))
    (hleaf : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v) (ℓ : Expr.Labels R.Perms R.readerCount e)
      (h : R.Perms) (su sv : SelWord R) (eu : su.letters = u) (ev : sv.letters = v) (c : Fin M.blocks),
      e.IsLeaf carries → R.ConsistentNode laws e ℓ → LineExpr M e → sv = outSel couponOut e ℓ (SelWord.move h su) →
      T.Represents (leaf e ℓ h su c) (W.fullRowOf hsize e ℓ h su sv eu ev c))
    (hid : ∀ w, IdRep (decoAlg P D) T idF W w) :
    ∀ (j : ℕ) (b : Bool) (g : R.Perms),
      ReadCapRep (laws := laws) (hsize := hsize) lo letterCap (decoAlg P D) T couponOut
        (fun h σ τ col => readCapC lo letterCap hF P D T couponOut carries leaf idF j b g h σ τ col) W
        (pw (eraseDecorated P) j b) := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j IH =>
  intro b g
  have fb := capFallback_rep_out (A := decoAlg P D) (T := T) hF W couponLetters couponSel hsel hbank hleaf
    (pw (eraseDecorated P) j b)
  intro hl ℓ h h' hc hh σ su hσ eu τ hτ sv ev col hsv
  beta_reduce
  unfold readCapC
  split_ifs with hd
  swap
  · exact fb hl ℓ h h' hc hh σ su hσ eu τ hτ sv ev col hsv
  obtain ⟨hdτ, hdσ⟩ := hd
  have hσk : (decoAlg P D).den (capSel (j, b) (h⁻¹ * g)) = su := hdσ.symm.trans hσ
  have hτk : (decoAlg P D).den (capSel (j, b) g) =
      outSel couponOut (SymPlGH.Record.Direct.readsOn (S := R.signature)
        ((WordNode.dualWord (pw (eraseDecorated P) j b) ++ pw (eraseDecorated P) j b).map lo)) ℓ.2.1 su :=
    hdτ.symm.trans hτ
  have same : ∀ (i : ℕ) (b' : Bool) (g' : R.Perms), i < j → pw (eraseDecorated P) j b = pw (eraseDecorated P) i b' →
      (∀ k : R.Perms, DecoSel.den P D (capSel (j, b) (k * g)) = DecoSel.den P D (capSel (i, b') (k * g'))) →
      T.Represents (readCapM lo letterCap hF P D T couponOut carries leaf idF i b' g' h col)
        (W.fullRowOf hsize (readCap lo letterCap (pw (eraseDecorated P) j b)) ℓ h' su sv eu ev col) := by
    intro i b' g' hi hw hdd
    have rep := ReadCapRep.congr lo letterCap (decoAlg P D) T couponOut hw (IH i hi b' g')
    have k := rep hl ℓ h h' hc hh (capSel (j, b) (h⁻¹ * g)) su hσk eu (capSel (j, b) g) hτk sv ev col hsv
    unfold readCapC at k
    beta_reduce at k
    split_ifs at k with hc2
    · exact k
    · refine (hc2 ⟨?_, ?_⟩).elim
      · have := hdd 1; simp only [one_mul] at this; exact this
      · exact hdd h⁻¹
  rw [readCapM]
  generalize hn : P.node j = nd
  cases nd with
  | cat l r =>
      by_cases hl' : l < j
      · by_cases hr' : r < j
        · simp only [hl', hr', ↓reduceDIte]
          have hW0 := pwE_cat hn hl' hr' b
          have hs := den_capSel_split D hn hl' hr' g b
          have hs' := den_capSel_split D hn hl' hr' (h⁻¹ * g) b
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte] at hW0 hs hs' ⊢
            have rep := ReadCapRep.congr lo letterCap (decoAlg P D) T couponOut hW0
              (readCapStep_rep W couponLetters hF caps hbank _ _ (IH l hl' false g) (IH r hr' false g)
                (hid _) (hid _))
            have k := rep hl ℓ h h' hc hh (capSel (j, false) (h⁻¹ * g)) su hσk eu (capSel (j, false) g) hτk sv ev
              col hsv
            rw [length_pw_erase, length_pw_erase] at k
            rw [readCapStep_congr (A := decoAlg P D) (T := T) _ _ idF idF h
              (show (decoAlg P D).Sel from capSel (j, false) (h⁻¹ * g))
              (show (decoAlg P D).Sel from capSel (j, false) g) col (fun c' => ?_) (fun c' => ?_)] at k
            · exact k
            · unfold readCapC; split_ifs with hcd
              · rfl
              · refine (hcd ⟨hs.1, ?_⟩).elim
                change DecoSel.den P D (DecoSel.drop P D _ (DecoSel.take P D _ _)) = _
                rw [DecoSel.den_drop, DecoSel.den_take, take_drop_take, ← DecoSel.den_drop P D, ← DecoSel.den_take P D]
                exact hs'.1
            · unfold readCapC; split_ifs with hcd
              · rfl
              · refine (hcd ⟨hs.2, ?_⟩).elim
                rw [den_capSplit_moved _ _ _ h _ hs'.2]
                change SelWord.move h (DecoSel.den P D (capSel (r, false) (h⁻¹ * g))) =
                  DecoSel.den P D (capSel (r, false) (1⁻¹ * g))
                rw [← DecoSel.den_move, den_move_capSel, mul_inv_cancel_left, inv_one, one_mul]
          · simp only [↓reduceIte] at hW0 hs hs' ⊢
            have rep := ReadCapRep.congr lo letterCap (decoAlg P D) T couponOut hW0
              (readCapStep_rep W couponLetters hF caps hbank _ _ (IH r hr' true g) (IH l hl' true g)
                (hid _) (hid _))
            have k := rep hl ℓ h h' hc hh (capSel (j, true) (h⁻¹ * g)) su hσk eu (capSel (j, true) g) hτk sv ev col hsv
            rw [length_pw_erase, length_pw_erase] at k
            rw [readCapStep_congr (A := decoAlg P D) (T := T) _ _ idF idF h
              (show (decoAlg P D).Sel from capSel (j, true) (h⁻¹ * g)) (show (decoAlg P D).Sel from capSel (j, true) g)
              col (fun c' => ?_) (fun c' => ?_)] at k
            · exact k
            · unfold readCapC; split_ifs with hcd
              · rfl
              · refine (hcd ⟨hs.1, ?_⟩).elim
                change DecoSel.den P D (DecoSel.drop P D _ (DecoSel.take P D _ _)) = _
                rw [DecoSel.den_drop, DecoSel.den_take, take_drop_take, ← DecoSel.den_drop P D, ← DecoSel.den_take P D]
                exact hs'.1
            · unfold readCapC; split_ifs with hcd
              · rfl
              · refine (hcd ⟨hs.2, ?_⟩).elim
                rw [den_capSplit_moved _ _ _ h _ hs'.2]
                change SelWord.move h (DecoSel.den P D (capSel (l, true) (h⁻¹ * g))) =
                  DecoSel.den P D (capSel (l, true) (1⁻¹ * g))
                rw [← DecoSel.den_move, den_move_capSel, mul_inv_cancel_left, inv_one, one_mul]
        · simp only [hl', hr', ↓reduceDIte]
          exact same l b g hl' (pwE_left hn hl' hr' b)
            (fun k => by simp only [den_capSel, DecoSel.den_ref, decoWordAt_cat_left hn hl' hr'])
      · by_cases hr' : r < j
        · simp only [hl', hr', ↓reduceDIte]
          exact same r b g hr' (pwE_right hn hl' hr' b)
            (fun k => by simp only [den_capSel, DecoSel.den_ref, decoWordAt_cat_right hn hl' hr'])
        · simp only [hl', hr', ↓reduceDIte]
          exact fb hl ℓ h h' hc hh _ su hσk eu _ hτk sv ev col hsv
  | dual i =>
      by_cases hi : i < j
      · simp only [hi, ↓reduceDIte]
        refine same i (!b) g hi (pwE_dual hn hi b) (fun k => ?_)
        simp only [den_capSel, DecoSel.den_ref, decoWordAt_dual hn hi, Bool.not_not]
      · simp only [hi, ↓reduceDIte]
        exact fb hl ℓ h h' hc hh _ su hσk eu _ hτk sv ev col hsv
  | deco k i =>
      by_cases hi : i < j
      · simp only [hi, ↓reduceDIte]
        refine same i b (g * D.decoVal k) hi (pwE_deco hn hi b) (fun m => ?_)
        simp only [den_capSel, DecoSel.den_ref, map_decoWordAt_deco D hn hi, mul_assoc]
      · simp only [hi, ↓reduceDIte]
        exact fb hl ℓ h h' hc hh _ su hσk eu _ hτk sv ev col hsv
  | empty => exact fb hl ℓ h h' hc hh _ su hσk eu _ hτk sv ev col hsv
  | letter p => exact fb hl ℓ h h' hc hh _ su hσk eu _ hτk sv ev col hsv

end ReadCapSpec

end SymPlGH.Evaluation.Odd.Record
