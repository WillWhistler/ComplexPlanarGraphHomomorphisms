module

public import SymPlGH.Evaluation.Odd.Record.TransportRows
public import SymPlGH.Evaluation.Odd.Record.Even.EvenStripMemo
public import SymPlGH.Evaluation.Odd.Record.Even.EvenDecoMemoSegs

/-!
# The transport of a current over the decorated program, by the segments of its word

See Section 14.

The travelling word of a transport through a port is the port word without its last letter, the current. Along the
path of the program to the last letter, the parts not holding it are whole nodes: the segments of the word
(`trSegs`), whose port words make up the travelling word (`segWord_trSegs`) and whose selected words make up its
selections (`den_trSegs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.NativeOwner
open SymPlGH.Record.Direct (DecoProgram DecoNode DecoLetter DecoWord Letter Word WordProgram OExpr Forced MapRep
  cupRep capRep dualLetter portWordAt eraseDecorated trW transportFoldS foldWord foldDual length_foldWord unbendCap)

variable {L : ExactFieldPresentation} {R : RecordDatum L}

section Segs

variable (P : DecoProgram) (D : DecoReading R)

/-- **The segments of a port word without its last letter** (Lemma 14.37), along the path to its last letter: at a
concatenation the part not holding the last letter is a segment and the path goes on in the other part, a dual flips
the orientation, a decoration composes into the accumulated member. -/
def trSegs (i : ℕ) (b : Bool) (g : R.Perms) : List (ℕ × Bool × R.Perms) :=
  match P.node i with
  | .cat l r =>
      if _hl : l < i then
        if _hr : r < i then
          if b then (if P.len l = 0 then trSegs r true g else (r, true, g) :: trSegs l true g)
          else (if P.len r = 0 then trSegs l false g else (l, false, g) :: trSegs r false g)
        else trSegs l b g
      else if _hr : r < i then trSegs r b g else []
  | .dual j => if _hj : j < i then trSegs j (!b) g else []
  | .deco k j => if _hj : j < i then trSegs j b (g * D.decoVal k) else []
  | _ => []
termination_by i
decreasing_by all_goals assumption

variable {P}

/-- **The segments make up the port word without its last letter.** -/
theorem segWord_trSegs : ∀ (i : ℕ) (b : Bool) (g : R.Perms),
    segWord P (trSegs P D i b g) = (pw (eraseDecorated P) i b).dropLast := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro b g
  rw [trSegs]
  rcases hn : P.node i with _ | p | ⟨l, r⟩ | j | ⟨k, j⟩
  · simp only [segWord, List.map_nil, List.flatten_nil]
    rw [pw_erase, decoWordAt_empty hn]
    rfl
  · simp only [segWord, List.map_nil, List.flatten_nil]
    have h1 : (pw (eraseDecorated P) i b).length = 1 := by rw [length_pw_erase, len_letter hn]
    obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp h1
    rw [hx]
    rfl
  · dsimp only
    by_cases hl : l < i
    · by_cases hr : r < i
      · simp only [hl, hr, ↓reduceDIte]
        have hW := pwE_cat hn hl hr b
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte] at hW ⊢
          by_cases h0 : P.len r = 0
          · simp only [h0, ↓reduceIte]
            rw [ih l hl, hW, List.eq_nil_of_length_eq_zero (by rw [length_pw_erase, h0] : (pw (eraseDecorated P) r
              false).length = 0), List.append_nil]
          · simp only [h0, ↓reduceIte]
            have hne : pw (eraseDecorated P) r false ≠ [] := fun e => h0 (by rw [← length_pw_erase r false, e]; rfl)
            show pw (eraseDecorated P) l false ++ segWord P (trSegs P D r false g) = _
            rw [ih r hr false g, hW, List.dropLast_append_of_ne_nil hne]
        · simp only [↓reduceIte] at hW ⊢
          by_cases h0 : P.len l = 0
          · simp only [h0, ↓reduceIte]
            rw [ih r hr, hW, List.eq_nil_of_length_eq_zero (by rw [length_pw_erase, h0] : (pw (eraseDecorated P) l
              true).length = 0), List.append_nil]
          · simp only [h0, ↓reduceIte]
            have hne : pw (eraseDecorated P) l true ≠ [] := fun e => h0 (by rw [← length_pw_erase l true, e]; rfl)
            show pw (eraseDecorated P) r true ++ segWord P (trSegs P D l true g) = _
            rw [ih l hl true g, hW, List.dropLast_append_of_ne_nil hne]
      · simp only [hl, hr, ↓reduceDIte]
        rw [ih l hl, pwE_left hn hl hr]
    · by_cases hr : r < i
      · simp only [hl, hr, ↓reduceDIte]
        rw [ih r hr, pwE_right hn hl hr]
      · simp only [hl, hr, ↓reduceDIte, segWord, List.map_nil, List.flatten_nil]
        rw [pw_erase, decoWordAt_cat_none hn hl hr]
        rfl
  · dsimp only
    by_cases hj : j < i
    · simp only [hj, ↓reduceDIte]
      rw [ih j hj, pwE_dual hn hj]
    · simp only [hj, ↓reduceDIte, segWord, List.map_nil, List.flatten_nil]
      rw [pw_erase, decoWordAt_dual_none hn hj]
      rfl
  · dsimp only
    by_cases hj : j < i
    · simp only [hj, ↓reduceDIte]
      rw [ih j hj, pwE_deco hn hj]
    · simp only [hj, ↓reduceDIte, segWord, List.map_nil, List.flatten_nil]
      rw [pw_erase, decoWordAt_deco_none hn hj]
      rfl

/-- **The selected words of the segments make up the selected port word without its last letter.** -/
theorem den_trSegs : ∀ (i : ℕ) (b : Bool) (g : R.Perms),
    (DecoSel.den P D (.ref i g (!b))).dropLast =
      ((trSegs P D i b g).map fun k => DecoSel.den P D (.ref k.1 k.2.2 (!k.2.1))).flatten := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro b g
  rw [trSegs]
  rcases hn : P.node i with _ | p | ⟨l, r⟩ | j | ⟨k, j⟩
  · simp only [List.map_nil, List.flatten_nil, DecoSel.den_ref, decoWordAt_empty hn, List.map_nil, List.dropLast_nil]
  · simp only [List.map_nil, List.flatten_nil]
    have h1 : (DecoSel.den P D (.ref i g (!b))).length = 1 := by rw [length_den_ref, len_letter hn]
    obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp h1
    rw [hx]
    rfl
  · dsimp only
    by_cases hl : l < i
    · by_cases hr : r < i
      · simp only [hl, hr, ↓reduceDIte]
        have hW := decoWordAt_cat hn hl hr (!b)
        cases b
        · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true] at hW ⊢
          have hd : DecoSel.den P D (.ref i g true) =
              DecoSel.den P D (.ref l g true) ++ DecoSel.den P D (.ref r g true) := by
            rw [DecoSel.den_ref, DecoSel.den_ref, DecoSel.den_ref, hW, List.map_append]
          by_cases h0 : P.len r = 0
          · simp only [h0, ↓reduceIte]
            have hr0 : DecoSel.den P D (.ref r g true) = [] :=
              List.eq_nil_of_length_eq_zero (by rw [length_den_ref, h0])
            rw [hd, hr0, List.append_nil]
            exact ih l hl false g
          · simp only [h0, ↓reduceIte]
            have hne : DecoSel.den P D (.ref r g true) ≠ [] := fun e => h0 (by rw [← length_den_ref D r g true, e]; rfl)
            have ihr := ih r hr false g
            simp only [Bool.not_false] at ihr
            rw [hd, List.dropLast_append_of_ne_nil hne, ihr]
            rfl
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hW ⊢
          have hd : DecoSel.den P D (.ref i g false) =
              DecoSel.den P D (.ref r g false) ++ DecoSel.den P D (.ref l g false) := by
            rw [DecoSel.den_ref, DecoSel.den_ref, DecoSel.den_ref, hW, List.map_append]
          by_cases h0 : P.len l = 0
          · simp only [h0, ↓reduceIte]
            have hl0 : DecoSel.den P D (.ref l g false) = [] :=
              List.eq_nil_of_length_eq_zero (by rw [length_den_ref, h0])
            rw [hd, hl0, List.append_nil]
            exact ih r hr true g
          · simp only [h0, ↓reduceIte]
            have hne : DecoSel.den P D (.ref l g false) ≠ [] :=
              fun e => h0 (by rw [← length_den_ref D l g false, e]; rfl)
            have ihl := ih l hl true g
            simp only [Bool.not_true] at ihl
            rw [hd, List.dropLast_append_of_ne_nil hne, ihl]
            rfl
      · simp only [hl, hr, ↓reduceDIte]
        rw [← ih l hl b g, DecoSel.den_ref, DecoSel.den_ref, decoWordAt_cat_left hn hl hr]
    · by_cases hr : r < i
      · simp only [hl, hr, ↓reduceDIte]
        rw [← ih r hr b g, DecoSel.den_ref, DecoSel.den_ref, decoWordAt_cat_right hn hl hr]
      · simp only [hl, hr, ↓reduceDIte, List.map_nil, List.flatten_nil]
        rw [DecoSel.den_ref, decoWordAt_cat_none hn hl hr]
        rfl
  · dsimp only
    by_cases hj : j < i
    · simp only [hj, ↓reduceDIte]
      rw [← ih j hj (!b) g, DecoSel.den_ref, DecoSel.den_ref, decoWordAt_dual hn hj, Bool.not_not]
    · simp only [hj, ↓reduceDIte, List.map_nil, List.flatten_nil]
      rw [DecoSel.den_ref, decoWordAt_dual_none hn hj]
      rfl
  · dsimp only
    by_cases hj : j < i
    · simp only [hj, ↓reduceDIte]
      rw [← ih j hj b (g * D.decoVal k), DecoSel.den_ref, DecoSel.den_ref, map_decoWordAt_deco D hn hj]
    · simp only [hj, ↓reduceDIte, List.map_nil, List.flatten_nil]
      rw [DecoSel.den_ref, decoWordAt_deco_none hn hj]
      rfl

/-- **The selected words of the segments read as their genuine duals, in the reverse order, make up the selected port
word read as its genuine dual without its first letter.** -/
theorem den_trSegs_dual : ∀ (i : ℕ) (b : Bool) (g : R.Perms),
    (DecoSel.den P D (.ref i g b)).tail =
      ((trSegs P D i b g).reverse.map fun k => DecoSel.den P D (.ref k.1 k.2.2 k.2.1)).flatten := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro b g
  rw [trSegs]
  rcases hn : P.node i with _ | p | ⟨l, r⟩ | j | ⟨k, j⟩
  · simp only [List.reverse_nil, List.map_nil, List.flatten_nil, DecoSel.den_ref, decoWordAt_empty hn, List.map_nil,
      List.tail_nil]
  · simp only [List.reverse_nil, List.map_nil, List.flatten_nil]
    have h1 : (DecoSel.den P D (.ref i g b)).length = 1 := by rw [length_den_ref, len_letter hn]
    obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp h1
    rw [hx]
    rfl
  · dsimp only
    by_cases hl : l < i
    · by_cases hr : r < i
      · simp only [hl, hr, ↓reduceDIte]
        have hW := decoWordAt_cat hn hl hr b
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte] at hW ⊢
          have hd : DecoSel.den P D (.ref i g false) =
              DecoSel.den P D (.ref r g false) ++ DecoSel.den P D (.ref l g false) := by
            rw [DecoSel.den_ref, DecoSel.den_ref, DecoSel.den_ref, hW, List.map_append]
          by_cases h0 : P.len r = 0
          · simp only [h0, ↓reduceIte]
            have hr0 : DecoSel.den P D (.ref r g false) = [] :=
              List.eq_nil_of_length_eq_zero (by rw [length_den_ref, h0])
            rw [hd, hr0, List.nil_append]
            exact ih l hl false g
          · simp only [h0, ↓reduceIte]
            have hne : DecoSel.den P D (.ref r g false) ≠ [] :=
              fun e => h0 (by rw [← length_den_ref D r g false, e]; rfl)
            rw [hd, List.tail_append_of_ne_nil hne, ih r hr false g, List.reverse_cons, List.map_append,
              List.flatten_append]
            simp
        · simp only [↓reduceIte] at hW ⊢
          have hd : DecoSel.den P D (.ref i g true) =
              DecoSel.den P D (.ref l g true) ++ DecoSel.den P D (.ref r g true) := by
            rw [DecoSel.den_ref, DecoSel.den_ref, DecoSel.den_ref, hW, List.map_append]
          by_cases h0 : P.len l = 0
          · simp only [h0, ↓reduceIte]
            have hl0 : DecoSel.den P D (.ref l g true) = [] :=
              List.eq_nil_of_length_eq_zero (by rw [length_den_ref, h0])
            rw [hd, hl0, List.nil_append]
            exact ih r hr true g
          · simp only [h0, ↓reduceIte]
            have hne : DecoSel.den P D (.ref l g true) ≠ [] := fun e => h0 (by rw [← length_den_ref D l g true, e]; rfl)
            rw [hd, List.tail_append_of_ne_nil hne, ih l hl true g, List.reverse_cons, List.map_append,
              List.flatten_append]
            simp
      · simp only [hl, hr, ↓reduceDIte]
        rw [← ih l hl b g, DecoSel.den_ref, DecoSel.den_ref, decoWordAt_cat_left hn hl hr]
    · by_cases hr : r < i
      · simp only [hl, hr, ↓reduceDIte]
        rw [← ih r hr b g, DecoSel.den_ref, DecoSel.den_ref, decoWordAt_cat_right hn hl hr]
      · simp only [hl, hr, ↓reduceDIte, List.reverse_nil, List.map_nil, List.flatten_nil]
        rw [DecoSel.den_ref, decoWordAt_cat_none hn hl hr]
        rfl
  · dsimp only
    by_cases hj : j < i
    · simp only [hj, ↓reduceDIte]
      rw [← ih j hj (!b) g, DecoSel.den_ref, DecoSel.den_ref, decoWordAt_dual hn hj]
    · simp only [hj, ↓reduceDIte, List.reverse_nil, List.map_nil, List.flatten_nil]
      rw [DecoSel.den_ref, decoWordAt_dual_none hn hj]
      rfl
  · dsimp only
    by_cases hj : j < i
    · simp only [hj, ↓reduceDIte]
      rw [← ih j hj b (g * D.decoVal k), DecoSel.den_ref, DecoSel.den_ref, map_decoWordAt_deco D hn hj]
    · simp only [hj, ↓reduceDIte, List.reverse_nil, List.map_nil, List.flatten_nil]
      rw [DecoSel.den_ref, decoWordAt_deco_none hn hj]
      rfl

end Segs

/-! ## The nested subdivision over the segments -/

section Nest

variable {laws : R.Laws} {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ]
  {val : Λ →* L.Kˣ}
  (Pt : ProbeTables M hsize Λ val) (P : DecoProgram) (D : DecoReading R) (tr : Letter → ℕ → ℕ)
  (gateE : Letter → ℕ → R.Perms → Pt.LEntry)
  (idE : (Σ a : Fin R.letters, Fin (R.readerCount a)) → R.Perms → Fin M.blocks → Pt.Entry)

/-- **The stored value of the nested subdivision over a list of segments** (Lemma 14.37: a concatenation passes the
intermediate block and direction and multiplies the increments): the stored values of the segments at the twist `1`,
each at the inner port of the previous ones and the column of the child of the previous one, the letters of a segment
read as the duals of its genuine dual. -/
def nestSegs : List (ℕ × Bool × R.Perms) → ℕ → Fin M.blocks → StripVal Pt
  | [], _, c => idVal Pt c
  | k :: ks, Q, c =>
      compVal Pt (stripMemo Pt P D tr (fun x => dualLetter x) id id gateE idE 1 k.1 k.2.1 k.2.2 k.2.2 Q 1 c)
        (nestSegs ks (portMemo P tr (fun x => dualLetter x) k.1 k.2.1 Q)
          (stripMemo Pt P D tr (fun x => dualLetter x) id id gateE idE 1 k.1 k.2.1 k.2.2 k.2.2 Q 1 c).1)

/-- **The stored value over the segments gives the letter updates of the nested subdivision on their words**
(Lemma 14.37). -/
theorem applyVal_nestSegs : ∀ (ks : List (ℕ × Bool × R.Perms)) (Q : ℕ) (c : Fin M.blocks)
    (xC : Fin M.blocks → Pt.Entry),
    applyVal Pt (nestSegs Pt P D tr gateE idE ks Q c) xC =
      stripE tr Pt gateE idE xC 1 (ks.map fun k => stripWord P (fun x => dualLetter x) k.1 k.2.1).flatten Q
        (ks.map fun k => stripFar P D id k.1 k.2.1 k.2.2).flatten
        (ks.map fun k => stripDual P D id k.1 k.2.1 k.2.2).flatten 1 c
  | [], Q, c, xC => by
      rw [nestSegs, applyVal_idVal]
      rfl
  | k :: ks, Q, c, xC => by
      rw [nestSegs, applyVal_compVal (stripMemo_ok Pt P D tr (fun x => dualLetter x) id id gateE idE 1 _ _ _ _ _ _ _),
        applyVal_nestSegs ks]
      change applyVal Pt (stripMemo Pt P D tr (fun x => dualLetter x) id id gateE idE 1 k.1 k.2.1 k.2.2 k.2.2 Q 1 c)
        (fun c₁ => stripE tr Pt gateE idE xC 1 (ks.map fun k => stripWord P (fun x => dualLetter x) k.1 k.2.1).flatten
          (portMemo P tr (fun x => dualLetter x) k.1 k.2.1 Q) (ks.map fun k => stripFar P D id k.1 k.2.1 k.2.2).flatten
          (ks.map fun k => stripDual P D id k.1 k.2.1 k.2.2).flatten 1 c₁) = _
      rw [applyVal_stripMemo, portMemo_spec]
      simp only [List.map_cons, List.flatten_cons]
      exact (stripE_append tr Pt gateE idE 1 xC _ _ Q _ _ _ _ 1 c
        (by rw [length_stripFar, length_stripWord]) (by rw [length_stripDual, length_stripWord]) (fun _ => rfl)).symm

/-- **The letters of a node read as the duals of its genuine dual are its port word read from the right.** -/
theorem stripWord_dualLetter (j : ℕ) (b : Bool) :
    stripWord P (fun x => dualLetter x) j b = (pw (eraseDecorated P) j b).reverse := by
  rw [pw_erase]
  unfold stripWord decoWordAt
  cases b <;> simp [List.map_reverse, List.map_map, Function.comp_def, DecoLetter.dual, dualLetter]

end Nest

/-! ## The bent transport over the decorated program -/

section DecoEntry

variable {laws : R.Laws} {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ]
  {val : Λ →* L.Kˣ}
  (tr : Letter → ℕ → ℕ) (Pt : ProbeTables M hsize Λ val) (T : EvenTables M hsize Λ val) (Rd : ReadTables Pt T)
  (P : DecoProgram) (D : DecoReading R)
  (gateE : Letter → ℕ → R.Perms → Pt.LEntry)
  (idE : (Σ a : Fin R.letters, Fin (R.readerCount a)) → R.Perms → Fin M.blocks → Pt.Entry)

/-- **The entry of the bent transport over the decorated program** (Lemmas 14.37 and 14.34): as `bentE`, the letter
updates given by the stored values of the segments `ks`, from the identity of the inner current at the selected letter
`m`. -/
def bentED (N : ℕ) (ks : List (ℕ × Bool × R.Perms)) (idN : R.Perms → (decoAlg P D).Sel → Fin M.blocks → T.Entry)
    (m : Σ a : Fin R.letters, Fin (R.readerCount a)) (h : R.Perms) (σ : (decoAlg P D).Sel) (col : Fin M.blocks) :
    T.Entry :=
  T.compE (idN h σ col) (fun c' =>
    match (decoAlg P D).den ((decoAlg P D).move h σ) with
    | [s] => Rd.readE s c' (applyVal Pt (nestSegs Pt P D tr gateE idE ks N c') (fun c₁ => idE m 1 c₁))
    | _ => none)

/-- **The decorated entry of the bent transport is `bentE`** at an output selected word whose far part, inner current
and dual part are those of the segments. -/
theorem bentED_eq (Y : Word) (N : ℕ) (ks : List (ℕ × Bool × R.Perms))
    (idN : R.Perms → (decoAlg P D).Sel → Fin M.blocks → T.Entry) (m : Σ a : Fin R.letters, Fin (R.readerCount a))
    (τ : (decoAlg P D).Sel) (rest : SelWord R)
    (hW : (ks.map fun k => stripWord P (fun x => dualLetter x) k.1 k.2.1).flatten = Y.reverse)
    (hF : (ks.map fun k => stripFar P D id k.1 k.2.1 k.2.2).flatten = ((decoAlg P D).den τ).take Y.length)
    (hD : (ks.map fun k => stripDual P D id k.1 k.2.1 k.2.2).flatten =
      (((decoAlg P D).den τ).drop (Y.length + 1)).reverse)
    (hm : ((decoAlg P D).den τ).drop Y.length = m :: rest) (h : R.Perms) (σ : (decoAlg P D).Sel) (col : Fin M.blocks) :
    bentED tr Pt T Rd P D gateE idE N ks idN m h σ col =
      bentE tr Pt T Rd (decoAlg P D) gateE idE Y N idN τ h σ col := by
  unfold bentED bentE
  congr 1
  funext c'
  simp only [applyVal_nestSegs, hW, hF, hD, hm]
  rfl

end DecoEntry

/-! ## The segments read for the nested subdivision -/

section SegsRead

variable {P : DecoProgram} (D : DecoReading R)

/-- The port word of a node in the other orientation is the dual word. -/
theorem pw_not (j : ℕ) (b : Bool) : pw (eraseDecorated P) j (!b) = WordNode.dualWord (pw (eraseDecorated P) j b) := by
  rw [pw_erase, pw_erase, Bool.not_not]
  unfold decoWordAt
  cases b <;> simp [WordNode.dualWord, List.map_reverse, List.map_map, Function.comp_def, DecoLetter.dual]

/-- **The words of the segments, read from the right, make up the travelling word read from the right.** -/
theorem flatten_stripWord_trSegs (i : ℕ) (b : Bool) (g : R.Perms) :
    ((trSegs P D i b g).reverse.map fun k => stripWord P (fun x => dualLetter x) k.1 k.2.1).flatten =
      ((pw (eraseDecorated P) i b).dropLast).reverse := by
  rw [← segWord_trSegs D i b g, segWord, List.reverse_flatten, List.map_reverse, List.map_map]
  congr 3
  funext k
  exact stripWord_dualLetter P k.1 k.2.1

/-- **The far selections of the segments, read from the right, are the genuine dual of the node without its first
letter.** -/
theorem flatten_stripFar_trSegs (i : ℕ) (b : Bool) (g : R.Perms) :
    ((trSegs P D i b g).reverse.map fun k => stripFar P D id k.1 k.2.1 k.2.2).flatten =
      (DecoSel.den P D (.ref i g b)).tail := by
  rw [den_trSegs_dual D i b g]
  rfl

/-- **The dual selections of the segments, read from the right, are the selected travelling word read from the
right.** -/
theorem flatten_stripDual_trSegs (i : ℕ) (b : Bool) (g : R.Perms) :
    ((trSegs P D i b g).reverse.map fun k => stripDual P D id k.1 k.2.1 k.2.2).flatten =
      ((DecoSel.den P D (.ref i g (!b))).dropLast).reverse := by
  have e : ∀ k : ℕ × Bool × R.Perms,
      stripDual P D id k.1 k.2.1 k.2.2 = (DecoSel.den P D (.ref k.1 k.2.2 (!k.2.1))).reverse :=
    fun k => by rw [DecoSel.den_ref, ← stripDual_id_reverse P D k.1 k.2.1 k.2.2, List.reverse_reverse]
  simp only [e]
  rw [den_trSegs D i b g, List.reverse_flatten, List.map_reverse, List.map_map]
  rfl

end SegsRead

/-! ## The transport over the decorated program -/

section DecoHandle

variable {laws : R.Laws} {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ]
  {val : Λ →* L.Kˣ}
  (lo : Letter → Fin R.letters) (letterCap : ∀ a : Letter, OExpr R.signature [lo (dualLetter a), lo a] [])
  (hF : ∀ a, Forced R laws (letterCap a))
  (tr : Letter → ℕ → ℕ) (Pt : ProbeTables M hsize Λ val) (T : EvenTables M hsize Λ val) (Rd : ReadTables Pt T)
  (P : DecoProgram) (D : DecoReading R)
  (gateE : Letter → ℕ → R.Perms → Pt.LEntry)
  (idE : (Σ a : Fin R.letters, Fin (R.readerCount a)) → R.Perms → Fin M.blocks → Pt.Entry)
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R) (carries : Fin R.signature.coupons → Bool)
  (leaf : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v), Expr.Labels R.Perms R.readerCount e →
    R.Perms → SelWord R → Fin M.blocks → T.Entry)

/-- **The keys of the read cap of a travelling word against its dual word**: the segments in the reverse order, each in
the other orientation. -/
def trCapKeys (ks : List (ℕ × Bool × R.Perms)) : List (ℕ × Bool × R.Perms) :=
  ks.reverse.map fun k => (k.1, !k.2.1, k.2.2)

/-- **The selected word on the dual of the travelling word**: the genuine dual of the moved node without its first
letter. -/
def trMirD (i : ℕ) (b : Bool) (g h : R.Perms) : (decoAlg P D).Sel :=
  (decoAlg P D).drop 1 (show (decoAlg P D).Sel from DecoSel.ref i (h * g) b)

/-- **The moved travelling word**: the moved node without its last letter. -/
def trYD (i : ℕ) (b : Bool) (g h : R.Perms) : (decoAlg P D).Sel :=
  (decoAlg P D).take (pw (eraseDecorated P) i b).dropLast.length
    ((decoAlg P D).move h (show (decoAlg P D).Sel from DecoSel.ref i g (!b)))

/-- **The output selected word of the transport**: the selected output current, then the moved travelling word. -/
def trOutD (i : ℕ) (b : Bool) (g h : R.Perms) (m : Σ a : Fin R.letters, Fin (R.readerCount a)) : (decoAlg P D).Sel :=
  (decoAlg P D).cat ((decoAlg P D).lit [m]) (trYD P D i b g h)

/-- **The transport of the current at the last letter of a port through the rest, with two bounded ends, over the
decorated program** (Lemmas 14.37 and 14.34): at the node `(i, b)` under `g` and the selected output
current `m`, the unbending of the bent transport whose nest is given by the stored values of the segments, the read cap
by the keys of the segments and the identities along their terms. -/
def trUD (i : ℕ) (b : Bool) (g h : R.Perms) (m : Σ a : Fin R.letters, Fin (R.readerCount a)) (col : Fin M.blocks) :
    T.Entry :=
  unbendE (decoAlg P D) T (pw (eraseDecorated P) i b).dropLast.length (fun h' σ' c' => idSelD P D T leaf σ' h' c')
    (fun h' σ' c' => bentED tr Pt T Rd P D gateE idE (lastCur (pw (eraseDecorated P) i b))
      (trSegs P D i b (h * g)).reverse (fun h'' σ'' c'' => idSelD P D T leaf σ'' h'' c'') m h' σ' c')
    (fun h' σ' τ' c' => readCapsC lo letterCap hF P D T couponOut carries leaf
      (fun h'' σ'' c'' => idSelD P D T leaf σ'' h'' c'') (trCapKeys (trSegs P D i b (h * g))) h' σ' τ' c')
    (fun h' σ' c' => idSelD P D T leaf σ' h' c')
    ((decoAlg P D).cat (trYD P D i b g h) ((decoAlg P D).cat (trMirD P D i b g h) (trOutD P D i b g h m)))
    ((decoAlg P D).cat (trYD P D i b g h) (trMirD P D i b g h))
    h (show (decoAlg P D).Sel from DecoSel.ref i g (!b)) col

/-- **The decorated transport is the transport handle at the decorated selected words** of its input, mirror and
output, for a nonempty port word. -/
theorem trUD_eq (i : ℕ) (b : Bool) (hne : pw (eraseDecorated P) i b ≠ []) (g h : R.Perms)
    (m : Σ a : Fin R.letters, Fin (R.readerCount a)) (col : Fin M.blocks) :
    trUD lo letterCap hF tr Pt T Rd P D gateE idE couponOut carries leaf i b g h m col =
      trUE tr Pt T Rd (decoAlg P D) gateE idE (pw (eraseDecorated P) i b).dropLast (lastCur (pw (eraseDecorated P) i b))
        (fun h' σ' c' => idSelD P D T leaf σ' h' c') (fun h' σ' c' => idSelD P D T leaf σ' h' c')
        (fun h' σ' c' => idSelD P D T leaf σ' h' c')
        (fun h' σ' τ' c' => readCapsC lo letterCap hF P D T couponOut carries leaf
          (fun h'' σ'' c'' => idSelD P D T leaf σ'' h'' c'') (trCapKeys (trSegs P D i b (h * g))) h' σ' τ' c')
        (trMirD P D i b g h) h (show (decoAlg P D).Sel from DecoSel.ref i g (!b)) (trOutD P D i b g h m) col := by
  have hlen : (DecoSel.den P D (.ref i (h * g) b)).length = (pw (eraseDecorated P) i b).dropLast.length + 1 := by
    rw [length_den_ref, List.length_dropLast, ← length_pw_erase i b]
    have : (pw (eraseDecorated P) i b).length ≠ 0 := fun e => hne (List.eq_nil_of_length_eq_zero e)
    omega
  have hlen' : (DecoSel.den P D (.ref i (h * g) (!b))).length = (pw (eraseDecorated P) i b).dropLast.length + 1 := by
    rw [length_den_ref, ← hlen, length_den_ref]
  have hmir : (decoAlg P D).den (trMirD P D i b g h) = (DecoSel.den P D (.ref i (h * g) b)).tail := by
    change DecoSel.den P D (DecoSel.drop P D 1 (DecoSel.ref i (h * g) b)) = _
    rw [DecoSel.den_drop, List.drop_one]
  have hmirlen : ((decoAlg P D).den (trMirD P D i b g h)).length = (pw (eraseDecorated P) i b).dropLast.length := by
    rw [hmir, List.length_tail, hlen]
    rfl
  have hY : (decoAlg P D).den (trYD P D i b g h) = (DecoSel.den P D (.ref i (h * g) (!b))).dropLast := by
    change DecoSel.den P D (DecoSel.take P D _ (DecoSel.ref i (h * g) (!b))) = _
    rw [DecoSel.den_take, List.dropLast_eq_take (l := DecoSel.den P D (.ref i (h * g) (!b))), hlen']
    rfl
  have hout : (decoAlg P D).den (trOutD P D i b g h m) = m :: (decoAlg P D).den (trYD P D i b g h) := rfl
  unfold trUD trUE
  congr 1
  funext h' σ' c'
  refine bentED_eq tr Pt T Rd P D gateE idE (pw (eraseDecorated P) i b).dropLast _ _ _ m _
    ((decoAlg P D).den (trYD P D i b g h)) (flatten_stripWord_trSegs D i b (h * g)) ?_ ?_ ?_ h' σ' c'
  · change _ = ((decoAlg P D).den (trMirD P D i b g h) ++ (decoAlg P D).den (trOutD P D i b g h m)).take _
    rw [List.take_left' hmirlen, hmir]
    exact flatten_stripFar_trSegs D i b (h * g)
  · change _ = (((decoAlg P D).den (trMirD P D i b g h) ++ (decoAlg P D).den (trOutD P D i b g h m)).drop _).reverse
    rw [← hmirlen, List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, Nat.add_sub_cancel_left,
      hout, List.drop_one, List.tail_cons, hY]
    exact flatten_stripDual_trSegs D i b (h * g)
  · change ((decoAlg P D).den (trMirD P D i b g h) ++ (decoAlg P D).den (trOutD P D i b g h m)).drop _ = _
    rw [← hmirlen, List.drop_left, hout]

end DecoHandle

section DecoSpec

variable {laws : R.Laws} {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ]
  {val : Λ →* L.Kˣ}
  {lo : ℕ → Letter → Fin R.letters} {cl : ℕ → Fin R.letters} {tr : Letter → ℕ → ℕ}
  {tp : Letter → ℕ → Fin R.signature.coupons}
  {tin : ∀ x M, R.signature.input (tp x M) = [lo M x, cl M]}
  {tout : ∀ x M, R.signature.output (tp x M) = [cl (tr x M), lo M x]}
  {cupG : ∀ (N : ℕ) (y : Letter), OExpr R.signature [] [lo (tr y N) (dualLetter y), lo N y]}
  {capG : ∀ (N : ℕ) (y : Letter), OExpr R.signature [lo N y, lo (tr y N) (dualLetter y)] []}
  {loProgram : Letter → Fin R.letters} {letterCap : ∀ a : Letter, OExpr R.signature [loProgram (dualLetter a), loProgram a] []}
  {hF : ∀ a, Forced R laws (letterCap a)}
  {Pt : ProbeTables M hsize Λ val} {T : EvenTables M hsize Λ val} {Rd : ReadTables Pt T}
  {P : DecoProgram} {D : DecoReading R}
  {gateE : Letter → ℕ → R.Perms → Pt.LEntry}
  {idE : (Σ a : Fin R.letters, Fin (R.readerCount a)) → R.Perms → Fin M.blocks → Pt.Entry}
  {couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R} {carries : Fin R.signature.coupons → Bool}
  {leaf : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v), Expr.Labels R.Perms R.readerCount e →
    R.Perms → SelWord R → Fin M.blocks → T.Entry}

/-- **The word of the keys of the read cap is the dual word of the segments.** -/
theorem segWord_trCapKeys : ∀ ks : List (ℕ × Bool × R.Perms),
    segWord P (trCapKeys ks) = WordNode.dualWord (segWord P ks)
  | [] => rfl
  | k :: ks => by
      have e : trCapKeys (k :: ks) = trCapKeys ks ++ [(k.1, !k.2.1, k.2.2)] := by
        simp [trCapKeys]
      rw [e]
      simp only [segWord, List.map_append, List.map_cons, List.map_nil, List.flatten_append, List.flatten_cons,
        List.flatten_nil, List.append_nil]
      rw [show (List.map (fun k => pw (eraseDecorated P) k.1 k.2.1) (trCapKeys ks)).flatten = segWord P (trCapKeys ks)
        from rfl, segWord_trCapKeys ks, pw_not, ← WordNode.dualWord_append]
      rfl

/-- **The decorated transport with two bounded ends represents the full rows of the transport**
(Lemmas 14.37, 14.24 and 14.34): at a node `(i, b)` whose port word is a travelling word `Y`
followed by the current `N`, under every accumulated
member and twist, at every consistent labelling of the transport, input selected at the node and selected output current
`m`, the letters of the transport read relative to the currents and those of the program by `D.lo`. It
holds when the dual word of `Y` read by the program is the dual word of the transport (`hYd`), the dual letters read
the same slots as the letters (`hDs`), the read caps of the segments represent the read cap of `Y` against `Yᵛ`
(`hrc`), the transport, the cups of its gates and its cap are line expressions, and the leaves represent their full
rows at their output words on line letters. The letters of `Y` satisfy `Q`, at which the letter transports are
natural, and the gate entries are specified at the letters of `Q`. -/
theorem trUD_rep_of_out_on (W : WordLines M) (ML : MultLines M hsize)
    (couponLetters : ∀ k g (su : SelWord R), su.letters = R.signature.input k →
      (couponOut k g su).letters = R.signature.output k)
    (hFcup : ∀ N y, Forced R laws (cupG N y)) (hFcap : ∀ N y, Forced R laws (capG N y)) {Q : Letter → Prop}
    (natural : ∀ x, Q x → ∀ M, R.NaturalCoupon laws (tp x M))
    (cups : ∀ N y, MapRep R.letterDim R.signatureMat (cupG N y) (cupRep 1))
    (caps : ∀ N y, MapRep R.letterDim R.signatureMat (capG N y) (capRep 1))
    (hcapT : ∀ N y (p : ℕ → ℕ), p 0 ≠ p 1 → pieceCapT laws lo tr capG hFcap N y p = 0)
    (hdual : ∀ (y : Letter) (M : ℕ), R.letterDim (lo (tr y M) (dualLetter y)) = R.letterDim (lo M y))
    (hgateE : ∀ (y : Letter), Q y → ∀ (M' : ℕ) (h : R.Perms)
      (ℓg : Expr.Labels R.Perms R.readerCount (trGate lo cl tr tp tin tout cupG y M')),
      R.ConsistentNode laws (trGate lo cl tr tp tin tout cupG y M') ℓg →
      Pt.LRepresents (gateE y M' h) ([lo (tr y M') (dualLetter y)] ++ ([cl (tr y M')] ++ [lo M' y]))
        (ML.lmat (trGate lo cl tr tp tin tout cupG y M') ℓg h))
    (hidE : ∀ (s : Σ a : Fin R.letters, Fin (R.readerCount a)) (t : R.Perms) (c : Fin M.blocks),
      Pt.Represents (idE s t c) (ML.prow (Expr.id [s.1]) 1 t [s] rfl c))
    (hreadT : ∀ (x : Σ a : Fin R.letters, Fin (R.readerCount a)) (c' : Fin M.blocks) (r : Fin Pt.n),
      InLines T.rep (M.readRow hsize [x] rfl c' (Pt.rep r)))
    (hbank : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v) (ℓ : Expr.Labels R.Perms R.readerCount e)
      (h : R.Perms) (su sv : SelWord R) (eu : su.letters = u) (ev : sv.letters = v) (c : Fin M.blocks),
      R.ConsistentNode laws e ℓ → KeepsSel laws couponOut e → LineExpr M e →
      sv = outSel couponOut e ℓ (SelWord.move h su) → InLines T.rep (W.fullRowOf hsize e ℓ h su sv eu ev c))
    (hleaf : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v) (ℓ : Expr.Labels R.Perms R.readerCount e)
      (h : R.Perms) (su sv : SelWord R) (eu : su.letters = u) (ev : sv.letters = v) (c : Fin M.blocks),
      e.IsLeaf carries → R.ConsistentNode laws e ℓ → LineExpr M e → sv = outSel couponOut e ℓ (SelWord.move h su) →
      T.Represents (leaf e ℓ h su c) (W.fullRowOf hsize e ℓ h su sv eu ev c))
    (hDs : ∀ (g : R.Perms) (t : DecoLetter), ((D.selOf g (DecoLetter.dual t)).2 : ℕ) = (D.selOf g t).2)
    (i : ℕ) (b : Bool) (Y : Word) (N : ℕ) (hpw : pw (eraseDecorated P) i b = Y ++ [(N, false)])
    (hYQ : ∀ y ∈ Y, Q y) (hYd : (WordNode.dualWord Y).map D.lo = foldDual lo tr Y N)
    (hlF : LineExpr M (transportFoldS lo cl tr tp tin tout Y N))
    (hcupY : ∀ s ∈ trSteps tr Y N, LineExpr M (cupG s.1 s.2)) (hcapY : LineExpr M (unbendCap lo tr capG Y N))
    (hSB : PortNest.StripBank (fun y M => lo (tr y M) (dualLetter y)) (fun y M => lo M y) tr
      (portW := fun M => [cl M]) (trGate lo cl tr tp tin tout cupG) ML Pt Y.reverse N
      (Expr.id [cl (innerPort tr Y.reverse N)]) 1)
    (g h : R.Perms)
    (hrc : UnbendCapRep (decoAlg P D) T couponOut lo tr capG
      (fun h' σ' τ' c' => readCapsC loProgram letterCap hF P D T couponOut carries leaf
        (fun h'' σ'' c'' => idSelD P D T leaf σ'' h'' c'') (trCapKeys (trSegs P D i b (h * g))) h' σ' τ' c') W Y N)
    (ℓF : Expr.Labels R.Perms R.readerCount (transportFoldS lo cl tr tp tin tout Y N))
    (hcF : R.ConsistentNode laws (transportFoldS lo cl tr tp tin tout Y N) ℓF)
    (su : SelWord R) (hsu : DecoSel.den P D (.ref i g (!b)) = su)
    (eu : su.letters = foldWord lo tr Y N ++ [cl N]) (m : Σ a : Fin R.letters, Fin (R.readerCount a)) (sv : SelWord R)
    (hsv : (decoAlg P D).den (trOutD P D i b g h m) = sv) (ev : sv.letters = cl (trW tr Y N) :: foldWord lo tr Y N)
    (col : Fin M.blocks) :
    T.Represents (trUD loProgram letterCap hF tr Pt T Rd P D gateE idE couponOut carries leaf i b g h m col)
      (W.fullRowOf hsize (transportFoldS lo cl tr tp tin tout Y N) ℓF h su sv eu ev col) := by
  have hne : pw (eraseDecorated P) i b ≠ [] := by rw [hpw]; simp
  have hY : (pw (eraseDecorated P) i b).dropLast = Y := by rw [hpw, List.dropLast_concat]
  have hN : lastCur (pw (eraseDecorated P) i b) = N := by rw [hpw, lastCur_snoc]
  have hid := fun w => idRep_idSelD_out (P := P) (D := D) (T := T) (leaf := leaf) W hbank hleaf w
  rw [trUD_eq loProgram letterCap hF tr Pt T Rd P D gateE idE couponOut carries leaf i b hne g h m col]
  -- the travelling word and the current
  have key := trUE_rep_on (Rd := Rd) (A := decoAlg P D) W ML couponLetters hFcup hFcap natural cups caps hcapT hdual
    hgateE hidE hreadT hbank Y N hYQ hlF hcupY hcapY hSB (hid _) (hid _) (hid _) hrc ℓF hcF h
    (show (decoAlg P D).Sel from DecoSel.ref i g (!b)) su hsu eu
    (trOutD P D i b g h m) sv hsv ev (trMirD P D i b g h) ?_ ?_ col
  · rw [hY, hN]
    exact key
  · -- the letters of the selected word on the dual of the travelling word
    change SelWord.letters (DecoSel.den P D (DecoSel.drop P D 1 (DecoSel.ref i (h * g) b))) = _
    rw [DecoSel.den_drop]
    have hl : SelWord.letters (DecoSel.den P D (.ref i (h * g) b)) =
        (pw (eraseDecorated P) i (!b)).map D.lo := by
      rw [DecoSel.den_ref, pw_erase, Bool.not_not]
      simp [SelWord.letters, DecoReading.selOf, Function.comp_def]
    rw [SelWord.letters_drop, hl, pw_not, hpw, ← hYd]
    simp [WordNode.dualWord, List.map_reverse]
  · -- the selected word on the dual of the travelling word is diagonal to the moved selection
    have hmv : SelWord.move h su = (decoWordAt P i (!b)).map (D.selOf (h * g)) := by
      rw [← hsu, DecoSel.den_ref, D.move_map_selOf]
    have hflip : decoWordAt P i b = ((decoWordAt P i (!b)).reverse).map DecoLetter.dual := by
      unfold decoWordAt
      cases b <;> simp [List.map_reverse, List.map_map, Function.comp_def, decoLetter_dual_dual]
    have hmir : (decoAlg P D).den (trMirD P D i b g h) =
        ((((decoWordAt P i (!b)).reverse).map DecoLetter.dual).map (D.selOf (h * g))).drop 1 := by
      change DecoSel.den P D (DecoSel.drop P D 1 (DecoSel.ref i (h * g) b)) = _
      rw [DecoSel.den_drop, DecoSel.den_ref, hflip]
    have htl : (decoWordAt P i (!b)).length = Y.length + 1 := by
      rw [length_decoWordAt, ← length_pw_erase i b, hpw]
      simp
    have lenY : (foldWord lo tr Y N).length = Y.length := length_foldWord lo tr Y N
    intro k hk
    unfold RecordDatum.appendPos
    have hk1 : k < (foldWord lo tr Y N).length := by rw [lenY]; exact hk
    have hk2 : ¬ (Y.length + Y.length - 1 - k < (foldWord lo tr Y N).length) := by
      rw [lenY]
      omega
    simp only [hk1, hk2, ↓reduceIte]
    rw [hmv, hmir]
    unfold RecordDatum.posOf
    have hkt : k < (decoWordAt P i (!b)).length := by omega
    have hidx : 1 + (Y.length + Y.length - 1 - k - (foldWord lo tr Y N).length) = Y.length - k := by
      rw [lenY]
      omega
    rw [List.getElem?_map, List.getElem?_eq_getElem hkt, List.getElem?_drop, hidx, List.getElem?_map,
      List.getElem?_map, List.getElem?_reverse (by omega)]
    have hidx2 : (decoWordAt P i (!b)).length - 1 - (Y.length - k) = k := by omega
    rw [hidx2, List.getElem?_eq_getElem hkt]
    simp only [Option.map_some, Option.getD_some]
    exact (hDs _ _).symm

end DecoSpec

end SymPlGH.Evaluation.Odd.Record
