module

public import SymPlGH.Even.Direct.Replay.ReplayOracleElim
public import SymPlGH.Evaluation.Odd.Record.Even.EvenStrandNodes
public import SymPlGH.Evaluation.Odd.Record.Even.EvenEvalTurnsOracle
public import SymPlGH.Even.Direct.MemberReading

/-!
# The carried positions through the instrumented elimination

Lemmas 14.23, 14.34 and 14.37. The turn tuple read from an
oracle keyed by the index of the word nodes (`oracleTurnsW`, `OracleFitsW`) depends only on the values at the keys
of the expression (`oracleTurnsW_congr`). On input-less states a tensor product moves nothing (`flowC_tensor_nil`,
`compat_tensor_nil`); a read cup and a read cap at the slots of a selected word with their letters are compatible
when the slots are diagonal and, at the cap, are the positions of the input (`compat_cup_selTurns`,
`compat_cap_selTurns`).

Through a reading of the members (`MemberReading`; Lemma 14.37), the word of
a run is read from a lift letter by letter (`MemberReading.readTagged`, `MemberReading.den_runSel_reading`). A letter
followed by its dual returns to the lift, and the dual of a letter read after it reads its slot; hence the dual word
read before a word reads its slots in reverse order (`MemberReading.slots_readTagged_dualTags`), and the read cup and
the read cap of a port are diagonal from lifts (`MemberReading.turnDiag_runPair_reading`). The one-datum diagonal
is its instance (`turnDiag_runPair`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-! ## The oracle keyed by the word nodes -/

section Keyed

variable {d : ℕ} (hr : ∀ a, R.readerCount a ≤ d) (wp : CExpr R.signature → List ℕ) (A : SelAlg R)
  (O : ℕ → A.Sel) (Q : CExpr R.signature → A.Sel → Prop)

variable {hr wp A Q}

end Keyed

/-! ## Reader layers at the slots of a selected word -/

section Slots

variable {d : ℕ} (hr : ∀ a, R.readerCount a ≤ d)
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)

end Slots

/-! ## Input-less states -/

section NoInput

variable {d : ℕ} (code : R.Perms ↪ Fin d) (laws : R.Laws) (X : CompressedExpansion R.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (carries : Fin R.signature.coupons → Bool) (isStrip : ℕ → Bool)

variable (hr : ∀ a, R.readerCount a ≤ d)

variable (e0 : ℕ) (addr : ℕ → ℕ)

end NoInput

/-! ## The decorated words of the runs -/

section Runs

variable {P : DecoProgram} (D : DecoReading R) (segs : ℕ → List (ℕ × Bool))

/-- Mapping concatenated selections maps each. -/
theorem map_catSels {G G' : Type} (f : G → G') :
    ∀ xs : List (DecoSel R G), (catSels xs).map f = catSels (xs.map (DecoSel.map f))
  | [] => rfl
  | x :: xs => by simp only [catSels, DecoSel.map, List.map_cons, map_catSels f xs]

/-- The denotation of concatenated selections is the concatenated denotations. -/
theorem den_catSels : ∀ xs : List (DecoSel R R.Perms),
    DecoSel.den P D (catSels xs) = (xs.map (DecoSel.den P D)).flatten
  | [] => rfl
  | x :: xs => by simp only [catSels, DecoSel.den_cat, List.map_cons, List.flatten_cons, den_catSels xs]

/-- The decorated word in the flipped orientation is the reversed dual word. -/
theorem decoWordAt_not (i : ℕ) (b : Bool) :
    decoWordAt P i (!b) = ((decoWordAt P i b).reverse).map DecoLetter.dual := by
  cases b
  · simp [decoWordAt, List.map_reverse, List.map_map, Function.comp_def, decoLetter_dual_dual]
  · simp [decoWordAt]

/-- A zip of reversed lists is the reversed zip. -/
theorem zipWith_reverse {α β γ : Type} (f : α → β → γ) :
    ∀ (l : List α) (l' : List β), l.length = l'.length →
      List.zipWith f l.reverse l'.reverse = (List.zipWith f l l').reverse
  | [], [], _ => rfl
  | a :: l, b :: l', h => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp only [List.reverse_cons, List.zipWith_cons_cons]
      rw [List.zipWith_append (by simp [h]), zipWith_reverse f l l' h]
      rfl

/-- The position at an index of a reversed word is the mirrored position. -/
theorem posOf_reverse (V : SelWord R) {i : ℕ} (hi : i < V.length) :
    R.posOf V.reverse i = R.posOf V (V.length - 1 - i) := by
  simp only [RecordDatum.posOf, List.getElem?_reverse hi]

/-- **A word followed by a reversed word with the same positions is diagonal.** -/
theorem turnDiag_append_reverse (U V : SelWord R) (hl : V.length = U.length)
    (hpos : ∀ k, R.posOf V k = R.posOf U k) : TurnDiag U.length (R.posOf (U ++ V.reverse)) := by
  intro k hk
  rw [posOf_append_left _ _ hk]
  have e := posOf_append_right U V.reverse (U.length - 1 - k)
  rw [show U.length + (U.length - 1 - k) = U.length + U.length - 1 - k by omega] at e
  rw [e, posOf_reverse _ (by omega), hpos, hl]
  congr 1
  omega

/-- The positions of the reversed word followed by an equal word form a turn diagonal. -/
theorem turnDiag_reverse_append (U V : SelWord R) (hl : V.length = U.length)
    (hpos : ∀ k, R.posOf V k = R.posOf U k) : TurnDiag U.length (R.posOf (V.reverse ++ U)) := by
  intro k hk
  rw [posOf_append_left _ _ (by simp [hl]; exact hk), posOf_reverse _ (by omega)]
  have e := posOf_append_right V.reverse U (U.length - 1 - k)
  rw [List.length_reverse, hl, show U.length + (U.length - 1 - k) = U.length + U.length - 1 - k by omega] at e
  rw [e, hpos, hl]

/-- Equal slot values give equal positions. -/
theorem posOf_eq_of_slots {U V : SelWord R} (h : V.map (fun x => x.2.val) = U.map fun x => x.2.val) (k : ℕ) :
    R.posOf V k = R.posOf U k := by
  have e := congrArg (fun l : List ℕ => (l[k]?).getD 0) h
  simpa [RecordDatum.posOf, List.getElem?_map] using e

end Runs

/-! ## The runs through a reading of the members -/

section RunsReading

variable {R₀ RT : RecordDatum L}

/-- **The decorated letters of a list of segments**, each with the member of its run. -/
def segTags {G : Type} (P : DecoProgram) (S : List (ℕ × Bool)) (ms : List G) : List (DecoLetter × G) :=
  (List.zipWith (fun s m => (decoWordAt P s.1 s.2).map fun t => (t, m)) S ms).flatten

/-- **The decorated letters of a port with the members of its runs.** -/
def runTags {G : Type} (P : DecoProgram) (segs : ℕ → List (ℕ × Bool)) (q : ℕ × Bool) (ms : List G) :
    List (DecoLetter × G) :=
  segTags P (portSegsW segs q) ms

/-- **The dual of a word of decorated letters with members**: reversed, letter by letter dual. -/
def dualTags {G : Type} (w : List (DecoLetter × G)) : List (DecoLetter × G) :=
  (w.map fun a => (DecoLetter.dual a.1, a.2)).reverse

/-- The dual tags of a list headed by `a` end with the dual of `a`. -/
theorem dualTags_cons {G : Type} (a : DecoLetter × G) (w : List (DecoLetter × G)) :
    dualTags (a :: w) = dualTags w ++ [(DecoLetter.dual a.1, a.2)] := by
  simp [dualTags]

/-- Dual tags keep the length. -/
theorem length_dualTags {G : Type} (w : List (DecoLetter × G)) : (dualTags w).length = w.length := by
  simp [dualTags]

/-- Dualizing tags twice gives them back. -/
theorem dualTags_dualTags {G : Type} (w : List (DecoLetter × G)) : dualTags (dualTags w) = w := by
  simp only [dualTags, List.map_reverse, List.reverse_reverse, List.map_map, Function.comp_def,
    decoLetter_dual_dual]
  exact List.map_id' _ ▸ rfl

/-- The dual tags of a flattening are the reversed flattened dual tags. -/
theorem dualTags_flatten {G : Type} (ws : List (List (DecoLetter × G))) :
    dualTags ws.flatten = (ws.map dualTags).reverse.flatten := by
  unfold dualTags
  rw [List.map_flatten, List.reverse_flatten, List.map_map]
  rfl

/-- Mapping a run selection maps its members. -/
theorem runSel_map_any {G G' : Type} (segs : ℕ → List (ℕ × Bool)) (f : G → G') (q : ℕ × Bool) (ms : List G) :
    (runSel (R := R₀) segs q ms).map f = runSel segs q (ms.map f) := by
  rw [runSel, runSel, map_catSels, List.map_zipWith, List.zipWith_map_right]
  rfl

/-- **The runs of the flipped port read the dual word of the port** under the reversed members. -/
theorem runTags_flip {G : Type} (P : DecoProgram) (segs : ℕ → List (ℕ × Bool)) (e : ℕ) (b : Bool) (ms : List G)
    (hl : (segs e).length = ms.length) :
    runTags P segs (e, !b) ms.reverse = dualTags (runTags P segs (e, b) ms) := by
  have key : ∀ ms : List G, (segs e).length = ms.length →
      runTags P segs (e, true) ms.reverse = dualTags (runTags P segs (e, false) ms) := by
    intro ms hl
    simp only [runTags, segTags, portSegsW, ↓reduceIte, Bool.false_eq_true]
    rw [← List.map_reverse, List.zipWith_map_left, zipWith_reverse _ _ _ hl, dualTags_flatten, List.map_zipWith]
    congr 3
    funext s m
    simp only [decoWordAt_not, dualTags, List.map_reverse, List.map_map, Function.comp_def]
  cases b
  · exact key ms hl
  · have h := key ms.reverse (by simpa using hl)
    rw [List.reverse_reverse] at h
    show runTags P segs (e, false) ms.reverse = dualTags (runTags P segs (e, true) ms)
    rw [h, dualTags_dualTags]

namespace MemberReading

variable (rd : MemberReading R₀ RT)

/-- **A word of decorated letters with members read from a lift**, every letter at the lift after the letters before
it. -/
def readTagged : rd.Lift → List (DecoLetter × rd.M) → SelWord RT
  | _, [] => []
  | l, a :: w => rd.sel l a.2 a.1 :: readTagged (rd.step l (rd.lo a.1.1)) w

/-- The letters of `R₀` of a word of decorated letters. -/
def tagLetters {G : Type} (w : List (DecoLetter × G)) : List (Fin R₀.letters) := w.map fun a => rd.lo a.1.1

/-- The tag letters of a concatenation are the concatenated tag letters. -/
theorem tagLetters_append {G : Type} (u v : List (DecoLetter × G)) :
    rd.tagLetters (u ++ v) = rd.tagLetters u ++ rd.tagLetters v := by
  simp [tagLetters]

/-- Reading tagged letters keeps the length. -/
theorem length_readTagged : ∀ (l : rd.Lift) (w : List (DecoLetter × rd.M)), (rd.readTagged l w).length = w.length
  | _, [] => rfl
  | l, _ :: w => by simp [readTagged, length_readTagged _ w]

/-- Reading concatenated tagged letters reads the two parts in order. -/
theorem readTagged_append : ∀ (l : rd.Lift) (u v : List (DecoLetter × rd.M)),
    rd.readTagged l (u ++ v) = rd.readTagged l u ++ rd.readTagged (rd.after l (rd.tagLetters u)) v
  | _, [], _ => rfl
  | l, a :: u, v => by
      simp only [List.cons_append, readTagged, readTagged_append _ u v, tagLetters, List.map_cons, after]

/-- Reading a word is reading it tagged with the member. -/
theorem readWord_eq_readTagged : ∀ (l : rd.Lift) (x : rd.M) (w : DecoWord),
    rd.readWord l x w = rd.readTagged l (w.map fun t => (t, x))
  | _, _, [] => rfl
  | l, x, t :: w => by simp only [readWord, List.map_cons, readTagged, readWord_eq_readTagged _ x w]

variable (P : DecoProgram)

/-- **The selected word of the references of a list of segments read from a lift**: the decorated letters of the
segments with the members of their runs, at the running lifts. -/
theorem den_catSels_refs (l : rd.Lift) : ∀ (S : List (ℕ × Bool)) (ms : List rd.M),
    rd.den P l (catSels (List.zipWith (fun s g => DecoSel.ref s.1 g s.2) S ms)) = rd.readTagged l (segTags P S ms)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | s :: S, m :: ms => by
      rw [List.zipWith_cons_cons, catSels, den_cat, segTags, List.zipWith_cons_cons, List.flatten_cons,
        readTagged_append, ← segTags, ← den_catSels_refs _ S ms]
      congr 2
      · exact readWord_eq_readTagged rd l m _
      · simp [termLetters, tagLetters, List.map_map, Function.comp_def]

/-- The term letters of a reference concatenation are the tag letters of the references. -/
theorem termLetters_catSels_refs {G : Type} : ∀ (S : List (ℕ × Bool)) (ms : List G),
    rd.termLetters P (catSels (R := R₀) (List.zipWith (fun s g => DecoSel.ref s.1 g s.2) S ms)) =
      rd.tagLetters (segTags P S ms)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | s :: S, m :: ms => by
      rw [List.zipWith_cons_cons, catSels, termLetters, segTags, List.zipWith_cons_cons, List.flatten_cons,
        tagLetters_append, ← segTags, termLetters_catSels_refs S ms]
      simp [termLetters, tagLetters, List.map_map, Function.comp_def]

/-- **The selected word of the runs of a port read from a lift**: its decorated letters with the members of their runs,
at the running lifts. -/
theorem den_runSel_reading (segs : ℕ → List (ℕ × Bool)) (l : rd.Lift) (q : ℕ × Bool) (ms : List rd.M) :
    rd.den P l (runSel segs q ms) = rd.readTagged l (runTags P segs q ms) :=
  den_catSels_refs rd P l _ ms

/-- The term letters of a run selection are the tag letters of its run tags. -/
theorem termLetters_runSel {G : Type} (segs : ℕ → List (ℕ × Bool)) (q : ℕ × Bool) (ms : List G) :
    rd.termLetters P (runSel (R := R₀) segs q ms) = rd.tagLetters (runTags P segs q ms) :=
  termLetters_catSels_refs rd P _ ms

/-- **The dual of a word read before the word reads its slots in reverse** (the dual law and the dual step law): the
dual word read from a lift, and the word read from the lift after the dual word. -/
theorem slots_readTagged_dualTags (hD : rd.DualLaw) (hS : rd.StepDual) :
    ∀ (l : rd.Lift) (w : List (DecoLetter × rd.M)),
      (rd.readTagged l (dualTags w)).map (fun s => (s.2 : ℕ)) =
        ((rd.readTagged (rd.after l (rd.tagLetters (dualTags w))) w).map fun s => (s.2 : ℕ)).reverse
  | _, [] => rfl
  | l, a :: w => by
      set μ := rd.after l (rd.tagLetters (dualTags w)) with hμ
      have hstep : rd.step (rd.step μ (rd.lo (DecoLetter.dual a.1).1)) (rd.lo a.1.1) = μ := by
        have := hS μ (DecoLetter.dual a.1)
        rwa [decoLetter_dual_dual] at this
      have hlast : ((rd.sel μ a.2 (DecoLetter.dual a.1)).2 : ℕ) =
          (rd.sel (rd.step μ (rd.lo (DecoLetter.dual a.1).1)) a.2 a.1).2 := by
        have := hD μ a.2 (DecoLetter.dual a.1)
        rw [decoLetter_dual_dual] at this
        exact this.symm
      rw [dualTags_cons, readTagged_append, tagLetters_append, after_append, ← hμ]
      simp only [tagLetters, List.map_cons, List.map_nil, after, readTagged, List.map_append, List.map_cons,
        List.map_nil, List.reverse_cons]
      rw [hstep, slots_readTagged_dualTags hD hS l w, ← hμ, hlast]

/-- **The read cup and the read cap of a rotation are diagonal through a reading** (the dual law and the dual step
law): the runs of the flipped port under the reversed members, then the runs of the port. -/
theorem turnDiag_runPair_reading (hD : rd.DualLaw) (hS : rd.StepDual) (segs : ℕ → List (ℕ × Bool)) (e : ℕ)
    (b : Bool) (ms : List rd.M) (hl : (segs e).length = ms.length) (l : rd.Lift) (L : ℕ)
    (hL : (rd.den P l (runSel segs (e, !b) ms.reverse)).length = L) :
    TurnDiag L (RT.posOf (rd.den P l (DecoSel.cat (runSel segs (e, !b) ms.reverse) (runSel segs (e, b) ms)))) := by
  rw [den_cat, termLetters_runSel, den_runSel_reading, den_runSel_reading, runTags_flip P segs e b ms hl]
  rw [den_runSel_reading, runTags_flip P segs e b ms hl] at hL
  set W := runTags P segs (e, b) ms
  have hsl := slots_readTagged_dualTags rd hD hS l W
  set U := rd.readTagged (rd.after l (rd.tagLetters (dualTags W))) W with hU
  have hUl : U.length = L := by
    rw [← hL, hU, length_readTagged, length_readTagged, length_dualTags]
  have e1 : (rd.readTagged l (dualTags W)).reverse.reverse = rd.readTagged l (dualTags W) := List.reverse_reverse _
  have hv : ((rd.readTagged l (dualTags W)).reverse).map (fun s => (s.2 : ℕ)) = U.map fun s => (s.2 : ℕ) := by
    rw [List.map_reverse, hsl, List.reverse_reverse]
  have := turnDiag_reverse_append U (rd.readTagged l (dualTags W)).reverse
    (by rw [List.length_reverse, hL, hUl]) (posOf_eq_of_slots hv)
  rw [e1, hUl] at this
  exact this

end MemberReading

end RunsReading

section RunsInstance

variable {P : DecoProgram} (D : DecoReading R) (segs : ℕ → List (ℕ × Bool))

end RunsInstance

end SymPlGH.Record.Direct
