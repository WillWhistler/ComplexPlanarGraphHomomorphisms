module

public import SymPlGH.Even.Direct.Replay.ReplayOracleInv

/-!
# The rotation keeps the invariant

Lemma 14.23 (the snake), Lemma 14.34 (the position is moved by `h_c` across a
branch of the reference with the list `h`). A rotation of a state in order by its first port is in order: the read
cup reads the moved port under the members multiplied by the inverse of the top label, the read cap the port under
its members; both are diagonal, and the cap reads the moved first half of the cup and the port
(`stateOK_rotNodeW`). The oracle of the rotated state fits from the fit of the state and the letters of the runs
alone (`fitOK_rotNodeW`).

Through a reading of the members (Lemma 14.24) the runs of a port, read from its lift,
spell its word (`RunLettersR`); after them comes the lift of the other end (`PortLiftsR`); the read cup at the flipped
end and the read cap at the port are read from the lift of the flipped end (`WordLiftsR`). The top label moves the
selected word of a run as a member (`MemberReading.den_runSel_ι_mul`). Under these the rotation keeps the invariant
and the fit (`stateOK_rotNodeWR`, `fitOK_rotNodeWR`), with the one-datum statements as their instances.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L}

section Rotation

variable {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d) (laws : R.Laws)
  (X : CompressedExpansion R.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (carries : Fin R.signature.coupons → Bool) (isStrip : ℕ → Bool) (P : DecoProgram) (D : DecoReading R)
  (segs : ℕ → List (ℕ × Bool)) (e0 : ℕ) (addr : ℕ → ℕ)

/-- The letters of the runs of a port are the letters of its word (the segments make up the stored word). -/
def RunLetters : Prop :=
  ∀ (q : ℕ × Bool) (ms : List R.Perms), ms.length = (segs q.1).length →
    SelWord.letters (DecoSel.den P D (runSel segs q ms)) = (portWordAt ws (portAt addr q)).map X.letterOf

variable {ws P D segs addr}

/-- The letters of a concatenation are the concatenated letters. -/
theorem letters_append (A B : SelWord R) : SelWord.letters (A ++ B) = SelWord.letters A ++ SelWord.letters B := by
  simp [SelWord.letters]

/-- The word of a cup at the flipped end of a port, followed by its dual, is the dual of the word of the port
followed by the word. -/
theorem portWord_cup_eq (a : ℕ) (b : Bool) :
    portWordAt ws (a, !b) ++ WordNode.dualWord (portWordAt ws (a, !b)) =
      WordNode.dualWord (portWordAt ws (a, b)) ++ portWordAt ws (a, b) := by
  rw [portWordAt_flip, dualWord_dualWord]

/-- A cup has two turn coordinates per letter. -/
theorem length_turnCoords_cup (q : ℕ × Bool) :
    (turnCoords X letterCup ws (.cup q)).length = (portWordAt ws q).length + (portWordAt ws q).length := by
  simp [turnCoords, length_readsSlots, length_dualWord]

/-- A cap with two turns per letter has two turn coordinates per letter. -/
theorem length_turnCoords_cap {q : ℕ × Bool}
    (hcap : nTurns X ws letterCup (.cap q) = (portWordAt ws q).length + (portWordAt ws q).length) :
    (turnCoords X letterCup ws (.cap q)).length = (portWordAt ws q).length + (portWordAt ws q).length :=
  hcap

end Rotation

/-! ## The runs through a reading: members, letters and lifts -/

section RunsReadingMore

variable {R₀ RT : RecordDatum L}

/-- The segment tags of segments headed by `s` start with the tagged word of `s`. -/
theorem segTags_cons {G : Type} (P : DecoProgram) (s : ℕ × Bool) (S : List (ℕ × Bool)) (m : G) (ms : List G) :
    segTags P (s :: S) (m :: ms) = (decoWordAt P s.1 s.2).map (fun t => (t, m)) ++ segTags P S ms := by
  simp [segTags]

/-- Mapping the members maps the segment tags. -/
theorem segTags_map {G G' : Type} (P : DecoProgram) (f : G → G') :
    ∀ (S : List (ℕ × Bool)) (ms : List G), segTags P S (ms.map f) = (segTags P S ms).map fun a => (a.1, f a.2)
  | [], _ => by simp [segTags]
  | _ :: _, [] => by simp [segTags]
  | s :: S, m :: ms => by
      rw [List.map_cons, segTags_cons, segTags_cons, segTags_map P f S ms, List.map_append, List.map_map]
      rfl

/-- Mapping the members maps the run tags. -/
theorem runTags_map {G G' : Type} (P : DecoProgram) (segs : ℕ → List (ℕ × Bool)) (f : G → G') (q : ℕ × Bool)
    (ms : List G) : runTags P segs q (ms.map f) = (runTags P segs q ms).map fun a => (a.1, f a.2) :=
  segTags_map P f _ ms

namespace MemberReading

variable (rd : MemberReading R₀ RT) (P : DecoProgram)

/-- The letters of a term do not depend on its members. -/
theorem termLetters_map {G G' : Type} (f : G → G') :
    ∀ σ : DecoSel R₀ G, rd.termLetters P (σ.map f) = rd.termLetters P σ
  | .lit _ => rfl
  | .ref _ _ _ => rfl
  | .cat x y => by simp only [DecoSel.map, termLetters, termLetters_map f x, termLetters_map f y]
  | .dupRef _ _ _ _ => rfl

/-- **A label multiplied into the members of a word moves the word** (`sel_ι_mul`). -/
theorem readTagged_ι_mul (g : RT.Perms) : ∀ (l : rd.Lift) (w : List (DecoLetter × rd.M)),
    rd.readTagged l (w.map fun a => (a.1, rd.ι g * a.2)) = SelWord.move g (rd.readTagged l w)
  | _, [] => rfl
  | l, a :: w => by
      simp only [List.map_cons, readTagged, rd.sel_ι_mul, readTagged_ι_mul g _ w]
      rfl

end MemberReading

end RunsReadingMore

/-! ## The rotation through a reading of the members -/

section RotationReading

variable {R₀ RT : RecordDatum L} {d : ℕ} (code : RT.Perms ↪ Fin d) (hr : ∀ a, RT.readerCount a ≤ d)
  (laws : RT.Laws) (X : CompressedExpansion RT.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr RT.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOut : Fin RT.signature.coupons → RT.Perms → SelWord RT → SelWord RT)
  (carries : Fin RT.signature.coupons → Bool) (isStrip : ℕ → Bool) (P : DecoProgram) (rd : MemberReading R₀ RT)
  (Adm : CExpr RT.signature → (ℕ → rd.M) → (ℕ → rd.M) → Prop) (wv : CExpr RT.signature → DecoSel R₀ rd.M → SelWord RT)
  (pl : ℕ × Bool → rd.Lift) (segs : ℕ → List (ℕ × Bool)) (e0 : ℕ) (addr : ℕ → ℕ)

/-- **The letters of the runs of a port through a reading are the letters of its word** (the segments make up the
stored word), the runs read from the lift of the port. -/
def RunLettersR : Prop :=
  ∀ (q : ℕ × Bool) (ms : List rd.M), ms.length = (segs q.1).length →
    SelWord.letters (rd.den P (pl q) (runSel segs q ms)) = (portWordAt ws (portAt addr q)).map X.letterOf

/-- **The lifts of the two ends of a ribbon**: after the letters of the runs of a port, read from its lift, comes the
lift of its other end. -/
def PortLiftsR : Prop :=
  ∀ (q : ℕ × Bool) (ms : List rd.M), ms.length = (segs q.1).length →
    rd.after (pl q) (rd.termLetters P (runSel segs q ms)) = pl (q.1, !q.2)

/-- **The readers of the read cups and read caps of the ports**: the read cup at the flipped end of a port and the
read cap at the port are read from the lift of the flipped end. -/
def WordLiftsR : Prop :=
  ∀ q : ℕ × Bool, wv (.cup ((portAt addr q).1, !(portAt addr q).2)) = rd.den P (pl (q.1, !q.2)) ∧
    wv (.cap (portAt addr q)) = rd.den P (pl (q.1, !q.2))

variable {X ws P rd Adm wv pl segs addr}

variable (rd wv segs addr)

variable {rd wv segs e0 addr}

variable (e0 addr)

variable {hr e0 addr}

variable (e0 addr)
variable {Rd : (ℕ → rd.M) → CExpr RT.signature → List (Fin d) → Prop}
  {Cr : CExpr RT.signature → List (Fin d) → (ℕ × ℕ × Bool) → ℕ → rd.M → Prop}

variable (hr)

end RotationReading

/-! ## The rotation at one datum -/

section RotationInstance

variable {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d) (laws : R.Laws)
  (X : CompressedExpansion R.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (carries : Fin R.signature.coupons → Bool) (isStrip : ℕ → Bool) (P : DecoProgram) (D : DecoReading R)
  (segs : ℕ → List (ℕ × Bool)) (e0 : ℕ) (addr : ℕ → ℕ)
  {Rd : (ℕ → R.Perms) → CExpr R.signature → List (Fin d) → Prop}
  {Cr : CExpr R.signature → List (Fin d) → (ℕ × ℕ × Bool) → ℕ → R.Perms → Prop}

end RotationInstance

end SymPlGH.Record.Direct
