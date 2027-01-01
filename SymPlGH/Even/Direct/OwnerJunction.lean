module

public import SymPlGH.Even.Direct.OwnerReads
public import SymPlGH.Even.Direct.NodeLiveCoupon

/-!
# The live junctions

Lemma 14.20 (a grouping junction as an owner: the read cup of a word on the empty vacuum factors) and
Lemma 14.34. In the read cup of a word the letter at a place and the letter at the mirror place are the two ends of
one diagonal of the cup (`junction_mirror`). The segments of the ports of a junction are those of the word followed by
their duals, so mirror letters have opposite directions (`flags_reverse`, `tags_mirror`): every leaving letter is linked
to an entering letter, and a junction is live (`live_junctionNode`). At an owner with its reads, the inner expression
carries the letters of its row at every compatible reading (`letters_flowC_inner`), so its letters entering at a read
run carry the positions of their runs (`agreeOn_reads_owner`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L}

section Mirror

variable (X : CompressedExpansion R.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (carries : Fin R.signature.coupons → Bool)
  (tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc)
  (tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc))

/-- The output origin of a composite passes the origin of the right factor through the left factor. -/
theorem outOrigins_comp_getD (f g : CExpr R.signature) (vb tb k : ℕ) :
    (outOrigins X ws letterCup tabOrig (.comp f g) vb tb).getD k .occOut =
      PosSrc.through (outOrigins X ws letterCup tabOrig f vb tb)
        ((outOrigins X ws letterCup tabOrig g (vb + nVars f) (tb + nTurns X ws letterCup f)).getD k .occOut) := by
  rw [outOrigins, getD_map_occOut _ rfl]

end Mirror

/-! ## The directions of the letters of a junction -/

section Flags

/-- The decorated word of a segment list reads its segments by address and orientation only. -/
theorem segDecoWord_congr_key (P : DecoProgram) {l l' : List (ℕ × Bool × Bool × ℕ)} (h : l.map segKey = l'.map segKey) :
    segDecoWord P l = segDecoWord P l' := by
  have e : ∀ L : List (ℕ × Bool × Bool × ℕ),
      segDecoWord P L = ((L.map segKey).map fun k => decoWordAt P k.1 k.2.1).flatten := by
    intro L
    simp [segDecoWord, List.map_map, Function.comp_def, segKey]
  rw [e l, e l', h]

end Flags

/-! ## More starts -/

section Marks

variable {d : ℕ} (code : R.Perms ↪ Fin d) (laws : R.Laws)
  (X : CompressedExpansion R.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (carries : Fin R.signature.coupons → Bool) (isStrip : ℕ → Bool) (P : DecoProgram) (D : DecoReading R)
  (segs : ℕ → List (ℕ × Bool)) (ent rd : ℕ × Bool → List Bool) (rr : ℕ × Bool → ℕ → ℕ)
  (Rd : (ℕ → R.Perms) → CExpr R.signature → List (Fin d) → Prop)
  (Cr : CExpr R.signature → List (Fin d) → (ℕ × ℕ × Bool) → ℕ → R.Perms → Prop)

end Marks

/-! ## The read runs of an owner -/

section Reads

variable {d : ℕ} (code : R.Perms ↪ Fin d) (laws : R.Laws)
  (X : CompressedExpansion R.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (carries : Fin R.signature.coupons → Bool) (isStrip : ℕ → Bool)
  (tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc)
  (tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc))
  (P : DecoProgram) (D : DecoReading R) (segsAt : ℕ → List (ℕ × Bool × Bool × ℕ)) (addr : ℕ → ℕ)
  (couponLetters : ∀ k g (su : SelWord R), su.letters = R.signature.input k →
    (couponOut k g su).letters = R.signature.output k)

end Reads

/-! ## The live junctions -/

section Node

variable {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K)
  (progOf : MacroState → DecoProgram) (addrOf raOf : MacroState → ℕ → ℕ)
  (cutsAtOf : MacroState → ℕ → List (ℕ × ℕ × ℕ × ℕ)) (segsAt : MacroState → ℕ → List (ℕ × Bool × Bool × ℕ))
  (memOf : MacroState → MacroVertex → ℕ × Bool × Bool × ℕ → AccTerm)
  (tabVOf : MacroState → MacroVertex → ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R AccTerm))
  (rail : Letter → Bool) (segsOf : MacroState → ℕ → List (ℕ × Bool)) (entOf : MacroState → ℕ × Bool → List Bool)
  (rr : MacroState → ℕ × Bool → ℕ → ℕ) (rdOf : MacroState → ℕ × Bool → List Bool)
  {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d) (laws : R.Laws)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (carries : Fin R.signature.coupons → Bool) (isStrip : ℕ → Bool) (D : DecoReading R)

end Node

end SymPlGH.Record.Direct
