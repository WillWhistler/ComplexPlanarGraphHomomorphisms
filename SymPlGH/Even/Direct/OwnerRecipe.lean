module

public import SymPlGH.Even.Direct.OwnerNode

/-!
# The carried variables of the occurrences of a recipe

See Section 12. An occurrence of a recipe is read at its input and at its output by reader
layers on the segments of its two words (`passCarried`): every carried variable reads the datum letter of its decorated
letter (`occ_carried_kinds`), and the variables are distinct (`occ_carried_nodup`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L}

section Occurrence

variable (P : DecoProgram) (D : DecoReading R) (X : CompressedExpansion R.signature) (ws : WordProgram)

/-- **The reader variables of an occurrence read the letters of their decorated letters** (Lemma 14.34): the input
layer reads the segments of the input word, the output layer those of the output word. -/
theorem occ_carried_kinds (hlo : D.lo = X.letterOf) (hws : ∀ a, (P.word a).map Prod.fst = ws.word a)
    (k : Fin R.signature.coupons) (offV : ℕ) (ls lt : List (ℕ × Bool × Bool × ℕ)) (ms mt : List AccTerm)
    (a₁ a₂ : ℕ) (hs : segDecoWord P ls = P.word a₁) (ht : segDecoWord P lt = P.word a₂)
    (hin : R.signature.input k = (ws.word a₁).map X.letterOf)
    (hout : R.signature.output k = (ws.word a₂).map X.letterOf)
    (hms : ls.length = ms.length) (hmt : lt.length = mt.length) :
    ∀ e ∈ carriedAt P offV ls ms ++ carriedAt P (offV + (R.signature.input k).length + 1) lt mt, ∃ t',
      (decoWordAt P e.2.1.1 e.2.1.2.2)[e.2.1.2.1]? = some t' ∧ offV ≤ e.2.2 ∧
        (CExpr.varKinds (occExpr (S := R.signature) k))[e.2.2 - offV]? = some (some (D.lo t'.1)) := by
  have hletters : ∀ (l : List (ℕ × Bool × Bool × ℕ)) (a : ℕ), segDecoWord P l = P.word a →
      ((segDecoWord P l).map fun t => D.lo t.1) = (ws.word a).map X.letterOf := by
    intro l a h
    rw [h, ← hws, List.map_map, hlo]
    rfl
  have hK : CExpr.varKinds (occExpr (S := R.signature) k) =
      (R.signature.input k).map some ++ ([none] ++ (R.signature.output k).map some) := rfl
  intro e he
  rcases List.mem_append.mp he with he | he
  · obtain ⟨t', ht', hl⟩ := carriedAt_refs P D offV ls ms hms e he
    rw [hletters ls a₁ hs, ← hin] at hl
    have hb := (carriedAt_vars P offV ls ms e he).1
    have hi : e.2.2 - offV < (R.signature.input k).length := (List.getElem?_eq_some_iff.mp hl).1
    refine ⟨t', ht', hb, ?_⟩
    rw [hK, List.getElem?_append_left (by simpa using hi), List.getElem?_map, hl]
    rfl
  · obtain ⟨t', ht', hl⟩ := carriedAt_refs P D _ lt mt hmt e he
    rw [hletters lt a₂ ht, ← hout] at hl
    have hb := (carriedAt_vars P _ lt mt e he).1
    refine ⟨t', ht', by omega, ?_⟩
    have hj : e.2.2 - offV = (R.signature.input k).length +
      (1 + (e.2.2 - (offV + (R.signature.input k).length + 1))) := by
      omega
    rw [hK, hj, List.getElem?_append_right (by simp), List.length_map, Nat.add_sub_cancel_left,
      List.getElem?_append_right (by simp), List.length_singleton, Nat.add_sub_cancel_left, List.getElem?_map, hl]
    rfl

end Occurrence

/-! ## The letters of a compiled recipe -/

section Letters

variable (NT : NodeTables R.signature) (ws : WordProgram) (ra : ℕ → ℕ) (segs : ℕ → List (ℕ × Bool × Bool × ℕ))
  (P : DecoProgram) (X : CompressedExpansion R.signature) (carries : Fin R.signature.coupons → Bool)

/-- The letters of the segment word of dual segments are the letters of the dual word. -/
theorem letters_segDecoWord_dualSegs (l : List (ℕ × Bool × Bool × ℕ)) :
    (segDecoWord P (dualSegs l)).map (fun t => X.letterOf t.1) =
      (WordNode.dualWord ((segDecoWord P l).map Prod.fst)).map X.letterOf := by
  rw [segDecoWord_dualSegs]
  simp [WordNode.dualWord, List.map_reverse, List.map_map, DecoLetter.dual, Function.comp_def]

/-- **An occurrence coupon of a recipe carries the letters of its words and is typed.** -/
theorem letters_occExpr (k : Fin R.signature.coupons) (W₁ W₂ : Word) (hin : R.signature.input k = W₁.map X.letterOf)
    (hout : R.signature.output k = W₂.map X.letterOf) :
    inLettersC X ws (occExpr (S := R.signature) k) = W₁.map X.letterOf ∧
      outLettersC X ws (occExpr (S := R.signature) k) = W₂.map X.letterOf ∧ LetTyped X ws
        (occExpr (S := R.signature) k) :=
  ⟨hin, hout, trivial, ⟨trivial, trivial, rfl⟩, rfl⟩

/-- **A decoder carries the letters of its datum coupon and is typed**, its leg carrying the last output letter. -/
theorem letters_decoderExpr (k : Fin R.signature.coupons) (r : ℕ) (W₁ W₂ : Word)
    (hin : R.signature.input k = W₁.map X.letterOf) (hout : R.signature.output k = W₂.map X.letterOf)
    (hr : (R.signature.output k).dropLast ++ (portWordAt ws (r,false)).map X.letterOf = R.signature.output k) :
    inLettersC X ws (decoderExpr (S := R.signature) k r) = W₁.map X.letterOf ∧
      outLettersC X ws (decoderExpr (S := R.signature) k r) = W₂.map X.letterOf ∧
      LetTyped X ws (decoderExpr (S := R.signature) k r) :=
  ⟨hin, hr.trans hout, trivial, ⟨trivial, ⟨trivial, trivial⟩, hr.symm⟩, rfl⟩

/-- **An occurrence of a recipe carries the letters of its datum coupon and is typed**, at a decoder as well. -/
theorem letters_couponExpr_occ {l a b : ℕ} {k : Fin R.signature.coupons} (hL : NT.listOne l = false)
    (hk : NT.occOf l (ws.word a) (ws.word b) = some k) (hin : R.signature.input k = (ws.word a).map X.letterOf)
    (hout : R.signature.output k = (ws.word b).map X.letterOf) :
    inLettersC X ws (couponExpr NT ws l a b) = (ws.word a).map X.letterOf ∧
      outLettersC X ws (couponExpr NT ws l a b) = (ws.word b).map X.letterOf ∧
      LetTyped X ws (couponExpr NT ws l a b) := by
  unfold couponExpr
  simp only [hL, Bool.false_eq_true, ↓reduceIte, hk]
  cases hd : decoderLeg NT ws l b k with
  | none => exact letters_occExpr ws X k _ _ hin hout
  | some r => exact letters_decoderExpr ws X k r _ _ hin hout (dropLast_append_decoderLeg hd X.letterOf hout)

end Letters

end SymPlGH.Record.Direct
