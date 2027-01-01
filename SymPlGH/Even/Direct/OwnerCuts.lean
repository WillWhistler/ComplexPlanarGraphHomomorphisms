module

public import SymPlGH.Even.Direct.OwnerNode

/-!
# The returns of the cut circles of an owner

Lemmas 14.34 and 14.36 (every strand of the expansion has a chosen start, at an end or at a cut of a circle, with a
variable x_τ; a circle whose return position differs from its cut has two orthogonal selections on one piece).

A circle inside an owner is cut at a read cap and read there by its variable; the circle returns to the cap on the dual
of the cut letter. At every compatible reading of the recipe the variable of the cut holds the slot of the return
(`passCuts_slots`): it holds the position of the cut letter, which is the slot of that letter, and the slots of a read
cap are diagonal.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L}

local notation "Recipe" => SymPlGH.Record.Direct.Expr

/-! ## The hypotheses of a reading at the factors of a composite -/

section Split

variable {d : ℕ} {code : R.Perms ↪ Fin d} {laws : R.Laws} {X : CompressedExpansion R.signature} {ws : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R}
  {carries : Fin R.signature.coupons → Bool} {isStrip : ℕ → Bool} {occVal : ℕ → Fin d}

end Split

/-! ## The variable of a cut holds the slot of the return of its circle -/

section Returns

variable (NT : NodeTables R.signature) (ws : WordProgram) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))
  (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (cw cv : ℕ → List AccTerm) (rail : Letter → Bool) (P : DecoProgram)
  (X : CompressedExpansion R.signature) (carries : Fin R.signature.coupons → Bool)
  {d : ℕ} (code : R.Perms ↪ Fin d) (laws : R.Laws)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R) (isStrip : ℕ → Bool)
  (tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc)
  (tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc))

/-- **The expression of a recipe is no occurrence**: a coupon is a table between the readers of its read inputs and of
its fresh outputs, an occurrence between the readers of its letters, or an identity. -/
theorem recipeC_ne_occ (k : Fin R.signature.coupons) : ∀ r : Recipe, recipeC NT ws ra cutsAt r ≠ .occ k
  | .coupon l s t, h => by
      simp only [recipeC, translateRecipeCut, couponExpr, tableExpr] at h
      split_ifs at h <;> (repeat' split at h) <;> simp [occExpr, decoderExpr] at h
  | .identity _, h => by simp [recipeC, translateRecipeCut] at h
  | .cup _, h => by simp [recipeC, translateRecipeCut] at h
  | .cap w, h => by
      simp only [recipeC, translateRecipeCut] at h
      cases hts : (cutsAt w).map Prod.snd <;> simp [hts, cutCap] at h
  | .comp _ _, h => by simp [recipeC, translateRecipeCut] at h
  | .tensor _ _, h => by simp [recipeC, translateRecipeCut] at h

/-- **No composite of a recipe is an occurrence read.** -/
theorem occRead_recipeC (f g : Recipe) :
    (occReadNode carries (recipeC NT ws ra cutsAt f) (recipeC NT ws ra cutsAt g) ||
      occReadLeg carries (recipeC NT ws ra cutsAt f) (recipeC NT ws ra cutsAt g)) = false := by
  rw [Bool.or_eq_false_iff]
  constructor
  · cases h : occReadNode carries (recipeC NT ws ra cutsAt f) (recipeC NT ws ra cutsAt g)
    · rfl
    · obtain ⟨k, -, hf, -, -⟩ := eq_of_occReadNode h
      exact absurd hf (recipeC_ne_occ NT ws ra cutsAt k f)
  · cases h : occReadLeg carries (recipeC NT ws ra cutsAt f) (recipeC NT ws ra cutsAt g)
    · rfl
    · obtain ⟨k, -, -, hf, -, -⟩ := eq_of_occReadLeg h
      exact absurd hf (recipeC_ne_occ NT ws ra cutsAt k f)

/-- **A compiled cap reads the dual word and the word of its cap** when the pieces of every cut make up the word. -/
theorem inLettersC_cutCap (letter : ℕ × Bool → Fin R.letters) (A : ℕ) (ts : List (ℕ × ℕ × ℕ))
    (hts : ∀ t ∈ ts, ∃ x, ws.word t.2.1 = [x] ∧ ws.word t.1 ++ ([x] ++ ws.word t.2.2) = ws.word A) :
    inLettersC X ws (cutCap letter A ts) = (WordNode.dualWord (ws.word A) ++ ws.word A).map X.letterOf := by
  cases ts with
  | nil => simp [cutCap, inLettersC, portWordAt]
  | cons t ts =>
      obtain ⟨x, hx, hW⟩ := hts t List.mem_cons_self
      simp [cutCap, cutLayer, readPiece, inLettersC, portWordAt, ← hW, hx]

variable (hws : ∀ a, (P.word a).map Prod.fst = ws.word a) (hrl : ∀ a, NT.readLetter a = X.letterOf a)
  (couponLetters : ∀ k g (su : SelWord R), su.letters = R.signature.input k →
    (couponOut k g su).letters = R.signature.output k)

end Returns

/-! ## The oracle at the return of a circle -/

section Oracle

variable (NT : NodeTables R.signature) (ws : WordProgram) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))
  (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (cw cv : ℕ → List AccTerm)
  (tabV : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R AccTerm)) (rail : Letter → Bool)
  (P : DecoProgram) (X : CompressedExpansion R.signature) (carries : Fin R.signature.coupons → Bool)
  {d : ℕ} (hr : ∀ a, R.readerCount a ≤ d)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)]) (D : DecoReading R)
  (TableOK : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R AccTerm) → Prop)
  (hws : ∀ a, (P.word a).map Prod.fst = ws.word a)

end Oracle

end SymPlGH.Record.Direct
