module

public import SymPlGH.Even.Direct.OwnerRecipe

/-!
# The strands of a recipe of occurrences

Lemma 14.34 (every strand of the expansion has a chosen start, at an end or at a cut of a circle) and
Lemma 14.20. The start variables of a recipe are the reader variables of the outputs of its
occurrences and the variables of its tables (`recipeStart`). In a recipe of occurrences, identities and read caps
(`OccTree`, no table and no read cup) every output letter has as origin an input letter or a start variable
(`origins_occTree`), and every reader variable of an occurrence is a start variable or is linked by one link to an input
letter or to a start variable (`inputSteps_occTree`). So in such a recipe read from the empty word every strand starts
at a start variable: the vacua of the owners and the completed owners of the entrance.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

variable {L : ExactFieldPresentation} {R : RecordDatum L}

section Starts

variable (NT : NodeTables R.signature) (ws : WordProgram) (ra : ℕ → ℕ)

/-- **The start variables of a recipe** at the variable offset `offV`: the reader variables of the outputs of its
occurrences (at a decoder, of its outputs but the leg) and the variables of its tables. -/
def recipeStart : Recipe → ℕ → ℕ → Bool
  | .coupon l s t, offV, v =>
      if NT.listOne l then decide (offV ≤ v ∧ v < offV + nVars (couponExpr NT ws l (ra s) (ra t)))
      else match NT.occOf l (ws.word (ra s)) (ws.word (ra t)) with
        | some k => decide (offV + (R.signature.input k).length + 1 ≤ v ∧
            v < offV + nVars (couponExpr NT ws l (ra s) (ra t)))
        | none => false
  | .identity _, _, _ => false
  | .cup _, _, _ => false
  | .cap _, _, _ => false
  | .comp f g, offV, v => recipeStart f offV v || recipeStart g (offV + nVars (recipeC NT ws ra (fun _ => []) f)) v
  | .tensor f g, offV, v => recipeStart f offV v || recipeStart g (offV + nVars (recipeC NT ws ra (fun _ => []) f)) v

end Starts

/-! ## The origins of the outputs -/

section Origins

variable (NT : NodeTables R.signature) (ws : WordProgram) (ra : ℕ → ℕ) (segs : ℕ → List (ℕ × Bool × Bool × ℕ))
  (P : DecoProgram) (X : CompressedExpansion R.signature) (carries : Fin R.signature.coupons → Bool)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc)
  (tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc))

/-- The output origins of an occurrence expression are its occurrence outputs. -/
theorem outOrigins_occExpr (k : Fin R.signature.coupons) (vb tb j : ℕ) (hj : j < (R.signature.output k).length) :
    (outOrigins X ws letterCup tabOrig (occExpr (S := R.signature) k) vb tb).getD j .occOut =
      .var (vb + (R.signature.input k).length + 1 + j) := by
  simp [occExpr, outOrigins, List.getD_eq_getElem?_getD, hj, PosSrc.through, nVars, CExpr.varKinds]

variable (cw cv : ℕ → List AccTerm)
  (tabV : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R AccTerm)) (rail : Letter → Bool)
  (TableOK : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R AccTerm) → Prop)

variable (D : DecoReading R)

end Origins

/-! ## The start marks -/

section Marks

variable (P : DecoProgram) (D : DecoReading R)

/-- The label of the decorated letter carried by an entry. -/
def carriedLabel (e : AccTerm × (ℕ × ℕ × Bool) × ℕ) : ℕ × ℕ :=
  ((decoWordAt P e.2.1.1 e.2.1.2.2).getD e.2.1.2.1 ((0, false), (0, 0), [])).2.1

/-- **The start marks of a list of carried positions**: the label of the decorated letter and the variable of every
entry whose variable is a start. -/
def startMarks (E : List (AccTerm × (ℕ × ℕ × Bool) × ℕ)) (isStart : ℕ → Bool) : List ((ℕ × ℕ) × ℕ) :=
  E.filterMap fun e => if isStart e.2.2 then some (carriedLabel P e, e.2.2) else none

/-- A start mark is the carried label of a carried entry at a start variable. -/
theorem mem_startMarks {E : List (AccTerm × (ℕ × ℕ × Bool) × ℕ)} {isStart : ℕ → Bool} {s : (ℕ × ℕ) × ℕ} :
    s ∈ startMarks P E isStart ↔ ∃ e ∈ E, isStart e.2.2 = true ∧ (carriedLabel P e, e.2.2) = s := by
  simp only [startMarks, List.mem_filterMap]
  constructor
  · rintro ⟨e, he, h⟩
    by_cases hs : isStart e.2.2 = true
    · simp only [hs, ↓reduceIte, Option.some.injEq] at h
      exact ⟨e, he, hs, h⟩
    · simp [hs] at h
  · rintro ⟨e, he, hs, h⟩
    exact ⟨e, he, by simp [hs, h]⟩

/-- Every start variable of a carried entry is a variable of the start marks. -/
theorem startMarks_vars (E : List (AccTerm × (ℕ × ℕ × Bool) × ℕ)) (isStart : ℕ → Bool) :
    ∀ e ∈ E, isStart e.2.2 = true → e.2.2 ∈ (startMarks P E isStart).map Prod.snd := by
  intro e he hs
  exact List.mem_map.mpr ⟨_, (mem_startMarks P).mpr ⟨e, he, hs, rfl⟩, rfl⟩

end Marks

/-! ## The members of the start variables -/

section Members

variable (NT : NodeTables R.signature) (ws : WordProgram) (ra : ℕ → ℕ) (segs : ℕ → List (ℕ × Bool × Bool × ℕ))
  (P : DecoProgram) (X : CompressedExpansion R.signature) (carries : Fin R.signature.coupons → Bool)
  (mem : ℕ × Bool × Bool × ℕ → AccTerm) (cw cv : ℕ → List AccTerm)

end Members

end SymPlGH.Record.Direct
