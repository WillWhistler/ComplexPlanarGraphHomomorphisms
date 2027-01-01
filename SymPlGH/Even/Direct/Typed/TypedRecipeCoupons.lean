module

public import SymPlGH.Even.Direct.Typed.TypedNodeReads
public import SymPlGH.Even.Direct.RecipeRunFlow
public import SymPlGH.Even.Direct.Replay.ReplayOracleInst

/-!
# The typed coupons of the recipes

Lemmas 13.25, 14.34 and 14.37 (types by recursion on the
expression). The typed node of an owner recipe is the recipe translated over typed data. The node tables of the typed
datum read the occurrences off the typed words, the untyped word and its lift decoded from the typed letters
(`typedNodeTables`, `occOfT_typed`); the typed spine of a typed address is the typed spine of the address
(`spinePieces_typedProgram`). So the typed node of a coupon of a recipe is the coupon at its typed addresses
(`typedCExpr_couponExpr`): the typed readers of its read inputs (`inReadOf_typed`), then the typed table with the typed
readers of its fresh outputs (`freshReadOf_typed`), or the
typed occurrence, in its decoder form at a decoder (`decoderLeg_typed`, `typedCExpr_decoderExpr`). The typed node of a
compiled cap is the compiled cap at the typed cuts (`typedCExpr_cutCap`). An instrumented state is in order exactly
when its node with renamed identities is, identities renamed on ports of the same words (`elimStateOK_renameIds`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Tables

variable {L : ExactFieldPresentation} {R₀ R : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters R R₀.letters H) (lo : Letter → Fin R₀.letters) (lo' : Letter → Fin R.letters)
  (tl : Letter → H → Letter)
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  (I : T.CouponImage mat) (dec : Letter → Letter × H)

/-- **The untyped word of a typed word with its left lift**: every typed letter read back, the lift of its first
letter (`1` on the empty word). -/
def decWord (v : Word) : Word × H := (v.map fun y => (dec y).1, (v.head?.map fun y => (dec y).2).getD 1)

variable (NT : NodeTables R₀.signature)

end Tables

/-! ## The typed spines -/

section Spines

variable {L : ExactFieldPresentation} {R₀ R : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters R R₀.letters H) (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter) (ws : WordProgram)

end Spines

/-! ## The typed coupons of a recipe -/

section Coupons

variable {L : ExactFieldPresentation} {R₀ R : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters R R₀.letters H) (lo : Letter → Fin R₀.letters) (lo' : Letter → Fin R.letters)
  (tl : Letter → H → Letter)
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  (I : T.CouponImage mat) (dec : Letter → Letter × H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (NT : NodeTables R₀.signature)

/-- The output letters of a fresh piece are the letters of its word. -/
theorem outLettersC_freshPiece (rl : Letter → Fin R₀.letters) (hrl : ∀ a, rl a = X.letterOf a) (b : Bool) (c : ℕ)
    (h1 : b = true → (ws.word c).length = 1) :
    outLettersC X ws (freshPiece rl ws b c) = (ws.word c).map X.letterOf := by
  cases b
  · simp [freshPiece, outLettersC, portWordAt]
  · obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp (h1 rfl)
    simp [freshPiece, outLettersC, hx, hrl]

/-- The tensor list of a cons onto a nonempty list, in closed form. -/
theorem tensorList_cons_of_ne_nil {n : ℕ} {S : CouponSignature n} (c : CExpr S) {cs : List (CExpr S)}
    (h : cs ≠ []) : tensorList (c :: cs) = (tensorList cs).map (.tensor c) := by
  cases cs with
  | nil => exact absurd rfl h
  | cons _ _ => rfl

/-- **The output letters of the pieces of a target side by side** are the letters of the pieces. -/
theorem outLettersC_tensorFresh (rl : Letter → Fin R₀.letters) (hrl : ∀ a, rl a = X.letterOf a) :
    ∀ (fl : List Bool) (cs : List ℕ), fl.length = cs.length →
      (∀ j c, cs[j]? = some c → fl.getD j false = true → (ws.word c).length = 1) →
      ∀ e, tensorList (List.zipWith (freshPiece rl ws) fl cs) = some e →
        outLettersC X ws e = (cs.flatMap ws.word).map X.letterOf
  | [], [], _, _, e, h => by simp [tensorList] at h
  | [b], [c], _, h1, e, h => by
      have h' : tensorList (List.zipWith (freshPiece (S := R₀.signature) rl ws) [b] [c]) =
          some (freshPiece rl ws b c) := rfl
      rw [h', Option.some.injEq] at h
      subst h
      rw [outLettersC_freshPiece X ws rl hrl b c (h1 0 c rfl)]
      simp
  | b :: b' :: fl, c :: c' :: cs, hl, h1, e, h => by
      rw [List.zipWith_cons_cons, tensorList_cons_of_ne_nil _ (by simp)] at h
      obtain ⟨e', he', rfl⟩ := Option.map_eq_some_iff.mp h
      have ih := outLettersC_tensorFresh rl hrl (b' :: fl) (c' :: cs) (by simpa using hl)
        (fun j c₀ hj hb => h1 (j + 1) c₀ (by simpa using hj) (by simpa using hb)) e' he'
      simp only [outLettersC, ih, outLettersC_freshPiece X ws rl hrl b c (h1 0 c rfl), List.flatMap_cons,
        List.map_append]
  | [], _ :: _, hl, _, _, _ => absurd hl (by simp)
  | _ :: _, [], hl, _, _, _ => absurd hl (by simp)
  | [_], _ :: _ :: _, hl, _, _, _ => absurd hl (by simp)
  | _ :: _ :: _, [_], hl, _, _, _ => absurd hl (by simp)

/-- The input letters of a fresh piece are the letters of its word. -/
theorem inLettersC_freshPiece (rl : Letter → Fin R₀.letters) (b : Bool) (c : ℕ) :
    inLettersC X ws (freshPiece rl ws b c) = (ws.word c).map X.letterOf := by
  cases b <;> simp [freshPiece, inLettersC, portWordAt]

/-- **The input letters of the pieces of a source side by side** are the letters of the words of the pieces. -/
theorem inLettersC_tensorFresh (rl : Letter → Fin R₀.letters) :
    ∀ (fl : List Bool) (cs : List ℕ), fl.length = cs.length →
      ∀ e, tensorList (List.zipWith (freshPiece rl ws) fl cs) = some e →
        inLettersC X ws e = (cs.flatMap ws.word).map X.letterOf
  | [], [], _, e, h => by simp [tensorList] at h
  | [b], [c], _, e, h => by
      have h' : tensorList (List.zipWith (freshPiece (S := R₀.signature) rl ws) [b] [c]) =
          some (freshPiece rl ws b c) := rfl
      rw [h', Option.some.injEq] at h
      subst h
      rw [inLettersC_freshPiece X ws rl b c]
      simp
  | b :: b' :: fl, c :: c' :: cs, hl, e, h => by
      rw [List.zipWith_cons_cons, tensorList_cons_of_ne_nil _ (by simp)] at h
      obtain ⟨e', he', rfl⟩ := Option.map_eq_some_iff.mp h
      have ih := inLettersC_tensorFresh rl (b' :: fl) (c' :: cs) (by simpa using hl) e' he'
      simp only [inLettersC, ih, inLettersC_freshPiece X ws rl b c, List.flatMap_cons, List.map_append]
  | [], _ :: _, hl, _, _ => absurd hl (by simp)
  | _ :: _, [], hl, _, _ => absurd hl (by simp)
  | [_], _ :: _ :: _, hl, _, _ => absurd hl (by simp)
  | _ :: _ :: _, [_], hl, _, _ => absurd hl (by simp)

end Coupons

/-! ## Renamed identities -/

section RenameState

variable {L : ExactFieldPresentation} {R : RecordDatum L}

variable {d : ℕ} (hr : ∀ a, R.readerCount a ≤ d) (A : SelAlg R) (O : ℕ → A.Sel) (r : ℕ × Bool → ℕ × Bool)

end RenameState

section RenameElim

variable {L : ExactFieldPresentation} {R : RecordDatum L} {d : ℕ} (code : R.Perms ↪ Fin d)
  (hr : ∀ a, R.readerCount a ≤ d) (laws : R.Laws)
  (X : CompressedExpansion R.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (carries : Fin R.signature.coupons → Bool) (isStrip : ℕ → Bool) (P : DecoProgram) (D : DecoReading R)
  (segs : ℕ → List (ℕ × Bool))
  (Rd : (ℕ → R.Perms) → CExpr R.signature → List (Fin d) → Prop)
  (Cr : CExpr R.signature → List (Fin d) → (ℕ × ℕ × Bool) → ℕ → R.Perms → Prop)
  (r : ℕ × Bool → ℕ × Bool)

end RenameElim

end SymPlGH.Record.Direct
