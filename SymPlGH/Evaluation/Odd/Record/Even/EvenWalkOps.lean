module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkSpec
public import SymPlGH.Evaluation.Odd.Record.Even.EvenRestBasics
public import SymPlGH.Evaluation.Odd.Record.Even.EvenSelMove

/-!
# The term operations of the walk on the tokens of decorated terms

Lemma 14.37. The walk keeps the selected words of the evaluator as the postfix
tokens of their terms over the decorated word program. Its prefixes and suffixes are the descents on
tokens, its moves map the tokens, its concatenations append the tokens and a concatenation token; on terms without
the slots of the duplications of COPY these are the operations of the representation `decoAlg` (`walkOps_deco`).
The output selected words of the memoised word handle keep this invariant when the oracle values do
(`noDupRef_memoHout`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CompressedExpansion DecoProgram eraseDecorated portWordAt)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

section Ops

variable (P : DecoProgram) (D : DecoReading R)

/-- **The term operations of the walk are those of the representation** on the tokens of terms without the slots of
the duplications. -/
theorem walkOps_deco (lens : List ℕ) (vals : List R.Perms) (hC : DCtx.Fits (P, lens, vals) D)
    (HoutO : CExpr R.signature → ℕ → DecoSel R R.Perms → DecoSel R R.Perms)
    (hout : ∀ c off σ, NoDupRef σ → NoDupRef (HoutO c off σ)) :
    WalkOps (decoAlg P D) HoutO DecoSel.tokens NoDupRef
      (fun σ n => (termTakeProgram R).run ((P, lens, vals), (σ, n)))
      (fun σ n => (termDropProgram R).run ((P, lens, vals), (σ, n)))
      (fun h σ => σ.map (moveTok h)) (fun a b => a ++ b ++ [catTok]) where
  tk_enc σ n hσ := termTakeProgram_run D (P, lens, vals) hC σ hσ n
  dr_enc σ n hσ := termDropProgram_run D (P, lens, vals) hC σ hσ n
  mv_enc h σ _ := (tokens_move h σ).symm
  ct_enc _ _ _ _ := rfl
  inv_take n σ hσ := noDupRef_take P D n σ hσ
  inv_drop n σ hσ := noDupRef_drop P D n σ hσ
  inv_move h σ hσ := noDupRef_move h σ hσ
  inv_cat _ _ ha hb := ⟨ha, hb⟩
  inv_lit _ := trivial
  inv_out := hout
  take_move n h σ := DecoSel.take_move P D h σ n
  drop_move n h σ := DecoSel.drop_move P D h σ n
  move_move a b σ := DecoSel.move_move a b σ
  move_one σ := DecoSel.move_one σ

end Ops

section Out

variable {M : MoritaLines R laws} {d : ℕ} (hr : ∀ a, R.readerCount a ≤ d)
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (X : CompressedExpansion R.signature) (cl : ℕ → Fin R.letters) (tr : SymPlGH.Record.Direct.Letter → ℕ → ℕ)
  (P : DecoProgram) (D : DecoReading R) (trLabel : ℕ) (rr : Fin R.letters) (isStrip : ℕ → Bool)
  (Or : ℕ → DecoSel R R.Perms)

/-- **The output selected words of the memoised word handle have no slots of the duplications** when the oracle
values have none. -/
theorem noDupRef_memoHout (hOr : ∀ off, NoDupRef (Or off)) (c : CExpr R.signature) (off : ℕ)
    (σ : DecoSel R R.Perms) (hσ : NoDupRef σ) :
    NoDupRef (memoHout laws hr couponOut X cl tr P D trLabel rr isStrip Or c off σ) := by
  unfold memoHout
  rcases hs : stripPort isStrip c with _ | t
  · have hfb : ∀ c' : CExpr R.signature, NoDupRef
        (outFallback laws X (eraseDecorated P) (decoAlg P D) couponOut c' σ) := by
      intro c'
      unfold outFallback
      split
      · rename_i E _ _
        by_cases hF : SymPlGH.Record.Direct.Forced R laws E
        · simp only [hF, ↓reduceDIte]
          exact True.intro
        · simp only [hF, ↓reduceDIte]
          exact hσ
      · exact hσ
    cases c with
    | cup q => exact hOr off
    | cap q => trivial
    | identity q => exact hσ
    | table l s t =>
        simp only [wordNodeOutO, wordNodeOut]
        split_ifs
        · exact ⟨trivial, noDupRef_take P D _ _ hσ⟩
        · unfold slotOut
          split
          · split
            · trivial
            · exact hσ
          · exact hσ
    | occ k => exact hfb (CExpr.occ k)
    | read a => exact hfb (CExpr.read a)
    | select ls => exact hfb (CExpr.select ls)
    | comp f g => exact hfb (CExpr.comp f g)
    | tensor f g => exact hfb (CExpr.tensor f g)
  · exact ⟨noDupRef_take P D _ _ (hOr off), trivial, noDupRef_take P D _ _ (noDupRef_drop P D _ _ (hOr off))⟩

end Out

end SymPlGH.Evaluation.Odd.Record.EvenProg
