module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenEvalExpr

/-!
# The banks of the evaluator from the bank of full rows

Lemma 14.37. At a consistent node the image of a line of the input word is selected at
the output positions (`image_sel`). So the full row of the node at a column is the bank's full row at the
left block of the input word (`fullRowOf_eq_fullRow`), or zero when there is none. Every bank of the full
rows of all twisted maps (`exists_fullRowBank_blocks`) therefore contains every full row the evaluator
reads (`inLines_fullRowOf`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R}

namespace WordLines

variable (W : WordLines M)

/-- **The image of a line is selected at the output positions.** -/
theorem image_sel {u v : List (Fin R.letters)} (e : Expr R.signature u v) (ℓ : Expr.Labels R.Perms R.readerCount e)
    (hc : R.ConsistentNode laws e ℓ) (hs : KeepsSel laws couponOut e) (h : R.Perms) (su : SelWord R)
    (eu : su.letters = u) (b c : Fin M.blocks) (j : Fin (M.size b)) (k : Fin (M.size c)) :
    R.selAt laws v (R.posOf (outSel couponOut e ℓ (SelWord.move h su))) *ᵥ
        (R.unitOf laws e ℓ *ᵥ ((R.slotAction h ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) *ᵥ
          W.castLine su eu b c j k)) =
      R.unitOf laws e ℓ *ᵥ ((R.slotAction h ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) *ᵥ
        W.castLine su eu b c j k) := by
  have hm : (SelWord.move h su).letters = u := by rw [SelWord.letters_move, eu]
  have sm := hs ℓ (SelWord.move h su) hm hc
  have hy := W.slot_castLine_sel h su eu b c j k
  conv_lhs => rw [← hy]
  conv_rhs => rw [← hy]
  rw [Matrix.mulVec_mulVec (M := R.unitOf laws e ℓ), Matrix.mulVec_mulVec (M := R.selAt laws v _), sm]

/-- **The full row of a node is the bank's full row at the left block of the input word.** -/
theorem fullRowOf_eq_fullRow (hsize : ∀ b, 0 < M.size b) {u v : List (Fin R.letters)} (e : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount e) (h : R.Perms) (su sv : SelWord R) (eu : su.letters = u)
    (ev : sv.letters = v) (c b₀ : Fin M.blocks) (hb : M.leftOf su c = some b₀) :
    W.fullRowOf hsize e ℓ h su sv eu ev c =
      M.fullRow b₀ (fun j => W.lineRow sv ev (R.unitOf laws e ℓ *ᵥ
        ((R.slotAction h ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) *ᵥ
          W.castLine su eu b₀ c j ⟨0,hsize c⟩))) := by
  funext q
  obtain ⟨⟨b,j⟩,p⟩ := q
  unfold MoritaLines.fullRow
  by_cases hq : b = b₀
  · subst hq
    simp only [↓reduceDIte]
    rfl
  · simp only [hq, ↓reduceDIte]
    unfold fullRowOf
    exact W.trueRow_input_off hsize e ℓ h su sv eu ev b c (by rw [hb]; exact fun e => hq (Option.some.inj e).symm) j _ _ _ _

/-- The full row of an expression vanishes when `M.leftOf su c` is `none`. -/
theorem fullRowOf_eq_zero (hsize : ∀ b, 0 < M.size b) {u v : List (Fin R.letters)} (e : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount e) (h : R.Perms) (su sv : SelWord R) (eu : su.letters = u)
    (ev : sv.letters = v) (c : Fin M.blocks) (hb : M.leftOf su c = none) :
    W.fullRowOf hsize e ℓ h su sv eu ev c = 0 := by
  funext q
  exact W.trueRow_input_off hsize e ℓ h su sv eu ev q.1.1 c (by rw [hb]; simp) _ _ _ _ _

/-- **The bank contains every full row the evaluator reads** (Lemma 14.37). -/
theorem inLines_fullRowOf (hsize : ∀ b, 0 < M.size b)
    {n : ℕ} (rep : Fin n → M.FullRow)
    (hrep : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v) (ℓ : Expr.Labels R.Perms R.readerCount e)
      (su sv : SelWord R) (_hv : ∀ s ∈ sv, M.isLine s.1) (eu : su.letters = u) (ev : sv.letters = v)
      (h : R.Perms) (b c : Fin M.blocks) (k : Fin (M.size c))
      (_sel : ∀ j, R.selAt laws v (R.posOf sv) *ᵥ
          (R.unitOf laws e ℓ *ᵥ ((R.slotAction h ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) *ᵥ
            W.castLine su eu b c j k)) =
          R.unitOf laws e ℓ *ᵥ ((R.slotAction h ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) *ᵥ
            W.castLine su eu b c j k)),
      InRowBank rep (M.fullRow b (fun j => W.lineRow sv ev (R.unitOf laws e ℓ *ᵥ
        ((R.slotAction h ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) *ᵥ
          W.castLine su eu b c j k))))) :
    ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v) (ℓ : Expr.Labels R.Perms R.readerCount e)
      (h : R.Perms) (su sv : SelWord R) (eu : su.letters = u) (ev : sv.letters = v) (c : Fin M.blocks),
      R.ConsistentNode laws e ℓ → KeepsSel laws couponOut e → LineExpr M e →
      sv = outSel couponOut e ℓ (SelWord.move h su) → InLines rep (W.fullRowOf hsize e ℓ h su sv eu ev c) := by
  intro u v e ℓ h su sv eu ev c hc hs hl hsv
  subst hsv
  cases hb : M.leftOf su c with
  | none =>
      left
      exact W.fullRowOf_eq_zero hsize e ℓ h su _ eu ev c hb
  | some b₀ =>
      rw [W.fullRowOf_eq_fullRow hsize e ℓ h su _ eu ev c b₀ hb]
      exact hrep e ℓ su _ (lines_of_letters ev (LineExpr.letters hl).2) eu ev h b₀ c ⟨0,hsize c⟩
        (fun j => W.image_sel e ℓ hc hs h su eu b₀ c j _)

end WordLines

end SymPlGH.Evaluation.Odd.Record
