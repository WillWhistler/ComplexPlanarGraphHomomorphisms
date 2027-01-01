module

public import SymPlGH.Even.Direct.Route.RouteHandleRep
public import SymPlGH.Evaluation.Odd.Record.TypedMemoHandle
public import SymPlGH.Evaluation.Odd.Record.RowsUntwisted

/-!
# The handle of the word nodes at the lifts represents their rows

Lemma 14.37, at the lifts of the letters (Lemma 14.24).

At a word node the handle of the blocks at the label and the twist `1` is the word handle at the typed datum
(`tdBH_word`). Where the word handle represents the typed images of the word nodes (`TypedHandleRepOn`), it represents
the row at the lifts of a word node at the label and the twist `1` on an input whose selected word has the typed
letters of its untyped letters from the left lift of the input word: the row at the lifts of an untwisted node is the
row of its typed image on the selected words at the left lifts (`fullRowOfL_typedImage`), the input denotes the
selected word of its untyped selected word at the left lift (`selWord_untypeSel`), and the output at the lifts is the
output of the typed image (`tdBH_word_rep`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-- The full row of a node on equal selected words. -/
theorem fullRowOf_congr_sels {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
    {M : MoritaLines R laws} (W : WordLines M) (hsize : ∀ b, 0 < M.size b) {u v : List (Fin R.letters)}
    (e : SymPlGH.Evaluation.Odd.Record.Expr R.signature u v)
    (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels R.Perms R.readerCount e) (h : R.Perms) {su su' sv sv' : SelWord R}
    (hsu : su = su') (hsv : sv = sv') (eu : su.letters = u) (ev : sv.letters = v) (c : Fin M.blocks) :
    W.fullRowOf hsize e ℓ h su sv eu ev c = W.fullRowOf hsize e ℓ h su' sv' (hsu ▸ eu) (hsv ▸ ev) c := by
  subst hsu hsv
  rfl

section Word

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} {R₀ : RecordDatum L} {H : Type}
  [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (readers : Fin R₀.letters → ℕ)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a) (un : Fin RT.letters → Fin R₀.letters)
  (hun : ∀ x, RT.readerCount x = readers (un x)) (act : H → RT.Perms → RT.Perms)
  (P : DecoProgram) (D : DecoReading RT) (hunlo : ∀ l a, un (T.lo l a) = a)
  (hS : T.ActsOnSorts readers hreaders act)
  (hcons : ∀ (a : ℕ) (m : RT.Perms) (b : Bool), SelWord.letters (DecoSel.den P D (.ref a m b)) =
    T.word ((SelWord.letters (DecoSel.den P D (.ref a m b))).map un) (refLift T un P D a b))
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  (I : T.CouponImage mat) (lo₀ : Letter → Fin R₀.letters) (hd₀ : ∀ a, lo₀ (dualLetter a) = R₀.dual (lo₀ a))
  (table₀ : ℕ → (u v : Word) → Option (OExpr R₀.signature (u.map lo₀) (v.map lo₀))) (ws : WordProgram)
  (lo' : Letter → Fin RT.letters) (hd' : ∀ a, lo' (dualLetter a) = RT.dual (lo' a))
  (hF' : ∀ a, Forced RT laws (letterCapOf lo' hd' a)) (Tb : EvenTables M hsize Λ val)
  (couponOut : Fin RT.signature.coupons → RT.Perms → SelWord RT → SelWord RT)
  (carries : Fin RT.signature.coupons → Bool)
  (leaf : ∀ {u v : List (Fin RT.letters)} (e : SymPlGH.Evaluation.Odd.Record.Expr RT.signature u v),
    SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms RT.readerCount e → RT.Perms → SelWord RT → Fin M.blocks →
      Tb.Entry)
  (letterH : Letter → RT.Perms → (decoAlg P D).Sel → Fin M.blocks → Tb.Entry)
  (cl : ℕ → Fin RT.letters) (tr : Letter → ℕ → ℕ) (trLabel : ℕ) {d : ℕ} (hr : ∀ a, RT.readerCount a ≤ d)
  (Pt : ProbeTables M hsize Λ val) (Rd : ReadTables Pt Tb) (gateE : Letter → ℕ → RT.Perms → Pt.LEntry)
  (idE : (Σ a : Fin RT.letters, Fin (RT.readerCount a)) → RT.Perms → Fin M.blocks → Pt.Entry)
  (Or Ir : ℕ → DecoSel RT RT.Perms) (W : WordLines M) (A : H → Matrix RT.Reg RT.Reg L.K) (code : RT.Perms ↪ Fin d)
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel readers → TSel readers)

local notation "AL" => liftSelTyped T readers hreaders un hun act P D hunlo hS hcons

/-- **The handle of a word node at the lifts represents its row at the label and the twist `1`** (Lemma 14.24):
where the word handle at the typed datum represents the typed images of the word nodes (`TypedHandleRepOn`), at a word
node whose expansion is its expansion over the datum, untwisted, with consistent labels at the lifts and a typed image
of line letters, the turn slots of its typed labels read from the oracle value, an input satisfying the condition of
the handle whose selected word has the typed letters of its untyped letters from the left lift of the input word, and
the output at the lifts the output of the typed image. -/
theorem tdBH_word_rep {Q : CExpr R₀.signature → H → ℕ → Prop}
    {C : CExpr R₀.signature → H → ℕ → RT.Perms → (decoAlg P D).Sel → Prop}
    (hHO : TypedHandleRepOn laws T I lo₀ hd₀ table₀ ws P D Tb couponOut hr code W Or Q C
      (memoHOS laws T I lo₀ table₀ ws lo' hd' hF' P D Tb couponOut carries leaf letterH cl tr trLabel hr Pt Rd gateE
        idE Or Ir))
    (hA : TwistLaws RT A act) (hact : ∀ g, act 1 g = g)
    (rdH : CExpr R₀.signature → List (Fin d) → ℕ → H → (AL).Sel → Fin M.blocks → Tb.Entry)
    (X : CompressedExpansion R₀.signature) {c : CExpr R₀.signature} (hw : IsWordNode c)
    {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ} (hE : CExpr.expandVars X ws c = some (E, ps))
    (hX : CExpr.expandVars X ws c = CExpr.expandVars (datumExpansion lo₀ hd₀ table₀) ws c) (ρ : H)
    (hU : SymPlGH.Evaluation.Odd.Record.Expr.Untwisted T.σ E.2.2)
    (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms readers E.2.2)
    (hc : RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ E.2.2 ℓ)
    (hline : LineExpr M (LiftedLetters.typedImage I ρ E.2.2 hU)) (y : List (Fin d)) (off : ℕ) (hQ : Q c ρ off)
    (hturn : Agrees code hr (LiftedLetters.typedImage I ρ E.2.2 hU)
      (LiftedLetters.typedLabel I readers hreaders ρ E.2.2 hU ℓ)
      (turnCoords (datumExpansion lo₀ hd₀ table₀) (letterCupOf lo₀ hd₀) ws c)
      (selTurns hr (DecoSel.den P D (Or off))))
    (τ : (AL).Sel) (hC : C c ρ off 1 τ.1)
    (hLU : SelWord.letters (DecoSel.den P D τ.1) =
      T.word ((SelWord.letters (DecoSel.den P D τ.1)).map un) (leftLift T.σ E.1 ρ))
    (eu : ((AL).den τ).map Sigma.fst = E.1)
    (ev : (T.outSelL readers hreaders couponOutL ρ E.2.2 ℓ ((AL).den τ)).map Sigma.fst = E.2.1)
    (hgh : T.selWord readers hreaders (T.outSelL readers hreaders couponOutL ρ E.2.2 ℓ ((AL).den τ))
        (leftLift T.σ E.2.1 ρ) =
      outSel couponOut (LiftedLetters.typedImage I ρ E.2.2 hU)
        (LiftedLetters.typedLabel I readers hreaders ρ E.2.2 hU ℓ)
        (T.selWord readers hreaders ((AL).den τ) (leftLift T.σ E.1 ρ)))
    (col : Fin M.blocks) :
    Tb.Represents (tdBH T readers hreaders un hun act P D hunlo hS hcons I lo₀ table₀ ws lo' hd' hF' Tb couponOut
        carries leaf letterH cl tr trLabel hr Pt Rd gateE idE Or Ir rdH c y off ρ τ col)
      (W.fullRowOfL T readers hreaders mat A hsize ρ E.2.2 ℓ 1 1 ((AL).den τ) _ eu ev col) := by
  rw [tdBH_word T readers hreaders un hun act P D hunlo hS hcons I lo₀ table₀ ws lo' hd' hF' Tb couponOut carries
      leaf letterH cl tr trLabel hr Pt Rd gateE idE Or Ir rdH hw y off ρ τ col,
    W.fullRowOfL_typedImage T readers hreaders hsize hA I ρ E.2.2 hU ℓ 1 _ _ eu ev col]
  have hsu : T.selWord readers hreaders ((AL).den τ) (leftLift T.σ E.1 ρ) = DecoSel.den P D τ.1 :=
    selWord_untypeSel T readers hreaders un hun hunlo _ _ _ hLU
  have hsv : T.selWord readers hreaders (T.outSelL readers hreaders couponOutL ρ E.2.2 ℓ ((AL).den τ))
        (leftLift T.σ E.2.1 ρ) =
      outSel couponOut (LiftedLetters.typedImage I ρ E.2.2 hU)
        (LiftedLetters.typedLabel I readers hreaders ρ E.2.2 hU ℓ) (SelWord.move 1 (DecoSel.den P D τ.1)) := by
    rw [hgh, hsu, SelWord.move_one]
  rw [fullRowOf_congr_sels W hsize _ _ 1 hsu hsv]
  exact hHO c hw (hX ▸ hE) ρ hU _
    ((LiftedLetters.liftConsistentNode_iff_typed I laws readers hreaders A hA.one act hact ρ E.2.2 hU ℓ).mp hc) hline
    off hQ hturn 1 τ.1 _ rfl hC _ _ _ col rfl

end Word

end SymPlGH.Record.Direct
