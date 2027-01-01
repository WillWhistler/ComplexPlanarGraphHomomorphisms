module

public import SymPlGH.Even.Direct.Route.RouteHLRep
public import SymPlGH.Even.Direct.TD.TDWalkLeaves

/-!
# The handle of the blocks with a move of the typed terms represents the rows of the leaves of the evaluator

Lemma 14.37, at the lifts of the letters (Lemma 14.24): the leaf hypothesis of the evaluator at the lifts (`hleaf` of
`entry_value_at`) at the handle of the
blocks of the walk when the typed terms are moved by any move `mv` denoting the move of the selected words
(`LiftSelAlg.withMove`), as the walk at the relifting algebra moves them (the move followed by the retyping).

The handle of a block other than an occurrence is the composite step of the identity column of its input with its
handle at the label and the twist `1` on the input moved by `mv` (`blockHLS`); that handle reads an island core by its
hook, a word node by the word handle at the typed datum and a block read by the readers by their handle
(`tdH11A`). The representations of these kinds on the moved input give the representation of the row
(`routeH11M_rep`, `routeHLM_rep`), as `routeH11_rep`, `routeHL_rep` do at the move of the typed terms.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section HL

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
  (I : T.CouponImage mat) (lo₀ : Letter → Fin R₀.letters)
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
  (inProgram outP : CExpr R₀.signature → H) (isIslandC : CExpr R₀.signature → Bool)
  (IH : CExpr R₀.signature → List (Fin d) → ℕ → H →
    (liftSelTyped T readers hreaders un hun act P D hunlo hS hcons).Sel →
    (liftSelTyped T readers hreaders un hun act P D hunlo hS hcons).Sel → Fin M.blocks → Tb.Entry)
  (rdH : CExpr R₀.signature → List (Fin d) → ℕ → H →
    (liftSelTyped T readers hreaders un hun act P D hunlo hS hcons).Sel → Fin M.blocks → Tb.Entry)
  (HoutL : CExpr R₀.signature → List (Fin d) → ℕ → H →
    (liftSelTyped T readers hreaders un hun act P D hunlo hS hcons).Sel →
    (liftSelTyped T readers hreaders un hun act P D hunlo hS hcons).Sel)
  (mv : RT.Perms → H → (liftSelTyped T readers hreaders un hun act P D hunlo hS hcons).Sel →
    (liftSelTyped T readers hreaders un hun act P D hunlo hS hcons).Sel)
  (hmvd : ∀ g l σ, (liftSelTyped T readers hreaders un hun act P D hunlo hS hcons).den (mv g l σ) =
    T.moveSel readers hreaders g l ((liftSelTyped T readers hreaders un hun act P D hunlo hS hcons).den σ))

local notation "AL" => liftSelTyped T readers hreaders un hun act P D hunlo hS hcons

set_option quotPrecheck false in
/-- The typed terms with the move `mv`. -/
local notation "AM" => LiftSelAlg.withMove (AL) mv hmvd

set_option quotPrecheck false in
/-- The block handle of the word nodes and the readers at the typed datum. -/
local notation "BHT" => tdBH T readers hreaders un hun act P D hunlo hS hcons I lo₀ table₀ ws lo' hd' hF' Tb couponOut
  carries leaf letterH cl tr trLabel hr Pt Rd gateE idE Or Ir rdH

set_option quotPrecheck false in
/-- The handle at the label and the twist `1` with the move `mv`. -/
local notation "H11M" => tdH11A Tb R₀ d T readers hreaders act (AM) code inProgram outP ws isIslandC IH (BHT) HoutL

/-- **With the move `mv`, at the label and the twist `1` the handle of a leaf other than an occurrence represents its
row at the lifts** (Lemma 14.37; as `routeH11_rep`): an island core by its hook, a word node by the word
handle at the typed datum, a block read by the readers by the handle of the readers. -/
theorem routeH11M_rep (carriesC : Fin R₀.signature.coupons → Bool) {c : CExpr R₀.signature}
    (hl : IsEvalLeaf carriesC isIslandC c) (hc : ∀ k, c ≠ .occ k) (y : List (Fin d)) (off : ℕ) (ρ : H)
    (τ : (AL).Sel) {u v : List (Fin R₀.letters)} (e : SymPlGH.Evaluation.Odd.Record.Expr R₀.signature u v)
    (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms readers e) (tv : TSel readers)
    (eu : ((AL).den τ).map Sigma.fst = u) (ev : tv.map Sigma.fst = v) (col : Fin M.blocks)
    (hIsl : isIslandC c = true →
      Tb.Represents (IH c y off ρ τ (outOL code act inProgram outP ws (AM) HoutL c y off ρ τ) col)
        (W.fullRowOfL T readers hreaders mat A hsize ρ e ℓ 1 1 ((AL).den τ) tv eu ev col))
    (hWord : isIslandC c = false → IsWordNode c →
      Tb.Represents (memoHOS laws T I lo₀ table₀ ws lo' hd' hF' P D Tb couponOut carries leaf letterH cl tr trLabel hr
          Pt Rd gateE idE Or Ir c ρ off 1 τ.1 col)
        (W.fullRowOfL T readers hreaders mat A hsize ρ e ℓ 1 1 ((AL).den τ) tv eu ev col))
    (hRd : isIslandC c = false → IsReaderBlock carriesC isIslandC c →
      Tb.Represents (rdH c y off ρ τ col)
        (W.fullRowOfL T readers hreaders mat A hsize ρ e ℓ 1 1 ((AL).den τ) tv eu ev col)) :
    Tb.Represents (H11M c y off ρ τ col)
      (W.fullRowOfL T readers hreaders mat A hsize ρ e ℓ 1 1 ((AL).den τ) tv eu ev col) := by
  cases hi : isIslandC c with
  | true =>
      have e₁ : (H11M c y off ρ τ col) = IH c y off ρ τ (outOL code act inProgram outP ws (AM) HoutL c y off ρ τ) col :=
        ite_eq_left hi
      rw [e₁]
      exact hIsl hi
  | false =>
      have e₁ : (H11M c y off ρ τ col) = (BHT) c y off ρ τ col :=
        ite_eq_right (by rw [hi]; exact Bool.false_ne_true)
      rw [e₁]
      by_cases hw : IsWordNode c
      · rw [tdBH_word T readers hreaders un hun act P D hunlo hS hcons I lo₀ table₀ ws lo' hd' hF' Tb couponOut carries
          leaf letterH cl tr trLabel hr Pt Rd gateE idE Or Ir rdH hw]
        exact hWord hi hw
      · rw [tdBH_of_not_word T readers hreaders un hun act P D hunlo hS hcons I lo₀ table₀ ws lo' hd' hF' Tb couponOut
          carries leaf letterH cl tr trLabel hr Pt Rd gateE idE Or Ir rdH hw]
        refine hRd hi ?_
        cases c with
        | comp f g =>
            have h' : (isIslandC (.comp f g) || occReadNode carriesC f g) = true := hl
            rw [hi, Bool.false_or] at h'
            exact ⟨hi, h'⟩
        | tensor _ _ => exact hl.elim
        | _ => exact isReaderBlock_of_isLeafC carriesC isIslandC trivial hc hw

variable (letE : H → RT.Perms → H → (Σ a : Fin R₀.letters, Fin (readers a)) → Fin M.blocks → Tb.Entry)
  (emptyE : H → RT.Perms → H → Fin M.blocks → Tb.Entry)
  (occH : CExpr R₀.signature → List (Fin d) → ℕ → H → RT.Perms → H → (liftSelTyped T readers hreaders un hun act P D
    hunlo hS hcons).Sel → Fin M.blocks → Tb.Entry)

set_option quotPrecheck false in
/-- The handle of the blocks with the move `mv`. -/
local notation "HLM" => blockHLS (AM) Tb inProgram occH (tdIdCol T readers hreaders un hun act P D hunlo hS hcons Tb letE
  emptyE) (H11M)

/-- **With the move `mv` the handle of the blocks represents the row at the lifts of a leaf of the evaluator** (the
hypothesis `hleaf` of `entry_value_at` at the walk with the move `mv`; Lemma 14.37; as
`routeHL_rep`): an occurrence by the handle of the occurrences, any other leaf by the identity column of its input and
its handle at the label and the twist `1` on the input moved by `mv` (`routeH11M_rep`, `blockHLS_rep`). -/
theorem routeHLM_rep (X : CompressedExpansion R₀.signature) (carriesC : Fin R₀.signature.coupons → Bool)
    (hA : TwistLaws RT A act) (hT : TwistsLetters A T laws) (hR : TwistsReaders A T readers hreaders)
    (hlet : ∀ (l : H) (g : RT.Perms) (s : H) (x : Σ a : Fin R₀.letters, Fin (readers a)) (c : Fin M.blocks),
      (∀ l' : H, M.isLine (T.lo l' x.1)) →
      Tb.Represents (letE l g s x c) (W.idRowL T readers hreaders R₀.signature mat A hsize l g s [x] c))
    (hemp : ∀ (l : H) (g : RT.Perms) (s : H) (c : Fin M.blocks),
      Tb.Represents (emptyE l g s c) (W.idRowL T readers hreaders R₀.signature mat A hsize l g s [] c))
    (hinI : ∀ (l : H) (g : RT.Perms) (s : H) (tu : TSel readers) (c : Fin M.blocks),
      (∀ (l' : H), ∀ a ∈ tu.letters, M.isLine (T.lo l' a)) →
      InLines Tb.rep (W.idRowL T readers hreaders R₀.signature mat A hsize l g s tu c))
    (hinP : ∀ (c : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → inProgram c = wordPerm T.σ E.1)
    {c : CExpr R₀.signature} (hl : IsEvalLeaf carriesC isIslandC c) {E : Σ u v, OExpr R₀.signature u v}
    {ps : List ℕ} (hE : CExpr.expandVars X ws c = some (E, ps)) (ρ : H)
    (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms readers E.2.2)
    (hcon : RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ E.2.2 ℓ)
    (hs : T.KeepsSelL readers hreaders couponOutL laws mat A act E.2.2) (y : List (Fin d)) (off : ℕ)
    (h : RT.Perms) (s : H) (σ : (AL).Sel) (eu : ((AL).den σ).map Sigma.fst = E.1)
    (hlu : ∀ (l : H), ∀ a ∈ E.1, M.isLine (T.lo l a)) (hlv : ∀ (l : H), ∀ a ∈ E.2.1, M.isLine (T.lo l a))
    (tv : TSel readers) (ev : tv.map Sigma.fst = E.2.1) (col : Fin M.blocks)
    (htv : tv = T.outSelL readers hreaders couponOutL ρ E.2.2 ℓ
      (T.moveSel readers hreaders h (leftLift T.σ E.1 ρ) ((AL).den σ)))
    (hin : InLines Tb.rep (W.fullRowOfL T readers hreaders mat A hsize ρ E.2.2 ℓ h s ((AL).den σ) tv eu ev col))
    (hOcc : ∀ k, c = .occ k →
      Tb.Represents (occH c y off ρ h s σ col)
        (W.fullRowOfL T readers hreaders mat A hsize ρ E.2.2 ℓ h s ((AL).den σ) tv eu ev col))
    (hIsl : ∀ (em : ((AL).den (mv h (permLift (inProgram c) ρ) σ)).map Sigma.fst = E.1)
      (ev' : (T.outSelL readers hreaders couponOutL ρ E.2.2 ℓ
        ((AL).den (mv h (permLift (inProgram c) ρ) σ))).map Sigma.fst = E.2.1) (c' : Fin M.blocks),
      isIslandC c = true →
      Tb.Represents (IH c y off ρ (mv h (permLift (inProgram c) ρ) σ)
          (outOL code act inProgram outP ws (AM) HoutL c y off ρ (mv h (permLift (inProgram c) ρ) σ)) c')
        (W.fullRowOfL T readers hreaders mat A hsize ρ E.2.2 ℓ 1 1 ((AL).den (mv h (permLift (inProgram c) ρ) σ))
          _ em ev' c'))
    (hWord : ∀ (em : ((AL).den (mv h (permLift (inProgram c) ρ) σ)).map Sigma.fst = E.1)
      (ev' : (T.outSelL readers hreaders couponOutL ρ E.2.2 ℓ
        ((AL).den (mv h (permLift (inProgram c) ρ) σ))).map Sigma.fst = E.2.1) (c' : Fin M.blocks),
      isIslandC c = false → IsWordNode c →
      Tb.Represents (memoHOS laws T I lo₀ table₀ ws lo' hd' hF' P D Tb couponOut carries leaf letterH cl tr trLabel hr
          Pt Rd gateE idE Or Ir c ρ off 1 (mv h (permLift (inProgram c) ρ) σ).1 c')
        (W.fullRowOfL T readers hreaders mat A hsize ρ E.2.2 ℓ 1 1 ((AL).den (mv h (permLift (inProgram c) ρ) σ))
          _ em ev' c'))
    (hRd : ∀ (em : ((AL).den (mv h (permLift (inProgram c) ρ) σ)).map Sigma.fst = E.1)
      (ev' : (T.outSelL readers hreaders couponOutL ρ E.2.2 ℓ
        ((AL).den (mv h (permLift (inProgram c) ρ) σ))).map Sigma.fst = E.2.1) (c' : Fin M.blocks),
      isIslandC c = false → IsReaderBlock carriesC isIslandC c →
      Tb.Represents (rdH c y off ρ (mv h (permLift (inProgram c) ρ) σ) c')
        (W.fullRowOfL T readers hreaders mat A hsize ρ E.2.2 ℓ 1 1 ((AL).den (mv h (permLift (inProgram c) ρ) σ))
          _ em ev' c')) :
    Tb.Represents (HLM c y off ρ h s σ col)
      (W.fullRowOfL T readers hreaders mat A hsize ρ E.2.2 ℓ h s ((AL).den σ) tv eu ev col) := by
  by_cases ho : ∃ k, c = .occ k
  · obtain ⟨k, rfl⟩ := ho
    exact hOcc k rfl
  have hc : ∀ k, c ≠ .occ k := fun k hk => ho ⟨k, hk⟩
  subst htv
  have hmv : (AL).den (mv h (permLift (inProgram c) ρ) σ) =
      T.moveSel readers hreaders h (leftLift T.σ E.1 ρ) ((AL).den σ) := by
    rw [hmvd, hinP c hE, permLift_wordPerm]
  have em : (T.moveSel readers hreaders h (leftLift T.σ E.1 ρ) ((AL).den σ)).map Sigma.fst = E.1 :=
    (T.letters_moveSel readers hreaders h _ _).trans eu
  have key : ∀ (x : TSel readers), (AL).den (mv h (permLift (inProgram c) ρ) σ) = x →
      ∀ (ex : x.map Sigma.fst = E.1)
        (ev' : (T.outSelL readers hreaders couponOutL ρ E.2.2 ℓ x).map Sigma.fst = E.2.1) (c' : Fin M.blocks),
      Tb.Represents (H11M c y off ρ (mv h (permLift (inProgram c) ρ) σ) c')
        (W.fullRowOfL T readers hreaders mat A hsize ρ E.2.2 ℓ 1 1 x _ ex ev' c') := by
    intro x hx
    subst hx
    intro ex ev' c'
    exact routeH11M_rep T readers hreaders un hun act P D hunlo hS hcons I lo₀ table₀ ws lo' hd' hF' Tb couponOut
      carries leaf letterH cl tr trLabel hr Pt Rd gateE idE Or Ir W A code inProgram outP isIslandC IH rdH HoutL mv hmvd
      carriesC hl hc y off ρ _ E.2.2 ℓ _ ex ev' c' (hIsl ex ev' c') (hWord ex ev' c') (hRd ex ev' c')
  refine blockHLS_rep W T readers hreaders mat A Tb (AM) inProgram occH
    (tdIdCol T readers hreaders un hun act P D hunlo hS hcons Tb letE emptyE) (H11M) hA hT hR hc E.2.2 ρ ℓ hcon hs y
    off h s σ ((AL).den σ) eu em ev
    (T.lines_selWord readers hreaders (fun a ha l => hlu l a ha) _ _ em)
    (T.lines_selWord readers hreaders (fun a ha l => hlv l a ha) _ _ ev) col ?_ (fun c' => key _ hmv em ev c') hin
  exact idTermCol_rep W Tb T readers hreaders mat A un hun letE emptyE P D hA hT hR hS hlet hemp hinI σ.1 σ.2
    (fun l x hx => hlu l x (eu ▸ hx)) h s ρ col

end HL

end SymPlGH.Record.Direct
