module

public import SymPlGH.Even.Direct.TD.TDStripOutputs
public import SymPlGH.Even.Direct.TD.TDWalkLifts
public import SymPlGH.Even.Direct.MapAddrFlow
public import SymPlGH.Even.Direct.Route.RouteHLeaf
public import SymPlGH.Even.Direct.Route.RouteReadRep
public import SymPlGH.Even.Direct.Typed.TypedImageSel
public import SymPlGH.Even.Direct.Route.RouteTypedImage
public import SymPlGH.Evaluation.Odd.Record.Even.EvenIslandLifted

/-!
# The outputs of the leaves of the walk at the lifts at the typed datum

Lemma 14.37, read in the labelled frame of Section 13: the output selected word of every leaf read by the handle
of the walk at the typed datum is the output selection at the lifts of the expansion of the leaf, at a consistent
labelling at the lift agreeing with the tuple and with the turns read from the oracle (`tdHoutL_den_outSelL`).

* An occurrence outputs the output selection of its coupon at the label of its variable, which is the label of the
  coupon in a labelling agreeing with the tuple; a reader and a layer of readers output the slots of their variables,
  which are the slots of the labels (`readsLabelsL_eq`).
* An identity passes its input, and a cap outputs the empty word.
* A read cup and a table entry other than a cap are read by the word handle at the typed datum, which outputs the
  output selection of the typed image of the expansion at the typed labels (`memoHoutS_spec`), on the typed term of the
  input. When the letters of that term are the typed word of the input word from its left lift, the typed term is the
  typed selected word of its untyped selected word, and untyped the output selection of the typed image is the output
  selection at the lifts (`untypeSel_outSel_typedImage_of_letters`). The typed labels are consistent and agree with the
  turns of the oracle where the labels do (`liftConsistentNode_iff_typed`, `agrees_typedLabel`); over the expansion
  with unread rail caps the word nodes other than the caps have their expansions and turn coordinates over the datum
  (`expandVars_datumExpansionAt_of_ne_cap`).

The handle with the strips on their oracle values (`tdHoutLS`) has the same outputs where every strip value keeps the
output of the typed image of its entry (`tdHoutLS_den_outSelL`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## Word nodes over the expansion with unread rail caps -/

section Expansion

variable {L : ExactFieldPresentation} {R : RecordDatum L} (lo : Letter → Fin R.letters)
  (hdual : ∀ a, lo (dualLetter a) = R.dual (lo a)) (rail : Letter → Bool)
  (table : ℕ → (u v : Word) → Option (OExpr R.signature (u.map lo) (v.map lo))) (ws : WordProgram)

/-- **Over the expansion with unread rail caps a word node other than a cap has its expansion over the datum.** -/
theorem expandVars_datumExpansionAt_of_ne_cap {c : CExpr R.signature} (hw : IsWordNode c) (hc : ∀ q, c ≠ .cap q) :
    CExpr.expandVars (datumExpansionAt lo hdual rail table) ws c =
      CExpr.expandVars (datumExpansion lo hdual table) ws c := by
  cases c with
  | identity _ => rfl
  | cup _ => rfl
  | table _ _ _ => rfl
  | cap q => exact absurd rfl (hc q)
  | occ _ => exact hw.elim
  | read _ => exact hw.elim
  | select _ => exact hw.elim
  | comp _ _ => exact hw.elim
  | tensor _ _ => exact hw.elim

end Expansion

/-! ## The output selection of the typed image on a typed term -/

section TypedImage

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {n : ℕ} {H : Type} [Group H]
  (T : LiftedLetters RT n H) (readers : Fin n → ℕ) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a)
  (un : Fin RT.letters → Fin n) (hun : ∀ x, RT.readerCount x = readers (un x)) (hunlo : ∀ l a, un (T.lo l a) = a)
  {S : CouponSignature n} {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  (I : T.CouponImage mat) (couponOut : Fin RT.signature.coupons → RT.Perms → SelWord RT → SelWord RT)
  (couponOutL : H → Fin S.coupons → RT.Perms → TSel readers → TSel readers)

include hunlo in
/-- **Untyped, the output selection of the typed image on a selected word of the typed datum whose letters are the
typed word of the input word from its left lift is the output selection at the lifts of its untyped selected word**
(Section 13; `untypeSel_outSel_typedImage`, `selWord_untypeSel`). -/
theorem untypeSel_outSel_typedImage_of_letters
    (hco : ∀ ρ k g (tu : TSel readers), TSel.letters tu = S.input k →
      couponOut (I.coupon ρ k) g (T.selWord readers hreaders tu (leftLift T.σ (S.input k) ρ)) =
        T.selWord readers hreaders (couponOutL ρ k g tu) (leftLift T.σ (S.output k) ρ))
    (hcoL : ∀ ρ k g (tu : TSel readers), TSel.letters tu = S.input k →
      TSel.letters (couponOutL ρ k g tu) = S.output k)
    (ρ : H) {u v : List (Fin n)} (e : OExpr S u v) (h : Expr.Untwisted T.σ e) (ℓ : Expr.Labels RT.Perms readers e)
    (su : SelWord RT) (hsu : su.letters = T.word u (leftLift T.σ u ρ)) :
    untypeSel readers un hun (outSel couponOut (LiftedLetters.typedImage I ρ e h)
        (LiftedLetters.typedLabel I readers hreaders ρ e h ℓ) su) =
      T.outSelL readers hreaders couponOutL ρ e ℓ (untypeSel readers un hun su) := by
  have h1 := selWord_untypeSel T readers hreaders un hun hunlo su u (leftLift T.σ u ρ) hsu
  have h2 := untypeSel_outSel_typedImage T readers hreaders un hun I couponOut couponOutL hunlo hco hcoL ρ e h ℓ
    (untypeSel readers un hun su) (by rw [letters_untypeSel, hsu, map_un_word T un hunlo])
  rw [h1] at h2
  exact h2

end TypedImage

/-! ## The outputs of the leaves -/

section Outputs

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {laws : RT.Laws} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (readers : Fin R₀.letters → ℕ)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a)
  (un : Fin RT.letters → Fin R₀.letters) (hun : ∀ x, RT.readerCount x = readers (un x))
  (act : H → RT.Perms → RT.Perms) (PT : DecoProgram) (DT : DecoReading RT) (hunlo : ∀ l a, un (T.lo l a) = a)
  (hS : T.ActsOnSorts readers hreaders act)
  (hcons : ∀ (a : ℕ) (m : RT.Perms) (b : Bool), SelWord.letters (DecoSel.den PT DT (.ref a m b)) =
    T.word ((SelWord.letters (DecoSel.den PT DT (.ref a m b))).map un) (refLift T un PT DT a b))
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  (I : T.CouponImage mat) (lo₀ : Letter → Fin R₀.letters) (hd₀ : ∀ a, lo₀ (dualLetter a) = R₀.dual (lo₀ a))
  (rail : Letter → Bool) (table₀ : ℕ → (u v : Word) → Option (OExpr R₀.signature (u.map lo₀) (v.map lo₀)))
  (ws : WordProgram) (couponOut : Fin RT.signature.coupons → RT.Perms → SelWord RT → SelWord RT)
  (cl : ℕ → Fin RT.letters) (tr : Letter → ℕ → ℕ) (trLabel : ℕ) {d : ℕ} (hr : ∀ a, RT.readerCount a ≤ d)
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel readers → TSel readers) (code : RT.Perms ↪ Fin d)
  (A : H → Matrix RT.Reg RT.Reg L.K)

local notation "AL" => liftSelTyped T readers hreaders un hun act PT DT hunlo hS hcons

omit [Fintype H] in
/-- **At a word node other than a cap the word handle at the typed datum outputs the output selection of the typed
image of the expansion** (Lemma 14.37; `memoHoutS_spec` over the expansion with unread rail caps): at a consistent
labelling at the lift agreeing with the turns read from the oracle at the word coordinates, where the oracle value has
the typed letters and the shape of the node, on an input whose typed letters are the typed word of the input word from
its left lift. -/
theorem den_memoHoutS_typedImage {lo' : Letter → Fin RT.letters} (hd' : ∀ a, lo' (dualLetter a) = RT.dual (lo' a))
    {tl : Letter → H → Letter} (hlo : ∀ x l, lo' (tl x l) = T.lo l (lo₀ x))
    (hmate : ∀ x, T.σ (lo₀ (dualLetter x)) = (T.σ (lo₀ x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo₀ x) * l) = dualLetter (tl x l))
    (hcup : ∀ ρ a, I.coupon ρ (datumCup R₀ (lo₀ a)) = datumCup RT (lo' (tl a ρ)))
    (couponLetters : ∀ k g (su : SelWord RT), su.letters = RT.signature.input k →
      (couponOut k g su).letters = RT.signature.output k)
    (hA1 : A 1 = 1) (hact : ∀ g, act 1 g = g)
    (forcedT : ∀ l, l ≠ trLabel → ∀ (u v : Word) (e : OExpr R₀.signature (u.map lo₀) (v.map lo₀)),
      table₀ l u v = some e → ∀ (ρ : H) (hU : Expr.Untwisted T.σ e),
        ForcedR RT laws (LiftedLetters.typedImage I ρ e hU))
    {lo : ℕ → Letter → Fin RT.letters} {tp : Letter → ℕ → Fin RT.signature.coupons}
    {tin : ∀ x M, RT.signature.input (tp x M) = [lo M x, cl M]}
    {tout : ∀ x M, RT.signature.output (tp x M) = [cl (tr x M), lo M x]}
    {capG : ∀ (N : ℕ) (y : Letter), OExpr RT.signature [lo N y, lo (tr y N) (dualLetter y)] []}
    {Q : Letter → Prop} (natural : ∀ x, Q x → ∀ N, RT.NaturalCoupon laws (tp x N))
    (keeps : TransportKeepsS couponOut lo cl tp)
    (htrans : ∀ (s t : ℕ × Bool) (e : OExpr R₀.signature ((portWordAt ws s).map lo₀) ((portWordAt ws t).map lo₀)),
      table₀ trLabel (portWordAt ws s) (portWordAt ws t) = some e → ∀ (ρ : H) (hU : Expr.Untwisted T.σ e) (i : ℕ)
        (fb : Bool), pw (eraseDecorated PT) i (!fb) =
          typedWordAt T lo₀ tl (portWordAt ws s) (leftLift T.σ ((portWordAt ws s).map lo₀) ρ) →
        TransportNodeT lo' hd' PT lo cl tr tp tin tout capG Q i (!fb) ⟨_, _, LiftedLetters.typedImage I ρ e hU⟩)
    (hrL : ∀ a, readers a ≤ d) (Or Ir : ℕ → DecoSel RT RT.Perms) (wp : CExpr R₀.signature → List ℕ)
    (hwp : ∀ c, IsWordNode c → wp c = turnCoords (datumExpansionAt lo₀ hd₀ rail table₀) (letterCupOf lo₀ hd₀) ws c)
    {c : CExpr R₀.signature} (hw : IsWordNode c) (hnc : ∀ q, c ≠ .cap q) {E : Σ u v, OExpr R₀.signature u v}
    {ps : List ℕ} (hE : CExpr.expandVars (datumExpansionAt lo₀ hd₀ rail table₀) ws c = some (E, ps)) (ρ : H)
    (hU : Expr.Untwisted T.σ E.2.2) (ℓ : Expr.Labels RT.Perms readers E.2.2) (off : ℕ)
    (hc : RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ E.2.2 ℓ)
    (hyw : Agrees code hrL E.2.2 ℓ (wordCoords ws (datumExpansionAt lo₀ hd₀ rail table₀) wp c)
      (oracleTurns hr (decoAlg PT DT) Or c off))
    (hq : TurnLettersT T lo₀ tl ws lo' PT DT c ρ (Or off) ∧
      OracleShapeT T lo₀ tl ws PT trLabel (fun _ => false) Ir c ρ off (Or off))
    (σ : DecoSel RT RT.Perms) (hσ : SelWord.letters (DecoSel.den PT DT σ) = T.word E.1 (leftLift T.σ E.1 ρ)) :
    DecoSel.den PT DT (memoHoutS (R₀ := R₀) laws T I lo₀ table₀ ws PT DT couponOut cl tr trLabel hr Or Ir c ρ off
      σ) = outSel couponOut (LiftedLetters.typedImage I ρ E.2.2 hU)
        (LiftedLetters.typedLabel I readers hreaders ρ E.2.2 hU ℓ) (DecoSel.den PT DT σ) := by
  have hX := expandVars_datumExpansionAt_of_ne_cap lo₀ hd₀ rail table₀ ws hw hnc
  have hE' : CExpr.expandVars (datumExpansion lo₀ hd₀ table₀) ws c = some (E, ps) := hX ▸ hE
  have hcT := (LiftedLetters.liftConsistentNode_iff_typed I laws readers hreaders A hA1 act hact ρ E.2.2 hU ℓ).mp hc
  have hturn : turnCoords (datumExpansionAt lo₀ hd₀ rail table₀) (letterCupOf lo₀ hd₀) ws c =
      turnCoords (datumExpansion lo₀ hd₀ table₀) (letterCupOf lo₀ hd₀) ws c :=
    turnCoords_datumExpansionAt (lo' := lo₀) (hdual := hd₀) (table := table₀) (ws := ws) rail hw hX
  have hyw' : Agrees code hrL E.2.2 ℓ (turnCoords (datumExpansion lo₀ hd₀ table₀) (letterCupOf lo₀ hd₀) ws c)
      (selTurns hr (DecoSel.den PT DT (Or off))) := by
    rw [wordCoords_of_word ws _ wp hw, hwp c hw, hturn, oracleTurns_of_word hr (decoAlg PT DT) Or hw off] at hyw
    exact hyw
  have hagT := (agrees_typedLabel I code readers hreaders hrL hr ρ E.2.2 hU ℓ _ _).mpr hyw'
  exact memoHoutS_spec (TL := T) (I := I) (lo₀ := lo₀) (hd₀ := hd₀) (tl := tl) (table₀ := table₀) (ws := ws)
    (laws := laws) (P' := PT) (D' := DT) (couponOut := couponOut) (lo := lo) (cl := cl) (tr := tr) (tp := tp)
    (tin := tin) (tout := tout) (trLabel := trLabel) (capG := capG) hd' code hr hlo hmate hdual hcup couponLetters
    (fun _ => false) (fun l hl _ => forcedT l hl) natural keeps htrans Or Ir c hw hE' ρ hU _ hcT off hq hagT σ _ rfl
    hσ

/-- **The outputs of the leaves of the walk at the typed datum are the output selections at the lifts** (Section 13
and Lemma 14.37): at a leaf over the expansion with unread rail caps, a consistent labelling at the lift agreeing with
the tuple at the variables and with the turns read from the oracle at the word coordinates, where the oracle value of
a word node other than a cap has the typed letters and the shape of its node (`TurnLettersT`, `OracleShapeT`), and an
input whose typed letters are the typed word of the input word from its left lift, the output handle `tdHoutL` outputs
the output selection at the lifts of the expansion. The word handle reads
the transports under the naturality `natural` of the letter transports at the travelling letters, the transport
keeping the selected parts (`keeps`) and the transport nodes `htrans`, the other table entries through their typed
images, forced up to read layers (`forcedT`) and untwisted (`htabU`); the coupon outputs at the lifts are those of the
typed coupons (`hco`). -/
theorem tdHoutL_den_outSelL {lo' : Letter → Fin RT.letters} (hd' : ∀ a, lo' (dualLetter a) = RT.dual (lo' a))
    {tl : Letter → H → Letter} (hlo : ∀ x l, lo' (tl x l) = T.lo l (lo₀ x))
    (hmate : ∀ x, T.σ (lo₀ (dualLetter x)) = (T.σ (lo₀ x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo₀ x) * l) = dualLetter (tl x l))
    (hcup : ∀ ρ a, I.coupon ρ (datumCup R₀ (lo₀ a)) = datumCup RT (lo' (tl a ρ)))
    (couponLetters : ∀ k g (su : SelWord RT), su.letters = RT.signature.input k →
      (couponOut k g su).letters = RT.signature.output k)
    (hco : ∀ ρ k g (tu : TSel readers), TSel.letters tu = R₀.signature.input k →
      couponOut (I.coupon ρ k) g (T.selWord readers hreaders tu (leftLift T.σ (R₀.signature.input k) ρ)) =
        T.selWord readers hreaders (couponOutL ρ k g tu) (leftLift T.σ (R₀.signature.output k) ρ))
    (hcoL : ∀ ρ k g (tu : TSel readers), TSel.letters tu = R₀.signature.input k →
      TSel.letters (couponOutL ρ k g tu) = R₀.signature.output k)
    (hA1 : A 1 = 1) (hact : ∀ g, act 1 g = g)
    (htabU : ∀ l u v e, table₀ l u v = some e → Expr.Untwisted T.σ e)
    (forcedT : ∀ l, l ≠ trLabel → ∀ (u v : Word) (e : OExpr R₀.signature (u.map lo₀) (v.map lo₀)),
      table₀ l u v = some e → ∀ (ρ : H) (hU : Expr.Untwisted T.σ e),
        ForcedR RT laws (LiftedLetters.typedImage I ρ e hU))
    {lo : ℕ → Letter → Fin RT.letters} {tp : Letter → ℕ → Fin RT.signature.coupons}
    {tin : ∀ x M, RT.signature.input (tp x M) = [lo M x, cl M]}
    {tout : ∀ x M, RT.signature.output (tp x M) = [cl (tr x M), lo M x]}
    {capG : ∀ (N : ℕ) (y : Letter), OExpr RT.signature [lo N y, lo (tr y N) (dualLetter y)] []}
    {Q : Letter → Prop} (natural : ∀ x, Q x → ∀ N, RT.NaturalCoupon laws (tp x N))
    (keeps : TransportKeepsS couponOut lo cl tp)
    (htrans : ∀ (s t : ℕ × Bool) (e : OExpr R₀.signature ((portWordAt ws s).map lo₀) ((portWordAt ws t).map lo₀)),
      table₀ trLabel (portWordAt ws s) (portWordAt ws t) = some e → ∀ (ρ : H) (hU : Expr.Untwisted T.σ e) (i : ℕ)
        (fb : Bool), pw (eraseDecorated PT) i (!fb) =
          typedWordAt T lo₀ tl (portWordAt ws s) (leftLift T.σ ((portWordAt ws s).map lo₀) ρ) →
        TransportNodeT lo' hd' PT lo cl tr tp tin tout capG Q i (!fb) ⟨_, _, LiftedLetters.typedImage I ρ e hU⟩)
    (hrL : ∀ a, readers a ≤ d) (Or Ir : ℕ → DecoSel RT RT.Perms) (wp : CExpr R₀.signature → List ℕ)
    (hwp : ∀ c, IsWordNode c → wp c = turnCoords (datumExpansionAt lo₀ hd₀ rail table₀) (letterCupOf lo₀ hd₀) ws c) :
    ∀ g : CExpr R₀.signature, IsLeafC g → ∀ {E : Σ u v, OExpr R₀.signature u v} {ps' : List ℕ},
      CExpr.expandVars (datumExpansionAt lo₀ hd₀ rail table₀) ws g = some (E, ps') →
      ∀ (ρ : H) (ℓ : Expr.Labels RT.Perms readers E.2.2) (y : List (Fin d)) (off : ℕ),
      RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ E.2.2 ℓ →
      Agrees code hrL E.2.2 ℓ ps' y →
      Agrees code hrL E.2.2 ℓ (wordCoords ws (datumExpansionAt lo₀ hd₀ rail table₀) wp g)
        (oracleTurns hr (decoAlg PT DT) Or g off) →
      (IsWordNode g → (∀ q, g ≠ .cap q) → TurnLettersT T lo₀ tl ws lo' PT DT g ρ (Or off) ∧
        OracleShapeT T lo₀ tl ws PT trLabel (fun _ => false) Ir g ρ off (Or off)) →
      ∀ σ : (AL).Sel, SelWord.letters (DecoSel.den PT DT σ.1) = T.word E.1 (leftLift T.σ E.1 ρ) →
        (AL).den (tdHoutL (laws := laws) T readers hreaders un hun act PT DT hunlo hS hcons I lo₀ table₀ ws couponOut
          cl tr trLabel hr couponOutL code Or Ir g y off ρ σ) =
          T.outSelL readers hreaders couponOutL ρ E.2.2 ℓ ((AL).den σ) := by
  intro g hg E ps' hE ρ ℓ y off hc hy hyw hq σ hσ
  have hun' : TSel.letters ((AL).den σ) = E.1 := by
    show ((AL).den σ).map Sigma.fst = E.1
    rw [liftSelTyped_map_den, hσ, map_un_word T un hunlo]
  -- the word nodes other than the caps, through the word handle at the typed datum
  have hword : ∀ (c : CExpr R₀.signature), IsWordNode c → (∀ q, c ≠ .cap q) →
      CExpr.expandVars (datumExpansionAt lo₀ hd₀ rail table₀) ws c = some (E, ps') →
      Expr.Untwisted T.σ E.2.2 →
      Agrees code hrL E.2.2 ℓ (wordCoords ws (datumExpansionAt lo₀ hd₀ rail table₀) wp c)
        (oracleTurns hr (decoAlg PT DT) Or c off) →
      (TurnLettersT T lo₀ tl ws lo' PT DT c ρ (Or off) ∧
        OracleShapeT T lo₀ tl ws PT trLabel (fun _ => false) Ir c ρ off (Or off)) →
      (AL).den (tdHoutL (laws := laws) T readers hreaders un hun act PT DT hunlo hS hcons I lo₀ table₀ ws couponOut
          cl tr trLabel hr couponOutL code Or Ir c y off ρ σ) =
        T.outSelL readers hreaders couponOutL ρ E.2.2 ℓ ((AL).den σ) := by
    intro c hw hnc hEc hU hywc hqc
    rw [den_tdHoutL_word T readers hreaders un hun act PT DT hunlo hS hcons I lo₀ table₀ ws couponOut cl tr trLabel
      hr (laws := laws) couponOutL code Or Ir hw y off ρ σ,
      den_memoHoutS_typedImage (T := T) (readers := readers) (hreaders := hreaders) (act := act) (PT := PT) (DT := DT)
        (I := I) (lo₀ := lo₀) (hd₀ := hd₀) (rail := rail) (table₀ := table₀) (ws := ws) (couponOut := couponOut)
        (cl := cl) (tr := tr) (trLabel := trLabel) (hr := hr) (code := code) (A := A) hd' hlo hmate hdual hcup
        couponLetters hA1 hact forcedT natural keeps htrans hrL Or Ir wp hwp hw hnc hEc ρ hU ℓ off hc hywc hqc σ.1 hσ]
    exact untypeSel_outSel_typedImage_of_letters T readers hreaders un hun hunlo I couponOut couponOutL hco hcoL ρ
      E.2.2 hU ℓ _ hσ
  cases g with
  | comp f g => exact hg.elim
  | tensor f g => exact hg.elim
  | occ k =>
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at hE
      obtain ⟨rfl, rfl⟩ := hE
      rw [den_tdHoutL_occ T readers hreaders un hun act PT DT hunlo hS hcons I lo₀ table₀ ws couponOut cl tr trLabel hr
        (laws := laws) couponOutL code Or Ir k y off ρ σ]
      unfold Agrees at hy
      rcases hy with _ | ⟨hp, hrest⟩
      rcases hrest
      simp only [Expr.encode, List.getElem?_cons_zero, Option.some.injEq] at hp
      subst hp
      simp only [List.head?_cons, Option.bind_some, Expr.decodePerm_code, Option.getD_some]
      rfl
  | read a =>
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at hE
      obtain ⟨rfl, rfl⟩ := hE
      rw [den_tdHoutL_read T readers hreaders un hun act PT DT hunlo hS hcons I lo₀ table₀ ws couponOut cl tr trLabel
        hr (laws := laws) couponOutL code Or Ir a y off ρ σ]
      unfold Agrees at hy
      rcases hy with _ | ⟨hp, hrest⟩
      rcases hrest
      simp only [Expr.encode, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hp
      subst hp
      have hlt : (Expr.readerLetter hrL ℓ.2).val < readers a := ℓ.2.isLt
      simp only [List.head?_cons, hlt, ↓reduceDIte]
      rfl
  | select ls =>
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at hE
      obtain ⟨rfl, rfl⟩ := hE
      exact den_tdHoutL_select T readers hreaders un hun act PT DT hunlo hS hcons I lo₀ table₀ ws couponOut cl tr
        trLabel hr (laws := laws) couponOutL code Or Ir ls y off ρ σ ℓ (readsLabelsL_eq code hrL hact ρ ls ℓ y hc hy)
  | identity w =>
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at hE
      obtain ⟨rfl, rfl⟩ := hE
      rw [den_tdHoutL_word T readers hreaders un hun act PT DT hunlo hS hcons I lo₀ table₀ ws couponOut cl tr trLabel
        hr (laws := laws) couponOutL code Or Ir (c := .identity w) trivial y off ρ σ]
      rfl
  | cap w =>
      have hE₂ : E.2.1 = [] := by
        simp only [CExpr.expandVars, Option.map_eq_some_iff] at hE
        obtain ⟨e, -, hEe⟩ := hE
        simp only [Prod.mk.injEq] at hEe
        obtain ⟨rfl, -⟩ := hEe
        rfl
      rw [den_tdHoutL_word T readers hreaders un hun act PT DT hunlo hS hcons I lo₀ table₀ ws couponOut cl tr trLabel
        hr (laws := laws) couponOutL code Or Ir (c := .cap w) trivial y off ρ σ]
      have hlet := T.letters_outSelL (hreaders := hreaders) hcoL ρ E.2.2 ℓ ((AL).den σ) hun'
      rw [List.map_eq_nil_iff.mp (hlet.trans hE₂)]
      rfl
  | cup q =>
      have hEq := hE
      simp only [CExpr.expandVars, datumExpansionAt, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hEq
      obtain ⟨hEq', -⟩ := hEq
      have hU : Expr.Untwisted T.σ E.2.2 := by
        rw [← hEq']
        exact untwisted_readCup T.σ lo₀ hd₀ hmate _
      exact hword (.cup q) trivial (fun _ h => nomatch h) hE hU hyw (hq trivial fun _ h => nomatch h)
  | table l a b =>
      have hU : Expr.Untwisted T.σ E.2.2 := by
        have hE₁ := hE
        simp only [CExpr.expandVars, datumExpansionAt, Option.map_eq_some_iff, Prod.mk.injEq] at hE₁
        obtain ⟨e', he', hEe, -⟩ := hE₁
        subst hEe
        exact htabU l _ _ e' he'
      exact hword (.table l a b) trivial (fun _ h => nomatch h) hE hU hyw (hq trivial fun _ h => nomatch h)

end Outputs

end SymPlGH.Record.Direct
