module

public import SymPlGH.Even.Direct.RouteEntry.RouteEntryTupleOpen
public import SymPlGH.Even.Direct.Route.RouteLeafWalk
public import SymPlGH.Paper.Section14RecordPlusEntryWalkShape

/-!
# The laws of the walk of the entries on the expansion `D⁺` (Lemma 14.37)

The walk of the entries reads `D⁺` at the condition of the walk at the typed datum (`routeQt`): the node expands, it
carries a labelling consistent at its right lift agreeing with its part of the tuple and with the turns of the
oracle, and the oracle values of its word nodes have their typed letters and shapes. `D⁺` has no island cores and no
strips, and its table nodes are transports. The facts of the typed datum that the walk asks (the letters of the typed
cups, the outputs of the coupons at the lifts, the entries of the table forced and untwisted, the transports) are
collected in `PlusTransportFacts`. From them:

* the laws of the walk at the typed datum hold at the condition of the nodes outside the island cores, the condition of
  the walk with no strip coupon and every table node a transport (`plusTDWalkLaws`);
* at a leaf the handle at the lifts outputs the output selection at the lifts of the expansion (`plusHout`);
* at the root the condition holds at every node (`plusQT_nodesFit`) and the condition of the walk at the root follows
  (`plusTDWalkC_root`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Fit

variable {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] {d : ℕ} (outP : CExpr S → H)

/-- **A condition at every node, with transports at the table leaves, gives the condition of the nodes outside the
island cores**: no strip coupon (no strip labels) and every leaf read by the programs at the lifts. -/
theorem nodesFit_transport {Q : CExpr S → List (Fin d) → ℕ → H → Prop} (trLabel : ℕ) :
    ∀ (c : CExpr S) (y : List (Fin d)) (off : ℕ) (ρ : H), NodesFit outP Q c y off ρ →
      LeavesAll (TransportLeaf trLabel) c →
      NodesFit outP (fun s y off ρ => Q s y off ρ ∧ isStripT (fun _ => false) trLabel s = false ∧
        TDLeafOK trLabel s) c y off ρ
  | .comp f g, _, _, _, h, hl =>
      ⟨⟨h.1, isStripT_noStrip _ _, trivial⟩, nodesFit_transport trLabel f _ _ _ h.2.1 hl.1,
        nodesFit_transport trLabel g _ _ _ h.2.2 hl.2⟩
  | .tensor f g, _, _, _, h, hl =>
      ⟨⟨h.1, isStripT_noStrip _ _, trivial⟩, nodesFit_transport trLabel f _ _ _ h.2.1 hl.1,
        nodesFit_transport trLabel g _ _ _ h.2.2 hl.2⟩
  | .occ _, _, _, _, h, hl => ⟨h, isStripT_noStrip _ _, tdLeafOK_of_transportLeaf hl⟩
  | .read _, _, _, _, h, hl => ⟨h, isStripT_noStrip _ _, tdLeafOK_of_transportLeaf hl⟩
  | .select _, _, _, _, h, hl => ⟨h, isStripT_noStrip _ _, tdLeafOK_of_transportLeaf hl⟩
  | .table _ _ _, _, _, _, h, hl => ⟨h, isStripT_noStrip _ _, tdLeafOK_of_transportLeaf hl⟩
  | .identity _, _, _, _, h, hl => ⟨h, isStripT_noStrip _ _, tdLeafOK_of_transportLeaf hl⟩
  | .cup _, _, _, _, h, hl => ⟨h, isStripT_noStrip _ _, tdLeafOK_of_transportLeaf hl⟩
  | .cap _, _, _, _, h, hl => ⟨h, isStripT_noStrip _ _, tdLeafOK_of_transportLeaf hl⟩

end Fit

section Root

variable {L : ExactFieldPresentation} {RT R₀ : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (readers : Fin R₀.letters → ℕ)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a)
  (un : Fin RT.letters → Fin R₀.letters) (hun : ∀ x, RT.readerCount x = readers (un x)) (act : H → RT.Perms → RT.Perms)
  (PT : DecoProgram) (DT : DecoReading RT) (hunlo : ∀ l a, un (T.lo l a) = a)
  (hS : T.ActsOnSorts readers hreaders act)
  (hcons : ∀ (a : ℕ) (m : RT.Perms) (b : Bool), SelWord.letters (DecoSel.den PT DT (.ref a m b)) =
    T.word ((SelWord.letters (DecoSel.den PT DT (.ref a m b))).map un) (refLift T un PT DT a b))
  (lo : Letter → Fin R₀.letters) (P : DecoProgram)
  (hrtD : ∀ (l : H) (σ : DecoSel RT RT.Perms), EvenProg.NoDupRef σ →
    untypeSel readers un hun (DecoSel.den PT DT (retypeRef T readers hreaders un hun act PT DT lo P l σ)) =
      untypeSel readers un hun (DecoSel.den PT DT σ))
  {d : ℕ} (X : CompressedExpansion R₀.signature) (ws : WordProgram) (outP : CExpr R₀.signature → H)

/-- **The condition of the walk at the root without island cores**, every coupon carrying positions: the conditions
at every node and at every leaf of a closed expansion, on the empty term. -/
theorem plusTDWalkC_root {Qt Qb Qo : CExpr R₀.signature → List (Fin d) → ℕ → H → Prop} {s : CExpr R₀.signature}
    {y : List (Fin d)} {off : ℕ} {ρ : H} (h : RT.Perms) (t : H) (hN : NodesFit outP Qt s y off ρ)
    (hB : NodesFit outP Qb s y off ρ)
    (h0 : ∀ {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ}, CExpr.expandVars X ws s = some (E, ps) → E.1 = []) :
    TDWalkC T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD X ws outP (fun _ => true) (fun _ => false) Qt
      Qb Qo s y off ρ h t ((liftSelRelift T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD).lit []) :=
  tdWalkC_root T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD X ws outP (fun _ => true)
    (fun _ => false) h t (nodesFitB_noIsland outP s y off ρ hN) (blocksFit_noIsland outP s y off ρ hB) h0

end Root

section Walk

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
  (A : H → Matrix RT.Reg RT.Reg L.K) (lo' : Letter → Fin RT.letters) (tl : Letter → H → Letter)
  (hrL : ∀ a, readers a ≤ d) (wp : CExpr R₀.signature → List ℕ)

/-- **The facts of the typed datum asked by the walk of the entries**: the
typed letters of the lifts of the letters and of their duals, the cups of the lifts, the letters and the lifts of the
outputs of the coupons, the twist and the action at `1`, the entries of the table untwisted and forced away from the
transport label, and the transports: the transport coupons `tp` (from `lo M x, cl M` to `cl (tr x M), lo M x`) natural
and keeping the selected words, and every entry at the transport label a transport node at the typed datum. -/
structure PlusTransportFacts : Type 1 where
  hd' : ∀ a, lo' (dualLetter a) = RT.dual (lo' a)
  hlo : ∀ x l, lo' (tl x l) = T.lo l (lo₀ x)
  hmate : ∀ x, T.σ (lo₀ (dualLetter x)) = (T.σ (lo₀ x))⁻¹
  hdual : ∀ x l, tl (dualLetter x) (T.σ (lo₀ x) * l) = dualLetter (tl x l)
  hcup : ∀ ρ a, I.coupon ρ (datumCup R₀ (lo₀ a)) = datumCup RT (lo' (tl a ρ))
  couponLetters : ∀ k g (su : SelWord RT), su.letters = RT.signature.input k →
    (couponOut k g su).letters = RT.signature.output k
  hco : ∀ ρ k g (tu : TSel readers), TSel.letters tu = R₀.signature.input k →
    couponOut (I.coupon ρ k) g (T.selWord readers hreaders tu (leftLift T.σ (R₀.signature.input k) ρ)) =
      T.selWord readers hreaders (couponOutL ρ k g tu) (leftLift T.σ (R₀.signature.output k) ρ)
  hcoL : ∀ ρ k g (tu : TSel readers), TSel.letters tu = R₀.signature.input k →
    TSel.letters (couponOutL ρ k g tu) = R₀.signature.output k
  hA1 : A 1 = 1
  hact : ∀ g, act 1 g = g
  htabU : ∀ l u v e, table₀ l u v = some e → Expr.Untwisted T.σ e
  forcedT : ∀ l, l ≠ trLabel → ∀ (u v : Word) (e : OExpr R₀.signature (u.map lo₀) (v.map lo₀)),
    table₀ l u v = some e → ∀ (ρ : H) (hU : Expr.Untwisted T.σ e),
      ForcedR RT laws (LiftedLetters.typedImage I ρ e hU)
  lo : ℕ → Letter → Fin RT.letters
  tp : Letter → ℕ → Fin RT.signature.coupons
  tin : ∀ x M, RT.signature.input (tp x M) = [lo M x, cl M]
  tout : ∀ x M, RT.signature.output (tp x M) = [cl (tr x M), lo M x]
  capG : ∀ (N : ℕ) (y : Letter), OExpr RT.signature [lo N y, lo (tr y N) (dualLetter y)] []
  Q : Letter → Prop
  natural : ∀ x, Q x → ∀ N, RT.NaturalCoupon laws (tp x N)
  keeps : TransportKeepsS couponOut lo cl tp
  htrans : ∀ (s t : ℕ × Bool) (e : OExpr R₀.signature ((portWordAt ws s).map lo₀) ((portWordAt ws t).map lo₀)),
    table₀ trLabel (portWordAt ws s) (portWordAt ws t) = some e → ∀ (ρ : H) (hU : Expr.Untwisted T.σ e) (i : ℕ)
      (fb : Bool), pw (eraseDecorated PT) i (!fb) =
        typedWordAt T lo₀ tl (portWordAt ws s) (leftLift T.σ ((portWordAt ws s).map lo₀) ρ) →
      TransportNodeT lo' hd' PT lo cl tr tp tin tout capG Q i (!fb) ⟨_, _, LiftedLetters.typedImage I ρ e hU⟩

variable {T readers hreaders un hun act PT DT hunlo hS hcons I lo₀ hd₀ rail table₀ ws couponOut cl tr trLabel hr
  couponOutL code A lo' tl hrL wp}

/-- **The laws of the walk of the entries on `D⁺`**: with no strip
labels, at the condition of the walk with no strip coupon and every leaf read by the programs at the lifts outside the
island cores, and at the condition of the walk inside them (`routeQt_tdWalkLaws`). -/
theorem plusTDWalkLaws
    (F : PlusTransportFacts (laws := laws) (T := T) (readers := readers) (hreaders := hreaders) (act := act)
      (PT := PT) (I := I) (lo₀ := lo₀) (table₀ := table₀) (ws := ws) (couponOut := couponOut) (cl := cl) (tr := tr)
      (trLabel := trLabel) (couponOutL := couponOutL) (A := A) (lo' := lo') (tl := tl))
    (Or Ir : ℕ → DecoSel RT RT.Perms)
    (hwp : ∀ c, IsWordNode c → wp c = turnCoords (datumExpansionAt lo₀ hd₀ rail table₀) (letterCupOf lo₀ hd₀) ws c)
    (loW : Letter → Fin R₀.letters) (P : DecoProgram)
    (hrtD : ∀ (l : H) (σ : DecoSel RT RT.Perms), EvenProg.NoDupRef σ →
      untypeSel readers un hun (DecoSel.den PT DT (retypeRef T readers hreaders un hun act PT DT loW P l σ)) =
        untypeSel readers un hun (DecoSel.den PT DT σ))
    (hrtL : ∀ (l : H) (σ : DecoSel RT RT.Perms), EvenProg.NoDupRef σ →
      SelWord.letters (DecoSel.den PT DT (retypeRef T readers hreaders un hun act PT DT loW P l σ)) =
        T.word ((untypeSel readers un hun (DecoSel.den PT DT σ)).map Sigma.fst) l) :
    TDWalkLaws T readers hreaders un hun act PT DT hunlo hS hcons loW P hrtD (datumExpansionAt lo₀ hd₀ rail table₀) ws
      (EvenProg.inPC T (datumExpansionAt lo₀ hd₀ rail table₀) ws)
      (EvenProg.outPC T (datumExpansionAt lo₀ hd₀ rail table₀) ws)
      (fun s y off ρ σ => rtR T readers hreaders un hun act PT DT hunlo hS hcons loW P ρ
        (tdHoutLR laws T readers hreaders un hun act PT DT hunlo hS hcons I lo₀ table₀ ws couponOut cl tr trLabel hr
          couponOutL code loW P (fun _ => false) Or Ir s y off ρ σ))
      (fun s y off ρ => (routeQt T readers act PT DT lo₀ hd₀ rail table₀ ws trLabel hr code A lo' tl hrL wp (laws := laws) (mat := mat)
        Or Ir) s y off ρ ∧ isStripT (fun _ => false) trLabel s = false ∧ TDLeafOK trLabel s)
      (routeQt T readers act PT DT lo₀ hd₀ rail table₀ ws trLabel hr code A lo' tl hrL wp (laws := laws) (mat := mat)
        Or Ir) :=
  routeQt_tdWalkLaws T readers hreaders un hun act PT DT hunlo hS hcons I lo₀ hd₀ rail table₀ ws couponOut cl tr
    trLabel hr couponOutL code A lo' tl hrL wp F.hd' F.hlo F.hmate F.hdual F.hcup F.couponLetters F.hco F.hcoL F.hA1
    F.hact F.htabU F.forcedT F.natural F.keeps F.htrans Or Ir hwp loW P hrtD hrtL (fun _ => false)
    (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ _ _ _ _ _ hs => absurd hs Bool.false_ne_true) (fun _ _ _ _ h => h.1)

/-- **At a leaf of `D⁺` the handle at the lifts outputs the output selection at the lifts of the expansion**
(`routeQt_hout`), with no strip labels. -/
theorem plusHout
    (F : PlusTransportFacts (laws := laws) (T := T) (readers := readers) (hreaders := hreaders) (act := act)
      (PT := PT) (I := I) (lo₀ := lo₀) (table₀ := table₀) (ws := ws) (couponOut := couponOut) (cl := cl) (tr := tr)
      (trLabel := trLabel) (couponOutL := couponOutL) (A := A) (lo' := lo') (tl := tl))
    (Or Ir : ℕ → DecoSel RT RT.Perms)
    (hwp : ∀ c, IsWordNode c → wp c = turnCoords (datumExpansionAt lo₀ hd₀ rail table₀) (letterCupOf lo₀ hd₀) ws c)
    (loW : Letter → Fin R₀.letters) (P : DecoProgram)
    (hrtD : ∀ (l : H) (σ : DecoSel RT RT.Perms), EvenProg.NoDupRef σ →
      untypeSel readers un hun (DecoSel.den PT DT (retypeRef T readers hreaders un hun act PT DT loW P l σ)) =
        untypeSel readers un hun (DecoSel.den PT DT σ))
    (hrtL : ∀ (l : H) (σ : DecoSel RT RT.Perms), EvenProg.NoDupRef σ →
      SelWord.letters (DecoSel.den PT DT (retypeRef T readers hreaders un hun act PT DT loW P l σ)) =
        T.word ((untypeSel readers un hun (DecoSel.den PT DT σ)).map Sigma.fst) l)
    {Qw : CExpr R₀.signature → (decoAlg PT DT).Sel → Prop} :
    ∀ g : CExpr R₀.signature, IsLeafC g → ∀ {E : Σ u v, OExpr R₀.signature u v} {ps' : List ℕ},
      CExpr.expandVars (datumExpansionAt lo₀ hd₀ rail table₀) ws g = some (E, ps') →
      ∀ (ρ : H) (ℓ : Expr.Labels RT.Perms readers E.2.2) (y : List (Fin d)) (off : ℕ),
      RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ E.2.2 ℓ →
      Agrees code hrL E.2.2 ℓ ps' y → OracleFits wp (decoAlg PT DT) Or Qw g off →
      Agrees code hrL E.2.2 ℓ (wordCoords ws (datumExpansionAt lo₀ hd₀ rail table₀) wp g)
        (oracleTurns hr (decoAlg PT DT) Or g off) →
      ∀ σ : (liftSelTyped T readers hreaders un hun act PT DT hunlo hS hcons).Sel,
      ((liftSelTyped T readers hreaders un hun act PT DT hunlo hS hcons).den σ).map Sigma.fst = E.1 →
      TDWalkC' T readers hreaders un hun act PT DT hunlo hS hcons loW P hrtD (datumExpansionAt lo₀ hd₀ rail table₀) ws
        (EvenProg.outPC T (datumExpansionAt lo₀ hd₀ rail table₀) ws) (routeQt T readers act PT DT lo₀ hd₀ rail table₀ ws trLabel hr code A lo' tl hrL wp (laws := laws) (mat := mat)
        Or Ir) g y off ρ σ →
      (liftSelTyped T readers hreaders un hun act PT DT hunlo hS hcons).den
          (tdHoutLR laws T readers hreaders un hun act PT DT hunlo hS hcons I lo₀ table₀ ws couponOut cl tr trLabel hr
            couponOutL code loW P (fun _ => false) Or Ir g y off ρ σ) =
        T.outSelL readers hreaders couponOutL ρ E.2.2 ℓ
          ((liftSelTyped T readers hreaders un hun act PT DT hunlo hS hcons).den σ) :=
  routeQt_hout T readers hreaders un hun act PT DT hunlo hS hcons I lo₀ hd₀ rail table₀ ws couponOut cl tr trLabel hr
    couponOutL code A lo' tl hrL wp F.hd' F.hlo F.hmate F.hdual F.hcup F.couponLetters F.hco F.hcoL F.hA1 F.hact
    F.htabU F.forcedT F.natural F.keeps F.htrans Or Ir hwp loW P hrtD hrtL (fun _ => false) (fun _ _ _ _ h => h)
    (fun _ _ _ _ _ _ _ _ _ _ _ hs => absurd hs Bool.false_ne_true)

omit [Fintype H] in
/-- **At the root of `D⁺` the condition of the nodes outside the island cores holds at every node**: the closed expansion carries a labelling consistent at the lift `1` agreeing with the tuple and with the
turns of an oracle fitting the expression at the offset `0`, the oracle values of its word nodes other than the caps
have their typed letters and shapes, and every table node is a transport (`routeQt_nodesFit`, `nodesFit_transport`). -/
theorem plusQT_nodesFit
    (hwb : ∀ c : CExpr R₀.signature, IsWordNode c → ∀ {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars (datumExpansionAt lo₀ hd₀ rail table₀) ws c = some (E, ps) →
        ∀ p ∈ wp c, p < Expr.arity E.2.2)
    (Or Ir : ℕ → DecoSel RT RT.Perms) {Qw : CExpr R₀.signature → (decoAlg PT DT).Sel → Prop}
    {c : CExpr R₀.signature} {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars (datumExpansionAt lo₀ hd₀ rail table₀) ws c = some (E, ps)) (y : List (Fin d))
    (ℓ : Expr.Labels RT.Perms readers E.2.2)
    (hc : RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers 1 E.2.2 ℓ)
    (hy : Agrees code hrL E.2.2 ℓ ps y) (hfit : OracleFits wp (decoAlg PT DT) Or Qw c 0)
    (hw : Agrees code hrL E.2.2 ℓ (wordCoords ws (datumExpansionAt lo₀ hd₀ rail table₀) wp c)
      (oracleTurns hr (decoAlg PT DT) Or c 0))
    (hO : RouteOracleTyped T PT DT lo₀ hd₀ rail table₀ ws trLabel lo' tl Or Ir 1 c 0)
    (hT : LeavesAll (TransportLeaf trLabel) c) :
    NodesFit (EvenProg.outPC T (datumExpansionAt lo₀ hd₀ rail table₀) ws)
      (fun s y off ρ => (routeQt T readers act PT DT lo₀ hd₀ rail table₀ ws trLabel hr code A lo' tl hrL wp (laws := laws) (mat := mat)
        Or Ir) s y off ρ ∧ isStripT (fun _ => false) trLabel s = false ∧ TDLeafOK trLabel s)
      c y 0 1 :=
  nodesFit_transport _ trLabel c y 0 1
    (routeQt_nodesFit T readers act PT DT lo₀ hd₀ rail table₀ ws trLabel hr code A lo' tl hrL wp hwb Or Ir c hE 1 ℓ y
      0 hc hy hfit hw hO) hT

end Walk

end SymPlGH.Paper.Section14Record
