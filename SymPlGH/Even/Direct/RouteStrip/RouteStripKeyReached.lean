module

public import SymPlGH.Even.Direct.RouteStrip.RouteStripKeyRelift
public import SymPlGH.Even.Direct.RouteStrip.RouteStripDualPort

/-!
# The premises of the word tables at the keys of the reached word subdivisions in the relifting algebra

See Lemmas 14.32, 14.36 and 14.37, read in the labelled frame of Lemmas 13.25 and 14.37.

At every word subdivision reached in the walk of a core of the route in the relifting algebra whose key lists a node
read forward and then as its dual, the typing, block map and lift premises of its word table hold at that node read
as its dual (`RouteStripRows.routeStripWord_key_relift` at the node and the orientation `false`, the oracle value split
as its forward and its dual reference): `RouteStripRows.routeStripWord_key_reached`, the premise `hV` of
`routeCoreLeaf_hkey_of_root`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen
  SymPlGH.Statement
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (NoDupRef)

section Key

variable {R : Type} [Fintype R] [DecidableEq R] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ}
  (C : EvenDatumCore K' e (typedNames R names) (typedDimOf dimOf)) {L : ExactFieldPresentation} (f : ℂ → L.K)
  (conj : L.K →+* L.K) (s : Letter → Equiv.Perm R) (laws : (C.datum f conj).Laws) {q : ℕ}
  (CL : RecordCodeLegs (C.datum f conj) laws q) (C₀ : EvenDatumCore K' e names dimOf)
  (A : Equiv.Perm R → Matrix (C.datum f conj).Reg (C.datum f conj).Reg L.K)
  (act : Equiv.Perm R → (C.datum f conj).Perms → (C.datum f conj).Perms)
  (readers : Fin (2 * names.length) → ℕ)
  (hreaders : ∀ l a, (C.datum f conj).readerCount ((routeLifted C f conj s).lo l a) = readers a)
  {d : ℕ} (code : (C.datum f conj).Perms ↪ Fin d) (hr : ∀ a, readers a ≤ d)
  (K : LoopCaps (C.datum f conj) laws (routeLifted C f conj s) (routeSignatureM C₀ f conj) (routeMatM C₀ f conj) A)
  {M : MoritaLines (C.datum f conj) laws} {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize)
  {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} {d' : ℕ}
  {N : ℕ} (Wk : CoreWalk (C.datum f conj) (routeSignatureM C₀ f conj) (Equiv.Perm R) d'
    ((routeLifted C f conj s).moveSel readers hreaders) (Fin N → Fin q))
  (Ev : CoreEval Wk M hsize Λ val)
  (ok : Equiv.Perm R → Fin M.blocks → Prop) (D : (Fin N → Fin q) → Prop) (op : Fin q → Fin q → Fin q → Fin q)
  (un : Fin (C.datum f conj).letters → Fin (2 * names.length))
  (hun : ∀ x, (C.datum f conj).readerCount x = readers (un x))
  (hunlo : ∀ l a, un ((routeLifted C f conj s).lo l a) = a)
  (lo : Letter → Fin (2 * names.length)) (tl : Letter → Equiv.Perm R → Letter) (P : DecoProgram)
  (DT : (Fin N → Fin q) → DecoReading (C.datum f conj))
  (hmate : ∀ x, (routeLifted C f conj s).σ (lo (dualLetter x)) = ((routeLifted C f conj s).σ (lo x))⁻¹)
  (hdl : ∀ x l, tl (dualLetter x) ((routeLifted C f conj s).σ (lo x) * l) = dualLetter (tl x l))
  (hlo : ∀ z x l, (DT z).lo (tl x l) = (routeLifted C f conj s).lo l (lo x))
  (hS' : (routeLifted C f conj s).ActsOnSorts readers hreaders Wk.act)
  (hcons : ∀ z (a : ℕ) (m : (C.datum f conj).Perms) (b : Bool),
    SelWord.letters (DecoSel.den (typedDecoProgram (routeLifted C f conj s) lo tl P) (DT z) (.ref a m b)) =
      (routeLifted C f conj s).word ((SelWord.letters (DecoSel.den (typedDecoProgram (routeLifted C f conj s) lo tl P)
        (DT z) (.ref a m b))).map un) (refLift (routeLifted C f conj s) un (typedDecoProgram (routeLifted C f conj s)
          lo tl P) (DT z) a b))
  {mat : ∀ k, Matrix (WordIdx (routeLifted C f conj s).dim ((C₀.datum f conj).signature.output k))
    (WordIdx (routeLifted C f conj s).dim ((C₀.datum f conj).signature.input k)) L.K}
  (I : (routeLifted C f conj s).CouponImage mat) (lo₀ : Letter → Fin (2 * names.length))
  (table₀ : ℕ → (u v : Word) → Option (OExpr (C₀.datum f conj).signature (u.map lo₀) (v.map lo₀)))
  (couponOut : Fin (C.datum f conj).signature.coupons → (C.datum f conj).Perms → SelWord (C.datum f conj) →
    SelWord (C.datum f conj))
  (cl : ℕ → Fin (C.datum f conj).letters) (tr : Letter → ℕ → ℕ) (trLabel : ℕ)
  (hr' : ∀ a, (C.datum f conj).readerCount a ≤ d')
  (couponOutL : Equiv.Perm R → Fin (routeSignatureM C₀ f conj).coupons → (C.datum f conj).Perms → TSel readers →
    TSel readers)
  (stripL : ℕ → Bool) (Or Ir : (Fin N → Fin q) → ℕ → DecoSel (C.datum f conj) (C.datum f conj).Perms)
  (hd₀ : ∀ x, lo₀ (dualLetter x) = (C₀.datum f conj).withMirrors.dual (lo₀ x)) (rail : Letter → Bool)
  (lo' : Letter → Fin (C.datum f conj).letters) (hrL : ∀ a, readers a ≤ d')
  (wp : CExpr (C₀.datum f conj).signature → List ℕ)



set_option hygiene false in
/-- The reading of the typed program at a tuple, at the typed datum. -/
local notation "𝔻" z:max => tdReading (R₀ := C₀.datum f conj) (D₀Z z) loT un hcount (vZ z) P Wk.act κ

set_option hygiene false in
/-- The relifting algebra at a tuple. -/
local notation "𝔸" z:max => liftSelReliftTD (R₀ := C₀.datum f conj) lo tl loT hτ P (D₀Z z) un hcount (vZ z) κ hun
  hunlo hlo' hdl hmate hS'

set_option hygiene false in
/-- The retyping handle at the lifts of the nodes at a tuple, over the datum, read at the expressions over the datum
with mirrors. -/
local notation "ℍ" z:max => pushSig (C₀.datum f conj).embedIdx (rtOut (R₀ := C₀.datum f conj) lo tl loT hτ P (D₀Z z) un
  hcount (vZ z) κ hun hunlo hlo' hdl hmate hS'
  (tdHoutLR (R₀ := C₀.datum f conj) laws (routeLifted C f conj s) readers hreaders un hun Wk.act
    (typedDecoProgram (routeLifted C f conj s) lo tl P) (𝔻 z) hunlo hS'
    (refCons_typed (routeLifted C f conj s) un lo tl P (𝔻 z) hmate hdl
      (hlo' : ∀ x l, (𝔻 z).lo (tl x l) = (routeLifted C f conj s).lo l (lo x)) hunlo)
    I lo₀ table₀ Wk.ws couponOut cl tr trLabel hr' couponOutLₚ Wk.code lo P stripL (Or z) (Ir z)))

include hunlo hmate hdl in
/-- **The premises of the word tables at the keys of the reached word subdivisions in the relifting algebra**
(Lemmas 13.25, 14.32, 14.36 and 14.37): at a walk of the route in the
relifting algebra (`hAL`, `hHout`) reached from a root of the text `v₀`, when the strip labels are not the label of the
transports, at every word subdivision reached from `p₀` whose key in the merged table `Tm` lists a node `n` read
forward and then as its dual, given its rows and those of its child (`RouteStripRows`) with the output words of their
expansions, the oracle value split at `n` with the forward reference oriented `b₁`, the typed selected words of that
value, the ports of the subdivision around its enlarged leg and the letters of `n` its far word, the lift of the key
of `n` read as its dual types the node, the selected word of the copy carries every column as the column map does, and
the class lookup of the copy is the lift of the child (`RouteStripRows.routeStripWord_key_relift` at `n`, `false`). -/
theorem RouteStripRows.routeStripWord_key_reached {far dualL : Fin (2 * names.length) → Fin (2 * names.length)}
    {nextPort : Fin (2 * names.length) → List (Fin (2 * names.length)) → List (Fin (2 * names.length))}
    {gate : ∀ (a : Fin (2 * names.length)) (Q : List (Fin (2 * names.length))),
      SymPlGH.Evaluation.Odd.Record.Expr (routeSignatureM C₀ f conj) Q ([far a] ++ (nextPort a Q ++ [dualL a]))}
    {good : Fin (2 * names.length) → List (Fin (2 * names.length)) → Prop}
    {stripLen : CoreVisit.Of Wk → ℕ}
    (loT : Letter → Fin (C.datum f conj).letters) {τ : Equiv.Perm R → Equiv.Perm (Σ s, Fin ((C.datum f conj).slots s))}
    (hτ : SlotTwist (routeLifted C f conj s) A Wk.act readers hreaders τ)
    (D₀Z : (Fin N → Fin q) → DecoReading (C₀.datum f conj))
    (hcount : ∀ a, (C₀.datum f conj).readerCount (un a) = (C.datum f conj).readerCount a)
    (vZ : (Fin N → Fin q) → ℕ → (C.datum f conj).Perms) (κ : ℕ → Equiv.Perm R)
    (hlo' : ∀ x l, loT (tl x l) = (routeLifted C f conj s).lo l (lo x))
    (couponOutLₚ : Equiv.Perm R → Fin (C₀.datum f conj).signature.coupons → (C.datum f conj).Perms → TSel readers →
      TSel readers)
    (hAL : ∀ z, Wk.AL z = 𝔸 z) (hHout : ∀ z, HEq (Wk.HoutL z) (ℍ z))
    (hcpl : ∀ k g (su : SelWord (C.datum f conj)), su.letters = (C.datum f conj).signature.input k →
      (couponOut k g su).letters = (C.datum f conj).signature.output k)
    (hO : ∀ z off, EvenProg.NoDupRef (Or z off))
    (hUt : ∀ l' (u v : Word) (e' : OExpr (C₀.datum f conj).signature (u.map lo₀) (v.map lo₀)),
      table₀ l' u v = some e' → Expr.Untwisted (routeLifted C f conj s).σ e')
    (hA1 : A 1 = 1)
    (hwp : ∀ c, IsWordNode c → wp c = turnCoords (datumExpansionAt (R := C₀.datum f conj) lo₀ hd₀ rail table₀)
      (letterCupOf (R := C₀.datum f conj) lo₀ hd₀) Wk.ws c)
    (table₀ₘ : ℕ → (u v : Word) → Option (OExpr (routeSignatureM C₀ f conj) (u.map lo₀) (v.map lo₀)))
    (htab : table₀ₘ = mirrorTable (R := C₀.datum f conj) lo₀ table₀)
    {carries : Fin (routeSignatureM C₀ f conj).coupons → Bool} {island : CExpr (routeSignatureM C₀ f conj) → Bool}
    {v₀ : RowVisit (routeSignatureM C₀ f conj) (Equiv.Perm R) (Fin N → Fin q) (fun z => (Wk.AL z).Sel) d'}
    (hroot : ∃ E ps, CExpr.expandVars (datumExpansionAt lo₀ hd₀ rail table₀ₘ) Wk.ws v₀.node = some (E, ps))
    (hin₀ : ∀ z, D z → ∀ {E : Σ u v, OExpr (routeSignatureM C₀ f conj) u v} {ps : List ℕ},
      CExpr.expandVars (datumExpansionAt lo₀ hd₀ rail table₀ₘ) Wk.ws v₀.node = some (E, ps) →
        TSel.letters ((Wk.AL z).den (v₀.σ z)) = E.1)
    (hletv : ∀ v, RowVisits Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws Wk.AL Wk.HoutL carries island v₀ v → ∀ z, D z →
      ∀ {E : Σ u v, OExpr (routeSignatureM C₀ f conj) u v} {ps : List ℕ},
        CExpr.expandVars (datumExpansionAt lo₀ hd₀ rail table₀ₘ) Wk.ws v.node = some (E, ps) →
          TSel.letters (v.outSel readers Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws Wk.AL Wk.HoutL z) = E.2.1)
    (st : ℕ × ℕ → Equiv.Perm R × Fin (2 * names.length)) (tw : ℕ → Equiv.Perm R) (htw : tw 0 = 1)
    (hws : Wk.ws = eraseDecorated P) (hlo₀ : lo₀ = lo)
    {un' : Letter → Fin (2 * names.length)} (hun' : ∀ x l, un' (tl x l) = lo x)
    (htr : ∀ l, stripL l = true → l ≠ trLabel)
    {leafL : ℕ → Bool} {nC : ℕ} {carriesW : Fin (routeSignatureM C₀ f conj).coupons → Bool}
    (p₀ : CoreVisit.Of Wk × ℕ × ℕ) (Tm : List (ℕ × DecoSel (C₀.datum f conj).withMirrors ℕ))
    (hK : ∀ w tv st' l a b w₁ Cc w₂ n, CoreReachedAt Wk Ev leafL nC carriesW p₀ (w, tv, st') →
      w.row.node = .comp (.table l a b) (.tensor (.identity w₁) (.tensor Cc (.identity w₂))) → stripL l = true →
      (Tm.lookup w.row.off).getD (.lit []) = .cat (.ref n 0 true) (.ref n 0 false) →
      ∃ (Rw : RouteVisitRows C f conj s laws CL C₀ A act readers hreaders code hr K ML Wk Ev ok D op id w)
        (Rc : RouteVisitRows C f conj s laws CL C₀ A act readers hreaders code hr K ML Wk Ev ok D op id
          (stripChildOf Wk w))
        (E Ec : Σ u v, OExpr (routeSignatureM C₀ f conj) u v) (ps pc : List ℕ) (b₁ : Bool)
        (ls : List (Equiv.Perm R)) (π : Equiv.Perm R) (A₀ : ℕ) (Y : Word),
        RouteStripRows C f conj s laws CL C₀ A act readers hreaders code hr K ML Wk Ev ok D op id far dualL
          nextPort gate couponOutL good stripLen w Rw Rc ∧
        (∀ z, D z → (Wk.AL z).den (w.sv z) =
          w.row.outSel readers Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws Wk.AL Wk.HoutL z) ∧
        (P.len n ≠ 0 → ∀ z, ∃ (l₁ : Equiv.Perm R) (g₁ : (C.datum f conj).Perms),
          Or z w.row.off = .cat (.cat (.ref (typedAddr n l₁) g₁ b₁) (.lit []))
          (.cat (.ref (typedAddr n (stripLift (R₀ := (C₀.datum f conj).withMirrors) (routeLifted C f conj s) lo P n
            false w.row.ρ)) 1 false) (.lit []))) ∧
        CExpr.expandVars (datumExpansionAt lo₀ hd₀ rail table₀ₘ) Wk.ws
          (.comp (.table l a b) (.tensor (.identity w₁) (.tensor Cc (.identity w₂)))) = some (E, ps) ∧
        CExpr.expandVars (datumExpansionAt lo₀ hd₀ rail table₀ₘ) Wk.ws Cc = some (Ec, pc) ∧
        Rw.v = E.2.1 ∧ Rc.v = Ec.2.1 ∧
        StripWords Wk.ws (.comp (.table l a b) (.tensor (.identity w₁) (.tensor Cc (.identity w₂)))) ∧
        (∀ z, D z → ∃ y, routeQt (R₀ := C₀.datum f conj) (routeLifted C f conj s) readers Wk.act
          (typedDecoProgram (routeLifted C f conj s) lo tl P) (𝔻 z) lo₀ hd₀ rail table₀ Wk.ws trLabel hr' Wk.code A
          lo' tl hrL wp (laws := laws) (mat := mat) (Or z) (Ir z) (.table l a b) y w.row.off w.row.ρ) ∧
        RowVisits Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws Wk.AL Wk.HoutL carries island v₀ w.row ∧
        portWordAt Wk.ws a = enlargedLegWord A₀ ∧
        portWordAt Wk.ws b = Y ++ (enlargedLegWord A₀ ++ WordNode.dualWord Y) ∧
        ((decoWordAt P n true).map Prod.fst).map lo = Y.map lo ∧
        TypedSelL (R₀ := (C₀.datum f conj).withMirrors) (routeLifted C f conj s) lo st tw P
          (.cat (.cat (.ref n 0 b₁) (.lit [])) (.ref n 0 false)) ls ∧
        wordPerm (routeLifted C f conj s).σ
          (decoSelLetters (R₀ := (C₀.datum f conj).withMirrors) lo P
            (DecoSel.cat (.cat (.ref n 0 b₁) (.lit [])) (.ref n 0 false))) = π ∧
        ls.take (decoSelLetters (R₀ := (C₀.datum f conj).withMirrors) lo P
            (DecoSel.cat (.cat (.ref n 0 b₁) (.lit [])) (.ref n 0 false))).length =
          runLifts (π⁻¹ * w.row.ρ)
            ((decoSelLetters (R₀ := (C₀.datum f conj).withMirrors) lo P
            (DecoSel.cat (.cat (.ref n 0 b₁) (.lit [])) (.ref n 0 false))).map
              (routeLifted C f conj s).σ)) :
    ∀ w tv st' l a b w₁ Cc w₂ n, CoreReachedAt Wk Ev leafL nC carriesW p₀ (w, tv, st') →
      w.row.node = .comp (.table l a b) (.tensor (.identity w₁) (.tensor Cc (.identity w₂))) → stripL l = true →
      (Tm.lookup w.row.off).getD (.lit []) = .cat (.ref n 0 true) (.ref n 0 false) →
        TypesNode (R₀ := (C₀.datum f conj).withMirrors) (routeLifted C f conj s) lo st tw P n
          (stripLift (R₀ := (C₀.datum f conj).withMirrors) (routeLifted C f conj s) lo P n false w.row.ρ) ∧
        (∀ z, D z → ∀ col,
          M.leftOf (DecoSel.den (typedDecoProgram (routeLifted C f conj s) lo tl P) (𝔻 z)
              (.ref (typedAddr n (stripLift (R₀ := (C₀.datum f conj).withMirrors) (routeLifted C f conj s) lo P n
                false w.row.ρ)) 1 false)) col =
            stripColMap (M := M) s hreaders Wk id stripLen w z col) ∧
        tabNodeLift (routeLifted C f conj s).σ un' (typedDecoProgram (routeLifted C f conj s) lo tl P)
            (typedAddr n (stripLift (R₀ := (C₀.datum f conj).withMirrors) (routeLifted C f conj s) lo P n false
              w.row.ρ)) false w.row.ρ =
          (CoreVisit.stripChild Wk (CoreVisit.armCR Wk w (.table l a b)
            (.tensor (.identity w₁) (.tensor Cc (.identity w₂))))).row.ρ := by
  intro w tv st' l a b w₁ Cc w₂ n hR hnode hs hlk
  obtain ⟨Rw, Rc, E, Ec, ps, pc, b₁, ls, π, A₀, Y, hS, hsv, hOr, hE, hEc, hRv, hRc, hsw, hQt, hv, hsa, hsb, hY, hT,
    hperm, hrun⟩ := hK w tv st' l a b w₁ Cc w₂ n hR hnode hs hlk
  have hw₂ : (portWordAt Wk.ws w₂).map lo₀ = (portWordAt Wk.ws (n, true)).map lo₀ := by
    rw [hws] at hsw hsa hsb ⊢
    rw [hlo₀] at hd₀ ⊢
    exact strip_right_port_node lo (C₀.datum f conj).withMirrors.dual hd₀ P hsw hsa hsb n hY
  exact RouteStripRows.routeStripWord_key_relift (C := C) (f := f) (conj := conj) (s := s) (laws := laws) (CL := CL)
    (C₀ := C₀) (A := A) (act := act) (readers := readers) (hreaders := hreaders) (code := code) (hr := hr) (K := K)
    (ML := ML) (Wk := Wk) (Ev := Ev) (ok := ok) (D := D) (op := op) (un := un) (hun := hun) (hunlo := hunlo) (lo := lo)
    (tl := tl) (P := P) (hmate := hmate) (hdl := hdl) (hS' := hS') (I := I) (lo₀ := lo₀) (table₀ := table₀)
    (couponOut := couponOut) (cl := cl) (tr := tr) (trLabel := trLabel) (hr' := hr') (couponOutL := couponOutL)
    (stripL := stripL) (Or := Or) (Ir := Ir) (hd₀ := hd₀) (rail := rail) (lo' := lo') (hrL := hrL) (wp := wp)
    (hS := hS) (loT := loT) (hτ := hτ) (D₀Z := D₀Z) (hcount := hcount) (vZ := vZ) (κ := κ) (hlo' := hlo')
    (couponOutLₚ := couponOutLₚ) (hAL := hAL) (hHout := hHout) (hcpl := hcpl) (hO := hO)
    (hnode := hnode) (hl := htr l hs) (hs := hs) (hsv := hsv)
    (j := n) (o := false) (b₁ := b₁) (hOr := hOr) (hE := hE) (hEc := hEc) (hRv := hRv) (hRc := hRc) (hsw := hsw)
    (hUt := hUt) (hA1 := hA1) (hwp := hwp) (table₀ₘ := table₀ₘ) (htab := htab) (hQt := hQt)
    (hv := hv) (hroot := hroot) (hin₀ := hin₀) (hletv := hletv)
    (hsa := hsa) (hsb := hsb) (hY := hY) (st := st) (tw := tw) (x₀ := .cat (.ref n 0 b₁) (.lit [])) (m₀ := 0)
    (ls := ls) (π := π) (hT := hT) (hperm := hperm) (hrun := hrun) (htw := htw) (hws := hws) (hlo₀ := hlo₀)
    (hw₂ := hw₂) (hun' := hun')

end Key

end SymPlGH.Record.Direct
