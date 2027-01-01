module

public import SymPlGH.Even.Direct.RouteStrip.RouteStripWordMapAt
public import SymPlGH.Even.Direct.RouteStrip.RouteStripChildLift

/-!
# The typing, block map and lift premises of the word table of a word subdivision

See Lemmas 14.32, 14.36 and 14.37, at the typed datum of Lemma 13.25 with the keys of Lemma 14.37.

At a word subdivision whose right outer identity reads the word of `(j, !o)` over the word program of the decorated
program `P`, the lift `stripLift` of the key types the node `j`, the selected word of the copy carries the columns as
the column map `stripColMap` does, and the class lookup of the copy in the orientation `o` is the lift of the child
(`RouteStripRows.routeStripWord_key_suffix`, when the output of the subdivision ends in the dual end of its oracle
value; `RouteStripRows.routeStripWord_key` at the walk at the typed datum): the premises of the word table of the
subdivision at the key `stripNodeKey (j, o)` (`routeStripWordMap_suffix`, `RouteStripRows.stripChild_lift`,
`tabNodeLift_typedAddr`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen
  SymPlGH.Statement
open PlanarCounting.Statement (ExactFieldPresentation)

section At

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
  {mv : (C.datum f conj).Perms → Equiv.Perm R → TSel readers → TSel readers}
  {N : ℕ} (Wk : CoreWalk (C.datum f conj) (routeSignatureM C₀ f conj) (Equiv.Perm R) d' mv (Fin N → Fin q))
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
  {mat : ∀ k, Matrix (WordIdx (routeLifted C f conj s).dim ((routeSignatureM C₀ f conj).output k))
    (WordIdx (routeLifted C f conj s).dim ((routeSignatureM C₀ f conj).input k)) L.K}
  (I : (routeLifted C f conj s).CouponImage mat) (lo₀ : Letter → Fin (2 * names.length))
  (table₀ : ℕ → (u v : Word) → Option (OExpr (routeSignatureM C₀ f conj) (u.map lo₀) (v.map lo₀)))
  (couponOut : Fin (C.datum f conj).signature.coupons → (C.datum f conj).Perms → SelWord (C.datum f conj) →
    SelWord (C.datum f conj))
  (cl : ℕ → Fin (C.datum f conj).letters) (tr : Letter → ℕ → ℕ) (trLabel : ℕ)
  (hr' : ∀ a, (C.datum f conj).readerCount a ≤ d')
  (couponOutL : Equiv.Perm R → Fin (routeSignatureM C₀ f conj).coupons → (C.datum f conj).Perms → TSel readers →
    TSel readers)
  (stripL : ℕ → Bool) (Or Ir : ℕ → DecoSel (C.datum f conj) (C.datum f conj).Perms)

include hunlo hmate hdl hlo in
/-- **The premises of the word table of a word subdivision at its key, from the dual end of its output**
(Lemmas 14.32, 14.36 and 14.37): under the hypotheses of `routeStripWordMap_suffix`, over the word
program of `P`, the right outer identity of the subdivision reading the word of `(j, !o)`, the lift of the key types the
node, the selected word of the copy carries every column as the column map does, and the class lookup of the copy in
the orientation `o` is the lift of the child. -/
theorem RouteStripRows.routeStripWord_key_suffix {far dualL : Fin (2 * names.length) → Fin (2 * names.length)}
    {nextPort : Fin (2 * names.length) → List (Fin (2 * names.length)) → List (Fin (2 * names.length))}
    {gate : ∀ (a : Fin (2 * names.length)) (Q : List (Fin (2 * names.length))),
      SymPlGH.Evaluation.Odd.Record.Expr (routeSignatureM C₀ f conj) Q ([far a] ++ (nextPort a Q ++ [dualL a]))}
    {good : Fin (2 * names.length) → List (Fin (2 * names.length)) → Prop}
    {stripLen : CoreVisit.Of Wk → ℕ} {w : CoreVisit.Of Wk}
    {Rw : RouteVisitRows C f conj s laws CL C₀ A act readers hreaders code hr K ML Wk Ev ok D op id w}
    {Rc : RouteVisitRows C f conj s laws CL C₀ A act readers hreaders code hr K ML Wk Ev ok D op id
      (stripChildOf Wk w)}
    (hS : RouteStripRows C f conj s laws CL C₀ A act readers hreaders code hr K ML Wk Ev ok D op id far dualL
      nextPort gate couponOutL good stripLen w Rw Rc)
    {l : ℕ} {a b w₁ w₂ : ℕ × Bool} {Cc : CExpr (routeSignatureM C₀ f conj)}
    (hnode : w.row.node = .comp (.table l a b) (.tensor (.identity w₁) (.tensor Cc (.identity w₂))))
    (j : ℕ) (o : Bool)
    (hOr : P.len j ≠ 0 → ∃ x y : DecoSel (C.datum f conj) (C.datum f conj).Perms, Or w.row.off = .cat x y ∧
      DecoSel.len (typedDecoProgram (routeLifted C f conj s) lo tl P) x = P.len j ∧
      DecoSel.len (typedDecoProgram (routeLifted C f conj s) lo tl P) y = P.len j ∧
      ∀ z, DecoSel.den (typedDecoProgram (routeLifted C f conj s) lo tl P) (DT z) y =
        DecoSel.den (typedDecoProgram (routeLifted C f conj s) lo tl P) (DT z)
          (.ref (typedAddr j (stripLift (R₀ := (C₀.datum f conj).withMirrors) (routeLifted C f conj s) lo P j o
            w.row.ρ)) 1 o))
    (hsuf : ∀ z, D z → ∀ x y : DecoSel (C.datum f conj) (C.datum f conj).Perms, Or w.row.off = .cat x y →
      DecoSel.len (typedDecoProgram (routeLifted C f conj s) lo tl P) x = P.len j →
      DecoSel.len (typedDecoProgram (routeLifted C f conj s) lo tl P) y = P.len j →
      ((Wk.AL z).den (w.sv z)).drop (((Wk.AL z).den (w.sv z)).length -
        (untypeSel readers un hun (DecoSel.den (typedDecoProgram (routeLifted C f conj s) lo tl P) (DT z) y)).length) =
        untypeSel readers un hun (DecoSel.den (typedDecoProgram (routeLifted C f conj s) lo tl P) (DT z) y))
    {X : CompressedExpansion (routeSignatureM C₀ f conj)}
    {E : Σ u v, OExpr (routeSignatureM C₀ f conj) u v} {ps : List ℕ}
    (hE : CExpr.expandVars X Wk.ws (.comp (.table l a b) (.tensor (.identity w₁) (.tensor Cc (.identity w₂)))) =
      some (E, ps))
    {Ec : Σ u v, OExpr (routeSignatureM C₀ f conj) u v} {pc : List ℕ}
    (hEc : CExpr.expandVars X Wk.ws Cc = some (Ec, pc)) (hRv : Rw.v = E.2.1) (hRc : Rc.v = Ec.2.1)
    (hsw : StripWords Wk.ws (.comp (.table l a b) (.tensor (.identity w₁) (.tensor Cc (.identity w₂)))))
    (hjw : (portWordAt Wk.ws b).length = P.len j + ((portWordAt Wk.ws a).length + P.len j))
    (st : ℕ × ℕ → Equiv.Perm R × Fin (2 * names.length)) (tw : ℕ → Equiv.Perm R)
    (x₀ : DecoSel (C₀.datum f conj).withMirrors ℕ) (m₀ : ℕ) (ls : List (Equiv.Perm R)) (π : Equiv.Perm R)
    (hT : TypedSelL (R₀ := (C₀.datum f conj).withMirrors) (routeLifted C f conj s) lo st tw P
      (.cat x₀ (.ref j m₀ o)) ls)
    (hperm : wordPerm (routeLifted C f conj s).σ (decoSelLetters lo P (DecoSel.cat x₀ (.ref j m₀ o))) = π)
    (hrun : ls.take (decoSelLetters lo P (DecoSel.cat x₀ (.ref j m₀ o))).length =
      runLifts (π⁻¹ * w.row.ρ) ((decoSelLetters lo P (DecoSel.cat x₀ (.ref j m₀ o))).map (routeLifted C f conj s).σ))
    (htw : tw m₀ = 1)
    (hws : Wk.ws = eraseDecorated P) (hlo₀ : X.letterOf = lo)
    (hw₂ : (portWordAt Wk.ws w₂).map X.letterOf = (portWordAt Wk.ws (j, !o)).map X.letterOf)
    (hdual : ∀ x l, tl (dualLetter x) ((routeLifted C f conj s).σ (lo x) * l) = dualLetter (tl x l))
    {un' : Letter → Fin (2 * names.length)} (hun' : ∀ x l, un' (tl x l) = lo x) :
    TypesNode (R₀ := (C₀.datum f conj).withMirrors) (routeLifted C f conj s) lo st tw P j
      (stripLift (R₀ := (C₀.datum f conj).withMirrors) (routeLifted C f conj s) lo P j o w.row.ρ) ∧
    (∀ z, D z → ∀ col,
      M.leftOf (DecoSel.den (typedDecoProgram (routeLifted C f conj s) lo tl P) (DT z)
          (.ref (typedAddr j (stripLift (R₀ := (C₀.datum f conj).withMirrors) (routeLifted C f conj s) lo P j o
            w.row.ρ)) 1 o)) col =
        stripColMap (M := M) s hreaders Wk id stripLen w z col) ∧
    tabNodeLift (routeLifted C f conj s).σ un' (typedDecoProgram (routeLifted C f conj s) lo tl P)
        (typedAddr j (stripLift (R₀ := (C₀.datum f conj).withMirrors) (routeLifted C f conj s) lo P j o w.row.ρ)) o
        w.row.ρ =
      (CoreVisit.stripChild Wk (CoreVisit.armCR Wk w (.table l a b)
        (.tensor (.identity w₁) (.tensor Cc (.identity w₂))))).row.ρ := by
  obtain ⟨hTN, hm, hmap⟩ := RouteStripRows.routeStripWordMap_suffix C f conj s laws CL C₀ A act readers hreaders code
    hr K ML Wk Ev ok D op un hun hunlo lo tl P DT hmate hdl hlo couponOutL Or hS j o hOr hsuf hE hEc hRv hRc hsw hjw st
    tw x₀ m₀ ls π hT hperm hrun htw
  refine ⟨hTN, hmap, ?_⟩
  obtain ⟨pre, hpre⟩ := strip_out_suffix hE
  refine (tabNodeLift_typedAddr (R₀ := (C₀.datum f conj).withMirrors) (routeLifted C f conj s) lo tl P hmate hdual
    hun' j o _ w.row.ρ).trans (RouteStripRows.stripChild_lift hS (pre := pre) ?_ ?_ hnode).symm
  · rw [hRv, hpre, hw₂, hws, portWordAt_eraseDecorated, Bool.not_not, hlo₀]
    rfl
  · rw [hm]
    exact (List.length_map ..).trans ((List.length_map ..).trans (length_decoWordAt P j o))

end At

end SymPlGH.Record.Direct
