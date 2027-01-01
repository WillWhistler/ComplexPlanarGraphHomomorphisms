module

public import SymPlGH.Even.Direct.Route.RouteMirrorLabels
public import SymPlGH.Even.Direct.Route.RouteLiftedInputs

/-!
# The labels of the word nodes of the expansion of the route over its whole table

Lemmas 14.36 and 14.37, read in the labelled frame of
Section 13, and over the datum with mirrors Lemma 17.24.

Every entry of the table of the route is untwisted and its typed images are forced up to their read layers, and so are
the read cups and caps of the words (the mate law). So every word node of the expansion of the route over its whole
table has its labels fixed by its reader slots at the lifts (`RouteIslandC.slotsFixL_wordNodes_route`, from
`LiftedLetters.labels_eq_of_slots`), and so does every word node of the expansion over the datum with mirrors with the
table read there (`slotsFixL_mirrorWordNodes`). Two labellings of an expansion over the datum with mirrors consistent at
a lift that agree at the variables of the text and at the word coordinates are then equal
(`RouteIslandC.labels_eq_mirror_route`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Route

variable {V : Type} [Fintype V] [DecidableEq V] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ} {L : ExactFieldPresentation} [StarRing L.K]
  {C : EvenDatumCore K' e names dimOf} {TD : EvenDatumCore K' e (typedNames V names) (typedDimOf dimOf)}
  {f : ℂ → L.K} {conj : L.K →+* L.K} {s : Letter → Equiv.Perm V} {laws : (TD.datum f conj).Laws}
  {B : Equiv.Perm V → Matrix (TD.datum f conj).Reg (TD.datum f conj).Reg L.K}
  {M : MoritaLines (TD.datum f conj) laws} {rail : Letter → Bool}
  {table : ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo))}
  {T : ReplayTable L.K} {NT : NodeTables (C.datum f conj).signature} {states : Set MacroState}

namespace RouteIslandC

variable (D : RouteIslandC C TD f conj s laws B M rail table T NT states)
  (I : (routeLifted TD f conj s).CouponImage (routeMat C f conj))
  (hU : ∀ l u v e', table l u v = some e' → Expr.Untwisted (routeLifted TD f conj s).σ e')

include D hU in
/-- **Every word node of the expansion of the route over its whole table has its labels fixed by its reader slots at
the lifts** (Section 14 at the lifts, Section 13): a table entry is untwisted (`hU`) with typed images forced up
to their read layers (`D.forced`), the read cups and caps of the words are untwisted (`hcupU`, `hcapU`) with forced
typed images (the typed read cups and caps), and an identity is fixed by consistency. -/
theorem slotsFixL_wordNodes_route (hB1 : B 1 = 1)
    (act : Equiv.Perm V → (TD.datum f conj).Perms → (TD.datum f conj).Perms) (hact : ∀ g, act 1 g = g)
    (hreaders : ∀ l a, (TD.datum f conj).readerCount ((routeLifted TD f conj s).lo l a) =
      (C.datum f conj).readerCount a)
    {tl : Letter → Equiv.Perm V → Letter} (hlo : ∀ x l, TD.lo (tl x l) = (routeLifted TD f conj s).lo l (C.lo x))
    (hmate : ∀ x, (routeLifted TD f conj s).σ (C.lo (dualLetter x)) = ((routeLifted TD f conj s).σ (C.lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) ((routeLifted TD f conj s).σ (C.lo x) * l) = dualLetter (tl x l))
    (hcup : ∀ ρ a, I.coupon ρ (datumCup (C.datum f conj) (C.lo a)) = datumCup (TD.datum f conj) (TD.lo (tl a ρ)))
    (hcap : ∀ ρ a, I.coupon ρ (datumCap (C.datum f conj) (C.lo a)) =
      datumCap (TD.datum f conj) (TD.lo (tl a (((routeLifted TD f conj s).σ (C.lo a))⁻¹ * ρ))))
    {railT : Letter → Bool} (hrailT : ∀ x l, railT (tl x l) = rail x)
    (hF : ∀ a, Forced (TD.datum f conj) laws
      (letterCupOf (R := TD.datum f conj) TD.lo (TD.lo_dual_datum (f := f) (conj := conj)) a))
    (hFc : ∀ a, Forced (TD.datum f conj) laws
      (letterCapOf (R := TD.datum f conj) TD.lo (TD.lo_dual_datum (f := f) (conj := conj)) a))
    (hcupU : ∀ w, Expr.Untwisted (routeLifted TD f conj s).σ
      (readCup C.lo (letterCupOf (R := C.datum f conj) C.lo (C.lo_dual_datum (f := f) (conj := conj))) w))
    (hcapU : ∀ w, Expr.Untwisted (routeLifted TD f conj s).σ
      (wordCapAt C.lo (letterCapOf (R := C.datum f conj) C.lo (C.lo_dual_datum (f := f) (conj := conj))) rail w))
    (ws : WordProgram) {d : ℕ} (code : (TD.datum f conj).Perms ↪ Fin d)
    (hr : ∀ a, (C.datum f conj).readerCount a ≤ d) (hrT : ∀ a, (TD.datum f conj).readerCount a ≤ d) :
    ∀ c : CExpr (C.datum f conj).signature, IsWordNode c → ∀ {E : Σ u v, OExpr (C.datum f conj).signature u v}
      {ps : List ℕ},
      CExpr.expandVars (datumExpansionAt C.lo (C.lo_dual_datum (f := f) (conj := conj)) rail table) ws c =
        some (E, ps) →
        (routeLifted TD f conj s).SlotsFixL laws (routeMat C f conj) B act (C.datum f conj).readerCount code hr E.2.2
  | .table l s₁ t₁, _, E, ps, hE => by
      simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at hE
      obtain ⟨e₀, he, rfl, rfl⟩ := hE
      have hU' := hU l _ _ e₀ he
      exact fun ρ ℓ ℓ' τ hc hc' hy hy' => (routeLifted TD f conj s).labels_eq_of_slots I laws hreaders B hB1 act hact
        code hr hrT ρ e₀ hU' (LiftedLetters.forcedR_typedImage I laws B hB1 ρ e₀ hU' (D.forced l _ _ e₀ he)) ℓ ℓ' τ
        hc hc' hy hy'
  | .identity w, _, E, ps, hE => by
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at hE
      obtain ⟨rfl, rfl⟩ := hE
      intro ρ ℓ ℓ' τ hc hc' _ _
      exact (show ℓ = (1 : (TD.datum f conj).Perms) from hc).trans
        (show ℓ' = (1 : (TD.datum f conj).Perms) from hc').symm
  | .cup q, _, E, ps, hE => by
      simp only [CExpr.expandVars, datumExpansionAt, Option.map_some,
        Option.some.injEq, Prod.mk.injEq] at hE
      obtain ⟨rfl, rfl⟩ := hE
      exact fun ρ ℓ ℓ' τ hc hc' hy hy' => (routeLifted TD f conj s).labels_eq_of_slots I laws hreaders B hB1 act hact
        code hr hrT ρ _ (hcupU _) (LiftedLetters.forcedR_typedReadCup (R₀ := C.datum f conj) I laws hlo hmate hdual
          (C.lo_dual_datum (f := f) (conj := conj)) (TD.lo_dual_datum (f := f) (conj := conj)) hcup hF _ ρ
          (hcupU _)) ℓ ℓ' τ hc hc' hy hy'
  | .cap q, _, E, ps, hE => by
      simp only [CExpr.expandVars, datumExpansionAt, Option.map_some,
        Option.some.injEq, Prod.mk.injEq] at hE
      obtain ⟨rfl, rfl⟩ := hE
      exact fun ρ ℓ ℓ' τ hc hc' hy hy' => (routeLifted TD f conj s).labels_eq_of_slots I laws hreaders B hB1 act hact
        code hr hrT ρ _ (hcapU _) (LiftedLetters.forcedR_typedWordCapAt (R₀ := C.datum f conj) I laws hlo hmate hdual
          (C.lo_dual_datum (f := f) (conj := conj)) (TD.lo_dual_datum (f := f) (conj := conj)) hcap hFc hrailT _ ρ
          (hcapU _)) ℓ ℓ' τ hc hc' hy hy'
  | .occ _, h, _, _, _ => h.elim
  | .read _, h, _, _, _ => h.elim
  | .select _, h, _, _, _ => h.elim
  | .comp _ _, h, _, _, _ => h.elim
  | .tensor _ _, h, _, _, _ => h.elim

end RouteIslandC

end Route

end SymPlGH.Record.Direct
