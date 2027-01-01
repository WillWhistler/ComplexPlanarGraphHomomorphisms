module

public import SymPlGH.Even.Direct.RouteCore.RouteCoreWtDiag

/-!
# The diagonal of a word subdivision from the turns of its strip coupon

See Lemmas 14.32 and 14.36, with Lemma 14.34 (the turns of the oracle at the word nodes).

The readers of the far and the dual letters of a word subdivision are reader slots of the entry of its strip coupon: the
`k`-th far reader is the `k`-th reader slot and the `k`-th dual reader from the outside the `(2m - 1 - k)`-th, `m` the
length of the word (`stripFarPos`, `stripDualPos`). The word coordinates of the subdivision begin with the word
coordinates of its strip coupon, which are the reader slots of its entry, so the readers of the letters are the word
coordinates `k` and `2m - 1 - k` (`strip_wordCoords_far`, `strip_wordCoords_dual`). Where the labels of the node agree
with a code list at the word coordinates, and the codes at `k` and `2m - 1 - k` of its part at the strip coupon exist
and agree, the diagonal holds (`RouteStripRows.stripDiag_of_coupon`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen SymPlGH.Statement
open PlanarCounting.Statement (ExactFieldPresentation)

section Coords

variable {n : ℕ} {S : CouponSignature n} {X : CompressedExpansion S} {ws : WordProgram}
  {wp : CExpr S → List ℕ}

/-- **The word coordinates of a word subdivision begin with the reader slots of its strip coupon**, and so do the reader
slots of its expansion: at an index below the reader slots of the entry, both are the reader slot moved by one. -/
theorem strip_wordCoords_readSlots {l : ℕ} {a b w₁ w₂ : ℕ × Bool} {Cc : CExpr S} {E : Σ u v, OExpr S u v}
    {ps : List ℕ}
    (hE : CExpr.expandVars X ws (.comp (.table l a b) (.tensor (.identity w₁) (.tensor Cc (.identity w₂)))) =
      some (E, ps))
    (hwpT : ∀ e, X.table l (portWordAt ws a) (portWordAt ws b) = some e → wp (.table l a b) = readSlots e)
    {i : ℕ} (hi : i < (wp (.table l a b)).length) :
    ∃ p, (wordCoords ws X wp (.comp (.table l a b) (.tensor (.identity w₁) (.tensor Cc (.identity w₂)))))[i]? =
        some p ∧ (readSlots E.2.2)[i]? = some p := by
  obtain ⟨u, v, w, e, e', pf, pg, hf, -, rfl, -⟩ := expandVars_comp_inv hE
  obtain ⟨e₀, he₀, hEe, -, -⟩ := expandVars_table_size hf
  have hwp := hwpT e₀ he₀
  have hee : readSlots e = readSlots e₀ := by
    have h1 : (⟨u, v, e⟩ : Σ u v, OExpr S u v) = ⟨_, _, e₀⟩ := hEe
    cases h1
    rfl
  have hlt : i < (readSlots e).length := by rw [hee, ← hwp]; exact hi
  refine ⟨(readSlots e)[i] + 1, ?_, ?_⟩
  · simp only [wordCoords, hwp, ← hee]
    rw [List.getElem?_append_left (by simpa using hlt)]
    simp [hlt]
  · simp only [readSlots]
    rw [List.getElem?_append_left (by simpa using hlt)]
    simp [hlt]

end Coords

section Diag

variable {R : Type} [Fintype R] [DecidableEq R] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ}
  {C : EvenDatumCore K' e (typedNames R names) (typedDimOf dimOf)} {L : ExactFieldPresentation} {f : ℂ → L.K}
  {conj : L.K →+* L.K} {s : Letter → Equiv.Perm R} {laws : (C.datum f conj).Laws} {q : ℕ}
  {CL : RecordCodeLegs (C.datum f conj) laws q} {C₀ : EvenDatumCore K' e names dimOf}
  {A : Equiv.Perm R → Matrix (C.datum f conj).Reg (C.datum f conj).Reg L.K}
  {act : Equiv.Perm R → (C.datum f conj).Perms → (C.datum f conj).Perms}
  {readers : Fin (2 * names.length) → ℕ}
  {hreaders : ∀ l a, (C.datum f conj).readerCount ((routeLifted C f conj s).lo l a) = readers a}
  {d : ℕ} {code : (C.datum f conj).Perms ↪ Fin d} {hr : ∀ a, readers a ≤ d}
  {K : LoopCaps (C.datum f conj) laws (routeLifted C f conj s) (routeSignatureM C₀ f conj) (routeMatM C₀ f conj) A}
  {M : MoritaLines (C.datum f conj) laws} {hsize : ∀ b, 0 < M.size b} {ML : MultLines M hsize}
  {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} {d' : ℕ}
  {mv : (C.datum f conj).Perms → Equiv.Perm R → TSel readers → TSel readers}
  {N : ℕ} {Wk : CoreWalk (C.datum f conj) (routeSignatureM C₀ f conj) (Equiv.Perm R) d' mv (Fin N → Fin q)}
  {Ev : CoreEval Wk M hsize Λ val}
  {ok : Equiv.Perm R → Fin M.blocks → Prop} {D : (Fin N → Fin q) → Prop} {op : Fin q → Fin q → Fin q → Fin q}

/-- **The diagonal of a word subdivision holds where the turns of its strip coupon are paired**
(Lemmas 14.32 and 14.36):
when the node of the rows is the expansion of the subdivision, the word coordinates of its strip coupon are the reader
slots of the entry, the labels of the node agree with a code list `yv z` at the word coordinates, the list begins with a
part `τ` of the length of the word coordinates of the strip coupon whose codes at `k` and `2m - 1 - k` exist and agree
(`m` the length of the word), the diagonal holds on the domain. -/
theorem RouteStripRows.stripDiag_of_coupon (hA : TwistLaws (C.datum f conj) A act)
    {far dualL : Fin (2 * names.length) → Fin (2 * names.length)}
    {nextPort : Fin (2 * names.length) → List (Fin (2 * names.length)) → List (Fin (2 * names.length))}
    {gate : ∀ (a : Fin (2 * names.length)) (Q : List (Fin (2 * names.length))),
      SymPlGH.Evaluation.Odd.Record.Expr (routeSignatureM C₀ f conj) Q ([far a] ++ (nextPort a Q ++ [dualL a]))}
    {couponOutL : Equiv.Perm R → Fin (routeSignatureM C₀ f conj).coupons → (C.datum f conj).Perms → TSel readers →
      TSel readers}
    {good : Fin (2 * names.length) → List (Fin (2 * names.length)) → Prop}
    {stripLen : CoreVisit.Of Wk → ℕ} {w : CoreVisit.Of Wk}
    {Rw : RouteVisitRows C f conj s laws CL C₀ A act readers hreaders code hr K ML Wk Ev ok D op id w}
    {Rc : RouteVisitRows C f conj s laws CL C₀ A act readers hreaders code hr K ML Wk Ev ok D op id
      (stripChildOf Wk w)}
    (h : RouteStripRows C f conj s laws CL C₀ A act readers hreaders code hr K ML Wk Ev ok D op id far dualL
      nextPort gate couponOutL good stripLen w Rw Rc)
    (couponLetters : ∀ ρ k g (tu : TSel readers), tu.letters = (routeSignatureM C₀ f conj).input k →
      (couponOutL ρ k g tu).letters = (routeSignatureM C₀ f conj).output k)
    (hgR : ∀ a Q, readSlots (gate a Q) = []) (hr₁ : ∀ a, readers a ≤ d')
    {X : CompressedExpansion (routeSignatureM C₀ f conj)} {wp : CExpr (routeSignatureM C₀ f conj) → List ℕ}
    {l : ℕ} {a b w₁ w₂ : ℕ × Bool} {Cc : CExpr (routeSignatureM C₀ f conj)}
    {E : Σ u v, OExpr (routeSignatureM C₀ f conj) u v} {ps : List ℕ}
    (hE : CExpr.expandVars X Wk.ws (.comp (.table l a b) (.tensor (.identity w₁) (.tensor Cc (.identity w₂)))) =
      some (E, ps))
    (hu : Rw.u = E.1) (hv : Rw.v = E.2.1) (heN : HEq Rw.eN E.2.2)
    (hwpT : ∀ e, X.table l (portWordAt Wk.ws a) (portWordAt Wk.ws b) = some e → wp (.table l a b) = readSlots e)
    (yv : (Fin N → Fin q) → List (Fin d'))
    (hy : ∀ z, D z → Agrees Wk.code hr₁ Rw.eN (Rw.ℓ₀ z)
      (wordCoords Wk.ws X wp (.comp (.table l a b) (.tensor (.identity w₁) (.tensor Cc (.identity w₂))))) (yv z))
    (hyv : ∀ z, D z → ∃ τ rest, yv z = τ ++ rest ∧ τ.length = (wp (.table l a b)).length ∧
      ∀ k < stripLen w, ∃ t, τ[k]? = some t ∧ τ[2 * stripLen w - 1 - k]? = some t)
    (z : Fin N → Fin q) (hz : D z) :
    stripDiag s hreaders Wk id stripLen w z := by
  have hrs : readSlots Rw.eN = readSlots E.2.2 := by
    have key : ∀ {u u' v v' : List (Fin (2 * names.length))} (x : OExpr (routeSignatureM C₀ f conj) u v)
        (x' : OExpr (routeSignatureM C₀ f conj) u' v'), u = u' → v = v' → HEq x x' → readSlots x = readSlots x' := by
      intro u u' v v' x x' hu' hv' hx
      subst hu' hv'
      cases hx
      rfl
    exact key _ _ hu hv heN
  by_cases hm : stripLen w = 0
  · unfold stripDiag
    intro p hp
    simp [hm] at hp
  -- the strip coupon has at least `2m` word coordinates, at any tuple of the domain
  obtain ⟨τ, -, -, hτ, hpair⟩ := hyv z hz
  have hcoord : ∀ i < 2 * stripLen w, ∃ p,
      (wordCoords Wk.ws X wp (.comp (.table l a b) (.tensor (.identity w₁) (.tensor Cc (.identity w₂)))))[i]? =
        some p ∧ (readSlots Rw.eN)[i]? = some p := by
    intro i hi
    have hlt : i < τ.length := by
      rcases Nat.lt_or_ge i (stripLen w) with h₁ | h₁
      · obtain ⟨t, ht, -⟩ := hpair i h₁
        exact (List.getElem?_eq_some_iff.mp ht).1
      · obtain ⟨t, -, ht⟩ := hpair (2 * stripLen w - 1 - i) (by omega)
        have := (List.getElem?_eq_some_iff.mp ht).1
        rwa [show 2 * stripLen w - 1 - (2 * stripLen w - 1 - i) = i by omega] at this
    rw [hrs]
    exact strip_wordCoords_readSlots hE hwpT (hτ ▸ hlt)
  refine RouteStripRows.stripDiag_of_turns hA h couponLetters hgR hr₁ _ yv hy (fun k hk => ?_) (fun k hk => ?_)
    (fun z' hz' k hk => ?_) z hz
  · obtain ⟨p, h₁, h₂⟩ := hcoord k (by omega)
    rw [h₁, stripFarPos, h₂, Option.getD_some]
  · obtain ⟨p, h₁, h₂⟩ := hcoord (2 * stripLen w - 1 - k) (by omega)
    rw [h₁, stripDualPos, h₂, Option.getD_some]
  · obtain ⟨τ', rest', hyz, -, hpair'⟩ := hyv z' hz'
    obtain ⟨t, h₁, h₂⟩ := hpair' k hk
    rw [hyz, List.getElem?_append_left (List.getElem?_eq_some_iff.mp h₁).1,
      List.getElem?_append_left (List.getElem?_eq_some_iff.mp h₂).1, h₁, h₂]

end Diag

end SymPlGH.Record.Direct
