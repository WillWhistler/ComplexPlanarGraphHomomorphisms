module

public import SymPlGH.Even.Direct.Route.RouteLeafTransfer
public import SymPlGH.Even.Direct.RouteEntry.RouteEntryDomain

/-!
# The domain of an entry at two expressions with one expansion

Lemmas 14.36 and 14.37, read in the labelled frame of Lemma 14.24.

The domain of an entry (`RouteDom`) is read off the kinds of the variables of an expression and the right lifts of its
occurrences. Two compressed expressions with one closed expansion, over word programs whose output permutations are
those of the output words of their expansions, have the same kinds of variables (`varKinds_congr_expand`) and the
same occurrences at the same right lifts (`occLifts_congr_expand`), so they have one domain (`routeDom_congr_expand`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record

variable {n : ℕ} {S : CouponSignature n} (X : CompressedExpansion S) {ws ws' : WordProgram} {c c' : CExpr S}
  {e : OExpr S [] []} {ps : List ℕ} {H : Type} [Group H] (σ : Fin n → H) {outP outP' : CExpr S → H}

/-- **Two compressed expressions with one closed expansion have one domain of an entry** (Lemma 14.36): the kinds of
their variables and the right lifts of their occurrences agree. -/
theorem routeDom_congr_expand
    (houtP : ∀ (g : CExpr S) {E : Σ u v, OExpr S u v} {qs : List ℕ}, CExpr.expandVars X ws g = some (E, qs) →
      outP g = wordPerm σ E.2.1)
    (houtP' : ∀ (g : CExpr S) {E : Σ u v, OExpr S u v} {qs : List ℕ}, CExpr.expandVars X ws' g = some (E, qs) →
      outP' g = wordPerm σ E.2.1)
    (h : CExpr.expandVars X ws c = some (⟨[], [], e⟩, ps)) (h' : CExpr.expandVars X ws' c' = some (⟨[], [], e⟩, ps))
    {d : ℕ} {G : Type} [One G] (readers : Fin n → ℕ) (code : G ↪ Fin d) (natural : Fin S.coupons → H → Prop)
    {y : List (Fin d)} (hd : RouteDom readers code natural outP c y) :
    RouteDom readers code natural outP' c' y := by
  have hv := varKinds_congr_expand X h h'
  obtain ⟨h₁, h₂, h₃⟩ := hd
  refine ⟨hv ▸ h₁, fun j k t hk hy => h₂ j k t (hv ▸ hk) hy, fun j k ρ ho hn => h₃ j k ρ ?_ hn⟩
  rw [occLifts_congr_expand X σ houtP houtP' h h' 1 j]
  exact ho

end SymPlGH.Record.Direct
