module

public import SymPlGH.Even.Direct.Route.RouteCurrentFolds

/-!
# The entries of the table with the island cores are untwisted

Lemmas 14.34 and 14.37 (an old letter takes the lift `λ` to `σ_X λ`; at a gate the permutations of the two words
agree, also for a transport by Lemma 14.24, and for cups and caps by the inverse rule), Section 14 (the test
`d_f = s(V) s(Y)⁻¹` of a coupon), Section 14 (the catalogue of the keys: `d_f = 1` at the rail passages, COPY of
the rails and the transports of currents).

The transport entries of the table of the route are guarded at the currents of the key data
(`RouteKeyData.transportRail`), so every entry of the table with the island cores is forced up to its read layers by
any law that the letter transports through the old letters satisfy **at the currents**, together with the COPY coupons
of the rail letters, the rail coupons, the genuine cups and caps and the closures onto the two rails of a shore
(`routeCoreTable_forcedRBy_cur`; `routeCoreTable_forcedRBy` asks the law of the letter transports at every name).

With the law of untwisted coupons (`RouteUntwisted`) this gives **every entry of the table with the island cores is
untwisted** (`routeCoreTable_untwisted`): under the mate law, when the rail letters do not move the lifts, the closure
coupons are untwisted and the letter transports of the currents through the old letters are untwisted, with no strip
and no chart entry beside the island cores.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Table

variable {L : ExactFieldPresentation} [StarRing L.K] {T : ReplayTable L.K} {κ : RouteKeyData (K := L.K)}
  {dimOf : ℕ → ℕ}

namespace RouteCoupons

variable {C : EvenDatumCore L.K L.complexEmbedding κ.names dimOf} (H : RouteCoupons κ (T := T) C)
  (f : ℂ → L.K) (conj : L.K →+* L.K) (nodup : κ.names.Nodup)
  {good : Fin (C.datum f conj).signature.coupons → Prop}
  (rail : Letter → Bool) (transportLabel : ℕ)
  (stripAt : Bool → (u v : Word) →
    Option (SymPlGH.Evaluation.Odd.Record.Expr (C.datum f conj).signature (u.map C.lo) (v.map C.lo)))
  (chartAt : ℕ → (u v : Word) →
    Option (SymPlGH.Evaluation.Odd.Record.Expr (C.datum f conj).signature (u.map C.lo) (v.map C.lo)))

/-- **Every entry of the list-`1` table of the route is forced by a law up to its read layers** (Lemma 14.34):
when the letter transports through the old letters satisfy the law at the currents of the key data (the running
currents of a transport entry are currents), the COPY coupons of the rail letters satisfy it, and the strip entries
are forced by it. -/
theorem routeTable_forcedRBy_cur
    (trN : ∀ x : Letter, x.1 ∈ T.oldLetters → ∀ M, κ.isCurrent M = true → good (H.tp f conj x M))
    (hone : ∀ j (hj : IsRail (κ := κ) j), good (C.tableCoupon f conj (H.oneIdx j hj)))
    (hdup : ∀ j j' (hj : IsRail (κ := κ) j) (hj' : IsRail (κ := κ) j')
      (hjj : (nameLetterOf (κ := κ) j').1 = (nameLetterOf (κ := κ) j).1),
      good (C.tableCoupon f conj (H.dupIdx j j' hj hj' hjj)))
    (stripForced : ∀ s u v e, stripAt s u v = some e → ForcedRBy good e)
    (l : ℕ) (u v : Word) (e : SymPlGH.Evaluation.Odd.Record.Expr (C.datum f conj).signature (u.map C.lo) (v.map C.lo))
    (he : H.routeTable f conj nodup rail transportLabel stripAt l u v = some e) : ForcedRBy good e := by
  by_cases h1 : l = transportLabel
  · rw [h1] at he
    obtain ⟨Y, N, rfl, rfl, hg, hE⟩ := H.routeTable_transportGuard f conj nodup rail transportLabel stripAt he
    have hF : ForcedRBy good (H.trRead f conj Y N) :=
      forcedRBy_transportRead_cur (Q := fun x => x.1 ∈ T.oldLetters) (P := fun M => κ.isCurrent M = true) trN Y N
        hg.1 fun Y₁ Y₂ h => RouteKeyData.isCurrent_of_transportRail (hg.2 Y₁ Y₂ h)
    have key : ∀ {u' v' : List (Fin (C.datum f conj).letters)} (hu : u' = Y.map C.lo ++ [C.lo (N, false)])
        (hv : v' = C.lo (trW (routeTr κ) Y N, false) :: Y.map C.lo)
        (e' : SymPlGH.Evaluation.Odd.Record.Expr (C.datum f conj).signature u' v'), HEq e' (H.trRead f conj Y N) →
        ForcedRBy good e' := by
      intro u' v' hu hv e' h'
      subst hu hv
      cases h'
      exact hF
    exact key List.map_append rfl e hE
  by_cases h2 : l = T.L.copy
  · subst h2
    simp only [routeTable, h1, ↓reduceIte, copyAt] at he
    by_cases hcp : u = [] ∧ v.all rail = true ∧ ∀ a ∈ v, nameLetterOf (κ := κ) (C.lo a) ∈ κ.railLetters ∧
      (nameLetterOf (κ := κ) (C.lo a)).1 = railName (C := C) v
    · simp only [dite_eq_left hcp] at he
      cases he
      rw [forcedRBy_castSource]
      exact H.forcedRBy_copyRoute f conj nodup hone hdup _ _ _
    · simp only [dite_eq_right hcp] at he
      cases he
  by_cases h3 : l = T.strip false
  · subst h3
    simp only [routeTable, h1, h2, ↓reduceIte] at he
    exact stripForced false u v e he
  by_cases h4 : l = T.strip true
  · subst h4
    simp only [routeTable, h1, h2, h3, ↓reduceIte] at he
    exact stripForced true u v e he
  simp only [routeTable, h1, h2, h3, h4, ↓reduceIte] at he
  cases he

/-- **Every entry of the table with the charts is forced by a law up to its read layers** (Lemma 14.34): the entries
of `routeTable` as in `routeTable_forcedRBy_cur`, and the chart entries when they are. -/
theorem routeChartTable_forcedRBy_cur
    (trN : ∀ x : Letter, x.1 ∈ T.oldLetters → ∀ M, κ.isCurrent M = true → good (H.tp f conj x M))
    (hone : ∀ j (hj : IsRail (κ := κ) j), good (C.tableCoupon f conj (H.oneIdx j hj)))
    (hdup : ∀ j j' (hj : IsRail (κ := κ) j) (hj' : IsRail (κ := κ) j')
      (hjj : (nameLetterOf (κ := κ) j').1 = (nameLetterOf (κ := κ) j).1),
      good (C.tableCoupon f conj (H.dupIdx j j' hj hj' hjj)))
    (stripForced : ∀ s u v e, stripAt s u v = some e → ForcedRBy good e)
    (chartForced : ∀ l u v e, chartAt l u v = some e → ForcedRBy good e)
    (l : ℕ) (u v : Word) (e : SymPlGH.Evaluation.Odd.Record.Expr (C.datum f conj).signature (u.map C.lo) (v.map C.lo))
    (he : H.routeChartTable f conj nodup rail transportLabel stripAt chartAt l u v = some e) : ForcedRBy good e := by
  by_cases h : l ∈ T.charts false ∨ l ∈ T.charts true
  · rw [H.routeChartTable_chart f conj nodup rail transportLabel stripAt chartAt h] at he
    exact chartForced l u v e he
  · rw [H.routeChartTable_of_not f conj nodup rail transportLabel stripAt chartAt h] at he
    exact H.routeTable_forcedRBy_cur f conj nodup rail transportLabel stripAt trN hone hdup stripForced l u v e he

variable {rotIdx : Bool → Letter → Fin C.coupons}
  {rotIn : ∀ sh z, (C.couponWords (rotIdx sh z)).1.map C.lo = [C.lo z, C.lo (T.L.strand sh, true)]}
  {rotOut : ∀ sh z, (C.couponWords (rotIdx sh z)).2.map C.lo = [C.lo (T.L.strand sh, true), C.lo z]}
  {line : Fin (C.datum f conj).letters → Bool} {ℓ₀ : Fin (C.datum f conj).letters} {lab : IslandShape → ℕ}

/-- **Every entry of the table with the island cores is forced by a law up to its read layers**
(Lemmas 14.34 and 14.37), the letter transports satisfying the law at the currents of the key data: the island core
entries as in `coreAt_forcedRBy_rails`, every other entry as in `routeChartTable_forcedRBy_cur`. -/
theorem routeCoreTable_forcedRBy_cur (hcup : ∀ b, good (datumCup (C.datum f conj) b))
    (hcap : ∀ b, good (datumCap (C.datum f conj) b)) (hrot : ∀ sh z, good (C.tableCoupon f conj (rotIdx sh z)))
    (hone : ∀ j (hj : IsRail (κ := κ) j), good (C.tableCoupon f conj (H.oneIdx j hj)))
    (hdup : ∀ j j' (hj : IsRail (κ := κ) j) (hj' : IsRail (κ := κ) j')
      (hjj : (nameLetterOf (κ := κ) j').1 = (nameLetterOf (κ := κ) j).1),
      good (C.tableCoupon f conj (H.dupIdx j j' hj hj' hjj)))
    (hcl : ∀ sh ch u v (h : CouponKey.occ (lab (.cl (T.L.strand sh) 0 ch)) u v ∈ κ.keys (T := T)),
      v = [(T.L.strand sh, true), (T.L.strand sh, false)] → good (C.tableCoupon f conj (H.idx _ h)))
    (trN : ∀ x : Letter, x.1 ∈ T.oldLetters → ∀ M, κ.isCurrent M = true → good (H.tp f conj x M))
    (stripForced : ∀ s u v e, stripAt s u v = some e → ForcedRBy good e)
    (chartForced : ∀ l u v e, chartAt l u v = some e → ForcedRBy good e)
    (l : ℕ) (u v : Word) (e : OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo))
    (he : H.routeCoreTable f conj nodup chartAt (slAtOf C f conj nodup T rotIdx rotIn rotOut line ℓ₀)
      (dlAtOf C f conj T rotIdx rotIn rotOut) (H.clAtOf f conj lab) rail transportLabel stripAt (routeCoreOf T lab) l u
      v = some e) : ForcedRBy good e := by
  cases hk : routeCoreOf T lab l with
  | some k =>
      rw [H.routeCoreTable_of_some f conj nodup chartAt _ _ _ rail transportLabel stripAt _ hk] at he
      exact H.coreAt_forcedRBy_rails f conj nodup hcup hcap hrot hone hdup hcl k u v e he
  | none =>
      rw [H.routeCoreTable_of_none f conj nodup chartAt _ _ _ rail transportLabel stripAt _ hk] at he
      exact H.routeChartTable_forcedRBy_cur f conj nodup rail transportLabel stripAt chartAt trN hone hdup stripForced
        chartForced l u v e he

/-! ## The untwisted entries -/

variable {V : Type} [Fintype V] [DecidableEq V]
  {TD : EvenDatumCore L.K L.complexEmbedding (typedNames V κ.names) (typedDimOf dimOf)} {s : Letter → Equiv.Perm V}

/-- **Every entry of the table with the island cores is untwisted** (Lemmas 14.34 and 14.37): under the mate law,
when the rail letters do not move the lifts, the closures onto the two rails of a shore are untwisted and the letter
transports of the currents of the key data through the old letters are untwisted, with no strip and no chart entry
beside the island cores. -/
theorem routeCoreTable_untwisted (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹)
    (hrail : ∀ x ∈ κ.railLetters, s x = 1)
    (hA : ∀ sh, (routeLifted TD f conj s).σ (C.lo (T.L.strand sh, true)) = 1)
    (clU : ∀ sh ch u v (h : CouponKey.occ (lab (.cl (T.L.strand sh) 0 ch)) u v ∈ κ.keys (T := T)),
      v = [(T.L.strand sh, true), (T.L.strand sh, false)] →
        RouteUntwisted TD C f conj s (C.tableCoupon f conj (H.idx _ h)))
    (trU : ∀ x : Letter, x.1 ∈ T.oldLetters → ∀ M, κ.isCurrent M = true →
      RouteUntwisted TD C f conj s (H.tp f conj x M))
    (hstrip : ∀ sh u v, stripAt sh u v = none) (hchart : ∀ l u v, chartAt l u v = none)
    (l : ℕ) (u v : Word) (e : OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo))
    (he : H.routeCoreTable f conj nodup chartAt (slAtOf C f conj nodup T rotIdx rotIn rotOut line ℓ₀)
      (dlAtOf C f conj T rotIdx rotIn rotOut) (H.clAtOf f conj lab) rail transportLabel stripAt (routeCoreOf T lab) l u
      v = some e) : Expr.Untwisted (routeLifted TD f conj s).σ e :=
  untwisted_of_forcedRBy (good := RouteUntwisted TD C f conj s) (fun _ h => h) e
    (H.routeCoreTable_forcedRBy_cur f conj nodup rail transportLabel stripAt chartAt (routeUntwisted_cup mate)
      (routeUntwisted_cap mate) (fun sh z => routeUntwisted_rail (rotIn sh) (rotOut sh) (hA sh) z)
      (routeUntwisted_one H nodup hrail) (routeUntwisted_dup H nodup hrail) clU trU
      (fun sh u v e h => by rw [hstrip] at h; cases h) (fun l' u v e h => by rw [hchart] at h; cases h) l u v e he)

end RouteCoupons

end Table

end SymPlGH.Record.Direct
