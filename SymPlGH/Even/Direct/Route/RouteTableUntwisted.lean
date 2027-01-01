module

public import SymPlGH.Even.Direct.RouteCore.RouteCoreUntwisted
public import SymPlGH.Even.Direct.Route.RouteIslandAdapter
public import SymPlGH.Even.Direct.Typed.TypedRouteSums

/-!
# Every word node of the route is untwisted at the typed letters

See the proof of Theorem 14.1 with Lemmas 14.34, 14.37 and 14.13, and Lemma 14.24 (a carry permutes the
variants; a current, a rail, the host and a reading code have
permutation one; for a genuine dual the permutation is the inverse; at a gate the permutations of the two words
agree, also for a transport, and for cups and caps by the inverse rule; the test `d_f = 1` on the
catalogue of the keys).

At the route, with the permutations of the variants by the letters of the table (`tablePerm`), every entry of the table
of the table side of the route (`routeTableSide`) is untwisted (`routeTableSide_untwisted`): its coupons have input and
output words of one permutation of the typed names. This is the field `untwisted` of the data of the labelled record
route at the route. The ingredients:

* the genuine cups and caps by the mate law (`tablePerm_dual`);
* the rail passages, the unit states and duplications of COPY of the rail letters, since the letters of the two strands
  are no old letters (`tablePerm_of_not_old`);
* the closures `[Mᵛ] → [Aᵛ, A]` of the charts of the bank currents (`routeClosure_untwisted`): the dual of a bank
  current and the rails do not move the lifts;
* the letter transports of the currents of the route, the bank letters, through the old letters (`routeTp_untwisted`):
  a bank current and its transport, again a bank current, do not move the lifts (Lemma 14.24:
  `s(x) s(N) s(x)⁻¹ s(M)⁻¹ = 1` for currents `M`, `N`). The transport entries of the table run through currents only
  (`RouteKeyData.transportRail`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
open PlanarCounting.Statement (ExactFieldPresentation)

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping)

/-- **The currents of the route are its bank letters** (Section 14). -/
theorem routeKeyData_isCurrent (M : ℕ) :
    (routeKeyData X R).isCurrent M = decide (M ∈ (routeLetters X).bankLetterList) := rfl

/-- A bank letter is a name of the route. -/
theorem routeBank_name {M : ℕ} (hM : M ∈ (routeLetters X).bankLetterList) : M ∈ (routeKeyData X R).names := by
  obtain ⟨s, A, rfl⟩ := (routeLetters X).mem_bankLetterList.mp hM
  exact routeNames_old X R _ ((routeLetters X).bankKey_mem s A)

variable {f : ℂ → (routeLetters X).K.K} {conj : (routeLetters X).K.K →+* (routeLetters X).K.K}

/-- **The rails of the route do not move the lifts** (Lemma 14.24). -/
theorem routeStrand_σ (sh : Bool) (o : Bool) :
    (routeLifted (routeTD X R) f conj (tablePerm D DL DR C X.fixed X.finite)).σ
      ((routeDatumAt X R).lo ((routeTable X R).L.strand sh, o)) = 1 := by
  rw [routeLifted_σ_lo (routeStrand_names X R sh).1]
  exact tablePerm_of_not_old X (routeStrand_names X R sh).2 o

/-- **The closures of the charts of the route are untwisted** (Lemmas 14.24 and 14.37): a closure key on the strand of
a shore with the two rails of that strand as output is the closure `[Mᵛ] → [Aᵛ, A]` of a current `M` of the bank
(`routeClosure_key`), and the dual of a bank current and the rails do not move the lifts. -/
theorem routeClosure_untwisted {s : Bool} {ch : ℕ} {u v : Word}
    (h : CouponKey.occ ((routeTable X R).islandLabel (.cl ((routeTable X R).L.strand s) 0 ch)) u v ∈
      (routeKeyData X R).keys (T := routeTable X R))
    (hv : v = [((routeTable X R).L.strand s, true), ((routeTable X R).L.strand s, false)]) :
    RouteUntwisted (κ := routeKeyData X R) (routeTD X R) (routeDatumAt X R) f conj
      (tablePerm D DL DR C X.fixed X.finite)
      ((routeDatumAt X R).tableCoupon f conj ((routeCouponsAt X R).idx _ h)) := by
  obtain ⟨M, rfl, -⟩ := routeClosure_key X R h hv
  subst hv
  have hNo : (routeLetters X).bankN s M ∈ (routeLetters X).oldLetters := (routeLetters X).bankKey_mem s M
  refine routeUntwisted_idx (routeCouponsAt X R) h ?_ ?_
  · intro a ha
    change a ∈ [((routeLetters X).bankN s M, true)] at ha
    rw [List.mem_singleton] at ha
    subst ha
    rw [routeLifted_σ_lo (routeNames_old X R _ hNo),
      show ((routeLetters X).bankN s M, true) =
        (((routeLetters X).bankN s M, false).1, !((routeLetters X).bankN s M, false).2) from rfl,
      tablePerm_dual, EvenTableLetters.tablePerm_bank X.fixed X.finite s _ ⟨M, rfl⟩, inv_one]
  · intro a ha
    change a ∈ [((routeTable X R).L.strand s, true), ((routeTable X R).L.strand s, false)] at ha
    rcases List.mem_pair.mp ha with rfl | rfl
    · exact routeStrand_σ X R s true
    · exact routeStrand_σ X R s false

/-- **The letter transports of the currents of the route through the old letters are untwisted**
(Section 14 and Lemma 14.24): a current of the route is a bank letter, its transport through a
letter is again a bank letter, and bank
letters do not move the lifts. -/
theorem routeTp_untwisted (x : Letter) (M : ℕ) (hM : (routeKeyData X R).isCurrent M = true) :
    RouteUntwisted (κ := routeKeyData X R) (routeTD X R) (routeDatumAt X R) f conj
      (tablePerm D DL DR C X.fixed X.finite) ((routeCouponsAt X R).tp f conj x M) := by
  rw [routeKeyData_isCurrent, decide_eq_true_iff] at hM
  have hN := routeCur_closed X R M hM x
  refine routeUntwisted_tp (routeCouponsAt X R) ?_ ?_
  · rw [routeLifted_σ_lo (routeBank_name X R hM)]
    exact (routeLetters X).tablePerm_bankLetter X.fixed X.finite hM
  · rw [routeLifted_σ_lo (routeBank_name X R hN)]
    exact (routeLetters X).tablePerm_bankLetter X.fixed X.finite hN

/-- **Every word node of the route is untwisted at the typed letters** (Section 14, Theorem 14.1 and
Lemmas 14.24, 14.34 and 14.37): every entry of the table of the table side of the route has input
and output words of one
permutation of the typed names, at the permutations of the variants by the letters of the table. -/
theorem routeTableSide_untwisted :
    ∀ (l : ℕ) (u v : Word)
      (e' : OExpr ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K)).signature (u.map (routeDatumAt X (routeTyping X)).lo)
        (v.map (routeDatumAt X (routeTyping X)).lo)),
      (routeTableSide X).table l u v = some e' →
        SymPlGH.Evaluation.Odd.Record.Expr.Untwisted
          (routeLifted (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
            (tablePerm D DL DR C X.fixed X.finite)).σ e' :=
  fun l u v e' he => RouteCoupons.routeCoreTable_untwisted (routeCouponsAt X (routeTyping X))
    (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routeNames_nodup X (routeTyping X))
    (routeRail X) (routeTable X (routeTyping X)).transportLabel
    (routeStripAt X (routeTyping X) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K))
    (routeChartAt X (routeTyping X) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K))
    (rotIdx := routeRotIdx X (routeTyping X)) (rotIn := route_rot_in X (routeTyping X))
    (rotOut := route_rot_out X (routeTyping X)) (line := routeLine X (routeTyping X))
    (ℓ₀ := (routeDatumAt X (routeTyping X)).lo ((routeTable X (routeTyping X)).L.host, false))
    (lab := (routeTable X (routeTyping X)).islandLabel) (tablePerm_dual D DL DR C X.fixed X.finite)
    (routeRail_tablePerm X (routeTyping X)) (fun sh => routeStrand_σ X (routeTyping X) sh true)
    (fun _ _ _ _ h hv => routeClosure_untwisted X (routeTyping X) h hv)
    (fun x _ M hM => routeTp_untwisted X (routeTyping X) x M hM) (fun _ _ _ => rfl) (fun _ _ _ => rfl) l u v e' he

end Route

end SymPlGH.Record.Direct
