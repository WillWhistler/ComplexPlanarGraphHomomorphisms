module

public import SymPlGH.Even.Direct.Route.RouteTDReaders
public import SymPlGH.Even.Direct.RouteCore.RouteCoreTyped
public import SymPlGH.Even.Direct.StateTransportTyped
public import SymPlGH.Even.Direct.Route.RouteTypedLift
public import SymPlGH.Even.Direct.Route.RouteDatumFacts

/-!
# The currents of the transports of the route have permutation one

For Lemma 14.24: a current on either shore, including a pad or field current on a nonconstant path,
has permutation one (the transport `.trans x M`: `s(x) s(N) s(x)⁻¹ s(M)⁻¹ = 1` for currents `M`, `N`), and the lift
at the full bounded current before a letter and after it agree, since `σ_P = σ_Q = 1`.

At the lifted letters of the route a bank current has permutation one in both orientations
(`routeLifted_σ_bankLetter`). The typed current of a state is the typed letter of a bank current at the lift of the
state, so its untyped letter has permutation one (`routeLifted_σ_stateCl`); in particular so does the new current
`trW tr Y N` of every transport of a word `Y` (`routeLifted_σ_stateCl_trW`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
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
  (R : RouteTyping) (f : ℂ → (routeLetters X).K.K) (conj : (routeLetters X).K.K →+* (routeLetters X).K.K)

/-- **A bank current of the route has permutation one at the lifted letters of the route**, in both orientations
Lemma 14.24. -/
theorem routeLifted_σ_bankLetter {m : ℕ} (hm : m ∈ (routeLetters X).bankLetterList) (b : Bool) :
    (routeLifted (routeTD X R) f conj (tablePerm D DL DR C X.fixed X.finite)).σ ((routeDatumAt X R).lo (m, b)) = 1 := by
  have hmn : m ∈ (routeKeyData X R).names := routeNames_old X R _ (routeBankLetter_old X R hm)
  rw [routeLifted_σ_lo (TD := routeTD X R) (C := routeDatumAt X R) (f := f) (conj := conj) (a := (m, b)) hmn]
  cases b
  · exact (routeLetters X).tablePerm_bankLetter X.fixed X.finite hm
  · have h := tablePerm_dual D DL DR C X.fixed X.finite (m, false)
    simp only [Bool.not_false] at h
    rw [h, (routeLetters X).tablePerm_bankLetter X.fixed X.finite hm, inv_one]

/-- **The typed current of a state of the route has an untyped letter of permutation one** (Lemma 14.24): it
is the typed letter of a bank current at the lift of the state. -/
theorem routeLifted_σ_stateCl {m₀ : ℕ} (hm₀ : m₀ ∈ (routeLetters X).bankLetterList) (N : ℕ) :
    (routeLifted (routeTD X R) f conj (tablePerm D DL DR C X.fixed X.finite)).σ
      (routeUntyped X R (stateCl (routeTD X R) (tablePerm D DL DR C X.fixed X.finite)
        (· ∈ (routeLetters X).bankLetterList) m₀ N)) = 1 := by
  have hM : stateCur (· ∈ (routeLetters X).bankLetterList) m₀ N ∈ (routeLetters X).bankLetterList :=
    cur_stateCur (cur := (· ∈ (routeLetters X).bankLetterList)) hm₀ N
  have hMn : stateCur (· ∈ (routeLetters X).bankLetterList) m₀ N ∈ (routeKeyData X R).names :=
    routeNames_old X R _ (routeBankLetter_old X R hM)
  have hlo : stateCl (routeTD X R) (tablePerm D DL DR C X.fixed X.finite) (· ∈ (routeLetters X).bankLetterList) m₀ N =
      (routeLifted (routeTD X R) f conj (tablePerm D DL DR C X.fixed X.finite)).lo
        (stateLift (ClassVariant D DL DR C) N)
        ((routeDatumAt X R).lo (stateCur (· ∈ (routeLetters X).bankLetterList) m₀ N, false)) := by
    change (routeTD X R).lo (typedLetter (tablePerm D DL DR C X.fixed X.finite)
        (canonLetter (routeKeyData X R).names (stateCur (· ∈ (routeLetters X).bankLetterList) m₀ N, false))
        (stateLift (ClassVariant D DL DR C) N)) =
      (routeTD X R).lo (typedLetter (tablePerm D DL DR C X.fixed X.finite)
        (untypedLetter ((routeDatumAt X R).lo (stateCur (· ∈ (routeLetters X).bankLetterList) m₀ N, false)))
        (stateLift (ClassVariant D DL DR C) N))
    rw [untypedLetter_lo (routeDatumAt X R) (x := (stateCur (· ∈ (routeLetters X).bankLetterList) m₀ N, false)) hMn,
      show canonLetter (routeKeyData X R).names (stateCur (· ∈ (routeLetters X).bankLetterList) m₀ N, false) =
        (stateCur (· ∈ (routeLetters X).bankLetterList) m₀ N, false) from Prod.ext (canonName_of_mem hMn) rfl]
  rw [hlo, routeUntyped_lo X R f conj (tablePerm D DL DR C X.fixed X.finite)]
  exact routeLifted_σ_bankLetter X R f conj hM false

/-- **The new current of every transport of the route has an untyped letter of permutation one** (Lemma 14.24):
the typed current of the state `trW tr Y N` reached through the travelling word `Y`. -/
theorem routeLifted_σ_stateCl_trW {m₀ : ℕ} (hm₀ : m₀ ∈ (routeLetters X).bankLetterList) (tr : Letter → ℕ → ℕ)
    (Y : Word) (N : ℕ) :
    (routeLifted (routeTD X R) f conj (tablePerm D DL DR C X.fixed X.finite)).σ
      (routeUntyped X R (stateCl (routeTD X R) (tablePerm D DL DR C X.fixed X.finite)
        (· ∈ (routeLetters X).bankLetterList) m₀ (trW tr Y N))) = 1 :=
  routeLifted_σ_stateCl X R f conj hm₀ (trW tr Y N)

end Route

end SymPlGH.Record.Direct
