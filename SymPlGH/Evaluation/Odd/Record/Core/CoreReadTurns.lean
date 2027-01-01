module

public import SymPlGH.Even.Direct.RouteCore.RouteCoreEval
public import SymPlGH.Evaluation.Odd.Record.Core.CoreSegAssembly
/-!
# The tables of the probe evaluator of a core at selection algebras of the tuples, and the turn tuples of the readings

Lemma 14.37 (the transition tables) and Lemma 14.36 (the supports: at an island coefficient), read in the labelled
frame of Section 14.

* When the handles of the local maps and of the leaves of the probe evaluator of a core are the keyed handles at the
  lifts at an oracle over a selection algebra of each tuple of the domain, its tables at the values of the readings
  are `coreLTL`, `corePTL`, with the turn tuples of the oracles (`coreEvalTables_keyedZ`).
* The places and the shapes of the readings of a core read the turn tuples only at the leaves and the local composites
  reached by the walk of the core: turn tuples agreeing there give the same places and shapes
  (`CoreReadPlaces.congr_turns`, `CoreReadShapes.congr_turns`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CompressedExpansion OExpr WordProgram)

section LocalTest

variable {n : ℕ} {S : CouponSignature n}

/-- **The local test with the closures among the local labels is the local test.** -/
theorem isLocalC_or_self (closeL localL : ℕ → Bool) :
    isLocalC (S := S) closeL (fun l => closeL l || localL l) = isLocalC closeL localL := by
  funext c
  cases c with
  | table l s t =>
    simp only [isLocalC]
    cases closeL l <;> rfl
  | _ => rfl

end LocalTest

section KeyedZ

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] {readers : Fin n → ℕ} {d : ℕ}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))} {N q : ℕ}

/-- **The tables of the probe evaluator of a core are those of its keyed handles, at a selection algebra of each
tuple** (Lemma 14.37, Lemma 14.36; Section 14): when the evaluator tests the local maps and
the word subdivisions by the labels and its handles of the local maps and of the leaves at a tuple are the keyed
handles at the lifts at the oracle of the tuple over its selection algebra, its tables at the values of the readings
are `coreLTL`, `corePTL`, with the turn tuples of the oracles. -/
theorem coreEvalTables_keyedZ (Wk : CoreWalk R S H d mv (Fin N → Fin q)) (Ev : CoreEval Wk M hsize Λ val)
    (D : (Fin N → Fin q) → Prop) (closeL localL stripL leafL : ℕ → Bool)
    (hr : ∀ a, R.readerCount a ≤ d) (hrL : ∀ a, readers a ≤ d) (wp : CExpr S → List ℕ)
    (A : (Fin N → Fin q) → SelAlg R) (X : CompressedExpansion S) (wt : Λ → ℕ)
    (Cons : H → ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels R.Perms readers e → Prop) (lift : Fin n → H)
    (ty : List (Fin n) → H → List (Fin R.letters))
    (prowL : H → ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels R.Perms readers e → R.Perms → H →
      ∀ tv : List (Σ a : Fin n, Fin (readers a)), tv.map Sigma.fst = v → Fin M.blocks → M.PRow)
    (lmatL : H → ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels R.Perms readers e → R.Perms → H → M.LMat)
    (O : (z : Fin N → Fin q) → ℕ → (A z).Sel) (KT : ℕ)
    (hEvL : Ev.isLocal = isLocalC closeL localL) (hEvS : Ev.isStripP = isStripC stripL)
    (hLH : ∀ z, Ev.LH z = localHKL Wk.code hr hrL Wk.ws wp (A z) Ev.P X (O z) wt Cons lift ty lmatL)
    (hPH : ∀ z, Ev.PH z = leafHKL Wk.code hr hrL Wk.ws wp (A z) Ev.P X (O z) wt Cons (Wk.AL z) prowL KT) :
    CoreEvalTables Wk Ev D closeL localL stripL leafL (fun c off _ z => oracleTurns hr (A z) (O z) c off)
      (fun c off _ z => oracleTurnsK hr (A z) (O z) KT c off)
      (coreLTL Wk.code hrL Wk.ws wp Ev.P X wt Cons lift ty lmatL (coreTwistOf Wk.code))
      (corePTL Wk.code hrL Wk.ws wp Ev.P X wt Cons prowL (coreTwistOf Wk.code)) where
  hEvL := hEvL
  hEvS := hEvS
  hleaf c h := by
    rw [hEvL, hEvS]
    exact probeLeaf_of_coreKind h
  hLH z _ c ys off ρ h s _ hys := by
    rw [hLH z]
    exact localHKL_eq_coreLTL Wk.code hr hrL Wk.ws wp (A z) Ev.P X wt Cons lift ty lmatL (coreTwistOf_code Wk.code)
      (O z) c ys off ρ h s hys
  hPH z _ c ys off ρ h s sv col _ hys := by
    rw [hPH z]
    exact leafHKL_eq_corePTL Wk.code hr hrL Wk.ws wp (A z) Ev.P X wt Cons (Wk.AL z) prowL (coreTwistOf_code Wk.code)
      (O z) KT c ys off ρ h s sv col hys

end KeyedZ

section Turns

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] {readers : Fin n → ℕ} {d : ℕ}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))} {N q : ℕ}
  {Wk : CoreWalk R S H d mv (Fin N → Fin q)} {Ev : CoreEval Wk M hsize Λ val}
  {ok : H → Fin M.blocks → Prop} {D : (Fin N → Fin q) → Prop} {localL stripL leafL : ℕ → Bool} {nC : ℕ}
  {carries : Fin S.coupons → Bool} {turnsL turnsProgram turnsL' turnsP' : CExpr S → ℕ → H → (Fin N → Fin q) → List (Fin d)}

/-- **The places of the readings of a core depend on the turn tuples only at its reached leaves and local
composites.** -/
theorem CoreReadPlaces.congr_turns {Δ Θ : Type} {r Kmax Omax : ℕ} {ξ : ℕ → CoreShape Kmax Omax} {posR : ℕ → ℕ}
    {posD : ℕ → Fin M.blocks → ℕ} {tokOfBlock : ℕ → ℕ} {readL : List Δ} {valsR : Δ → List (Fin r)}
    {labR : Δ → (Fin N → Fin q) → Fin r} {dirL : List Θ} {labD : Θ → (Fin N → Fin q) → Fin r}
    {hdir : coreDirN Ev.P + 1 ≤ r} {p₀ : CoreVisit.Of Wk × ℕ × ℕ}
    (h : CoreReadPlaces Wk Ev ok D localL stripL leafL nC carries turnsL turnsProgram ξ posR posD tokOfBlock readL valsR
      labR dirL labD hdir p₀)
    (hL : ∀ w tv st f g, CoreReachedAt Wk Ev leafL nC carries p₀ (w, tv, st) → w.row.node = .comp f g →
      coreKind localL stripL leafL (.comp f g) = .local → ∀ z, D z →
        turnsL f w.row.off w.row.ρ z = turnsL' f w.row.off w.row.ρ z)
    (hP : ∀ w tv st, CoreReachedAt Wk Ev leafL nC carries p₀ (w, tv, st) →
      coreKind localL stripL leafL w.row.node = .leaf → ∀ z, D z →
        turnsProgram w.row.node w.row.off w.row.ρ z = turnsP' w.row.node w.row.off w.row.ρ z) :
    CoreReadPlaces Wk Ev ok D localL stripL leafL nC carries turnsL' turnsP' ξ posR posD tokOfBlock readL valsR
      labR dirL labD hdir p₀ where
  hposLeaf w tv st hR hk := by
    obtain ⟨dsc, h1, h2, h3⟩ := h.hposLeaf w tv st hR hk
    exact ⟨dsc, h1, h2, fun z hz => by rw [h3 z hz, hP w tv st hR hk z hz]⟩
  hposLocal w tv st f g hR hn hk := by
    obtain ⟨dsc, h1, h2, h3⟩ := h.hposLocal w tv st f g hR hn hk
    exact ⟨dsc, h1, h2, fun z hz => by rw [h3 z hz, hL w tv st f g hR hn hk z hz]⟩
  hposD := h.hposD

/-- **The shapes of the readings of a core depend on the turn tuples only at its reached leaves and local
composites.** -/
theorem CoreReadShapes.congr_turns {Kmax Omax : ℕ} {ξ : ℕ → CoreShape Kmax Omax} {tokOfBlock : ℕ → ℕ}
    {v : CoreVisit.Of Wk} {cl U : CExpr S} {tq β : ℕ}
    (h : CoreReadShapes Wk Ev D localL stripL leafL nC carries turnsL turnsProgram ξ tokOfBlock v cl U tq β)
    (hL : ∀ w tv st f g, CoreReachedAt Wk Ev leafL nC carries (CoreVisit.armCR Wk v cl U, tq, β) (w, tv, st) →
      w.row.node = .comp f g → coreKind localL stripL leafL (.comp f g) = .local → ∀ z, D z →
        turnsL f w.row.off w.row.ρ z = turnsL' f w.row.off w.row.ρ z)
    (hP : ∀ w tv st, CoreReachedAt Wk Ev leafL nC carries (CoreVisit.armCR Wk v cl U, tq, β) (w, tv, st) →
      coreKind localL stripL leafL w.row.node = .leaf → ∀ z, D z →
        turnsProgram w.row.node w.row.off w.row.ρ z = turnsP' w.row.node w.row.off w.row.ρ z) :
    CoreReadShapes Wk Ev D localL stripL leafL nC carries turnsL' turnsP' ξ tokOfBlock v cl U tq β where
  hlenY := h.hlenY
  hshapeLeaf w tv st hR hk := by
    obtain ⟨k, m, hξ, hkm⟩ := h.hshapeLeaf w tv st hR hk
    exact ⟨k, m, hξ, fun z hz => by rw [← hP w tv st hR hk z hz]; exact hkm z hz⟩
  hshapeLocal w tv st f g hR hn hk := by
    obtain ⟨k, hξ, hkl⟩ := h.hshapeLocal w tv st f g hR hn hk
    exact ⟨k, hξ, fun z hz => by rw [← hL w tv st f g hR hn hk z hz]; exact hkl z hz⟩

end Turns

end SymPlGH.Evaluation.Odd.Record
