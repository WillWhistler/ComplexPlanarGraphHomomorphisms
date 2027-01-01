module

public import SymPlGH.Even.Direct.RouteCore.RouteCoreSegPlace
public import SymPlGH.Even.Direct.RouteCore.RouteCoreHeadReads

/-!
# The places and the shapes of the readings of a core at the shape of its head

Lemma 14.36 (the support at an island core), Lemma 12.4.

A subterm of an expression lies inside its tokens (`subAt_range`), so the root of every node reached by the walk of a
core from the second arm of its closure lies before the root of the core (`coreReached_root_lt`). The shape of the
head of a core (`coreHeadShape`) reads the input letter at the root of the core and the shapes of the readings
elsewhere; at shapes agreeing with `ξ` before the root of the core, the places and the shapes of the readings of the
core at `ξ` are those at the shape of its head (`CoreReadPlaces.toHead`, `CoreReadShapes.toHead`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open EvenProg (rootAt SubAt)
open SymPlGH.Record.Direct (CExpr)

section Range

variable {n : ℕ} {S : CouponSignature n}

/-- **A subterm lies inside the tokens of the expression.** -/
theorem subAt_range {U s : CExpr S} {a w q' v' : ℕ} (hs : SubAt U a w s q' v') :
    a ≤ q' ∧ q' + s.tokens.length ≤ a + U.tokens.length := by
  induction hs with
  | refl => omega
  | compL _ ih =>
      simp only [CExpr.tokens, List.length_append, List.length_singleton] at ih
      omega
  | compR _ ih =>
      simp only [CExpr.tokens, List.length_append, List.length_singleton] at ih
      omega
  | tens_l _ ih =>
      simp only [CExpr.tokens, List.length_append, List.length_singleton] at ih
      omega
  | tens_r _ ih =>
      simp only [CExpr.tokens, List.length_append, List.length_singleton] at ih
      omega

end Range

section Head

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] {readers : Fin n → ℕ} {d : ℕ}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))} {N q : ℕ}
  {Wk : CoreWalk R S H d mv (Fin N → Fin q)} {Ev : CoreEval Wk M hsize Λ val}
  {ok : H → Fin M.blocks → Prop} {D : (Fin N → Fin q) → Prop} {localL stripL leafL : ℕ → Bool} {nC : ℕ}
  {carries : Fin S.coupons → Bool} {turnsL turnsProgram : CExpr S → ℕ → H → (Fin N → Fin q) → List (Fin d)}

/-- **The root of a node reached by the walk of a core lies before the end of the second arm of its closure.** -/
theorem coreReached_root_lt {v : CoreVisit.Of Wk} {cl U : CExpr S} {tq β : ℕ} {w : CoreVisit.Of Wk} {tv st : ℕ}
    (hR : CoreReachedAt Wk Ev leafL nC carries (CoreVisit.armCR Wk v cl U, tq, β) (w, tv, st)) :
    rootAt tv w.row.node < tq + U.tokens.length := by
  obtain ⟨vv, hs⟩ := EvenProg.walkVisits_subAt carries (isLeafC leafL)
    (fun p : CoreVisit.Of Wk × ℕ × ℕ => p.1.row.node) (fun p => p.2.1) (CoreVisit.atCL Wk)
    (CoreVisit.atCR Wk Ev leafL nC carries) (CoreVisit.atTL Wk) (CoreVisit.atTR Wk Ev leafL nC carries)
    (fun _ _ _ => ⟨rfl, rfl⟩) (fun _ _ _ => ⟨rfl, rfl⟩) (fun _ _ _ => ⟨rfl, rfl⟩) (fun _ _ _ => ⟨rfl, rfl⟩)
    (c := U) (q₀ := tq) (w₀ := 0) ⟨0, SubAt.refl⟩ hR
  have h := (subAt_range hs).2
  dsimp only at h
  have hp := EvenProg.tokens_length_pos w.row.node
  simp only [rootAt]
  omega

/-- **The places of the readings of a core at the shape of its head**: at shapes agreeing with `ξ` before the root
`pc` of the core, the places at `ξ` are those at the shape of the head of the core, the blocks of the first arms of
the local composites being read at their root tokens. -/
theorem CoreReadPlaces.toHead {Δ Θ : Type} {r Kmax Omax : ℕ} {ξ : ℕ → CoreShape Kmax Omax}
    {posR : ℕ → ℕ} {posD : ℕ → Fin M.blocks → ℕ} {tokOfBlock : ℕ → ℕ} {readL : List Δ}
    {valsR : Δ → List (Fin r)} {labR : Δ → (Fin N → Fin q) → Fin r} {dirL : List Θ}
    {labD : Θ → (Fin N → Fin q) → Fin r} {hdir : coreDirN Ev.P + 1 ≤ r} {v : CoreVisit.Of Wk} {cl U : CExpr S}
    {tq β : ℕ} (ξIn : CoreShape Kmax Omax) (pc : ℕ) (shape : ℕ → CoreShape Kmax Omax)
    (h : CoreReadPlaces Wk Ev ok D localL stripL leafL nC carries turnsL turnsProgram ξ posR posD tokOfBlock readL valsR
      labR dirL labD hdir (CoreVisit.armCR Wk v cl U, tq, β))
    (hpc : tq + U.tokens.length ≤ pc) (hsh : ∀ t, t < pc → shape t = ξ t)
    (htok : ∀ w tv st f g, CoreReachedAt Wk Ev leafL nC carries (CoreVisit.armCR Wk v cl U, tq, β) (w, tv, st) →
      w.row.node = .comp f g → coreKind localL stripL leafL (.comp f g) = .local →
        tokOfBlock (coreArmBlock Wk Ev leafL nC carries st f) = rootAt tv (.comp f g)) :
    CoreReadPlaces Wk Ev ok D localL stripL leafL nC carries turnsL turnsProgram (coreHeadShape ξIn pc shape) posR posD
      tokOfBlock readL valsR labR dirL labD hdir (CoreVisit.armCR Wk v cl U, tq, β) := by
  refine h.congr_shape (fun w tv st hR _ => ?_) (fun w tv st f g hR hn hk => ?_)
  · have hlt := coreReached_root_lt hR
    rw [coreHeadShape_of_ne ξIn shape (by omega)]
    exact hsh _ (by omega)
  · have hlt := coreReached_root_lt hR
    rw [hn] at hlt
    rw [htok w tv st f g hR hn hk, coreHeadShape_of_ne ξIn shape (by omega)]
    exact hsh _ (by omega)

/-- **The shapes of the readings of a core at the shape of its head** (as `CoreReadPlaces.toHead`). -/
theorem CoreReadShapes.toHead {Kmax Omax : ℕ} {ξ : ℕ → CoreShape Kmax Omax} {tokOfBlock : ℕ → ℕ}
    {v : CoreVisit.Of Wk} {cl U : CExpr S} {tq β : ℕ} (ξIn : CoreShape Kmax Omax) (pc : ℕ)
    (shape : ℕ → CoreShape Kmax Omax)
    (h : CoreReadShapes Wk Ev D localL stripL leafL nC carries turnsL turnsProgram ξ tokOfBlock v cl U tq β)
    (hpc : tq + U.tokens.length ≤ pc) (hsh : ∀ t, t < pc → shape t = ξ t)
    (htok : ∀ w tv st f g, CoreReachedAt Wk Ev leafL nC carries (CoreVisit.armCR Wk v cl U, tq, β) (w, tv, st) →
      w.row.node = .comp f g → coreKind localL stripL leafL (.comp f g) = .local →
        tokOfBlock (coreArmBlock Wk Ev leafL nC carries st f) = rootAt tv (.comp f g)) :
    CoreReadShapes Wk Ev D localL stripL leafL nC carries turnsL turnsProgram (coreHeadShape ξIn pc shape) tokOfBlock v cl U
      tq β := by
  refine h.congr_shape (fun w tv st hR _ => ?_) (fun w tv st f g hR hn hk => ?_)
  · have hlt := coreReached_root_lt hR
    rw [coreHeadShape_of_ne ξIn shape (by omega)]
    exact hsh _ (by omega)
  · have hlt := coreReached_root_lt hR
    rw [hn] at hlt
    rw [htok w tv st f g hR hn hk, coreHeadShape_of_ne ξIn shape (by omega)]
    exact hsh _ (by omega)

end Head

end SymPlGH.Evaluation.Odd.Record
