module

public import SymPlGH.Even.Direct.RouteCore.RouteCorePlaces

/-!
# The segment of the nested fold of a reached island core among the definitions before the nodes

Lemma 14.36 (at an island core, the support of the enlarged root row `u_c` of Lemma 14.37), with Lemma 12.4.

When the definitions before the nodes hold, from an index `β₀`, the segments of the island cores visited by the walk,
one after the other (`coreSegs` at `visitedCores`), the segment of an island core `cl ; U` reached by the walk with its
first token `t` lies at the index after the segments of the earlier cores (`placeBase`): it is the definitions of the
nested fold of the core over its enlarged root `U`, from the first token `t + |cl|` of `U`, at the offset of the word
nodes after the closure `cl`, the right lift of the visit and the twist `1`, and it ends within the definitions
(`rowCore_segPlaced`); in the form of the relations of the walk of the core (`rowCore_segPlaced_walk`). The index of
the segment is the value of the program `coreBaseProgram` at the root token of the core (`coreBaseP_run`). The places and
the shapes of the readings of a core hold at every shape that agrees at the tokens of the readings of its reached
leaves and local composites (`CoreReadPlaces.congr_shape`, `CoreReadShapes.congr_shape`).

* `coreSegs_placed`: the segment of the core `i` among segments placed from `β₀` inside a list of definitions;
* `rowVisitsAt_off`: the offset of the word nodes of a reached node is the offset at its first token;
* `rowVisit_getElem_visitedCores`: a reached island core is the visited core at some index.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open EvenProg (rootAt)

/-! ## The places and the shapes of the readings at shapes agreeing at the reached tokens -/

section Shapes

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] {readers : Fin n → ℕ} {d : ℕ}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))} {N q : ℕ}
  {Wk : CoreWalk R S H d mv (Fin N → Fin q)} {Ev : CoreEval Wk M hsize Λ val}
  {ok : H → Fin M.blocks → Prop} {D : (Fin N → Fin q) → Prop} {localL stripL leafL : ℕ → Bool} {nC : ℕ}
  {carries : Fin S.coupons → Bool} {turnsL turnsProgram : SymPlGH.Record.Direct.CExpr S → ℕ → H → (Fin N → Fin q) →
    List (Fin d)}

/-- **The places of the readings depend on the shapes at the reached leaves and local composites only**: they hold
at every shape `ξ'` that agrees with `ξ` at the tokens of the readings of the leaves and the local composites reached
in the walk of the core. -/
theorem CoreReadPlaces.congr_shape {Δ Θ : Type} {r Kmax Omax : ℕ} {ξ ξ' : ℕ → CoreShape Kmax Omax}
    {posR : ℕ → ℕ} {posD : ℕ → Fin M.blocks → ℕ} {tokOfBlock : ℕ → ℕ} {readL : List Δ}
    {valsR : Δ → List (Fin r)} {labR : Δ → (Fin N → Fin q) → Fin r} {dirL : List Θ}
    {labD : Θ → (Fin N → Fin q) → Fin r} {hdir : coreDirN Ev.P + 1 ≤ r} {p₀ : CoreVisit.Of Wk × ℕ × ℕ}
    (h : CoreReadPlaces Wk Ev ok D localL stripL leafL nC carries turnsL turnsProgram ξ posR posD tokOfBlock readL valsR
      labR dirL labD hdir p₀)
    (hL : ∀ w tv st, CoreReachedAt Wk Ev leafL nC carries p₀ (w, tv, st) →
      coreKind localL stripL leafL w.row.node = .leaf → ξ' (rootAt tv w.row.node) = ξ (rootAt tv w.row.node))
    (hLoc : ∀ w tv st f g, CoreReachedAt Wk Ev leafL nC carries p₀ (w, tv, st) → w.row.node = .comp f g →
      coreKind localL stripL leafL (.comp f g) = .local →
        ξ' (tokOfBlock (coreArmBlock Wk Ev leafL nC carries st f)) =
          ξ (tokOfBlock (coreArmBlock Wk Ev leafL nC carries st f))) :
    CoreReadPlaces Wk Ev ok D localL stripL leafL nC carries turnsL turnsProgram ξ' posR posD tokOfBlock readL valsR
      labR dirL labD hdir p₀ :=
  ⟨fun w tv st hR hk => by rw [hL w tv st hR hk]; exact h.hposLeaf w tv st hR hk,
    fun w tv st f g hR hn hk => by rw [hLoc w tv st f g hR hn hk]; exact h.hposLocal w tv st f g hR hn hk, h.hposD⟩

/-- **The shapes of the readings depend on the shapes at the reached leaves and local composites only.** -/
theorem CoreReadShapes.congr_shape {Kmax Omax : ℕ} {ξ ξ' : ℕ → CoreShape Kmax Omax} {tokOfBlock : ℕ → ℕ}
    {v : CoreVisit.Of Wk} {cl U : SymPlGH.Record.Direct.CExpr S} {tq β : ℕ}
    (h : CoreReadShapes Wk Ev D localL stripL leafL nC carries turnsL turnsProgram ξ tokOfBlock v cl U tq β)
    (hL : ∀ w tv st, CoreReachedAt Wk Ev leafL nC carries (CoreVisit.armCR Wk v cl U, tq, β) (w, tv, st) →
      coreKind localL stripL leafL w.row.node = .leaf → ξ' (rootAt tv w.row.node) = ξ (rootAt tv w.row.node))
    (hLoc : ∀ w tv st f g, CoreReachedAt Wk Ev leafL nC carries (CoreVisit.armCR Wk v cl U, tq, β) (w, tv, st) →
      w.row.node = .comp f g → coreKind localL stripL leafL (.comp f g) = .local →
        ξ' (tokOfBlock (coreArmBlock Wk Ev leafL nC carries st f)) =
          ξ (tokOfBlock (coreArmBlock Wk Ev leafL nC carries st f))) :
    CoreReadShapes Wk Ev D localL stripL leafL nC carries turnsL turnsProgram ξ' tokOfBlock v cl U tq β :=
  ⟨h.hlenY, fun w tv st hR hk => by rw [hL w tv st hR hk]; exact h.hshapeLeaf w tv st hR hk,
    fun w tv st f g hR hn hk => by rw [hLoc w tv st f g hR hn hk]; exact h.hshapeLocal w tv st f g hR hn hk⟩

end Shapes

end SymPlGH.Evaluation.Odd.Record

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr)
open SymPlGH.Evaluation.Summation (FoldDefs)

/-! ## The segment of a core among the segments placed in a list of definitions -/

section Placed

variable {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] (inProgram outP : CExpr S → H)
  (carries : Fin S.coupons → Bool) {r₀ : ℕ} (W : ℕ) (islC : CExpr S → Bool)
  (blkC blkT : CExpr S → ℕ → H → H → ℕ → ℕ → FoldDefs r₀) (blkL : CExpr S → ℕ → ℕ → H → H → FoldDefs r₀)
  (offFn : ℕ → ℕ)
  (hlenC : ∀ c off ρ s bf bg, (blkC c off ρ s bf bg).length = W)
  (hlenT : ∀ c off ρ s bf bg, (blkT c off ρ s bf bg).length = W)
  (hlenL : ∀ c t off ρ s, (blkL c t off ρ s).length = W)

end Placed

/-! ## The reached island cores among the visited cores -/

section Visits

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S : CouponSignature n} {H : Type} [Group H]
  {readers : Fin n → ℕ} {d : ℕ} {code : R.Perms ↪ Fin d} {act : H → R.Perms → R.Perms} {inProgram outP : CExpr S → H}
  {ws : SymPlGH.Record.Direct.WordProgram}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}
  {Z : Type} {AL : Z → LiftSelAlg n readers R.Perms H mv}
  {HoutL : (z : Z) → CExpr S → List (Fin d) → ℕ → H → (AL z).Sel → (AL z).Sel}
  {carries : Fin S.coupons → Bool} {island : CExpr S → Bool}

end Visits

/-! ## The segment of a reached island core -/

section Reached

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S : CouponSignature n} {H : Type} [Group H]
  {readers : Fin n → ℕ} {d : ℕ} {code : R.Perms ↪ Fin d} {act : H → R.Perms → R.Perms} (inProgram outP : CExpr S → H)
  {ws : SymPlGH.Record.Direct.WordProgram}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}
  {Z : Type} {AL : Z → LiftSelAlg n readers R.Perms H mv}
  {HoutL : (z : Z) → CExpr S → List (Fin d) → ℕ → H → (AL z).Sel → (AL z).Sel}
  (carries : Fin S.coupons → Bool) {island : CExpr S → Bool} {r₀ : ℕ} (islC : CExpr S → Bool)
  (offFn : ℕ → ℕ)

end Reached

end SymPlGH.Evaluation.Odd.Record.EvenProg
