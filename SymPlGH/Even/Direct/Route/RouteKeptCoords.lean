module

public import SymPlGH.Even.Direct.Route.RouteKeptExpansion
public import SymPlGH.Evaluation.Odd.Record.StrandTurnCoords
public import SymPlGH.Evaluation.Odd.Record.Even.EvenProbeOut
public import SymPlGH.Even.Direct.LetterFitStripPermsRoute

/-!
# An expression expanding at the kept table expands alike at the table of the route

Lemma 14.37.

An expression that expands at an expansion has an entry at every one of its table nodes
(`tablesAll_of_expandVars`). The kept table of the data of the island cores (`RouteIslandC.keptTable`) is the table of
the route wherever it has an entry, so an expression expanding at the kept table expands alike at the table of the route
(`RouteIslandC.expandVars_kept_of_some`), and its word coordinates at the turn coordinates of the kept expansion are
those at the turn coordinates of the expansion of the route (`RouteIslandC.wordCoords_kept_of_some`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Entries

variable {n : ℕ} {S : CouponSignature n} (X : CompressedExpansion S) (ws : WordProgram)

/-- **An expression expanding at an expansion has an entry at every table node.** -/
theorem tablesAll_of_expandVars : ∀ (c : CExpr S) {E : Σ u v, OExpr S u v} {ps : List ℕ},
    CExpr.expandVars X ws c = some (E, ps) →
      c.TablesAll (fun l s t => (X.table l (portWordAt ws s) (portWordAt ws t)).isSome = true)
  | .table _ _ _, _, _, h => by
      obtain ⟨e, he, -⟩ := table_of_expandVars h
      show Option.isSome _ = true
      rw [he]
      rfl
  | .comp f g, _, _, h => by
      obtain ⟨_, _, _, _, hf, hg, -⟩ := EvenProg.expandVars_comp_some h
      exact ⟨tablesAll_of_expandVars f hf, tablesAll_of_expandVars g hg⟩
  | .tensor f g, _, _, h => by
      obtain ⟨_, _, _, _, hf, hg⟩ := EvenProg.expandVars_tensor_some h
      exact ⟨tablesAll_of_expandVars f hf, tablesAll_of_expandVars g hg⟩
  | .occ _, _, _, _ => trivial
  | .read _, _, _, _ => trivial
  | .identity _, _, _, _ => trivial
  | .cup _, _, _, _ => trivial
  | .cap _, _, _, _ => trivial
  | .select _, _, _, _ => trivial

end Entries

section Kept

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ} {V : Type} [Fintype V]
  [DecidableEq V] {L : ExactFieldPresentation} [StarRing L.K]
  {C : EvenDatumCore K' e names dimOf} {TD : EvenDatumCore K' e (typedNames V names) (typedDimOf dimOf)}
  {f : ℂ → L.K} {conj : L.K →+* L.K} {s : Letter → Equiv.Perm V} {laws : (TD.datum f conj).Laws}
  {B : Equiv.Perm V → Matrix (TD.datum f conj).Reg (TD.datum f conj).Reg L.K}
  {M : MoritaLines (TD.datum f conj) laws} {rail : Letter → Bool}
  {table : ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo))}
  {T : ReplayTable L.K} {NT : NodeTables (C.datum f conj).signature} {states : Set MacroState}

namespace RouteIslandC

variable (D : RouteIslandC C TD f conj s laws B M rail table T NT states) (railT : Letter → Bool) (ws : WordProgram)

set_option quotPrecheck false in
/-- The expansion of the route with the leaf entries kept on the words of the leaves. -/
local notation "XK" => C.routeExpansion f conj railT D.keptTable
set_option quotPrecheck false in
/-- The expansion of the route over the whole table. -/
local notation "XT" => C.routeExpansion f conj railT table
set_option quotPrecheck false in
/-- The read cups of the letters of the route. -/
local notation "CUP" => letterCupOf (R := C.datum f conj) C.lo (C.lo_dual_datum (f := f) (conj := conj))

/-- **The kept table is the table of the route at the table nodes of an expression expanding at the kept table.** -/
theorem tablesAll_kept_of_some (c : CExpr (C.datum f conj).signature) {E : Σ u v, OExpr (C.datum f conj).signature u v}
    {ps : List ℕ} (h : CExpr.expandVars (XK) ws c = some (E, ps)) :
    c.TablesAll (fun l s t => D.keptTable l (portWordAt ws s) (portWordAt ws t) =
      table l (portWordAt ws s) (portWordAt ws t)) :=
  tablesAll_imp (fun l s t hs => by
      obtain ⟨e', he'⟩ := Option.isSome_iff_exists.mp hs
      exact he'.trans (D.keptTable_some he').1.symm) c
    (tablesAll_of_expandVars (XK) ws c h)

/-- **An expression expanding at the kept table expands alike at the table of the route.** -/
theorem expandVars_kept_eq (c : CExpr (C.datum f conj).signature) {E : Σ u v, OExpr (C.datum f conj).signature u v}
    {ps : List ℕ} (h : CExpr.expandVars (XK) ws c = some (E, ps)) :
    CExpr.expandVars (XK) ws c = CExpr.expandVars (XT) ws c := by
  unfold EvenDatumCore.routeExpansion
  exact expandVars_congr_tables C.lo (C.lo_dual_datum (f := f) (conj := conj)) railT table D.keptTable ws c
    (D.tablesAll_kept_of_some railT ws c h)

/-- **An expression expanding at the kept table has the same expansion at the table of the route.** -/
theorem expandVars_kept_of_some (c : CExpr (C.datum f conj).signature)
    {E : Σ u v, OExpr (C.datum f conj).signature u v} {ps : List ℕ} (h : CExpr.expandVars (XK) ws c = some (E, ps)) :
    CExpr.expandVars (XT) ws c = some (E, ps) :=
  (D.expandVars_kept_eq railT ws c h).symm.trans h

/-- **The word coordinates at the kept table are those at the table of the route** at an expression whose table
nodes carry the same entries in both tables. -/
theorem wordCoords_kept : ∀ c : CExpr (C.datum f conj).signature,
    c.TablesAll (fun l s t => D.keptTable l (portWordAt ws s) (portWordAt ws t) =
      table l (portWordAt ws s) (portWordAt ws t)) →
    wordCoords ws (XK) (turnCoords (XK) (CUP) ws) c = wordCoords ws (XT) (turnCoords (XT) (CUP) ws) c
  | .table l s t, h => by
      have h' : D.keptTable l (portWordAt ws s) (portWordAt ws t) = table l (portWordAt ws s) (portWordAt ws t) := h
      cases hk : table l (portWordAt ws s) (portWordAt ws t) <;>
        simp [wordCoords, turnCoords, EvenDatumCore.routeExpansion, datumExpansionAt, h', hk]
  | .comp f₁ g₁, h => by
      have hf : CExpr.expandVars (XK) ws f₁ = CExpr.expandVars (XT) ws f₁ := by
        unfold EvenDatumCore.routeExpansion
        exact expandVars_congr_tables C.lo (C.lo_dual_datum (f := f) (conj := conj)) railT table D.keptTable ws f₁
          h.1
      simp only [wordCoords, arityC, hf, wordCoords_kept f₁ h.1, wordCoords_kept g₁ h.2]
  | .tensor f₁ g₁, h => by
      have hf : CExpr.expandVars (XK) ws f₁ = CExpr.expandVars (XT) ws f₁ := by
        unfold EvenDatumCore.routeExpansion
        exact expandVars_congr_tables C.lo (C.lo_dual_datum (f := f) (conj := conj)) railT table D.keptTable ws f₁
          h.1
      simp only [wordCoords, arityC, hf, wordCoords_kept f₁ h.1, wordCoords_kept g₁ h.2]
  | .identity _, _ => rfl
  | .cup _, _ => rfl
  | .cap _, _ => rfl
  | .occ _, _ => rfl
  | .read _, _ => rfl
  | .select _, _ => rfl

/-- **An expression expanding at the kept table has the same word coordinates at the turn coordinates of both
expansions.** -/
theorem wordCoords_kept_of_some (c : CExpr (C.datum f conj).signature)
    {E : Σ u v, OExpr (C.datum f conj).signature u v} {ps : List ℕ} (h : CExpr.expandVars (XK) ws c = some (E, ps)) :
    wordCoords ws (XK) (turnCoords (XK) (CUP) ws) c = wordCoords ws (XT) (turnCoords (XT) (CUP) ws) c :=
  D.wordCoords_kept railT ws c (D.tablesAll_kept_of_some railT ws c h)

end RouteIslandC

end Kept

end SymPlGH.Record.Direct
