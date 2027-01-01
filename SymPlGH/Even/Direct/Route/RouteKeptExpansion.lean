module

public import SymPlGH.Even.Direct.Route.RouteIslandDataL
public import SymPlGH.Even.Direct.Route.RouteIslandLeafWords
public import SymPlGH.Even.Direct.Route.RouteLiftTables
public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkLiftRecs

/-!
# The expansion of the route at the kept table

See Section 14.

The kept table of the data of the island cores (`RouteIslandC.keptTable`) keeps the leaf entries on the words of the
leaves and every other entry. An expression whose leaves have their output words among the words of the leaves
(`LeafNodesAt`) expands alike at the kept table and at the table of the route (`RouteIslandC.expandVars_keptTable`).
The letters at the ports of an expression, and so the permutations of the input and output words of its subterms at the
lifts, depend on the expansion only through its letters (`inPC_congr`, `outPC_congr`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Letters

variable {L : ExactFieldPresentation} {R : RecordDatum L} {X X' : CompressedExpansion R.signature} (ws : WordProgram)

/-- **The input letters of an expression depend on the expansion only through its letters.** -/
theorem inLettersC_congr (h : X.letterOf = X'.letterOf) :
    ∀ c : CExpr R.signature, inLettersC X ws c = inLettersC X' ws c
  | .occ _ => rfl
  | .read _ => rfl
  | .select _ => rfl
  | .identity _ => by simp only [inLettersC, h]
  | .cup _ => rfl
  | .cap _ => by simp only [inLettersC, h]
  | .table _ _ _ => by simp only [inLettersC, h]
  | .comp f _ => by simp only [inLettersC, inLettersC_congr h f]
  | .tensor f g => by simp only [inLettersC, inLettersC_congr h f, inLettersC_congr h g]

/-- **The output letters of an expression depend on the expansion only through its letters.** -/
theorem outLettersC_congr (h : X.letterOf = X'.letterOf) :
    ∀ c : CExpr R.signature, outLettersC X ws c = outLettersC X' ws c
  | .occ _ => rfl
  | .read _ => rfl
  | .select _ => rfl
  | .identity _ => by simp only [outLettersC, h]
  | .cup _ => by simp only [outLettersC, h]
  | .cap _ => rfl
  | .table _ _ _ => by simp only [outLettersC, h]
  | .comp _ g => by simp only [outLettersC, outLettersC_congr h g]
  | .tensor f g => by simp only [outLettersC, outLettersC_congr h f, outLettersC_congr h g]

variable {R' : RecordDatum L} {H : Type} [Group H] (T : LiftedLetters R' R.letters H)

/-- **The permutations of the input words of the subterms depend on the expansion only through its letters.** -/
theorem inPC_congr (h : X.letterOf = X'.letterOf) : EvenProg.inPC T X ws = EvenProg.inPC T X' ws := by
  funext c
  simp only [EvenProg.inPC, inLettersC_congr ws h c]

/-- **The permutations of the output words of the subterms depend on the expansion only through its letters.** -/
theorem outPC_congr (h : X.letterOf = X'.letterOf) : EvenProg.outPC T X ws = EvenProg.outPC T X' ws := by
  funext c
  simp only [EvenProg.outPC, outLettersC_congr ws h c]

end Letters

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

variable (D : RouteIslandC C TD f conj s laws B M rail table T NT states)

/-- **The kept table is the table of the route at a leaf entry on the words of the leaves and off the leaves.** -/
theorem keptTable_eq {l : ℕ} {us vs : Word} (h : D.leafL l = true → vs ∈ D.Zs) :
    D.keptTable l us vs = table l us vs := by
  unfold keptTable
  split_ifs
  rfl

/-- **An expression whose leaves have their output words among the words of the leaves expands alike at the kept
table and at the table of the route.** -/
theorem expandVars_keptTable (railT : Letter → Bool) (ws : WordProgram) (c : CExpr (C.datum f conj).signature)
    (h : LeafNodesAt D.leafL D.Zs ws c) :
    CExpr.expandVars (C.routeExpansion f conj railT D.keptTable) ws c =
      CExpr.expandVars (C.routeExpansion f conj railT table) ws c := by
  unfold EvenDatumCore.routeExpansion
  exact expandVars_congr_tables C.lo (C.lo_dual_datum (f := f) (conj := conj)) railT table D.keptTable ws c
      (tablesAll_imp (fun _ _ _ hl => D.keptTable_eq hl) c ((leafNodesAt_iff_tablesAll D.leafL D.Zs ws c).1 h))

end RouteIslandC

end Kept

end SymPlGH.Record.Direct
