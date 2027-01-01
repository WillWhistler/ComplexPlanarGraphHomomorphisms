module

public import SymPlGH.Even.Direct.RouteEntry.RouteEntryProbeHyps
public import SymPlGH.Even.Direct.Route.RouteHandleRouteKL
public import SymPlGH.Even.Direct.Route.RouteMirrorLabelsFull
public import SymPlGH.Even.Direct.LetterFitBridge

/-!
# The word coordinates and the admitted labellings on the table with the kept leaves

Lemmas 14.34 and 14.37, read in the labelled frame of
Section 14.

On the expansion of the route with the leaf entries kept on the words of the leaves, the turn coordinates of a word
node are the reader slots of its expansion (`RouteIslandC.keptWP_wordNode`, `RouteIslandC.keptWP_table`), so they lie
below its arity (`RouteIslandC.keptWP_lt`). A word node expanding there expands alike over the whole table
(`RouteIslandC.expandVars_kept_wordNode`), where its labels are fixed by its reader slots at the lifts; so two
labellings admitted by the evaluator at the lifts at an expression are equal (`RouteIslandC.keptAdmits_unique`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Route

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ} {V : Type} [Fintype V]
  [DecidableEq V] {L : ExactFieldPresentation} [StarRing L.K]
  {C : EvenDatumCore K' e names dimOf} {TD : EvenDatumCore K' e (typedNames V names) (typedDimOf dimOf)}
  {f : ℂ → L.K} {conj : L.K →+* L.K} {s : Letter → Equiv.Perm V} {laws : (TD.datum f conj).Laws}
  {B : Equiv.Perm V → Matrix (TD.datum f conj).Reg (TD.datum f conj).Reg L.K}
  {M : MoritaLines (TD.datum f conj) laws} {rail : Letter → Bool}
  {table : ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo))}
  {T : ReplayTable L.K} {NT : NodeTables (C.datum f conj).signature} {states : Set MacroState}

namespace RouteIslandC

variable (D : RouteIslandC C TD f conj s laws B M rail table T NT states) (railT : Letter → Bool)

set_option quotPrecheck false in
/-- The expansion of the route with the leaf entries kept on the words of the leaves. -/
local notation "XK" => C.routeExpansion f conj railT D.keptTable
set_option quotPrecheck false in
/-- The read cups of the letters of the route. -/
local notation "CUP" => letterCupOf (R := C.datum f conj) C.lo (C.lo_dual_datum (f := f) (conj := conj))

/-- **A word node expanding over the table with the kept leaves expands alike over the whole table.** -/
theorem expandVars_kept_wordNode (ws : WordProgram) :
    ∀ c : CExpr (C.datum f conj).signature, IsWordNode c → ∀ {E : Σ u v, OExpr (C.datum f conj).signature u v}
      {ps : List ℕ}, CExpr.expandVars (XK) ws c = some (E, ps) →
        CExpr.expandVars (C.routeExpansion f conj railT table) ws c = some (E, ps)
  | .table l s₀ t, _, E, ps, hE => by
      have hE' := hE
      simp only [CExpr.expandVars, Option.map_eq_some_iff] at hE'
      obtain ⟨e', he, hEe⟩ := hE'
      have he' : (C.routeExpansion f conj railT table).table l (portWordAt ws s₀) (portWordAt ws t) = some e' :=
        (D.keptTable_some he).1
      have hm : CExpr.expandVars (C.routeExpansion f conj railT table) ws (.table l s₀ t) =
          ((C.routeExpansion f conj railT table).table l (portWordAt ws s₀) (portWordAt ws t)).map
            fun e => (⟨_, _, e⟩, []) := rfl
      rw [hm, he']
      exact congrArg some hEe
  | .identity _, _, _, _, hE => hE
  | .cup _, _, _, _, hE => hE
  | .cap _, _, _, _, hE => hE
  | .occ _, h, _, _, _ => h.elim
  | .read _, h, _, _, _ => h.elim
  | .select _, h, _, _, _ => h.elim
  | .comp _ _, h, _, _, _ => h.elim
  | .tensor _ _, h, _, _, _ => h.elim

/-- **The turn coordinates of a word node over the table with the kept leaves are the reader slots of its
expansion.** -/
theorem keptWP_wordNode (ws : WordProgram) (c : CExpr (C.datum f conj).signature) (hc : IsWordNode c)
    {E : Σ u v, OExpr (C.datum f conj).signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars (XK) ws c = some (E, ps)) : turnCoords (XK) CUP ws c = readSlots E.2.2 :=
  turnCoords_eq_readSlots (X := XK) (letterCup := CUP) (ws := ws) (fun _ => rfl)
    (readSlots_letterCupOf (R := C.datum f conj) C.lo (C.lo_dual_datum (f := f) (conj := conj))) c hc hE

/-- **The turn coordinates of a table node over the table with the kept leaves are the reader slots of its entry.** -/
theorem keptWP_table (ws : WordProgram) (l : ℕ) (s₀ t : ℕ × Bool)
    (e' : OExpr (C.datum f conj).signature ((portWordAt ws s₀).map (XK).letterOf) ((portWordAt ws t).map
      (XK).letterOf))
    (he : (XK).table l (portWordAt ws s₀) (portWordAt ws t) = some e') :
    turnCoords (XK) CUP ws (.table l s₀ t) = readSlots e' := by
  erw [turnCoords_table_eq, he]
  rfl

/-- **The turn coordinates of a word node over the table with the kept leaves lie below its arity.** -/
theorem keptWP_lt (ws : WordProgram) (c : CExpr (C.datum f conj).signature) (hc : IsWordNode c)
    {E : Σ u v, OExpr (C.datum f conj).signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars (XK) ws c = some (E, ps)) :
    ∀ p ∈ turnCoords (XK) CUP ws c, p < SymPlGH.Evaluation.Odd.Record.Expr.arity E.2.2 := by
  rw [D.keptWP_wordNode railT ws c hc hE]
  exact readSlots_lt E.2.2

variable {act : Equiv.Perm V → (TD.datum f conj).Perms → (TD.datum f conj).Perms}

/-- **Two labellings admitted by the evaluator at the lifts at an expression over the table with the kept leaves are
equal** (Lemma 14.34 in the labelled frame): the word nodes expand alike over the whole table, where their labels
are fixed by their reader slots at the lifts (`hSF`, as `slotsFixL_wordNodes_route`), and the word coordinates are
the reader slots of the expansions (`hwp`); so `LiftedLetters.labels_eq_of_wordNodesL` applies. -/
theorem keptAdmits_unique {d : ℕ} (code : (TD.datum f conj).Perms ↪ Fin d)
    (hrT : ∀ a, (TD.datum f conj).readerCount a ≤ d) (hr : ∀ a, (C.datum f conj).readerCount a ≤ d)
    (ws : WordProgram) (wp : CExpr (C.datum f conj).signature → List ℕ)
    (hwp : ∀ c : CExpr (C.datum f conj).signature, IsWordNode c →
      ∀ {E : Σ u v, OExpr (C.datum f conj).signature u v} {ps : List ℕ},
        CExpr.expandVars (XK) ws c = some (E, ps) → wp c = readSlots E.2.2)
    (hSF : ∀ c : CExpr (C.datum f conj).signature, IsWordNode c →
      ∀ {E : Σ u v, OExpr (C.datum f conj).signature u v} {ps : List ℕ},
        CExpr.expandVars (C.routeExpansion f conj railT table) ws c = some (E, ps) →
          (routeLifted TD f conj s).SlotsFixL laws (routeMat C f conj) B act (C.datum f conj).readerCount code hr
            E.2.2)
    (OA : SelAlg (TD.datum f conj)) (O : ℕ → OA.Sel) (Q : CExpr (C.datum f conj).signature → OA.Sel → Prop)
    (c : CExpr (C.datum f conj).signature) {E : Σ u v, OExpr (C.datum f conj).signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars (XK) ws c = some (E, ps)) (ρ : Equiv.Perm V) (y : List (Fin d)) (off : ℕ)
    (ℓ ℓ' : SymPlGH.Evaluation.Odd.Record.Expr.Labels (TD.datum f conj).Perms (C.datum f conj).readerCount E.2.2)
    (h₁ : ProbeAdmitsL code hrT hr ws wp OA (XK) O Q ((routeLifted TD f conj s).consTL laws (routeMat C f conj) B act
      (C.datum f conj).readerCount) ρ c y off E ps ℓ)
    (h₂ : ProbeAdmitsL code hrT hr ws wp OA (XK) O Q ((routeLifted TD f conj s).consTL laws (routeMat C f conj) B act
      (C.datum f conj).readerCount) ρ c y off E ps ℓ') : ℓ = ℓ' :=
  LiftedLetters.labels_eq_of_wordNodesL (T := routeLifted TD f conj s) (X := XK)
    (fun c' hc' _ _ hE' => ⟨hwp c' hc' hE', hSF c' hc' (D.expandVars_kept_wordNode railT ws c' hc' hE')⟩) c hE ρ ℓ
    ℓ' y h₁.1 h₂.1 h₁.2.1 h₂.2.1 _ h₁.2.2.2 h₂.2.2.2

end RouteIslandC

end Route

end SymPlGH.Record.Direct
