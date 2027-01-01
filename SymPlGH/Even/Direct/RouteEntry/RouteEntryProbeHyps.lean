module

public import SymPlGH.Even.Direct.Route.RouteIslandTablesKL
public import SymPlGH.Even.Direct.Route.RouteProbeHypsL
public import SymPlGH.Even.Direct.Route.RouteHandleTablesL

/-!
# The hypotheses of the probe evaluator at the lifts for the keyed handles of the walk of the route

Lemma 14.37, read in the labelled frame
of Section 14.

The walk of the route reads the island cores with the keyed handles of the local maps and of the leaves
(`localHKL`, `leafHKL`) and the strip handle at the ports of at most `K` letters at the capped next port
(`stripSHKL` at `nextCapL`). The hypotheses of the probe evaluator at the lifts for the handles of the tables on the
table with the kept leaves (`RouteIslandC.KeptProbeHypsL`) give those for these handles
(`RouteIslandC.keptProbeHypsL_keyed`): by `ProbeHypsL.toRouteDeco` for the keyed and decorated handles, then to the
ports of at most `K` letters at the capped next port, which is the next port of the gate family along the leg ports
of at most `K` letters crossed by good letters (`ProbeHypsL.toKeyedAtT`, the strip words related to the ports of the
table entries of the strips only).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CompressedExpansion DecoProgram DecoNode Letter Word portWordAt)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}

/-- **A composite whose first arm is a table node expands only at a table entry.** -/
theorem expandVars_comp_table_some {n : ℕ} {S : CouponSignature n} {X' : CompressedExpansion S}
    {ws : SymPlGH.Record.Direct.WordProgram} {l : ℕ} {s t : ℕ × Bool} {g : CExpr S}
    {E : Σ u v, SymPlGH.Record.Direct.OExpr S u v} {ps : List ℕ}
    (h : CExpr.expandVars X' ws (.comp (.table l s t) g) = some (E, ps)) :
    ∃ e₀, X'.table l (portWordAt ws s) (portWordAt ws t) = some e₀ := by
  simp only [CExpr.expandVars] at h
  split at h
  · rename_i u v0 e pf' v w e' pg hf' hg
    simp only [Option.map_eq_some_iff] at hf'
    obtain ⟨e₀, he, -⟩ := hf'
    exact ⟨e₀, he⟩
  · exact absurd h (by simp)

section KeyedAtL

variable {R₀ : RecordDatum L} {H : Type} [Group H] {readers : Fin R₀.letters → ℕ} {d : ℕ}
  {code : R.Perms ↪ Fin d} {act : H → R.Perms → R.Perms} {inProgram outP : CExpr R₀.signature → H}
  {hr : ∀ a, R.readerCount a ≤ d} {hrL : ∀ a, readers a ≤ d} {ws : SymPlGH.Record.Direct.WordProgram}
  {wp : CExpr R₀.signature → List ℕ} {PD : DecoProgram} {D : DecoReading R} {lift : Fin R₀.letters → H}
  {mv : R.Perms → H → List (Σ a : Fin R₀.letters, Fin (readers a)) → List (Σ a : Fin R₀.letters, Fin (readers a))}
  {AL : LiftSelAlg R₀.letters readers R.Perms H mv} {P : ProbeTables M hsize Λ val}
  {isLocal isLeafP : CExpr R₀.signature → Bool} {stripL : ℕ → Bool}
  {LH : CExpr R₀.signature → List (Fin d) → ℕ → H → R.Perms → H → P.LEntry}
  {PH : CExpr R₀.signature → List (Fin d) → ℕ → H → R.Perms → H → AL.Sel → Fin M.blocks → P.Entry}
  {X : CompressedExpansion R₀.signature} {O : ℕ → (decoAlg PD D).Sel}
  {Q : CExpr R₀.signature → (decoAlg PD D).Sel → Prop} {K : ℕ}
  {Cons : H → ∀ {u v : List (Fin R₀.letters)} (e : Expr R₀.signature u v), Expr.Labels R.Perms readers e → Prop}
  {outSelL : H → ∀ {u v : List (Fin R₀.letters)} (e : Expr R₀.signature u v), Expr.Labels R.Perms readers e →
    List (Σ a : Fin R₀.letters, Fin (readers a)) → List (Σ a : Fin R₀.letters, Fin (readers a))}
  {ty : List (Fin R₀.letters) → H → List (Fin R.letters)}
  {tySel : List (Σ a : Fin R₀.letters, Fin (readers a)) → H → SelWord R}
  {prowL : H → ∀ {u v : List (Fin R₀.letters)} (e : Expr R₀.signature u v), Expr.Labels R.Perms readers e →
    R.Perms → H → ∀ tv : List (Σ a : Fin R₀.letters, Fin (readers a)), tv.map Sigma.fst = v → Fin M.blocks → M.PRow}
  {lmatL : H → ∀ {u v : List (Fin R₀.letters)} (e : Expr R₀.signature u v), Expr.Labels R.Perms readers e →
    R.Perms → H → M.LMat}
  {far dualL : Fin R₀.letters → Fin R₀.letters} {wl : Letter → Fin R₀.letters}
  {sF sD : (Σ a : Fin R.letters, Fin (R.readerCount a)) → (Σ b : Fin R₀.letters, Fin (readers b))}
  {refL : ℕ → Bool → H} {gateEL : Fin R₀.letters → List (Fin R₀.letters) → H → R.Perms → H → P.LEntry}
  {idEL : (Σ a : Fin R₀.letters, Fin (readers a)) → R.Perms → H → H → Fin M.blocks → P.Entry}
  {idLEL : List (Fin R₀.letters) → H → R.Perms → H → P.LEntry} {KQ : ℕ}

end KeyedAtL

end SymPlGH.Evaluation.Odd.Record

/-! ## The keyed handles at the route -/

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Decision.Spaces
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
  {act : Equiv.Perm V → (TD.datum f conj).Perms → (TD.datum f conj).Perms}
  (readers : Fin (C.datum f conj).letters → ℕ) (hact1 : ∀ t, act t 1 = 1)
  {hreaders : ∀ l (a : Fin (C.datum f conj).letters),
    (TD.datum f conj).readerCount ((routeLifted TD f conj s).lo l a) = readers a}
  {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize)

set_option quotPrecheck false in
/-- The expansion of the route with the leaf entries kept on the words of the leaves. -/
local notation "XK" => C.routeExpansion f conj railT D.keptTable
set_option quotPrecheck false in
/-- The lifted letters of the route. -/
local notation "TL" => routeLifted TD f conj s

end RouteIslandC

end Route

end SymPlGH.Record.Direct
