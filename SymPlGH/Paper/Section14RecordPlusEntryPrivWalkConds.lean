module

public import SymPlGH.Paper.Section14RecordPlusEntryWalkLaws
public import SymPlGH.Even.Direct.RouteWalk.RouteWalkLeafParts
public import SymPlGH.Even.Direct.RouteStrip.RouteStripRefAt
public import SymPlGH.Even.Direct.Route.RouteFlowCores
public import SymPlGH.Even.Direct.CapsOffRailsC
public import SymPlGH.Even.Direct.StripTurnsDiag
public import SymPlGH.Even.Direct.Typed.TypedHandleWalk
public import SymPlGH.Even.Direct.Route.RouteWordLines

/-!
# The conditions of the walk of an entry of `D⁺` through its private expression (Lemma 14.37)

The private expression of an entry of `D⁺` has island cores, read by the island data `D` of the expansion
(`RouteIslandC`): its closure, local, strip and leaf labels, the words of its leaves and its strip words. The walk reads
the expression at the condition of the walk with the strip oracle values at the word nodes (`privQS`, the condition of
the walk at the typed datum `routeQt` with `routeStripOracle`):

* outside the island cores with the shapes of the oracle values at the read caps off the rails and the transport
  entries on line letters (`privQn`, `privTransLine`);
* at the blocks with, besides, every cap at a block off the rails (`privQb`);
* at the nodes of the island cores with the tables of the cores (`CoreTab`) and, at a word node, the strip pair and the
  reading by reference of the oracle value at a strip (`privQo`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Conds

variable {V : Type} [Fintype V] [DecidableEq V] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ}
  {C : EvenDatumCore K' e (typedNames V names) (typedDimOf dimOf)} {L : ExactFieldPresentation} [StarRing L.K]
  {f : ℂ → L.K} {conj : L.K →+* L.K} {s : Letter → Equiv.Perm V} {laws : (C.datum f conj).Laws}
  {C₀ : EvenDatumCore K' e names dimOf} {Bm : Equiv.Perm V → Matrix (C.datum f conj).Reg (C.datum f conj).Reg L.K}
  {M : MoritaLines (C.datum f conj) laws} {rail : Letter → Bool}
  {table₀ : ℕ → (u v : Word) → Option (OExpr (C₀.datum f conj).signature (u.map C₀.lo) (v.map C₀.lo))}
  {Tr : ReplayTable L.K} {NT : NodeTables (C₀.datum f conj).signature} {states : Set MacroState}
  (D : RouteIslandC C₀ C f conj s laws Bm M rail table₀ Tr NT states)
  (readers : Fin (C₀.datum f conj).letters → ℕ) (act : Equiv.Perm V → (C.datum f conj).Perms → (C.datum f conj).Perms)
  (PT : DecoProgram) (DT : DecoReading (C.datum f conj))
  (hd₀ : ∀ a, C₀.lo (dualLetter a) = (C₀.datum f conj).dual (C₀.lo a)) (ws : WordProgram) (trLabel : ℕ) {d : ℕ}
  (hr : ∀ a, (C.datum f conj).readerCount a ≤ d) (code : (C.datum f conj).Perms ↪ Fin d)
  (A : Equiv.Perm V → Matrix (C.datum f conj).Reg (C.datum f conj).Reg L.K)
  (lo' : Letter → Fin (C.datum f conj).letters) (tl : Letter → Equiv.Perm V → Letter) (hrL : ∀ a, readers a ≤ d)
  (wp : CExpr (C₀.datum f conj).signature → List ℕ) (un : Fin (C.datum f conj).letters → Fin (C₀.datum f conj).letters)
  (Or Ir : ℕ → DecoSel (C.datum f conj) (C.datum f conj).Perms)

/-- **The condition of the walk of the private expression with the strip oracle values**:
the condition of the walk at the typed datum, and at a word node the strip oracle values of the island data. -/
def privQS : CExpr (C₀.datum f conj).signature → List (Fin d) → ℕ → Equiv.Perm V → Prop :=
  routeQtS (R₀ := C₀.datum f conj) (routeLiftedU C f conj s C₀) readers act PT DT C₀.lo hd₀ rail table₀ ws trLabel hr
    code A lo' tl hrL wp (laws := laws) (mat := routeMat C₀ f conj) Or Ir
    (routeStripOracle D ws trLabel PT DT Or)

/-- **A transport table reads line letters**: at a table of the transport label, the expansion has
line letters at every lift, the Morita lines of the island data. -/
def privTransLine (_I : RouteIslandC C₀ C f conj s laws Bm M rail table₀ Tr NT states)
    (t : CExpr (C₀.datum f conj).signature) : Prop :=
  ∀ l a b, t = .table l a b → l = trLabel → ∀ {E : Σ u v, OExpr (C₀.datum f conj).signature u v} {ps : List ℕ},
    CExpr.expandVars (datumExpansionAt C₀.lo hd₀ rail table₀) ws t = some (E, ps) →
      LineL M (routeLiftedU C f conj s C₀) E.2.2

/-- **The condition of the walk of the private expression outside the island cores**:
`privQS`, with the shapes of the oracle values at the read caps off the rails and the transport tables on line
letters. -/
def privQn (t : CExpr (C₀.datum f conj).signature) (y : List (Fin d)) (off : ℕ) (ρ : Equiv.Perm V) : Prop :=
  privQS D readers act PT DT hd₀ ws trLabel hr code A lo' tl hrL wp Or Ir t y off ρ ∧
    CapShapeQ (routeLiftedU C f conj s C₀) ws C₀.lo tl PT trLabel rail Or Ir t y off ρ ∧
    privTransLine hd₀ ws trLabel D t

/-- **The condition of the walk of the private expression at the blocks**: `privQS`, every cap at a
block off the rails, and the shapes of the oracle values at the read caps off the rails. -/
def privQb (t : CExpr (C₀.datum f conj).signature) (y : List (Fin d)) (off : ℕ) (ρ : Equiv.Perm V) : Prop :=
  privQS D readers act PT DT hd₀ ws trLabel hr code A lo' tl hrL wp Or Ir t y off ρ ∧ CapOffQ ws rail t y off ρ ∧
    CapShapeQ (routeLiftedU C f conj s C₀) ws C₀.lo tl PT trLabel rail Or Ir t y off ρ

/-- **The condition of the walk of the private expression at the nodes of the island cores**:
`privQS`, the tables of the cores (`CoreTab`), and at a word node the strip pair and the reading by reference of the
oracle value at a strip. -/
def privQo (t : CExpr (C₀.datum f conj).signature) (y : List (Fin d)) (off : ℕ) (ρ : Equiv.Perm V) : Prop :=
  privQS D readers act PT DT hd₀ ws trLabel hr code A lo' tl hrL wp Or Ir t y off ρ ∧
    CoreTab D.closeL D.localL D.stripL D.leafL D.Zs ws trLabel t ∧
    (IsWordNode t → StripPairW ws D.stripL t (DecoSel.den PT DT (Or off)) ∧
      StripRefAt ws PT (fun y => un (DT.lo y)) D.stripL D.stripOf t (Or off))

variable {D readers act PT DT hd₀ ws trLabel hr code A lo' tl hrL wp un Or Ir}

/-- The condition outside the island cores gives `privQS`. -/
theorem privQn.qs {t : CExpr (C₀.datum f conj).signature} {y : List (Fin d)} {off : ℕ} {ρ : Equiv.Perm V}
    (h : privQn D readers act PT DT hd₀ ws trLabel hr code A lo' tl hrL wp Or Ir t y off ρ) :
    privQS D readers act PT DT hd₀ ws trLabel hr code A lo' tl hrL wp Or Ir t y off ρ := h.1

/-- The condition at the blocks gives `privQS`. -/
theorem privQb.qs {t : CExpr (C₀.datum f conj).signature} {y : List (Fin d)} {off : ℕ} {ρ : Equiv.Perm V}
    (h : privQb D readers act PT DT hd₀ ws trLabel hr code A lo' tl hrL wp Or Ir t y off ρ) :
    privQS D readers act PT DT hd₀ ws trLabel hr code A lo' tl hrL wp Or Ir t y off ρ := h.1

/-- The condition at the nodes of the island cores gives `privQS`. -/
theorem privQo.qs {t : CExpr (C₀.datum f conj).signature} {y : List (Fin d)} {off : ℕ} {ρ : Equiv.Perm V}
    (h : privQo D readers act PT DT hd₀ ws trLabel hr code A lo' tl hrL wp un Or Ir t y off ρ) :
    privQS D readers act PT DT hd₀ ws trLabel hr code A lo' tl hrL wp Or Ir t y off ρ := h.1

/-- **Where `privQS` holds the node expands** over the expansion with the rail `rail`. -/
theorem privQS.expands {t : CExpr (C₀.datum f conj).signature} {y : List (Fin d)} {off : ℕ} {ρ : Equiv.Perm V}
    (h : privQS D readers act PT DT hd₀ ws trLabel hr code A lo' tl hrL wp Or Ir t y off ρ) :
    ∃ (E : Σ u v, OExpr (C₀.datum f conj).signature u v) (ps : List ℕ),
      CExpr.expandVars (datumExpansionAt C₀.lo hd₀ rail table₀) ws t = some (E, ps) :=
  let ⟨E, ps, hE, _⟩ := h.1.1
  ⟨E, ps, hE⟩

end Conds

end SymPlGH.Paper.Section14Record
