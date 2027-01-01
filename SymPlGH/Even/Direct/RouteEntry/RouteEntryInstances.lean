module

public import SymPlGH.Even.Direct.Route.RouteCutsAt
public import SymPlGH.Even.Direct.Route.RouteIslandLabels
public import SymPlGH.Even.Direct.Route.RouteOpenInputs
public import SymPlGH.Evaluation.Odd.Record.Even.EvenTokTests
public import SymPlGH.Even.Direct.Route.RouteIslandTD

/-!
# The island test of the route on tokens, and the tables of an entry on a ledger

Lemma 14.37 (the cores of the island owners are read by the island handle), Lemma 14.37.

The closure labels of the cores of a list (`coreCloseL` at `coreKindAt`) are read by a program: the first index of a
label among the labels of the cores, read in the list of their closure flags (`coreCloseLP`, `coreCloseLP_run`). With
it the island test on tokens reads the island cores of the route (`routeIslandTokP`, `routeIslandTokP_tokens`): a
composite whose first arm is a table entry at a closure label of the cores of the table of the route.

On every ledger whose values contain the factors of the island evaluation of the route (`routeEntryFactors`) the tables
of the island evaluation are chosen once (`RouteIslandC.ledgerTab`), with the hypotheses of the probe evaluator at
every instance (`RouteIslandC.ledgerTab_spec`, from `RouteIslandC.routeTables_of_ledger`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB LNB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run isNatProgram isNatProgram_run islandTokProgram islandTokProgram_tokens)

/-! ## The closure labels as a program -/

/-- The closure flags of a list of cores, in its order: `1` at a closure, `0` elsewhere. -/
def coreCloseFlags (ps : List (ℕ × CoreKind)) : List ℕ :=
  ps.map fun p => match p.2 with
    | .cl _ _ => 1
    | _ => 0

/-- **The closure flag at the first index of a label is the closure test of its first core.** -/
theorem getD_coreCloseFlags : ∀ (ps : List (ℕ × CoreKind)) (l : ℕ),
    (coreCloseFlags ps).getD ((ps.map Prod.fst).idxOf l) 0 = if coreCloseL (coreKindAt ps) l then 1 else 0
  | [], l => by simp [coreCloseFlags, coreKindAt, coreCloseL]
  | (a, k) :: ps, l => by
      by_cases h : a = l
      · subst h
        cases k <;> simp [coreCloseFlags, coreKindAt, coreCloseL]
      · have e1 : coreCloseL (coreKindAt ((a, k) :: ps)) l = coreCloseL (coreKindAt ps) l := by
          simp [coreCloseL, coreKindAt, h]
        have e2 : (((a, k) :: ps).map Prod.fst).idxOf l = (ps.map Prod.fst).idxOf l + 1 := by
          simp [h]
        rw [e1, ← getD_coreCloseFlags ps l, e2]
        simp only [coreCloseFlags, List.map_cons, List.getD_cons_succ]

/-- **The closure test of the cores of a list as a program**: the first index of a label among the labels of the cores,
read in the list of their closure flags. -/
def coreCloseLP (ps : List (ℕ × CoreKind)) : Program ℕ Bool NB BB :=
  isNatProgram (getDP ((firstIndexFramedList NB).comp ((Program.identity NB).fanout (constant NB LNB (ps.map Prod.fst))))
    (constant NB LNB (coreCloseFlags ps)) 0) 1

/-- Running the program `coreCloseLP ps` on `l` returns `coreCloseL (coreKindAt ps) l`. -/
theorem coreCloseLP_run (ps : List (ℕ × CoreKind)) (l : ℕ) :
    (coreCloseLP ps).run l = coreCloseL (coreKindAt ps) l := by
  simp only [coreCloseLP, isNatProgram_run, getDP_run, Program.comp_run, Program.fanout_run, Program.identity_run,
    constant_run, firstIndexFramedList_run, getD_coreCloseFlags]
  cases coreCloseL (coreKindAt ps) l <;> simp

/-! ## The island test of the route -/

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option quotPrecheck false in
/-- The untyped datum of the route read in the field of its letters. -/
local notation "R₀X" => (routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)

/-- **The island test of the route on the tokens of a subterm** (Lemma 14.37): a composite whose first arm is a table
entry at a closure label of the cores of the table of the route, read at any code of the slot permutations. -/
abbrev routeIslandTokP {d₀ : ℕ} (code₀ : (R₀X).Perms ↪ Fin d₀) :
    Program (List CToken) Bool (listBitEncoding ctokenBits) BB :=
  islandTokProgram code₀
    (coreCloseLP (coreList (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel))

/-- **The island test of the route reads its island cores** (Lemma 14.37): at the tokens of every subterm it is the
island test at the closure labels of the cores of the table of the route (`islandTokProgram_tokens`). -/
theorem routeIslandTokP_tokens {d₀ : ℕ} (code₀ : (R₀X).Perms ↪ Fin d₀) (s : CExpr (R₀X).signature) :
    (routeIslandTokP X code₀).run s.tokens =
      isIslandC (coreCloseL (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel))
        s :=
  islandTokProgram_tokens code₀ (coreCloseLP _) (coreCloseLP_run _) s

end Route

/-! ## The tables of an entry on a ledger -/

section Tables

variable {V : Type} [Fintype V] [DecidableEq V] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ} {L : ExactFieldPresentation} [StarRing L.K]
  {C : EvenDatumCore K' e names dimOf} {TD : EvenDatumCore K' e (typedNames V names) (typedDimOf dimOf)}
  {f : ℂ → L.K} {conj : L.K →+* L.K} {s : Letter → Equiv.Perm V} {laws : (TD.datum f conj).Laws}
  {B : Equiv.Perm V → Matrix (TD.datum f conj).Reg (TD.datum f conj).Reg L.K}
  {M : MoritaLines (TD.datum f conj) laws} {rail : Letter → Bool}
  {table : ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo))}
  {T : ReplayTable L.K} {NT : NodeTables (C.datum f conj).signature} {states : Set MacroState}

namespace RouteIslandC

variable (D : RouteIslandC C TD f conj s laws B M rail table T NT states)
  (I : (routeLifted TD f conj s).CouponImage (routeMat C f conj))
  (hU : ∀ l u v e', table l u v = some e' → Expr.Untwisted (routeLifted TD f conj s).σ e') (railT : Letter → Bool)
  (hB1 : B 1 = 1) {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize) {nT : ℕ}
  {S : CouponSignature nT} {H : Type} [Finite H] {readers : Fin nT → ℕ}
  (rowL : H → ∀ {u v : List (Fin nT)} (e : OExpr S u v), Expr.Labels (TD.datum f conj).Perms readers e →
    (TD.datum f conj).Perms → H → ∀ tu tv : List (Σ a : Fin nT, Fin (readers a)), tu.map Sigma.fst = u →
      tv.map Sigma.fst = v → Fin M.blocks → M.FullRow)
  (n : ℕ) (rep : Fin n → M.FullRow) (hrep : ∀ r, rep r ≠ 0) (inBlock outCol : Fin n → Fin M.blocks)
  (hin : ∀ r q, rep r q ≠ 0 → q.1.1 = inBlock r) (hout' : ∀ r q, rep r q ≠ 0 → q.2.2.1 = outCol r)
  (hbank : ProbeRowBank ML (D.K + 2)) {Λ : Type} [CommGroup Λ] (val : Λ →* L.Kˣ)
  (hval : ∀ c ∈ D.routeEntryFactors I hU railT hB1 ML rowL n rep hrep inBlock outCol hin hout' hbank,
    ∃ g : Λ, ((val g : L.Kˣ) : L.K) = c)

/-- **The tables of the island evaluation of the route on a ledger** whose values contain its factors (Lemma 14.37),
chosen once. -/
def ledgerTab : EvenTables M hsize Λ val :=
  Classical.choose (D.routeTables_of_ledger I hU railT hB1 ML rowL n rep hrep inBlock outCol hin hout' hbank val hval)

set_option quotPrecheck false in
/-- The tables of the island evaluation of the route on the ledger. -/
local notation "LT" => D.ledgerTab I hU railT hB1 ML rowL n rep hrep inBlock outCol hin hout' hbank val hval

end RouteIslandC

end Tables

end SymPlGH.Record.Direct
