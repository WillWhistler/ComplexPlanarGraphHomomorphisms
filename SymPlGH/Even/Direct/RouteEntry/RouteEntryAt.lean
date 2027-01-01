module

public import SymPlGH.Even.Direct.Route.RouteLegWalk
public import SymPlGH.Even.Direct.RouteEntry.RouteEntryTD
public import SymPlGH.Even.Direct.Route.RouteOpenInputs
public import SymPlGH.Even.Direct.ScalarLedgerOps
public import SymPlGH.Even.Direct.Route.RouteLiftedU
public import SymPlGH.Even.Direct.TD.TDEntryGate

/-!
# The entry of the record of the text at the route

Lemmas 14.34, 14.36 and 14.37, at the lifts of the letters
(Section 14).

The facts of the evaluator at the lifts at a tuple (`EntryEvalFacts`: the row laws, the flow, the bank, the leaves,
the root reading, the labelling of the tuple) give the marginal of the record of the text as the value of every entry
that is there the root entry of the evaluator (`EntryEvalFacts.value`, from `entry_value_at_on`). The facts of the walk
at the lifts at an environment (`TDLegWalk`: the leaf functions, the term operations, the traces, the condition at the
root and the cap), with the environment program reading off the expression, the decorated program and the base, make
the program of an entry return that root entry on its domain (`TDLegWalk.entry_run`, from `tdEntryP_run_walk_alg`), and
the entry gated by the domain and the carried positions (`gatedEntryP`) is that root entry where both tests hold; the
output handle of the walk is any handle the walk facts hold for.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CompressedExpansion OExpr)
open SymPlGH.Evaluation.Summation (marginal)
open scoped BigOperators

section Eval

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] {readers : Fin n → ℕ}
  {d : ℕ} (code : R.Perms ↪ Fin d) (act : H → R.Perms → R.Perms) (inProgram outP : CExpr S → H)
  (ws : SymPlGH.Record.Direct.WordProgram)
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}
  (AL : LiftSelAlg n readers R.Perms H mv) (T : EvenTables M hsize Λ val) (carries : Fin S.coupons → Bool)
  (island : CExpr S → Bool) (hr : ∀ a, R.readerCount a ≤ d) (hrL : ∀ a, readers a ≤ d)
  {X : CompressedExpansion S} {wp : CExpr S → List ℕ} {A : SelAlg R} {Q : CExpr S → A.Sel → Prop}
  {lift : Fin n → H}
  {Cons : H → ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels R.Perms readers e → Prop}
  {Line : H → ∀ {u v : List (Fin n)}, Expr S u v → Prop} {Keeps : H → ∀ {u v : List (Fin n)}, Expr S u v → Prop}
  {outSelL : H → ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels R.Perms readers e →
    List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}
  {rowL : H → ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels R.Perms readers e → R.Perms → H →
    ∀ tu tv : List (Σ a : Fin n, Fin (readers a)), tu.map Sigma.fst = u → tv.map Sigma.fst = v →
      Fin M.blocks → M.FullRow}

variable (X wp Q lift Cons Line Keeps outSelL rowL) in
/-- **The facts of the evaluator at the lifts at a tuple** (Lemmas 14.34, 14.36 and 14.37): the hypotheses of
`entry_value_at_on` on the domain, for the closed expansion `e` of the expression `c` with listed coordinates `ps`,
the record `rec` and the tuple `z`: the row laws, the permutations of the nodes, the flow, an invariant `OI` of the
inputs of the nodes passed by the composites and the tensor products and entered from the flow, under which the
leaves output their selected words, the bank and the leaves of the evaluator, the root reading of the record, its
live labellings and the labelling of the tuple, for the leaves read by `OR`. -/
structure EntryEvalFacts (OR : CExpr S → Prop) (tw : ℕ → A.Sel)
    (HoutL : CExpr S → List (Fin d) → ℕ → H → AL.Sel → AL.Sel)
    (HL : CExpr S → List (Fin d) → ℕ → H → R.Perms → H → AL.Sel → Fin M.blocks → T.Entry)
    (Flow : CExpr S → List (Fin d) → ℕ → H → R.Perms → H → AL.Sel → Prop) (c : CExpr S) (e : OExpr S [] [])
    (ps : List ℕ) (rec : Expr.Labels R.Perms readers e → L.K) (c₀ : Fin M.blocks) (z : Fin ps.length → Fin d) :
    Type where
  RL : LiftedRowLaws hsize lift act mv Cons Line Keeps outSelL rowL
  hinP : ∀ (c : CExpr S) {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X ws c = some (E, ps) →
      inProgram c = wordPerm lift E.1
  houtP : ∀ (c : CExpr S) {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X ws c = some (E, ps) →
      outP c = wordPerm lift E.2.1
  htop : ∀ c : CExpr S, IsLeafC c → (∀ k, c ≠ .occ k) → ∀ {E : Σ u v, OExpr S u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → ∀ (ρ : H) (ℓ : Expr.Labels R.Perms readers E.2.2),
        Cons ρ E.2.2 ℓ → Expr.top E.2.2 ℓ = 1
  hwb : ∀ c : CExpr S, IsWordNode c → ∀ {E : Σ u v, OExpr S u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → ∀ p ∈ wp c, p < Expr.arity E.2.2
  OI : CExpr S → List (Fin d) → ℕ → H → AL.Sel → Prop
  hOIc : ∀ (f g : CExpr S) (y : List (Fin d)) (off : ℕ) (ρ : H) (σ : AL.Sel), OI (.comp f g) y off ρ σ →
      OI f (y.take (nVars f)) off ρ σ ∧
        OI g (y.drop (nVars f)) (off + nWord f) ρ (outOL code act inProgram outP ws AL HoutL f (y.take (nVars f)) off ρ σ)
  hOIt : ∀ (f g : CExpr S) (y : List (Fin d)) (off : ℕ) (ρ : H) (σ : AL.Sel), OI (.tensor f g) y off ρ σ →
      OI f (y.take (nVars f)) off (permLift (outP g) ρ)
          (AL.move (topCL code act inProgram outP g (y.drop (nVars f)) ρ) (permLift (inProgram f) (permLift (outP g) ρ))
            (AL.take (inLen ws f) σ)) ∧
        OI g (y.drop (nVars f)) (off + nWord f) ρ (AL.drop (inLen ws f) σ)
  hout : ∀ (c : CExpr S), IsLeafC c → ∀ {E : Σ u v, OExpr S u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → ∀ (ρ : H) (ℓ : Expr.Labels R.Perms readers E.2.2)
        (y : List (Fin d)) (off : ℕ), Cons ρ E.2.2 ℓ → Agrees code hrL E.2.2 ℓ ps y → OracleFits wp A tw Q c off →
        Agrees code hrL E.2.2 ℓ (wordCoords ws X wp c) (oracleTurns hr A tw c off) →
        ∀ (σ : AL.Sel) (tu : List (Σ a : Fin n, Fin (readers a))), AL.den σ = tu → tu.map Sigma.fst = E.1 →
          OI c y off ρ σ → AL.den (HoutL c y off ρ σ) = outSelL ρ E.2.2 ℓ tu
  hflow_comp : ∀ (f g : CExpr S) (y : List (Fin d)) (off : ℕ) (ρ : H) (h : R.Perms) (s : H)
      (σ : AL.Sel) {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X ws (.comp f g) = some (E, ps) →
      (island (.comp f g) || occReadNode carries f g) = false → Flow (.comp f g) y off ρ h s σ →
        Flow f (y.take (nVars f)) off ρ h s σ ∧
          Flow g (y.drop (nVars f)) (off + nWord f) ρ 1 1
            (outOL code act inProgram outP ws AL HoutL f (y.take (nVars f)) off ρ (AL.move h (permLift (inProgram f) ρ) σ))
  hflow_oi : ∀ (f g : CExpr S) (y : List (Fin d)) (off : ℕ) (ρ : H) (h : R.Perms) (s : H) (σ : AL.Sel)
      {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X ws (.comp f g) = some (E, ps) →
      (island (.comp f g) || occReadNode carries f g) = false → Flow (.comp f g) y off ρ h s σ →
        OI f (y.take (nVars f)) off ρ (AL.move h (permLift (inProgram f) ρ) σ)
  hflow_tensor : ∀ (f g : CExpr S) (y : List (Fin d)) (off : ℕ) (ρ : H) (h : R.Perms) (s : H)
      (σ : AL.Sel) {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X ws (.tensor f g) = some (E, ps) →
      Flow (.tensor f g) y off ρ h s σ →
        Flow f (y.take (nVars f)) off (permLift (outP g) ρ)
            (topCL code act inProgram outP g (y.drop (nVars f)) ρ * act (permTwist (inProgram g) (outP g) ρ) h)
            (permTwist (inProgram g) (outP g) ρ * s) (AL.take (inLen ws f) σ) ∧
          Flow g (y.drop (nVars f)) (off + nWord f) ρ h s (AL.drop (inLen ws f) σ)
  hflow_line : ∀ (c : CExpr S) (y : List (Fin d)) (off : ℕ) (ρ : H) (h : R.Perms) (s : H)
      (σ : AL.Sel) {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X ws c = some (E, ps) →
        Flow c y off ρ h s σ → Line ρ E.2.2
  hOR_comp : ∀ f g : CExpr S, OR (.comp f g) → (island (.comp f g) || occReadNode carries f g) = false →
      OR f ∧ OR g
  hOR_tensor : ∀ f g : CExpr S, OR (.tensor f g) → OR f ∧ OR g
  hkeeps : ∀ (c : CExpr S), OR c → ∀ {E : Σ u v, OExpr S u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → ∀ (y : List (Fin d)) (off : ℕ) (ρ : H) (h : R.Perms) (s : H)
        (σ : AL.Sel), Flow c y off ρ h s σ → Keeps ρ E.2.2
  hbank : ∀ (c : CExpr S) {E : Σ u v, OExpr S u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) →
      ∀ (y : List (Fin d)) (off : ℕ) (ρ : H) (h : R.Perms) (s : H) (σ : AL.Sel), Flow c y off ρ h s σ →
      ∀ (ℓ : Expr.Labels R.Perms readers E.2.2) (tu tv : List (Σ a : Fin n, Fin (readers a)))
        (eu : tu.map Sigma.fst = E.1) (ev : tv.map Sigma.fst = E.2.1) (col : Fin M.blocks), Cons ρ E.2.2 ℓ →
        Keeps ρ E.2.2 → tv = outSelL ρ E.2.2 ℓ (mv h (leftLift lift E.1 ρ) tu) →
          InLines T.rep (rowL ρ E.2.2 ℓ h s tu tv eu ev col)
  hleaf : ∀ (c : CExpr S), IsEvalLeaf carries island c → OR c →
      ∀ {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X ws c = some (E, ps) →
      ∀ (ρ : H) (ℓ : Expr.Labels R.Perms readers E.2.2) (y : List (Fin d)) (off : ℕ), Cons ρ E.2.2 ℓ →
        Agrees code hrL E.2.2 ℓ ps y → OracleFits wp A tw Q c off →
        Agrees code hrL E.2.2 ℓ (wordCoords ws X wp c) (oracleTurns hr A tw c off) →
        ∀ (h : R.Perms) (s : H) (σ : AL.Sel) (tu : List (Σ a : Fin n, Fin (readers a))), AL.den σ = tu →
        Flow c y off ρ h s σ →
        ∀ (eu : tu.map Sigma.fst = E.1) (tv : List (Σ a : Fin n, Fin (readers a))) (ev : tv.map Sigma.fst = E.2.1)
          (col : Fin M.blocks), tv = outSelL ρ E.2.2 ℓ (mv h (leftLift lift E.1 ρ) tu) →
          T.Represents (HL c y off ρ h s σ col) (rowL ρ E.2.2 ℓ h s tu tv eu ev col)
  ho : OR c
  hroot : ∀ ℓ, Cons 1 e ℓ → rec ℓ = M.rootRead hsize c₀ (rowL 1 e ℓ 1 1 [] [] rfl rfl c₀)
  hcons : ∀ ℓ, rec ℓ ≠ 0 → Cons 1 e ℓ
  huniq : ∀ (ℓ ℓ' : Expr.Labels R.Perms readers e) (y τ : List (Fin d)), Cons 1 e ℓ → Cons 1 e ℓ' →
      Agrees code hrL e ℓ ps y → Agrees code hrL e ℓ' ps y → Agrees code hrL e ℓ (wordCoords ws X wp c) τ →
      Agrees code hrL e ℓ' (wordCoords ws X wp c) τ → ℓ = ℓ'
  hfit : OracleFits wp A tw Q c 0
  hflow0 : Flow c (List.ofFn z) 0 1 1 1 (AL.lit [])
  hdef : ∃ ℓ, Cons 1 e ℓ ∧ Agrees code hrL e ℓ ps (List.ofFn z) ∧
      Agrees code hrL e ℓ (wordCoords ws X wp c) (oracleTurns hr A tw c 0)
  hlive : ∀ ℓ, Cons 1 e ℓ → Agrees code hrL e ℓ ps (List.ofFn z) → rec ℓ ≠ 0 →
      Agrees code hrL e ℓ (wordCoords ws X wp c) (oracleTurns hr A tw c 0)

variable {code act inProgram outP ws AL T carries island hr hrL}

open Classical in
/-- **An entry that is the root entry of the evaluator at a tuple has the marginal of the record as its value
there** (Lemmas 14.34, 14.36 and 14.37; `entry_value_at_on` on the domain). -/
theorem EntryEvalFacts.value {OR : CExpr S → Prop} {tw : ℕ → A.Sel}
    {HoutL : CExpr S → List (Fin d) → ℕ → H → AL.Sel → AL.Sel}
    {HL : CExpr S → List (Fin d) → ℕ → H → R.Perms → H → AL.Sel → Fin M.blocks → T.Entry}
    {Flow : CExpr S → List (Fin d) → ℕ → H → R.Perms → H → AL.Sel → Prop} {c : CExpr S} {e : OExpr S [] []}
    {ps : List ℕ} {rec : Expr.Labels R.Perms readers e → L.K} {c₀ : Fin M.blocks} {z : Fin ps.length → Fin d}
    (F : EntryEvalFacts code act inProgram outP ws AL T carries island hr hrL X wp Q lift Cons Line Keeps outSelL rowL OR
      tw HoutL HL Flow c e ps rec c₀ z)
    (hE : CExpr.expandVars X ws c = some (⟨[], [], e⟩, ps)) {I : Type} (run : I × List (Fin d) → Option Λ) (x : I)
    (hrun : run (x, List.ofFn z) =
      (T.rootE c₀ (evalOL code act inProgram outP ws AL HoutL T HL carries island c (List.ofFn z) 0 1 1 1
        (AL.lit []) c₀)).bind id) :
    (run (x, List.ofFn z)).elim 0 (fun g => ((val g : L.Kˣ) : L.K)) =
      marginal (CExpr.selectOf X ws hE) (Expr.tupleRecord code rec) z :=
  entry_value_at_on code act inProgram outP ws AL T carries island hr hrL run x tw F.RL F.hinP F.houtP F.htop F.hwb
    F.OI F.hOIc F.hOIt F.hout F.hflow_comp F.hflow_oi F.hflow_tensor F.hflow_line OR F.hOR_comp F.hOR_tensor F.hkeeps
    F.hbank F.hleaf F.ho hE rec c₀
    F.hroot F.hcons F.huniq z True (fun h => absurd trivial h) (fun _ => F.hfit) (fun _ => F.hflow0)
    (fun _ => F.hdef) (fun _ => F.hlive) (fun _ => hrun) (fun h => absurd trivial h)

end Eval

end SymPlGH.Evaluation.Odd.Record

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen SymPlGH.Statement
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB PB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps Tok WEnvL wenvLBits WFrame wgFrBits LiftSt liftStBits colBits
  SmallToks ntok WRes wgRsBits)

section Run

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (LB : LedgerOps Λ) (Gl : List ℕ) (R₀ : RecordDatum L) (H : Type) [Group H] [Fintype H] [DecidableEq H] (d : ℕ)
  (T : LiftedLetters RT R₀.letters H) (readers : Fin R₀.letters → ℕ)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a) (un : Fin RT.letters → Fin R₀.letters)
  (hun : ∀ x, RT.readerCount x = readers (un x)) (act : H → RT.Perms → RT.Perms)
  (leafRP leafOP : Program (WEnvL Tb Gl R₀ H d × WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H))))
    (WRes (Fin M.blocks → Tb.Entry) (List (Tok RT × (H × H))))
    (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (wgFrBits (liftStBits RT H) (aToksBits RT H)))
    (wgRsBits (aToksBits RT H) Tb LB))
  (islandColP : Program (WEnvL Tb Gl R₀ H d × (WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H))) ×
      List (Tok RT × (H × H)))) (Fin M.blocks → Tb.Entry)
    (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (prodBitEncoding (wgFrBits (liftStBits RT H) (aToksBits RT H))
      (aToksBits RT H))) (colBits Tb LB))
  (islandTokProgram : Program (List CToken) Bool (listBitEncoding ctokenBits) BB)
  (carriesC : Fin R₀.signature.coupons → Bool)
  {I : Type} (eI : BitEncoding I)
  (envInP : Program (I × List (Fin d)) (((CExpr R₀.signature × DecoProgram) × List (Fin d)) × EvenProg.TDBase Tb Gl)
    (prodBitEncoding eI (listBitEncoding (finBitEncoding d))) (EvenProg.envLInBits Tb LB Gl (R₀ := R₀) (d := d)))
  (domP : Program (I × List (Fin d)) Bool (prodBitEncoding eI (listBitEncoding (finBitEncoding d))) BB)
  (X : CompressedExpansion R₀.signature) (letterP : Program (ℕ × Bool) ℕ PB NB)
  (letter_run : ∀ x, letterP.run x = (X.letterOf x).val) (code : RT.Perms ↪ Fin d) {d₀ : ℕ}
  (code₀ : R₀.Perms ↪ Fin d₀)
  (mvProgram : ATokMoveEP T readers hreaders un hun act (wenvLBits Tb LB Gl R₀ H d))
  {Z : Type} (A : Z → LiftSelAlg R₀.letters readers RT.Perms H (T.moveSel readers hreaders))
  (tm : (z : Z) → (A z).Sel → DecoSel RT RT.Perms)
  (Cw ew : ℕ)

local notation "EL" => WEnvL Tb Gl R₀ H d

/-- The selected words at the lifts at the readings of the tuples, with their terms `tm`. -/
local notation "ALZ" => A

variable {Tb LB Gl R₀ H d T readers hreaders un hun act leafRP leafOP islandColP islandTokProgram carriesC eI envInP domP
  zstarProgram X letterP letter_run code code₀ mvProgram A tm Cw ew}

/-- **On its domain the program of an entry returns the root entry of the evaluator at the lifts**
(Lemmas 14.36 and 14.37; `tdEntryP_run_walk_alg`): at a tuple where the environment program reads off the
expression, the decorated program and the base, the tuple has at most the variables of the expression, `e` is the
environment of the leaves, and the walk facts hold at `e`. -/
theorem TDLegWalk.entry_run {x : I} {y : List (Fin d)} {c : CExpr R₀.signature} {P₀ : DecoProgram}
    {b : EvenProg.TDBase Tb Gl} {z : Z}
    {HoutL : (z : Z) → CExpr R₀.signature → List (Fin d) → ℕ → H → ((ALZ) z).Sel → ((ALZ) z).Sel}
    {isIslandC : CExpr R₀.signature → Bool} {e : EL}
    (W : TDLegWalk Tb LB Gl R₀ H d T readers hreaders un hun act leafRP leafOP islandColP islandTokProgram carriesC X code
      mvProgram (ALZ) tm Cw ew y c P₀ z HoutL isIslandC e)
    (hlit : tm z (((ALZ) z).lit []) = DecoSel.lit (retypeSel T readers hreaders [])) (hdom : domP.run (x, y) = true)
      (henv : envInP.run (x, y) = (((c, P₀), y), b)) (hy : y.length ≤ nVars c)
    (he : (EvenProg.envLP Tb LB Gl T X letterP letter_run code act code₀).run (((c, P₀), y), b) = e)
    (c₀ : Fin M.blocks) :
    (tdEntryP Tb LB Gl R₀ H d T readers hreaders un hun act leafRP leafOP islandColP islandTokProgram carriesC mvProgram eI envInP
      domP X letterP letter_run code code₀ Cw ew c₀).run (x, y) =
      (Tb.rootE c₀ (evalOL code act (EvenProg.inPC T X (eraseDecorated P₀))
        (EvenProg.outPC T X (eraseDecorated P₀)) (eraseDecorated P₀) ((ALZ) z) (HoutL z) Tb W.HL carriesC isIslandC
        c y 0 1 1 1 (((ALZ) z).lit []) c₀)).bind id :=
  tdEntryP_run_walk_alg Tb LB Gl R₀ H d T readers hreaders un hun act leafRP leafOP islandColP islandTokProgram carriesC mvProgram
    eI envInP domP X letterP letter_run code code₀ (A z) (tm z) hlit W.K0 W.K1 Cw ew c₀ x y hdom c P₀ b henv hy e he
    (HoutL z) W.HL isIslandC W.hisl W.C W.C' W.lv W.ops W.so W.hfl W.hone W.hCw W.hew W.hLW W.hJB W.hKn

end Run

section Ledger

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (LB : LedgerOps Λ) (Gl : List ℕ) (R₀ : RecordDatum L) (H : Type) [Group H] [Fintype H] [DecidableEq H] (d : ℕ)
  (T : LiftedLetters RT R₀.letters H) (readers : Fin R₀.letters → ℕ)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a) (un : Fin RT.letters → Fin R₀.letters)
  (hun : ∀ x, RT.readerCount x = readers (un x)) (act : H → RT.Perms → RT.Perms)
  (leafRP leafOP : Program (WEnvL Tb Gl R₀ H d × WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H))))
    (WRes (Fin M.blocks → Tb.Entry) (List (Tok RT × (H × H))))
    (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (wgFrBits (liftStBits RT H) (aToksBits RT H)))
    (wgRsBits (aToksBits RT H) Tb LB))
  (islandColP : Program (WEnvL Tb Gl R₀ H d × (WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H))) ×
      List (Tok RT × (H × H)))) (Fin M.blocks → Tb.Entry)
    (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (prodBitEncoding (wgFrBits (liftStBits RT H) (aToksBits RT H))
      (aToksBits RT H))) (colBits Tb LB))
  (islandTokProgram : Program (List CToken) Bool (listBitEncoding ctokenBits) BB)
  (carriesC : Fin R₀.signature.coupons → Bool)
  {I : Type} (eI : BitEncoding I)
  (envInP : Program (I × List (Fin d)) (((CExpr R₀.signature × DecoProgram) × List (Fin d)) × EvenProg.TDBase Tb Gl)
    (prodBitEncoding eI (listBitEncoding (finBitEncoding d))) (EvenProg.envLInBits Tb LB Gl (R₀ := R₀) (d := d)))
  (domP : Program (I × List (Fin d)) Bool (prodBitEncoding eI (listBitEncoding (finBitEncoding d))) BB)
  (zstarProgram : Program (I × List (Fin d)) Bool (prodBitEncoding eI (listBitEncoding (finBitEncoding d))) BB)
  (X : CompressedExpansion R₀.signature) (letterP : Program (ℕ × Bool) ℕ PB NB)
  (letter_run : ∀ x, letterP.run x = (X.letterOf x).val) (code : RT.Perms ↪ Fin d) {d₀ : ℕ}
  (code₀ : R₀.Perms ↪ Fin d₀)
  (mvProgram : ATokMoveEP T readers hreaders un hun act (wenvLBits Tb LB Gl R₀ H d))
  (Cw ew : ℕ) (c₀ : Fin M.blocks) (hrL : ∀ a, readers a ≤ d)
  (wsOf : I → WordProgram) (cOf : I → CExpr R₀.signature)

local notation "EL" => WEnvL Tb Gl R₀ H d

/-- **The facts of an entry at a tuple of its domain** (Lemmas 14.36 and 14.37): at the input `x` and the tuple `z`
of the listed coordinates `ps` of the closed expansion `E` of the expression `cOf x` over `wsOf x`, the environment
program reads off an expression `c`, a decorated program `P₀` and a base with the same expansion; the selected words
at the lifts form an algebra `AT` with terms `tmT` whose empty word has the literal term; the walk facts hold at the
environment of the leaves for an output handle `HoutL` and the move program `mvProgram` (`TDLegWalk`); and the facts of
the evaluator at the lifts hold for the record `rec` (`EntryEvalFacts`). -/
structure TDEntryTuple (x : I) {E : OExpr R₀.signature [] []} {ps : List ℕ} (z : Fin ps.length → Fin d)
    (rec : SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms readers E → L.K) : Type 1 where
  c : CExpr R₀.signature
  P₀ : DecoProgram
  b : EvenProg.TDBase Tb Gl
  henv : envInP.run (x, List.ofFn z) = (((c, P₀), List.ofFn z), b)
  hy : (List.ofFn z).length ≤ nVars c
  e : EL
  he : (EvenProg.envLP Tb LB Gl T X letterP letter_run code act code₀).run (((c, P₀), List.ofFn z), b) = e
  hexp : CExpr.expandVars X (eraseDecorated P₀) c = CExpr.expandVars X (wsOf x) (cOf x)
  AT : LiftSelAlg R₀.letters readers RT.Perms H (T.moveSel readers hreaders)
  tmT : AT.Sel → DecoSel RT RT.Perms
  hlitT : tmT (AT.lit []) = DecoSel.lit (retypeSel T readers hreaders [])
  HoutL : (_ : Unit) → CExpr R₀.signature → List (Fin d) → ℕ → H → AT.Sel → AT.Sel
  isIslandC : CExpr R₀.signature → Bool
  W : TDLegWalk Tb LB Gl R₀ H d T readers hreaders un hun act leafRP leafOP islandColP islandTokProgram carriesC X code
    mvProgram (fun _ : Unit => AT) (fun _ σ => tmT σ) Cw ew
    (List.ofFn z) c P₀ () HoutL isIslandC e
  hr : ∀ a, RT.readerCount a ≤ d
  A : SelAlg RT
  tw : ℕ → A.Sel
  wp : CExpr R₀.signature → List ℕ
  Q : CExpr R₀.signature → A.Sel → Prop
  lift : Fin R₀.letters → H
  Cons : H → ∀ {u v : List (Fin R₀.letters)} (e : SymPlGH.Evaluation.Odd.Record.Expr R₀.signature u v),
    SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms readers e → Prop
  Line : H → ∀ {u v : List (Fin R₀.letters)}, SymPlGH.Evaluation.Odd.Record.Expr R₀.signature u v → Prop
  Keeps : H → ∀ {u v : List (Fin R₀.letters)}, SymPlGH.Evaluation.Odd.Record.Expr R₀.signature u v → Prop
  outSelL : H → ∀ {u v : List (Fin R₀.letters)} (e : SymPlGH.Evaluation.Odd.Record.Expr R₀.signature u v),
    SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms readers e →
      List (Σ a : Fin R₀.letters, Fin (readers a)) → List (Σ a : Fin R₀.letters, Fin (readers a))
  rowL : H → ∀ {u v : List (Fin R₀.letters)} (e : SymPlGH.Evaluation.Odd.Record.Expr R₀.signature u v),
    SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms readers e → RT.Perms → H →
      ∀ tu tv : List (Σ a : Fin R₀.letters, Fin (readers a)), tu.map Sigma.fst = u → tv.map Sigma.fst = v →
        Fin M.blocks → M.FullRow
  OR : CExpr R₀.signature → Prop
  Flow : CExpr R₀.signature → List (Fin d) → ℕ → H → RT.Perms → H →
    AT.Sel → Prop
  eval : EntryEvalFacts code act (EvenProg.inPC T X (eraseDecorated P₀)) (EvenProg.outPC T X (eraseDecorated P₀))
    (eraseDecorated P₀) AT Tb carriesC isIslandC hr
    hrL X wp Q lift Cons Line Keeps outSelL rowL OR tw (HoutL ()) W.HL Flow c E ps rec c₀ z

open Classical in
/-- **The facts of an entry on every input** (Lemmas 14.36 and 14.37): at every input `x` and every tuple of the
listed coordinates of the closed expansion of `cOf x` over `wsOf x`, off the domain, and on the domain off the
tuples whose positions are carried (the test `zstarProgram`, the domain `Z_*`), no labelling agreeing with the tuple has a
nonzero record, and on the domain at the tuples whose positions are carried the facts of the entry at the tuple hold
(`TDEntryTuple`). -/
structure TDEntryLedger
    (recOf : ∀ E : OExpr R₀.signature [] [], SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms readers E → L.K) :
    Prop where
  off : ∀ x {E : OExpr R₀.signature [] []} {ps : List ℕ},
    CExpr.expandVars X (wsOf x) (cOf x) = some (⟨[], [], E⟩, ps) → ∀ z : Fin ps.length → Fin d,
      domP.run (x, List.ofFn z) = false →
        ∑ ℓ, (if Agrees code hrL E ℓ ps (List.ofFn z) then recOf E ℓ else 0) = 0
  offZ : ∀ x {E : OExpr R₀.signature [] []} {ps : List ℕ},
    CExpr.expandVars X (wsOf x) (cOf x) = some (⟨[], [], E⟩, ps) → ∀ z : Fin ps.length → Fin d,
      domP.run (x, List.ofFn z) = true → zstarProgram.run (x, List.ofFn z) = false →
        ∑ ℓ, (if Agrees code hrL E ℓ ps (List.ofFn z) then recOf E ℓ else 0) = 0
  on : ∀ x {E : OExpr R₀.signature [] []} {ps : List ℕ},
    CExpr.expandVars X (wsOf x) (cOf x) = some (⟨[], [], E⟩, ps) → ∀ z : Fin ps.length → Fin d,
      domP.run (x, List.ofFn z) = true → zstarProgram.run (x, List.ofFn z) = true →
        Nonempty (TDEntryTuple Tb LB Gl R₀ H d T readers hreaders un hun act leafRP leafOP islandColP islandTokProgram
          carriesC eI envInP X letterP letter_run code code₀ mvProgram Cw ew c₀ hrL wsOf cOf x z (recOf E))

variable {Tb LB Gl R₀ H d T readers hreaders un hun act leafRP leafOP islandColP islandTokProgram carriesC eI envInP domP
  zstarProgram X letterP letter_run code code₀ mvProgram Cw ew c₀ hrL wsOf cOf}

/-- The selection of the variables of a closed expansion is read off its listed coordinates alone. -/
theorem selectOf_congr {ws ws' : WordProgram} {c c' : CExpr R₀.signature} {E : Σ u v, OExpr R₀.signature u v}
    {ps : List ℕ} (h : CExpr.expandVars X ws c = some (E, ps)) (h' : CExpr.expandVars X ws' c' = some (E, ps)) :
    CExpr.selectOf X ws h = CExpr.selectOf X ws' h' :=
  Function.Embedding.ext fun _ => rfl

open Classical in
/-- **An entry with these facts has the marginal of the record as its value at every tuple**
(Lemmas 14.34, 14.36 and 14.37): the program of the entry gated by the domain and the carried positions
(`gatedEntryP`); off them both vanish (`gatedEntryProgram_run_of_not`, `routeMarginal_eq_zero`); on them the program
returns the root entry of the evaluator (`gatedEntryProgram_run_of`, `TDLegWalk.entry_run`), whose value is the marginal
(`EntryEvalFacts.value`), the expansion of the environment being that of the input. -/
theorem TDEntryLedger.value
    {recOf : ∀ E : OExpr R₀.signature [] [], SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms readers E → L.K}
    (Lg : TDEntryLedger Tb LB Gl R₀ H d T readers hreaders un hun act leafRP leafOP islandColP islandTokProgram carriesC eI
      envInP domP zstarProgram X letterP letter_run code code₀ mvProgram Cw ew c₀ hrL wsOf cOf recOf)
    (x : I) {E : OExpr R₀.signature [] []} {ps : List ℕ}
    (hE : CExpr.expandVars X (wsOf x) (cOf x) = some (⟨[], [], E⟩, ps)) (z : Fin ps.length → Fin d) :
    ((gatedEntryP domP zstarProgram (tdEntryP Tb LB Gl R₀ H d T readers hreaders un hun act leafRP leafOP islandColP
      islandTokProgram carriesC mvProgram eI envInP domP X letterP letter_run code code₀ Cw ew c₀)).run (x, List.ofFn z)).elim 0
        (fun g => ((val g : L.Kˣ) : L.K)) =
      marginal (CExpr.selectOf X (wsOf x) hE) (SymPlGH.Evaluation.Odd.Record.Expr.tupleRecord code (recOf E)) z := by
  have hdI : ∀ q, domP.run q = true ↔ domP.run q = true := fun _ => Iff.rfl
  have hzI : ∀ q, domP.run q = true → (zstarProgram.run q = true ↔ zstarProgram.run q = true) := fun _ _ => Iff.rfl
  by_cases hdz : domP.run (x, List.ofFn z) = true ∧ zstarProgram.run (x, List.ofFn z) = true
  · rw [gatedEntryProgram_run_of hdI hzI hdz]
    obtain ⟨t⟩ := Lg.on x hE z hdz.1 hdz.2
    have hE' : CExpr.expandVars X (eraseDecorated t.P₀) t.c = some (⟨[], [], E⟩, ps) := t.hexp.trans hE
    rw [selectOf_congr hE hE']
    exact t.eval.value hE' _ x (t.W.entry_run t.hlitT hdz.1 t.henv t.hy t.he c₀)
  · rw [gatedEntryProgram_run_of_not hdI hzI hdz]
    have h0 : ∑ ℓ, (if Agrees code hrL E ℓ ps (List.ofFn z) then recOf E ℓ else 0) = 0 := by
      cases hd : domP.run (x, List.ofFn z) with
      | false => exact Lg.off x hE z hd
      | true => exact Lg.offZ x hE z hd (Bool.eq_false_iff.mpr fun hz => hdz ⟨hd, hz⟩)
    rw [routeMarginal_eq_zero code (wsOf x) hrL hE (recOf E) z h0]
    rfl

end Ledger

/-! ## The entry at the route -/

section Route

open SymPlGH.Bridge SymPlGH.Core SymPlGH.UnitEquation SymPlGH.TwoSorted SymPlGH.Record
open SymPlGH.Evaluation.Odd SymPlGH.Decision.Spaces
open scoped NumberField BigOperators
open SymPlGH.Source SymPlGH.Record.Direct.CoreProg
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.Decision.Even.Exist

attribute [local instance] SymPlGH.Statement.Presentation.numberField
  PlanarCounting.Statement.ExactFieldPresentation.numberField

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

set_option quotPrecheck false in
/-- The letters of the typed names of the route at the lifts. -/
local notation "TX" => routeLiftedU (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (routeDatumAt X (routeTyping X))

set_option quotPrecheck false in
/-- The expansion of the compiled expressions of the route. -/
local notation "XX" => (routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table

/-- The lift group of the route. -/
local notation "HX" => Equiv.Perm (ClassVariant D DL DR C)

/-- The number of labels of the text of the route. -/
local notation "dX" => textLabelCount (routeTDatum X)

/-- **The programs and facts of an entry of the route on one ledger** (Lemmas 14.36 and 14.37): the lines, the
tables of the ledger, the programs of the walk at the lifts, of the environment, of the domain and of the test of
the carried positions, and the facts of the entry at the states `st` (`TDEntryLedger`), for the compiled expression
of the state of every input with the readers at the cuts, and the lifted record of the route. -/
structure RouteEntryLedger (st : Input D → MacroState) (Γ : Type) [CommGroup Γ] [Fintype (CommGroup.torsion Γ)]
    (k : ℕ) (val : ScalarLedger Γ k →* (routeLetters X).K.Kˣ) : Type 1 where
  M : MoritaLines (routeTDatum X) (routeTD_laws X (routeTyping X))
  hsize : ∀ b, 0 < M.size b
  Tb : EvenTables M hsize (ScalarLedger Γ k) val
  Gl : List ℕ
  un : Fin (routeTDatum X).letters → Fin (R₀X).letters
  hun : ∀ x, (routeTDatum X).readerCount x = routeReaders X (un x)
  act : HX → (routeTDatum X).Perms → (routeTDatum X).Perms
  leafRP : Program (WEnvL Tb Gl (R₀X) HX dX × WFrame (LiftSt HX (routeTDatum X).Perms)
      (List (Tok (routeTDatum X) × (HX × HX))))
    (WRes (Fin M.blocks → Tb.Entry) (List (Tok (routeTDatum X) × (HX × HX))))
    (prodBitEncoding (wenvLBits Tb (EvenProg.scalarLedgerOps Γ k) Gl (R₀X) HX dX)
      (wgFrBits (liftStBits (routeTDatum X) HX) (aToksBits (routeTDatum X) HX)))
    (wgRsBits (aToksBits (routeTDatum X) HX) Tb (EvenProg.scalarLedgerOps Γ k))
  leafOP : Program (WEnvL Tb Gl (R₀X) HX dX × WFrame (LiftSt HX (routeTDatum X).Perms)
      (List (Tok (routeTDatum X) × (HX × HX))))
    (WRes (Fin M.blocks → Tb.Entry) (List (Tok (routeTDatum X) × (HX × HX))))
    (prodBitEncoding (wenvLBits Tb (EvenProg.scalarLedgerOps Γ k) Gl (R₀X) HX dX)
      (wgFrBits (liftStBits (routeTDatum X) HX) (aToksBits (routeTDatum X) HX)))
    (wgRsBits (aToksBits (routeTDatum X) HX) Tb (EvenProg.scalarLedgerOps Γ k))
  islandColP : Program (WEnvL Tb Gl (R₀X) HX dX × (WFrame (LiftSt HX (routeTDatum X).Perms)
      (List (Tok (routeTDatum X) × (HX × HX))) × List (Tok (routeTDatum X) × (HX × HX)))) (Fin M.blocks → Tb.Entry)
    (prodBitEncoding (wenvLBits Tb (EvenProg.scalarLedgerOps Γ k) Gl (R₀X) HX dX)
      (prodBitEncoding (wgFrBits (liftStBits (routeTDatum X) HX) (aToksBits (routeTDatum X) HX))
        (aToksBits (routeTDatum X) HX))) (colBits Tb (EvenProg.scalarLedgerOps Γ k))
  islandTokProgram : Program (List CToken) Bool (listBitEncoding ctokenBits) BB
  carriesC : Fin (R₀X).signature.coupons → Bool
  envInP : Program (Input D × List (Fin dX))
    (((CExpr (R₀X).signature × DecoProgram) × List (Fin dX)) × EvenProg.TDBase Tb Gl)
    (prodBitEncoding (InputBits D) (listBitEncoding (finBitEncoding dX)))
    (EvenProg.envLInBits Tb (EvenProg.scalarLedgerOps Γ k) Gl (R₀ := R₀X) (d := dX))
  domP : Program (Input D × List (Fin dX)) Bool (prodBitEncoding (InputBits D) (listBitEncoding (finBitEncoding dX)))
    BB
  zstarProgram : Program (Input D × List (Fin dX)) Bool (prodBitEncoding (InputBits D) (listBitEncoding (finBitEncoding dX)))
    BB
  letterP : Program (ℕ × Bool) ℕ PB NB
  letter_run : ∀ x, letterP.run x = ((XX).letterOf x).val
  d₀ : ℕ
  code₀ : (R₀X).Perms ↪ Fin d₀
  mvProgram : ATokMoveEP (TX) (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) un hun act
    (wenvLBits Tb (EvenProg.scalarLedgerOps Γ k) Gl (R₀X) HX dX)
  Cw : ℕ
  ew : ℕ
  c₀ : Fin M.blocks
  hrL : ∀ a, routeReaders X a ≤ dX
  ledger : TDEntryLedger Tb (EvenProg.scalarLedgerOps Γ k) Gl (R₀X) HX dX (TX) (routeReaders X)
    (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) un hun act leafRP leafOP islandColP islandTokProgram
    carriesC (InputBits D) envInP domP zstarProgram (XX) letterP letter_run (textLabelCode (routeTDatum X)) code₀ mvProgram Cw ew
    c₀ hrL (fun x => EvenDatumCore.routeWordsC (routeCutsOf X) (st x))
    (fun x => (routeDatumAt X (routeTyping X)).routeCC (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (routeTable X (routeTyping X)) (routeRail X) (routeTableSide X).table
      (routeTableSide X).NT (routeCutsOf X) (st x))
    (fun E ℓ => routeLiftRecord (routeTD X (routeTyping X)) (routePerm X) (routeTD_laws X (routeTyping X))
      (routeDatumAt X (routeTyping X)) (twistedResolution (routeTDatum X) (routeTwist X (routeTyping X)))
      (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) 1 E ℓ)

/-- **The entry of the record of the route from the programs and facts of an entry on every covering ledger**
(Lemma 14.37; `RouteEntryAt.of_ledgerValues`): the entry program on a ledger is the program of an
entry at the typed datum, whose value at every tuple is the marginal of the lifted record (`TDEntryLedger.value`). -/
theorem RouteEntryAt.of_tdEntry (st : Input D → MacroState)
    (hclosed : ∀ x, ∃ E ps, CExpr.expandVars (XX) (EvenDatumCore.routeWordsC (routeCutsOf X) (st x))
      ((routeDatumAt X (routeTyping X)).routeCC (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
        (routeTable X (routeTyping X)) (routeRail X) (routeTableSide X).table (routeTableSide X).NT (routeCutsOf X)
        (st x)) = some (⟨[], [], E⟩, ps))
    (F : Set (routeLetters X).K.K) (hF : F.Finite) (h0 : (0 : (routeLetters X).K.K) ∉ F)
    (hledger : ∀ (Γ : Type) [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] (k : ℕ)
      (val : ScalarLedger Γ k →* (routeLetters X).K.Kˣ),
      (∀ c ∈ F, ∃ g, ((val g : (routeLetters X).K.Kˣ) : (routeLetters X).K.K) = c) → RouteEntryLedger X st Γ k val) :
    RouteEntryAt X st :=
  RouteEntryAt.of_ledgerValues X st hclosed F hF h0 fun Γ _ _ k val hcover =>
    let G := hledger Γ k val hcover
    ⟨gatedEntryP G.domP G.zstarProgram (tdEntryP G.Tb (EvenProg.scalarLedgerOps Γ k) G.Gl (R₀X) HX dX (TX)
      (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) G.un G.hun G.act G.leafRP
      G.leafOP G.islandColP G.islandTokProgram G.carriesC G.mvProgram (InputBits D) G.envInP G.domP (XX) G.letterP G.letter_run
      (textLabelCode (routeTDatum X)) G.code₀ G.Cw G.ew G.c₀),
      fun x _ _ hE z' => G.ledger.value x hE z'⟩

variable [DecidableEq (routeLetters X).K.K] {n : ℕ} (Cp : FramedCyclicPresentation D n)
  (finite : Cp.HasFiniteRawType)

/-- **The entry of the record of the route at the respelled final states of the replay of its design**
(Lemma 14.37): their compressed expressions with the readers at the cuts have closed expansions
(`routeFinal_closed`), so the programs and facts of an entry on every covering ledger give the entry field of
`RouteOpenInputs`. -/
theorem RouteEntryAt.of_tdEntry_final (F : Set (routeLetters X).K.K) (hF : F.Finite)
    (h0 : (0 : (routeLetters X).K.K) ∉ F)
    (hledger : ∀ (Γ : Type) [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] (k : ℕ)
      (val : ScalarLedger Γ k →* (routeLetters X).K.Kˣ),
      (∀ c ∈ F, ∃ g, ((val g : (routeLetters X).K.Kˣ) : (routeLetters X).K.K) = c) →
        RouteEntryLedger X (fun x => respellState ((routeDesignAt X 0 Cp finite).replay.run x).1) Γ k val) :
    RouteEntryAt X fun x => respellState ((routeDesignAt X 0 Cp finite).replay.run x).1 :=
  RouteEntryAt.of_tdEntry X _ (routeFinal_closed X Cp finite) F hF h0 hledger

end Route

end SymPlGH.Record.Direct
