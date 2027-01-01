module

public import SymPlGH.Even.Direct.Route.RouteHandleRouteL
public import SymPlGH.Even.Direct.RouteCore.RouteCoreCoords
public import SymPlGH.Even.Direct.Route.RouteIslandTablesKL

/-!
# The common turn bound of the local entries and the leaves at the route

Lemma 14.37, at the lifts of the letters (Section 14).

The word nodes of the leaves of the expansion of the route with the kept leaves have a bounded number of turn slots at
every word program (`RouteIslandC.exists_keptLeafTurnBound`): the leaf entries of the kept table are finitely many, and
the caps of the decoder leaves are on words of at most the arity of a coupon, of bounded size (a read slot is a node of
the expression, `length_readSlots_le_exprSize`). With the bound of the reader slots of the local entries this gives one
turn bound `turnKR` of the local entries and of the leaves (`RouteIslandC.leafTRK`, `RouteIslandC.turnKR`), at which
the island equation of the walk at the lifts holds (`routeIslPL_walk_routeCK`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

/-- **An expression has at most as many read slots as its size.** -/
theorem length_readSlots_le_exprSize {n : ℕ} {S : CouponSignature n} :
    ∀ {u v : List (Fin n)} (e : Expr S u v), (readSlots e).length ≤ Expr.exprSize e
  | _, _, .coupon _ => by simp [readSlots]
  | _, _, .id _ => by simp [readSlots]
  | _, _, .read _ => by simp [readSlots, Expr.exprSize]
  | _, _, .comp f g => by
      have h₁ := length_readSlots_le_exprSize f
      have h₂ := length_readSlots_le_exprSize g
      simp only [readSlots, List.length_append, List.length_map, Expr.exprSize]
      omega
  | _, _, .tensor f g => by
      have h₁ := length_readSlots_le_exprSize f
      have h₂ := length_readSlots_le_exprSize g
      simp only [readSlots, List.length_append, List.length_map, Expr.exprSize]
      omega

end SymPlGH.Evaluation.Odd.Record

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (dualWord_eq PB NB BB lensOf WInfo wIsB windowsOf nameLetterProgram
  nameLetterProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps Tok WEnvL wenvLBits WFrame wgFrBits LiftSt liftStBits
  colBits NoDupRef plBits pcolBits svColBits letterBits slotBits permsBits peBits)

/-! ## The turn bound of the leaves -/

section Keys

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ} {V : Type} [Fintype V]
  [DecidableEq V] {L : ExactFieldPresentation} [StarRing L.K]
  {C : EvenDatumCore K' e names dimOf} {TD : EvenDatumCore K' e (typedNames V names) (typedDimOf dimOf)}
  {f : ℂ → L.K} {conj : L.K →+* L.K} {s : Letter → Equiv.Perm V} {laws : (TD.datum f conj).Laws}
  {B : Equiv.Perm V → Matrix (TD.datum f conj).Reg (TD.datum f conj).Reg L.K}
  {M : MoritaLines (TD.datum f conj) laws} {rail : Letter → Bool}
  {table : ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo))}
  {TR : ReplayTable L.K} {NT : NodeTables (C.datum f conj).signature} {states : Set MacroState}

namespace RouteIslandC

variable (D : RouteIslandC C TD f conj s laws B M rail table TR NT states) (railT : Letter → Bool)


set_option quotPrecheck false in
/-- The read cups of the letters of the route. -/
local notation "CUP" => letterCupOf (R := C.datum f conj) C.lo (C.lo_dual_datum (f := f) (conj := conj))

/-- **The word nodes of the leaves of the route have a bounded number of turn slots** (Lemma 14.37): at every word
program, the turn slots of a leaf with an expansion and tied leg words over the expansion with the kept leaves are
bounded, the leaf entries being finitely many and the caps of the decoder leaves on words of at most the arity of a
coupon, the leg word of the cap being as long as the identity after the decoder. -/
theorem exists_keptLeafTurnBound : ∃ KTF : ℕ, ∀ (ws : WordProgram) (c : CExpr (C.datum f conj).signature),
    isLeafC D.leafL c = true → LeafTie ws c → ∀ (E : Σ u v, OExpr (C.datum f conj).signature u v) (ps : List ℕ),
      CExpr.expandVars (C.routeExpansion f conj railT D.keptTable) ws c = some (E, ps) →
        WordCoordsLe (turnCoords (C.routeExpansion f conj railT D.keptTable) CUP ws) KTF c := by
  obtain ⟨Bt, hBt⟩ := ((D.finite_keptLeaves railT).image fun E => (readSlots E.2.2).length).bddAbove
  obtain ⟨Kc, hKc⟩ := exists_couponBound (R := C.datum f conj)
  obtain ⟨Mc, hMc⟩ := exists_exprSize_datumCapAt_le (R := C.datum f conj) C.lo
    (C.lo_dual_datum (f := f) (conj := conj)) railT D.keptTable Kc
  refine ⟨Bt + Mc, fun ws c hc htie E ps hE => ?_⟩
  have htabB : ∀ (l : ℕ) (s t : ℕ × Bool), D.leafL l = true →
      (turnCoords (C.routeExpansion f conj railT D.keptTable) CUP ws (.table l s t)).length ≤ Bt + Mc := by
    intro l s t hl
    erw [turnCoords_table_eq]
    rcases h : (C.routeExpansion f conj railT D.keptTable).table l (portWordAt ws s) (portWordAt ws t) with _ | x
    · simp
    · have hm := mem_upperBounds.mp hBt _ ⟨⟨_, _, x⟩, ⟨l, _, _, x, hl, h, rfl⟩, rfl⟩
      simp only [Option.map_some, Option.getD_some]
      simp only at hm
      omega
  have hid : ∀ q, (turnCoords (C.routeExpansion f conj railT D.keptTable) CUP ws (.identity q)).length = 0 :=
    fun q => rfl
  rcases isLeafC_cases hc with ⟨l, s, t, rfl, hl⟩ | ⟨w₀, ds, ds', i, e, w₁, s, t, r, ls₁, ls₂, k, l, rfl, hl⟩
  · exact htabB l s t hl
  · have htie' : (portWordAt ws ds').length = (portWordAt ws ds).length := htie
    obtain ⟨-, -, -, h3, -⟩ := decLeaf_lengths htie' hE
    have hds : (portWordAt ws ds').length ≤ Kc := by
      have := (hKc k).2
      omega
    have hcap : (turnCoords (C.routeExpansion f conj railT D.keptTable) CUP ws (.cap ds')).length ≤ Bt + Mc := by
      erw [turnCoords_cap_eq]
      rcases h : (C.routeExpansion f conj railT D.keptTable).cap (portWordAt ws ds') with _ | x
      · simp
      · have h₁ := hMc _ x hds h
        have h₂ := length_readSlots_le_exprSize x
        simp only [Option.map_some, Option.getD_some]
        exact h₂.trans (h₁.trans (Nat.le_add_left _ _))
    simp only [WordCoordsLe, hid, Nat.zero_le, true_and, and_true]
    exact ⟨hcap, htabB l s t hl⟩

/-- **The bound of the turn slots of the leaves of the route**, fixed once. -/
def leafTRK : ℕ := (D.exists_keptLeafTurnBound railT).choose

/-- The leaf turn bound holds at every tied leaf. -/
theorem leafTRK_spec : ∀ (ws : WordProgram) (c : CExpr (C.datum f conj).signature),
    isLeafC D.leafL c = true → LeafTie ws c → ∀ (E : Σ u v, OExpr (C.datum f conj).signature u v) (ps : List ℕ),
      CExpr.expandVars (C.routeExpansion f conj railT D.keptTable) ws c = some (E, ps) →
        WordCoordsLe (turnCoords (C.routeExpansion f conj railT D.keptTable) CUP ws) (D.leafTRK railT) c :=
  (D.exists_keptLeafTurnBound railT).choose_spec

/-- **The common turn bound of the route**: the bound of the reader slots of the local entries and of the turn slots
of the leaves. -/
def turnKR : ℕ := max (D.locTR railT) (D.leafTRK railT)

/-- The local turn bound is at most the common turn bound. -/
theorem locTR_le_turnKR : D.locTR railT ≤ D.turnKR railT := le_max_left _ _

/-- The leaf turn bound is at most the common turn bound. -/
theorem leafTRK_le_turnKR : D.leafTRK railT ≤ D.turnKR railT := le_max_right _ _

/-- **The word nodes of the leaves of the route with tied leg words have at most `turnKR` turn slots**, at every
word program. -/
theorem wordCoordsLe_turnKR (ws : WordProgram) (c : CExpr (C.datum f conj).signature)
    (hc : isLeafC D.leafL c = true) (htie : LeafTie ws c) {E : Σ u v, OExpr (C.datum f conj).signature u v}
    {ps : List ℕ}
    (hE : CExpr.expandVars (C.routeExpansion f conj railT D.keptTable) ws c = some (E, ps)) :
    WordCoordsLe (turnCoords (C.routeExpansion f conj railT D.keptTable) CUP ws) (D.turnKR railT) c :=
  WordCoordsLe.mono (D.leafTRK_le_turnKR railT) (D.leafTRK_spec railT ws c hc htie E ps hE)

end RouteIslandC

end Keys

/-! ## The island equation at the route at the common turn bound -/

section Route

local notation "RExpr" => SymPlGH.Evaluation.Odd.Record.Expr

variable {K' : Type} [Field K'] {e' : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ} {V : Type} [Fintype V]
  [DecidableEq V] {L : ExactFieldPresentation} [StarRing L.K]
  {C : EvenDatumCore K' e' names dimOf} {TD : EvenDatumCore K' e' (typedNames V names) (typedDimOf dimOf)}
  {f : ℂ → L.K} {conj : L.K →+* L.K} {s : Letter → Equiv.Perm V} {laws : (TD.datum f conj).Laws}
  {B : Equiv.Perm V → Matrix (TD.datum f conj).Reg (TD.datum f conj).Reg L.K}
  {M : MoritaLines (TD.datum f conj) laws} {rail : Letter → Bool}
  {table : ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo))}
  {TR : ReplayTable L.K} {NT : NodeTables (C.datum f conj).signature} {states : Set MacroState}
  (D : RouteIslandC C TD f conj s laws B M rail table TR NT states) (railT : Letter → Bool)

local notation "TL" => routeLiftedL C TD f conj s

variable {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (LB : LedgerOps Λ) (Gl : List ℕ) (d : ℕ)
  (readers : Fin (C.datum f conj).letters → ℕ)
  (hreaders : ∀ l a, (TD.datum f conj).readerCount ((routeLiftedL C TD f conj s).lo l a) = readers a)
  (un : Fin (TD.datum f conj).letters → Fin (C.datum f conj).letters)
  (hun : ∀ x, (TD.datum f conj).readerCount x = readers (un x))
  (act : Equiv.Perm V → (TD.datum f conj).Perms → (TD.datum f conj).Perms)
  (P : DecoProgram) (DR : DecoReading (TD.datum f conj)) (hunlo : ∀ l a, un ((routeLiftedL C TD f conj s).lo l a) = a)
  (hS : (routeLiftedL C TD f conj s).ActsOnSorts readers hreaders act)
  (hcons : ∀ (a : ℕ) (m : (TD.datum f conj).Perms) (b : Bool), SelWord.letters (DecoSel.den P DR (.ref a m b)) =
    (routeLiftedL C TD f conj s).word ((SelWord.letters (DecoSel.den P DR (.ref a m b))).map un)
      (refLift (routeLiftedL C TD f conj s) un P DR a b))
  (Pt : ProbeTables M hsize Λ val) (Rd : ReadTables Pt Tb) {d₀ : ℕ} (code₀ : (C.datum f conj).Perms ↪ Fin d₀)
  (locLP stripLP : Program ℕ Bool NB BB) (Cw ew : ℕ)
  (hr : ∀ a, (TD.datum f conj).readerCount a ≤ d) (code : (TD.datum f conj).Perms ↪ Fin d)
  (hrL : ∀ a, readers a ≤ d) (wt : Λ → ℕ)
  (Cons : Equiv.Perm V → ∀ {u v : List (Fin (C.datum f conj).letters)} (e : RExpr (C.datum f conj).signature u v),
    SymPlGH.Evaluation.Odd.Record.Expr.Labels (TD.datum f conj).Perms readers e → Prop)
  (lift : Fin (C.datum f conj).letters → Equiv.Perm V)
  (ty : List (Fin (C.datum f conj).letters) → Equiv.Perm V → List (Fin (TD.datum f conj).letters))
  (lmatL : Equiv.Perm V → ∀ {u v : List (Fin (C.datum f conj).letters)} (e : RExpr (C.datum f conj).signature u v),
    SymPlGH.Evaluation.Odd.Record.Expr.Labels (TD.datum f conj).Perms readers e → (TD.datum f conj).Perms →
      Equiv.Perm V → M.LMat)
  (prowL : Equiv.Perm V → ∀ {u v : List (Fin (C.datum f conj).letters)} (e : RExpr (C.datum f conj).signature u v),
    SymPlGH.Evaluation.Odd.Record.Expr.Labels (TD.datum f conj).Perms readers e →
    (TD.datum f conj).Perms → Equiv.Perm V → ∀ tv : List (Σ a : Fin (C.datum f conj).letters, Fin (readers a)),
      tv.map Sigma.fst = v → Fin M.blocks → M.PRow)
  (eS : BitEncoding (Σ b : Fin (C.datum f conj).letters, Fin (readers b)))
  (sF sD : (Σ a : Fin (TD.datum f conj).letters, Fin ((TD.datum f conj).readerCount a)) →
    (Σ b : Fin (C.datum f conj).letters, Fin (readers b)))
  (mat : ∀ k, Matrix (WordIdx (routeLiftedL C TD f conj s).dim ((C.datum f conj).signature.output k))
    (WordIdx (routeLiftedL C TD f conj s).dim ((C.datum f conj).signature.input k)) L.K)
  (A : Equiv.Perm V → Matrix (TD.datum f conj).Reg (TD.datum f conj).Reg L.K) (ML : MultLines M hsize)
  (gl : ∀ a Q, SymPlGH.Evaluation.Odd.Record.Expr.Labels (TD.datum f conj).Perms readers (D.gate a Q))

local notation "XR" => C.routeExpansion f conj railT D.keptTable
local notation "KR" => D.keyK railT
local notation "GATE" => gateHL (laws := laws) (R₀ := C.datum f conj) TL mat A readers hreaders ML Pt D.far D.dualL
  D.nextPort D.gate gl KR wt
local notation "IDL" => idLHL (laws := laws) (R₀ := C.datum f conj) TL mat A readers hreaders ML Pt KR wt
local notation "IDP" => idProbeHL (laws := laws) (R₀ := C.datum f conj) TL mat A readers hreaders ML Pt wt
local notation "AL" => liftSelTyped TL readers hreaders un hun act P DR hunlo hS hcons
local notation "UW" => uWinLP Tb LB Gl (C.datum f conj) (Equiv.Perm V) d routeDecProgram KR
local notation "LOCP" => EvenProg.locHPKL Tb LB Gl (C.datum f conj) (Equiv.Perm V) d hr Pt code hrL XR wt Cons lift
  ty lmatL (D.locKeysR railT) (D.turnKR railT) KR UW
local notation "STRP" => EvenProg.stripVPKL Tb LB Gl (C.datum f conj) (Equiv.Perm V) d Pt KR TL un act eS lift D.far
  D.dualL (routeLetterFinProgram C) (EvenProg.capPortTabProgram KR (nextCapL D.nextPort KR)) (routeLetterFinProgram C)
  (slotMapProgram eS sF) (slotMapProgram eS sD) (gateTabPL Pt LB KR GATE) (idTabPL Pt LB eS IDP) (idLTabPL Pt LB KR IDL)
  (gateWBL Pt LB KR GATE) (idWBL Pt LB IDP) UW

end Route

end SymPlGH.Record.Direct
