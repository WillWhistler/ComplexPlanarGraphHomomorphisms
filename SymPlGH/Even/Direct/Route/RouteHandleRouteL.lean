module

public import SymPlGH.Even.Direct.Route.RouteHandleDataL
public import SymPlGH.Even.Direct.Compile.CompileProgramRoute
public import SymPlGH.Evaluation.Odd.Record.Tree.TreePrintRaw
public import SymPlGH.Even.Direct.Even.EvenDatumPrincipal

/-!
# The island equation of the walk at the lifts at the route

Lemma 14.37, at the lifts of the letters
(Section 14).

At the route, with the untyped expansion `C.routeExpansion f conj railT D.keptTable`, the lifted letters
`routeLifted TD f conj s`, the typed letters `routeTypedLetter names s`, the gates, the identities and the identities of
the ports at the lifts of the data of the island cores (`gateHL`, `idProbeHL`, `idLHL`), the datum letters as a program
(`routeLetterFinProgram`), the word coordinates of the read cups of the letters (`routeWP`), and the local and leaf keys of
the data of the island cores with one bound of the ports (`locKeysR`, `leafKeysR`, `keyK`), the island equation of the
walk at the lifts holds when the node words at the ports of the local coupons, the leaves and the strip coupons carry
names of the datum (`routeIslPL_walk_routeC`). The duals of the lifted letters and of the typed letters are those of
the route (`routeLifted_σ_lo_dual`, `routeTypedLetter_dual`), and the typed letters decode to their canonical letters
(`routeDecProgram_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (dualWord_eq PB NB BB lensOf WInfo wIsB windowsOf nameLetterProgram
  nameLetterProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps Tok WEnvL wenvLBits WFrame wgFrBits LiftSt liftStBits
  colBits NoDupRef plBits pcolBits svColBits letterBits slotBits permsBits peBits)

/-! ## The datum letters as a program -/

section Letters

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ}
  (C : EvenDatumCore K' e names dimOf)

/-- **The datum letter of a letter as a program**: its number among the datum letters. -/
def routeLetterFinProgram : Program Letter (Fin (2 * names.length)) letterBits (finBitEncoding (2 * names.length)) :=
  (TreePrint.toFinProgram (2 * names.length) (by have := C.names_pos; omega)).comp (nameLetterProgram names)

/-- **The program gives the datum letter.** -/
theorem routeLetterFinProgram_run (x : Letter) : (routeLetterFinProgram C).run x = C.lo x := by
  simp only [routeLetterFinProgram, Program.comp_run, TreePrint.toFinProgram_run, nameLetterProgram_run,
    TreePrint.toFinVal]
  rw [← EvenDatumCore.lo_val C x]
  simp [(C.lo x).isLt]

/-- The number of the datum letter of a letter is that of the program of the names. -/
theorem routeLetter_val (x : Letter) : (nameLetterProgram names).run x = (C.lo x).val := by
  rw [nameLetterProgram_run, EvenDatumCore.lo_val C x]

/-- **A letter map read after the datum letter of a letter, as a program**: the datum letter by `routeLetterFinProgram`, then
the map on the finitely many datum letters. At a typed datum and the untyped letters `un` this reads the untyped letter
of the typed letter of a letter. -/
def routeLetterMapProgram {m : ℕ} (g : Fin (2 * names.length) → Fin m) : Program Letter (Fin m) letterBits (finBitEncoding m) :=
  (ofFiniteDomain (finBitEncoding (2 * names.length)) (finBitEncoding m) g).comp (routeLetterFinProgram C)

/-- Running the program `routeLetterMapProgram C g` on `x` returns `g (C.lo x)`. -/
theorem routeLetterMapProgram_run {m : ℕ} (g : Fin (2 * names.length) → Fin m) (x : Letter) :
    (routeLetterMapProgram C g).run x = g (C.lo x) := by
  simp only [routeLetterMapProgram, Program.comp_run, ofFiniteDomain_run, routeLetterFinProgram_run]

end Letters

/-! ## The lifted letters of the route at the datum letters -/

section Lifted

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ} {V : Type} [Fintype V]
  [DecidableEq V] {L : ExactFieldPresentation}

/-- **The lifted letters of the route over the letters of the untyped datum.** -/
abbrev routeLiftedL (C : EvenDatumCore K' e names dimOf)
    (TD : EvenDatumCore K' e (typedNames V names) (typedDimOf dimOf))
    (f : ℂ → L.K) (conj : L.K →+* L.K) (s : Letter → Equiv.Perm V) :
    LiftedLetters (TD.datum f conj) (C.datum f conj).letters (Equiv.Perm V) :=
  routeLifted TD f conj s

end Lifted

/-! ## The keys and the bound of the ports at the route -/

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

/-- The listed local keys of the route. -/
def locKeysR : List (ℕ × Word × Word) := (D.exists_localKeysL railT).choose

/-- The bound of the words of the local keys of the route. -/
def locWR : ℕ := (D.exists_localKeysL railT).choose_spec.choose

/-- The bound of the reader slots of the local entries of the route. -/
def locTR : ℕ := (D.exists_localKeysL railT).choose_spec.choose_spec.choose

/-- The local keys of the route contain the keys of its local tables. -/
theorem locKeysR_spec :
    (∀ l, (D.closeL l || D.localL l) = true → ∀ u v e', (C.routeExpansion f conj railT D.keptTable).table l u v =
      some e' → (l, u, v) ∈ D.locKeysR railT) ∧
    (∀ k ∈ D.locKeysR railT, k.2.1.length ≤ D.locWR railT ∧ k.2.2.length ≤ D.locWR railT) ∧
    ∀ l, (D.closeL l || D.localL l) = true → ∀ u v e', (C.routeExpansion f conj railT D.keptTable).table l u v =
      some e' → (readSlots e').length ≤ D.locTR railT :=
  (D.exists_localKeysL railT).choose_spec.choose_spec.choose_spec

/-- The listed leaf keys of the route at the names of the datum. -/
def leafKeysR : List (List CToken × List (Word × Word)) := (D.exists_leafKeysL railT names).choose

/-- The bound of the port words of the leaves of the route. -/
def leafWR : ℕ := (D.exists_leafKeysL railT names).choose_spec.choose

/-- The bound of the variables of the leaves of the route. -/
def leafNVR : ℕ := (D.exists_leafKeysL railT names).choose_spec.choose_spec.choose

/-- The bound of the word nodes of the leaves of the route. -/
def leafNWR : ℕ := (D.exists_leafKeysL railT names).choose_spec.choose_spec.choose_spec.choose

/-- The bound of the output words of the leaves of the route. -/
def leafKOR : ℕ := (D.exists_leafKeysL railT names).choose_spec.choose_spec.choose_spec.choose_spec.choose

/-- The leaf keys of the route contain the keys of its leaves. -/
theorem leafKeysR_spec : ∀ (ws : WordProgram) (c : CExpr (C.datum f conj).signature),
    (∀ p ∈ CExpr.portWords ws c, (∀ a ∈ p.1, a.1 ∈ names) ∧ ∀ a ∈ p.2, a.1 ∈ names) →
    isLeafC D.leafL c = true → LeafTie ws c →
    ∀ (E : Σ u v, OExpr (C.datum f conj).signature u v) (ps : List ℕ),
      CExpr.expandVars (C.routeExpansion f conj railT D.keptTable) ws c = some (E, ps) →
        shapeKey ws c ∈ D.leafKeysR railT ∧
          (∀ p ∈ CExpr.portWords ws c, p.1.length ≤ D.leafWR railT ∧ p.2.length ≤ D.leafWR railT) ∧
          nVars c ≤ D.leafNVR railT ∧ nWord c ≤ D.leafNWR railT ∧ E.2.1.length ≤ D.leafKOR railT :=
  (D.exists_leafKeysL railT names).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec

/-- **The bound of the ports at the route**: the bound of the data of the island cores, of the words of the local keys
and of the port words of the leaves. -/
def keyK : ℕ := max D.K (max (D.locWR railT) (D.leafWR railT))

/-- The local word bound is at most the key bound. -/
theorem locWR_le_keyK : D.locWR railT ≤ D.keyK railT := by
  unfold keyK
  omega

/-- The leaf word bound is at most the key bound. -/
theorem leafWR_le_keyK : D.leafWR railT ≤ D.keyK railT := by
  unfold keyK
  omega

/-- **The word coordinates of the route**: the turn coordinates at the read cups of the letters. -/
def routeWP (P₀ : DecoProgram) : CExpr (C.datum f conj).signature → List ℕ :=
  turnCoords (C.routeExpansion f conj railT D.keptTable)
    (letterCupOf (R := C.datum f conj) C.lo (C.lo_dual_datum (f := f) (conj := conj))) (eraseDecorated P₀)

end RouteIslandC

end Keys

/-! ## The island equation at the route -/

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

variable (wl : Letter → Fin (2 * names.length))
  (wlP : Program Letter (Fin (2 * names.length)) letterBits (finBitEncoding (2 * names.length)))

local notation "XR" => C.routeExpansion f conj railT D.keptTable
local notation "KR" => D.keyK railT
local notation "GATE" => gateHL (laws := laws) (R₀ := C.datum f conj) TL mat A readers hreaders ML Pt D.far D.dualL
  D.nextPort D.gate gl KR wt
local notation "IDL" => idLHL (laws := laws) (R₀ := C.datum f conj) TL mat A readers hreaders ML Pt KR wt
local notation "IDP" => idProbeHL (laws := laws) (R₀ := C.datum f conj) TL mat A readers hreaders ML Pt wt
local notation "AL" => liftSelTyped TL readers hreaders un hun act P DR hunlo hS hcons
local notation "UW" => uWinLP Tb LB Gl (C.datum f conj) (Equiv.Perm V) d routeDecProgram KR
local notation "LOCP" => EvenProg.locHPKL Tb LB Gl (C.datum f conj) (Equiv.Perm V) d hr Pt code hrL XR wt Cons lift
  ty lmatL (D.locKeysR railT) (D.locTR railT) KR UW
local notation "STRP" => EvenProg.stripVPKL Tb LB Gl (C.datum f conj) (Equiv.Perm V) d Pt KR TL un act eS lift D.far
  D.dualL (routeLetterFinProgram C) (EvenProg.capPortTabProgram KR (nextCapL D.nextPort KR)) wlP
  (slotMapProgram eS sF) (slotMapProgram eS sD) (gateTabPL Pt LB KR GATE) (idTabPL Pt LB eS IDP) (idLTabPL Pt LB KR IDL)
  (gateWBL Pt LB KR GATE) (idWBL Pt LB IDP) UW

end Route

/-! ## At the relifting algebra -/

section RouteR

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
  (loT : Letter → Fin (TD.datum f conj).letters)
  {Aτ : Equiv.Perm V → Matrix (TD.datum f conj).Reg (TD.datum f conj).Reg L.K}
  {τ : Equiv.Perm V → Equiv.Perm (Σ t, Fin ((TD.datum f conj).slots t))}
  (hτ : SlotTwist (routeLiftedL C TD f conj s) Aτ act readers hreaders τ) (P₁ : DecoProgram)
  (D₀ : DecoReading (C.datum f conj)) (hcount : ∀ a, (C.datum f conj).readerCount (un a) = (TD.datum f
    conj).readerCount a)
  (vz : ℕ → (TD.datum f conj).Perms) (κ : ℕ → Equiv.Perm V)
  (hunlo : ∀ l a, un ((routeLiftedL C TD f conj s).lo l a) = a)
  (hlo : ∀ x l, loT (routeTypedLetter names s x l) =
    (routeLiftedL C TD f conj s).lo l ((C.routeExpansion f conj railT D.keptTable).letterOf x))
  (hS : (routeLiftedL C TD f conj s).ActsOnSorts readers hreaders act) (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹)

variable (wl : Letter → Fin (2 * names.length))
  (wlP : Program Letter (Fin (2 * names.length)) letterBits (finBitEncoding (2 * names.length)))

local notation "XR" => C.routeExpansion f conj railT D.keptTable
local notation "KR" => D.keyK railT
local notation "GATE" => gateHL (laws := laws) (R₀ := C.datum f conj) TL mat A readers hreaders ML Pt D.far D.dualL
  D.nextPort D.gate gl KR wt
local notation "IDL" => idLHL (laws := laws) (R₀ := C.datum f conj) TL mat A readers hreaders ML Pt KR wt
local notation "IDP" => idProbeHL (laws := laws) (R₀ := C.datum f conj) TL mat A readers hreaders ML Pt wt
set_option quotPrecheck false in
local notation "PT" => typedDecoProgram TL (XR).letterOf (routeTypedLetter names s) P₁
set_option quotPrecheck false in
local notation "DT" => tdReading D₀ loT un hcount vz P₁ act κ
local notation "HM" => routeLifted_σ_lo_dual TD f conj s C mate
local notation "HD" => routeTypedLetter_dual TD f conj s C mate
set_option quotPrecheck false in
local notation "ART" => liftSelReliftTD (XR).letterOf (routeTypedLetter names s) loT hτ P₁ D₀ un hcount vz κ hun hunlo
  hlo (HD) (HM) hS
local notation "UW" => uWinLP Tb LB Gl (C.datum f conj) (Equiv.Perm V) d routeDecProgram KR
local notation "LOCP" => EvenProg.locHPKL Tb LB Gl (C.datum f conj) (Equiv.Perm V) d hr Pt code hrL XR wt Cons lift
  ty lmatL (D.locKeysR railT) (D.locTR railT) KR UW
local notation "STRP" => EvenProg.stripVPKL Tb LB Gl (C.datum f conj) (Equiv.Perm V) d Pt KR TL un act eS lift D.far
  D.dualL (routeLetterFinProgram C) (EvenProg.capPortTabProgram KR (nextCapL D.nextPort KR)) wlP
  (slotMapProgram eS sF) (slotMapProgram eS sD) (gateTabPL Pt LB KR GATE) (idTabPL Pt LB eS IDP) (idLTabPL Pt LB KR IDL)
  (gateWBL Pt LB KR GATE) (idWBL Pt LB IDP) UW

end RouteR

end SymPlGH.Record.Direct
