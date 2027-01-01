module

public import SymPlGH.Even.Direct.Route.RouteHandleShapeWK
public import SymPlGH.Even.Direct.Route.RouteEnvLCongr
public import SymPlGH.Even.Direct.Route.RouteProbeCapW
public import SymPlGH.Even.Direct.Route.RouteIslandRepL

/-!
# The island equation of the walk at the table of the island data (Lemma 14.43)

The walk of an entry over the expansion at the table of island data `D` (an entry of `D⁺`, whose island data read the
island table of the probes) reads its environment off the expansion at that table, with any program of its letters;
its island cores are read by the hook of the island cores at the lifts (`routeIHL`) with the keyed handles of the local
maps, of the word subdivisions and of the leaves at the kept table of `D`. At every composite passing the island test
the program of the hook at the cap of the probe fold computes this hook (`routeIslPL_walk_tableK`), when the expression
expands at the table and its tables agree with the kept table, the walk reads its turns from the oracle, the local
coupons, the leaves and the strip coupons read node words on the names, the leaves have their leg words tied and the
cores are in the probe evaluator's form.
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
  colBits NoDupRef plBits pcolBits svColBits letterBits slotBits permsBits peBits qWords mem_qWords
  length_le_of_mem_qWords capPortTabProgram capPortTabProgram_run)

section RouteRCK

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

local notation "XR" => C.routeExpansion f conj railT D.keptTable
/-- The expansion of the route at its table. -/
local notation "XE" => C.routeExpansion f conj railT table
local notation "KR" => D.keyK railT
set_option quotPrecheck false in
/-- The word coordinates of the route over a word program: the turn coordinates at the read cups of the letters. -/
local notation "WPF" => turnCoords (C.routeExpansion f conj railT D.keptTable)
  (letterCupOf (R := C.datum f conj) C.lo (C.lo_dual_datum (f := f) (conj := conj)))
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
  ty lmatL (D.locKeysR railT) (D.turnKR railT) KR UW
local notation "STRP" => EvenProg.stripVPKL Tb LB Gl (C.datum f conj) (Equiv.Perm V) d Pt KR TL un act eS lift D.far
  D.dualL (routeLetterFinProgram C) (EvenProg.capPortTabProgram KR (nextCapL D.nextPort KR)) (routeLetterMapProgram TD un)
  (slotMapProgram eS sF) (slotMapProgram eS sD) (gateTabPL Pt LB KR GATE) (idTabPL Pt LB eS IDP) (idLTabPL Pt LB KR IDL)
  (gateWBL Pt LB KR GATE) (idWBL Pt LB IDP) UW
set_option quotPrecheck false in
/-- The handle program of the leaves at the common turn bound. -/
local notation "LEAFP" => EvenProg.leafHPKW Tb LB Gl (C.datum f conj) (Equiv.Perm V) d hr Pt code hrL un hun XR
  wt (WPF) Cons prowL (D.leafKeysR railT) (D.leafNVR railT) (D.leafNWR railT) (D.turnKR railT) (D.leafKOR railT) KR UW
set_option quotPrecheck false in
/-- The blocks of the probe walk. -/
local notation "BLK" => EvenProg.probeBlockPL Tb LB Gl (C.datum f conj) (Equiv.Perm V) d Pt (aToksBits (TD.datum f conj)
  (Equiv.Perm V)) locLP stripLP LOCP LEAFP STRP

/-- **The island equation of the walk at the table of the island data**: with the
environment read off the expansion at the table `table` of `D` by any program of its letters, the expression
expanding there with its tables those of the kept table, and the caps `Cw`, `ew` those of the probe fold, at every
composite passing the island test the program of the hook computes the hook of the island cores at the lifts
(`routeIHL`) with the keyed handles of the local maps, of the word subdivisions and of the leaves
(`routeIslPL_walk_routeCRWK`, the probe walk fitting the cap by `probeFitsL_routeR0`). -/
theorem routeIslPL_walk_tableK (letterP : Program (ℕ × Bool) ℕ PB NB)
    (letter_run : ∀ x, letterP.run x = ((XE).letterOf x).val)
    (hCw : Cw = probeFoldCL (TD.datum f conj) Pt LB (Equiv.Perm V) 0 (EvenProg.progOutC (BLK))
      (EvenProg.progOutE (BLK)) * 3 ^ probeFoldEL (TD.datum f conj) Pt LB (Equiv.Perm V) 0
        (EvenProg.progOutC (BLK)) (EvenProg.progOutE (BLK)))
    (hew : ew = probeFoldEL (TD.datum f conj) Pt LB (Equiv.Perm V) 0 (EvenProg.progOutC (BLK))
      (EvenProg.progOutE (BLK)))
    (c : CExpr (C.datum f conj).signature)
    (P₀ : DecoProgram) (y : List (Fin d)) (b : EvenProg.TDBase Tb Gl) (e : WEnvL Tb Gl (C.datum f conj)
      (Equiv.Perm V) d)
    (he : (EvenProg.envLP Tb LB Gl TL XE letterP letter_run code act code₀).run (((c, P₀), y), b) = e)
    {vals : List (TD.datum f conj).Perms} {Ks : ℕ} (htab : TabReads TL un (PT) (DT) e.2.1.2)
    (hB : EvenProg.BaseOK Tb Gl (PT) (DT) (lensOf (PT)) vals Ks e.2.2)
    (hctx : e.2.2.1.1.1 = ((PT), lensOf (PT), vals)) (hfits : EvenProg.DCtx.Fits ((PT), lensOf (PT), vals) (DT))
    (hact : ∀ g, act 1 g = g)
    (hlen : ∀ w, (portWordAt (eraseDecorated P₀) w).length = b.1.1.1.2.1.getD (typedAddr w.1 (1 : Equiv.Perm V)) 0)
    (hcE : ∃ (E : Σ u v, OExpr (C.datum f conj).signature u v) (ps : List ℕ),
      CExpr.expandVars XE (eraseDecorated P₀) c = some (E, ps))
    (hkept : c.TablesAll (fun l s t => D.keptTable l (portWordAt (eraseDecorated P₀) s)
      (portWordAt (eraseDecorated P₀) t) = table l (portWordAt (eraseDecorated P₀) s)
        (portWordAt (eraseDecorated P₀) t)))
    {wsT : WordProgram} (hwins : e.2.2.2.1 = windowsOf KR wsT)
    (hwords : ∀ j, wsT.word j = (typedProgram TL (XR).letterOf (routeTypedLetter names s) (eraseDecorated P₀)).word j)
    {O : ℕ → (decoAlg (PT) (DT)).Sel} (hturns : ∀ off, EvenProg.otAt e.2.2.2.2.1 off = DecoSel.tokens (O off))
    (hO : ∀ off, NoDupRef (O off))
    {Os : ℕ → DecoSel (TD.datum f conj) (TD.datum f conj).Perms}
    (hturnsS : ∀ off, EvenProg.otAt e.2.2.2.2.1 off = (Os off).tokens)
    (hnLoc : ∀ f' g q v, EvenProg.SubAt c 0 0 (.comp f' g) q v → isLocalC D.closeL D.localL f' = true →
      ∀ t ∈ f'.tokens, TokNamed names (eraseDecorated P₀) t)
    (hnLeaf : ∀ s' q v, EvenProg.SubAt c 0 0 s' q v → isLeafC D.leafL s' = true →
      ∀ t ∈ s'.tokens, TokNamed names (eraseDecorated P₀) t)
    (hties : ∀ s' q v, EvenProg.SubAt c 0 0 s' q v → isLeafC D.leafL s' = true → LeafTie (eraseDecorated P₀) s')
    (hnStrip : ∀ f' w₁ C' w₂ q v,
      EvenProg.SubAt c 0 0 (.comp f' (.tensor (.identity w₁) (.tensor C' (.identity w₂)))) q v →
      isStripC D.stripL (.comp f' (.tensor (.identity w₁) (.tensor C' (.identity w₂)))) = true →
      ∀ t ∈ f'.tokens, TokNamed names (eraseDecorated P₀) t)
    (hlocL : ∀ l, locLP.run l = (D.closeL l || D.localL l)) (hstripL : ∀ l, stripLP.run l = D.stripL l)
    (isIslandC : CExpr (C.datum f conj).signature → Bool)
    (HOUT : CExpr (C.datum f conj).signature → List (Fin d) → ℕ → Equiv.Perm V → (ART).Sel → (ART).Sel)
    (hpf : ∀ f' g q v, EvenProg.SubAt c 0 0 (.comp f' g) q v → isIslandC (.comp f' g) = true →
      ProbeForm (isLocalC D.closeL D.localL) (isStripC D.stripL) (isLeafC D.leafL) (.comp f' g)) :
    ∀ f' g q v, EvenProg.SubAt c 0 0 (.comp f' g) q v → isIslandC (.comp f' g) = true →
      ∀ off (ρ : Equiv.Perm V) (τ : (ART).Sel),
      (routeIslPL Tb LB Gl (C.datum f conj) d TL readers hreaders un hun act Pt Rd code₀ locLP stripLP Cw ew LOCP
          LEAFP STRP).run
          (e, ((10, EvenProg.rootAt q (.comp f' g), v, off, (ρ, 1, 1), encTyped TL un e.2.1.2 τ.1),
            encTyped TL un e.2.1.2 (outOL code act (EvenProg.inPC TL XE (eraseDecorated P₀))
              (EvenProg.outPC TL XE (eraseDecorated P₀)) (eraseDecorated P₀) (ART) HOUT (.comp f' g)
              (EvenProg.yseg y v (.comp f' g)) off ρ τ).1)) =
        fun col => routeIHL Tb TL readers hreaders act code (EvenProg.inPC TL XE (eraseDecorated P₀))
          (EvenProg.outPC TL XE (eraseDecorated P₀)) (eraseDecorated P₀) (ART) Pt Rd D.closeL D.localL D.stripL
          (localHKL code hr hrL (eraseDecorated P₀) (D.routeWP railT P₀) (decoAlg (PT) (DT)) Pt XR O wt Cons lift ty
            lmatL)
          (stripSHKL code act (EvenProg.inPC TL XE (eraseDecorated P₀)) (EvenProg.outPC TL XE (eraseDecorated P₀))
            (eraseDecorated P₀) XR (ART) Pt (PT) (DT) Os lift D.far D.dualL (nextCapL D.nextPort KR)
            (fun y => un (TD.lo y)) sF sD
            (refLift TL un (PT) (DT)) GATE IDP IDL KR)
          (leafHKL code hr hrL (eraseDecorated P₀) (D.routeWP railT P₀) (decoAlg (PT) (DT)) Pt XR O wt Cons (ART) prowL
            (D.turnKR railT))
          (.comp f' g) (EvenProg.yseg y v (.comp f' g)) off ρ τ
          (outOL code act (EvenProg.inPC TL XE (eraseDecorated P₀)) (EvenProg.outPC TL XE (eraseDecorated P₀))
            (eraseDecorated P₀) (ART) HOUT (.comp f' g) (EvenProg.yseg y v (.comp f' g)) off ρ τ) col := by
  have hcR : ∃ (E : Σ u v, OExpr (C.datum f conj).signature u v) (ps : List ℕ),
      CExpr.expandVars XR (eraseDecorated P₀) c = some (E, ps) := by
    unfold EvenDatumCore.routeExpansion
    rw [expandVars_congr_tables C.lo (C.lo_dual_datum (f := f) (conj := conj)) railT table D.keptTable
      (eraseDecorated P₀) c hkept]
    exact hcE
  have heR := (envLP_run_congr Tb LB Gl TL code act code₀ (X := XR) (X' := XE) rfl (nameLetterProgram names)
    (routeLetter_val C) letterP letter_run c P₀ y b).trans he
  subst hCw hew
  exact routeIslPL_walk_routeCRWK D railT Tb LB Gl d readers hreaders un hun act Pt Rd code₀ locLP stripLP _ _ hr
    code hrL wt Cons lift ty lmatL prowL eS sF sD mat A ML gl loT hτ P₁ D₀ hcount vz κ hunlo hlo hS mate c P₀ y b e
    heR htab hB hact hlen hcR hwins hwords hturns hO hturnsS hnLoc hnLeaf hties hnStrip hlocL hstripL isIslandC HOUT
    hpf (fun f' g q v _ _ off ρ τ => probeFitsL_routeR0 Tb LB Gl (C.datum f conj) d TL readers hreaders un hun act
      (XR).letterOf (routeTypedLetter names s) loT hτ P₁ D₀ hcount vz κ hunlo hlo (HD) (HM) hS Pt code₀ locLP stripLP 0
      e hctx hfits LOCP LEAFP STRP (.comp f' g) q v off ρ _)

/-- **The program of the hook of the island cores at the caps of the probe fold**: the
program `routeIslPL` with the keyed handle programs of the local maps, of the leaves and of the strips of `D`, at the
caps `probeFoldCL 3^probeFoldEL` and `probeFoldEL` of the probe fold of their blocks. -/
def routeIslPLK :
    Program (WEnvL Tb Gl (C.datum f conj) (Equiv.Perm V) d × (WFrame (LiftSt (Equiv.Perm V) (TD.datum f conj).Perms)
      (List (Tok (TD.datum f conj) × (Equiv.Perm V × Equiv.Perm V))) ×
        List (Tok (TD.datum f conj) × (Equiv.Perm V × Equiv.Perm V)))) (Fin M.blocks → Tb.Entry)
      (prodBitEncoding (wenvLBits Tb LB Gl (C.datum f conj) (Equiv.Perm V) d)
        (prodBitEncoding (wgFrBits (liftStBits (TD.datum f conj) (Equiv.Perm V)) (aToksBits (TD.datum f conj)
          (Equiv.Perm V))) (aToksBits (TD.datum f conj) (Equiv.Perm V)))) (colBits Tb LB) :=
  routeIslPL Tb LB Gl (C.datum f conj) d TL readers hreaders un hun act Pt Rd code₀ locLP stripLP
    (probeFoldCL (TD.datum f conj) Pt LB (Equiv.Perm V) 0 (EvenProg.progOutC (BLK)) (EvenProg.progOutE (BLK)) *
      3 ^ probeFoldEL (TD.datum f conj) Pt LB (Equiv.Perm V) 0 (EvenProg.progOutC (BLK)) (EvenProg.progOutE (BLK)))
    (probeFoldEL (TD.datum f conj) Pt LB (Equiv.Perm V) 0 (EvenProg.progOutC (BLK)) (EvenProg.progOutE (BLK)))
    LOCP LEAFP STRP

/-- **The island equation of the walk at the table of the island data, at the program of the hook at the caps of the
probe fold** (`routeIslPL_walk_tableK` at `routeIslPLK`). -/
theorem routeIslPLK_walk (letterP : Program (ℕ × Bool) ℕ PB NB)
    (letter_run : ∀ x, letterP.run x = ((XE).letterOf x).val)
    (c : CExpr (C.datum f conj).signature)
    (P₀ : DecoProgram) (y : List (Fin d)) (b : EvenProg.TDBase Tb Gl) (e : WEnvL Tb Gl (C.datum f conj)
      (Equiv.Perm V) d)
    (he : (EvenProg.envLP Tb LB Gl TL XE letterP letter_run code act code₀).run (((c, P₀), y), b) = e)
    {vals : List (TD.datum f conj).Perms} {Ks : ℕ} (htab : TabReads TL un (PT) (DT) e.2.1.2)
    (hB : EvenProg.BaseOK Tb Gl (PT) (DT) (lensOf (PT)) vals Ks e.2.2)
    (hctx : e.2.2.1.1.1 = ((PT), lensOf (PT), vals)) (hfits : EvenProg.DCtx.Fits ((PT), lensOf (PT), vals) (DT))
    (hact : ∀ g, act 1 g = g)
    (hlen : ∀ w, (portWordAt (eraseDecorated P₀) w).length = b.1.1.1.2.1.getD (typedAddr w.1 (1 : Equiv.Perm V)) 0)
    (hcE : ∃ (E : Σ u v, OExpr (C.datum f conj).signature u v) (ps : List ℕ),
      CExpr.expandVars XE (eraseDecorated P₀) c = some (E, ps))
    (hkept : c.TablesAll (fun l s t => D.keptTable l (portWordAt (eraseDecorated P₀) s)
      (portWordAt (eraseDecorated P₀) t) = table l (portWordAt (eraseDecorated P₀) s)
        (portWordAt (eraseDecorated P₀) t)))
    {wsT : WordProgram} (hwins : e.2.2.2.1 = windowsOf KR wsT)
    (hwords : ∀ j, wsT.word j = (typedProgram TL (XR).letterOf (routeTypedLetter names s) (eraseDecorated P₀)).word j)
    {O : ℕ → (decoAlg (PT) (DT)).Sel} (hturns : ∀ off, EvenProg.otAt e.2.2.2.2.1 off = DecoSel.tokens (O off))
    (hO : ∀ off, NoDupRef (O off))
    {Os : ℕ → DecoSel (TD.datum f conj) (TD.datum f conj).Perms}
    (hturnsS : ∀ off, EvenProg.otAt e.2.2.2.2.1 off = (Os off).tokens)
    (hnLoc : ∀ f' g q v, EvenProg.SubAt c 0 0 (.comp f' g) q v → isLocalC D.closeL D.localL f' = true →
      ∀ t ∈ f'.tokens, TokNamed names (eraseDecorated P₀) t)
    (hnLeaf : ∀ s' q v, EvenProg.SubAt c 0 0 s' q v → isLeafC D.leafL s' = true →
      ∀ t ∈ s'.tokens, TokNamed names (eraseDecorated P₀) t)
    (hties : ∀ s' q v, EvenProg.SubAt c 0 0 s' q v → isLeafC D.leafL s' = true → LeafTie (eraseDecorated P₀) s')
    (hnStrip : ∀ f' w₁ C' w₂ q v,
      EvenProg.SubAt c 0 0 (.comp f' (.tensor (.identity w₁) (.tensor C' (.identity w₂)))) q v →
      isStripC D.stripL (.comp f' (.tensor (.identity w₁) (.tensor C' (.identity w₂)))) = true →
      ∀ t ∈ f'.tokens, TokNamed names (eraseDecorated P₀) t)
    (hlocL : ∀ l, locLP.run l = (D.closeL l || D.localL l)) (hstripL : ∀ l, stripLP.run l = D.stripL l)
    (isIslandC : CExpr (C.datum f conj).signature → Bool)
    (HOUT : CExpr (C.datum f conj).signature → List (Fin d) → ℕ → Equiv.Perm V → (ART).Sel → (ART).Sel)
    (hpf : ∀ f' g q v, EvenProg.SubAt c 0 0 (.comp f' g) q v → isIslandC (.comp f' g) = true →
      ProbeForm (isLocalC D.closeL D.localL) (isStripC D.stripL) (isLeafC D.leafL) (.comp f' g)) :
    ∀ f' g q v, EvenProg.SubAt c 0 0 (.comp f' g) q v → isIslandC (.comp f' g) = true →
      ∀ off (ρ : Equiv.Perm V) (τ : (ART).Sel),
      (routeIslPLK (D := D) (railT := railT) (Tb := Tb) (LB := LB) (Gl := Gl) (d := d) (readers := readers)
          (hreaders := hreaders) (un := un) (hun := hun) (act := act) (Pt := Pt) (Rd := Rd) (code₀ := code₀)
          (locLP := locLP) (stripLP := stripLP) (hr := hr) (code := code) (hrL := hrL) (wt := wt) (Cons := Cons)
          (lift := lift) (ty := ty) (lmatL := lmatL) (prowL := prowL) (eS := eS) (sF := sF) (sD := sD) (mat := mat)
          (A := A) (ML := ML) (gl := gl)).run
          (e, ((10, EvenProg.rootAt q (.comp f' g), v, off, (ρ, 1, 1), encTyped TL un e.2.1.2 τ.1),
            encTyped TL un e.2.1.2 (outOL code act (EvenProg.inPC TL XE (eraseDecorated P₀))
              (EvenProg.outPC TL XE (eraseDecorated P₀)) (eraseDecorated P₀) (ART) HOUT (.comp f' g)
              (EvenProg.yseg y v (.comp f' g)) off ρ τ).1)) =
        fun col => routeIHL Tb TL readers hreaders act code (EvenProg.inPC TL XE (eraseDecorated P₀))
          (EvenProg.outPC TL XE (eraseDecorated P₀)) (eraseDecorated P₀) (ART) Pt Rd D.closeL D.localL D.stripL
          (localHKL code hr hrL (eraseDecorated P₀) (D.routeWP railT P₀) (decoAlg (PT) (DT)) Pt XR O wt Cons lift ty
            lmatL)
          (stripSHKL code act (EvenProg.inPC TL XE (eraseDecorated P₀)) (EvenProg.outPC TL XE (eraseDecorated P₀))
            (eraseDecorated P₀) XR (ART) Pt (PT) (DT) Os lift D.far D.dualL (nextCapL D.nextPort KR)
            (fun y => un (TD.lo y)) sF sD
            (refLift TL un (PT) (DT)) GATE IDP IDL KR)
          (leafHKL code hr hrL (eraseDecorated P₀) (D.routeWP railT P₀) (decoAlg (PT) (DT)) Pt XR O wt Cons (ART) prowL
            (D.turnKR railT))
          (.comp f' g) (EvenProg.yseg y v (.comp f' g)) off ρ τ
          (outOL code act (EvenProg.inPC TL XE (eraseDecorated P₀)) (EvenProg.outPC TL XE (eraseDecorated P₀))
            (eraseDecorated P₀) (ART) HOUT (.comp f' g) (EvenProg.yseg y v (.comp f' g)) off ρ τ) col := 
  routeIslPL_walk_tableK D railT Tb LB Gl d readers hreaders un hun act Pt Rd code₀ locLP stripLP _ _ hr code hrL wt
    Cons lift ty lmatL prowL eS sF sD mat A ML gl loT hτ P₁ D₀ hcount vz κ hunlo hlo hS mate letterP letter_run rfl rfl
    c P₀ y b e he htab hB hctx hfits hact hlen hcE hkept hwins hwords hturns hO hturnsS hnLoc hnLeaf hties hnStrip hlocL
    hstripL isIslandC HOUT hpf

end RouteRCK

end SymPlGH.Record.Direct
