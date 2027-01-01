module

public import SymPlGH.Even.Direct.Route.RouteHandleShapeW
public import SymPlGH.Even.Direct.Route.RouteHandleRouteKL
public import SymPlGH.Even.Direct.Even.EvenDatumPrincipal

/-!
# The island equation at the route at the relifting algebra at the common turn bound

Lemma 14.37, at the lifts of the letters
(Lemma 14.24).

The island equation of the walk at the lifts at the route at the relifting algebra (`routeIslPL_walk_routeCRW`) holds
with the keyed handles of the local maps and of the leaves at the common turn bound `turnKR` of the local entries and
of the leaves (`routeIslPL_walk_routeCRWK`), the reader slots of the local entries being at most `locTR`.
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

/-- **The island equation of the walk at the lifts at the route at the relifting algebra at the common turn bound**
(`routeIslPL_walk_routeCRW` with the keyed handles of the local maps and of the leaves at the bound `turnKR` of the
turn slots of the local entries and of the leaves). -/
theorem routeIslPL_walk_routeCRWK (c : CExpr (C.datum f conj).signature)
    (P₀ : DecoProgram) (y : List (Fin d)) (b : EvenProg.TDBase Tb Gl) (e : WEnvL Tb Gl (C.datum f conj)
      (Equiv.Perm V) d)
    (he : (EvenProg.envLP Tb LB Gl TL XR (nameLetterProgram names) (routeLetter_val C) code act code₀).run
      (((c, P₀), y), b) = e)
    {vals : List (TD.datum f conj).Perms} {Ks : ℕ} (htab : TabReads TL un (PT) (DT) e.2.1.2)
    (hB : EvenProg.BaseOK Tb Gl (PT) (DT) (lensOf (PT)) vals Ks e.2.2)
    (hact : ∀ g, act 1 g = g)
    (hlen : ∀ w, (portWordAt (eraseDecorated P₀) w).length = b.1.1.1.2.1.getD (typedAddr w.1 (1 : Equiv.Perm V)) 0)
    (hc : ∃ (E : Σ u v, OExpr (C.datum f conj).signature u v) (ps : List ℕ),
      CExpr.expandVars XR (eraseDecorated P₀) c = some (E, ps))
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
      ProbeForm (isLocalC D.closeL D.localL) (isStripC D.stripL) (isLeafC D.leafL) (.comp f' g))
    (hfit : ∀ f' g q v, EvenProg.SubAt c 0 0 (.comp f' g) q v → isIslandC (.comp f' g) = true →
      ∀ off (ρ : Equiv.Perm V) (τ : (ART).Sel),
        ProbeFitsL Tb LB Gl (C.datum f conj) d TL readers hreaders un hun act Pt code₀ locLP stripLP Cw ew LOCP
          (EvenProg.leafHPKW Tb LB Gl (C.datum f conj) (Equiv.Perm V) d hr Pt code hrL un hun XR
            wt (WPF) Cons prowL (D.leafKeysR railT) (D.leafNVR railT) (D.leafNWR railT)
            (D.turnKR railT) (D.leafKOR railT) KR UW) STRP e
          (.comp f' g) q v off ρ (encTyped TL un e.2.1.2 (outOL code act (EvenProg.inPC TL XR (eraseDecorated P₀))
            (EvenProg.outPC TL XR (eraseDecorated P₀)) (eraseDecorated P₀) (ART) HOUT (.comp f' g)
            (EvenProg.yseg y v (.comp f' g)) off ρ τ).1)) :
    ∀ f' g q v, EvenProg.SubAt c 0 0 (.comp f' g) q v → isIslandC (.comp f' g) = true →
      ∀ off (ρ : Equiv.Perm V) (τ : (ART).Sel),
      (routeIslPL Tb LB Gl (C.datum f conj) d TL readers hreaders un hun act Pt Rd code₀ locLP stripLP Cw ew LOCP
          (EvenProg.leafHPKW Tb LB Gl (C.datum f conj) (Equiv.Perm V) d hr Pt code hrL un hun XR
            wt (WPF) Cons prowL (D.leafKeysR railT) (D.leafNVR railT) (D.leafNWR railT)
            (D.turnKR railT) (D.leafKOR railT) KR UW) STRP).run
          (e, ((10, EvenProg.rootAt q (.comp f' g), v, off, (ρ, 1, 1), encTyped TL un e.2.1.2 τ.1),
            encTyped TL un e.2.1.2 (outOL code act (EvenProg.inPC TL XE (eraseDecorated P₀))
              (EvenProg.outPC TL XE (eraseDecorated P₀)) (eraseDecorated P₀) (ART) HOUT (.comp f' g)
              (EvenProg.yseg y v (.comp f' g)) off ρ τ).1)) =
        fun col => islandHPL code act (EvenProg.inPC TL XE (eraseDecorated P₀))
          (EvenProg.outPC TL XE (eraseDecorated P₀))
          (eraseDecorated P₀) (TL).σ (ART) Pt Rd ((TL).selWord readers hreaders) D.closeL D.localL D.stripL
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
  rw [inPC_congr (eraseDecorated P₀) TL (X := XE) (X' := XR) rfl,
    outPC_congr (eraseDecorated P₀) TL (X := XE) (X' := XR) rfl]
  obtain ⟨hKLE, hKLEW, hKT⟩ := D.locKeysR_spec railT
  have hKT' := fun l hl u v e'' he => (hKT l hl u v e'' he).trans (D.locTR_le_turnKR railT)
  have hKLEK : ∀ k ∈ D.locKeysR railT, k.2.1.length ≤ KR ∧ k.2.2.length ≤ KR := fun k hk =>
    ⟨(hKLEW k hk).1.trans (D.locWR_le_keyK railT), (hKLEW k hk).2.trans (D.locWR_le_keyK railT)⟩
  have hleafK : ∀ (ws : WordProgram) (s' : CExpr (C.datum f conj).signature),
      (∀ p ∈ CExpr.portWords ws s', (∀ a ∈ p.1, a.1 ∈ names) ∧ ∀ a ∈ p.2, a.1 ∈ names) → isLeafC D.leafL s' = true →
      LeafTie ws s' → ∀ (E : Σ u v, OExpr (C.datum f conj).signature u v) (ps : List ℕ),
        CExpr.expandVars XR ws s' = some (E, ps) →
      shapeKey ws s' ∈ D.leafKeysR railT ∧ (∀ p ∈ CExpr.portWords ws s', p.1.length ≤ KR ∧ p.2.length ≤ KR) ∧
        nVars s' ≤ D.leafNVR railT ∧ nWord s' ≤ D.leafNWR railT ∧ E.2.1.length ≤ D.leafKOR railT := by
    intro ws s' hn hl ht E ps hx
    obtain ⟨h1, h2, h3⟩ := D.leafKeysR_spec railT ws s' hn hl ht E ps hx
    exact ⟨h1, fun p hp => ⟨(h2 p hp).1.trans (D.leafWR_le_keyK railT), (h2 p hp).2.trans (D.leafWR_le_keyK railT)⟩,
      h3⟩
  exact routeIslPL_walk_namedRW Tb LB Gl (C.datum f conj) d TL readers hreaders un hun act Pt Rd code₀ locLP stripLP Cw
    ew
    hr code hrL XR wt (D.routeWP railT P₀) (routeTypedLetter names s) loT hτ P₁ D₀ hcount vz κ hunlo hlo (HD) (HM) hS
    Cons lift ty lmatL prowL (D.locKeysR railT)
    (D.leafKeysR railT) (D.leafNVR railT) (D.leafNWR railT) (D.turnKR railT) (D.leafKOR railT) KR eS D.far D.dualL
    (routeLetterFinProgram C) (routeLetterMapProgram TD un) KR D.nextPort sF sD GATE IDP IDL (nameLetterProgram names)
    (routeLetter_val C) c P₀ y b e he htab hB hact hlen hc hwins hwords (routeDecProgram_run names s) hturns hO (letterCupOf
      (R := C.datum f conj) C.lo (C.lo_dual_datum (f := f) (conj := conj)))
    rfl hKLE hKLEK hKT'
    hleafK hturnsS (routeLetterFinProgram_run C) (routeLetterMapProgram_run TD un)
    (fun a Q ρ h s' hQ => gateHL_none (laws := laws) TL mat A readers hreaders ML Pt D.far D.dualL D.nextPort D.gate gl
      KR wt a Q ρ h s' hQ)
    (fun Q ρ h s' hQ => idLHL_none (laws := laws) TL mat A readers hreaders ML Pt KR wt Q ρ h s' hQ)
    hnLoc hnLeaf hties hnStrip hlocL hstripL D.leaf_disj isIslandC HOUT hpf hfit

end RouteRCK

end SymPlGH.Record.Direct
