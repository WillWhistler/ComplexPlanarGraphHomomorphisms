module

public import SymPlGH.Even.Direct.Route.RouteHandleTablesL
public import SymPlGH.Evaluation.Odd.Record.Even.EvenProbeKeyedW

/-!
# The island equation of the walk at the lifts at the keyed handles with the leaves over their shape keys

Lemma 14.37, at the lifts of the letters
(Lemma 14.24).

The island equation of the walk at the lifts at the relifting algebra holds with the leaves read by the table over their
shape keys (`EvenProg.leafHPKW`), a program fixed before any input, in place of the table over the word program of the
expression: at the keyed handle programs (`routeIslPL_walk_routeRW`) and at the fixed finite tables of the gates and the
identities (`routeIslPL_walk_tablesRW`). At every leaf the program reads the keyed handle of the leaf over the word
program of the expression (`EvenProg.leafHPKW_sub`), when the word coordinates agree at word nodes with one shape and
port words over any two word programs, as the turn coordinates at the read cups of the letters do (`turnCoords_congr₂`).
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

section RouteRK

local notation "RExpr" => SymPlGH.Evaluation.Odd.Record.Expr

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (LB : LedgerOps Λ) (Gl : List ℕ) (R₀ : RecordDatum L) {H : Type} [Group H] [Fintype H] [DecidableEq H] (d : ℕ)
  (T : LiftedLetters RT R₀.letters H) (readers : Fin R₀.letters → ℕ)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a) (un : Fin RT.letters → Fin R₀.letters)
  (hun : ∀ x, RT.readerCount x = readers (un x)) (act : H → RT.Perms → RT.Perms)
  (Pt : ProbeTables M hsize Λ val) (Rd : ReadTables Pt Tb) {d₀ : ℕ} (code₀ : R₀.Perms ↪ Fin d₀)
  (locLP stripLP : Program ℕ Bool NB BB) (Cw ew : ℕ)
  (hr : ∀ a, RT.readerCount a ≤ d) (code : RT.Perms ↪ Fin d) (hrL : ∀ a, readers a ≤ d)
  (X : CompressedExpansion R₀.signature) (wt : Λ → ℕ) (wp : CExpr R₀.signature → List ℕ)
  (tl : Letter → H → Letter) (loT : Letter → Fin RT.letters) {A : H → Matrix RT.Reg RT.Reg L.K}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act readers hreaders τ) (P₁ : DecoProgram)
  (D₀ : DecoReading R₀) (hcount : ∀ a, R₀.readerCount (un a) = RT.readerCount a) (vz : ℕ → RT.Perms) (κ : ℕ → H)
  (hunlo : ∀ l a, un (T.lo l a) = a) (hlo : ∀ x l, loT (tl x l) = T.lo l (X.letterOf x))
  (hdual : ∀ x l, tl (dualLetter x) (T.σ (X.letterOf x) * l) = dualLetter (tl x l))
  (hmate : ∀ x, T.σ (X.letterOf (dualLetter x)) = (T.σ (X.letterOf x))⁻¹) (hS : T.ActsOnSorts readers hreaders act)
  (Cons : H → ∀ {u v : List (Fin R₀.letters)} (e : RExpr R₀.signature u v),
    SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms readers e → Prop)
  (lift : Fin R₀.letters → H) (ty : List (Fin R₀.letters) → H → List (Fin RT.letters))
  (lmatL : H → ∀ {u v : List (Fin R₀.letters)} (e : RExpr R₀.signature u v),
    SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms readers e → RT.Perms → H → M.LMat)
  (prowL : H → ∀ {u v : List (Fin R₀.letters)} (e : RExpr R₀.signature u v),
    SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms readers e →
    RT.Perms → H → ∀ tv : List (Σ a : Fin R₀.letters, Fin (readers a)), tv.map Sigma.fst = v → Fin M.blocks →
      M.PRow)
  (KLE : List (ℕ × Word × Word)) (KLF : List (List CToken × List (Word × Word))) (NV NW KT KO K : ℕ)
  (eS : BitEncoding (Σ b : Fin R₀.letters, Fin (readers b))) (far dualL : Fin R₀.letters → Fin R₀.letters)
  (letterP₀ : Program Letter (Fin R₀.letters) letterBits (finBitEncoding R₀.letters))
  (nextPortP : Program (Fin R₀.letters × List (Fin R₀.letters)) (List (Fin R₀.letters))
    (prodBitEncoding (finBitEncoding R₀.letters) (listBitEncoding (finBitEncoding R₀.letters)))
    (listBitEncoding (finBitEncoding R₀.letters)))
  (wlP : Program Letter (Fin R₀.letters) letterBits (finBitEncoding R₀.letters))
  (sFP sDP : Program (Σ a : Fin RT.letters, Fin (RT.readerCount a)) (Σ b : Fin R₀.letters, Fin (readers b)) slotBits
    eS)
  (gateELP : Program (Fin R₀.letters × List (Fin R₀.letters) × H × RT.Perms × H) Pt.LEntry
    (prodBitEncoding (finBitEncoding R₀.letters) (prodBitEncoding (listBitEncoding (finBitEncoding R₀.letters))
      (prodBitEncoding (liftBits H) (prodBitEncoding permsBits (liftBits H))))) (plBits Pt LB))
  (idELP : Program ((Σ b : Fin R₀.letters, Fin (readers b)) × RT.Perms × H × H × Fin M.blocks) Pt.Entry
    (prodBitEncoding eS (prodBitEncoding permsBits (prodBitEncoding (liftBits H) (prodBitEncoding (liftBits H)
      (finBitEncoding M.blocks))))) (EvenProg.peBits Pt LB))
  (idLELP : Program (List (Fin R₀.letters) × H × RT.Perms × H) Pt.LEntry
    (prodBitEncoding (listBitEncoding (finBitEncoding R₀.letters)) (prodBitEncoding (liftBits H)
      (prodBitEncoding permsBits (liftBits H)))) (plBits Pt LB)) (WG WI : ℕ)

local notation "PT" => typedDecoProgram T X.letterOf tl P₁
set_option quotPrecheck false in
local notation "DT" => tdReading D₀ loT un hcount vz P₁ act κ
set_option quotPrecheck false in
local notation "ART" => liftSelReliftTD X.letterOf tl loT hτ P₁ D₀ un hcount vz κ hun hunlo hlo hdual hmate hS
local notation "UW" => uWinLP Tb LB Gl R₀ H d routeDecProgram K
local notation "LOCP" => EvenProg.locHPKL Tb LB Gl R₀ H d hr Pt code hrL X wt Cons lift ty lmatL KLE KT K UW
local notation "STRP" => EvenProg.stripVPKL Tb LB Gl R₀ H d Pt K T un act eS lift far dualL letterP₀ nextPortP wlP sFP
  sDP gateELP idELP idLELP WG WI UW

/-- **routeIslPL_walk_route at the relifting algebra** (`liftSelReliftTD`). -/
theorem routeIslPL_walk_routeRW [RT.PrincipalReaders] (letterP : Program (ℕ × Bool) ℕ PB NB)
    (letter_run : ∀ x, letterP.run x = (X.letterOf x).val) (c : CExpr R₀.signature)
    (P₀ : DecoProgram) (y : List (Fin d)) (b : EvenProg.TDBase Tb Gl) (e : WEnvL Tb Gl R₀ H d)
    (he : (EvenProg.envLP Tb LB Gl T X letterP letter_run code act code₀).run (((c, P₀), y), b) = e)
    {vals : List RT.Perms} {Ks : ℕ} (htab : TabReads T un (PT) (DT) e.2.1.2)
    (hB : EvenProg.BaseOK Tb Gl (PT) (DT) (lensOf (PT)) vals Ks e.2.2)
    (hact : ∀ g, act 1 g = g)
    (hlen : ∀ w, (portWordAt (eraseDecorated P₀) w).length = b.1.1.1.2.1.getD (typedAddr w.1 (1 : H)) 0)
    (hc : ∃ (E : Σ u v, OExpr R₀.signature u v) (ps : List ℕ),
      CExpr.expandVars X (eraseDecorated P₀) c = some (E, ps))
    {wsT : WordProgram} (hwins : e.2.2.2.1 = windowsOf K wsT)
    (hwords : ∀ j, wsT.word j = (typedProgram T X.letterOf tl (eraseDecorated P₀)).word j)
    {names : List ℕ}
    (hdec : ∀ x l, routeDecProgram.run (tl x l) = canonLetter names x)
    {O : ℕ → (decoAlg (PT) (DT)).Sel} (hturns : ∀ off, EvenProg.otAt e.2.2.2.2.1 off = DecoSel.tokens (O off))
    (hO : ∀ off, NoDupRef (O off))
    (hwpT : ∀ l s t e, X.table l (portWordAt (eraseDecorated P₀) s) (portWordAt (eraseDecorated P₀) t) = some e →
      wp (.table l s t) = readSlots e)
    (wpOf : WordProgram → CExpr R₀.signature → List ℕ) (hwpOf : wp = wpOf (eraseDecorated P₀))
    (hwpW : ∀ (ws₁ ws₂ : WordProgram) (a b : CExpr R₀.signature), IsWordNode a →
      CExpr.eraseAddr a = CExpr.eraseAddr b → CExpr.portWords ws₁ a = CExpr.portWords ws₂ b → wpOf ws₁ a = wpOf ws₂ b)
    {closeL localL stripL leafL : ℕ → Bool}
    (hKLE : ∀ l, (closeL l || localL l) = true → ∀ u v e, X.table l u v = some e → (l, u, v) ∈ KLE)
    (hKLEK : ∀ k ∈ KLE, k.2.1.length ≤ K ∧ k.2.2.length ≤ K)
    (hKT : ∀ l, (closeL l || localL l) = true → ∀ u v e, X.table l u v = some e → (readSlots e).length ≤ KT)
    (hfin : ∀ (s : CExpr R₀.signature) (q v : ℕ), EvenProg.SubAt c 0 0 s q v → isLeafC leafL s = true →
      ∀ (E : Σ u v, OExpr R₀.signature u v) (ps : List ℕ),
      CExpr.expandVars X (eraseDecorated P₀) s = some (E, ps) →
      shapeKey (eraseDecorated P₀) s ∈ KLF ∧ (∀ p ∈ CExpr.portWords (eraseDecorated P₀) s,
        p.1.length ≤ K ∧ p.2.length ≤ K) ∧ nVars s ≤ NV ∧ nWord s ≤ NW ∧ E.2.1.length ≤ KO)
    {Os : ℕ → DecoSel RT RT.Perms} (hturnsS : ∀ off, EvenProg.otAt e.2.2.2.2.1 off = (Os off).tokens)
    {nextPort : Fin R₀.letters → List (Fin R₀.letters) → List (Fin R₀.letters)} {wl : Letter → Fin R₀.letters}
    {sF sD : (Σ a : Fin RT.letters, Fin (RT.readerCount a)) → (Σ b : Fin R₀.letters, Fin (readers b))}
    {gateEL : Fin R₀.letters → List (Fin R₀.letters) → H → RT.Perms → H → Pt.LEntry}
    {idEL : (Σ b : Fin R₀.letters, Fin (readers b)) → RT.Perms → H → H → Fin M.blocks → Pt.Entry}
    {idLEL : List (Fin R₀.letters) → H → RT.Perms → H → Pt.LEntry}
    (hletter : ∀ a, letterP₀.run a = X.letterOf a) (hnext : ∀ a Q, nextPortP.run (a, Q) = nextPort a Q)
    (hportK : ∀ a Q, Q.length ≤ K → (nextPort a Q).length ≤ K) (hwl : ∀ x, wlP.run x = wl x)
    (hsF : ∀ s, sFP.run s = sF s) (hsD : ∀ s, sDP.run s = sD s)
    (hgate : ∀ a Q ρ h s, gateELP.run (a, Q, ρ, h, s) = gateEL a Q ρ h s)
    (hid : ∀ x t lam ρ c, idELP.run (x, t, lam, ρ, c) = idEL x t lam ρ c)
    (hidL : ∀ Q ρ h s, idLELP.run (Q, ρ, h, s) = idLEL Q ρ h s)
    (hG : ∀ a Q ρ h s, Pt.plw LB.wt (gateEL a Q ρ h s) ≤ WG)
    (hI : ∀ x t lam ρ c, Pt.pew LB.wt (idEL x t lam ρ c) ≤ WI)
    (hnLoc : ∀ f g q v, EvenProg.SubAt c 0 0 (.comp f g) q v → isLocalC closeL localL f = true →
      ∀ t ∈ f.tokens, TokNamed names (eraseDecorated P₀) t)
    (hnLeaf : ∀ s q v, EvenProg.SubAt c 0 0 s q v → isLeafC leafL s = true →
      ∀ t ∈ s.tokens, TokNamed names (eraseDecorated P₀) t)
    (hnStrip : ∀ f w₁ C w₂ q v,
      EvenProg.SubAt c 0 0 (.comp f (.tensor (.identity w₁) (.tensor C (.identity w₂)))) q v →
      isStripC stripL (.comp f (.tensor (.identity w₁) (.tensor C (.identity w₂)))) = true →
      ∀ t ∈ f.tokens, TokNamed names (eraseDecorated P₀) t)
    (hlocL : ∀ l, locLP.run l = (closeL l || localL l)) (hstripL : ∀ l, stripLP.run l = stripL l)
    (hdisjF : ∀ l, leafL l = true → (closeL l || localL l) = false ∧ stripL l = false)
    (isIslandC : CExpr R₀.signature → Bool)
    (HOUT : CExpr R₀.signature → List (Fin d) → ℕ → H → (ART).Sel → (ART).Sel)
    (hpf : ∀ f g q v, EvenProg.SubAt c 0 0 (.comp f g) q v → isIslandC (.comp f g) = true →
      ProbeForm (isLocalC closeL localL) (isStripC stripL) (isLeafC leafL) (.comp f g))
    (hfit : ∀ f g q v, EvenProg.SubAt c 0 0 (.comp f g) q v → isIslandC (.comp f g) = true →
      ∀ off (ρ : H) (τ : (ART).Sel),
        ProbeFitsL Tb LB Gl R₀ d T readers hreaders un hun act Pt code₀ locLP stripLP Cw ew LOCP
          (EvenProg.leafHPKW Tb LB Gl R₀ H d hr Pt code hrL un hun X wt wpOf Cons prowL KLF NV NW
            KT KO K UW) STRP e
          (.comp f g) q v off ρ (encTyped T un e.2.1.2 (outOL code act (EvenProg.inPC T X (eraseDecorated P₀))
            (EvenProg.outPC T X (eraseDecorated P₀)) (eraseDecorated P₀) (ART) HOUT (.comp f g)
            (EvenProg.yseg y v (.comp f g)) off ρ τ).1)) :
    ∀ f g q v, EvenProg.SubAt c 0 0 (.comp f g) q v → isIslandC (.comp f g) = true → ∀ off (ρ : H) (τ : (ART).Sel),
      (routeIslPL Tb LB Gl R₀ d T readers hreaders un hun act Pt Rd code₀ locLP stripLP Cw ew LOCP
          (EvenProg.leafHPKW Tb LB Gl R₀ H d hr Pt code hrL un hun X wt wpOf Cons prowL KLF NV NW
            KT KO K UW) STRP).run
          (e, ((10, EvenProg.rootAt q (.comp f g), v, off, (ρ, 1, 1), encTyped T un e.2.1.2 τ.1),
            encTyped T un e.2.1.2 (outOL code act (EvenProg.inPC T X (eraseDecorated P₀))
              (EvenProg.outPC T X (eraseDecorated P₀)) (eraseDecorated P₀) (ART) HOUT (.comp f g)
              (EvenProg.yseg y v (.comp f g)) off ρ τ).1)) =
        fun col => islandHPL code act (EvenProg.inPC T X (eraseDecorated P₀)) (EvenProg.outPC T X (eraseDecorated P₀))
          (eraseDecorated P₀) T.σ (ART) Pt Rd (T.selWord readers hreaders) closeL localL stripL
          (localHKL code hr hrL (eraseDecorated P₀) wp (decoAlg (PT) (DT)) Pt X O wt Cons lift ty lmatL)
          (stripSHKL code act (EvenProg.inPC T X (eraseDecorated P₀)) (EvenProg.outPC T X (eraseDecorated P₀))
            (eraseDecorated P₀) X (ART) Pt (PT) (DT) Os lift far dualL nextPort wl sF sD (refLift T un (PT) (DT))
              gateEL idEL
            idLEL K)
          (leafHKL code hr hrL (eraseDecorated P₀) wp (decoAlg (PT) (DT)) Pt X O wt Cons (ART) prowL KT)
          (.comp f g) (EvenProg.yseg y v (.comp f g)) off ρ τ
          (outOL code act (EvenProg.inPC T X (eraseDecorated P₀)) (EvenProg.outPC T X (eraseDecorated P₀))
            (eraseDecorated P₀) (ART) HOUT (.comp f g) (EvenProg.yseg y v (.comp f g)) off ρ τ) col := by
  subst hwpOf
  have htoks : e.1.1.1 = c.tokens := by
    rw [← he, EvenProg.envLP_run]
  have hrecs : e.1.1.2 = EvenProg.recsOf code₀ (eraseDecorated P₀) [] c 0 0 := by
    rw [← he, EvenProg.envLP_run]
  have hlrecs : e.2.1.1 = EvenProg.liftRecsOf T X (eraseDecorated P₀) code act y c 0 := by
    rw [← he, EvenProg.envLP_run]
  have hy : e.1.2 = y := by
    rw [← he, EvenProg.envLP_run]
  have hlenT : e.2.1.2.length = (eraseDecorated P₀).length := by
    rw [← he, EvenProg.envLP_run]
    exact length_wordPermTable T X _
  have hag : ∀ t, TokNamed names (eraseDecorated P₀) t →
      EvenProg.PortsAgree K ((UW).run e) (windowsOf K (eraseDecorated P₀)) t :=
    portsAgree_routeUWin LB T X.letterOf tl hmate hdual hwins hwords hlenT hdec
  exact routeIslPL_walkR Tb LB Gl R₀ d T readers hreaders un hun act X.letterOf tl loT hτ P₁ D₀ hcount vz κ hunlo hlo
    hdual
    hmate hS Pt Rd code₀ locLP stripLP Cw ew X letterP letter_run code c P₀ y b e he hB.ctx hB.fits hB.slots hB.ks hact
    hlen hc
    LOCP (EvenProg.leafHPKW Tb LB Gl R₀ H d hr Pt code hrL un hun X wt wpOf Cons prowL KLF NV NW KT
      KO K UW) STRP hlocL hstripL hdisjF
    (EvenProg.locHPKL_sub Tb LB Gl R₀ H d hr Pt code hrL X wt Cons lift ty lmatL KLE KT K UW htoks hy hB hturns
      hO hwpT hKLE hKLEK hKT (fun f g q v hs hl t ht => hag t (hnLoc f g q v hs hl t ht))
      (fun σ : (ART).Sel => encTyped T un e.2.1.2 σ.1) (fun _ => True))
    (EvenProg.stripVPKL_sub Tb LB Gl R₀ H d Pt K T un act eS lift far dualL letterP₀ nextPortP wlP sFP sDP gateELP
      idELP idLELP WG WI UW code₀ X code htoks hrecs hlrecs hB htab hturnsS hletter hnext hportK hwl hsF hsD hgate
      hid hidL hG hI (ART) (fun σ : (ART).Sel => encTyped T un e.2.1.2 σ.1) (fun _ => True)
      (fun f w₁ C w₂ q v hs hst t ht => hag t (hnStrip f w₁ C w₂ q v hs hst t ht)))
    (fun s q v hs hl _ _ => EvenProg.leafHPKW_sub Tb LB Gl R₀ H d hr Pt code hrL un hun X wt wpOf Cons prowL KLF NV NW
      KT KO K UW code₀ htoks hrecs hy hB hturns hO hwpW (fun s q v hs hl t ht => hag t (hnLeaf s q v hs hl t ht))
      hfin T hreaders act hunlo hS (refCons_typed T un X.letterOf tl P₁ (DT) hmate hdual hlo hunlo)
      (fun _ => True) s q v hs hl)
    isIslandC HOUT hpf hfit

end RouteRK

section RouteRT

local notation "RExpr" => SymPlGH.Evaluation.Odd.Record.Expr

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (LB : LedgerOps Λ) (Gl : List ℕ) (R₀ : RecordDatum L) {H : Type} [Group H] [Fintype H] [DecidableEq H] (d : ℕ)
  (T : LiftedLetters RT R₀.letters H) (readers : Fin R₀.letters → ℕ)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a) (un : Fin RT.letters → Fin R₀.letters)
  (hun : ∀ x, RT.readerCount x = readers (un x)) (act : H → RT.Perms → RT.Perms)
  (Pt : ProbeTables M hsize Λ val) (Rd : ReadTables Pt Tb) {d₀ : ℕ} (code₀ : R₀.Perms ↪ Fin d₀)
  (locLP stripLP : Program ℕ Bool NB BB) (Cw ew : ℕ)
  (hr : ∀ a, RT.readerCount a ≤ d) (code : RT.Perms ↪ Fin d) (hrL : ∀ a, readers a ≤ d)
  (X : CompressedExpansion R₀.signature) (wt : Λ → ℕ) (wp : CExpr R₀.signature → List ℕ)
  (tl : Letter → H → Letter) (loT : Letter → Fin RT.letters) {A : H → Matrix RT.Reg RT.Reg L.K}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act readers hreaders τ) (P₁ : DecoProgram)
  (D₀ : DecoReading R₀) (hcount : ∀ a, R₀.readerCount (un a) = RT.readerCount a) (vz : ℕ → RT.Perms) (κ : ℕ → H)
  (hunlo : ∀ l a, un (T.lo l a) = a) (hlo : ∀ x l, loT (tl x l) = T.lo l (X.letterOf x))
  (hdual : ∀ x l, tl (dualLetter x) (T.σ (X.letterOf x) * l) = dualLetter (tl x l))
  (hmate : ∀ x, T.σ (X.letterOf (dualLetter x)) = (T.σ (X.letterOf x))⁻¹) (hS : T.ActsOnSorts readers hreaders act)
  (Cons : H → ∀ {u v : List (Fin R₀.letters)} (e : RExpr R₀.signature u v),
    SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms readers e → Prop)
  (lift : Fin R₀.letters → H) (ty : List (Fin R₀.letters) → H → List (Fin RT.letters))
  (lmatL : H → ∀ {u v : List (Fin R₀.letters)} (e : RExpr R₀.signature u v),
    SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms readers e → RT.Perms → H → M.LMat)
  (prowL : H → ∀ {u v : List (Fin R₀.letters)} (e : RExpr R₀.signature u v),
    SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms readers e →
    RT.Perms → H → ∀ tv : List (Σ a : Fin R₀.letters, Fin (readers a)), tv.map Sigma.fst = v → Fin M.blocks →
      M.PRow)
  (KLE : List (ℕ × Word × Word)) (KLF : List (List CToken × List (Word × Word))) (NV NW KT KO K : ℕ)
  (eS : BitEncoding (Σ b : Fin R₀.letters, Fin (readers b))) (far dualL : Fin R₀.letters → Fin R₀.letters)
  (letterP₀ : Program Letter (Fin R₀.letters) letterBits (finBitEncoding R₀.letters))
  (wlP : Program Letter (Fin R₀.letters) letterBits (finBitEncoding R₀.letters)) (Kg : ℕ)
  (nextPort : Fin R₀.letters → List (Fin R₀.letters) → List (Fin R₀.letters))
  (sF sD : (Σ a : Fin RT.letters, Fin (RT.readerCount a)) → (Σ b : Fin R₀.letters, Fin (readers b)))
  (gateEL : Fin R₀.letters → List (Fin R₀.letters) → H → RT.Perms → H → Pt.LEntry)
  (idEL : (Σ b : Fin R₀.letters, Fin (readers b)) → RT.Perms → H → H → Fin M.blocks → Pt.Entry)
  (idLEL : List (Fin R₀.letters) → H → RT.Perms → H → Pt.LEntry)

local notation "PT" => typedDecoProgram T X.letterOf tl P₁
set_option quotPrecheck false in
local notation "DT" => tdReading D₀ loT un hcount vz P₁ act κ
set_option quotPrecheck false in
local notation "ART" => liftSelReliftTD X.letterOf tl loT hτ P₁ D₀ un hcount vz κ hun hunlo hlo hdual hmate hS
local notation "UW" => uWinLP Tb LB Gl R₀ H d routeDecProgram K
local notation "LOCP" => EvenProg.locHPKL Tb LB Gl R₀ H d hr Pt code hrL X wt Cons lift ty lmatL KLE KT K UW
local notation "STRP" => EvenProg.stripVPKL Tb LB Gl R₀ H d Pt K T un act eS lift far dualL letterP₀
  (EvenProg.capPortTabProgram K (nextCapL nextPort K)) wlP (slotMapProgram eS sF) (slotMapProgram eS sD) (gateTabPL Pt LB Kg gateEL)
  (idTabPL Pt LB eS idEL) (idLTabPL Pt LB Kg idLEL) (gateWBL Pt LB Kg gateEL) (idWBL Pt LB idEL) UW

/-- **routeIslPL_walk_tables at the relifting algebra** (`liftSelReliftTD`). -/
theorem routeIslPL_walk_tablesRW [RT.PrincipalReaders] (letterP : Program (ℕ × Bool) ℕ PB NB)
    (letter_run : ∀ x, letterP.run x = (X.letterOf x).val) (c : CExpr R₀.signature)
    (P₀ : DecoProgram) (y : List (Fin d)) (b : EvenProg.TDBase Tb Gl) (e : WEnvL Tb Gl R₀ H d)
    (he : (EvenProg.envLP Tb LB Gl T X letterP letter_run code act code₀).run (((c, P₀), y), b) = e)
    {vals : List RT.Perms} {Ks : ℕ} (htab : TabReads T un (PT) (DT) e.2.1.2)
    (hB : EvenProg.BaseOK Tb Gl (PT) (DT) (lensOf (PT)) vals Ks e.2.2)
    (hact : ∀ g, act 1 g = g)
    (hlen : ∀ w, (portWordAt (eraseDecorated P₀) w).length = b.1.1.1.2.1.getD (typedAddr w.1 (1 : H)) 0)
    (hc : ∃ (E : Σ u v, OExpr R₀.signature u v) (ps : List ℕ),
      CExpr.expandVars X (eraseDecorated P₀) c = some (E, ps))
    {wsT : WordProgram} (hwins : e.2.2.2.1 = windowsOf K wsT)
    (hwords : ∀ j, wsT.word j = (typedProgram T X.letterOf tl (eraseDecorated P₀)).word j)
    {names : List ℕ}
    (hdec : ∀ x l, routeDecProgram.run (tl x l) = canonLetter names x)
    {O : ℕ → (decoAlg (PT) (DT)).Sel} (hturns : ∀ off, EvenProg.otAt e.2.2.2.2.1 off = DecoSel.tokens (O off))
    (hO : ∀ off, NoDupRef (O off))
    (hwpT : ∀ l s t e, X.table l (portWordAt (eraseDecorated P₀) s) (portWordAt (eraseDecorated P₀) t) = some e →
      wp (.table l s t) = readSlots e)
    (wpOf : WordProgram → CExpr R₀.signature → List ℕ) (hwpOf : wp = wpOf (eraseDecorated P₀))
    (hwpW : ∀ (ws₁ ws₂ : WordProgram) (a b : CExpr R₀.signature), IsWordNode a →
      CExpr.eraseAddr a = CExpr.eraseAddr b → CExpr.portWords ws₁ a = CExpr.portWords ws₂ b → wpOf ws₁ a = wpOf ws₂ b)
    {closeL localL stripL leafL : ℕ → Bool}
    (hKLE : ∀ l, (closeL l || localL l) = true → ∀ u v e, X.table l u v = some e → (l, u, v) ∈ KLE)
    (hKLEK : ∀ k ∈ KLE, k.2.1.length ≤ K ∧ k.2.2.length ≤ K)
    (hKT : ∀ l, (closeL l || localL l) = true → ∀ u v e, X.table l u v = some e → (readSlots e).length ≤ KT)
    (hfin : ∀ (s : CExpr R₀.signature) (q v : ℕ), EvenProg.SubAt c 0 0 s q v → isLeafC leafL s = true →
      ∀ (E : Σ u v, OExpr R₀.signature u v) (ps : List ℕ),
      CExpr.expandVars X (eraseDecorated P₀) s = some (E, ps) →
      shapeKey (eraseDecorated P₀) s ∈ KLF ∧ (∀ p ∈ CExpr.portWords (eraseDecorated P₀) s,
        p.1.length ≤ K ∧ p.2.length ≤ K) ∧ nVars s ≤ NV ∧ nWord s ≤ NW ∧ E.2.1.length ≤ KO)
    {Os : ℕ → DecoSel RT RT.Perms} (hturnsS : ∀ off, EvenProg.otAt e.2.2.2.2.1 off = (Os off).tokens)
    {wl : Letter → Fin R₀.letters}
    (hletter : ∀ a, letterP₀.run a = X.letterOf a) (hwl : ∀ x, wlP.run x = wl x)
    (hKg : ∀ a Q ρ h s, Kg < Q.length → gateEL a Q ρ h s = none)
    (hKgL : ∀ Q ρ h s, Kg < Q.length → idLEL Q ρ h s = none)
    (hnLoc : ∀ f g q v, EvenProg.SubAt c 0 0 (.comp f g) q v → isLocalC closeL localL f = true →
      ∀ t ∈ f.tokens, TokNamed names (eraseDecorated P₀) t)
    (hnLeaf : ∀ s q v, EvenProg.SubAt c 0 0 s q v → isLeafC leafL s = true →
      ∀ t ∈ s.tokens, TokNamed names (eraseDecorated P₀) t)
    (hnStrip : ∀ f w₁ C w₂ q v,
      EvenProg.SubAt c 0 0 (.comp f (.tensor (.identity w₁) (.tensor C (.identity w₂)))) q v →
      isStripC stripL (.comp f (.tensor (.identity w₁) (.tensor C (.identity w₂)))) = true →
      ∀ t ∈ f.tokens, TokNamed names (eraseDecorated P₀) t)
    (hlocL : ∀ l, locLP.run l = (closeL l || localL l)) (hstripL : ∀ l, stripLP.run l = stripL l)
    (hdisjF : ∀ l, leafL l = true → (closeL l || localL l) = false ∧ stripL l = false)
    (isIslandC : CExpr R₀.signature → Bool)
    (HOUT : CExpr R₀.signature → List (Fin d) → ℕ → H → (ART).Sel → (ART).Sel)
    (hpf : ∀ f g q v, EvenProg.SubAt c 0 0 (.comp f g) q v → isIslandC (.comp f g) = true →
      ProbeForm (isLocalC closeL localL) (isStripC stripL) (isLeafC leafL) (.comp f g))
    (hfit : ∀ f g q v, EvenProg.SubAt c 0 0 (.comp f g) q v → isIslandC (.comp f g) = true →
      ∀ off (ρ : H) (τ : (ART).Sel),
        ProbeFitsL Tb LB Gl R₀ d T readers hreaders un hun act Pt code₀ locLP stripLP Cw ew LOCP
          (EvenProg.leafHPKW Tb LB Gl R₀ H d hr Pt code hrL un hun X wt wpOf Cons prowL KLF NV NW
            KT KO K UW) STRP e
          (.comp f g) q v off ρ (encTyped T un e.2.1.2 (outOL code act (EvenProg.inPC T X (eraseDecorated P₀))
            (EvenProg.outPC T X (eraseDecorated P₀)) (eraseDecorated P₀) (ART) HOUT (.comp f g)
            (EvenProg.yseg y v (.comp f g)) off ρ τ).1)) :
    ∀ f g q v, EvenProg.SubAt c 0 0 (.comp f g) q v → isIslandC (.comp f g) = true → ∀ off (ρ : H) (τ : (ART).Sel),
      (routeIslPL Tb LB Gl R₀ d T readers hreaders un hun act Pt Rd code₀ locLP stripLP Cw ew LOCP
          (EvenProg.leafHPKW Tb LB Gl R₀ H d hr Pt code hrL un hun X wt wpOf Cons prowL KLF NV NW
            KT KO K UW) STRP).run
          (e, ((10, EvenProg.rootAt q (.comp f g), v, off, (ρ, 1, 1), encTyped T un e.2.1.2 τ.1),
            encTyped T un e.2.1.2 (outOL code act (EvenProg.inPC T X (eraseDecorated P₀))
              (EvenProg.outPC T X (eraseDecorated P₀)) (eraseDecorated P₀) (ART) HOUT (.comp f g)
              (EvenProg.yseg y v (.comp f g)) off ρ τ).1)) =
        fun col => islandHPL code act (EvenProg.inPC T X (eraseDecorated P₀)) (EvenProg.outPC T X (eraseDecorated P₀))
          (eraseDecorated P₀) T.σ (ART) Pt Rd (T.selWord readers hreaders) closeL localL stripL
          (localHKL code hr hrL (eraseDecorated P₀) wp (decoAlg (PT) (DT)) Pt X O wt Cons lift ty lmatL)
          (stripSHKL code act (EvenProg.inPC T X (eraseDecorated P₀)) (EvenProg.outPC T X (eraseDecorated P₀))
            (eraseDecorated P₀) X (ART) Pt (PT) (DT) Os lift far dualL (nextCapL nextPort K) wl sF sD
            (refLift T un (PT) (DT)) gateEL idEL
            idLEL K)
          (leafHKL code hr hrL (eraseDecorated P₀) wp (decoAlg (PT) (DT)) Pt X O wt Cons (ART) prowL KT)
          (.comp f g) (EvenProg.yseg y v (.comp f g)) off ρ τ
          (outOL code act (EvenProg.inPC T X (eraseDecorated P₀)) (EvenProg.outPC T X (eraseDecorated P₀))
            (eraseDecorated P₀) (ART) HOUT (.comp f g) (EvenProg.yseg y v (.comp f g)) off ρ τ) col := by
  exact routeIslPL_walk_routeRW Tb LB Gl R₀ d T readers hreaders un hun act Pt Rd code₀ locLP stripLP Cw ew hr code hrL
    X wt
    wp tl loT hτ P₁ D₀ hcount vz κ hunlo hlo hdual hmate hS Cons lift ty lmatL prowL KLE KLF NV NW KT KO K eS far
      dualL letterP₀
    (EvenProg.capPortTabProgram K (nextCapL nextPort K)) wlP (slotMapProgram eS sF) (slotMapProgram eS sD) (gateTabPL Pt LB Kg gateEL)
    (idTabPL Pt LB eS idEL) (idLTabPL Pt LB Kg idLEL) (gateWBL Pt LB Kg gateEL) (idWBL Pt LB idEL) letterP letter_run
    c P₀ y b e he htab hB hact hlen hc hwins hwords hdec hturns hO hwpT wpOf hwpOf hwpW hKLE
    hKLEK hKT hfin hturnsS hletter (EvenProg.capPortTabProgram_run (nextCapL_long nextPort K)) (nextCapL_length nextPort K)
    hwl (fun _ => rfl) (fun _ => rfl) (gateTabPL_run Pt LB hKg) (fun _ _ _ _ _ => rfl) (idLTabPL_run Pt LB hKgL)
    (plw_le_gateWBL Pt LB hKg) (pew_le_idWBL Pt LB idEL) hnLoc hnLeaf hnStrip hlocL hstripL hdisjF isIslandC HOUT hpf
    hfit

end RouteRT


end SymPlGH.Record.Direct
