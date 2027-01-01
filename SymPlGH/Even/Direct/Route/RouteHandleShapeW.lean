module

public import SymPlGH.Even.Direct.Route.RouteHandleRouteL
public import SymPlGH.Even.Direct.Route.RouteHandleTablesW
public import SymPlGH.Even.Direct.Route.RouteKeptExpansion
public import SymPlGH.Even.Direct.Route.RouteHandleRouteKL
public import SymPlGH.Even.Direct.Even.EvenDatumPrincipal

/-!
# The island equation of the walk at the lifts at the table of the leaves over their shape keys

Lemma 14.37, at the lifts of the letters
(Lemma 14.24).

The island equation of the walk at the lifts at the relifting algebra holds with the leaves read by the table over their
shape keys (`EvenProg.leafHPKW`), a program fixed before any input, in place of the table over the word program of the
expression: at named letters (`routeIslPL_walk_namedRW`, from `routeIslPL_walk_tablesRW`) and at the route
(`routeIslPL_walk_routeCRW`), read with the permutations of the words at the expansion of the route at its table, which
depend on the expansion only through its letters (`inPC_congr`, `outPC_congr`). At every leaf the program reads the
keyed handle of the leaf over the word program of the expression (`EvenProg.leafHPKW_sub`), when the word coordinates
agree at word nodes with one shape and port words over any two word programs, as the turn coordinates at the read cups
of the letters do (`turnCoords_congr₂`).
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

section RouteRN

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

/-- **routeIslPL_walk_named at the relifting algebra** (`liftSelReliftTD`). -/
theorem routeIslPL_walk_namedRW [RT.PrincipalReaders] (letterP : Program (ℕ × Bool) ℕ PB NB)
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
    (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
    (hwpD : wp = turnCoords X letterCup (eraseDecorated P₀))
    {closeL localL stripL leafL : ℕ → Bool}
    (hKLE : ∀ l, (closeL l || localL l) = true → ∀ u v e, X.table l u v = some e → (l, u, v) ∈ KLE)
    (hKLEK : ∀ k ∈ KLE, k.2.1.length ≤ K ∧ k.2.2.length ≤ K)
    (hKT : ∀ l, (closeL l || localL l) = true → ∀ u v e, X.table l u v = some e → (readSlots e).length ≤ KT)
    (hleafK : ∀ (ws : WordProgram) (s : CExpr R₀.signature),
      (∀ p ∈ CExpr.portWords ws s, (∀ a ∈ p.1, a.1 ∈ names) ∧ ∀ a ∈ p.2, a.1 ∈ names) → isLeafC leafL s = true →
      LeafTie ws s → ∀ (E : Σ u v, OExpr R₀.signature u v) (ps : List ℕ), CExpr.expandVars X ws s = some (E, ps) →
      shapeKey ws s ∈ KLF ∧ (∀ p ∈ CExpr.portWords ws s, p.1.length ≤ K ∧ p.2.length ≤ K) ∧ nVars s ≤ NV ∧
        nWord s ≤ NW ∧ E.2.1.length ≤ KO)
    {Os : ℕ → DecoSel RT RT.Perms} (hturnsS : ∀ off, EvenProg.otAt e.2.2.2.2.1 off = (Os off).tokens)
    {wl : Letter → Fin R₀.letters}
    (hletter : ∀ a, letterP₀.run a = X.letterOf a) (hwl : ∀ x, wlP.run x = wl x)
    (hKg : ∀ a Q ρ h s, Kg < Q.length → gateEL a Q ρ h s = none)
    (hKgL : ∀ Q ρ h s, Kg < Q.length → idLEL Q ρ h s = none)
    (hnLoc : ∀ f g q v, EvenProg.SubAt c 0 0 (.comp f g) q v → isLocalC closeL localL f = true →
      ∀ t ∈ f.tokens, TokNamed names (eraseDecorated P₀) t)
    (hnLeaf : ∀ s q v, EvenProg.SubAt c 0 0 s q v → isLeafC leafL s = true →
      ∀ t ∈ s.tokens, TokNamed names (eraseDecorated P₀) t)
    (hties : ∀ s q v, EvenProg.SubAt c 0 0 s q v → isLeafC leafL s = true → LeafTie (eraseDecorated P₀) s)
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
          (EvenProg.leafHPKW Tb LB Gl R₀ H d hr Pt code hrL un hun X wt (turnCoords X letterCup) Cons prowL KLF NV NW
            KT KO K UW) STRP e
          (.comp f g) q v off ρ (encTyped T un e.2.1.2 (outOL code act (EvenProg.inPC T X (eraseDecorated P₀))
            (EvenProg.outPC T X (eraseDecorated P₀)) (eraseDecorated P₀) (ART) HOUT (.comp f g)
            (EvenProg.yseg y v (.comp f g)) off ρ τ).1)) :
    ∀ f g q v, EvenProg.SubAt c 0 0 (.comp f g) q v → isIslandC (.comp f g) = true → ∀ off (ρ : H) (τ : (ART).Sel),
      (routeIslPL Tb LB Gl R₀ d T readers hreaders un hun act Pt Rd code₀ locLP stripLP Cw ew LOCP
          (EvenProg.leafHPKW Tb LB Gl R₀ H d hr Pt code hrL un hun X wt (turnCoords X letterCup) Cons prowL KLF NV NW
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
  have hwpT : ∀ l s t e, X.table l (portWordAt (eraseDecorated P₀) s) (portWordAt (eraseDecorated P₀) t) = some e →
      wp (.table l s t) = readSlots e := fun l s t e he => by
    rw [hwpD, turnCoords_table_eq, he]
    rfl
  have hwpW : ∀ (ws₁ ws₂ : WordProgram) (a b : CExpr R₀.signature), IsWordNode a →
      CExpr.eraseAddr a = CExpr.eraseAddr b → CExpr.portWords ws₁ a = CExpr.portWords ws₂ b →
        turnCoords X letterCup ws₁ a = turnCoords X letterCup ws₂ b :=
    fun _ _ a b ha he hp => turnCoords_congr₂ X letterCup a b ha he hp
  have hfin := fun s q v (hs : EvenProg.SubAt c 0 0 s q v) hl =>
    hleafK _ s (portWords_named s (hnLeaf s q v hs hl)) hl (hties s q v hs hl)
  exact routeIslPL_walk_tablesRW Tb LB Gl R₀ d T readers hreaders un hun act Pt Rd code₀ locLP stripLP Cw ew hr code
    hrL X wt
    wp tl loT hτ P₁ D₀ hcount vz κ hunlo hlo hdual hmate hS Cons lift ty lmatL prowL KLE KLF NV NW KT KO K eS far
      dualL letterP₀ wlP Kg nextPort sF sD
    gateEL idEL idLEL letterP letter_run c P₀ y b e he htab hB hact hlen hc hwins hwords hdec hturns hO hwpT
      (turnCoords X letterCup) hwpD hwpW hKLE
      hKLEK hKT hfin hturnsS hletter hwl hKg hKgL hnLoc hnLeaf hnStrip hlocL hstripL
    hdisjF isIslandC HOUT hpf hfit

end RouteRN

section RouteRC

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
  D.dualL (routeLetterFinProgram C) (EvenProg.capPortTabProgram KR (nextCapL D.nextPort KR)) wlP
  (slotMapProgram eS sF) (slotMapProgram eS sD) (gateTabPL Pt LB KR GATE) (idTabPL Pt LB eS IDP) (idLTabPL Pt LB KR IDL)
  (gateWBL Pt LB KR GATE) (idWBL Pt LB IDP) UW

end RouteRC

end SymPlGH.Record.Direct
