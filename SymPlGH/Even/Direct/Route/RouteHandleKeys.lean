module

public import SymPlGH.Even.Direct.Route.RouteIslandHandleL
public import SymPlGH.Even.Direct.Route.RouteUntypedWindows
public import SymPlGH.Evaluation.Odd.Record.Even.EvenStripProbePL

/-!
# The island equation of the walk at the lifts at the keyed handle programs

Lemma 14.37, at the lifts of the letters
(Lemma 14.24).

The island equation of the walk at the lifts (`routeIslPL_walk`) holds at the keyed handle programs of the local maps,
the leaves and the strips at the lifts (`locHPKL`, `leafHPKL`, `stripVPKL`), read at the windows of the untyped word
program decoded from the typed windows of the base (`uWinLP` at the decoder `routeDecProgram`): the handles they read are
`localHKL`, `leafHKL` and `stripSHKL` (`routeIslPL_walk_route`). The windows are read at every port of the local
coupons, the leaves and the strip coupons of the expression, whose node words carry names of the datum (`TokNamed`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (PB NB BB lensOf WInfo wIsB windowsOf)
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps Tok WEnvL wenvLBits WFrame wgFrBits LiftSt liftStBits
  colBits NoDupRef plBits pcolBits svColBits letterBits slotBits permsBits)

section Route

local notation "RExpr" => SymPlGH.Evaluation.Odd.Record.Expr

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (LB : LedgerOps Λ) (Gl : List ℕ) (R₀ : RecordDatum L) {H : Type} [Group H] [Fintype H] [DecidableEq H] (d : ℕ)
  (T : LiftedLetters RT R₀.letters H) (readers : Fin R₀.letters → ℕ)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a) (un : Fin RT.letters → Fin R₀.letters)
  (hun : ∀ x, RT.readerCount x = readers (un x)) (act : H → RT.Perms → RT.Perms)
  (P : DecoProgram) (D : DecoReading RT) (hunlo : ∀ l a, un (T.lo l a) = a)
  (hS : T.ActsOnSorts readers hreaders act)
  (hcons : ∀ (a : ℕ) (m : RT.Perms) (b : Bool), SelWord.letters (DecoSel.den P D (.ref a m b)) =
    T.word ((SelWord.letters (DecoSel.den P D (.ref a m b))).map un) (refLift T un P D a b))
  (Pt : ProbeTables M hsize Λ val) (Rd : ReadTables Pt Tb) {d₀ : ℕ} (code₀ : R₀.Perms ↪ Fin d₀)
  (locLP stripLP : Program ℕ Bool NB BB) (Cw ew : ℕ)
  (hr : ∀ a, RT.readerCount a ≤ d) (code : RT.Perms ↪ Fin d) (hrL : ∀ a, readers a ≤ d)
  (X : CompressedExpansion R₀.signature) (wt : Λ → ℕ) (wp : CExpr R₀.signature → List ℕ)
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

local notation "AL" => liftSelTyped T readers hreaders un hun act P D hunlo hS hcons
local notation "UW" => uWinLP Tb LB Gl R₀ H d routeDecProgram K
local notation "LOCP" => EvenProg.locHPKL Tb LB Gl R₀ H d hr Pt code hrL X wt Cons lift ty lmatL KLE KT K UW
local notation "STRP" => EvenProg.stripVPKL Tb LB Gl R₀ H d Pt K T un act eS lift far dualL letterP₀ nextPortP wlP sFP
  sDP gateELP idELP idLELP WG WI UW

end Route

/-! ## At the relifting algebra -/

section RouteR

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

end RouteR

end SymPlGH.Record.Direct
