module

public import SymPlGH.Even.Direct.Route.RouteProbeCapL
public import SymPlGH.Even.Direct.TD.TDWalkCaps

/-!
# One cap of the probe walk at the lifts over the environments of the walk

Section 13 and Lemma 14.37: the probe walk at the lifts on an island
core fits the cap `probeFoldCL 3^probeFoldEL` of the probe fold at every environment of the walk, the growth constant
`K1` being `0` since the typed program of the context has at most the size of the environment nodes
(`probeFitsL_routeR0`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (PB NB BB lensOf)
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps Tok WEnvL wenvLBits WFrame wgFrBits LiftSt liftStBits
  colBits NoDupRef plBits pcolBits svColBits SmallToks ntok pfrBL prsBL pTabW pcBnd pcBnd_mono)

section RunR

variable {L : ExactFieldPresentation} {RT : RecordDatum L} [RT.PrincipalReaders] {laws : RT.Laws}
  {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (LB : LedgerOps Λ) (Gl : List ℕ) (R₀ : RecordDatum L) {H : Type} [Group H] [Fintype H] [DecidableEq H] (d : ℕ)
  (T : LiftedLetters RT R₀.letters H) (readers : Fin R₀.letters → ℕ)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a) (un : Fin RT.letters → Fin R₀.letters)
  (hun : ∀ x, RT.readerCount x = readers (un x)) (act : H → RT.Perms → RT.Perms)
  (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter) (loT : Letter → Fin RT.letters)
  {A : H → Matrix RT.Reg RT.Reg L.K} {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))}
  (hτ : SlotTwist T A act readers hreaders τ) (P₁ : DecoProgram) (D₀ : DecoReading R₀)
  (hcount : ∀ a, R₀.readerCount (un a) = RT.readerCount a) (vz : ℕ → RT.Perms) (κ : ℕ → H)
  (hunlo : ∀ l a, un (T.lo l a) = a) (hlo : ∀ x l, loT (tl x l) = T.lo l (lo x))
  (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
  (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹) (hS : T.ActsOnSorts readers hreaders act)
  (Pt : ProbeTables M hsize Λ val) {d₀ : ℕ} (code₀ : R₀.Perms ↪ Fin d₀)
  (locLP stripLP : Program ℕ Bool NB BB) (K0 : ℕ)

local notation "PT" => typedDecoProgram T lo tl P₁
set_option quotPrecheck false in
local notation "DT" => tdReading D₀ loT un hcount vz P₁ act κ
set_option quotPrecheck false in
local notation "HC" => refCons_typed T un lo tl P₁ (DT) hmate hdual hlo hunlo
set_option quotPrecheck false in
local notation "ART" => liftSelReliftTD lo tl loT hτ P₁ D₀ un hcount vz κ hun hunlo hlo hdual hmate hS
local notation "EL" => WEnvL Tb Gl R₀ H d
local notation "ILF" => EL × WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H)))
local notation "IXF" => prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (wgFrBits (liftStBits RT H) (aToksBits RT H))
local notation "BLK" locHPL "," leafHPL "," stripVPL => EvenProg.probeBlockPL Tb LB Gl R₀ H d Pt (aToksBits RT H)
  locLP stripLP locHPL leafHPL stripVPL

/-- **The probe walk at the lifts on a core fits one cap of the probe fold at the relifting algebra**, uniform over the
environments of the walk (`probeFitsL_routeR` at `K1 = 0`): the typed program of the context of an environment has at
most its size nodes (`prog_length_le_envL`). The caps `Cwi`, `ewi` of the island hook. -/
theorem probeFitsL_routeR0 (e : EL) {vals : List RT.Perms}
    (hctx : e.2.2.1.1.1 = ((PT), lensOf (PT), vals)) (hfits : EvenProg.DCtx.Fits ((PT), lensOf (PT), vals) (DT))
    (locHPL : Program ILF Pt.LEntry IXF (plBits Pt LB))
    (leafHPL : Program ILF (Fin M.blocks → Pt.Entry) IXF (pcolBits Pt LB))
    (stripVPL : Program ILF (Fin M.blocks → StripVal Pt) IXF (svColBits Pt LB))
    (J : CExpr R₀.signature) (q v off : ℕ) (ρ : H) (sv : (ART).Sel) :
    ProbeFitsL Tb LB Gl R₀ d T readers hreaders un hun act Pt code₀ locLP stripLP
      (probeFoldCL RT Pt LB H K0 (EvenProg.progOutC (BLK locHPL, leafHPL, stripVPL))
          (EvenProg.progOutE (BLK locHPL, leafHPL, stripVPL)) *
        3 ^ probeFoldEL RT Pt LB H K0 (EvenProg.progOutC (BLK locHPL, leafHPL, stripVPL))
          (EvenProg.progOutE (BLK locHPL, leafHPL, stripVPL)))
      (probeFoldEL RT Pt LB H K0 (EvenProg.progOutC (BLK locHPL, leafHPL, stripVPL))
        (EvenProg.progOutE (BLK locHPL, leafHPL, stripVPL)))
      locHPL leafHPL stripVPL e J q v off ρ (encTyped T un e.2.1.2 sv.1) := by
  have hP := prog_length_le_envL Tb LB Gl R₀ H d e hctx
  exact probeFitsL_routeR Tb LB Gl R₀ d T readers hreaders un hun act lo tl loT hτ P₁ D₀ hcount vz κ hunlo hlo hdual
    hmate hS Pt code₀ locLP stripLP K0 e hctx hfits locHPL leafHPL stripVPL (K1 := 0) (Ω := 0) (by omega) J q v off ρ sv

end RunR

end SymPlGH.Record.Direct
