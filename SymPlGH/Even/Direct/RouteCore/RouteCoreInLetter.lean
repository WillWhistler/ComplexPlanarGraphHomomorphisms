module

public import SymPlGH.Even.Direct.RouteCore.RouteCoreHeadReads
public import SymPlGH.Evaluation.Odd.Record.Even.EvenStripPassLP
public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkEnvL

/-!
# The input letter of an island core at the route, read off its island input

Lemma 14.36 (at an island core the support of the enlarged root row `u_c` is read off the input letter of the core),
Lemma 14.37, at the lifts of the letters (Section 14).

The walk at the lifts reads an island core by its hook on its input moved by the label of its frame at the left lift
of its input word (`tdHL`, `tdH11`), and this moved input is the input selection of the visit of the core. The island
input of the core holds the frame of the core with its word before the move. So the letters of the input of a core
are those of the word of the frame of its island input moved by the label of the frame at the left lift of the input
word of the core at the right lift of the frame (`routeInMvProgram`, `routeInFrLP`), and the label of the input letter is the
code of its value when that moved word denotes one letter (`routeKqInFr`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr DecoProgram eraseDecorated liftBits)
open SymPlGH.Record.Direct.CompileProg (NB PB BB)

section InFrame

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (LB : LedgerOps Λ) (Gl : List ℕ) (R₀ : RecordDatum L) (H : Type) [Group H] [Fintype H] [DecidableEq H] (d : ℕ)
  {St : Type} (eSt : BitEncoding St)
  (sitesP : Program (WEnvL Tb Gl R₀ H d × (WFrame (LiftSt H RT.Perms) St × St))
    (List (Option (WFrame (LiftSt H RT.Perms) St)))
    (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (prodBitEncoding (wgFrBits (liftStBits RT H) eSt) eSt))
    (listBitEncoding (optionBitEncoding (wgFrBits (liftStBits RT H) eSt))))
  (mvProgram : Program (WEnvL Tb Gl R₀ H d × (RT.Perms × (H × St))) St
    (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (prodBitEncoding (permsBits (R := RT)) (prodBitEncoding (liftBits H)
      eSt))) eSt)
  (readers : Fin R₀.letters → ℕ)
  (unL : (Σ a : Fin RT.letters, Fin (RT.readerCount a)) → Σ a : Fin R₀.letters, Fin (readers a)) (Omax : ℕ)
  (tokP : Program St (List (Tok RT)) eSt (termBits RT))

/-- **The frame of the island input at a point.** -/
def rFrProgram : Program (RPt Tb Gl R₀ H d (St := St)) (WFrame (LiftSt H RT.Perms) St) (rptBits Tb LB Gl R₀ H d eSt)
    (wgFrBits (liftStBits RT H) eSt) :=
  (projectFirst _ _).comp ((projectSecond _ _).comp (projectFirst _ _))

omit [Group H] in
@[simp] theorem rFrProgram_run (x : RPt Tb Gl R₀ H d (St := St)) : (rFrProgram Tb LB Gl R₀ H d eSt).run x = x.1.2.1 := by
  simp [rFrProgram]

/-- **The moved word of the frame of the island input at a point**: the word of the frame moved by the label of the
frame at the left lift of the input word of the subterm at the token of the frame, at the right lift of the frame. -/
def routeInMvProgram : Program (RPt Tb Gl R₀ H d (St := St)) St (rptBits Tb LB Gl R₀ H d eSt) eSt :=
  mvProgram.comp ((rEnvProgram Tb LB Gl R₀ H d eSt).fanout
    (((projectFirst _ _).comp ((projectSecond _ _).comp (frHPG (rFrProgram Tb LB Gl R₀ H d eSt)))).fanout
      ((permLiftProgram.comp
          (((liftInPP (elLRecs Tb LB Gl R₀ H d)).comp ((rEnvProgram Tb LB Gl R₀ H d eSt).fanout
              ((projectFirst _ _).comp ((projectSecond _ _).comp (rFrProgram Tb LB Gl R₀ H d eSt))))).fanout
            ((projectFirst _ _).comp (frHPG (rFrProgram Tb LB Gl R₀ H d eSt))))).fanout
        (frSigPG (rFrProgram Tb LB Gl R₀ H d eSt)))))

theorem routeInMvProgram_run (x : RPt Tb Gl R₀ H d (St := St)) :
    (routeInMvProgram Tb LB Gl R₀ H d eSt mvProgram).run x =
      mvProgram.run (x.1.1, (x.1.2.1.2.2.2.2.1.2.1, (permLift ((liftInPP (elLRecs Tb LB Gl R₀ H d)).run (x.1.1, x.1.2.1.2.1))
        x.1.2.1.2.2.2.2.1.1, x.1.2.1.2.2.2.2.2))) := by
  simp [routeInMvProgram, rEnvProgram]

local notation "VT" => VisitIn RT (WEnvL Tb Gl R₀ H d × ℕ) St H
local notation "VTB" => vilBits (R := RT) (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) NB) eSt H

/-- **The letters of the input of a core at a reading**: the first `Omax + 1` letters of the denotation of the moved
word of the frame of the island input, untyped. -/
def routeInFrLP : Program VT (List (Σ a : Fin R₀.letters, Fin (readers a))) VTB (lettersBits readers) :=
  (routeLettersProgram Tb LB Gl R₀ H d eSt sitesP readers unL (Omax + 1)
    (tokP.comp (routeInMvProgram Tb LB Gl R₀ H d eSt mvProgram))).comp (dropTcProgram Tb LB Gl R₀ H d eSt)

end InFrame

section HeadIn

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} {Tb : EvenTables M hsize Λ val}
  {LB : LedgerOps Λ} {Gl : List ℕ} {R₀ : RecordDatum L} {H : Type} [Group H] [Fintype H] [DecidableEq H] {d : ℕ}
  {St : Type} {eSt : BitEncoding St} [Inhabited St]
  {sitesP : Program (WEnvL Tb Gl R₀ H d × (WFrame (LiftSt H RT.Perms) St × St))
    (List (Option (WFrame (LiftSt H RT.Perms) St)))
    (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (prodBitEncoding (wgFrBits (liftStBits RT H) eSt) eSt))
    (listBitEncoding (optionBitEncoding (wgFrBits (liftStBits RT H) eSt)))}
  {mvProgram : Program (WEnvL Tb Gl R₀ H d × (RT.Perms × (H × St))) St
    (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (prodBitEncoding (permsBits (R := RT)) (prodBitEncoding (liftBits H)
      eSt))) eSt}
  {readers : Fin R₀.letters → ℕ}
  {unL : (Σ a : Fin RT.letters, Fin (RT.readerCount a)) → Σ a : Fin R₀.letters, Fin (readers a)} {Kmax Omax : ℕ}
  {tokP : Program St (List (Tok RT)) eSt (termBits RT)}
  {Context : Type} {bits : BitEncoding Context}
  {islLP : Program ((Context × List (Fin d)) × ℕ) (WEnvL Tb Gl R₀ H d × (WFrame (LiftSt H RT.Perms) St × St))
    (prodBitEncoding (prodBitEncoding bits (listBitEncoding (finBitEncoding d))) NB)
    (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (prodBitEncoding (wgFrBits (liftStBits RT H) eSt) eSt))}
  {d₀ : ℕ} {code₀ : R₀.Perms ↪ Fin d₀} {locLP stripLP leafLP : Program ℕ Bool NB BB}
  {hr : ∀ a, RT.readerCount a ≤ d} {KT : ℕ} {r : ℕ} {hr0 : 0 < r}
  {T : LiftedLetters RT R₀.letters H} {act : H → RT.Perms → RT.Perms}
  {X : SymPlGH.Record.Direct.CompressedExpansion R₀.signature} {letterP : Program (ℕ × Bool) ℕ PB NB}
  {letter_run : ∀ x, letterP.run x = (X.letterOf x).val} {code : RT.Perms ↪ Fin d}

/-- **The label of the input letter of a core at the route is the code of its value, read off its island input**
(Lemma 14.36): at the root token `pc` of a subterm `J` of the expression, when the island input of the core at
the tuple has the frame `fr₀` at the token of `J`, and the word of `fr₀` moved by its label at the left lift of the
input word of `J` at the right lift of `fr₀` denotes, as far as the base reads it, the one letter `s`. -/
theorem routeKqInFr {x : Context} {c J : CExpr R₀.signature} {P₀ : DecoProgram} {b : TDBase Tb Gl}
    {y : List (Fin d)} {pc q v : ℕ} {eI : WEnvL Tb Gl R₀ H d} {fr₀ : WFrame (LiftSt H RT.Perms) St} {sv₀ : St}
    (hpc : pc < c.tokens.length) (hisl : islLP.run ((x, y), pc) = (eI, (fr₀, sv₀)))
    (he : (envLP Tb LB Gl T X letterP letter_run code act code₀).run (((c, P₀), y), b) = eI)
    (hJ : SubAt c 0 0 J q v) (htok : fr₀.2.1 = rootAt q J)
    (s : Σ a : Fin R₀.letters, Fin (readers a))
    (hsvd : ∃ s' : SelWord RT, denPrefix b.1.1.1 b.1.1.2.1 (tokP.run (mvProgram.run (eI, (fr₀.2.2.2.2.1.2.1,
        (permLift (inPC T X (eraseDecorated P₀) J) fr₀.2.2.2.2.1.1, fr₀.2.2.2.2.2))))) (List.range (Omax + 1)) =
      s'.take (Omax + 1) ∧ s'.map unL = [s])
    (hcount : shapeCount readers d (CoreShape.inLetter : CoreShape Kmax Omax) ≤ r) :
    ((routeKq Tb LB Gl R₀ H d eSt sitesP code₀ locLP stripLP leafLP hr KT readers unL Omax tokP bits islLP
        (routeInFrLP Tb LB Gl R₀ H d eSt sitesP mvProgram readers unL Omax tokP) code r hr0 0).run
        ((x, (pc, pc, (.inLetter : CoreShape Kmax Omax))), y) : ℕ) =
      valueCode readers d (CoreShape.inLetter : CoreShape Kmax Omax) (coreInValue s) := by
  have htoks : eI.1.1.1 = c.tokens := by rw [← he, envLP_run]
  have hpc' : pc < eI.1.1.1.length := by rw [htoks]; exact hpc
  have hb : eI.2.2 = b := by rw [← he, envLP_run]
  have hisl' : (routeIslInProgram Tb LB Gl R₀ H d eSt bits islLP).run ((x, y), pc) = ((eI, pc), (fr₀, sv₀)) := by
    rw [routeIslInProgram_run, hisl]
  have hinP : (liftInPP (elLRecs Tb LB Gl R₀ H d)).run (eI, fr₀.2.1) = inPC T X (eraseDecorated P₀) J := by
    rw [htok, ← he]
    exact inELP_root (laws := laws) c P₀ y b hJ
  obtain ⟨s', hs1, hs2⟩ := hsvd
  have hin : (routeInFrLP Tb LB Gl R₀ H d eSt sitesP mvProgram readers unL Omax tokP).run (((eI, pc), (fr₀, sv₀)),
      relTok ((upToRootProgram Tb LB Gl R₀ H d).run (eI, pc)) pc pc) = [s] := by
    rw [routeInFrLP, Program.comp_run, dropTcProgram_run,
      routeLettersProgram_run Tb LB Gl R₀ H d eSt sitesP readers unL (Omax + 1) _ _ hb s' (by
        rw [Program.comp_run, routeInMvProgram_run]
        dsimp only
        rw [hinP]
        exact hs1)]
    rw [List.map_take, hs2]
    simp
  exact coreKq_in_value (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) NB) eSt bits d
    (routeIslInProgram Tb LB Gl R₀ H d eSt bits islLP) (upToRootProgram Tb LB Gl R₀ H d) readers d Omax
    (routeYsAt Tb LB Gl R₀ H d eSt sitesP) (routeTnAt Tb LB Gl R₀ H d eSt sitesP code₀ locLP stripLP leafLP hr KT)
    (routeTwAt Tb LB Gl R₀ H d eSt sitesP) (routeInFrLP Tb LB Gl R₀ H d eSt sitesP mvProgram readers unL Omax tokP)
    (routeSvAt Tb LB Gl R₀ H d eSt sitesP readers unL Omax tokP) code r hr0 x pc pc y hisl' s hin hcount

end HeadIn

end SymPlGH.Evaluation.Odd.Record.EvenProg
