module

public import SymPlGH.Evaluation.Odd.Record.Core.CoreLabelPrograms
public import SymPlGH.Evaluation.Odd.Record.Even.EvenProbeVisitsPL
public import SymPlGH.Evaluation.Odd.Record.Even.EvenProbeLeafP
public import SymPlGH.Evaluation.Odd.Record.Even.EvenProbeLeafKey
public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkEnvL

/-!
# The data of the readings at the visit frames, on the environment of the walk at the lifts

Lemma 14.37 (the tables of the local maps and of the leaves read the turn tuples of the oracle, the
first `KT + 1` slots at every word node), Lemma 14.36 (the readings at the bounded legs), Lemma 14.37, read
at the lifts: the nodes are untyped, the oracle values and the selected words typed.

At an island input on the environment of the walk at the lifts and the root token of a node, the programs of the data
of the readings (the parameters of the programs of the labels) read:

* the codes of the node: the variables of the environment from the variable offset of the visit frame
  (`routeYsProgram`, `routeYsProgram_root`: `yseg`);
* the turn tuple of the node: the first `KT + 1` slots of the oracle value at the offset of the visit frame moved past
  the word nodes before it, at every word node of the node, from the base of the environment (`routeTnProgram`,
  `routeTnProgram_run`: `oracleTurnsK` where the base reads the oracle);
* the letters of a selected word: the first letters of its typed denotation read from the base, untyped
  (`routeLettersProgram`, `routeLettersProgram_run`).

The turn tuples of the route are `oracleTurnsK` at the oracle of a tuple; where the oracle fits a node with at most
`KT` turn slots at every word node they have one label per turn slot (`length_oracleTurnsK_fit`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CToken ctokenBits DecoProgram eraseDecorated)
open SymPlGH.Record.Direct.CompileProg (NB BB PB)

/-! ## The turn tuples of the route -/

section Turns

variable {L : ExactFieldPresentation} {RT R₀ : RecordDatum L} {d : ℕ} (hr : ∀ a, RT.readerCount a ≤ d)
  (A : SelAlg RT) (O : ℕ → A.Sel) (KT : ℕ)

end Turns

/-! ## The programs at the visit frames -/

section Programs

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (LB : LedgerOps Λ) (Gl : List ℕ) (R₀ : RecordDatum L) (H : Type) [Fintype H] [DecidableEq H] (d : ℕ) {St : Type}
  (eSt : BitEncoding St)
  (sitesP : Program (WEnvL Tb Gl R₀ H d × (WFrame (LiftSt H RT.Perms) St × St))
    (List (Option (WFrame (LiftSt H RT.Perms) St)))
    (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (prodBitEncoding (wgFrBits (liftStBits RT H) eSt) eSt))
    (listBitEncoding (optionBitEncoding (wgFrBits (liftStBits RT H) eSt))))

/-- The point of a reading: an island input on the environment of the walk at the lifts and a token. -/
abbrev RPt := VisitIn RT (WEnvL Tb Gl R₀ H d) St H

/-- The bits of a point of a reading. -/
abbrev rptBits : BitEncoding (RPt Tb Gl R₀ H d (St := St)) := vilBits (R := RT) (wenvLBits Tb LB Gl R₀ H d) eSt H

/-- The environment of a point. -/
def rEnvProgram : Program (RPt Tb Gl R₀ H d (St := St)) (WEnvL Tb Gl R₀ H d) (rptBits Tb LB Gl R₀ H d eSt)
    (wenvLBits Tb LB Gl R₀ H d) :=
  (projectFirst _ _).comp (projectFirst _ _)

/-- The token of a point. -/
def rTokProgram : Program (RPt Tb Gl R₀ H d (St := St)) ℕ (rptBits Tb LB Gl R₀ H d eSt) NB := projectSecond _ _

/-- **The codes of the node at a point**: the variables of the environment from the variable offset of the visit
frame, as many as the variables of the node. -/
def routeYsProgram : Program (RPt Tb Gl R₀ H d (St := St)) (List (Fin d)) (rptBits Tb LB Gl R₀ H d eSt)
    (listBitEncoding (finBitEncoding d)) :=
  (ysELP Tb LB Gl R₀ H d).comp ((rEnvProgram Tb LB Gl R₀ H d eSt).fanout ((rTokProgram Tb LB Gl R₀ H d eSt).fanout
    (probeYvPG (wenvLBits Tb LB Gl R₀ H d) (liftStBits RT H) eSt sitesP)))

/-- Running the `y` program returns the readings after the probe offset. -/
theorem routeYsProgram_run (x : RPt Tb Gl R₀ H d (St := St)) :
    (routeYsProgram Tb LB Gl R₀ H d eSt sitesP).run x =
      (x.1.1.1.2.drop ((probeYvPG (wenvLBits Tb LB Gl R₀ H d) (liftStBits RT H) eSt sitesP).run x)).take
        (recAt x.1.1.1.1.2 x.2).2.1 := by
  simp [routeYsProgram, rEnvProgram, rTokProgram, ysELP_run]

/-- **The codes of the node at the root token of a subterm** are the segment of the tuple at the variable offset of the
frame. -/
theorem routeYsProgram_root [Group H] {T : LiftedLetters RT R₀.letters H} {act : H → RT.Perms → RT.Perms}
    {X : SymPlGH.Record.Direct.CompressedExpansion R₀.signature} {letterP : Program (ℕ × Bool) ℕ PB NB}
    {letter_run : ∀ x, letterP.run x = (X.letterOf x).val} {code : RT.Perms ↪ Fin d} {d₀ : ℕ}
    {code₀ : R₀.Perms ↪ Fin d₀} {c : CExpr R₀.signature} {P₀ : DecoProgram} {y : List (Fin d)}
    {b : TDBase Tb Gl} (x : RPt Tb Gl R₀ H d (St := St))
    (he : (envLP Tb LB Gl T X letterP letter_run code act code₀).run (((c, P₀), y), b) = x.1.1)
    {u : CExpr R₀.signature} {q v : ℕ} (hu : SubAt c 0 0 u q v) (ht : x.2 = rootAt q u) :
    (routeYsProgram Tb LB Gl R₀ H d eSt sitesP).run x =
      yseg y ((probeYvPG (wenvLBits Tb LB Gl R₀ H d) (liftStBits RT H) eSt sitesP).run x) u := by
  rw [routeYsProgram_run, ← he, envLP_run, ht]
  dsimp only
  rw [recAt_root code₀ (eraseDecorated P₀) [] c hu]
  rfl

/-- **The input of a block of the typed walk carrying the base of the environment and the offset of the frame**: the
tuple and the base of the environment, no tokens, and the offset of the visit frame. -/
def routeLinProgram : Program (RPt Tb Gl R₀ H d (St := St)) (LIn Tb Gl d) (rptBits Tb LB Gl R₀ H d eSt)
    (linBits Tb LB Gl d) :=
  let e := rEnvProgram Tb LB Gl R₀ H d eSt
  ((((constant _ (listBitEncoding ctokenBits) []).fanout (constant _ (listBitEncoding (arecBits RT)) [])).fanout
      ((projectSecond _ _).comp ((projectFirst _ _).comp e))).fanout
    ((projectSecond _ _).comp ((projectSecond _ _).comp e))).fanout
    ((constant _ NB 0).fanout ((constant _ NB 0).fanout ((constant _ NB 0).fanout
      ((probeOffPG (wenvLBits Tb LB Gl R₀ H d) (liftStBits RT H) eSt sitesP).fanout
        ((constant _ permsBits 1).fanout (constant _ (termBits RT) []))))))

/-- Running the linear program returns the initial linear data with the probe offset. -/
theorem routeLinProgram_run (x : RPt Tb Gl R₀ H d (St := St)) :
    (routeLinProgram Tb LB Gl R₀ H d eSt sitesP).run x =
      (((([], []), x.1.1.1.2), x.1.1.2.2),
        (0, 0, 0, (probeOffPG (wenvLBits Tb LB Gl R₀ H d) (liftStBits RT H) eSt sitesP).run x, 1, [])) := by
  simp [routeLinProgram, rEnvProgram]

/-- The number of the word nodes of the node at a point, from its tokens. -/
def routeNWordProgram : Program (RPt Tb Gl R₀ H d (St := St)) ℕ (rptBits Tb LB Gl R₀ H d eSt) NB :=
  naturalListSum.comp ((mapFramedList wordIndProgram).comp ((sliceELP Tb LB Gl R₀ H d).comp
    ((rEnvProgram Tb LB Gl R₀ H d eSt).fanout (rTokProgram Tb LB Gl R₀ H d eSt))))

variable (hr : ∀ a, RT.readerCount a ≤ d) (KT : ℕ)

/-- **The turn tuple of the node at a point**: the first `KT + 1` slots of the oracle value at the offset of the visit
frame moved past the word nodes before it, at every word node of the node. -/
def routeTnProgram : Program (RPt Tb Gl R₀ H d (St := St)) (List (Fin d)) (rptBits Tb LB Gl R₀ H d eSt)
    (listBitEncoding (finBitEncoding d)) :=
  (flattenFramedList (finBitEncoding d)).comp ((mapFramedList (turnAtProgram Tb LB Gl hr KT)).comp
    ((attachRetainedToFramedList NB (linBits Tb LB Gl d)).comp
      (((framedPrefixRange ctokenBits).comp ((routeNWordProgram Tb LB Gl R₀ H d eSt).fanout
        ((sliceELP Tb LB Gl R₀ H d).comp ((rEnvProgram Tb LB Gl R₀ H d eSt).fanout (rTokProgram Tb LB Gl R₀ H d eSt))))).fanout
        (routeLinProgram Tb LB Gl R₀ H d eSt sitesP))))

/-- **The turn tuple of the node at the root token of a subterm** is the turn tuple of the oracle at the offset of the
frame, where the base reads the first `KT + 1` letters of the oracle value at every offset. -/
theorem routeTnProgram_run [Group H] {T : LiftedLetters RT R₀.letters H} {act : H → RT.Perms → RT.Perms}
    {X : SymPlGH.Record.Direct.CompressedExpansion R₀.signature} {letterP : Program (ℕ × Bool) ℕ PB NB}
    {letter_run : ∀ x, letterP.run x = (X.letterOf x).val} {code : RT.Perms ↪ Fin d} {d₀ : ℕ}
    {code₀ : R₀.Perms ↪ Fin d₀} {c : CExpr R₀.signature} {P₀ : DecoProgram} {y : List (Fin d)}
    {b : TDBase Tb Gl} (x : RPt Tb Gl R₀ H d (St := St))
    (he : (envLP Tb LB Gl T X letterP letter_run code act code₀).run (((c, P₀), y), b) = x.1.1)
    {u : CExpr R₀.signature} {q v : ℕ} (hu : SubAt c 0 0 u q v) (ht : x.2 = rootAt q u) (A : SelAlg RT)
    (O : ℕ → A.Sel)
    (hden : ∀ o, denPrefix b.1.1.1 b.1.1.2.1 (otAt b.2.2.1 o) (List.range (KT + 1)) = (A.den (O o)).take (KT + 1)) :
    (routeTnProgram Tb LB Gl R₀ H d eSt sitesP hr KT).run x =
      oracleTurnsK hr A O KT u ((probeOffPG (wenvLBits Tb LB Gl R₀ H d) (liftStBits RT H) eSt sitesP).run x) := by
  have hsl : (sliceELP Tb LB Gl R₀ H d).run (x.1.1, x.2) = u.tokens := by
    rw [sliceELP_run, ← he, envLP_run, ht]
    exact sliceAt_root code₀ (eraseDecorated P₀) [] c hu
  have hw : wordIndProgram.run = wordInd := funext wordIndProgram_run
  have hnw : min (u.tokens.map wordInd).sum u.tokens.length = nWord u := by
    rw [Nat.min_eq_left (sum_wordInd_le _), nWord_tokens]
  have hb : x.1.1.2.2 = b := by rw [← he, envLP_run]
  rw [oracleTurnsK_eq_flatMap]
  simp only [routeTnProgram, routeNWordProgram, Program.comp_run, Program.fanout_run, flattenFramedList_run, mapFramedList_run,
    attachRetainedToFramedList_run, framedPrefixRange_run, naturalListSum_run, rEnvProgram, rTokProgram, projectFirst_run,
    projectSecond_run, hsl, hw, hnw, routeLinProgram_run, List.flatMap_def, List.map_map, Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro i _
  rw [turnAtProgram_run]
  dsimp only
  rw [hb, hden]
  simp only [selTurns, List.map_take]

variable {n : ℕ} (readers : Fin n → ℕ)
  (unL : (Σ a : Fin RT.letters, Fin (RT.readerCount a)) → Σ a : Fin n, Fin (readers a)) (k : ℕ)
  (tsP : Program (RPt Tb Gl R₀ H d (St := St)) (List (Tok RT)) (rptBits Tb LB Gl R₀ H d eSt) (termBits RT))

/-- **The letters of a selected word at a point**: the first `k` letters of the typed denotation of its tokens `tsP`
read from the base of the environment, untyped by `unL`. -/
def routeLettersProgram : Program (RPt Tb Gl R₀ H d (St := St)) (List (Σ a : Fin n, Fin (readers a)))
    (rptBits Tb LB Gl R₀ H d eSt) (lettersBits readers) :=
  (mapFramedList (ofFiniteDomain slotBits (finiteTypeBitEncoding (Σ a : Fin n, Fin (readers a))) unL)).comp
    (denPrefixProgram.comp (((((lC Tb LB Gl d).comp (routeLinProgram Tb LB Gl R₀ H d eSt sitesP)).fanout
      ((lSl Tb LB Gl d).comp (routeLinProgram Tb LB Gl R₀ H d eSt sitesP))).fanout tsP).fanout
        (constant _ (listBitEncoding NB) (List.range k))))

/-- **The letters of a selected word at a point** are the untyped first `k` letters of its denotation, where the base
reads the first `k` letters of the denotation of the tokens. -/
theorem routeLettersProgram_run (x : RPt Tb Gl R₀ H d (St := St)) {b : TDBase Tb Gl} (hb : x.1.1.2.2 = b) (s : SelWord RT)
    (hden : denPrefix b.1.1.1 b.1.1.2.1 (tsP.run x) (List.range k) = s.take k) :
    (routeLettersProgram Tb LB Gl R₀ H d eSt sitesP readers unL k tsP).run x = (s.take k).map unL := by
  simp only [routeLettersProgram, Program.comp_run, Program.fanout_run, mapFramedList_run, denPrefixProgram_run, lC_run,
    lSl_run, routeLinProgram_run, constant_run, hb]
  rw [hden]
  rfl

end Programs

end SymPlGH.Evaluation.Odd.Record.EvenProg
