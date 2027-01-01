module

public import SymPlGH.Even.Direct.TD.TDLeafPrograms
public import SymPlGH.Evaluation.Odd.Record.Even.EvenIslandLiftedP
public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkSegs
public import SymPlGH.Evaluation.Odd.Record.Even.EvenTokTests

/-!
# The hook of the island cores of the walk at the lifts at the typed datum

Lemma 14.37 (the core of an island owner is read as one block by the probe evaluator, and at a probe the enlarged
row is used before the bounded closure), at the lifts of the letters (Lemma 14.24).

The walk at the lifts reaches an island core at the label and the twist `1` and reads it by its hook (`tdH11`). The
hook of the island cores at the typed datum (`routeIH`) is the island hook of the probe evaluator of the typed datum
(`islandH`, Lemma 14.37) on the typed node of the core at the right lift, over the typed word program, with the input
selected word typed at the left lift of the input word of the core and the output term of the core as the walk holds
it. The output of a core carries the words of its strips, which are words of arbitrary nodes of the program, so it is
read by reference, as the strip handles of the probe evaluator read their words; the input of a core is one letter.

Its program (`routeIslP`) is the program of the island hook of the probe evaluator (`islandHookP`) on the input built
from the environment of the walk at the lifts (`routeIslandInLP`): the tokens of the core read off the tokens of the
expression (`sliceELP`), typed at the right lift of the frame, with their records and the part of the tuple of the
variables of the core on the base of the environment, the input read by single-letter cuts up to `Kd` letters
(`tdDenLP`) and typed at the left lift of the input word, and the tokens of the output term of the walk passed on;
the blocks of the probe walk are tested on their tokens (`blkTokProgram`), at the cap of the probe fold for the output bound
of its block program (`prog_out_le`).

At the end of a core of the expression of the environment, on an input of at most `Kd` letters, at a core whose typed
node expands over the typed word program and has the probe form, the program computes the hook (`routeIslP_run`; the
hypothesis `hislP` of `tdEntryP_run_td` in `routeIslP_walk`), when the base is an environment of the hook for every
core and tuple, its program has the words of the typed word program, the label programs read the label classes and the
handle programs of the probe evaluator read their handles.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (PB NB BB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps Tok WEnvL wenvLBits WFrame wgFrBits LiftSt liftStBits
  colBits NoDupRef LIn linBits plBits pcolBits svColBits EnvBase tdEnv)

section Island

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
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  (Im : T.CouponImage mat) (code : RT.Perms ↪ Fin d)
  (Pt : ProbeTables M hsize Λ val) (Rd : ReadTables Pt Tb)
  (locHP : Program (LIn Tb Gl d) Pt.LEntry (linBits Tb LB Gl d) (plBits Pt LB))
  (leafHP : Program (LIn Tb Gl d) (Fin M.blocks → Pt.Entry) (linBits Tb LB Gl d) (pcolBits Pt LB))
  (stripVP : Program (LIn Tb Gl d) (Fin M.blocks → StripVal Pt) (linBits Tb LB Gl d) (svColBits Pt LB))
  (locLP stripLP : Program ℕ Bool NB BB)

local notation "AL" => liftSelTyped T readers hreaders un hun act P D hunlo hS hcons

end Island

end SymPlGH.Record.Direct
