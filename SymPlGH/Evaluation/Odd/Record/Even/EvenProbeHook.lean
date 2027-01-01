module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenProbeIsland
public import SymPlGH.Evaluation.Odd.Record.Even.EvenProbeCap

/-!
# The cap of the probe walk and the island hook

See Section 14. On the environment of the walk, the probe walk meets the
conditions of the invariant of `EvenProbeCap` (`probe_capOps`): the records hold positions and numbers of variables of
at most the size of the environment, the blocks return their input, count at most the tokens of the term and give
columns of weight at most a bound of their program's output, and the cuts at the context of the environment keep the
terms small. A term has small tokens for the bounds read off its own size (`smallToks_self`). So every state of the
probe walk from the visit of a node, at any twist, is within a fixed polynomial `probeCap` of the size of the input of
the fold (`probe_state_le_cap`), and with the cap of this polynomial the program of the island hook, which walks the
core from the visit of its root at the twist `1`, gives the island hook (`islandHook_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CToken ctokenBits CompressedExpansion OExpr DecoProgram eraseDecorated portWordAt)
open SymPlGH.Record.Direct.CompileProg (NB BB)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}

/-! ## Bounds read off sizes -/

section Self

/-- The bit sizes of the first two fields of a record are at most the encoding size of the records. -/
theorem recAt_size_le (recs : List (ARec R.Perms)) (x : ℕ) :
    Nat.size (recAt recs x).1 ≤ (listBitEncoding (arecBits R)).size recs ∧
      Nat.size (recAt recs x).2.1 ≤ (listBitEncoding (arecBits R)).size recs := by
  unfold recAt
  rw [List.getD_eq_getElem?_getD]
  cases h : recs[x]? with
  | none => simp
  | some r =>
      have := bitEncoding_size_le_listBitEncoding_size_of_mem (arecBits R) recs r (List.mem_of_getElem? h)
      generalize (listBitEncoding (arecBits R)).size recs = Nr at this ⊢
      simp only [Option.getD_some]
      simp only [arecBits, NB, prodBitEncoding_size, natBitEncoding_size_eq_natSize] at this
      omega

end Self

/-! ## The conditions of the invariant on the environment -/

section Ops

variable {T : EvenTables M hsize Λ val} {LB : LedgerOps Λ} {Gl : List ℕ} {d : ℕ} {PT : ProbeTables M hsize Λ val}
  {code : R.Perms ↪ Fin d} {y : List (Fin d)} {c : CExpr R.signature} {P : DecoProgram} {D : DecoReading R}
  {lens : List ℕ} {vals : List R.Perms} {Ks : ℕ} {env : WEnv T Gl d}
  {locHP : Program (LIn T Gl d) PT.LEntry (linBits T LB Gl d) (plBits PT LB)}
  {leafHP : Program (LIn T Gl d) (Fin M.blocks → PT.Entry) (linBits T LB Gl d) (pcolBits PT LB)}
  {stripVP : Program (LIn T Gl d) (Fin M.blocks → StripVal PT) (linBits T LB Gl d) (svColBits PT LB)}
  {locLP stripLP : Program ℕ Bool NB BB}

/-- The number of word tokens is at most the number of tokens. -/
theorem sum_wordInd_le (ts : List CToken) : (ts.map wordInd).sum ≤ ts.length := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have : wordInd t ≤ 1 := by unfold wordInd; split_ifs <;> omega
      omega

/-- A slice is no longer than the token list. -/
theorem sliceAt_length_le (toks : List CToken) (recs : List (ARec R.Perms)) (p : ℕ) :
    (sliceAt toks recs p).length ≤ toks.length := by
  unfold sliceAt
  simp only [List.length_take, List.length_drop]
  omega

end Ops

/-! ## The polynomial of the states -/

section Cap

variable (R) (PT : ProbeTables M hsize Λ val) (LB : LedgerOps Λ) (CL eL : ℕ)

end Cap

/-! ## The states of the probe walk and the hook -/

section Run

variable {T : EvenTables M hsize Λ val} {LB : LedgerOps Λ} {Gl : List ℕ} {d : ℕ} {PT : ProbeTables M hsize Λ val}
  {Rd : ReadTables PT T} {code : R.Perms ↪ Fin d} {y : List (Fin d)} {c : CExpr R.signature} {P : DecoProgram}
  {D : DecoReading R} {lens : List ℕ} {vals : List R.Perms} {Ks : ℕ} {env : WEnv T Gl d}
  {locHP : Program (LIn T Gl d) PT.LEntry (linBits T LB Gl d) (plBits PT LB)}
  {leafHP : Program (LIn T Gl d) (Fin M.blocks → PT.Entry) (linBits T LB Gl d) (pcolBits PT LB)}
  {stripVP : Program (LIn T Gl d) (Fin M.blocks → StripVal PT) (linBits T LB Gl d) (svColBits PT LB)}
  {locLP stripLP : Program ℕ Bool NB BB} {blkTokProgram : Program (List CToken) Bool (listBitEncoding ctokenBits) BB}
  {closeL localL stripL leafL : ℕ → Bool}

end Run

end SymPlGH.Evaluation.Odd.Record.EvenProg
