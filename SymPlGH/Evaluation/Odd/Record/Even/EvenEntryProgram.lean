module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenEntryReadP
public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkFold

/-!
# The program of an even entry

Lemma 14.37: the entry of the
even record at an instance and a tuple of variables is computed by one program: the environment is read off the
instance (`entryEnvProgram`), the walk starts at the root token of the term with the empty word (`entryStartProgram`) and runs
four steps per token (`entryFuelProgram`, `entryWalkProgram`), and the column of its result is read at the root column
(`entryRootProgram`). Off the decoded tuples of the domain the program returns no entry (`evenEntryProgram`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CToken ctokenBits DecoNode decoNodeBits DecoProgram GroupWordNode Letter Word)
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}

section Entry

variable (T : EvenTables M hsize Λ val) (LB : LedgerOps Λ) (Gl : List ℕ) {d : ℕ} (code : R.Perms ↪ Fin d)
  (trProgram : Program (Letter × ℕ) ℕ (prodBitEncoding letterBits NB) NB)
  (leafP : Program (R.Perms × SelWord R) (Fin M.blocks → T.Entry) (prodBitEncoding permsBits swBits)
    (colBits T LB)) (LK : ℕ)
  (cupFbP : Program (Word × R.Perms × SelWord R × Fin M.blocks) T.Entry
      (prodBitEncoding (listBitEncoding letterBits) (prodBitEncoding permsBits (prodBitEncoding swBits
        (finBitEncoding M.blocks)))) (eBits T LB))
  (capFbP : Program (Word × R.Perms × SelWord R × SelWord R × Fin M.blocks) T.Entry
      (prodBitEncoding (listBitEncoding letterBits) (prodBitEncoding permsBits (prodBitEncoding swBits
        (prodBitEncoding swBits (finBitEncoding M.blocks))))) (eBits T LB))
  (clP : Program ℕ (Fin R.letters) NB (finBitEncoding R.letters))
  (trFbP : Program (Word × ℕ × R.Perms × SelWord R × Fin M.blocks) T.Entry
    (prodBitEncoding (listBitEncoding letterBits) (prodBitEncoding NB (prodBitEncoding permsBits (prodBitEncoding swBits
      (finBitEncoding M.blocks))))) (eBits T LB)) (FbW Ks K : ℕ)
  (slot0 : (a : Fin R.letters) → Fin (R.readerCount a))
  (loProgram : Program Letter (Fin R.letters) letterBits (finBitEncoding R.letters))

local notation "IIn" => EvenEntryInstance R × List (Fin d)
local notation "IB" => prodBitEncoding (evenEntryInstanceBits R) (listBitEncoding (finBitEncoding d))

/-- **The environment of the walk at an input.** -/
def entryEnvProgram : Program IIn (WEnv T Gl d) IB (wenvBits T LB Gl d) :=
  (envProgram T LB Gl code trProgram leafP LK cupFbP capFbP clP trFbP FbW Ks K).comp (readEnvProgram code slot0 loProgram)

/-- A frame from its fields. -/
def mkFrProgram {I : Type} {eI : BitEncoding I} (t p yv off : Program I ℕ eI NB) (h : Program I R.Perms eI permsBits)
    (σ : Program I (List (Tok R)) eI (termBits R)) : Program I (WFr R) eI (wfrBits R) :=
  t.fanout (p.fanout (yv.fanout (off.fanout (h.fanout σ))))

/-- The tokens of the term of an input. -/
def iToks : Program IIn (List CToken) IB (listBitEncoding ctokenBits) := tokensP.comp (iC (R := R) (d := d))

/-- **The initial state of the walk**: the visit of the root token of the term with the empty word, no results. -/
def entryStartProgram : Program IIn (WSt (R := R) T) IB (wstBits (R := R) T LB) :=
  (singleProgram (mkFrProgram (constant _ NB 0) (subP ((lengthFramedList _).comp (iToks (R := R) (d := d))) (constant _ NB 1))
    (constant _ NB 0) (constant _ NB 0) (constant _ permsBits 1) (constant _ (termBits R) [litTok []]))).fanout
    (constant _ (listBitEncoding (wrsBits (R := R) T LB)) [])

/-- **The fuel of the walk**: four units per token of the term. -/
def entryFuelProgram : Program IIn (List Unit) IB (listBitEncoding unitBitEncoding) :=
  (mapFramedList (constant ctokenBits unitBitEncoding ())).comp
    (appP (appP (iToks (R := R) (d := d)) iToks) (appP iToks iToks))

variable (hr : ∀ a, R.readerCount a ≤ d)
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R) (carries : Fin R.signature.coupons → Bool)
  (leaf : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v), Expr.Labels R.Perms R.readerCount e →
    R.Perms → SelWord R → Fin M.blocks → T.Entry)
  (X : SymPlGH.Record.Direct.CompressedExpansion R.signature) (mI mO : ℕ) (KFE : List (ℕ × Word × Word)) (KT : ℕ)
  (trLabel : ℕ) (isStripP : Program ℕ Bool NB BB)
  (trBlkP stripP : Program (LIn T Gl d) (WRs (R := R) T) (linBits T LB Gl d) (wrsBits (R := R) T LB))
  (islandColP : Program (WEnv T Gl d × (WFr R × List (Tok R))) (Fin M.blocks → T.Entry)
    (prodBitEncoding (wenvBits T LB Gl d) (prodBitEncoding (wfrBits R) (termBits R))) (colBits T LB))
  (islandTokProgram : Program (List CToken) Bool (listBitEncoding ctokenBits) BB) (Cw ew : ℕ)

/-- **The environment of an input** is the environment of the data read off the instance. -/
theorem entryEnvProgram_run (lo : Letter → Fin R.letters) (hlo : ∀ a, loProgram.run a = lo a) (I : EvenEntryInstance R)
    (y : List (Fin d)) :
    (entryEnvProgram T LB Gl code trProgram leafP LK cupFbP capFbP clP trFbP FbW Ks K slot0 loProgram).run (I, y) =
      (envProgram T LB Gl code trProgram leafP LK cupFbP capFbP clP trFbP FbW Ks K).run (((I.expr, I.prog), y), (I.vals code y,
        (I.prog.map fun n => (n, nodeSlots' lo slot0 (y, (I.starts.map Prod.fst, I.starts.map Prod.snd)) n),
          ((otabProgram (R := R)).run (I.turns, I.vals code y), (otabProgram (R := R)).run (I.inputs, I.vals code y))))) := by
  simp only [entryEnvProgram, Program.comp_run]
  rw [readEnvProgram_run code lo slot0 loProgram hlo]

/-- **The environment of an input has the base of the walk** at the reading of the instance. -/
theorem entryEnv_base (lo : Letter → Fin R.letters) (hlo : ∀ a, loProgram.run a = lo a) (hKs : 1 ≤ Ks)
    (I : EvenEntryInstance R) (y : List (Fin d)) :
    EnvBase T Gl code y I.expr I.prog (I.reading code y lo slot0) (SymPlGH.Record.Direct.CompileProg.lensOf I.prog)
      (I.vals code y) Ks
      ((entryEnvProgram T LB Gl code trProgram leafP LK cupFbP capFbP clP trFbP FbW Ks K slot0 loProgram).run (I, y)) := by
  rw [entryEnvProgram_run T LB Gl code trProgram leafP LK cupFbP capFbP clP trFbP FbW Ks K slot0 loProgram lo hlo]
  refine envProgram_base T LB Gl code trProgram leafP LK cupFbP capFbP clP trFbP FbW Ks K I.expr I.prog y (I.vals code y) _ _ _
    (I.reading code y lo slot0) (fun k => reading_decoVal code lo slot0 I y k)
    (by rw [List.map_map]; exact List.map_id' _ |>.trans rfl) ?_ hKs
  intro x hx
  obtain ⟨n, -, rfl⟩ := List.mem_map.mp hx
  exact (letterSlots_reading code lo slot0 I y n).symm

/-- The start program of an even entry computes its starting environment. -/
theorem entryStartProgram_run (I : EvenEntryInstance R) (y : List (Fin d)) :
    (entryStartProgram (R := R) T LB).run (I, y) =
      ([(0, rootAt 0 I.expr, 0, 0, 1, (DecoSel.lit [] : DecoSel R R.Perms).tokens)], []) := by
  simp [entryStartProgram, mkFrProgram, iToks, rootAt, litTok, DecoSel.tokens]
  rfl

/-- The fuel program of an even entry returns a list of four times the number of tokens of its
    expression. -/
theorem entryFuelProgram_run (I : EvenEntryInstance R) (y : List (Fin d)) :
    ((entryFuelProgram (R := R) (d := d)).run (I, y)).length = 4 * I.expr.tokens.length := by
  simp [entryFuelProgram, iToks]
  rw [show (iC (R := R) (d := d)).run (I, y) = I.expr from rfl]
  omega

/-- The block program of the walk. -/
abbrev wLeafRP :=
  leafRP (laws := laws) T LB Gl code hr couponOut carries leaf X mI mO cupFbP capFbP leafP LK KFE KT K
    trLabel isStripP trBlkP stripP

/-- The block program of the output-only walk. -/
abbrev wLeafOP :=
  leafOP (laws := laws) T LB Gl code hr couponOut carries leaf X mI mO cupFbP capFbP leafP LK KFE KT K
    trLabel isStripP trBlkP stripP

/-- **The walk at an input**, as the walk fold over the fuel from the initial state. -/
def entryWalkProgram : Program IIn (WEnv T Gl d × WSt (R := R) T) IB (prodBitEncoding (wenvBits T LB Gl d)
    (wstBits (R := R) T LB)) :=
  (walkFoldP T LB (wenvBits T LB Gl d) (wTagP T LB Gl d) (wStartProgram T LB Gl d) (wNVP T LB Gl d) (wILP T LB Gl d)
      (wTopProgram T LB Gl d) (wIslProgram T LB Gl d islandTokProgram) (wOccProgram T LB Gl d carries)
      (wLeafRP (laws := laws) T LB Gl code leafP LK cupFbP capFbP K hr couponOut carries leaf X mI mO KFE KT
        trLabel isStripP trBlkP stripP)
      (wLeafOP (laws := laws) T LB Gl code leafP LK cupFbP capFbP K hr couponOut carries leaf X mI mO KFE KT
        trLabel isStripP trBlkP stripP)
      islandColP (wTkProgram T LB Gl d) (wDrProgram T LB Gl d) ((default : WEnv T Gl d), ([], [])) Cw ew).comp
    (((entryEnvProgram T LB Gl code trProgram leafP LK cupFbP capFbP clP trFbP FbW Ks K slot0 loProgram).fanout
      (entryStartProgram T LB)).fanout entryFuelProgram)

/-- **The entry at the root column** from the state of the walk: the column of the first result at `c₀`, read at
the root of the record. -/
def entryRootProgram (c₀ : Fin M.blocks) : Program (WEnv T Gl d × WSt (R := R) T) (Option Λ)
    (prodBitEncoding (wenvBits T LB Gl d) (wstBits (R := R) T LB)) (optionBitEncoding LB.bits) :=
  let col : Program (WEnv T Gl d × WSt (R := R) T) (Fin M.blocks → T.Entry)
      (prodBitEncoding (wenvBits T LB Gl d) (wstBits (R := R) T LB)) (colBits T LB) :=
    (projectFirst _ _).comp (getDP (constant _ NB 0) ((projectSecond _ _).comp (projectSecond _ _))
      (noneCol T, [], 0))
  optCaseE ((rootEP T LB c₀).comp ((colGetProgram T LB).comp ((constant _ (finBitEncoding M.blocks) c₀).fanout col)))
    (projectFirst _ _) (constant _ (optionBitEncoding LB.bits) none)

/-- The root program of an even entry computes the root entry at `c₀`. -/
theorem entryRootProgram_run (c₀ : Fin M.blocks) (env : WEnv T Gl d) (K : List (WFr R)) (r : WRs (R := R) T)
    (Rs : List (WRs (R := R) T)) :
    (entryRootProgram T LB Gl c₀).run (env, (K, r :: Rs)) = (T.rootE c₀ (r.1 c₀)).bind id := by
  unfold entryRootProgram
  rw [optCaseE_run]
  simp only [Program.comp_run, Program.fanout_run, constant_run, rootEP_run, colGetProgram_run, projectFirst_run,
    projectSecond_run, getDP_run]
  simp only [List.getD_cons_zero]
  cases T.rootE c₀ (r.1 c₀) <;> rfl

/-- **The program of an even entry**: off the decoded tuples of the domain it returns no entry; on them the root
entry of the walk of the term at the root column. -/
def evenEntryProgram (c₀ : Fin M.blocks) : Program IIn (Option Λ) IB (optionBitEncoding LB.bits) :=
  ifProgram (andBP (decodesProgram code) (zstarProgram code))
    ((entryRootProgram T LB Gl c₀).comp (entryWalkProgram T LB Gl code trProgram leafP LK cupFbP capFbP clP trFbP FbW Ks K slot0 loProgram
      hr couponOut carries leaf X mI mO KFE KT trLabel isStripP trBlkP stripP islandColP islandTokProgram Cw ew))
    (constant _ _ none)

/-- The even entry program returns the entry of the instance when it decodes the tuple. -/
theorem evenEntryProgram_run_of (c₀ : Fin M.blocks) (I : EvenEntryInstance R) (y : List (Fin d))
    (h : I.Decodes code y ∧ I.Zstar code y) :
    (evenEntryProgram T LB Gl code trProgram leafP LK cupFbP capFbP clP trFbP FbW Ks K slot0 loProgram hr couponOut carries leaf
      X mI mO KFE KT trLabel isStripP trBlkP stripP islandColP islandTokProgram Cw ew c₀).run (I, y) =
      (entryRootProgram T LB Gl c₀).run ((entryWalkProgram T LB Gl code trProgram leafP LK cupFbP capFbP clP trFbP FbW Ks K slot0 loProgram
        hr couponOut carries leaf X mI mO KFE KT trLabel isStripP trBlkP stripP islandColP islandTokProgram Cw ew).run
          (I, y)) := by
  have hb : ((decodesProgram code).run (I, y) && (zstarProgram code).run (I, y)) = true := by
    rw [(decodesProgram_iff code I y).mpr h.1, (zstarProgram_iff code I y).mpr h.2]
    rfl
  simp only [evenEntryProgram, ifProgram_run, andBP_run, hb, ↓reduceIte, Program.comp_run]

end Entry

end SymPlGH.Evaluation.Odd.Record.EvenProg
