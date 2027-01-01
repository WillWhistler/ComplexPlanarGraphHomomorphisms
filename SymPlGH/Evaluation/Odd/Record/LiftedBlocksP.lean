module

public import SymPlGH.Evaluation.Odd.Record.LiftedIdRows
public import SymPlGH.Evaluation.Odd.Record.Even.EvenOccLifted
public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkSpecL
public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkStepProgram
public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkStepProgramL

/-!
# The leaf functions of the walk at the lifts as programs

Sections 12 and 14, at the lifts of the letters. The walk at the lifts reads a block by its
leaf function: the column of the evaluator at the lifts, the output selected word and the number of word nodes
(`resFL`), and a leaf of the output-only walk by its output (`resOL`). At a block the evaluator at the lifts is the
handle of the block (`evalOL_of_blockL`), and the number of word nodes is read off the tag of its root token
(`nWord_of_blockL`). The program of the leaf function (`leafRPL`) reads the column of an occurrence from a program of
the occurrences and the column of any other block as the composite step of a program of the identity column with a
program of the handle at the label and the twist `1` (`blkColProgram`, by `blockHL`); its output is read by a program of the
outputs. Where these programs compute the handles and the outputs at the frames of the walk, the programs of the leaf
functions and the program of the island cores satisfy the conditions of the walk at the lifts on its blocks
(`walkLeavesL_of_programs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr)
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}

/-! ## The blocks -/

section Blocks

variable {n : ℕ} {S : CouponSignature n} (carries : Fin S.coupons → Bool) (isIslandC : CExpr S → Bool)

/-- **The number of word nodes of a block is read off the tag of its root token**: one at a table entry, an identity, a
cup and a cap, none at the other blocks. -/
theorem nWord_of_blockL {s : CExpr S} (hb : BlockL carries isIslandC s) :
    nWord s = if 2 ≤ rootTag s ∧ rootTag s ≤ 5 then 1 else 0 := by
  cases s with
  | comp f g =>
      obtain ⟨k, ls, rfl, rfl, -⟩ := eq_of_occReadNode hb.2
      rfl
  | tensor f g => exact hb.elim
  | select ls => cases ls <;> rfl
  | _ => rfl

/-- The number of word nodes of a leaf of the output-only walk is read off the tag of its root token. -/
theorem nWord_of_isLeafC {s : CExpr S} (hs : IsLeafC s) :
    nWord s = if 2 ≤ rootTag s ∧ rootTag s ≤ 5 then 1 else 0 := by
  cases s with
  | comp f g => exact hs.elim
  | tensor f g => exact hs.elim
  | select ls => cases ls <;> rfl
  | _ => rfl

variable {H : Type} [Group H] {readers : Fin n → ℕ} {d : ℕ} (code : R.Perms ↪ Fin d) (act : H → R.Perms → R.Perms)
  (inProgram outP : CExpr S → H) (ws : SymPlGH.Record.Direct.WordProgram)
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}
  (AL : LiftSelAlg n readers R.Perms H mv) (HoutL : CExpr S → List (Fin d) → ℕ → H → AL.Sel → AL.Sel)
  (T : EvenTables M hsize Λ val)
  (HL : CExpr S → List (Fin d) → ℕ → H → R.Perms → H → AL.Sel → Fin M.blocks → T.Entry)

/-- **At a block the evaluator at the lifts is the handle of the block.** -/
theorem evalOL_of_blockL {s : CExpr S} (hb : BlockL carries isIslandC s) (y : List (Fin d)) (off : ℕ) (ρ : H)
    (h : R.Perms) (t : H) (σ : AL.Sel) (col : Fin M.blocks) :
    evalOL code act inProgram outP ws AL HoutL T HL carries isIslandC s y off ρ h t σ col = HL s y off ρ h t σ col := by
  cases s with
  | comp f g =>
      obtain ⟨hi, ho⟩ := hb
      simp only [evalOL, hi, ho, Bool.false_or, ↓reduceIte]
  | tensor f g => exact hb.elim
  | _ => rfl

end Blocks

/-! ## The programs -/

section Programs

variable {G St : Type} (eG : BitEncoding G) (eSt : BitEncoding St) (T : EvenTables M hsize Λ val) (LB : LedgerOps Λ)
  {E : Type} (eE : BitEncoding E) (tagP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB)
  (occBP idBP h11BP : Program (E × WFrame G St) (Fin M.blocks → T.Entry) (prodBitEncoding eE (wgFrBits eG eSt))
    (colBits T LB))
  (outBP : Program (E × WFrame G St) St (prodBitEncoding eE (wgFrBits eG eSt)) eSt)

/-- The tag of the root token of the block at the position of the frame. -/
def blkTagProgram : Program (E × WFrame G St) ℕ (prodBitEncoding eE (wgFrBits eG eSt)) NB :=
  tagP.comp ((projectFirst _ _).fanout ((projectFirst NB _).comp ((projectSecond NB _).comp
    (projectSecond eE (wgFrBits eG eSt)))))

/-- The block tag program reads the tag of the position. -/
@[simp] theorem blkTagProgram_run (env : E) (t p yv off : ℕ) (g : G) (σ : St) :
    (blkTagProgram eG eSt eE tagP).run (env, (t, p, yv, off, g, σ)) = tagP.run (env, p) := by
  simp [blkTagProgram]

/-- **The column of a block at the lifts as a program**: at an occurrence the column of the program of the
occurrences; at any other block the composite step of the identity column with the column at the label and the twist
`1`. -/
def blkColProgram : Program (E × WFrame G St) (Fin M.blocks → T.Entry) (prodBitEncoding eE (wgFrBits eG eSt))
    (colBits T LB) :=
  ifProgram (isNatProgram (blkTagProgram eG eSt eE tagP) 0) occBP ((compColProgram T LB).comp (idBP.fanout h11BP))

/-- The number of word nodes of a block, from the tag of its root token. -/
def blkNWP : Program (E × WFrame G St) ℕ (prodBitEncoding eE (wgFrBits eG eSt)) NB :=
  ifProgram (leP (constant _ NB 2) (blkTagProgram eG eSt eE tagP))
    (ifProgram (leP (blkTagProgram eG eSt eE tagP) (constant _ NB 5)) (constant _ NB 1) (constant _ NB 0)) (constant _ NB 0)

/-- The block weight program is `1` when the tag is between `2` and `5` and `0` otherwise. -/
@[simp] theorem blkNWP_run (env : E) (t p yv off : ℕ) (g : G) (σ : St) :
    (blkNWP eG eSt eE tagP).run (env, (t, p, yv, off, g, σ)) =
      if 2 ≤ tagP.run (env, p) ∧ tagP.run (env, p) ≤ 5 then 1 else 0 := by
  by_cases h1 : 2 ≤ tagP.run (env, p) <;> by_cases h2 : tagP.run (env, p) ≤ 5 <;> simp [blkNWP, h1, h2]

/-- **The leaf function of the walk at the lifts at the blocks as a program**: the column, the output and the number of
word nodes. -/
def leafRPL : Program (E × WFrame G St) (WRes (Fin M.blocks → T.Entry) St) (prodBitEncoding eE (wgFrBits eG eSt))
    (wgRsBits eSt T LB) :=
  (blkColProgram eG eSt T LB eE tagP occBP idBP h11BP).fanout (outBP.fanout (blkNWP eG eSt eE tagP))

/-- **The leaf function of the output-only walk at the lifts as a program**: no entries, the output and the number of
word nodes. -/
def leafOPL : Program (E × WFrame G St) (WRes (Fin M.blocks → T.Entry) St) (prodBitEncoding eE (wgFrBits eG eSt))
    (wgRsBits eSt T LB) :=
  (constant _ (colBits T LB) (noneCol T)).fanout (outBP.fanout (blkNWP eG eSt eE tagP))

end Programs

/-! ## The programs compute the leaf functions -/

section Run

variable {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] [Fintype H] {readers : Fin n → ℕ} {d : ℕ}
  {code : R.Perms ↪ Fin d} {act : H → R.Perms → R.Perms} {inProgram outP : CExpr S → H}
  {ws : SymPlGH.Record.Direct.WordProgram}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}
  {AL : LiftSelAlg n readers R.Perms H mv} {HoutL : CExpr S → List (Fin d) → ℕ → H → AL.Sel → AL.Sel}
  {T : EvenTables M hsize Λ val} {LB : LedgerOps Λ}
  {HL : CExpr S → List (Fin d) → ℕ → H → R.Perms → H → AL.Sel → Fin M.blocks → T.Entry}
  {carries : Fin S.coupons → Bool} {isIslandC : CExpr S → Bool} {St : Type} {eSt : BitEncoding St}
  {enc : AL.Sel → St} {E : Type} {eE : BitEncoding E} {tagP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB}
  {occBP idBP h11BP : Program (E × WFrame (LiftSt H R.Perms) St) (Fin M.blocks → T.Entry)
    (prodBitEncoding eE (wgFrBits (liftStBits R H) eSt)) (colBits T LB)}
  {outBP outOBP : Program (E × WFrame (LiftSt H R.Perms) St) St (prodBitEncoding eE (wgFrBits (liftStBits R H) eSt))
    eSt} (env : E) (y : List (Fin d))

/-- **The program of the leaf function at a block computes the result of the walk at the lifts there**: where the tag of
its root token is read, the column program computes the handle of the block and the output program its output at the
moved input. -/
theorem leafRPL_run_eq {s : CExpr S} (hb : BlockL carries isIslandC s) {q v : ℕ} (htag : tagP.run (env, rootAt q s) =
    rootTag s) (off : ℕ) (st : LiftSt H R.Perms) (σ : AL.Sel)
    (hcol : (blkColProgram (liftStBits R H) eSt T LB eE tagP occBP idBP h11BP).run (env, (0, rootAt q s, v, off, st, enc σ)) =
      fun col => HL s (yseg y v s) off st.1 st.2.1 st.2.2 σ col)
    (hout : outBP.run (env, (0, rootAt q s, v, off, st, enc σ)) =
      enc (outOL code act inProgram outP ws AL HoutL s (yseg y v s) off st.1 (AL.move st.2.1 (permLift (inProgram s) st.1) σ))) :
    (leafRPL (liftStBits R H) eSt T LB eE tagP occBP idBP h11BP outBP).run (env, (0, rootAt q s, v, off, st, enc σ)) =
      resFL code act inProgram outP ws AL HoutL T HL carries isIslandC enc y s v off st σ := by
  unfold resFL
  simp only [leafRPL, Program.fanout_run, hcol, hout, blkNWP_run, htag, ← nWord_of_blockL carries isIslandC hb]
  congr 1
  funext col
  exact (evalOL_of_blockL carries isIslandC code act inProgram outP ws AL HoutL T HL hb _ _ _ _ _ _ _).symm

/-- **The program of the output-only leaf function at a leaf computes the result of the output-only walk there**: where
the tag of its root token is read and the output program computes its output. -/
theorem leafOPL_run_eq {s : CExpr S} (hs : IsLeafC s) {q v : ℕ} (htag : tagP.run (env, rootAt q s) = rootTag s)
    (off : ℕ) (st : LiftSt H R.Perms) (τ : AL.Sel)
    (hout : outOBP.run (env, (5, rootAt q s, v, off, st, enc τ)) =
      enc (outOL code act inProgram outP ws AL HoutL s (yseg y v s) off st.1 τ)) :
    (leafOPL (liftStBits R H) eSt T LB eE tagP outOBP).run (env, (5, rootAt q s, v, off, st, enc τ)) =
      resOL code act inProgram outP ws AL HoutL T enc y s v off st τ := by
  unfold resOL
  simp only [leafOPL, Program.fanout_run, constant_run, hout, blkNWP_run, htag, ← nWord_of_isLeafC hs]

/-- **The programs of the leaf functions and of the island cores satisfy the conditions of the walk at the lifts on its
blocks** (`WalkLeavesL`): where the tags of the root tokens are read, and at every block, leaf of the output-only walk
and island core with the condition of the walk, the column and output programs compute the handle and the outputs
there and the program of the island cores computes the handle of the core. -/
theorem walkLeavesL_of_programs {Inv : AL.Sel → Prop}
    {C : CExpr S → List (Fin d) → ℕ → H → R.Perms → H → AL.Sel → Prop}
    {C' : CExpr S → List (Fin d) → ℕ → H → AL.Sel → Prop} {c : CExpr S}
    {islandColP : Program (E × (WFrame (LiftSt H R.Perms) St × St)) (Fin M.blocks → T.Entry)
      (prodBitEncoding eE (prodBitEncoding (wgFrBits (liftStBits R H) eSt) eSt)) (colBits T LB)}
    (htag : ∀ s q v, SubAt c 0 0 s q v → tagP.run (env, rootAt q s) = rootTag s)
    (hcol : ∀ s q v, SubAt c 0 0 s q v → BlockL carries isIslandC s → ∀ off (st : LiftSt H R.Perms) σ, Inv σ →
      C s (yseg y v s) off st.1 st.2.1 st.2.2 σ →
        (blkColProgram (liftStBits R H) eSt T LB eE tagP occBP idBP h11BP).run (env, (0, rootAt q s, v, off, st, enc σ)) =
          fun col => HL s (yseg y v s) off st.1 st.2.1 st.2.2 σ col)
    (hout : ∀ s q v, SubAt c 0 0 s q v → BlockL carries isIslandC s → ∀ off (st : LiftSt H R.Perms) σ, Inv σ →
      C s (yseg y v s) off st.1 st.2.1 st.2.2 σ →
        outBP.run (env, (0, rootAt q s, v, off, st, enc σ)) = enc (outOL code act inProgram outP ws AL HoutL s
          (yseg y v s) off st.1 (AL.move st.2.1 (permLift (inProgram s) st.1) σ)))
    (houtO : ∀ s q v, SubAt c 0 0 s q v → IsLeafC s → ∀ off (st : LiftSt H R.Perms) τ, Inv τ →
      C' s (yseg y v s) off st.1 τ →
        outOBP.run (env, (5, rootAt q s, v, off, st, enc τ)) =
          enc (outOL code act inProgram outP ws AL HoutL s (yseg y v s) off st.1 τ))
    (hisl : ∀ f g q v, SubAt c 0 0 (.comp f g) q v → isIslandC (.comp f g) = true →
      ∀ off (st : LiftSt H R.Perms) σ, Inv σ →
        islandColP.run (env, ((10, rootAt q (.comp f g), v, off, st, enc σ),
          enc (outOL code act inProgram outP ws AL HoutL (.comp f g) (yseg y v (.comp f g)) off st.1
            (AL.move st.2.1 (permLift (inProgram (.comp f g)) st.1) σ)))) =
        fun col => HL (.comp f g) (yseg y v (.comp f g)) off st.1 st.2.1 st.2.2 σ col) :
    WalkLeavesL code act inProgram outP ws AL HoutL T HL carries isIslandC enc Inv C C' y
      (fun p yv off h σ => (leafRPL (liftStBits R H) eSt T LB eE tagP occBP idBP h11BP outBP).run
        (env, (0, p, yv, off, h, σ)))
      (fun p yv off h σ => (leafOPL (liftStBits R H) eSt T LB eE tagP outOBP).run (env, (5, p, yv, off, h, σ)))
      (fun p yv off h σ sv => islandColP.run (env, ((10, p, yv, off, h, σ), sv))) c :=
  ⟨fun s q v hs hb off st σ hσ hC => leafRPL_run_eq env y hb (htag s q v hs) off st σ
      (hcol s q v hs hb off st σ hσ hC) (hout s q v hs hb off st σ hσ hC),
    fun s q v hs hl off st τ hτ hC => leafOPL_run_eq env y hl (htag s q v hs) off st τ
      (houtO s q v hs hl off st τ hτ hC),
    fun f g q v hs hi off st σ hσ => hisl f g q v hs hi off st σ hσ⟩

end Run

end SymPlGH.Evaluation.Odd.Record.EvenProg
