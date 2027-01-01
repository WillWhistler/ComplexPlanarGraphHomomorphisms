module

public import SymPlGH.Even.Direct.Core.CoreFuseStart
public import SymPlGH.Even.Direct.Core.CoreFuseLoopProg

/-!
# The start of the fusion as a program

Lemmas 14.20, 14.23 and 14.37 (Section 14): the payload of a node at the start
of the fusion is a program on the context, the position and the node (`initPayLP`): a coupon reads the tables of the
vacua, an owner has the first two leaves of its recipe split, read off its tokens (`serialize_splitLeaves_two`). The
nodes of a disk at the start are a program on the context and the disk (`fuseStartLP`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct.CoreProg

open SymPlGH SymPlGH.NativeOwner SymPlGH.UnitEquation SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record SymPlGH.Record.Direct
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run appP appP_run singleProgram singleProgram_run optCaseE
  optCaseE_run isNatProgram isNatProgram_run)

variable (tab : FuseTables) {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ} (lt : ScaleLedgers G k)

/-- The encoding of a ledger. -/
local notation "LB" => scalarLedgerBits G k

/-! ## Tokens -/

section Tokens

variable {I : Type} {eI : BitEncoding I} (t : Program I Token eI tokenBits)

/-- The tag of a token. -/
def tokTagP : Program I ℕ eI NB := (projectFirst _ _).comp t

/-- The second field of a token. -/
def tokSndProgram : Program I ℕ eI NB := (projectFirst _ _).comp ((projectSecond _ _).comp t)

/-- The last field of a token. -/
def tokLastProgram : Program I ℕ eI NB := (projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp t))

/-- Running the program `tokTagP t` on `i` returns `(t.run i).1`. -/
@[simp] theorem tokTagP_run (i : I) : (tokTagP t).run i = (t.run i).1 := rfl
/-- Running the program `tokSndProgram t` on `i` returns `(t.run i).2.1`. -/
@[simp] theorem tokSndProgram_run (i : I) : (tokSndProgram t).run i = (t.run i).2.1 := rfl
/-- Running the program `tokLastProgram t` on `i` returns `(t.run i).2.2.2`. -/
@[simp] theorem tokLastProgram_run (i : I) : (tokLastProgram t).run i = (t.run i).2.2.2 := rfl

/-- **A token of a split leaf** (`splitTok`). -/
def splitTokProgram : Program I Token eI tokenBits :=
  ifProgram (isNatProgram (tokTagP t) 0) (tokP (natProgram 1) (tokLastProgram t) (natProgram 0) (natProgram 0)) t

/-- Running the program `splitTokProgram t` on `i` returns `splitTok (t.run i)`. -/
@[simp] theorem splitTokProgram_run (i : I) : (splitTokProgram t).run i = splitTok (t.run i) := by
  simp only [splitTokProgram, ifProgram_run, isNatProgram_run, tokTagP_run, tokP_run, natProgram_run, tokLastProgram_run, splitTok]
  by_cases h : (t.run i).1 = 0 <;> simp [h]

/-- **The factor of a leaf token** (`leafFactor`). -/
def leafFactorProgram : Program I (Option ℕ) eI optNB :=
  ifProgram (isNatProgram (tokTagP t) 0) ((optionSome NB).comp (tokSndProgram t)) (constant _ optNB none)

/-- Running the program `leafFactorProgram t` on `i` returns `leafFactor (t.run i)`. -/
@[simp] theorem leafFactorProgram_run (i : I) : (leafFactorProgram t).run i = leafFactor (t.run i) := by
  simp only [leafFactorProgram, ifProgram_run, isNatProgram_run, tokTagP_run, Program.comp_run, optionSome_run, tokSndProgram_run,
    constant_run, leafFactor]
  by_cases h : (t.run i).1 = 0 <;> simp [h]

/-- **A recipe with its first two leaves split** (`splitLeaves`). -/
def splitLeavesProgram (r : Program I Expr eI exprBits) : Program I Expr eI exprBits :=
  exprOfTokensProgram (appP (mapWithProgram (takeP (natProgram 2) (exprTokensP.comp r)) (splitTokProgram (entProgram tokenBits)))
      (dropP (natProgram 2) (exprTokensP.comp r)))
    (fun i => (splitLeaves 2 (r.run i)).1) fun i => by
      rw [serialize_splitLeaves_two]
      simp

/-- Running the program `splitLeavesProgram r` on `i` returns `(splitLeaves 2 (r.run i)).1`. -/
@[simp] theorem splitLeavesProgram_run (r : Program I Expr eI exprBits) (i : I) :
    (splitLeavesProgram r).run i = (splitLeaves 2 (r.run i)).1 := rfl

end Tokens

/-! ## The start of a node -/

section Start

/-- The input of the start of a node: the context, the position and the node. -/
abbrev InitIn := FCtx × (ℕ × MacroVertex)

/-- The encoding of the input of the start of a node. -/
abbrev initInB : BitEncoding InitIn := prodBitEncoding fCtxBits (prodBitEncoding NB VB)

/-- The label of a node, if it is a coupon. -/
def vLabelProgram {I : Type} {eI : BitEncoding I} (v : Program I MacroVertex eI VB) : Program I (Option ℕ) eI optNB :=
  (twoWaySumProgram (optionSome NB) (constant exprBits optNB none)).comp ((projectFirst _ _).comp v)

/-- The recipe of a node, if it is an owner. -/
def vRecipeProgram {I : Type} {eI : BitEncoding I} (v : Program I MacroVertex eI VB) :
    Program I (Option Expr) eI (optionBitEncoding exprBits) :=
  (twoWaySumProgram (constant NB (optionBitEncoding exprBits) none) (optionSome exprBits)).comp
    ((projectFirst _ _).comp v)

/-- Running the program `vLabelProgram v` on `i` returns `(match (v.run i).1 with | .inl l => some l |
.inr _ => none)`. -/
theorem vLabelProgram_run {I : Type} {eI : BitEncoding I} (v : Program I MacroVertex eI VB) (i : I) :
    (vLabelProgram v).run i = (match (v.run i).1 with | .inl l => some l | .inr _ => none) := by
  simp only [vLabelProgram, Program.comp_run, projectFirst_run]
  cases (v.run i).1 with
  | inl l => simp [twoWaySumProgram_run_inl, optionSome_run]
  | inr r => simp [twoWaySumProgram_run_inr, constant_run]

/-- Running the program `vRecipeProgram v` on `i` returns `(match (v.run i).1 with | .inl _ => none | .inr
r => some r)`. -/
theorem vRecipeProgram_run {I : Type} {eI : BitEncoding I} (v : Program I MacroVertex eI VB) (i : I) :
    (vRecipeProgram v).run i = (match (v.run i).1 with | .inl _ => none | .inr r => some r) := by
  simp only [vRecipeProgram, Program.comp_run, projectFirst_run]
  cases (v.run i).1 with
  | inl l => simp [twoWaySumProgram_run_inl, constant_run]
  | inr r => simp [twoWaySumProgram_run_inr, optionSome_run]

/-- **The payload of a node at the start of the fusion** (`initPayL`). -/
def initPayLP : Program InitIn (PayL G k) initInB (payLB G k) :=
  let c : Program InitIn FCtx initInB fCtxBits := projectFirst _ _
  let i : Program InitIn ℕ initInB NB := (projectFirst _ _).comp (projectSecond _ _)
  let v : Program InitIn MacroVertex initInB VB := (projectSecond _ _).comp (projectSecond _ _)
  let hd : Program InitIn (ℕ × Bool) initInB PortB := getDP (natProgram 0) ((projectSecond _ _).comp v) (0, false)
  let lab : Program (ℕ × InitIn) (PayL G k) (prodBitEncoding NB initInB) (payLB G k) :=
    let idp : Program (ℕ × InitIn) Expr (prodBitEncoding NB initInB) exprBits := exprIdProgram (paProgram (inProgram c) (inProgram hd))
    ifProgram (memP (entProgram NB) (constant _ nsB tab.vacT))
      (mkPayProgram idp ((optionSome NB).comp (entProgram NB)) (constant _ optNB none) (constant _ LB 1))
      (ifProgram (memP (entProgram NB) (constant _ nsB tab.vacF))
        (mkPayProgram idp (constant _ optNB none) ((optionSome NB).comp (entProgram NB)) (constant _ LB 1))
        (mkPayProgram (exprCouponProgram (entProgram NB) (ctxLenProgram (inProgram c)) (rowAddrProgram (inProgram c) (inProgram i))) (constant _ optNB none)
          (constant _ optNB none) (constant _ LB 1)))
  let recP : Program (Expr × InitIn) (PayL G k) (prodBitEncoding exprBits initInB) (payLB G k) :=
    let toks : Program (Expr × InitIn) (List Token) (prodBitEncoding exprBits initInB) TokB :=
      exprTokensP.comp (entProgram exprBits)
    mkPayProgram (splitLeavesProgram (entProgram exprBits)) (leafFactorProgram (getDP (natProgram 0) toks (5, 0, 0, 0)))
      (leafFactorProgram (getDP (natProgram 1) toks (5, 0, 0, 0))) (constant _ LB 1)
  optCaseE (vLabelProgram v) lab (optCaseE (vRecipeProgram v) recP (constant _ (payLB G k) dPay))

/-- Running the program `initPayLP (G := G) (k := k) tab` on `(c, (i, v))` returns `initPayL tab c i
v`. -/
theorem initPayLP_run (c : FCtx) (i : ℕ) (v : MacroVertex) :
    (initPayLP (G := G) (k := k) tab).run (c, (i, v)) = initPayL tab c i v := by
  obtain ⟨kind, ports⟩ := v
  simp only [initPayLP]
  rw [optCaseE_run, vLabelProgram_run]
  cases kind with
  | inl l =>
    simp only [Program.comp_run, projectSecond_run]
    rw [ifProgram_run, ifProgram_run]
    simp only [memP_run, entProgram_run, constant_run, mkPayProgram_run, exprIdProgram_run, paProgram_run, inProgram_run, getDP_run, natProgram_run,
      Program.comp_run, projectSecond_run, optionSome_run, exprCouponProgram_run, ctxLenProgram_run, rowAddrProgram_run,
      projectFirst_run, initPayL]
    by_cases h₁ : l ∈ tab.vacT
    · simp [h₁]
      cases ports <;> rfl
    · by_cases h₂ : l ∈ tab.vacF
      · simp [h₁, h₂]
        cases ports <;> rfl
      · simp [h₁, h₂]
  | inr r =>
    rw [optCaseE_run, vRecipeProgram_run]
    simp only [Program.comp_run, projectSecond_run, mkPayProgram_run, splitLeavesProgram_run, entProgram_run, leafFactorProgram_run,
      getDP_run, natProgram_run, exprTokensP_run, constant_run, initPayL]

/-- **The nodes of a disk at the start of the fusion** (`fuseStartL`). -/
def fuseStartLP : Program (FCtx × List MacroVertex) (List (NodeL G k)) (prodBitEncoding fCtxBits VsB) (nodesLB G k) :=
  let c : Program (FCtx × List MacroVertex) FCtx (prodBitEncoding fCtxBits VsB) fCtxBits := projectFirst _ _
  mapWithProgram (enumProgram (projectSecond fCtxBits VsB))
    (((projectSecond _ _).comp ((projectSecond _ _).comp (entProgram (prodBitEncoding NB VB)))).fanout
      ((initPayLP tab).comp ((inProgram c).fanout (entProgram (prodBitEncoding NB VB)))))

/-- Running the program `fuseStartLP (G := G) (k := k) tab` on `(c, O)` returns `fuseStartL tab c
O`. -/
theorem fuseStartLP_run (c : FCtx) (O : List MacroVertex) :
    (fuseStartLP (G := G) (k := k) tab).run (c, O) = fuseStartL tab c O := by
  simp only [fuseStartLP, mapWithProgram_run, enumProgram_run, projectSecond_run, Program.comp_run, Program.fanout_run,
    entProgram_run, inProgram_run, projectFirst_run, initPayLP_run]
  unfold fuseStartL
  rw [map_mapIdx_eq]
  simp only [initPayLP_run]

end Start

end SymPlGH.Record.Direct.CoreProg
