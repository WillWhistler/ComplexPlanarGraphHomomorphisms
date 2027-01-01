module

public import SymPlGH.Decision.Run.Support

/-!
# The support stage as a program

See Lemma 45.3. The support plan and the run from a
computable block algorithm are programs of the language, so the run is
computable (`runWith_computable`).
-/

@[expose] public section

namespace SymPlGH.Decision.Run

open SymPlGH.Decision.RealTest SymPlGH.Algorithm.Language Expr

/-- Sequencing optional values is a right fold. -/
theorem optSeq_eq_foldr {α : Type} (l : List (Option α)) :
    optSeq l = l.foldr (fun o acc => o.bind fun a => acc.map (a :: ·)) (some []) := by
  induction l with
  | nil => rfl
  | cons o l ih => simp [optSeq, ih]

/-- Dropping the `none` entries is the flat map of the optional values as lists. -/
theorem reduceOption_eq_flatMap {α : Type} (l : List (Option α)) :
    l.reduceOption = l.flatMap Option.toList := by
  induction l with
  | nil => rfl
  | cons o l ih => cases o <;> simp [List.reduceOption_cons_of_some, List.reduceOption_cons_of_none, ih]

/-- The recursion on an option applying `some ∘ f` is `Option.map f`. -/
theorem option_rec_eq_map {α β : Type} (f : α → β) (o : Option α) :
    Option.rec (motive := fun _ => Option β) none (fun v => some (f v)) o = o.map f := by
  cases o <;> rfl

namespace Prog

open SymPlGH.Decision.RealTest.Prog

variable {Γ : List Ty}

/-- `optSeq`. -/
def optSeqE {α : Ty} (l : Expr Γ (.list (.option α))) : Expr Γ (.option (.list α)) :=
  Prog.foldr l (.const (Option.some ([] : List α.denote)))
    (.optCase v0 (.const none) (.optCase v2 (.const none) (some (cons v1 v0))))

/-- The program `optSeqE` evaluates to `optSeq (l.eval env)`. -/
@[simp] theorem eval_optSeqE {α : Ty} (env : Env Γ) (l : Expr Γ (.list (.option α))) :
    (optSeqE l).eval env = optSeq (l.eval env) := by
  rw [optSeq_eq_foldr]
  simp only [optSeqE, eval_foldr, eval_const]
  congr 1
  funext o acc
  cases o <;> cases acc <;> rfl

/-- `List.reduceOption`. -/
def reduceE {α : Ty} (l : Expr Γ (.list (.option α))) : Expr Γ (.list α) :=
  flatMap l (.optCase v0 nil (cons v0 nil))

/-- The program `reduceE` evaluates to `(l.eval env).reduceOption`. -/
@[simp] theorem eval_reduceE {α : Ty} (env : Env Γ) (l : Expr Γ (.list (.option α))) :
    (reduceE l).eval env = (l.eval env).reduceOption := by
  rw [reduceOption_eq_flatMap]
  simp only [reduceE, eval_flatMap]
  congr 1
  funext o
  cases o <;> rfl

/-- `supportPlan`. -/
def supportPlanP : Expr [patT] (.option (.list blockT)) :=
  .cond (all (range (length v0)) (all (range (length v1)) (all (range (length v2))
      (or (not (and (nearE v3 v2 v1) (nearE v3 v1 v0))) (nearE v3 v2 v0)))))
    (.optCase (optSeqE (map (filter (range (length v0)) (all (range v0) (not (nearE v2 v0 v1))))
        (call classifyP (.pair v1 v0))))
      (.const none) (some (reduceE v0)))
    (.const none)

/-- The program `supportPlanP` evaluates to `supportPlan env.1`. -/
@[simp] theorem eval_supportPlanP (env : Env [patT]) :
    supportPlanP.eval env = supportPlan env.1 := by
  simp only [supportPlanP, supportPlan, transB, eval_cond, eval_all, eval_or, eval_not,
    eval_and, eval_nearE, eval_range, eval_length, eval_v0, eval_v1, eval_v2, eval_v3,
    eval_optCase, eval_optSeqE, eval_map, eval_filter, eval_call, eval_classifyP, eval_pair,
    eval_const, eval_some, eval_reduceE, option_rec_eq_map]
  rfl

/-- `blockCode`. -/
def blockCodeP : Expr [.prod (.list isoT) (.prod codeT blockT)] sheetT :=
  .pair (fst (snd (snd v0)))
    (.pair (.pair (length (fst (snd (snd (snd v0))))) (length (snd (snd (snd (snd v0))))))
      (.pair (fst v0) (map (fst (snd (snd (snd v0)))) (map (snd (snd (snd (snd v1))))
        (call entryNumP (.pair (fst (snd v2)) (.pair v1 v0)))))))

/-- The program `blockCodeP` evaluates to `blockCode env.1.1 env.1.2.1 env.1.2.2`. -/
@[simp] theorem eval_blockCodeP (env : Env [.prod (.list isoT) (.prod codeT blockT)]) :
    blockCodeP.eval env = blockCode env.1.1 env.1.2.1 env.1.2.2 := by
  simp [blockCodeP, blockCode]

/-- `runWith alg`. -/
noncomputable def runP (alg : SheetCode → Option SheetCode) (halg : Computable alg) :
    Expr [codeT] (.option (.list sheetT)) :=
  .let_ (.comp (σ := codeT) (τ := .list isoT) selectEmbedding selectEmbedding_computable v0)
    (.optCase (call supportPlanP (call zeroPatternP (.pair v0 v1))) (.const none)
      (optSeqE (map v0 (.comp (σ := sheetT) (τ := .option sheetT) alg halg
        (call blockCodeP (.pair v2 (.pair v3 v0)))))))

/-- The program applying a computable function evaluates to the function at the value of its
    argument. -/
@[simp] theorem eval_comp' {σ τ : Ty} (f : σ.denote → τ.denote) (hf : Computable f)
    (a : Expr Γ σ) (env : Env Γ) : (Expr.comp f hf a).eval env = f (a.eval env) := rfl

/-- The program `runP` evaluates to `runWith alg c`. -/
theorem eval_runP (alg : SheetCode → Option SheetCode) (halg : Computable alg) (c : Code) :
    (runP alg halg).eval (c, ()) = runWith alg c := by
  simp only [runP, runWith, eval_let, eval_optCase, eval_call, eval_supportPlanP,
    eval_zeroPatternP, eval_pair, eval_v0, eval_v1, eval_v2, eval_v3, eval_optSeqE, eval_map,
    eval_blockCodeP, eval_comp', eval_const]
  cases supportPlan _ <;> rfl

set_option linter.unusedSimpArgs false in
/-- The run program of a computable block algorithm is total. -/
theorem runP_total (alg : SheetCode → Option SheetCode) (halg : Computable alg) :
    (runP alg halg).isTotal = true := by
  simp [runP, supportPlanP, blockCodeP, classifyP, compOfP, nearP, zeroPatternP, entryNumP,
    clearDenP, linP, cpSub, cpMul, cpMulP, cpInt, cpVar, zeroAtomsE, conjCodeE, describeE,
    decideE, optSeqE, reduceE, nearE, adjE, zgetE, natDiv, Prog.append, Prog.replicate,
    Prog.flatMap, Prog.filter, Prog.foldr, Prog.any, Prog.reverse, Prog.nil, mpAdd, mpNeg,
    mpMul, negP, mulP, addExpP, natMax, intNeg, Expr.isTotal, Expr.isTotal_rename, Expr.weaken,
    Expr.weaken1, Expr.call, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.fst, Expr.snd, Expr.getD,
    Expr.length, Expr.range, Expr.cons, Expr.map, Expr.natAdd, Expr.natMul, Expr.intMul,
    Expr.intOfNat, Expr.prim₂, Expr.concat, Expr.all, Expr.and, Expr.or, Expr.not, Expr.natEq,
    Expr.some]

end Prog

/-- **The run is computable** for every computable block algorithm. -/
theorem runWith_computable (alg : SheetCode → Option SheetCode) (halg : Computable alg) :
    Computable (runWith alg) :=
  (computable_closed (Prog.runP alg halg) (Prog.runP_total alg halg)).of_eq
    (Prog.eval_runP alg halg)

end SymPlGH.Decision.Run
