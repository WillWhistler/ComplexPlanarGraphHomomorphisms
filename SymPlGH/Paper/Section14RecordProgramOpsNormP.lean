module

public import SymPlGH.Paper.Section14RecordProgramOpsNorm
public import SymPlGH.Even.Direct.Core.CoreWordLens

/-!
# The machines of the rules of the normal form (proof of Lemma 14.23, `Trees`)

The four rules of the normal form as a fold (`normEqF`, `normCrossF`, `normReadoutF`, `normCornerF`) are computed by
machines on the encodings of trees by their tokens, of the steps by their fields (`normStepBits`) and of the program
by its nodes (`normAlg`, `normAlg_isNorm`). The rule at a crossing reads the root of the normal form of the child on
its first tokens, and the lengths of the strings of the program (`wordLensProgram`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run lengthProgram lengthProgram_run dropP dropP_run flattenProgram flattenProgram_run
  bandProgram bandProgram_run wordLens wordLensProgram wordLensProgram_run word_length)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run isNatProgram isNatProgram_run appP appP_run singleProgram singleProgram_run
  consP consP_run notP notP_run addP addP_run)

/-! ## Encodings -/

/-- The fields of a step of the normal form: its kind and its numbers. -/
def NormStep.fields : NormStep → ℕ × List ℕ
  | .stub key p inv => (0, [key, p, inv.toNat])
  | .merge key k₁ k₂ n₁ n₂ p => (1, [key, k₁, k₂, n₁, n₂, p])
  | .absorb key kc kr n m p => (2, [key, kc, kr, n, m, p])

theorem NormStep.fields_injective : Function.Injective NormStep.fields := by
  intro a b h
  cases a <;> cases b <;> simp only [NormStep.fields, Prod.mk.injEq, List.cons.injEq, reduceCtorEq, false_and,
    and_true, OfNat.ofNat_ne_zero, zero_ne_one, one_ne_zero] at h ⊢ <;> try omega
  · obtain ⟨-, rfl, rfl, h⟩ := h
    cases ‹Bool› <;> cases ‹Bool› <;> simp_all
  · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h.2; rfl
  · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h.2; rfl

/-- **A step of the normal form**: its fields. -/
def normStepBits : BitEncoding NormStep := injBits (prodBitEncoding NB LNB) NormStep.fields NormStep.fields_injective

/-- The encoding of a value of the fold of the normal form. -/
abbrev normVBits : BitEncoding NormV :=
  prodBitEncoding (prodBitEncoding rtreeBits (listBitEncoding rtreeBits)) (listBitEncoding normStepBits)

/-- The encoding of the threaded state of the normal form. -/
abbrev normSBits : BitEncoding NormS := prodBitEncoding programBits NB

section Build

variable {I : Type} {eI : BitEncoding I}

/-- A step of the normal form from a program of its fields. -/
def normStepP (p : Program I (ℕ × List ℕ) eI (prodBitEncoding NB LNB)) (x : I → NormStep)
    (h : ∀ i, p.run i = (x i).fields) : Program I NormStep eI normStepBits :=
  castP normStepBits p x fun i => by rw [h]; rfl

@[simp] theorem normStepP_run (p : Program I (ℕ × List ℕ) eI (prodBitEncoding NB LNB)) (x : I → NormStep)
    (h : ∀ i, p.run i = (x i).fields) (i : I) : (normStepP p x h).run i = x i := rfl

/-- A list of numbers from programs of its entries. -/
def natsP : List (Program I ℕ eI NB) → Program I (List ℕ) eI LNB
  | [] => constant _ LNB []
  | x :: xs => consP x (natsP xs)

@[simp] theorem natsP_run : ∀ (xs : List (Program I ℕ eI NB)) (i : I), (natsP xs).run i = xs.map fun x => x.run i
  | [], _ => rfl
  | x :: xs, i => by simp [natsP, natsP_run xs i]

/-- The concatenation of two nodes of the program. -/
def catNodeQ (a b : Program I ℕ eI NB) : Program I (WordNode ℕ ℕ) eI wordNodeBits :=
  castP wordNodeBits ((natProgram 3).fanout (a.fanout b)) (fun j => .cat (a.run j) (b.run j)) fun _ => rfl

@[simp] theorem catNodeQ_run (a b : Program I ℕ eI NB) (i : I) : (catNodeQ a b).run i = .cat (a.run i) (b.run i) :=
  rfl

/-- The number of a passage. -/
def bitNatP (b : Program I Bool eI BB) : Program I ℕ eI NB := ifProgram b (natProgram 1) (natProgram 0)

@[simp] theorem bitNatP_run (b : Program I Bool eI BB) (i : I) : (bitNatP b).run i = (b.run i).toNat := by
  simp [bitNatP]; cases b.run i <;> rfl

end Build

/-! ## The leaves -/

/-- A tree with what it contributes, when it has no equality tensor at its root. -/
def normSingle (t : RTree) : RTree × List RTree := (t, [t])

/-- The machine of the rule at a readout leaf. -/
def normReadoutP : Program ((ℕ × ℕ × ℕ × ℕ) × NormS) (NormV × NormS)
    (prodBitEncoding (prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding NB NB))) normSBits)
    (prodBitEncoding normVBits normSBits) :=
  let e := prodBitEncoding (prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding NB NB))) normSBits
  let f := projectFirst (prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding NB NB))) normSBits
  let k : Program _ ℕ e NB := (projectFirst NB _).comp f
  let m : Program _ ℕ e NB := (projectFirst NB _).comp ((projectSecond NB _).comp f)
  let p : Program _ ℕ e NB := (projectFirst NB NB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp f))
  let d : Program _ ℕ e NB := (projectSecond NB NB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp f))
  let t := rtreeP (natsP [natProgram 2, k, m, p, d]) (fun i => .readout i.1.1 i.1.2.1 i.1.2.2.1 i.1.2.2.2)
    fun i => rfl
  ((t.fanout (singleProgram t)).fanout (constant _ (listBitEncoding normStepBits) [])).fanout (projectSecond _ normSBits)

theorem normReadoutP_run (f : ℕ × ℕ × ℕ × ℕ) (s : NormS) : normReadoutP.run (f, s) = normReadoutF f s := rfl

/-- The machine of the rule at a corner leaf. -/
def normCornerP : Program (ℕ × NormS) (NormV × NormS) (prodBitEncoding NB normSBits)
    (prodBitEncoding normVBits normSBits) :=
  let t := rtreeP (natsP [natProgram 3, projectFirst NB normSBits])
    (fun i => .corner i.1) fun i => by simp [RTree.code]
  ((t.fanout (singleProgram t)).fanout (constant _ (listBitEncoding normStepBits) [])).fanout (projectSecond NB normSBits)

theorem normCornerP_run (c : ℕ) (s : NormS) : normCornerP.run (c, s) = normCornerF c s := rfl

/-! ## The equality tensor -/

theorem progCompRunFun {A B C : Type} {eA : BitEncoding A} {eB : BitEncoding B} {eC : BitEncoding C}
    (p : Program B C eB eC) (q : Program A B eA eB) : (p.comp q).run = fun x => p.run (q.run x) := rfl

theorem rtreeCodeP_id_run_fun : (rtreeCodeP (Program.identity rtreeBits)).run = RTree.code := rfl

theorem RForest.code_ofTrees : ∀ ts : List RTree, (RForest.ofTrees ts).code = (ts.map RTree.code).flatten
  | [] => rfl
  | t :: ts => by simp [RForest.ofTrees, RForest.code, RForest.code_ofTrees ts]

/-- The tokens of a collapsed list of trees. -/
theorem collapse_code (l : List RTree) : (RTree.collapse l).code =
    if l.length = 0 then [0, 0] else if l.length = 1 then (l.getD 0 (.corner 0)).code
    else 0 :: l.length :: (l.map RTree.code).flatten := by
  rcases l with _ | ⟨t, _ | ⟨u, ts⟩⟩
  · rfl
  · rfl
  · simp [RTree.collapse, RTree.code, RForest.code_ofTrees, RForest.length_ofTrees]

/-- The machine of the rule at an equality tensor. -/
def normEqP : Program (List NormV × NormS) (NormV × NormS) (prodBitEncoding (listBitEncoding normVBits) normSBits)
    (prodBitEncoding normVBits normSBits) :=
  let e := prodBitEncoding (listBitEncoding normVBits) normSBits
  let vs : Program _ (List NormV) e (listBitEncoding normVBits) := projectFirst _ normSBits
  let l : Program _ (List RTree) e (listBitEncoding rtreeBits) :=
    flattenProgram ((mapFramedList ((projectSecond rtreeBits _).comp (projectFirst _ (listBitEncoding normStepBits)))).comp vs)
  let codes : Program _ (List ℕ) e LNB := flattenProgram ((mapFramedList (rtreeCodeP (Program.identity rtreeBits))).comp l)
  let toks : Program _ (List ℕ) e LNB :=
    ifProgram (isNatProgram (lengthProgram l) 0) (natsP [natProgram 0, natProgram 0])
      (ifProgram (isNatProgram (lengthProgram l) 1) (rtreeCodeP (getDP (natProgram 0) l (.corner 0)))
        (consP (natProgram 0) (consP (lengthProgram l) codes)))
  let t := rtreeP toks (fun i => RTree.collapse (i.1.map fun v => v.1.2).flatten) fun i => by
    have hl : l.run i = (i.1.map fun v => v.1.2).flatten := by simp [l, vs, progCompRunFun]
    have hc : codes.run i = (((i.1.map fun v => v.1.2).flatten).map RTree.code).flatten := by
      simp only [codes, flattenProgram_run, Program.comp_run, Function.comp_apply, mapFramedList_run, hl]
      simp [progCompRunFun, rtreeCodeP_id_run_fun]
    simp only [toks, ifProgram_run, isNatProgram_run, lengthProgram_run, natsP_run, getDP_run, natProgram_run, rtreeCodeP_run, consP_run,
      hl, hc, collapse_code, List.map_cons, List.map_nil]
    generalize (i.1.map fun v => v.1.2).flatten = L
    rcases L with _ | ⟨a, _ | ⟨b, rest⟩⟩ <;> simp
  let steps : Program _ (List NormStep) e (listBitEncoding normStepBits) :=
    flattenProgram ((mapFramedList (projectSecond _ (listBitEncoding normStepBits))).comp vs)
  ((t.fanout l).fanout steps).fanout (projectSecond _ normSBits)

theorem normEqP_run (vs : List NormV) (s : NormS) : normEqP.run (vs, s) = normEqF vs s := by
  simp [normEqP, normEqF, progCompRunFun]
  rfl

end SymPlGH.Paper.Section14Record
