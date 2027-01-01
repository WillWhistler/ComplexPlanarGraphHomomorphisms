module

public import SymPlGH.Paper.RealHadamard.EulerRunExists
public import SymPlGH.Paper.RealHadamard.PrefixSumsProgram
public import SymPlGH.Complexity.Structured.FramedListFilter
public import SymPlGH.Complexity.Structured.FramedListCartesian
public import SymPlGH.Complexity.Structured.UnaryRange

/-!
# The greedy run of the Euler reduction in polynomial time

The greedy run of `EulerRunExists` as a structured program: from the vertex count (in unary,
as in graph codes) and the edge list, `|V| + |E|` rounds each append the first legal candidate
step. Legality of a coded step is decided from the codes of the steps before it.
`greedyRunProgram_run` gives its output, and with `greedyRun_eulerReduction` the output is a
run of the Euler reduction on every plane bipartite graph code with even degrees.
-/

@[expose] public section

namespace SymPlGH.Paper.RealHadamard

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold
open PlanarCounting.Statement SymPlGH.Paper.Example

noncomputable section

abbrev EulerRunProgram.N := natBitEncoding
open EulerRunProgram
abbrev B_eulerRunProgram := boolBitEncoding
abbrev EulerRunProgram.L {α : Type} (e : BitEncoding α) := listBitEncoding e
abbrev EulerRunProgram.P {α β : Type} (a : BitEncoding α) (b : BitEncoding β) := prodBitEncoding a b
abbrev EulerRunProgram.S := stepCodeEncoding
abbrev EulerRunProgram.EL := L (P N N)

abbrev EulerRunProgram.fstP {I α β : Type} {IE : BitEncoding I} {A : BitEncoding α} {Bt : BitEncoding β}
    (p : Program I (α × β) IE (P A Bt)) : Program I α IE A := (projectFirst A Bt).comp p

abbrev EulerRunProgram.sndP {I α β : Type} {IE : BitEncoding I} {A : BitEncoding α} {Bt : BitEncoding β}
    (p : Program I (α × β) IE (P A Bt)) : Program I β IE Bt := (projectSecond A Bt).comp p

/-! ### Boolean combinators -/

section Combinators

variable {I : Type} {IE : BitEncoding I}

/-- Conjunction of two Boolean programs. -/
def andProgram (a b : Program I Bool IE B_eulerRunProgram) : Program I Bool IE B_eulerRunProgram :=
  (ofFiniteDomain (P B_eulerRunProgram B_eulerRunProgram) B_eulerRunProgram fun p : Bool × Bool => p.1 && p.2).comp (a.fanout b)

/-- Disjunction of two Boolean programs. -/
def orProgram (a b : Program I Bool IE B_eulerRunProgram) : Program I Bool IE B_eulerRunProgram :=
  (ofFiniteDomain (P B_eulerRunProgram B_eulerRunProgram) B_eulerRunProgram fun p : Bool × Bool => p.1 || p.2).comp (a.fanout b)

/-- Negation of a Boolean program. -/
def notProgram (a : Program I Bool IE B_eulerRunProgram) : Program I Bool IE B_eulerRunProgram :=
  (ofFiniteDomain B_eulerRunProgram B_eulerRunProgram fun b : Bool => !b).comp a

/-- Equality of two natural-valued programs. -/
def eqProgram (a b : Program I ℕ IE N) : Program I Bool IE B_eulerRunProgram := equal.comp (a.fanout b)

/-- Strict order of two natural-valued programs. -/
def ltProgram (a b : Program I ℕ IE N) : Program I Bool IE B_eulerRunProgram := lessThan.comp (a.fanout b)

/-- Membership of a natural in a list. -/
def memProgram (a : Program I ℕ IE N) (l : Program I (List ℕ) IE (L N)) : Program I Bool IE B_eulerRunProgram :=
  natMemberProgram.comp (a.fanout l)

@[simp] theorem andProgram_run (a b : Program I Bool IE B_eulerRunProgram) (x : I) :
    (andProgram a b).run x = (a.run x && b.run x) := rfl
@[simp] theorem orProgram_run (a b : Program I Bool IE B_eulerRunProgram) (x : I) :
    (orProgram a b).run x = (a.run x || b.run x) := rfl
@[simp] theorem notProgram_run (a : Program I Bool IE B_eulerRunProgram) (x : I) : (notProgram a).run x =
    !a.run x := rfl
@[simp] theorem eqProgram_run (a b : Program I ℕ IE N) (x : I) :
    (eqProgram a b).run x = decide (a.run x = b.run x) := by simp [eqProgram]
@[simp] theorem ltProgram_run (a b : Program I ℕ IE N) (x : I) :
    (ltProgram a b).run x = decide (a.run x < b.run x) := by simp [ltProgram]
@[simp] theorem memProgram_run (a : Program I ℕ IE N) (l : Program I (List ℕ) IE (L N)) (x : I) :
    (memProgram a l).run x = decide (a.run x ∈ l.run x) := by simp [memProgram]

theorem andProgram_true (a b : Program I Bool IE B_eulerRunProgram) (x : I) :
    (andProgram a b).run x = true ↔ a.run x = true ∧ b.run x = true := by simp [andProgram]
theorem orProgram_true (a b : Program I Bool IE B_eulerRunProgram) (x : I) :
    (orProgram a b).run x = true ↔ a.run x = true ∨ b.run x = true := by simp [orProgram]
theorem notProgram_true (a : Program I Bool IE B_eulerRunProgram) (x : I) :
    (notProgram a).run x = true ↔ ¬ a.run x = true := by simp [notProgram]
theorem eqProgram_true (a b : Program I ℕ IE N) (x : I) :
    (eqProgram a b).run x = true ↔ a.run x = b.run x := by simp [eqProgram]
theorem ltProgram_true (a b : Program I ℕ IE N) (x : I) :
    (ltProgram a b).run x = true ↔ a.run x < b.run x := by simp [ltProgram]
theorem memProgram_true (a : Program I ℕ IE N) (l : Program I (List ℕ) IE (L N)) (x : I) :
    (memProgram a l).run x = true ↔ a.run x ∈ l.run x := by simp [memProgram]

end Combinators

/-- Conjunction over a Boolean list. -/
def allProgram : Program (List Bool) Bool (L B_eulerRunProgram) B_eulerRunProgram :=
  allBoolFramedListProgram.transport (fun l => decide (∀ b ∈ l, b = true)) (by
    intro l
    rw [Bool.eq_iff_iff, allBoolFramedListProgram_eq_true_iff, decide_eq_true_eq])

@[simp] theorem allProgram_run (l : List Bool) : allProgram.run l = decide (∀ b ∈ l, b = true) :=
  rfl

/-! ### Removed vertices and current endpoints -/

/-- The vertices removed by one coded step. -/
def stepRemovedProgram : Program StepCode (List ℕ) S (L N) := by
  let s := Program.identity S
  let tag := fstP s
  let z := fstP (sndP s)
  let v := fstP (sndP (sndP (sndP s)))
  let one := (singletonFramedList N).comp z
  let two := (consFramedList N).comp (z.fanout ((singletonFramedList N).comp v))
  let isOne := eqProgram tag (constant S N 1)
  let isTwo := eqProgram tag (constant S N 2)
  let inner := (selectByBool (L N)).comp (isTwo.fanout (two.fanout (constant S (L N) [])))
  exact ((selectByBool (L N)).comp (isOne.fanout (one.fanout inner))).transport stepRemoved (by
    rintro ⟨t, z, u, v, e, f⟩
    simp +zetaDelta only [Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
      Program.identity_run, eqProgram_run, constant_run, selectByBool_run, consFramedList_run,
      singletonFramedList_run, stepRemoved]
    by_cases h1 : t = 1
    · simp [h1]
    · by_cases h2 : t = 2 <;> simp [h1, h2])

/-- The vertices removed by the coded steps. -/
def removedProgram : Program (List StepCode) (List ℕ) (L S) (L N) :=
  ((flattenFramedList N).comp (mapFramedList stepRemovedProgram)).transport codeRemoved (by
    intro codes
    simp +zetaDelta only [Program.comp_run, flattenFramedList_run, mapFramedList_run, codeRemoved]
    rw [List.flatMap_def]
    rfl)

@[simp] theorem removedProgram_run (codes : List StepCode) :
    removedProgram.run codes = codeRemoved codes := rfl

/-- The current endpoints of an edge occurrence. -/
def endpointsProgram : Program (ℕ × (List StepCode × List (ℕ × ℕ))) (ℕ × ℕ)
    (P N (P (L S) EL)) (P N N) := by
  let IE := P N (P (L S) EL)
  let e : Program _ ℕ IE N := projectFirst _ _
  let codes := fstP (projectSecond N (P (L S) EL))
  let edges := sndP (projectSecond N (P (L S) EL))
  let ends := (selectFramedListGetD (P N N) (0, 0)).comp (e.fanout edges)
  let x := codeRepProgram.comp ((fstP ends).fanout codes)
  let y := codeRepProgram.comp ((sndP ends).fanout codes)
  exact (x.fanout y).transport
    (fun p => (codeSrc p.2.2 p.2.1 p.1, codeDst p.2.2 p.2.1 p.1)) (by
      rintro ⟨e, codes, edges⟩
      simp +zetaDelta [codeSrc, codeDst, List.getD_eq_getElem?_getD])

@[simp] theorem endpointsProgram_run (e : ℕ) (codes : List StepCode) (edges : List (ℕ × ℕ)) :
    endpointsProgram.run (e, (codes, edges)) = (codeSrc edges codes e, codeDst edges codes e) :=
  rfl

theorem mapIdx_fst_eq_range (l : List (ℕ × ℕ)) :
    (l.mapIdx fun i e => (i, e)).map Prod.fst = List.range l.length := by
  rw [mapIdx_pair_eq, List.map_map]
  exact List.map_coe_finRange_eq_range

/-- The indices `0, …, m-1` of an edge list. -/
def edgeRangeProgram : Program (List (ℕ × ℕ)) (List ℕ) EL (L N) :=
  ((mapFramedList (projectFirst N (P N N))).comp (enumerateFramedList (P N N))).transport
    (fun edges => List.range edges.length) (by
      intro edges
      simp only [Program.comp_run, mapFramedList_run, enumerateFramedList_run]
      exact mapIdx_fst_eq_range edges)

@[simp] theorem edgeRangeProgram_run (edges : List (ℕ × ℕ)) :
    edgeRangeProgram.run edges = List.range edges.length := rfl

/-! ### Legality of a coded step -/

/-- The context of a legality test: the coded steps so far, with their deleted edge occurrences
and removed vertices, the vertex count and the edge list. -/
abbrev LegalContext := (List StepCode × (List ℕ × List ℕ)) × (ℕ × List (ℕ × ℕ))

abbrev LCE : BitEncoding LegalContext := P (P (L S) (P (L N) (L N))) (P N EL)

/-- The test, for one edge occurrence `e`, of the universal clause of a step: if `e` remains,
then it avoids `z` (an isolated vertex) or it is one of `e₁`, `e₂` (degree two). -/
def edgeClause (p : ℕ × ((Bool × (ℕ × (ℕ × ℕ))) × (List StepCode × (List ℕ × List (ℕ × ℕ))))) :
    Bool :=
  decide (p.1 ∈ p.2.2.2.1) ||
    (if p.2.1.1 then
      (!(decide (codeSrc p.2.2.2.2 p.2.2.1 p.1 = p.2.1.2.1) ||
          decide (codeDst p.2.2.2.2 p.2.2.1 p.1 = p.2.1.2.1)) ||
        decide (p.1 = p.2.1.2.2.1) || decide (p.1 = p.2.1.2.2.2))
    else (!decide (codeSrc p.2.2.2.2 p.2.2.1 p.1 = p.2.1.2.1) &&
      !decide (codeDst p.2.2.2.2 p.2.2.1 p.1 = p.2.1.2.1)))

abbrev EulerRunProgram.KE : BitEncoding (Bool × (ℕ × (ℕ × ℕ))) := P B_eulerRunProgram (P N (P N N))
abbrev CCE : BitEncoding (List StepCode × (List ℕ × List (ℕ × ℕ))) := P (L S) (P (L N) EL)

/-- The clause test as a program. -/
def edgeClauseProgram : Program (ℕ × ((Bool × (ℕ × (ℕ × ℕ))) ×
    (List StepCode × (List ℕ × List (ℕ × ℕ))))) Bool (P N (P KE CCE)) B_eulerRunProgram := by
  let IE := P N (P KE CCE)
  let e : Program _ ℕ IE N := projectFirst _ _
  let k := fstP (projectSecond N (P KE CCE))
  let c := sndP (projectSecond N (P KE CCE))
  let two := fstP k
  let z := fstP (sndP k)
  let e₁ := fstP (sndP (sndP k))
  let e₂ := sndP (sndP (sndP k))
  let codes := fstP c
  let gone := fstP (sndP c)
  let edges := sndP (sndP c)
  let ends := endpointsProgram.comp (e.fanout (codes.fanout edges))
  let atZ₁ := eqProgram (fstP ends) z
  let atZ₂ := eqProgram (sndP ends) z
  let twoCase := orProgram (orProgram (notProgram (orProgram atZ₁ atZ₂)) (eqProgram e e₁))
      (eqProgram e e₂)
  let isoCase := andProgram (notProgram atZ₁) (notProgram atZ₂)
  let branch := (selectByBool B_eulerRunProgram).comp (two.fanout (twoCase.fanout isoCase))
  exact (orProgram (memProgram e gone) branch).transport edgeClause (by
    rintro ⟨e, ⟨two, z, e₁, e₂⟩, codes, gone, edges⟩
    simp +zetaDelta only [orProgram_run, andProgram_run, notProgram_run, eqProgram_run,
        memProgram_run, Program.comp_run,
      Program.fanout_run, projectFirst_run, projectSecond_run, selectByBool_run,
      endpointsProgram_run, edgeClause]
    rfl)

/-- The universal clause over all edge occurrences. -/
def clauseAllProgram : Program ((Bool × (ℕ × (ℕ × ℕ))) ×
    (List StepCode × (List ℕ × List (ℕ × ℕ)))) Bool (P KE CCE) B_eulerRunProgram := by
  let IE := P KE CCE
  let edges := sndP (sndP (projectSecond KE CCE))
  let range := edgeRangeProgram.comp edges
  let attached := (attachRetainedToFramedList N (P KE CCE)).comp
    (range.fanout (Program.identity IE))
  exact allProgram.comp ((mapFramedList edgeClauseProgram).comp attached)

theorem clauseAllProgram_run_iff (k : Bool × (ℕ × (ℕ × ℕ)))
    (c : List StepCode × (List ℕ × List (ℕ × ℕ))) :
    clauseAllProgram.run (k, c) = true ↔ ∀ e < c.2.2.length, edgeClause (e, (k, c)) = true := by
  simp +zetaDelta only [clauseAllProgram, Program.comp_run, Program.fanout_run,
    projectSecond_run, Program.identity_run, allProgram_run, mapFramedList_run,
    attachRetainedToFramedList_run, edgeRangeProgram_run, List.map_map, decide_eq_true_eq,
    List.forall_mem_map, List.mem_range, Function.comp_def]
  rfl

/-- The coded step together with its context. -/
abbrev SLE : BitEncoding (StepCode × LegalContext) := P S LCE

/-- The inputs of the legality test. -/
abbrev LegalInput := StepCode × LegalContext

section Fields

/-- The tag of the coded step. -/
def tagProgram : Program LegalInput ℕ SLE N := fstP (projectFirst S LCE)
/-- The entry `z`. -/
def zProgram : Program LegalInput ℕ SLE N := fstP (sndP (projectFirst S LCE))
/-- The entry `u`. -/
def uProgram : Program LegalInput ℕ SLE N := fstP (sndP (sndP (projectFirst S LCE)))
/-- The entry `v`. -/
def vProgram : Program LegalInput ℕ SLE N := fstP (sndP (sndP (sndP (projectFirst S LCE))))
/-- The entry `e₁`. -/
def eProgram : Program LegalInput ℕ SLE N := fstP (sndP (sndP (sndP (sndP (projectFirst S LCE)))))
/-- The entry `e₂`. -/
def fProgram : Program LegalInput ℕ SLE N := sndP (sndP (sndP (sndP (sndP (projectFirst S LCE)))))
/-- The coded steps so far. -/
def codesProgram : Program LegalInput (List StepCode) SLE (L S) := fstP (fstP (projectSecond S LCE))
/-- The deleted edge occurrences. -/
def stateGoneProgram : Program LegalInput (List ℕ) SLE (L N) := fstP
    (sndP (fstP (projectSecond S LCE)))
/-- The removed vertices. -/
def stateRemovedProgram : Program LegalInput (List ℕ) SLE (L N) := sndP
    (sndP (fstP (projectSecond S LCE)))
/-- The vertex count. -/
def nProgram : Program LegalInput ℕ SLE N := fstP (sndP (projectSecond S LCE))
/-- The edge list. -/
def edgesProgram : Program LegalInput (List (ℕ × ℕ)) SLE EL := sndP (sndP (projectSecond S LCE))

variable (p : LegalInput)

@[simp] theorem tagProgram_run : tagProgram.run p = p.1.1 := rfl
@[simp] theorem zProgram_run : zProgram.run p = p.1.2.1 := rfl
@[simp] theorem uProgram_run : uProgram.run p = p.1.2.2.1 := rfl
@[simp] theorem vProgram_run : vProgram.run p = p.1.2.2.2.1 := rfl
@[simp] theorem eProgram_run : eProgram.run p = p.1.2.2.2.2.1 := rfl
@[simp] theorem fProgram_run : fProgram.run p = p.1.2.2.2.2.2 := rfl
@[simp] theorem codesProgram_run : codesProgram.run p = p.2.1.1 := rfl
@[simp] theorem stateGoneProgram_run : stateGoneProgram.run p = p.2.1.2.1 := rfl
@[simp] theorem stateRemovedProgram_run : stateRemovedProgram.run p = p.2.1.2.2 := rfl
@[simp] theorem nProgram_run : nProgram.run p = p.2.2.1 := rfl
@[simp] theorem edgesProgram_run : edgesProgram.run p = p.2.2.2 := rfl

end Fields

/-- The vertex `x` is present. -/
def aliveProgram (x : Program LegalInput ℕ SLE N) : Program LegalInput Bool SLE B_eulerRunProgram :=
  andProgram (ltProgram x nProgram) (notProgram (memProgram x stateRemovedProgram))

/-- The edge occurrence `x` remains. -/
def remainsProgram (x : Program LegalInput ℕ SLE N) : Program LegalInput Bool SLE B_eulerRunProgram :=
  andProgram (ltProgram x ((lengthFramedList (P N N)).comp edgesProgram))
      (notProgram (memProgram x stateGoneProgram))

/-- The current endpoints of the edge occurrence `x`. -/
def endsProgram (x : Program LegalInput ℕ SLE N) : Program LegalInput (ℕ × ℕ) SLE (P N N) :=
  endpointsProgram.comp (x.fanout (codesProgram.fanout edgesProgram))

/-- The edge occurrence `x` joins `a` and `b`. -/
def joinsProgram (x a b : Program LegalInput ℕ SLE N) : Program LegalInput Bool SLE B_eulerRunProgram :=
  orProgram (andProgram (eqProgram (fstP (endsProgram x)) a) (eqProgram (sndP (endsProgram x)) b))
    (andProgram (eqProgram (fstP (endsProgram x)) b) (eqProgram (sndP (endsProgram x)) a))

/-- The universal clause of the step. -/
def clauseProgram (two : Bool) : Program LegalInput Bool SLE B_eulerRunProgram :=
  clauseAllProgram.comp (((constant SLE B_eulerRunProgram two).fanout
      (zProgram.fanout (eProgram.fanout fProgram))).fanout
    (codesProgram.fanout (stateGoneProgram.fanout edgesProgram)))

variable (p : LegalInput) (x a b : Program LegalInput ℕ SLE N)

theorem aliveProgram_true : (aliveProgram x).run p = true ↔ x.run p < p.2.2.1 ∧
    x.run p ∉ p.2.1.2.2 := by
  simp only [aliveProgram, andProgram_true, ltProgram_true, notProgram_true, memProgram_true,
      nProgram_run, stateRemovedProgram_run]

theorem remainsProgram_true :
    (remainsProgram x).run p = true ↔ x.run p < p.2.2.2.length ∧ x.run p ∉ p.2.1.2.1 := by
  simp only [remainsProgram, andProgram_true, ltProgram_true, notProgram_true, memProgram_true,
      stateGoneProgram_run, Program.comp_run,
    lengthFramedList_run, edgesProgram_run]

theorem srcProgram_run : (fstP (endsProgram x)).run p = codeSrc p.2.2.2 p.2.1.1 (x.run p) := by
  simp [endsProgram]

theorem dstProgram_run : (sndP (endsProgram x)).run p = codeDst p.2.2.2 p.2.1.1 (x.run p) := by
  simp [endsProgram]

theorem joinsProgram_true : (joinsProgram x a b).run p = true ↔
    (codeSrc p.2.2.2 p.2.1.1 (x.run p) = a.run p ∧ codeDst p.2.2.2 p.2.1.1 (x.run p) = b.run p) ∨
      (codeSrc p.2.2.2 p.2.1.1 (x.run p) = b.run p ∧
        codeDst p.2.2.2 p.2.1.1 (x.run p) = a.run p) := by
  simp only [joinsProgram, orProgram_true, andProgram_true, eqProgram_true, srcProgram_run,
      dstProgram_run]

@[simp] theorem clauseProgram_run (two : Bool) : (clauseProgram two).run p =
    clauseAllProgram.run ((two, p.1.2.1, p.1.2.2.2.2.1, p.1.2.2.2.2.2),
      (p.2.1.1, p.2.1.2.1, p.2.2.2)) := rfl

/-- The conditions of a parallel pair. -/
def cond₀P : Program LegalInput Bool SLE B_eulerRunProgram :=
  andProgram (andProgram (andProgram (eqProgram zProgram (constant SLE N 0))
      (eqProgram uProgram (constant SLE N 0)))
      (andProgram (eqProgram vProgram (constant SLE N 0)) (remainsProgram eProgram)))
    (andProgram (andProgram (remainsProgram fProgram) (notProgram (eqProgram eProgram fProgram)))
        (joinsProgram fProgram (fstP (endsProgram eProgram)) (sndP (endsProgram eProgram))))

/-- The conditions of an isolated vertex. -/
def cond₁P : Program LegalInput Bool SLE B_eulerRunProgram :=
  andProgram (andProgram (andProgram (eqProgram uProgram (constant SLE N 0))
      (eqProgram vProgram (constant SLE N 0)))
      (andProgram (eqProgram eProgram (constant SLE N 0)) (eqProgram fProgram (constant SLE N 0))))
    (andProgram (aliveProgram zProgram) (clauseProgram false))

/-- The conditions of a degree-two step. -/
def cond₂P : Program LegalInput Bool SLE B_eulerRunProgram :=
  andProgram (andProgram (andProgram (aliveProgram zProgram) (aliveProgram uProgram))
      (andProgram (aliveProgram vProgram) (remainsProgram eProgram)))
    (andProgram (andProgram (remainsProgram fProgram)
        (andProgram (joinsProgram eProgram zProgram uProgram)
        (joinsProgram fProgram zProgram vProgram)))
      (andProgram (clauseProgram true) (andProgram (notProgram (eqProgram uProgram zProgram))
          (andProgram (notProgram (eqProgram vProgram zProgram))
          (notProgram (eqProgram uProgram vProgram))))))

/-- **Legality of a coded step as a program**, given the coded steps before it with their
deleted edge occurrences and removed vertices. -/
def legalProgram : Program LegalInput Bool SLE B_eulerRunProgram :=
  orProgram (andProgram (eqProgram tagProgram (constant SLE N 0)) cond₀P)
    (orProgram (andProgram (eqProgram tagProgram (constant SLE N 1)) cond₁P)
        (andProgram (eqProgram tagProgram (constant SLE N 2)) cond₂P))

theorem clause_isolated_iff (codes : List StepCode) (edges : List (ℕ × ℕ)) (z a b : ℕ) :
    (∀ e < edges.length,
        edgeClause (e, ((false, z, a, b), (codes, codeGone codes, edges))) = true) ↔
      ∀ e < edges.length, CodeRemains edges.length codes e →
        codeSrc edges codes e ≠ z ∧ codeDst edges codes e ≠ z := by
  refine forall_congr' fun e => forall_congr' fun he => ?_
  simp [edgeClause, CodeRemains, he]
  tauto

theorem clause_degreeTwo_iff (codes : List StepCode) (edges : List (ℕ × ℕ)) (z a b : ℕ) :
    (∀ e < edges.length,
        edgeClause (e, ((true, z, a, b), (codes, codeGone codes, edges))) = true) ↔
      ∀ e < edges.length, CodeRemains edges.length codes e →
        (codeSrc edges codes e = z ∨ codeDst edges codes e = z) → e = a ∨ e = b := by
  refine forall_congr' fun e => forall_congr' fun he => ?_
  simp [edgeClause, CodeRemains, he]
  tauto

section LegalRun

variable (n : ℕ) (edges : List (ℕ × ℕ)) (codes : List StepCode) (t z u v e f : ℕ)

/-- The legality context of the coded steps `codes`. -/
abbrev legalContext : LegalContext := ((codes, (codeGone codes, codeRemoved codes)), (n, edges))

theorem cond₀P_iff : cond₀P.run ((t, z, u, v, e, f), legalContext n edges codes) = true ↔
    z = 0 ∧ u = 0 ∧ v = 0 ∧ CodeRemains edges.length codes e ∧
      CodeRemains edges.length codes f ∧ e ≠ f ∧
      CodeJoins edges codes f (codeSrc edges codes e) (codeDst edges codes e) := by
  simp only [cond₀P, andProgram_true, notProgram_true, eqProgram_true, remainsProgram_true,
      joinsProgram_true, srcProgram_run,
    dstProgram_run, zProgram_run, uProgram_run, vProgram_run, eProgram_run, fProgram_run,
        constant_run, CodeRemains, CodeJoins,
    and_assoc, ne_eq]

theorem cond₁P_iff : cond₁P.run ((t, z, u, v, e, f), legalContext n edges codes) = true ↔
    u = 0 ∧ v = 0 ∧ e = 0 ∧ f = 0 ∧ CodeAlive n codes z ∧
      ∀ e' < edges.length, CodeRemains edges.length codes e' →
        codeSrc edges codes e' ≠ z ∧ codeDst edges codes e' ≠ z := by
  simp only [cond₁P, andProgram_true, eqProgram_true, aliveProgram_true, clauseProgram_run,
      zProgram_run, uProgram_run, vProgram_run,
    eProgram_run, fProgram_run, constant_run, clauseAllProgram_run_iff, clause_isolated_iff,
        CodeAlive,
    and_assoc]

theorem cond₂P_iff : cond₂P.run ((t, z, u, v, e, f), legalContext n edges codes) = true ↔
    CodeAlive n codes z ∧ CodeAlive n codes u ∧ CodeAlive n codes v ∧
      CodeRemains edges.length codes e ∧ CodeRemains edges.length codes f ∧
      CodeJoins edges codes e z u ∧ CodeJoins edges codes f z v ∧
      (∀ e' < edges.length, CodeRemains edges.length codes e' →
        (codeSrc edges codes e' = z ∨ codeDst edges codes e' = z) → e' = e ∨ e' = f) ∧
      u ≠ z ∧ v ≠ z ∧ u ≠ v := by
  simp only [cond₂P, andProgram_true, notProgram_true, eqProgram_true, aliveProgram_true,
      remainsProgram_true, joinsProgram_true,
    clauseProgram_run, zProgram_run, uProgram_run, vProgram_run, eProgram_run, fProgram_run,
        clauseAllProgram_run_iff,
    clause_degreeTwo_iff, CodeAlive, CodeRemains, CodeJoins, and_assoc, ne_eq]

theorem legalProgram_run (s : StepCode) :
    legalProgram.run (s, legalContext n edges codes) = decide (CodeLegal n edges codes s) := by
  obtain ⟨t, z, u, v, e, f⟩ := s
  rw [Bool.eq_iff_iff, decide_eq_true_eq, CodeLegal, CodeLegalParts]
  simp only [legalProgram, orProgram_true, andProgram_true, eqProgram_true, tagProgram_run,
      constant_run, cond₀P_iff,
    cond₁P_iff, cond₂P_iff]

end LegalRun

/-! ### One greedy round -/

/-- The data of every round: the vertex count, the edge list and the candidate steps. -/
abbrev RoundContext := ℕ × (List (ℕ × ℕ) × List StepCode)

abbrev RCE : BitEncoding RoundContext := P N (P EL (L S))

/-- The coded steps after one more round, from the steps so far and the round data. -/
def roundStep (p : List StepCode × (ℕ × RoundContext)) : List StepCode :=
  p.1 ++ (p.2.2.2.2.filter fun s =>
    legalProgram.run (s, ((p.1, (codeGone p.1, codeRemoved p.1)), (p.2.2.1, p.2.2.2.1)))).take 1

/-- One greedy round as a program. -/
def roundProgram : Program (List StepCode × (ℕ × RoundContext)) (List StepCode)
    (P (L S) (P N RCE)) (L S) := by
  let IE := P (L S) (P N RCE)
  let codes : Program _ (List StepCode) IE (L S) := projectFirst _ _
  let rc := sndP (projectSecond (L S) (P N RCE))
  let n := fstP rc
  let edges := fstP (sndP rc)
  let cands := sndP (sndP rc)
  let ctx : Program _ LegalContext IE LCE :=
    (codes.fanout ((goneProgram.comp codes).fanout (removedProgram.comp codes))).fanout
      (n.fanout edges)
  let attached := (attachRetainedToFramedList S LCE).comp (cands.fanout ctx)
  let legal := (mapFramedList (projectFirst S LCE)).comp
    ((filterFramedList legalProgram).comp attached)
  let first := (takeFramedList S).comp ((constant IE N 1).fanout legal)
  exact ((appendFramedList S).comp (codes.fanout first)).transport roundStep (by
    rintro ⟨codes, i, n, edges, cands⟩
    simp +zetaDelta only [Program.comp_run, Program.fanout_run, projectFirst_run,
      projectSecond_run, constant_run, appendFramedList_run, takeFramedList_run,
      mapFramedList_run, filterFramedList_run, attachRetainedToFramedList_run, goneProgram_run,
      removedProgram_run, roundStep]
    rw [List.filter_map, List.map_map]
    simp [Function.comp_def])

theorem roundStep_foldl (l : List (ℕ × RoundContext)) :
    ∀ init : List StepCode, ∃ picks : List StepCode,
      l.foldl (fun c x => roundStep (c, x)) init = init ++ picks ∧ picks.length ≤ l.length ∧
        ∀ s ∈ picks, ∃ x ∈ l, s ∈ x.2.2.2 := by
  induction l with
  | nil => intro init; exact ⟨[], by simp, by simp, by simp⟩
  | cons x l ih =>
    intro init
    rw [List.foldl_cons]
    obtain ⟨picks, h, hlen, hmem⟩ := ih (roundStep (init, x))
    set new := (x.2.2.2.filter fun s =>
      legalProgram.run (s, ((init, (codeGone init, codeRemoved init)), (x.2.1, x.2.2.1)))).take 1
    refine ⟨new ++ picks, by rw [h]; simp [roundStep, new], ?_, ?_⟩
    · have : new.length ≤ 1 := by simp [new]
      simp only [List.length_append, List.length_cons]
      omega
    · intro s hs
      rcases List.mem_append.mp hs with hs | hs
      · exact ⟨x, List.mem_cons_self, List.mem_of_mem_filter (List.mem_of_mem_take hs)⟩
      · obtain ⟨y, hy, hsy⟩ := hmem s hs
        exact ⟨y, List.mem_cons_of_mem _ hy, hsy⟩

theorem round_prefixBound :
    IntermediateStateSizeBound (L S) (P N RCE) roundStep (monomialMajorant 4 2) := by
  intro initial entries consumed remaining hsplit
  change (listBitEncoding S).size (consumed.foldl (fun c x => roundStep (c, x)) initial) ≤
    (monomialMajorant 4 2).eval
      ((prodBitEncoding (listBitEncoding S) (listBitEncoding (P N RCE))).size (initial, entries))
  rw [monomialMajorant_eval, prodBitEncoding_size]
  obtain ⟨picks, h, hlen, hmem⟩ := roundStep_foldl consumed initial
  rw [h]
  have happ := listBitEncoding_size_append S initial picks
  have hpick : ∀ s ∈ picks, S.size s ≤ (listBitEncoding (P N RCE)).size entries := by
    intro s hs
    obtain ⟨x, hx, hsx⟩ := hmem s hs
    have hxe : x ∈ entries := by rw [hsplit]; exact List.mem_append_left _ hx
    have h1 := elementSize_le_listBitEncodingSize (P N RCE) hxe
    have h2 := elementSize_le_listBitEncodingSize S hsx
    have h3 : S.size s ≤ (P N RCE).size x := by
      simp only [RCE, P, L, EL, prodBitEncoding_size] at h2 ⊢
      omega
    exact h3.trans h1
  set Y := (listBitEncoding (P N RCE)).size entries
  have hpicks := listBitEncoding_size_le S picks Y hpick
  have hcons : consumed.length ≤ Y := by
    have h1 := length_le_listBitEncodingSize (P N RCE) entries
    have h2 : consumed.length ≤ entries.length := by rw [hsplit]; simp
    omega
  have hl : picks.length * (Y + 1) ≤ Y * (Y + 1) := Nat.mul_le_mul_right _ (by omega)
  nlinarith

/-- The greedy rounds over a list of round data. -/
def roundsProgram : Program (List StepCode × List (ℕ × RoundContext)) (List StepCode)
    (P (L S) (L (P N RCE))) (L S) :=
  threadedListFold (L S) (P N RCE) roundProgram 4 2 round_prefixBound

theorem greedyRound_eq (n : ℕ) (edges : List (ℕ × ℕ)) (codes : List StepCode) (i : ℕ) :
    roundStep (codes, (i, (n, (edges, candidates n edges.length)))) =
      greedyRound n edges codes := by
  simp only [roundStep, greedyRound, legalProgram_run]
  rw [← List.head?_filter]
  cases (candidates n edges.length).filter (fun s => decide (CodeLegal n edges codes s)) with
  | nil => simp
  | cons a t => simp

/-! ### The greedy run -/

/-- The candidate steps as a program, from the lists `0, …, n-1` and `0, …, m-1`. -/
def candidatesProgram : Program (List ℕ × List ℕ) (List StepCode) (P (L N) (L N)) (L S) := by
  let IE := P (L N) (L N)
  let rn : Program _ (List ℕ) IE (L N) := projectFirst _ _
  let rm : Program _ (List ℕ) IE (L N) := projectSecond _ _
  let mm := (cartesianFramedList N N).comp (rm.fanout rm)
  let parCode : Program (ℕ × ℕ) StepCode (P N N) S :=
    let c0 := constant (P N N) N 0
    c0.fanout (c0.fanout (c0.fanout (c0.fanout (Program.identity (P N N)))))
  let isoCode : Program ℕ StepCode N S :=
    let c0 := constant N N 0
    (constant N N 1).fanout ((Program.identity N).fanout (c0.fanout (c0.fanout (c0.fanout c0))))
  let TE := P (P (P N N) N) (P N N)
  let twoCode : Program (((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) StepCode TE S := by
    let a := fstP (fstP (projectFirst (P (P N N) N) (P N N)))
    let b := sndP (fstP (projectFirst (P (P N N) N) (P N N)))
    let c := sndP (projectFirst (P (P N N) N) (P N N))
    let d := projectSecond (P (P N N) N) (P N N)
    exact (constant TE N 2).fanout (a.fanout (b.fanout (c.fanout d)))
  let par := (mapFramedList parCode).comp mm
  let iso := (mapFramedList isoCode).comp rn
  let nnn := (cartesianFramedList (P N N) N).comp
    (((cartesianFramedList N N).comp (rn.fanout rn)).fanout rn)
  let two := (mapFramedList twoCode).comp ((cartesianFramedList (P (P N N) N) (P N N)).comp
    (nnn.fanout mm))
  exact ((appendFramedList S).comp (((appendFramedList S).comp (par.fanout iso)).fanout
      two)).transport
    (fun p => (pairsOf p.2 p.2).map parallelCode ++ p.1.map isolatedCode ++
      (pairsOf (pairsOf (pairsOf p.1 p.1) p.1) (pairsOf p.2 p.2)).map degreeTwoCode) (by
      rintro ⟨rn, rm⟩
      simp +zetaDelta only [Program.comp_run, Program.fanout_run, projectFirst_run,
        projectSecond_run, appendFramedList_run, mapFramedList_run, cartesianFramedList_run]
      rfl)

@[simp] theorem candidatesProgram_run_range (n m : ℕ) :
    candidatesProgram.run (List.range n, List.range m) = candidates n m := rfl

theorem rounds_foldl (n : ℕ) (edges : List (ℕ × ℕ)) (l : List ℕ) :
    ∀ init : List StepCode,
      (l.map fun i => (i, (n, (edges, candidates n edges.length)))).foldl
          (fun c x => roundStep (c, x)) init = (greedyRound n edges)^[l.length] init := by
  induction l with
  | nil => intro init; rfl
  | cons i l ih =>
    intro init
    rw [List.map_cons, List.foldl_cons, greedyRound_eq, ih, List.length_cons,
      Function.iterate_succ_apply]

/-- The greedy run as a program, on the vertex count in unary and the edge list. -/
def greedyRunProgram : Program (ℕ × List (ℕ × ℕ)) (List StepCode) (P unaryNatBitEncoding EL)
    (L S) := by
  let IE := P unaryNatBitEncoding EL
  let rn := unaryRange.comp (projectFirst unaryNatBitEncoding EL)
  let edges : Program _ (List (ℕ × ℕ)) IE EL := projectSecond _ _
  let rm := edgeRangeProgram.comp edges
  let n := (lengthFramedList N).comp rn
  let cands := candidatesProgram.comp (rn.fanout rm)
  let fuel := (appendFramedList N).comp (rn.fanout rm)
  let entries := (attachRetainedToFramedList N RCE).comp
    (fuel.fanout (n.fanout (edges.fanout cands)))
  exact (roundsProgram.comp ((constant IE (L S) []).fanout entries)).transport
    (fun p => greedyRun p.1 p.2) (by
      rintro ⟨n, edges⟩
      simp +zetaDelta only [Program.comp_run, Program.fanout_run, projectFirst_run,
        projectSecond_run, constant_run, roundsProgram,
        attachRetainedToFramedList_run, appendFramedList_run, lengthFramedList_run,
        unaryRange_run, edgeRangeProgram_run, List.length_range, candidatesProgram_run_range]
      exact (rounds_foldl n edges (List.range n ++ List.range edges.length) []).trans (by
        rw [List.length_append, List.length_range, List.length_range]
        rfl))

@[simp] theorem greedyRunProgram_run (n : ℕ) (edges : List (ℕ × ℕ)) :
    greedyRunProgram.run (n, edges) = greedyRun n edges := rfl

/-- **The greedy run is computable in polynomial time**, from the vertex count in unary and
the edge list. -/
theorem greedyRun_polytime :
    PolytimeComputable (P unaryNatBitEncoding EL) (L S) (fun p : ℕ × List (ℕ × ℕ) =>
      greedyRun p.1 p.2) :=
  greedyRunProgram.polytime

/-- **A run of the Euler reduction in polynomial time.** On a plane graph code with a proper
shore assignment and all degrees even, the program returns the code of a run of the Euler
reduction. -/
theorem greedyRunProgram_eulerReduction {g : GraphCode} {hg : g.Valid}
    {side : Fin g.vertices → Bool} (hp : (g.toGraph hg).IsPlane)
    (hs : (g.toGraph hg).ProperSide side) (he : ∀ v, Even (degree (g.toGraph hg) v)) :
    ∃ ss : List (EulerStep (Fin g.vertices) (Fin g.edges.length)),
      greedyRunProgram.run (g.vertices, g.edges) = ss.map EulerStep.code ∧
        FlatState.LegalRun (g.toGraph hg) FlatState.initial ss ∧
        EulerReduction (g.toGraph hg) (FlatState.merges ss) (FlatState.isolates ss) :=
  greedyRun_eulerReduction hp hs he

end

end SymPlGH.Paper.RealHadamard
