module

public import SymPlGH.Even.Direct.OrbitKeysProgPairs

/-!
# The records of the keys of an owner as programs

See Lemma 14.34.

The nodes written by one record of the run steps of an owner, as programs: a block repeated with alternation
(`altRepProgram`), the intervals of copies of a window of the recipe word and their number of copies (`repIvsProgram`, `ivsLenProgram`),
the keys of an isolated interval (`isoLowerProgram`, `isoPartProgram`), each with its run lemma and the growth of its nodes.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.OrbitKeys

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct SymPlGH.Algorithm.Bands
open SymPlGH.Record.Direct.KeyRuns
open SymPlGH.Record.Direct.CompileProg (NB BB cSlB ifProgram ifProgram_run size_le_of_lt_two_pow lt_two_pow_of_size)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run lengthProgram lengthProgram_run natMulProgram natMulProgram_run mapWithProgram mapWithProgram_run
  flatMapWithProgram flatMapWithProgram_run entProgram entProgram_run inProgram inProgram_run eqP eqP_run minP minP_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (addP addP_run subP subP_run appP appP_run singleProgram singleProgram_run getDP
  getDP_run ltP ltP_run leP leP_run)

/-- The encoding of a list of intervals of copies. -/
abbrev RepsB : BitEncoding (List (ℕ × ℕ × ℕ)) := listBitEncoding (prodBitEncoding NB (prodBitEncoding NB NB))

/-- The encoding of new nodes and intervals with a pair. -/
abbrev iLB : BitEncoding ((List KNode × List (ℕ × ℕ × ℕ)) × (ℕ × ℕ)) := prodBitEncoding (prodBitEncoding kNsB RepsB) prB

section Gen

variable {I : Type} {eI : BitEncoding I}

/-! ## A block repeated with alternation -/

/-- **A block repeated `k` times, alternating for an odd code, after `n` nodes**, as a program (`altRepD`). -/
def altRepProgram (n : Program I ℕ eI NB) (d : Program I (List KNode) eI kNsB) (Z : Program I (ℕ × ℕ) eI prB)
    (k : Program I ℕ eI NB) (b lead : Program I Bool eI BB) : Program I (List KNode × (ℕ × ℕ)) eI nPB :=
  let y := pairCatProgram n d (pairFlipProgram (constant eI BB true) Z) Z
  let r := pairRepProgram n (nodesP y) (pairP y) (divTwo.comp k)
  let odd := eqP (subP k (natMulProgram (natProgram 2) (divTwo.comp k))) (natProgram 1)
  ifProgram b (ifProgram odd (ifProgram lead (pairCatProgram n (nodesP r) Z (pairP r))
    (pairCatProgram n (nodesP r) (pairP r) (pairFlipProgram (constant eI BB true) Z))) r) (pairRepProgram n d Z k)

/-- Running the program `altRepProgram n d Z k b lead` on `i` returns `altRepD (n.run i) (d.run i) (Z.run
i) (k.run i) (b.run i) (lead.run i)`. -/
@[simp] theorem altRepProgram_run (n : Program I ℕ eI NB) (d : Program I (List KNode) eI kNsB)
    (Z : Program I (ℕ × ℕ) eI prB) (k : Program I ℕ eI NB) (b lead : Program I Bool eI BB) (i : I) :
    (altRepProgram n d Z k b lead).run i = altRepD (n.run i) (d.run i) (Z.run i) (k.run i) (b.run i) (lead.run i) := by
  have hm : k.run i - 2 * (k.run i / 2) = k.run i % 2 := by omega
  simp only [altRepProgram, ifProgram_run, eqP_run, subP_run, natMulProgram_run, natProgram_run, Program.comp_run, divTwo_run,
    pairCatProgram_run, pairRepProgram_run, nodesP_run, pairP_run, pairFlipProgram_run, constant_run, hm, altRepD, decide_eq_true_eq]

/-! ## Intervals of copies -/

/-- The larger of two numbers, as a program. -/
def maxNP (x y : Program I ℕ eI NB) : Program I ℕ eI NB := ifProgram (leP x y) y x

/-- Running the program `maxNP x y` on `i` returns `max (x.run i) (y.run i)`. -/
@[simp] theorem maxNP_run (x y : Program I ℕ eI NB) (i : I) : (maxNP x y).run i = max (x.run i) (y.run i) := by
  simp only [maxNP, ifProgram_run, leP_run, decide_eq_true_eq, max_def]

/-- A flat map of conditional singletons is a filter map. -/
theorem flatMap_ite_eq_filterMap {α β : Type} (c : α → Prop) [DecidablePred c] (v : α → β) (l : List α) :
    (l.flatMap fun a => if c a then [v a] else []) = l.filterMap fun a => if c a then some (v a) else none := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      by_cases h : c a
      · simp [h, ih]
      · simp [h, ih]

/-- **The intervals of copies of the window `lo ≤ i < hi` of the blocks**, as a program (`repIvs`). -/
def repIvsProgram (blocks : Program I (List (ℕ × ℕ × ℕ)) eI RepsB) (lo hi : Program I ℕ eI NB) :
    Program I (List (ℕ × ℕ × ℕ)) eI RepsB :=
  let E := prodBitEncoding (prodBitEncoding NB (prodBitEncoding NB NB)) eI
  let b : Program _ (ℕ × ℕ × ℕ) E _ := entProgram _
  let b1 : Program _ ℕ E NB := (projectFirst NB _).comp b
  let b2 : Program _ ℕ E NB := (projectFirst NB NB).comp ((projectSecond NB _).comp b)
  let b3 : Program _ ℕ E NB := (projectSecond NB NB).comp ((projectSecond NB _).comp b)
  let mx : Program _ ℕ E NB := maxNP (inProgram lo) b2
  let mn : Program _ ℕ E NB := minP (inProgram hi) (addP b2 b3)
  flatMapWithProgram blocks (ifProgram (ltP mx mn) (singleProgram (b1.fanout ((subP mx b2).fanout (subP mn mx))))
    (constant E RepsB []))

/-- Running the program `repIvsProgram blocks lo hi` on `i` returns `repIvs (blocks.run i) (lo.run i)
(hi.run i)`. -/
@[simp] theorem repIvsProgram_run (blocks : Program I (List (ℕ × ℕ × ℕ)) eI RepsB) (lo hi : Program I ℕ eI NB) (i : I) :
    (repIvsProgram blocks lo hi).run i = repIvs (blocks.run i) (lo.run i) (hi.run i) := by
  simp only [repIvsProgram, flatMapWithProgram_run, ifProgram_run, ltP_run, maxNP_run, minP_run, inProgram_run, addP_run, entProgram_run,
    Program.comp_run, projectFirst_run, projectSecond_run, singleProgram_run, Program.fanout_run, subP_run, constant_run,
    decide_eq_true_eq, repIvs]
  exact flatMap_ite_eq_filterMap _ _ _

/-- **The number of copies of a list of intervals**, as a program (`repLen`). -/
def ivsLenProgram (rl : Program I (List (ℕ × ℕ × ℕ)) eI RepsB) : Program I ℕ eI NB :=
  naturalListSum.comp (mapWithProgram rl ((projectSecond NB NB).comp ((projectSecond NB _).comp (entProgram _))))

/-- Running the program `ivsLenProgram rl` on `i` returns `repLen (rl.run i)`. -/
@[simp] theorem ivsLenProgram_run (rl : Program I (List (ℕ × ℕ × ℕ)) eI RepsB) (i : I) :
    (ivsLenProgram rl).run i = repLen (rl.run i) := by
  simp [ivsLenProgram, repLen]

/-! ## The keys of an isolated interval -/

/-- The nodes of a pair with intervals, the intervals, and the pair. -/
def ilNodesProgram (q : Program I ((List KNode × List (ℕ × ℕ × ℕ)) × (ℕ × ℕ)) eI iLB) : Program I (List KNode) eI kNsB :=
  (projectFirst kNsB RepsB).comp ((projectFirst _ prB).comp q)

/-- The program reading the representatives of an isolated state. -/
def ilRepsProgram (q : Program I ((List KNode × List (ℕ × ℕ × ℕ)) × (ℕ × ℕ)) eI iLB) :
    Program I (List (ℕ × ℕ × ℕ)) eI RepsB :=
  (projectSecond kNsB RepsB).comp ((projectFirst _ prB).comp q)

/-- The program reading the pair of an isolated state. -/
def ilPairProgram (q : Program I ((List KNode × List (ℕ × ℕ × ℕ)) × (ℕ × ℕ)) eI iLB) : Program I (ℕ × ℕ) eI prB :=
  (projectSecond _ prB).comp q

/-- Running the program `ilNodesProgram q` on `i` returns `(q.run i).1.1`. -/
@[simp] theorem ilNodesProgram_run (q : Program I ((List KNode × List (ℕ × ℕ × ℕ)) × (ℕ × ℕ)) eI iLB) (i : I) :
    (ilNodesProgram q).run i = (q.run i).1.1 := by
  simp [ilNodesProgram]

/-- Running the program `ilRepsProgram q` on `i` returns `(q.run i).1.2`. -/
@[simp] theorem ilRepsProgram_run (q : Program I ((List KNode × List (ℕ × ℕ × ℕ)) × (ℕ × ℕ)) eI iLB) (i : I) :
    (ilRepsProgram q).run i = (q.run i).1.2 := by
  simp [ilRepsProgram]

/-- Running the program `ilPairProgram q` on `i` returns `(q.run i).2`. -/
@[simp] theorem ilPairProgram_run (q : Program I ((List KNode × List (ℕ × ℕ × ℕ)) × (ℕ × ℕ)) eI iLB) (i : I) :
    (ilPairProgram q).run i = (q.run i).2 := by
  simp [ilPairProgram]

/-- **The keys of the coordinates `P₀ ≤ μ < P₀ + h`**, as a program (`isoLowerD`). -/
def isoLowerProgram (n R pb L : Program I ℕ eI NB) (blocks : Program I (List (ℕ × ℕ × ℕ)) eI RepsB)
    (d : Program I (List KNode) eI kNsB) (rl : Program I (List (ℕ × ℕ × ℕ)) eI RepsB) (P₀ h : Program I ℕ eI NB) :
    Program I ((List KNode × List (ℕ × ℕ × ℕ)) × (ℕ × ℕ)) eI iLB :=
  let np := minP h (subP L P₀)
  let ivs := repIvsProgram blocks (subP (addP P₀ np) L) (subP (addP P₀ h) L)
  let a := pairSubProgram n d (constant eI prB (0, 1)) (addP pb P₀) np
  let b := pairSubProgram n (nodesP a) (constant eI prB (2, 3)) (addP R (ivsLenProgram rl)) (ivsLenProgram ivs)
  let c := pairCatProgram n (nodesP b) (pairP a) (pairP b)
  ((nodesP c).fanout (appP rl ivs)).fanout (pairP c)

/-- Running the program `isoLowerProgram n R pb L blocks d rl P₀ h` on `i` returns the value of
`isoLowerD` given in the statement. -/
@[simp] theorem isoLowerProgram_run (n R pb L : Program I ℕ eI NB) (blocks : Program I (List (ℕ × ℕ × ℕ)) eI RepsB)
    (d : Program I (List KNode) eI kNsB) (rl : Program I (List (ℕ × ℕ × ℕ)) eI RepsB) (P₀ h : Program I ℕ eI NB)
    (i : I) : (isoLowerProgram n R pb L blocks d rl P₀ h).run i = isoLowerD (n.run i) (R.run i) (pb.run i) (L.run i)
      (blocks.run i) (d.run i) (rl.run i) (P₀.run i) (h.run i) := by
  simp only [isoLowerProgram, Program.fanout_run, nodesP_run, pairP_run, pairCatProgram_run, pairSubProgram_run, appP_run,
    repIvsProgram_run, minP_run, subP_run, addP_run, ivsLenProgram_run, constant_run, isoLowerD]

/-- **The keys of an isolated interval**, as a program (`isoPartD`, the parities of the codes read off `bl`). -/
def isoPartProgram (n R pb L : Program I ℕ eI NB) (blocks : Program I (List (ℕ × ℕ × ℕ)) eI RepsB)
    (bl : Program I (List Bool) eI (listBitEncoding BB)) (d : Program I (List KNode) eI kNsB)
    (rl : Program I (List (ℕ × ℕ × ℕ)) eI RepsB) (P₀ w : Program I ℕ eI NB) (ρ : Program I Bool eI BB)
    (f : Program I ℕ eI NB) : Program I ((List KNode × List (ℕ × ℕ × ℕ)) × (ℕ × ℕ)) eI iLB :=
  let lo := isoLowerProgram n R pb L blocks d rl P₀ (ifProgram ρ (divTwo.comp (addP w (natProgram 1))) w)
  let s := pairSubProgram n (ilNodesProgram lo) (ilPairProgram lo) (natProgram 0) (divTwo.comp w)
  let rv := pairRevProgram n (nodesP s) (pairFlipProgram (getDP f bl false) (pairP s))
  let c := pairCatProgram n (nodesP rv) (ilPairProgram lo) (pairP rv)
  ifProgram ρ (((nodesP c).fanout (ilRepsProgram lo)).fanout (pairP c)) lo

/-- Running the program `isoPartProgram n R pb L blocks bl d rl P₀ w ρ f` on `i` returns the value of
`isoPartD` given in the statement. -/
@[simp] theorem isoPartProgram_run (n R pb L : Program I ℕ eI NB) (blocks : Program I (List (ℕ × ℕ × ℕ)) eI RepsB)
    (bl : Program I (List Bool) eI (listBitEncoding BB)) (d : Program I (List KNode) eI kNsB)
    (rl : Program I (List (ℕ × ℕ × ℕ)) eI RepsB) (P₀ w : Program I ℕ eI NB) (ρ : Program I Bool eI BB)
    (f : Program I ℕ eI NB) (i : I) :
    (isoPartProgram n R pb L blocks bl d rl P₀ w ρ f).run i = isoPartD (n.run i) (R.run i) (pb.run i) (L.run i)
      (blocks.run i) (fun g => (bl.run i).getD g false) (d.run i) (rl.run i) (P₀.run i) (w.run i) (ρ.run i)
      (f.run i) := by
  simp only [isoPartProgram, ifProgram_run, Program.fanout_run, nodesP_run, pairP_run, pairCatProgram_run, pairSubProgram_run,
    pairRevProgram_run, pairFlipProgram_run, getDP_run, ilNodesProgram_run, ilRepsProgram_run, ilPairProgram_run, isoLowerProgram_run, natProgram_run,
    Program.comp_run, divTwo_run, addP_run, isoPartD]

end Gen

end SymPlGH.Record.Direct.OrbitKeys
