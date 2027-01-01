module

public import SymPlGH.Paper.Section14PlusDirTables
public import SymPlGH.Evaluation.Odd.Record.Even.EvenProgramBasics
public import SymPlGH.Even.Direct.Core.CoreListOps
public import SymPlGH.Complexity.Structured.CappedThreadFold
public import SymPlGH.Complexity.Structured.PhysicalMonomialBudget

/-!
# The tables of the recursion along the program, as a program (proof of Lemma 14.36, Lemma 14.37 for a string)

The table of the next node is read off its entry and the tables before it by a program (`dirClientP`, with the run
lemma `dirClientP_run`: it is `dirTableStep`), from programs of the finite tables of the products of the bijections, of
their action on the names, and of the steps of the letters. The tables of all the nodes are obtained by the capped
threaded fold of this step over the entries of the nodes (`dirTablesP`), and a run and a state are read off them at
given codes (`dirQueryP`, `dirQueryP_run`): when the intermediate tables fit the cap, the query is the code of
`stringRun` at the node and the key (`dirQueryP_run_eq`, from `dirTableSteps_good`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Complexity.TM2ThreadedListFold
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run addP addP_run subP subP_run consP consP_run
  singleProgram singleProgram_run appP appP_run isNatProgram isNatProgram_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram
  inProgram_run natProgram natProgram_run natMulProgram natMulProgram_run lengthProgram lengthProgram_run)
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Paper.Decorations

set_option quotPrecheck false
set_option hygiene false

local notation "𝐍" => natBitEncoding
local notation "𝐋" => listBitEncoding natBitEncoding
local notation "𝐋𝐋" => listBitEncoding (listBitEncoding natBitEncoding)
local notation "𝐉" => prodBitEncoding (listBitEncoding natBitEncoding)
  (prodBitEncoding (listBitEncoding (listBitEncoding natBitEncoding)) (listBitEncoding natBitEncoding))

section Client

variable (nG nS nD : ℕ) (mulP actP stepP nextP : Program (List ℕ) ℕ 𝐋 𝐍)

/-- The coordinate `i` of the key. -/
def dirKeyP (i : ℕ) : Program (List ℕ × (List (List ℕ) × List ℕ)) ℕ 𝐉 𝐍 :=
  getDP (natProgram i) (entProgram 𝐋) 0

/-- The coordinate `i` of the entry. -/
def dirEntP (i : ℕ) : Program (List ℕ × (List (List ℕ) × List ℕ)) ℕ 𝐉 𝐍 :=
  getDP (natProgram i) (inProgram (projectSecond 𝐋𝐋 𝐋)) 0

/-- The tables before the node. -/
def dirStP : Program (List ℕ × (List (List ℕ) × List ℕ)) (List (List ℕ)) 𝐉 𝐋𝐋 :=
  inProgram (projectFirst 𝐋𝐋 𝐋)

/-- A table program applied to a list of two numbers. -/
def dirApp2 (P : Program (List ℕ) ℕ 𝐋 𝐍) (x y : Program (List ℕ × (List (List ℕ) × List ℕ)) ℕ 𝐉 𝐍) :
    Program (List ℕ × (List (List ℕ) × List ℕ)) ℕ 𝐉 𝐍 :=
  P.comp (consP x (singleProgram y))

/-- The run read off the tables at a node and a key. -/
def dirLookRunP (Y b a s d : Program (List ℕ × (List (List ℕ) × List ℕ)) ℕ 𝐉 𝐍) :
    Program (List ℕ × (List (List ℕ) × List ℕ)) ℕ 𝐉 𝐍 :=
  getDP (addP (natMulProgram (addP (natMulProgram (addP (natMulProgram b (natProgram nG)) a) (natProgram nS)) s)
      (natProgram nD)) d) (getDP Y dirStP []) 0

/-- The state read off the tables at a node and a key. -/
def dirLookNextP (Y b a s : Program (List ℕ × (List (List ℕ) × List ℕ)) ℕ 𝐉 𝐍) :
    Program (List ℕ × (List (List ℕ) × List ℕ)) ℕ 𝐉 𝐍 :=
  getDP (addP (natProgram (2 * (nG * (nS * nD))))
      (addP (natMulProgram (addP (natMulProgram b (natProgram nG)) a) (natProgram nS)) s)) (getDP Y dirStP []) 0

/-- **The run of the next node at a key** (`valRun`). -/
def dirValRunP : Program (List ℕ × (List (List ℕ) × List ℕ)) ℕ 𝐉 𝐍 :=
  let b := dirKeyP 0
  let a := dirKeyP 1
  let s := dirKeyP 2
  let d := dirKeyP 3
  let a₁ := dirApp2 mulP a (dirEntP 3)
  let a₂ := dirApp2 mulP a (dirEntP 4)
  ifProgram (isNatProgram (dirEntP 0) 1)
    (stepP.comp (consP (dirEntP 1) (consP (dirApp2 actP a (dirEntP 5))
      (consP b (consP s (singleProgram d))))))
    (ifProgram (isNatProgram (dirEntP 0) 2)
      (ifProgram (isNatProgram b 0)
        (dirLookRunP nG nS nD (dirEntP 1) (natProgram 0) a₁ s
          (dirLookRunP nG nS nD (dirEntP 2) (natProgram 0) a₂
            (dirLookNextP nG nS nD (dirEntP 1) (natProgram 0) a₁ s) d))
        (dirLookRunP nG nS nD (dirEntP 2) (natProgram 1) a₂ s
          (dirLookRunP nG nS nD (dirEntP 1) (natProgram 1) a₁
            (dirLookNextP nG nS nD (dirEntP 2) (natProgram 1) a₂ s) d)))
      (ifProgram (isNatProgram (dirEntP 0) 3)
        (dirLookRunP nG nS nD (dirEntP 1) (subP (natProgram 1) b) a₁ s d) d))

/-- **The state at the inside of the next node at a key** (`valNext`). -/
def dirValNextP : Program (List ℕ × (List (List ℕ) × List ℕ)) ℕ 𝐉 𝐍 :=
  let b := dirKeyP 0
  let a := dirKeyP 1
  let s := dirKeyP 2
  let a₁ := dirApp2 mulP a (dirEntP 3)
  let a₂ := dirApp2 mulP a (dirEntP 4)
  ifProgram (isNatProgram (dirEntP 0) 1)
    (nextP.comp (consP (dirEntP 1) (consP (dirApp2 actP a (dirEntP 5)) (consP b (singleProgram s)))))
    (ifProgram (isNatProgram (dirEntP 0) 2)
      (ifProgram (isNatProgram b 0)
        (dirLookNextP nG nS nD (dirEntP 2) (natProgram 0) a₂ (dirLookNextP nG nS nD (dirEntP 1) (natProgram 0) a₁ s))
        (dirLookNextP nG nS nD (dirEntP 1) (natProgram 1) a₁ (dirLookNextP nG nS nD (dirEntP 2) (natProgram 1) a₂ s)))
      (ifProgram (isNatProgram (dirEntP 0) 3)
        (dirLookNextP nG nS nD (dirEntP 1) (subP (natProgram 1) b) a₁ s) s))

/-- **One step as a program**: the table of the next node appended (`dirTableStep`). -/
def dirClientP : Program (List (List ℕ) × List ℕ) (List (List ℕ)) (prodBitEncoding 𝐋𝐋 𝐋) 𝐋𝐋 :=
  appP (projectFirst 𝐋𝐋 𝐋) (singleProgram (appP
    (mapWithProgram (constant _ 𝐋𝐋 (keys4 2 nG nS nD)) (dirValRunP nG nS nD mulP actP stepP))
    (mapWithProgram (constant _ 𝐋𝐋 (keys3 2 nG nS)) (dirValNextP nG nS nD mulP actP nextP))))

set_option maxHeartbeats 1600000 in
/-- **The program of one step computes `dirTableStep`.** -/
theorem dirClientP_run (p : List (List ℕ) × List ℕ) :
    (dirClientP nG nS nD mulP actP stepP nextP).run p = dirTableStep nG nS nD mulP.run actP.run stepP.run nextP.run p := by
  obtain ⟨st, e⟩ := p
  simp only [dirClientP, dirTableStep, nodeTable, appP_run, singleProgram_run, projectFirst_run, mapWithProgram_run,
    constant_run]
  congr 3
  · refine List.map_congr_left (fun k _ => ?_)
    simp only [dirValRunP, valRun, dirLookRunP, dirLookNextP, lookRun, lookNext, runIdx, nextIdx, dirApp2, dirKeyP,
      dirEntP, dirStP, ifProgram_run, isNatProgram_run, getDP_run, addP_run, subP_run, natMulProgram_run,
      natProgram_run, entProgram_run, inProgram_run, projectFirst_run, projectSecond_run, Program.comp_run,
      consP_run, singleProgram_run, decide_eq_true_eq]
  · refine List.map_congr_left (fun k _ => ?_)
    simp only [dirValNextP, valNext, dirLookNextP, lookNext, nextIdx, dirApp2, dirKeyP, dirEntP, dirStP,
      ifProgram_run, isNatProgram_run, getDP_run, addP_run, subP_run, natMulProgram_run, natProgram_run,
      entProgram_run, inProgram_run, projectFirst_run, projectSecond_run, Program.comp_run, consP_run,
      singleProgram_run, decide_eq_true_eq]

end Client

section Fold

variable (nG nS nD : ℕ) (mulP actP stepP nextP : Program (List ℕ) ℕ 𝐋 𝐍) {I : Type} (eI : BitEncoding I)
  (entriesP : Program I (List (List ℕ)) eI 𝐋𝐋) (c dd : ℕ)

/-- **The tables of the nodes as a program**: the capped threaded fold of one step over the entries of the nodes,
from no table, with the cap `c (|x| + 1)^dd`. -/
def dirTablesP : Program I (List (List ℕ)) eI 𝐋𝐋 :=
  let budget := physicalMonomialBudget eI c dd
  let init : Program I (List (List ℕ)) eI 𝐋𝐋 := constant eI 𝐋𝐋 []
  (projectSecond unaryNatBitEncoding 𝐋𝐋).comp
    ((cappedThreadFold 𝐋𝐋 𝐋 (dirClientP nG nS nD mulP actP stepP nextP) []).comp
      ((budget.fanout init).fanout entriesP))

/-- **The program of the tables computes the steps over the entries** when the intermediate tables fit the cap. -/
theorem dirTablesP_run (x : I)
    (hcap : ∀ consumed remaining, entriesP.run x = consumed ++ remaining →
      𝐋𝐋.size (stateAfter (dirClientP nG nS nD mulP actP stepP nextP).run [] consumed) ≤
        c * (eI.size x + 1) ^ dd) :
    (dirTablesP nG nS nD mulP actP stepP nextP eI entriesP c dd).run x =
      dirTableSteps nG nS nD mulP.run actP.run stepP.run nextP.run (entriesP.run x) := by
  have e : (dirTablesP nG nS nD mulP actP stepP nextP eI entriesP c dd).run x =
      ((cappedThreadFold 𝐋𝐋 𝐋 (dirClientP nG nS nD mulP actP stepP nextP) []).run
        ((c * (eI.size x + 1) ^ dd, []), entriesP.run x)).2 := by
    show ((cappedThreadFold 𝐋𝐋 𝐋 (dirClientP nG nS nD mulP actP stepP nextP) []).run
        (((physicalMonomialBudget eI c dd).run x, []), entriesP.run x)).2 = _
    rw [physicalMonomialBudget_run]
  rw [e, cappedThreadFold_run_of_prefixBound _ _ _ _ _ _ _ hcap]
  simp only [foldWords, dirTableSteps, dirClientP_run]

/-- **A run read off the tables at codes given by programs.** -/
def dirQueryP (Y b a s d : Program I ℕ eI 𝐍) : Program I ℕ eI 𝐍 :=
  getDP (addP (natMulProgram (addP (natMulProgram (addP (natMulProgram b (natProgram nG)) a) (natProgram nS)) s)
      (natProgram nD)) d) (getDP Y (dirTablesP nG nS nD mulP actP stepP nextP eI entriesP c dd) []) 0

/-- **The query reads the run off the tables of the nodes.** -/
theorem dirQueryP_run (Y b a s d : Program I ℕ eI 𝐍) (x : I)
    (hcap : ∀ consumed remaining, entriesP.run x = consumed ++ remaining →
      𝐋𝐋.size (stateAfter (dirClientP nG nS nD mulP actP stepP nextP).run [] consumed) ≤
        c * (eI.size x + 1) ^ dd) :
    (dirQueryP nG nS nD mulP actP stepP nextP eI entriesP c dd Y b a s d).run x =
      lookRun nG nS nD (dirTableSteps nG nS nD mulP.run actP.run stepP.run nextP.run (entriesP.run x))
        (Y.run x) (b.run x) (a.run x) (s.run x) (d.run x) := by
  simp only [dirQueryP, getDP_run, addP_run, natMulProgram_run, natProgram_run,
    dirTablesP_run nG nS nD mulP actP stepP nextP eI entriesP c dd x hcap, lookRun, runIdx]

end Fold

/-! ## The query computes the recursion along the program -/

section Spec

variable {nG nS nD nN : ℕ} {mulP actP stepP nextP : Program (List ℕ) ℕ 𝐋 𝐍} {I : Type} {eI : BitEncoding I}
  {entriesP : Program I (List (List ℕ)) eI 𝐋𝐋} {c dd : ℕ}
  {D : RibbonDiagram} {Z G Nm S Δ : Type*} [Group G] [SMul G Nm] {lv : Z → ℕ → G} {nu : ℕ → Z → Nm}
  {next : ℕ × Nm × Bool → S → S} {step : ℕ × Nm × Bool → S → Δ → Δ}
  {encG : G → Fin nG} {encN : Nm → Fin nN} {encS : S → Fin nS} {encD : Δ → Fin nD}

/-- **The query computes the recursion threaded through the letters of a node** (the proof of Lemma 14.37, Rule 2 for a
string, computed along the program): when the programs of the finite tables compute the products, the action on the
names and the steps of the letters at their codes, the entries of the input `x` are those of the first `N` nodes at the
point `z`, the intermediate tables fit the cap, and the programs of the node and the key give the node `Y < N` and the
codes of `b, a, s, d`, the query is the code of `stringRun D lv nu next step b Y a z s d`. -/
theorem dirQueryP_run_eq
    (hmul : ∀ a g : G, mulP.run [(encG a : ℕ), (encG g : ℕ)] = encG (a * g))
    (hact : ∀ (a : G) (x : Nm), actP.run [(encG a : ℕ), (encN x : ℕ)] = encN (a • x))
    (fac : ℕ → ℕ)
    (hstep : ∀ (Y : ℕ) (x : Nm) (b : Bool) (s : S) (d : Δ),
      stepP.run [fac Y, (encN x : ℕ), b.toNat, (encS s : ℕ), (encD d : ℕ)] = encD (step (Y, x, b) s d))
    (hnext : ∀ (Y : ℕ) (x : Nm) (b : Bool) (s : S),
      nextP.run [fac Y, (encN x : ℕ), b.toNat, (encS s : ℕ)] = encS (next (Y, x, b) s))
    (x : I) (z : Z) (N : ℕ) (hent : entriesP.run x = (List.range N).map (nodeEntry D lv nu encG encN fac z))
    (hcap : ∀ consumed remaining, entriesP.run x = consumed ++ remaining →
      𝐋𝐋.size (stateAfter (dirClientP nG nS nD mulP actP stepP nextP).run [] consumed) ≤
        c * (eI.size x + 1) ^ dd)
    (Yp bp ap sp dp : Program I ℕ eI 𝐍) {Y : ℕ} (hY : Y < N) (hYp : Yp.run x = Y) {b : Bool} (hbp : bp.run x = b.toNat)
    {a : G} (hap : ap.run x = encG a) {s : S} (hsp : sp.run x = encS s) {d : Δ} (hdp : dp.run x = encD d) :
    (dirQueryP nG nS nD mulP actP stepP nextP eI entriesP c dd Yp bp ap sp dp).run x =
      encD (stringRun D lv nu next step b Y a z s d) := by
  rw [dirQueryP_run nG nS nD mulP actP stepP nextP eI entriesP c dd Yp bp ap sp dp x hcap, hent, hYp, hbp, hap, hsp,
    hdp]
  obtain ⟨hl, hg⟩ := dirTableSteps_good (D := D) (lv := lv) (nu := nu) (next := next) (step := step) (encG := encG)
    (encN := encN) (encS := encS) (encD := encD) hmul hact fac hstep hnext z N
  exact (hg Y (by rw [hl]; exact hY)).1 b a s d

end Spec

end SymPlGH.Paper.Section14Record
