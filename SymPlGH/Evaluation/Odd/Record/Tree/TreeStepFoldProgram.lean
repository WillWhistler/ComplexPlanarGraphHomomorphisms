module

public import SymPlGH.Evaluation.Odd.Record.Tree.TreeStepFold
public import SymPlGH.Evaluation.Odd.Record.Tree.TreePrintStepProgram
public import SymPlGH.Complexity.Structured.FramedListAttachRetained
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.FramedListCons
public import SymPlGH.Complexity.Structured.FramedListSingleton
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.FramedListSplitAt
public import SymPlGH.Complexity.Structured.ThreadedListFold
public import SymPlGH.Evaluation.Odd.Record.Even.EvenProgramFold

/-!
# The stack reading of the tree steps as a program

Lemmas 12.7, 12.8 and 15.23.

The token step of the stack reading of the steps (`seStep`) is a structured program (`seStepProgram`): a leaf token
pushes its entry (`seLeafProgram`), a composition and a tensor token join the two last entries (`seCompProgram`,
`seTensorProgram`). Every number of the stack gains at most one bit per token and the stack at most a bounded number of
entries of its lists (`seStep_bnd`, `seStep_cnt`), so every intermediate stack is polynomial in the input
(`seStep_prefixBound`), and the reading is a program (`seFoldProgram`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured TreePrint

local notation "NB" => natBitEncoding
local notation "BB" => boolBitEncoding
local notation "TKB" => prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding)
local notation "PB" => prodBitEncoding natBitEncoding natBitEncoding
local notation "DB" => prodBitEncoding natBitEncoding boolBitEncoding
local notation "RB" => listBitEncoding (prodBitEncoding natBitEncoding natBitEncoding)
local notation "WB" => listBitEncoding (prodBitEncoding natBitEncoding boolBitEncoding)
local notation "FB" => listBitEncoding natBitEncoding
local notation "E7" => prodBitEncoding WB FB
local notation "E6" => prodBitEncoding RB E7
local notation "E5" => prodBitEncoding DB E6
local notation "E4" => prodBitEncoding NB E5
local notation "E3" => prodBitEncoding NB E4
local notation "E2" => prodBitEncoding NB E3

/-- The encoding of an entry of the stack reading of the steps. -/
abbrev seEntryBits : BitEncoding SEntry := prodBitEncoding NB E2

/-- The encoding of a stack of the reading of the steps. -/
abbrev seStackBits : BitEncoding (List SEntry) := listBitEncoding seEntryBits

/-! ### Fields of entries as programs -/

section Fields

variable {I : Type} {IE : BitEncoding I} (x : Program I SEntry IE seEntryBits)

/-- The tag of an entry. -/
def pTag : Program I ℕ IE NB := (projectFirst NB E2).comp x
/-- The number of steps of an entry. -/
def pSteps : Program I ℕ IE NB := (projectFirst NB E3).comp ((projectSecond NB E2).comp x)
/-- The number of labels of an entry. -/
def pArity : Program I ℕ IE NB :=
  (projectFirst NB E4).comp ((projectSecond NB E3).comp ((projectSecond NB E2).comp x))
/-- The rest of an entry after its first four fields. -/
def pRest5 : Program I _ IE E5 :=
  (projectSecond NB E5).comp ((projectSecond NB E4).comp ((projectSecond NB E3).comp ((projectSecond NB E2).comp x)))
/-- The layer descriptor of an entry. -/
def pDesc : Program I (ℕ × Bool) IE DB := (projectFirst DB E6).comp (pRest5 x)
/-- The reading steps of the labels of an entry. -/
def pReads : Program I (List (ℕ × ℕ)) IE RB := (projectFirst RB E7).comp ((projectSecond DB E6).comp (pRest5 x))
/-- The windows of an entry. -/
def pWins : Program I (List (ℕ × Bool)) IE WB :=
  (projectFirst WB FB).comp ((projectSecond RB E7).comp ((projectSecond DB E6).comp (pRest5 x)))
/-- The completion steps of the tokens of an entry. -/
def pFins : Program I (List ℕ) IE FB :=
  (projectSecond WB FB).comp ((projectSecond RB E7).comp ((projectSecond DB E6).comp (pRest5 x)))

/-- Running `pTag` reads the tag. -/
@[simp] theorem pTag_run (v : I) : (pTag x).run v = seTag (x.run v) := rfl
/-- Running `pSteps` reads the step count. -/
@[simp] theorem pSteps_run (v : I) : (pSteps x).run v = seSteps (x.run v) := rfl
/-- Running `pArity` reads the arity. -/
@[simp] theorem pArity_run (v : I) : (pArity x).run v = seArity (x.run v) := rfl
/-- Running `pDesc` reads the description. -/
@[simp] theorem pDesc_run (v : I) : (pDesc x).run v = seDesc (x.run v) := rfl
/-- Running `pReads` reads the reads. -/
@[simp] theorem pReads_run (v : I) : (pReads x).run v = seReads (x.run v) := rfl
/-- Running `pWins` reads the windows. -/
@[simp] theorem pWins_run (v : I) : (pWins x).run v = seWins (x.run v) := rfl
/-- Running `pFins` reads the finish steps. -/
@[simp] theorem pFins_run (v : I) : (pFins x).run v = seFins (x.run v) := rfl

/-- An entry from its fields. -/
def mkEntry (tag steps ar ar1 : Program I ℕ IE NB) (desc : Program I (ℕ × Bool) IE DB)
    (reads : Program I (List (ℕ × ℕ)) IE RB) (wins : Program I (List (ℕ × Bool)) IE WB)
    (fins : Program I (List ℕ) IE FB) : Program I SEntry IE seEntryBits :=
  tag.fanout (steps.fanout (ar.fanout (ar1.fanout (desc.fanout (reads.fanout (wins.fanout fins))))))

/-- Running `mkEntry` assembles an entry. -/
@[simp] theorem mkEntry_run (tag steps ar ar1 : Program I ℕ IE NB) (desc : Program I (ℕ × Bool) IE DB)
    (reads : Program I (List (ℕ × ℕ)) IE RB) (wins : Program I (List (ℕ × Bool)) IE WB)
    (fins : Program I (List ℕ) IE FB) (v : I) :
    (mkEntry tag steps ar ar1 desc reads wins fins).run v =
      (tag.run v, steps.run v, ar.run v, ar1.run v, desc.run v, reads.run v, wins.run v, fins.run v) := rfl

end Fields

/-! ### The operations of the step -/

/-- **The parent step of the first label** as a program. -/
def setSrProgram : Program (ℕ × List (ℕ × ℕ)) (List (ℕ × ℕ)) (prodBitEncoding NB RB) RB :=
  let I := prodBitEncoding NB RB
  let v := projectFirst NB RB
  let l := projectSecond NB RB
  let empty := isNat 0 ((lengthFramedList PB).comp l)
  let head := (selectFramedListGetD PB (0, 0)).comp ((constant I NB 0).fanout l)
  let newHead := ((projectFirst NB NB).comp head).fanout v
  let tail := (dropVariableFramedList PB).comp ((constant I NB 1).fanout l)
  ((selectByBool RB).comp (empty.fanout ((constant I RB []).fanout
    ((consFramedList PB).comp (newHead.fanout tail))))).transport (fun p => setSr p.1 p.2) (by
      rintro ⟨v, l⟩
      cases l <;> simp (config := { zetaDelta := true }) [lengthFramedList_run, setSr])

/-- Running `setSrProgram` sets the second read component. -/
@[simp] theorem setSrProgram_run (p : ℕ × List (ℕ × ℕ)) : setSrProgram.run p = setSr p.1 p.2 := rfl

/-- **The reading steps of a label after earlier steps** as a program. -/
def shiftReadProgram : Program ((ℕ × ℕ) × ℕ) (ℕ × ℕ) (prodBitEncoding PB NB) PB :=
  let I := prodBitEncoding PB NB
  let p := projectFirst PB NB
  let dd := projectSecond PB NB
  let p1 := (projectFirst NB NB).comp p
  let p2 := (projectSecond NB NB).comp p
  ((add.comp (p1.fanout dd)).fanout ((selectByBool NB).comp ((isNat 0 p2).fanout
    ((constant I NB 0).fanout (add.comp (p2.fanout dd)))))).transport (fun q => shiftRead q.2 q.1) (by
      rintro ⟨⟨a, b⟩, d⟩
      by_cases hb : b = 0
      · subst hb
        simp (config := { zetaDelta := true }) [shiftRead, add_run]
      · simp (config := { zetaDelta := true }) [shiftRead, add_run, hb])

/-- Running `shiftReadProgram` shifts a read. -/
@[simp] theorem shiftReadProgram_run (q : (ℕ × ℕ) × ℕ) : shiftReadProgram.run q = shiftRead q.2 q.1 := rfl

/-- The pair of a number and `0`. -/
def withZero : Program ((ℕ × ℕ) × ℕ) (ℕ × ℕ) (prodBitEncoding PB NB) PB :=
  (projectSecond PB NB).fanout (constant _ NB 0)

/-- **The entry of a leaf token** as a program. -/
def seLeafProgram : Program ExprToken SEntry TKB seEntryBits :=
  let tag := projectFirst NB (listBitEncoding NB)
  let len := (lengthFramedList NB).comp (projectSecond NB (listBitEncoding NB))
  let c := fun (n : ℕ) => constant TKB NB n
  let idE := mkEntry (c 1) (c 0) (c 1) (c 0) (len.fanout (constant TKB BB false)) (constant TKB RB [(0, 0)])
    (constant TKB WB []) (constant TKB FB [0])
  let cE := constant TKB seEntryBits (0, 1, 1, 0, (0, false), [(0, 0)], [(0, false)], [1])
  let rE := constant TKB seEntryBits (2, 1, 2, 0, (0, true), [(0, 0), (0, 0)], [(0, true)], [1])
  ((selectByBool seEntryBits).comp ((isNat 0 tag).fanout (cE.fanout ((selectByBool seEntryBits).comp
    ((isNat 2 tag).fanout (rE.fanout idE)))))).transport seLeaf (by
      rintro ⟨t, w⟩
      by_cases h0 : t = 0
      · subst h0
        simp (config := { zetaDelta := true }) [seLeaf]
      · by_cases h2 : t = 2
        · subst h2
          simp (config := { zetaDelta := true }) [seLeaf]
        · simp (config := { zetaDelta := true }) [seLeaf, h0, h2, lengthFramedList_run])

/-- Running `seLeafProgram` computes the leaf entry. -/
@[simp] theorem seLeafProgram_run (t : ExprToken) : seLeafProgram.run t = seLeaf t := rfl

local notation "PEB" => prodBitEncoding seEntryBits seEntryBits

/-- **The entry of a composition** as a program. -/
def seCompProgram : Program (SEntry × SEntry) SEntry PEB seEntryBits :=
  let s := projectFirst seEntryBits seEntryBits
  let L := projectSecond seEntryBits seEntryBits
  let c := fun (n : ℕ) => constant PEB NB n
  let st := pSteps s
  let st1 := add.comp (st.fanout (c 1))
  let ar := add.comp ((add.comp ((c 1).fanout (pArity s))).fanout (pArity L))
  let headR := st.fanout (c 0)
  let sReads := setSrProgram.comp (st1.fanout (pReads s))
  let lReads := (mapFramedList ((projectSecond PB NB).fanout (constant (prodBitEncoding PB NB) NB 0))).comp
    ((attachRetainedToFramedList PB NB).comp ((pReads L).fanout st))
  let reads := (consFramedList PB).comp (headR.fanout ((appendFramedList PB).comp (sReads.fanout lReads)))
  let wins := (appendFramedList DB).comp ((pWins s).fanout ((singletonFramedList DB).comp (pDesc L)))
  let lFins := (mapFramedList (projectSecond NB NB)).comp
    ((attachRetainedToFramedList NB NB).comp ((pFins L).fanout st1))
  let fins := (appendFramedList NB).comp (((appendFramedList NB).comp ((pFins s).fanout lFins)).fanout
    ((singletonFramedList NB).comp st1))
  (mkEntry (c 3) st1 ar (pArity s) ((c 0).fanout (constant PEB BB false)) reads wins fins).transport
    (fun p => seComp p.1 p.2) (by
      rintro ⟨s, L⟩
      simp (config := { zetaDelta := true }) [seComp, add_run, appendFramedList_run, singletonFramedList_run,
        List.map_map, Function.comp_def, seSteps, seArity, seReads, seWins, seDesc, seFins])

/-- Running `seCompProgram` computes the composite entry. -/
@[simp] theorem seCompProgram_run (p : SEntry × SEntry) : seCompProgram.run p = seComp p.1 p.2 := rfl

/-- **The entry of a tensor product** as a program. -/
def seTensorProgram : Program (SEntry × SEntry) SEntry PEB seEntryBits :=
  let f := projectFirst seEntryBits seEntryBits
  let g := projectSecond seEntryBits seEntryBits
  let c := fun (n : ℕ) => constant PEB NB n
  let sg := pSteps g
  let chk := add.comp (sg.fanout (pSteps f))
  let chk1 := add.comp (chk.fanout (c 1))
  let ar := add.comp ((add.comp ((c 1).fanout (pArity f))).fanout (pArity g))
  let descId := (((projectFirst NB BB).comp (pDesc f))).fanout (isNat 2 (pTag g))
  let desc := (selectByBool DB).comp ((isNat 1 (pTag f)).fanout (descId.fanout (pDesc f)))
  let headR := chk.fanout (c 0)
  let fShift := (mapFramedList shiftReadProgram).comp
    ((attachRetainedToFramedList PB NB).comp ((pReads f).fanout sg))
  let fReads := setSrProgram.comp (chk1.fanout fShift)
  let gReads := setSrProgram.comp (chk1.fanout (pReads g))
  let reads := (consFramedList PB).comp (headR.fanout ((appendFramedList PB).comp (fReads.fanout gReads)))
  let wins := (appendFramedList DB).comp (((appendFramedList DB).comp ((pWins g).fanout (pWins f))).fanout
    (constant PEB WB [(0, false)]))
  let fFins := (mapFramedList add).comp ((attachRetainedToFramedList NB NB).comp ((pFins f).fanout sg))
  let fins := (appendFramedList NB).comp (((appendFramedList NB).comp (fFins.fanout (pFins g))).fanout
    ((singletonFramedList NB).comp chk1))
  (mkEntry (c 4) chk1 ar (pArity f) desc reads wins fins).transport (fun p => seTensor p.1 p.2) (by
    rintro ⟨f, g⟩
    simp (config := { zetaDelta := true }) [seTensor, add_run, appendFramedList_run, singletonFramedList_run,
      List.map_map, Function.comp_def, seSteps, seArity, seReads, seWins, seDesc, seFins, seTag]
    by_cases h : f.1 = 1
    · simp only [h, decide_true, ↓reduceIte, Prod.mk.injEq, true_and]
      exact decide_eq_decide.mpr Iff.rfl
    · simp [h])

/-- Running `seTensorProgram` computes the tensor entry. -/
@[simp] theorem seTensorProgram_run (p : SEntry × SEntry) : seTensorProgram.run p = seTensor p.1 p.2 := rfl

/-- **One token of the stack reading of the steps** as a program. -/
def seStepProgram : Program (List SEntry × ExprToken) (List SEntry) (prodBitEncoding seStackBits TKB) seStackBits :=
  let I := prodBitEncoding seStackBits TKB
  let st := projectFirst seStackBits TKB
  let tok := projectSecond seStackBits TKB
  let tag := (projectFirst NB (listBitEncoding NB)).comp tok
  let top := (selectFramedListGetD seEntryBits sdflt).comp ((constant I NB 0).fanout st)
  let below := (selectFramedListGetD seEntryBits sdflt).comp ((constant I NB 1).fanout st)
  let rest := (dropVariableFramedList seEntryBits).comp ((constant I NB 2).fanout st)
  let compRes := (consFramedList seEntryBits).comp ((seCompProgram.comp (below.fanout top)).fanout rest)
  let tensRes := (consFramedList seEntryBits).comp ((seTensorProgram.comp (below.fanout top)).fanout rest)
  let leafRes := (consFramedList seEntryBits).comp ((seLeafProgram.comp tok).fanout st)
  ((selectByBool seStackBits).comp ((isNat 3 tag).fanout (compRes.fanout ((selectByBool seStackBits).comp
    ((isNat 4 tag).fanout (tensRes.fanout leafRes)))))).transport seStep (by
      rintro ⟨st, t, w⟩
      by_cases h3 : t = 3
      · subst h3
        simp (config := { zetaDelta := true }) [seStep]
      · by_cases h4 : t = 4
        · subst h4
          simp (config := { zetaDelta := true }) [seStep]
        · simp (config := { zetaDelta := true }) [seStep, h3, h4])

/-- Running `seStepProgram` performs the step. -/
@[simp] theorem seStepProgram_run (p : List SEntry × ExprToken) : seStepProgram.run p = seStep p := rfl

/-! ### The size of the stack -/

/-- **Every number of an entry is below `2 ^ b`.** -/
def NumsBelow (b : ℕ) (E : SEntry) : Prop :=
  seTag E < 2 ^ b ∧ seSteps E < 2 ^ b ∧ seArity E < 2 ^ b ∧ seArity1 E < 2 ^ b ∧ (seDesc E).1 < 2 ^ b ∧
    (∀ x ∈ seReads E, x.1 < 2 ^ b ∧ x.2 < 2 ^ b) ∧ (∀ w ∈ seWins E, w.1 < 2 ^ b) ∧ ∀ f ∈ seFins E, f < 2 ^ b

/-- The number of entries of the lists of an entry, and one. -/
def cntE (E : SEntry) : ℕ := (seReads E).length + (seWins E).length + (seFins E).length + 1

/-- The number bound on entries is monotone. -/
theorem numsBelow_mono {b b' : ℕ} (h : b ≤ b') {E : SEntry} (hE : NumsBelow b E) : NumsBelow b' E := by
  have hp : 2 ^ b ≤ 2 ^ b' := Nat.pow_le_pow_right (by omega) h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hE
  exact ⟨by omega, by omega, by omega, by omega, by omega, fun x hx => ⟨by have := (h6 x hx).1; omega,
    by have := (h6 x hx).2; omega⟩, fun w hw => by have := h7 w hw; omega, fun f hf => by have := h8 f hf; omega⟩

/-- The default entry satisfies every number bound. -/
theorem numsBelow_sdflt (b : ℕ) : NumsBelow b sdflt := by
  have := Nat.one_le_two_pow (n := b)
  simp [NumsBelow, sdflt, seTag, seSteps, seArity, seArity1, seDesc, seReads, seWins, seFins]

/-- A leaf entry satisfies the number bound of its token. -/
theorem numsBelow_seLeaf {b : ℕ} (hb : 2 ≤ b) (t : ExprToken) (ht : t.2.length < 2 ^ b) :
    NumsBelow b (seLeaf t) := by
  have h4 : 4 ≤ 2 ^ b := by
    calc 4 = 2 ^ 2 := rfl
      _ ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) hb
  unfold seLeaf
  split_ifs <;> simp [NumsBelow, seTag, seSteps, seArity, seArity1, seDesc, seReads, seWins, seFins] <;> omega

/-- Setting a component below `B` keeps reads below `B`. -/
theorem mem_setSr_lt {v B : ℕ} {l : List (ℕ × ℕ)} (hv : v < B) (hl : ∀ x ∈ l, x.1 < B ∧ x.2 < B) :
    ∀ x ∈ setSr v l, x.1 < B ∧ x.2 < B := by
  intro x hx
  rcases mem_setSr hx with hx | ⟨y, hy, rfl⟩
  · exact hl x (List.mem_of_mem_tail hx)
  · exact ⟨(hl y hy).1, hv⟩

/-- A composite entry raises the number bound by one. -/
theorem numsBelow_seComp {b : ℕ} (hb : 2 ≤ b) {s L : SEntry} (hs : NumsBelow b s) (hL : NumsBelow b L) :
    NumsBelow (b + 1) (seComp s L) := by
  have hpow : 2 ^ (b + 1) = 2 * 2 ^ b := by rw [pow_succ]; ring
  have h4 : 4 ≤ 2 ^ b := by
    calc 4 = 2 ^ 2 := rfl
      _ ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) hb
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8⟩ := hs
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8⟩ := hL
  refine ⟨show 3 < 2 ^ (b + 1) by omega, show seSteps s + 1 < 2 ^ (b + 1) by omega,
    show 1 + seArity s + seArity L < 2 ^ (b + 1) by omega, show seArity s < 2 ^ (b + 1) by omega,
    show 0 < 2 ^ (b + 1) by omega, ?_, ?_, ?_⟩
  · intro x hx
    rw [seReads_seComp, List.mem_cons, List.mem_append] at hx
    rcases hx with rfl | hx | hx
    · simp only
      omega
    · have := mem_setSr_lt (B := 2 ^ (b + 1)) (v := seSteps s + 1) (by omega)
        (fun y hy => ⟨by have := (s6 y hy).1; omega, by have := (s6 y hy).2; omega⟩) x hx
      exact this
    · obtain ⟨_, -, rfl⟩ := List.mem_map.mp hx
      simp only
      omega
  · intro w hw
    rw [seWins_seComp, List.mem_append, List.mem_singleton] at hw
    rcases hw with hw | rfl
    · have := s7 w hw
      omega
    · omega
  · intro f hf
    rw [seFins_seComp, List.mem_append, List.mem_append, List.mem_singleton] at hf
    rcases hf with (hf | hf) | rfl
    · have := s8 f hf
      omega
    · obtain ⟨_, -, rfl⟩ := List.mem_map.mp hf
      omega
    · omega

/-- A tensor entry raises the number bound by one. -/
theorem numsBelow_seTensor {b : ℕ} (hb : 2 ≤ b) {f g : SEntry} (hf : NumsBelow b f) (hg : NumsBelow b g) :
    NumsBelow (b + 1) (seTensor f g) := by
  have hpow : 2 ^ (b + 1) = 2 * 2 ^ b := by rw [pow_succ]; ring
  have h4 : 4 ≤ 2 ^ b := by
    calc 4 = 2 ^ 2 := rfl
      _ ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) hb
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ := hf
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := hg
  refine ⟨show 4 < 2 ^ (b + 1) by omega, show seSteps g + seSteps f + 1 < 2 ^ (b + 1) by omega,
    show 1 + seArity f + seArity g < 2 ^ (b + 1) by omega, show seArity f < 2 ^ (b + 1) by omega, ?_, ?_, ?_, ?_⟩
  · show (if seTag f = 1 then ((seDesc f).1, decide (seTag g = 2)) else seDesc f).1 < 2 ^ (b + 1)
    split_ifs <;> (try simp only) <;> omega
  · intro x hx
    rw [seReads_seTensor, List.mem_cons, List.mem_append] at hx
    rcases hx with rfl | hx | hx
    · simp only
      omega
    · refine mem_setSr_lt (B := 2 ^ (b + 1)) (by omega) (fun y hy => ?_) x hx
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
      have := f6 z hz
      unfold shiftRead
      split_ifs <;> simp only <;> omega
    · refine mem_setSr_lt (B := 2 ^ (b + 1)) (by omega)
        (fun y hy => ⟨by have := (g6 y hy).1; omega, by have := (g6 y hy).2; omega⟩) x hx
  · intro w hw
    rw [seWins_seTensor, List.mem_append, List.mem_append, List.mem_singleton] at hw
    rcases hw with (hw | hw) | rfl
    · have := g7 w hw
      omega
    · have := f7 w hw
      omega
    · simp only
      omega
  · intro x hx
    rw [seFins_seTensor, List.mem_append, List.mem_append, List.mem_singleton] at hx
    rcases hx with (hx | hx) | rfl
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      have := f8 y hy
      omega
    · have := g8 x hx
      omega
    · omega

/-- The count of a composite entry is at most the sum plus two. -/
theorem cntE_seComp (s L : SEntry) : cntE (seComp s L) ≤ cntE s + cntE L + 2 := by
  unfold cntE
  rw [seReads_seComp, seWins_seComp, seFins_seComp]
  simp only [List.length_cons, List.length_append, length_setSr, List.length_map, List.length_nil]
  omega

/-- The count of a tensor entry is at most the sum plus two. -/
theorem cntE_seTensor (f g : SEntry) : cntE (seTensor f g) ≤ cntE f + cntE g + 2 := by
  unfold cntE
  rw [seReads_seTensor, seWins_seTensor, seFins_seTensor]
  simp only [List.length_cons, List.length_append, length_setSr, List.length_map, List.length_nil]
  omega

/-- The count of a leaf entry is at most five. -/
theorem cntE_seLeaf (t : ExprToken) : cntE (seLeaf t) ≤ 5 := by
  unfold seLeaf
  split_ifs <;> simp [cntE, seReads, seWins, seFins]

/-- The sum of the counts of a stack. -/
def cntS (st : List SEntry) : ℕ := (st.map cntE).sum

/-- Popping two entries increases the stack count by at most two. -/
theorem cntS_pop (st : List SEntry) :
    cntE (st[1]?.getD sdflt) + cntE (st[0]?.getD sdflt) + cntS (st.drop 2) ≤ cntS st + 2 := by
  rcases st with _ | ⟨a, _ | ⟨b, rest⟩⟩
  · simp [cntS, cntE, sdflt, seReads, seWins, seFins]
  · simp [cntS, cntE, sdflt, seReads, seWins, seFins]
    omega
  · simp [cntS]
    omega

/-- **One token of the stack reading** keeps every number below one more bit and adds at most five to the counts. -/
theorem seStep_bnd {b : ℕ} (hb : 2 ≤ b) (st : List SEntry) (t : ExprToken) (hst : ∀ E ∈ st, NumsBelow b E)
    (ht : t.2.length < 2 ^ b) :
    (∀ E ∈ seStep (st, t), NumsBelow (b + 1) E) ∧ cntS (seStep (st, t)) ≤ cntS st + 5 := by
  have hget : ∀ i : ℕ, NumsBelow b (st[i]?.getD sdflt) := by
    intro i
    rcases h : st[i]? with _ | E
    · exact numsBelow_sdflt b
    · exact hst E (List.mem_of_getElem? h)
  have hdrop : ∀ E ∈ st.drop 2, NumsBelow (b + 1) E :=
    fun E hE => numsBelow_mono (Nat.le_succ b) (hst E (List.mem_of_mem_drop hE))
  have hpop := cntS_pop st
  unfold seStep
  split_ifs with h3 h4
  · refine ⟨fun E hE => ?_, ?_⟩
    · rcases List.mem_cons.mp hE with rfl | hE
      · exact numsBelow_seComp hb (hget 1) (hget 0)
      · exact hdrop E hE
    · have := cntE_seComp (st[1]?.getD sdflt) (st[0]?.getD sdflt)
      simp only [cntS, List.map_cons, List.sum_cons] at hpop ⊢
      omega
  · refine ⟨fun E hE => ?_, ?_⟩
    · rcases List.mem_cons.mp hE with rfl | hE
      · exact numsBelow_seTensor hb (hget 1) (hget 0)
      · exact hdrop E hE
    · have := cntE_seTensor (st[1]?.getD sdflt) (st[0]?.getD sdflt)
      simp only [cntS, List.map_cons, List.sum_cons] at hpop ⊢
      omega
  · refine ⟨fun E hE => ?_, ?_⟩
    · rcases List.mem_cons.mp hE with rfl | hE
      · exact numsBelow_mono (Nat.le_succ b) (numsBelow_seLeaf hb t ht)
      · exact numsBelow_mono (Nat.le_succ b) (hst E hE)
    · have := cntE_seLeaf t
      simp only [cntS, List.map_cons, List.sum_cons]
      omega

/-- **The stack after a word of tokens**: every number below one more bit per token, at most five more counts per
token. -/
theorem foldl_seStep_bnd {b : ℕ} (hb : 2 ≤ b) : ∀ (consumed : List ExprToken) (st : List SEntry),
    (∀ E ∈ st, NumsBelow b E) → (∀ t ∈ consumed, t.2.length < 2 ^ b) →
    (∀ E ∈ consumed.foldl (fun s t => seStep (s, t)) st, NumsBelow (b + consumed.length) E) ∧
      cntS (consumed.foldl (fun s t => seStep (s, t)) st) ≤ cntS st + 5 * consumed.length
  | [], st, hst, _ => ⟨by simpa using hst, by simp⟩
  | t :: consumed, st, hst, ht => by
    obtain ⟨h1, h2⟩ := seStep_bnd hb st t hst (ht t List.mem_cons_self)
    have hpow : 2 ^ b ≤ 2 ^ (b + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ b)
    obtain ⟨h3, h4⟩ := foldl_seStep_bnd (b := b + 1) (by omega) consumed _ h1
      (fun t' ht' => lt_of_lt_of_le (ht t' (List.mem_cons_of_mem _ ht')) hpow)
    simp only [List.foldl_cons, List.length_cons]
    refine ⟨fun E hE => ?_, by omega⟩
    have := h3 E hE
    rwa [show b + 1 + consumed.length = b + (consumed.length + 1) by omega] at this

/-- A natural below `2 ^ b` has size at most `b`. -/
theorem natSize_le_of_lt {x b : ℕ} (h : x < 2 ^ b) : natBitEncoding.size x ≤ b := by
  rw [natBitEncoding_size_eq_natSize]
  exact Nat.size_le.mpr h

/-- **The size of an entry** is at most a constant times its counts times its bits. -/
theorem seEntry_size_le {b : ℕ} {E : SEntry} (hE : NumsBelow b E) :
    seEntryBits.size E ≤ 20 * cntE E * (b + 2) := by
  obtain ⟨tag, steps, ar, ar1, ⟨d1, d2⟩, reads, wins, fins⟩ := E
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hE
  simp only [seTag, seSteps, seArity, seArity1, seDesc, seReads, seWins, seFins] at h1 h2 h3 h4 h5 h6 h7 h8
  have hr := listBitEncoding_size_le (prodBitEncoding NB NB) reads (3 * b + 1) fun x hx => by
    have := natSize_le_of_lt (h6 x hx).1
    have := natSize_le_of_lt (h6 x hx).2
    simp only [prodBitEncoding_size]
    omega
  have hw := listBitEncoding_size_le (prodBitEncoding NB BB) wins (2 * b + 2) fun w hw => by
    have := natSize_le_of_lt (h7 w hw)
    simp only [prodBitEncoding_size, boolBitEncoding_size]
    omega
  have hf := listBitEncoding_size_le NB fins b fun f hf => natSize_le_of_lt (h8 f hf)
  have e1 := natSize_le_of_lt h1
  have e2 := natSize_le_of_lt h2
  have e3 := natSize_le_of_lt h3
  have e4 := natSize_le_of_lt h4
  have e5 := natSize_le_of_lt h5
  simp only [seEntryBits, prodBitEncoding_size, boolBitEncoding_size]
  unfold cntE
  simp only [seReads, seWins, seFins]
  nlinarith

/-- **The size of a stack** is at most a constant times its counts times its bits. -/
theorem seStack_size_le {b : ℕ} : ∀ (st : List SEntry), (∀ E ∈ st, NumsBelow b E) →
    seStackBits.size st ≤ 42 * (cntS st + 1) * (b + 2)
  | [], _ => by simp [listBitEncoding_size, listEncodingTokenCount, cntS]; nlinarith
  | E :: st, h => by
    have h1 := seEntry_size_le (h E List.mem_cons_self)
    have h2 := seStack_size_le st fun E' hE' => h E' (List.mem_cons_of_mem _ hE')
    have hc : 1 ≤ cntE E := by unfold cntE; omega
    simp only [listBitEncoding_size, listEncodingTokenCount, cntS, List.map_cons, List.sum_cons] at h2 ⊢
    nlinarith

/-- The list length of a token is at most the size of the tokens. -/
theorem length_le_tokens_size {t : ExprToken} {toks : List ExprToken} (ht : t ∈ toks) :
    t.2.length ≤ tokensBits.size toks := by
  have h1 := elementSize_le_listBitEncodingSize TKB ht
  have h2 := length_le_listBitEncodingSize NB t.2
  change _ ≤ (listBitEncoding TKB).size toks
  simp only [prodBitEncoding_size] at h1
  omega

/-- **Every intermediate stack of the reading of a word of tokens is polynomial in the input.** -/
theorem seStep_prefixBound (toks : List ExprToken) : ∀ consumed remaining, toks = consumed ++ remaining →
    seStackBits.size (SymPlGH.Complexity.TM2ThreadedListFold.stateAfter seStepProgram.run [] consumed) ≤
      840 * ((prodBitEncoding seStackBits (listBitEncoding TKB)).size ([], toks) + 1) ^ 2 := by
  intro consumed remaining hsplit
  set s := (prodBitEncoding seStackBits (listBitEncoding TKB)).size ([], toks) with hs
  have hts : tokensBits.size toks ≤ s := by
    rw [hs, prodBitEncoding_size]
    change _ ≤ 2 * seStackBits.size [] + 1 + tokensBits.size toks
    omega
  have hlen : consumed.length ≤ s := by
    have := length_le_listBitEncodingSize TKB toks
    have hl : consumed.length ≤ toks.length := by rw [hsplit]; simp
    change consumed.length ≤ s
    have : toks.length ≤ tokensBits.size toks := this
    omega
  have hpay : ∀ t ∈ consumed, t.2.length < 2 ^ (s + 2) := by
    intro t ht
    have h1 := length_le_tokens_size (toks := toks) (by rw [hsplit]; exact List.mem_append_left _ ht)
    have h2 : s + 2 < 2 ^ (s + 2) := Nat.lt_two_pow_self
    omega
  obtain ⟨hn, hc⟩ := foldl_seStep_bnd (b := s + 2) (by omega) consumed [] (by simp) hpay
  change seStackBits.size (consumed.foldl (fun st t => seStepProgram.run (st, t)) []) ≤ _
  simp only [seStepProgram_run]
  have := seStack_size_le _ hn
  simp only [cntS, List.map_nil, List.sum_nil] at hc
  have h3 : cntS (consumed.foldl (fun s t => seStep (s, t)) []) + 1 ≤ 5 * (s + 1) := by
    simp only [cntS] at hc ⊢
    omega
  have h4 : s + 2 + consumed.length + 2 ≤ 4 * (s + 1) := by omega
  calc seStackBits.size (consumed.foldl (fun s t => seStep (s, t)) [])
      ≤ 42 * (cntS (consumed.foldl (fun s t => seStep (s, t)) []) + 1) * (s + 2 + consumed.length + 2) := this
    _ ≤ 42 * (5 * (s + 1)) * (4 * (s + 1)) := Nat.mul_le_mul (Nat.mul_le_mul_left _ h3) h4
    _ = 840 * (s + 1) ^ 2 := by ring

/-- **The entry of a token word**: the stack reading from the empty stack, then the top entry. -/
def seFoldProgram : Program (List ExprToken) SEntry tokensBits seEntryBits :=
  (selectFramedListGetD seEntryBits sdflt).comp ((constant tokensBits NB 0).fanout
    ((EvenProg.boundedFold seStackBits TKB seStepProgram [] 840 2).comp
      ((constant tokensBits seStackBits []).fanout (Program.identity tokensBits))))

/-- Running `seFoldProgram` folds the step over the tokens. -/
theorem seFoldProgram_run (toks : List ExprToken) :
    seFoldProgram.run toks = (toks.foldl (fun s t => seStep (s, t)) [])[0]?.getD sdflt := by
  have h := EvenProg.boundedFold_run seStackBits TKB seStepProgram [] 840 2 [] toks (seStep_prefixBound toks)
  change (selectFramedListGetD seEntryBits sdflt).run (0, (EvenProg.boundedFold seStackBits TKB seStepProgram [] 840
    2).run ([], toks)) = _
  rw [h, selectFramedListGetD_run]
  rfl

/-- **The entry of the token word of an expression is its entry.** -/
theorem seFoldProgram_tokens {n : ℕ} {S : CouponSignature n} {u v : List (Fin n)} (e : Expr S u v) :
    seFoldProgram.run e.tokens = seOf e := by
  rw [seFoldProgram_run]
  have h := foldl_seStep e [] []
  rw [List.append_nil] at h
  rw [h]
  rfl

end SymPlGH.Evaluation.Odd.Record
