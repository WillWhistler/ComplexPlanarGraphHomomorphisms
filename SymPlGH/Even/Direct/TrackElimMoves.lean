module

public import SymPlGH.Even.Direct.TrackElimFolds
public import SymPlGH.Even.Direct.Core.CoreListOps
public import SymPlGH.Even.Direct.Core.CoreFuseSplitProg
public import SymPlGH.Even.Direct.Compile.CompileProgramWindowsFold
public import SymPlGH.Complexity.Structured.OptionSome
public import SymPlGH.Complexity.Structured.FramedListFilter
public import SymPlGH.Complexity.Structured.FramedOptionCompact

/-!
# The moves of the tracking elimination as programs

Lemmas 14.34 and 14.37 (Section 12): the terms, the origins of the keys and the member
reads written by the tracking elimination are printed by their tokens (`mulAccProgram`, `invAccProgram`, `varAccProgram`, `shiftAccProgram`,
`rotCupProgram`, `rotCapProgram`, `ribCapProgram`, `shiftKeyProgram`, `atReadProgram`, `ratioReadProgram`, `shiftReadP`); the top label of a token list is
the threaded fold of the stack pass (`rootTermProgram`, run `rootTermT`), and the numbers of word nodes and of variables are
counts of tokens (`wordCountProgram`, `varCountProgram`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct.CompileProg (NB BB PB RB TB ifProgram ifProgram_run andP andP_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run natProgram natProgram_run lengthProgram
  lengthProgram_run takeP takeP_run dropP dropP_run enumProgram enumProgram_run lookupDP lookupDP_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run isNatProgram isNatProgram_run appP appP_run singleProgram singleProgram_run
  consP consP_run addP addP_run subP subP_run leP leP_run optMapProgram optMapProgram_run)

namespace CutGraph

section Generic

variable {I : Type} {eI : BitEncoding I}

/-- The first component of a pair computed from the input. -/
def fstK {A B : Type} {eA : BitEncoding A} {eB : BitEncoding B} (p : Program I (A × B) eI (prodBitEncoding eA eB)) :
    Program I A eI eA := (projectFirst eA eB).comp p

/-- The second component of a pair computed from the input. -/
def sndK {A B : Type} {eA : BitEncoding A} {eB : BitEncoding B} (p : Program I (A × B) eI (prodBitEncoding eA eB)) :
    Program I B eI eB := (projectSecond eA eB).comp p

/-- Running the program `fstK p` on `i` returns `(p.run i).1`. -/
@[simp] theorem fstK_run {A B : Type} {eA : BitEncoding A} {eB : BitEncoding B}
    (p : Program I (A × B) eI (prodBitEncoding eA eB)) (i : I) : (fstK p).run i = (p.run i).1 := rfl

/-- Running the program `sndK p` on `i` returns `(p.run i).2`. -/
@[simp] theorem sndK_run {A B : Type} {eA : BitEncoding A} {eB : BitEncoding B}
    (p : Program I (A × B) eI (prodBitEncoding eA eB)) (i : I) : (sndK p).run i = (p.run i).2 := rfl

/-- The input itself. -/
abbrev idK : Program I I eI eI := Program.identity eI

/-! ## Group terms -/

/-- The tokens of a group term computed from the input (the same bits). -/
def accToksProgram (a : Program I AccTerm eI accTermBits) : Program I (List (ℕ × ℕ)) eI (listBitEncoding accTokBits) :=
  AccProg.tokensProgram.comp a

/-- Running the program `accToksProgram a` on `i` returns `(a.run i).tokens`. -/
@[simp] theorem accToksProgram_run (a : Program I AccTerm eI accTermBits) (i : I) :
    (accToksProgram a).run i = (a.run i).tokens := rfl

/-- **A group term printed by its tokens.** -/
def ofAccToks (t : Program I (List (ℕ × ℕ)) eI (listBitEncoding accTokBits)) (f : I → AccTerm)
    (h : ∀ i, t.run i = (f i).tokens) : Program I AccTerm eI accTermBits :=
  Program.ofEncodedWord accTermBits ((encodeAsBits _).comp t) f fun i => by
    rw [Program.comp_run, encodeAsBits_run, h i]
    rfl

/-- Under `h`, running the program `ofAccToks t f h` on `i` returns `f i`. -/
@[simp] theorem ofAccToks_run (t : Program I (List (ℕ × ℕ)) eI (listBitEncoding accTokBits)) (f : I → AccTerm)
    (h : ∀ i, t.run i = (f i).tokens) (i : I) : (ofAccToks t f h).run i = f i := rfl

/-- The unit term. -/
def oneAccProgram : Program I AccTerm eI accTermBits := constant eI accTermBits .one

/-- Running the program `oneAccProgram` on `i` returns `.one`. -/
@[simp] theorem oneAccProgram_run (i : I) : (oneAccProgram (eI := eI)).run i = .one := rfl

/-- The variable term of a number. -/
def varAccProgram (n : Program I ℕ eI NB) : Program I AccTerm eI accTermBits :=
  ofAccToks (singleProgram ((natProgram 0).fanout n)) (fun i => .var (n.run i)) fun i => by simp [AccTerm.tokens]

/-- The product of two terms. -/
def mulAccProgram (a b : Program I AccTerm eI accTermBits) : Program I AccTerm eI accTermBits :=
  ofAccToks (appP (appP (accToksProgram a) (accToksProgram b)) (singleProgram (constant eI accTokBits (3, 0))))
    (fun i => .mul (a.run i) (b.run i)) fun i => by simp [AccTerm.tokens, constant_run]

/-- The inverse of a term. -/
def invAccProgram (a : Program I AccTerm eI accTermBits) : Program I AccTerm eI accTermBits :=
  ofAccToks (appP (accToksProgram a) (singleProgram (constant eI accTokBits (4, 0)))) (fun i => .inv (a.run i)) fun i => by
    simp [AccTerm.tokens, constant_run]

/-- Running the program `varAccProgram n` on `i` returns `.var (n.run i)`. -/
@[simp] theorem varAccProgram_run (n : Program I ℕ eI NB) (i : I) : (varAccProgram n).run i = .var (n.run i) := rfl
/-- Running the program `mulAccProgram a b` on `i` returns `.mul (a.run i) (b.run i)`. -/
@[simp] theorem mulAccProgram_run (a b : Program I AccTerm eI accTermBits) (i : I) :
    (mulAccProgram a b).run i = .mul (a.run i) (b.run i) := rfl
/-- Running the program `invAccProgram a` on `i` returns `.inv (a.run i)`. -/
@[simp] theorem invAccProgram_run (a : Program I AccTerm eI accTermBits) (i : I) : (invAccProgram a).run i = .inv (a.run i) := rfl

/-- The token of a term shifted by `k`. -/
def shiftTokProgram {J : Type} {eJ : BitEncoding J} (k : Program J ℕ eJ NB) :
    Program ((ℕ × ℕ) × J) (ℕ × ℕ) (prodBitEncoding accTokBits eJ) accTokBits :=
  let t : Program ((ℕ × ℕ) × J) (ℕ × ℕ) (prodBitEncoding accTokBits eJ) accTokBits := entProgram accTokBits
  (fstK t).fanout (ifProgram (isNatProgram (fstK t) 0) (addP (sndK t) (inProgram k)) (sndK t))

/-- **A term with its variables shifted by a number.** -/
def shiftAccProgram (k : Program I ℕ eI NB) (a : Program I AccTerm eI accTermBits) : Program I AccTerm eI accTermBits :=
  ofAccToks (mapWithProgram (accToksProgram a) (shiftTokProgram k)) (fun i => AccTerm.shift (k.run i) (a.run i)) fun i => by
    rw [mapWithProgram_run, AccTerm.tokens_shift, accToksProgram_run]
    apply List.map_congr_left
    intro t _
    simp only [shiftTokProgram, Program.fanout_run, fstK_run, sndK_run, entProgram_run, ifProgram_run, isNatProgram_run, addP_run, inProgram_run]
    by_cases h : t.1 = 0 <;> simp [h]

/-- Running the program `shiftAccProgram k a` on `i` returns `AccTerm.shift (k.run i) (a.run i)`. -/
@[simp] theorem shiftAccProgram_run (k : Program I ℕ eI NB) (a : Program I AccTerm eI accTermBits) (i : I) :
    (shiftAccProgram k a).run i = AccTerm.shift (k.run i) (a.run i) := rfl

/-! ## Origins of keys -/

/-- The code of the origin of a key computed from the input (the same bits). -/
def keyCodeP (o : Program I KeyOrigin eI keyOriginBits) :
    Program I (ℕ × (ℕ × Bool) × AccTerm × (ℕ × Bool) × AccTerm) eI keyCodeBits :=
  Program.ofEncodedWord keyCodeBits ((encodeAsBits keyOriginBits).comp o) (fun i => (o.run i).code) fun _ => rfl

/-- Running the program `keyCodeP o` on `i` returns `(o.run i).code`. -/
@[simp] theorem keyCodeP_run (o : Program I KeyOrigin eI keyOriginBits) (i : I) : (keyCodeP o).run i = (o.run i).code :=
  rfl

/-- **The origin of a key printed by its code.** -/
def ofKeyCode (c : Program I (ℕ × (ℕ × Bool) × AccTerm × (ℕ × Bool) × AccTerm) eI keyCodeBits) (f : I → KeyOrigin)
    (h : ∀ i, c.run i = (f i).code) : Program I KeyOrigin eI keyOriginBits :=
  Program.ofEncodedWord keyOriginBits ((encodeAsBits keyCodeBits).comp c) f fun i => by
    rw [Program.comp_run, encodeAsBits_run, h i]
    rfl

/-- Under `h`, running the program `ofKeyCode c f h` on `i` returns `f i`. -/
@[simp] theorem ofKeyCode_run (c : Program I (ℕ × (ℕ × Bool) × AccTerm × (ℕ × Bool) × AccTerm) eI keyCodeBits)
    (f : I → KeyOrigin) (h : ∀ i, c.run i = (f i).code) (i : I) : (ofKeyCode c f h).run i = f i := rfl

/-- The code of a tag, two ports and two terms. -/
def keyTupleProgram (t : ℕ) (q₀ : Program I (ℕ × Bool) eI PB) (P₀ : Program I AccTerm eI accTermBits)
    (q₁ : Program I (ℕ × Bool) eI PB) (P₁ : Program I AccTerm eI accTermBits) :
    Program I (ℕ × (ℕ × Bool) × AccTerm × (ℕ × Bool) × AccTerm) eI keyCodeBits :=
  (natProgram t).fanout (q₀.fanout (P₀.fanout (q₁.fanout P₁)))

/-- The cup of a rotation at a port with a prefix. -/
def rotCupProgram (q : Program I (ℕ × Bool) eI PB) (P : Program I AccTerm eI accTermBits) :
    Program I KeyOrigin eI keyOriginBits :=
  ofKeyCode (keyTupleProgram 1 q P (constant eI PB (0, false)) oneAccProgram) (fun i => .rotCup (q.run i) (P.run i)) fun i => by
    simp [keyTupleProgram, KeyOrigin.code, constant_run]

/-- The cap of a rotation at a port with a prefix. -/
def rotCapProgram (q : Program I (ℕ × Bool) eI PB) (P : Program I AccTerm eI accTermBits) :
    Program I KeyOrigin eI keyOriginBits :=
  ofKeyCode (keyTupleProgram 2 q P (constant eI PB (0, false)) oneAccProgram) (fun i => .rotCap (q.run i) (P.run i)) fun i => by
    simp [keyTupleProgram, KeyOrigin.code, constant_run]

/-- The cap of a ribbon at two ports with their prefixes. -/
def ribCapProgram (q₀ : Program I (ℕ × Bool) eI PB) (P₀ : Program I AccTerm eI accTermBits)
    (q₁ : Program I (ℕ × Bool) eI PB) (P₁ : Program I AccTerm eI accTermBits) : Program I KeyOrigin eI keyOriginBits :=
  ofKeyCode (keyTupleProgram 3 q₀ P₀ q₁ P₁) (fun i => .ribCap (q₀.run i) (P₀.run i) (q₁.run i) (P₁.run i)) fun i => by
    simp [keyTupleProgram, KeyOrigin.code]

/-- Running the program `rotCupProgram q P` on `i` returns `.rotCup (q.run i) (P.run i)`. -/
@[simp] theorem rotCupProgram_run (q : Program I (ℕ × Bool) eI PB) (P : Program I AccTerm eI accTermBits) (i : I) :
    (rotCupProgram q P).run i = .rotCup (q.run i) (P.run i) := rfl
/-- Running the program `rotCapProgram q P` on `i` returns `.rotCap (q.run i) (P.run i)`. -/
@[simp] theorem rotCapProgram_run (q : Program I (ℕ × Bool) eI PB) (P : Program I AccTerm eI accTermBits) (i : I) :
    (rotCapProgram q P).run i = .rotCap (q.run i) (P.run i) := rfl
/-- Running the program `ribCapProgram q₀ P₀ q₁ P₁` on `i` returns `.ribCap (q₀.run i) (P₀.run i) (q₁.run
i) (P₁.run i)`. -/
@[simp] theorem ribCapProgram_run (q₀ : Program I (ℕ × Bool) eI PB) (P₀ : Program I AccTerm eI accTermBits)
    (q₁ : Program I (ℕ × Bool) eI PB) (P₁ : Program I AccTerm eI accTermBits) (i : I) :
    (ribCapProgram q₀ P₀ q₁ P₁).run i = .ribCap (q₀.run i) (P₀.run i) (q₁.run i) (P₁.run i) := rfl

/-- **The origin of a key with its terms shifted by a number.** -/
def shiftKeyProgram (k : Program I ℕ eI NB) (o : Program I KeyOrigin eI keyOriginBits) :
    Program I KeyOrigin eI keyOriginBits :=
  let c := keyCodeP o
  ofKeyCode ((fstK c).fanout ((fstK (sndK c)).fanout ((shiftAccProgram k (fstK (sndK (sndK c)))).fanout
      ((fstK (sndK (sndK (sndK c)))).fanout (shiftAccProgram k (sndK (sndK (sndK (sndK c)))))))))
    (fun i => (o.run i).shift (k.run i)) fun i => by
      simp only [Program.fanout_run, fstK_run, sndK_run, shiftAccProgram_run, keyCodeP_run, c, KeyOrigin.code_shift]

/-- Running the program `shiftKeyProgram k o` on `i` returns `(o.run i).shift (k.run i)`. -/
@[simp] theorem shiftKeyProgram_run (k : Program I ℕ eI NB) (o : Program I KeyOrigin eI keyOriginBits) (i : I) :
    (shiftKeyProgram k o).run i = (o.run i).shift (k.run i) := rfl

/-! ## Member reads -/

/-- The tokens of a member read computed from the input (the same bits). -/
def readToksProgram (m : Program I MemberRead eI memberReadBits) :
    Program I (List (Option (CEnd × AccTerm))) eI (listBitEncoding readTokBits) :=
  Program.ofEncodedWord (listBitEncoding readTokBits) ((encodeAsBits memberReadBits).comp m)
    (fun i => (m.run i).tokens) fun _ => rfl

/-- Running the program `readToksProgram m` on `i` returns `(m.run i).tokens`. -/
@[simp] theorem readToksProgram_run (m : Program I MemberRead eI memberReadBits) (i : I) :
    (readToksProgram m).run i = (m.run i).tokens := rfl

/-- **A member read printed by its tokens.** -/
def ofReadToks (t : Program I (List (Option (CEnd × AccTerm))) eI (listBitEncoding readTokBits))
    (f : I → MemberRead) (h : ∀ i, t.run i = (f i).tokens) : Program I MemberRead eI memberReadBits :=
  Program.ofEncodedWord memberReadBits ((encodeAsBits _).comp t) f fun i => by
    rw [Program.comp_run, encodeAsBits_run, h i]
    rfl

/-- Under `h`, running the program `ofReadToks t f h` on `i` returns `f i`. -/
@[simp] theorem ofReadToks_run (t : Program I (List (Option (CEnd × AccTerm))) eI (listBitEncoding readTokBits))
    (f : I → MemberRead) (h : ∀ i, t.run i = (f i).tokens) (i : I) : (ofReadToks t f h).run i = f i := rfl

/-- The read of an end under a term. -/
def atReadProgram (e : Program I CEnd eI cEndBits) (g : Program I AccTerm eI accTermBits) :
    Program I MemberRead eI memberReadBits :=
  ofReadToks (singleProgram ((optionSome (prodBitEncoding cEndBits accTermBits)).comp (e.fanout g)))
    (fun i => .at (e.run i) (g.run i)) fun i => by simp [MemberRead.tokens]

/-- The ratio of three member reads. -/
def ratioReadProgram (t a b : Program I MemberRead eI memberReadBits) : Program I MemberRead eI memberReadBits :=
  ofReadToks (appP (appP (appP (readToksProgram t) (readToksProgram a)) (readToksProgram b)) (singleProgram (constant eI readTokBits none)))
    (fun i => .ratio (t.run i) (a.run i) (b.run i)) fun i => by simp [MemberRead.tokens, constant_run]

/-- Running the program `atReadProgram e g` on `i` returns `.at (e.run i) (g.run i)`. -/
@[simp] theorem atReadProgram_run (e : Program I CEnd eI cEndBits) (g : Program I AccTerm eI accTermBits) (i : I) :
    (atReadProgram e g).run i = .at (e.run i) (g.run i) := rfl
/-- Running the program `ratioReadProgram t a b` on `i` returns `.ratio (t.run i) (a.run i) (b.run i)`. -/
@[simp] theorem ratioReadProgram_run (t a b : Program I MemberRead eI memberReadBits) (i : I) :
    (ratioReadProgram t a b).run i = .ratio (t.run i) (a.run i) (b.run i) := rfl

/-- The token of a member read with its term shifted by `k`. -/
def shiftReadTokProgram {J : Type} {eJ : BitEncoding J} (k : Program J ℕ eJ NB) :
    Program (Option (CEnd × AccTerm) × J) (Option (CEnd × AccTerm)) (prodBitEncoding readTokBits eJ) readTokBits :=
  let eg : Program ((CEnd × AccTerm) × ℕ) (CEnd × AccTerm) (prodBitEncoding (prodBitEncoding cEndBits accTermBits) NB)
      (prodBitEncoding cEndBits accTermBits) := projectFirst _ _
  optMapProgram (entProgram readTokBits) (inProgram k) ((fstK eg).fanout (shiftAccProgram (projectSecond _ _) (sndK eg))) (.term 0 0 0, .one)
    (.term 0 0 0, .one)

/-- **A member read with its terms shifted by a number.** -/
def shiftReadP (k : Program I ℕ eI NB) (m : Program I MemberRead eI memberReadBits) :
    Program I MemberRead eI memberReadBits :=
  ofReadToks (mapWithProgram (readToksProgram m) (shiftReadTokProgram k)) (fun i => (m.run i).shift (k.run i)) fun i => by
    rw [mapWithProgram_run, MemberRead.tokens_shift, readToksProgram_run]
    apply List.map_congr_left
    intro o _
    cases o <;> simp [shiftReadTokProgram, optMapProgram_run]

/-- Running the program `shiftReadP k m` on `i` returns `(m.run i).shift (k.run i)`. -/
@[simp] theorem shiftReadP_run (k : Program I ℕ eI NB) (m : Program I MemberRead eI memberReadBits) (i : I) :
    (shiftReadP k m).run i = (m.run i).shift (k.run i) := rfl

/-! ## Counts of tokens -/

/-- The tag of a token at most `5` and at least `2`. -/
def wordTokP : Program CToken Bool ctokenBits BB :=
  andP (leP (natProgram 2) (projectFirst _ _)) (leP (projectFirst _ _) (natProgram 5))

/-- The tag of a token `0`, `1` or `7`. -/
def varTokProgram : Program CToken Bool ctokenBits BB :=
  ifProgram (isNatProgram (projectFirst _ _) 0) (constant _ BB true)
    (ifProgram (isNatProgram (projectFirst _ _) 1) (constant _ BB true) (isNatProgram (projectFirst _ _) 7))

/-- **The number of word nodes of a token list.** -/
def wordCountProgram (ts : Program I (List CToken) eI TB) : Program I ℕ eI NB :=
  lengthProgram ((filterFramedList wordTokP).comp ts)

/-- **The number of variables of a token list.** -/
def varCountProgram (ts : Program I (List CToken) eI TB) : Program I ℕ eI NB :=
  lengthProgram ((filterFramedList varTokProgram).comp ts)

/-- Running the program `wordTokP` on `t` returns `decide (2 ≤ t.1 ∧ t.1 ≤ 5)`. -/
theorem wordTokP_run (t : CToken) : wordTokP.run t = decide (2 ≤ t.1 ∧ t.1 ≤ 5) := by
  simp [wordTokP, projectFirst_run]

/-- Running the program `varTokProgram` on `t` returns `decide (t.1 = 0 ∨ t.1 = 1 ∨ t.1 = 7)`. -/
theorem varTokProgram_run (t : CToken) : varTokProgram.run t = decide (t.1 = 0 ∨ t.1 = 1 ∨ t.1 = 7) := by
  by_cases h0 : t.1 = 0
  · simp [varTokProgram, projectFirst_run, h0, constant_run]
  · by_cases h1 : t.1 = 1
    · simp [varTokProgram, projectFirst_run, h1, constant_run]
    · by_cases h7 : t.1 = 7
      · simp [varTokProgram, projectFirst_run, h0, h1, h7]
      · simp [varTokProgram, projectFirst_run, h0, h1, h7]

/-- Running the program `wordCountProgram ts` on `i` returns `wordCountT (ts.run i)`. -/
@[simp] theorem wordCountProgram_run (ts : Program I (List CToken) eI TB) (i : I) :
    (wordCountProgram ts).run i = wordCountT (ts.run i) := by
  have h : wordTokP.run = fun t : CToken => decide (2 ≤ t.1 ∧ t.1 ≤ 5) := funext wordTokP_run
  simp only [wordCountProgram, lengthProgram_run, Program.comp_run, filterFramedList_run, wordCountT, h]

/-- Running the program `varCountProgram ts` on `i` returns `varCountT (ts.run i)`. -/
@[simp] theorem varCountProgram_run (ts : Program I (List CToken) eI TB) (i : I) :
    (varCountProgram ts).run i = varCountT (ts.run i) := by
  have h : varTokProgram.run = fun t : CToken => decide (t.1 = 0 ∨ t.1 = 1 ∨ t.1 = 7) := funext varTokProgram_run
  simp only [varCountProgram, lengthProgram_run, Program.comp_run, filterFramedList_run, varCountT, h]

end Generic

/-! ## The top label of a token list -/

section Root

open SymPlGH.Complexity.TM2ThreadedListFold (IntermediateStateSizeBound)

/-- The input of one step of the stack pass. -/
abbrev rootInBits : BitEncoding ((List AccTerm × ℕ) × CToken) := prodBitEncoding rootStateBits ctokenBits

/-- **One step of the stack pass of the top label** (`rootStep`). -/
def rootStepProgram : Program ((List AccTerm × ℕ) × CToken) (List AccTerm × ℕ) rootInBits rootStateBits :=
  let I := rootInBits
  let st : Program _ (List AccTerm) I (listBitEncoding accTermBits) := fstK (fstK idK)
  let nv : Program _ ℕ I NB := sndK (fstK idK)
  let tag : Program _ ℕ I NB := fstK (sndK idK)
  let h1 : Program _ AccTerm I accTermBits := getDP (natProgram 0) st .one
  let h2 : Program _ AccTerm I accTermBits := getDP (natProgram 1) st .one
  let rest := dropP (natProgram 2) st
  let nv1 := addP nv (natProgram 1)
  ifProgram (isNatProgram tag 0) ((consP (varAccProgram nv) st).fanout nv1)
    (ifProgram (isNatProgram tag 1) ((consP oneAccProgram st).fanout nv1)
      (ifProgram (isNatProgram tag 7) (st.fanout nv1)
        (ifProgram (isNatProgram tag 8) ((consP (mulAccProgram h1 h2) rest).fanout nv)
          (ifProgram (isNatProgram tag 9) ((consP (mulAccProgram h2 h1) rest).fanout nv) ((consP oneAccProgram st).fanout nv)))))

/-- The entry at zero with default is the head with default. -/
theorem getD_zero_eq_headD {α : Type} (l : List α) (d : α) : l.getD 0 d = l.headD d := by cases l <;> rfl

/-- The entry at one with default is the head of the tail with default. -/
theorem getD_one_eq_tail_headD {α : Type} (l : List α) (d : α) : l.getD 1 d = l.tail.headD d := by
  rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> rfl

/-- Dropping two is the tail of the tail. -/
theorem drop_two_eq_tail_tail {α : Type} (l : List α) : l.drop 2 = l.tail.tail := by
  rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> rfl

/-- Running the program `rootStepProgram` on `(s, t)` returns `rootStep s t`. -/
theorem rootStepProgram_run (s : List AccTerm × ℕ) (t : CToken) : rootStepProgram.run (s, t) = rootStep s t := by
  obtain ⟨st, nv⟩ := s
  obtain ⟨tag, rest⟩ := t
  simp only [rootStepProgram, rootStep, ifProgram_run, isNatProgram_run, Program.fanout_run, fstK_run, sndK_run, Program.identity_run,
    consP_run, varAccProgram_run, oneAccProgram_run, mulAccProgram_run, getDP_run, natProgram_run, dropP_run, addP_run, getD_zero_eq_headD,
    getD_one_eq_tail_headD, drop_two_eq_tail_tail]
  split_ifs <;> simp_all

/-- The root step program is the root step. -/
theorem rootStepProgram_run_eq : rootStepProgram.run = fun x => rootStep x.1 x.2 := funext fun x => rootStepProgram_run x.1 x.2

/-- **The stack pass of the top label**: the threaded fold of its steps. -/
def rootFoldProgram : Program ((List AccTerm × ℕ) × List CToken) (List AccTerm × ℕ)
    (prodBitEncoding rootStateBits TB) rootStateBits :=
  threadedListFold rootStateBits ctokenBits rootStepProgram rootKtConstant 2
    (by rw [rootStepProgram_run_eq]; exact rootKt_prefixBound)

/-- Running the program `rootFoldProgram` on `(s, ts)` returns `ts.foldl rootStep s`. -/
theorem rootFoldProgram_run (s : List AccTerm × ℕ) (ts : List CToken) : rootFoldProgram.run (s, ts) = ts.foldl rootStep s := by
  simp only [rootFoldProgram, threadedListFold_run, SymPlGH.Complexity.TM2ThreadedListFold.foldWords, rootStepProgram_run_eq]

/-- **The top label of a token list** (`rootTermT`). -/
def rootTermProgram : Program (List CToken) AccTerm TB accTermBits :=
  getDP (natProgram 0) (fstK (rootFoldProgram.comp ((constant TB rootStateBits ([], 0)).fanout idK))) .one

/-- Running the program `rootTermProgram` on `ts` returns `rootTermT ts`. -/
@[simp] theorem rootTermProgram_run (ts : List CToken) : rootTermProgram.run ts = rootTermT ts := by
  simp only [rootTermProgram, getDP_run, natProgram_run, fstK_run, Program.comp_run, Program.fanout_run, constant_run,
    Program.identity_run, rootFoldProgram_run, getD_zero_eq_headD, rootTermT]

end Root

/-! ## The rotations -/

section Rotations

/-- The input of one rotation: the node and the context of the move. -/
abbrev rotInBits : BitEncoding (RNode × CompileProg.Ctx) := prodBitEncoding rnodeBits CompileProg.CtxB

/-- **One tracked rotation on tokens** (`rotStepR`). -/
def rotStepProgram : Program (RNode × CompileProg.Ctx) RNode rotInBits rnodeBits :=
  let I := rotInBits
  let row : Program _ (List (ℕ × Bool)) I RB := fstK (fstK idK)
  let k : Program _ KtRep I ktRepBits := sndK (fstK idK)
  let c : Program _ CompileProg.Ctx I CompileProg.CtxB := sndK idK
  let q : Program _ (ℕ × Bool) I PB := getDP (natProgram 0) row (0, false)
  let toks : Program _ (List CToken) I TB := fstK k
  let prefs : Program _ (List AccTerm) I (listBitEncoding accTermBits) := fstK (sndK k)
  let keys : Program _ (List (ℕ × KeyOrigin)) I (listBitEncoding keyBits) := fstK (sndK (sndK k))
  let more := sndK (sndK (sndK k))
  let H : Program _ AccTerm I accTermBits := getDP (natProgram 0) prefs .one
  let P' : Program _ AccTerm I accTermBits := mulAccProgram (invAccProgram (rootTermProgram.comp toks)) H
  let toks' : Program _ (List CToken) I TB := appP (appP (CompileProg.preEntryProgram.comp (q.fanout c)) toks)
    (CompileProg.postEntryProgram.comp (((natProgram 0).fanout q).fanout (row.fanout c)))
  let prefs' := appP (dropP (natProgram 1) prefs) (singleProgram P')
  let shiftK : Program ((ℕ × KeyOrigin) × (RNode × CompileProg.Ctx)) (ℕ × KeyOrigin) (prodBitEncoding keyBits I)
      keyBits := (addP (fstK (entProgram keyBits)) (natProgram 2)).fanout (sndK (entProgram keyBits))
  let keys' := consP ((natProgram 0).fanout (rotCupProgram q P'))
    (appP (mapWithProgram keys shiftK) (singleProgram ((addP (wordCountProgram toks) (natProgram 3)).fanout (rotCapProgram q H))))
  let rot : Program _ RNode I rnodeBits :=
    (appP (dropP (natProgram 1) row) (takeP (natProgram 1) row)).fanout (toks'.fanout (prefs'.fanout (keys'.fanout more)))
  ifProgram (isNatProgram (lengthProgram row) 0) (fstK idK) rot

/-- Running the program `rotStepProgram` on `(x, c)` returns `rotStepR x c`. -/
theorem rotStepProgram_run (x : RNode) (c : CompileProg.Ctx) : rotStepProgram.run (x, c) = rotStepR x c := by
  obtain ⟨row, k⟩ := x
  cases row with
  | nil => simp [rotStepProgram, rotStepR, ifProgram_run, lengthProgram_run]
  | cons q rest =>
    simp only [rotStepProgram, rotStepR, rotNodeR, ifProgram_run, isNatProgram_run, lengthProgram_run, List.length_cons,
      Nat.add_one_ne_zero, decide_false, Bool.false_eq_true, ↓reduceIte, Program.fanout_run, fstK_run, sndK_run,
      Program.identity_run, appP_run, dropP_run, takeP_run, natProgram_run, Program.comp_run,
      CompileProg.preEntryProgram_run, CompileProg.postEntryProgram_run, getDP_run, singleProgram_run, mulAccProgram_run,
      invAccProgram_run, rootTermProgram_run, consP_run, mapWithProgram_run, rotCupProgram_run, rotCapProgram_run, addP_run, wordCountProgram_run,
      entProgram_run, getD_zero_eq_headD, CompileProg.rotNodeT_eq]
    simp

/-- The rotation step program is the rotation step. -/
theorem rotStepProgram_run_eq : rotStepProgram.run = fun x => rotStepR x.1 x.2 := funext fun x => rotStepProgram_run x.1 x.2

/-- **The rotations one port at a time**: the threaded fold of single rotations over a list of contexts. -/
def rotFoldProgram : Program (RNode × List CompileProg.Ctx) RNode
    (prodBitEncoding rnodeBits (listBitEncoding CompileProg.CtxB)) rnodeBits :=
  threadedListFold rnodeBits CompileProg.CtxB rotStepProgram rotKtConstant 12
    (by rw [rotStepProgram_run_eq]; exact rotKt_prefixBound)

/-- Running the program `rotFoldProgram` on `(x, cs)` returns `cs.foldl rotStepR x`. -/
theorem rotFoldProgram_run (x : RNode) (cs : List CompileProg.Ctx) : rotFoldProgram.run (x, cs) = cs.foldl rotStepR x := by
  simp only [rotFoldProgram, threadedListFold_run, SymPlGH.Complexity.TM2ThreadedListFold.foldWords, rotStepProgram_run_eq]

/-- The input of `k` rotations: the number, the node and the context of the move. -/
abbrev rotKInBits : BitEncoding ((ℕ × RNode) × CompileProg.Ctx) :=
  prodBitEncoding (prodBitEncoding NB rnodeBits) CompileProg.CtxB

/-- **`k` tracked rotations on tokens** (`rotKR`): the fold of single rotations over the first `k` ports. -/
def rotKP : Program ((ℕ × RNode) × CompileProg.Ctx) RNode rotKInBits rnodeBits :=
  let I := rotKInBits
  let x : Program _ RNode I rnodeBits := sndK (fstK idK)
  rotFoldProgram.comp (x.fanout (mapWithProgram (takeP (fstK (fstK idK)) (fstK x)) (inProgram (sndK idK))))

/-- Under `hk`, running the program `rotKP` on `((k, x), c)` returns `rotKR c.1 (CompileProg.ctxAddr
c) k x`. -/
theorem rotKP_run (k : ℕ) (x : RNode) (c : CompileProg.Ctx) (hk : k ≤ x.1.length) :
    rotKP.run ((k, x), c) = rotKR c.1 (CompileProg.ctxAddr c) k x := by
  have hm : ((x.1.take k).map fun _ => c) = List.replicate k c := by
    rw [List.map_const', List.length_take, Nat.min_eq_left hk]
  simp only [rotKP, Program.comp_run, Program.fanout_run, fstK_run, sndK_run, Program.identity_run, mapWithProgram_run,
    takeP_run, inProgram_run, rotFoldProgram_run]
  rw [hm, foldl_rotStepR_replicate]

end Rotations

/-! ## The tables, the tensor product and the cap -/

section Tables

variable {I : Type} {eI : BitEncoding I}

/-- The fields of the tables computed from the input (the same bits). -/
def ttTupleProgram (t : Program I TrackTables eI trackTablesBits) :
    Program I (ℕ × List (ℕ × ℕ) × ℕ × List ((ℕ × Bool) × TrackRuns)) eI trackTupleBits :=
  Program.ofEncodedWord trackTupleBits ((encodeAsBits trackTablesBits).comp t) (fun i => (t.run i).toTuple)
    fun _ => rfl

/-- Running the program `ttTupleProgram t` on `i` returns `(t.run i).toTuple`. -/
@[simp] theorem ttTupleProgram_run (t : Program I TrackTables eI trackTablesBits) (i : I) :
    (ttTupleProgram t).run i = (t.run i).toTuple := rfl

/-- The context of the moves of the tables: the address of an empty word and the ribbon table. -/
def ctxOfProgram (t : Program I TrackTables eI trackTablesBits) : Program I CompileProg.Ctx eI CompileProg.CtxB :=
  CompileProg.ctxProgram.comp ((fstK (ttTupleProgram t)).fanout (fstK (sndK (ttTupleProgram t))))

/-- Running the program `ctxOfProgram t` on `i` returns `((t.run i).e0, ((t.run i).addr.map Prod.fst,
(t.run i).addr.map Prod.snd))`. -/
@[simp] theorem ctxOfProgram_run (t : Program I TrackTables eI trackTablesBits) (i : I) :
    (ctxOfProgram t).run i = ((t.run i).e0, ((t.run i).addr.map Prod.fst, (t.run i).addr.map Prod.snd)) := by
  simp [ctxOfProgram, CompileProg.ctxProgram_run, TrackTables.toTuple]

/-- The context address of the tracking tables is their address map. -/
theorem ctxAddr_ctxOf (tt : TrackTables) :
    CompileProg.ctxAddr (tt.e0, (tt.addr.map Prod.fst, tt.addr.map Prod.snd)) = tt.addrOf :=
  CompileProg.ctxAddr_ctx tt.e0 tt.addr

/-- Looking up with default is reading at the index of the key with default. -/
theorem lookup_getD_eq {α β : Type} [BEq α] [LawfulBEq α] (k : α) (d : β) :
    ∀ l : List (α × β), (l.lookup k).getD d = ((l.map Prod.snd)[(l.map Prod.fst).idxOf k]?).getD d
  | [] => rfl
  | a :: l => by
      by_cases h : k = a.1
      · subst h
        simp [List.lookup]
      · have hb : (k == a.1) = false := by simpa using h
        have hi : (a.1 :: l.map Prod.fst).idxOf k = (l.map Prod.fst).idxOf k + 1 := by
          rw [List.idxOf_cons]
          simp [Ne.symm h]
        simp only [List.lookup, hb, List.map_cons, hi, List.getElem?_cons_succ]
        exact lookup_getD_eq k d l

/-- The runs of a port in the tables. -/
def runsOfProgram (t : Program I TrackTables eI trackTablesBits) (q : Program I (ℕ × Bool) eI PB) :
    Program I TrackRuns eI trackRunsBits :=
  let runs := sndK (sndK (sndK (ttTupleProgram t)))
  (firstValueForKey PB trackRunsBits (0, [])).comp (q.fanout (((mapFramedList (projectFirst PB trackRunsBits)).comp
    runs).fanout ((mapFramedList (projectSecond PB trackRunsBits)).comp runs)))

/-- Running the program `runsOfProgram t q` on `i` returns `(t.run i).runsOf (q.run i)`. -/
@[simp] theorem runsOfProgram_run (t : Program I TrackTables eI trackTablesBits) (q : Program I (ℕ × Bool) eI PB) (i : I) :
    (runsOfProgram t q).run i = (t.run i).runsOf (q.run i) := by
  simp only [runsOfProgram, Program.comp_run, Program.fanout_run, sndK_run, ttTupleProgram_run, mapFramedList_run,
    firstValueForKey_run, TrackTables.runsOf, TrackTables.toTuple]
  rw [lookup_getD_eq]
  rfl

/-- The equality of two decorated letters. -/
def cellEqProgram (a b : Program I (ℕ × ℕ × Bool) eI cellBits) : Program I Bool eI BB :=
  andP (CoreProg.eqP (fstK a) (fstK b)) (andP (CoreProg.eqP (fstK (sndK a)) (fstK (sndK b)))
    ((ofFiniteDomain (prodBitEncoding BB BB) BB fun x => decide (x.1 = x.2)).comp ((sndK (sndK a)).fanout
      (sndK (sndK b)))))

/-- Running the program `cellEqProgram a b` on `i` returns `(a.run i == b.run i)`. -/
@[simp] theorem cellEqProgram_run (a b : Program I (ℕ × ℕ × Bool) eI cellBits) (i : I) :
    (cellEqProgram a b).run i = (a.run i == b.run i) := by
  simp only [cellEqProgram, andP_run, CoreProg.eqP_run, fstK_run, sndK_run, Program.comp_run, Program.fanout_run,
    ofFiniteDomain_run]
  rfl

end Tables

section Tensor

/-- The encoding of a pair of payloads. -/
abbrev ktPairBits : BitEncoding (KtRep × KtRep) := prodBitEncoding ktRepBits ktRepBits

/-- **The tracked tensor product on tokens** (`tensorR`). -/
def tensorP : Program (KtRep × KtRep) KtRep ktPairBits ktRepBits :=
  let I := ktPairBits
  let x : Program _ KtRep I ktRepBits := fstK idK
  let y : Program _ KtRep I ktRepBits := sndK idK
  let v : Program _ ℕ I NB := varCountProgram (fstK x)
  let w : Program _ ℕ I NB := wordCountProgram (fstK x)
  let toks := appP (appP (fstK x) (fstK y)) (singleProgram (constant I ctokenBits tensTok))
  let prefs := appP (fstK (sndK x)) (mapWithProgram (fstK (sndK y)) (shiftAccProgram (inProgram v) (entProgram accTermBits)))
  let keys := appP (fstK (sndK (sndK x))) (mapWithProgram (fstK (sndK (sndK y)))
    ((addP (fstK (entProgram keyBits)) (inProgram w)).fanout (shiftKeyProgram (inProgram v) (sndK (entProgram keyBits)))))
  let ents := appP (fstK (sndK (sndK (sndK x)))) (mapWithProgram (fstK (sndK (sndK (sndK y))))
    ((shiftReadP (inProgram v) (fstK (entProgram carriedBits))).fanout ((fstK (sndK (entProgram carriedBits))).fanout
      (addP (sndK (sndK (entProgram carriedBits))) (inProgram v)))))
  let offs := appP (sndK (sndK (sndK (sndK x)))) (mapWithProgram (sndK (sndK (sndK (sndK y))))
    ((fstK (entProgram (prodBitEncoding NB NB))).fanout (addP (sndK (entProgram (prodBitEncoding NB NB))) (inProgram v))))
  toks.fanout (prefs.fanout (keys.fanout (ents.fanout offs)))

/-- Running the program `tensorP` on `(x, y)` returns `tensorR x y`. -/
@[simp] theorem tensorP_run (x y : KtRep) : tensorP.run (x, y) = tensorR x y := by
  simp [tensorP, tensorR, constant_run]

end Tensor

section Cap

/-- The input of a cap: the cap port, the row after the cap, the payload and the tables. -/
abbrev capInBits : BitEncoding (((ℕ × Bool) × (List (ℕ × Bool) × KtRep)) × TrackTables) :=
  prodBitEncoding (prodBitEncoding PB (prodBitEncoding RB ktRepBits)) trackTablesBits

/-- A default carried entry. -/
def dEntry : MemberRead × (ℕ × ℕ × Bool) × ℕ := (.at (.term 0 0 0) .one, (0, 0, false), 0)

/-- **The read entry of a pair of a cap** (`readEntryR`), input the index of the pair and the input of the cap. -/
def readEntryP : Program (ℕ × (((ℕ × Bool) × (List (ℕ × Bool) × KtRep)) × TrackTables))
    (Option (MemberRead × (ℕ × ℕ × Bool) × ℕ)) (prodBitEncoding NB capInBits) (optionBitEncoding carriedBits) :=
  let I := prodBitEncoding NB capInBits
  let i : Program _ ℕ I NB := fstK idK
  let inp : Program _ _ I capInBits := sndK idK
  let p' : Program _ (ℕ × Bool) I PB := fstK (fstK inp)
  let x : Program _ KtRep I ktRepBits := sndK (sndK (fstK inp))
  let tt : Program _ TrackTables I trackTablesBits := sndK inp
  let prefs : Program _ (List AccTerm) I (listBitEncoding accTermBits) := fstK (sndK x)
  let ents : Program _ (List (MemberRead × (ℕ × ℕ × Bool) × ℕ)) I (listBitEncoding carriedBits) :=
    fstK (sndK (sndK (sndK x)))
  let runsM := runsOfProgram tt (CompileProg.matePort.comp p')
  let runsP := runsOfProgram tt p'
  let reads : Program _ TrackRuns I trackRunsBits →
      Program _ (List (ℕ × Bool)) I (listBitEncoding (prodBitEncoding NB BB)) :=
    fun r => mapWithProgram (sndK r) ((fstK (entProgram _)).fanout (constant _ BB true))
  let dE : Bool × ((ℕ × ℕ × Bool) × CEnd) := (false, ((0, 0, false), .term 0 0 0))
  let eM := lookupDP i (sndK runsM) (constant I _ dE)
  let j : Program _ ℕ I NB := subP (subP (fstK runsP) (natProgram 1)) i
  let eP := lookupDP j (sndK runsP) (constant I _ dE)
  let en : Program _ Bool I BB := fstK eM
  let cond : Program _ Bool I BB := ifProgram en (lookupDP i (reads runsM) (constant I BB false))
    (lookupDP j (reads runsP) (constant I BB false))
  let rF := sndK eM
  let rP := sndK eP
  let mF : Program _ MemberRead I memberReadBits := atReadProgram (sndK rF) (getDP (natProgram 0) prefs .one)
  let mP : Program _ MemberRead I memberReadBits := atReadProgram (sndK rP) (getDP (natProgram 1) prefs .one)
  let target : Program _ (ℕ × ℕ × Bool) I cellBits := ifProgram en (fstK rF) (fstK rP)
  let pred : Program ((MemberRead × (ℕ × ℕ × Bool) × ℕ) × _) Bool (prodBitEncoding carriedBits I) BB :=
    cellEqProgram (fstK (sndK (entProgram carriedBits))) (inProgram target)
  let found := (CompileProg.findProgram pred).comp (ents.fanout idK)
  let client : Program ((MemberRead × (ℕ × ℕ × Bool) × ℕ) × _) (MemberRead × (ℕ × ℕ × Bool) × ℕ)
      (prodBitEncoding carriedBits I) carriedBits :=
    (ifProgram (inProgram en) (ratioReadProgram (fstK (entProgram carriedBits)) (inProgram mF) (inProgram mP))
      (ratioReadProgram (fstK (entProgram carriedBits)) (inProgram mP) (inProgram mF))).fanout
      ((ifProgram (inProgram en) (inProgram (fstK rP)) (inProgram (fstK rF))).fanout (sndK (sndK (entProgram carriedBits))))
  ifProgram cond (optMapProgram found idK client dEntry dEntry) (constant I (optionBitEncoding carriedBits) none)

/-- A table of the indices of a list, each marked, finds exactly the indices of the list. -/
theorem lookup_map_true {β : Type} : ∀ (l : List (ℕ × β)) (i : ℕ),
    ((l.map fun e => (e.1, true)).lookup i).getD false = (l.lookup i).isSome
  | [], _ => rfl
  | e :: l, i => by
    simp only [List.map_cons, List.lookup]
    cases i == e.1
    · exact lookup_map_true l i
    · rfl

/-- Running the program `readEntryP` on `(i, ((p', (row, x)), tt))` returns `readEntryR tt p' x i`. -/
theorem readEntryP_run (i : ℕ) (p' : ℕ × Bool) (row : List (ℕ × Bool)) (x : KtRep) (tt : TrackTables) :
    readEntryP.run (i, ((p', (row, x)), tt)) = readEntryR tt p' x i := by
  simp only [readEntryP, readEntryR, ifProgram_run, Program.fanout_run, fstK_run, sndK_run, Program.identity_run,
    Program.comp_run, runsOfProgram_run, CompileProg.matePort_run, getDP_run, subP_run, natProgram_run, lookupDP_run,
    mapWithProgram_run, optMapProgram_run, CompileProg.findProgram_run, cellEqProgram_run, entProgram_run, inProgram_run, ratioReadProgram_run,
    atReadProgram_run, constant_run, TrackTables.runCount, TrackTables.runLetter, TrackTables.runEnd,
    TrackTables.runEnters, TrackTables.runRead, TrackTables.runEntryD, TrackTables.runEntry, lookup_map_true,
    getD_zero_eq_headD, headD_drop_one, mate]
  rfl

/-- The first components of the indexed list are the range of its length. -/
theorem map_fst_mapIdx_pair {α : Type} (l : List α) :
    ((l.mapIdx fun k a => (k, a)).map Prod.fst) = List.range l.length := by
  apply List.ext_getElem <;> simp

/-- **The tracked cap on tokens** (`capNodeR`). -/
def capNodeP : Program (((ℕ × Bool) × (List (ℕ × Bool) × KtRep)) × TrackTables) KtRep capInBits ktRepBits :=
  let I := capInBits
  let p' : Program _ (ℕ × Bool) I PB := fstK (fstK idK)
  let row : Program _ (List (ℕ × Bool)) I RB := fstK (sndK (fstK idK))
  let x : Program _ KtRep I ktRepBits := sndK (sndK (fstK idK))
  let tt : Program _ TrackTables I trackTablesBits := sndK idK
  let toks : Program _ (List CToken) I TB := fstK x
  let prefs : Program _ (List AccTerm) I (listBitEncoding accTermBits) := fstK (sndK x)
  let toks' := CompileProg.capNodeProgram.comp ((p'.fanout (row.fanout toks)).fanout (ctxOfProgram tt))
  let keys' := appP (fstK (sndK (sndK x))) (singleProgram ((wordCountProgram toks).fanout
    (ribCapProgram (CompileProg.matePort.comp p') (getDP (natProgram 0) prefs .one) p' (getDP (natProgram 1) prefs .one))))
  let idx : Program _ (List ℕ) I (listBitEncoding NB) :=
    (mapFramedList (projectFirst NB _)).comp (sndK (runsOfProgram tt (CompileProg.matePort.comp p')))
  let ents' := appP (fstK (sndK (sndK (sndK x))))
    ((compactOptionFramedList carriedBits dEntry).comp (mapWithProgram idx readEntryP))
  toks'.fanout ((dropP (natProgram 2) prefs).fanout (keys'.fanout (ents'.fanout (sndK (sndK (sndK (sndK x)))))))

/-- Running the program `capNodeP` on `((p', (row, x)), tt)` returns `capNodeR tt p' row x`. -/
theorem capNodeP_run (p' : ℕ × Bool) (row : List (ℕ × Bool)) (x : KtRep) (tt : TrackTables) :
    capNodeP.run ((p', (row, x)), tt) = capNodeR tt p' row x := by
  have hr : ∀ l : List ℕ, (l.map fun i => readEntryP.run (i, ((p', (row, x)), tt))).filterMap id =
      l.filterMap (readEntryR tt p' x) := fun l => by
    rw [List.filterMap_map]
    congr 1
    funext i
    simp [readEntryP_run]
  simp only [capNodeP, capNodeR, Program.fanout_run, fstK_run, sndK_run, Program.identity_run, Program.comp_run,
    CompileProg.capNodeProgram_run, ctxOfProgram_run, ctxAddr_ctxOf, appP_run, singleProgram_run, wordCountProgram_run, ribCapProgram_run,
    CompileProg.matePort_run, getDP_run, natProgram_run, getD_zero_eq_headD, dropP_run, compactOptionFramedList_run,
    mapWithProgram_run, mapFramedList_run, runsOfProgram_run, headD_drop_one, mate]
  have hp : (projectFirst NB (prodBitEncoding BB (prodBitEncoding cellBits cEndBits))).run = Prod.fst :=
    funext fun z => projectFirst_run _ _ z
  rw [hp, hr]
  rfl

end Cap

/-! ## The fusion, the cap of a loop and one step -/

section Steps

open SymPlGH.Record.Direct.CompileProg (letProgram letProgram_run optCase optCase_run matePort matePort_run)

/-- The position of a port in a row. -/
def idxPortProgram {J : Type} {eJ : BitEncoding J} (q : Program J (ℕ × Bool) eJ PB)
    (row : Program J (List (ℕ × Bool)) eJ RB) : Program J ℕ eJ NB :=
  (firstIndexFramedList PB).comp (q.fanout row)

/-- Running the program `idxPortProgram q row` on `j` returns `(row.run j).idxOf (q.run j)`. -/
@[simp] theorem idxPortProgram_run {J : Type} {eJ : BitEncoding J} (q : Program J (ℕ × Bool) eJ PB)
    (row : Program J (List (ℕ × Bool)) eJ RB) (j : J) : (idxPortProgram q row).run j = (row.run j).idxOf (q.run j) := by
  simp [idxPortProgram, firstIndexFramedList_run]

/-- The input of a fusion: the port, the two nodes and the tables. -/
abbrev fuseInBits : BitEncoding (((ℕ × Bool) × (RNode × RNode)) × TrackTables) :=
  prodBitEncoding (prodBitEncoding PB (prodBitEncoding rnodeBits rnodeBits)) trackTablesBits

/-- **The tracked fusion on tokens** (`fuseR`). -/
def fuseP : Program (((ℕ × Bool) × (RNode × RNode)) × TrackTables) RNode fuseInBits rnodeBits :=
  let I := fuseInBits
  let q : Program _ (ℕ × Bool) I PB := fstK (fstK idK)
  let x : Program _ RNode I rnodeBits := fstK (sndK (fstK idK))
  let y : Program _ RNode I rnodeBits := sndK (sndK (fstK idK))
  let c := ctxOfProgram (sndK idK : Program _ TrackTables I trackTablesBits)
  let x' := rotKP.comp (((addP (idxPortProgram q (fstK x)) (natProgram 1)).fanout x).fanout c)
  let y' := rotKP.comp (((idxPortProgram (matePort.comp q) (fstK y)).fanout y).fanout c)
  let I2 := prodBitEncoding (prodBitEncoding rnodeBits rnodeBits) I
  let X' : Program _ RNode I2 rnodeBits := fstK (fstK idK)
  let Y' : Program _ RNode I2 rnodeBits := sndK (fstK idK)
  let c2 := ctxOfProgram (sndK (sndK idK) : Program _ TrackTables I2 trackTablesBits)
  let t := rotKP.comp (((subP (lengthProgram (fstK X')) (natProgram 1)).fanout ((appP (fstK X') (fstK Y')).fanout
    (tensorP.comp ((sndK X').fanout (sndK Y'))))).fanout c2)
  let I3 := prodBitEncoding rnodeBits I2
  let T : Program _ RNode I3 rnodeBits := fstK idK
  let q3 : Program _ (ℕ × Bool) I3 PB := fstK (fstK (sndK (sndK idK)))
  let tt3 : Program _ TrackTables I3 trackTablesBits := sndK (sndK (sndK idK))
  let row := dropP (natProgram 2) (fstK T)
  let out : Program _ RNode I3 rnodeBits :=
    row.fanout (capNodeP.comp (((matePort.comp q3).fanout (row.fanout (sndK T))).fanout tt3))
  letProgram (x'.fanout y') (letProgram t out)

/-- Under `hx`, running the program `fuseP` on `(((e, b), (x, y)), tt)` returns `fuseR tt e b x y`. -/
theorem fuseP_run (e : ℕ) (b : Bool) (x y : RNode) (tt : TrackTables) (hx : (e, b) ∈ x.1) :
    fuseP.run (((e, b), (x, y)), tt) = fuseR tt e b x y := by
  have hkx : x.1.idxOf (e, b) + 1 ≤ x.1.length := List.idxOf_lt_length_iff.mpr hx
  have hky : y.1.idxOf (e, !b) ≤ y.1.length := List.idxOf_le_length
  simp only [fuseP, letProgram_run, Program.fanout_run, Program.comp_run, fstK_run, sndK_run, Program.identity_run,
    addP_run, idxPortProgram_run, natProgram_run, matePort_run, ctxOfProgram_run, subP_run, lengthProgram_run, appP_run, tensorP_run,
    dropP_run, capNodeP_run, mate]
  rw [rotKP_run _ _ _ hkx, rotKP_run _ _ _ hky, ctxAddr_ctxOf]
  rw [rotKP_run _ _ _ (by
    obtain ⟨h1, -, -, -⟩ := rotKR_props tt.e0 tt.addrOf (x.1.idxOf (e, b) + 1) x
    simp only [List.length_append]
    omega), ctxAddr_ctxOf]
  rfl

/-- The input of the cap of a loop: the port, the node and the tables. -/
abbrev capLoopInBits : BitEncoding (((ℕ × Bool) × RNode) × TrackTables) :=
  prodBitEncoding (prodBitEncoding PB rnodeBits) trackTablesBits

/-- **The tracked cap of a loop on tokens** (`capLoopR`). -/
def capLoopP : Program (((ℕ × Bool) × RNode) × TrackTables) RNode capLoopInBits rnodeBits :=
  let I := capLoopInBits
  let q : Program _ (ℕ × Bool) I PB := fstK (fstK idK)
  let x : Program _ RNode I rnodeBits := sndK (fstK idK)
  let x' := rotKP.comp (((idxPortProgram q (fstK x)).fanout x).fanout (ctxOfProgram (sndK idK)))
  let I2 := prodBitEncoding rnodeBits I
  let X' : Program _ RNode I2 rnodeBits := fstK idK
  let row := dropP (natProgram 2) (fstK X')
  let out : Program _ RNode I2 rnodeBits := row.fanout (capNodeP.comp
    (((matePort.comp (fstK (fstK (sndK idK)))).fanout (row.fanout (sndK X'))).fanout (sndK (sndK idK))))
  letProgram x' out

/-- Running the program `capLoopP` on `(((e, b), x), tt)` returns `capLoopR tt e b x`. -/
theorem capLoopP_run (e : ℕ) (b : Bool) (x : RNode) (tt : TrackTables) :
    capLoopP.run (((e, b), x), tt) = capLoopR tt e b x := by
  have hk : x.1.idxOf (e, b) ≤ x.1.length := List.idxOf_le_length
  simp only [capLoopP, letProgram_run, Program.fanout_run, Program.comp_run, fstK_run, sndK_run, Program.identity_run,
    idxPortProgram_run, ctxOfProgram_run, dropP_run, natProgram_run, matePort_run, capNodeP_run, mate]
  rw [rotKP_run _ _ _ hk, ctxAddr_ctxOf]
  rfl

/-- The input of one step: the nodes and the tables. -/
abbrev stepInBits : BitEncoding (List RNode × TrackTables) :=
  prodBitEncoding (listBitEncoding rnodeBits) trackTablesBits

/-- A payload without entries. -/
def dKt : KtRep := ([], [], [], [], [])

/-- **One tracked step on tokens** (`elimStepR`). -/
def elimStepP : Program (List RNode × TrackTables) (List RNode) stepInBits (listBitEncoding rnodeBits) :=
  let I := stepInBits
  let nodes : Program _ (List RNode) I (listBitEncoding rnodeBits) := fstK idK
  let FB := prodBitEncoding PB (prodBitEncoding rnodeBits (prodBitEncoding rnodeBits (listBitEncoding rnodeBits)))
  let CB := prodBitEncoding PB (prodBitEncoding rnodeBits (listBitEncoding rnodeBits))
  let fused : Program (((ℕ × Bool) × RNode × RNode × List RNode) × (List RNode × TrackTables)) (List RNode)
      (prodBitEncoding FB I) (listBitEncoding rnodeBits) :=
    let r : Program _ _ (prodBitEncoding FB I) FB := fstK idK
    consP (fuseP.comp (((fstK r).fanout ((fstK (sndK r)).fanout (fstK (sndK (sndK r))))).fanout
      (sndK (sndK idK)))) (sndK (sndK (sndK r)))
  let capped : Program (((ℕ × Bool) × RNode × List RNode) × (List RNode × TrackTables)) (List RNode)
      (prodBitEncoding CB I) (listBitEncoding rnodeBits) :=
    let r : Program _ _ (prodBitEncoding CB I) CB := fstK idK
    consP (capLoopP.comp (((fstK r).fanout (fstK (sndK r))).fanout (sndK (sndK idK)))) (sndK (sndK r))
  optCase ((CoreProg.fuseSplitGP ktRepBits dKt).comp nodes) ((0, false), ([], dKt), ([], dKt), []) fused
    (optCase ((CoreProg.capSplitGP ktRepBits dKt).comp nodes) ((0, false), ([], dKt), []) capped nodes)

/-- Running the program `elimStepP` on `(nodes, tt)` returns `elimStepR tt nodes`. -/
theorem elimStepP_run (nodes : List RNode) (tt : TrackTables) : elimStepP.run (nodes, tt) = elimStepR tt nodes := by
  simp only [elimStepP]
  rw [optCase_run]
  simp only [Program.comp_run, fstK_run, Program.identity_run, CoreProg.fuseSplitGP_run]
  unfold elimStepR
  cases hf : fuseSplit nodes with
  | some r =>
    obtain ⟨q, x, y, rest⟩ := r
    obtain ⟨-, hq, -⟩ := fuseSplit_spec hf
    simp only [consP_run, Program.comp_run, Program.fanout_run, fstK_run, sndK_run, Program.identity_run]
    rw [fuseP_run _ _ _ _ _ hq]
  | none =>
    simp only
    rw [optCase_run]
    simp only [Program.comp_run, fstK_run, Program.identity_run, CoreProg.capSplitGP_run]
    cases capSplit nodes with
    | some r =>
      obtain ⟨q, x, rest⟩ := r
      simp only [consP_run, Program.comp_run, Program.fanout_run, fstK_run, sndK_run, Program.identity_run]
      rw [capLoopP_run]
    | none => rfl

end Steps

end CutGraph

end SymPlGH.Record.Direct
