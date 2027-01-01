module

public import SymPlGH.Even.Direct.RunStepProgram
public import SymPlGH.Algorithm.Bands.FnValues

/-!
# Systems of band addresses and their records as data

See Lemma 14.34. A power or a whole block of a
function program has one address. The bit encodings of a system of band addresses (`sysNB`), of the nodes of a function
program over codes with an encoding (`fnNodeBits`) and of the records of the run steps on addresses (`crecBits`); the
shape of a system of addresses as a marked system (`boolViewProgram`), the address of a band (`fnAtProgram`), and the
records built from their fields (`isoRecFProgram`, `moveRecFProgram`, `batchRecFProgram`), each a structured program
whose run is the operation.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.CompileProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct
open SymPlGH.Algorithm.Bands

/-! ## Systems of band addresses -/

/-- The encoding of a band of addresses: its length, sign and address. -/
abbrev bandNB : BitEncoding (Band ℕ) := prodBitEncoding NB (prodBitEncoding BB NB)

/-- **The bit encoding of a system of band addresses**: the bands, the source line and the image line. -/
abbrev sysNB : BitEncoding (System ℕ) := prodBitEncoding (listBitEncoding bandNB) (prodBitEncoding LNB LNB)

/-- The bands of a system of addresses. -/
def bandsNProgram : Program (System ℕ) (List (Band ℕ)) sysNB (listBitEncoding bandNB) := projectFirst _ _

/-- The source line of a system of addresses. -/
def srcNProgram : Program (System ℕ) (List ℕ) sysNB LNB := (projectFirst LNB LNB).comp (projectSecond _ _)

/-- The image line of a system of addresses. -/
def imgNProgram : Program (System ℕ) (List ℕ) sysNB LNB := (projectSecond LNB LNB).comp (projectSecond _ _)

/-- Running the program `bandsNProgram` on `S` returns `S.bands`. -/
@[simp] theorem bandsNProgram_run (S : System ℕ) : bandsNProgram.run S = S.bands := rfl
/-- Running the program `srcNProgram` on `S` returns `S.src`. -/
@[simp] theorem srcNProgram_run (S : System ℕ) : srcNProgram.run S = S.src := rfl
/-- Running the program `imgNProgram` on `S` returns `S.img`. -/
@[simp] theorem imgNProgram_run (S : System ℕ) : imgNProgram.run S = S.img := rfl

/-- A band of addresses with its address forgotten. -/
def bandBoolProgram : Program (Band ℕ) (Band Bool) bandNB bandB :=
  (projectFirst NB _).fanout (((projectFirst BB NB).comp (projectSecond _ _)).fanout (constant bandNB BB false))

/-- Running the program `bandBoolProgram` on `b` returns `(b.1, b.2.1, false)`. -/
@[simp] theorem bandBoolProgram_run (b : Band ℕ) : bandBoolProgram.run b = (b.1, b.2.1, false) := rfl

/-- **The shape of a system of addresses**: the marked system with no marks. -/
def boolViewProgram : Program (System ℕ) (System Bool) sysNB sysB :=
  ((mapFramedList bandBoolProgram).comp bandsNProgram).fanout (projectSecond _ _)

/-- Running the program `boolViewProgram` on `S` returns `boolView S`. -/
theorem boolViewProgram_run (S : System ℕ) : boolViewProgram.run S = boolView S := by
  simp only [boolViewProgram, Program.comp_run, Program.fanout_run, mapFramedList_run, bandsNProgram_run,
    projectSecond_run]
  rfl

/-- **The address of a band**, input `(i, S)`: zero off the table. -/
def fnAtProgram : Program (ℕ × System ℕ) ℕ (prodBitEncoding NB sysNB) NB :=
  (projectSecond BB NB).comp ((projectSecond NB _).comp ((selectFramedListGetD bandNB (0, false, 0)).comp
    ((projectFirst _ _).fanout (bandsNProgram.comp (projectSecond _ _)))))

/-- Running the program `fnAtProgram` on `(i, S)` returns `S.fnAt i`. -/
theorem fnAtProgram_run (i : ℕ) (S : System ℕ) : fnAtProgram.run (i, S) = S.fnAt i := by
  simp only [fnAtProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    selectFramedListGetD_run, bandsNProgram_run]
  unfold System.fnAt System.fnOf
  cases S.bands[i]? <;> rfl

/-- The length of a band of addresses, input `(i, S)`. -/
def lenOfNProgram : Program (ℕ × System ℕ) ℕ (prodBitEncoding NB sysNB) NB :=
  lenOfProgram.comp ((projectFirst _ _).fanout (boolViewProgram.comp (projectSecond _ _)))

/-- Running the program `lenOfNProgram` on `(i, S)` returns `S.lenOf i`. -/
theorem lenOfNProgram_run (i : ℕ) (S : System ℕ) : lenOfNProgram.run (i, S) = S.lenOf i := by
  simp only [lenOfNProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    boolViewProgram_run, lenOfProgram_run, System.lenOf_boolView]

/-! ## Nodes of function programs -/

section Fn

variable {B : Type}

/-- **The code of a node of a function program**: the base code, or the two composed addresses. -/
def fnNodeCode : FnNode B → Option B × ℕ × ℕ
  | .base b => (some b, 0, 0)
  | .comp a c => (none, a, c)

/-- The node of a code. -/
def fnNodeOfCode : Option B × ℕ × ℕ → FnNode B
  | (some b, _, _) => .base b
  | (none, a, c) => .comp a c

/-- The encoding of the code of a node of a function program. -/
abbrev fNCB (eB : BitEncoding B) : BitEncoding (Option B × ℕ × ℕ) :=
  prodBitEncoding (optionBitEncoding eB) (prodBitEncoding NB NB)

/-- **The bit encoding of a node of a function program** over codes encoded by `eB`. -/
def fnNodeBits (eB : BitEncoding B) : BitEncoding (FnNode B) where
  encode x := (fNCB eB).encode (fnNodeCode x)
  decode bits := ((fNCB eB).decode bits).map fnNodeOfCode
  decode_encode x := by
    rw [Computability.Encoding.decode_encode]
    cases x <;> rfl

/-- The bit size of a function node is the size of its code. -/
theorem fnNodeBits_size (eB : BitEncoding B) (x : FnNode B) : (fnNodeBits eB).size x = (fNCB eB).size (fnNodeCode x) :=
  rfl

/-- **A composite node**, input `(a, c)`. -/
def compNodeProgram (eB : BitEncoding B) : Program (ℕ × ℕ) (FnNode B) (prodBitEncoding NB NB) (fnNodeBits eB) :=
  let I := prodBitEncoding NB NB
  let code : Program _ (Option B × ℕ × ℕ) I (fNCB eB) := (constant I (optionBitEncoding eB) none).fanout
    (Program.identity I)
  Structured.Program.ofEncodedWord (fnNodeBits eB) ((encodeAsBits (fNCB eB)).comp code)
    (fun x => .comp x.1 x.2)
    fun x => by
      simp only [Program.comp_run, encodeAsBits_run, code, Program.fanout_run, constant_run, Program.identity_run]
      rfl

/-- Running the program `compNodeProgram eB` on `(a, c)` returns `.comp a c`. -/
@[simp] theorem compNodeProgram_run (eB : BitEncoding B) (a c : ℕ) :
    (compNodeProgram eB).run (a, c) = .comp a c := rfl

end Fn

/-! ## Records of the run steps on addresses -/

/-- The encoding of a slice with its address. -/
abbrev cSlB : BitEncoding (ℕ × ℕ × Bool × ℕ) := prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding BB NB))

/-- **The code of a record on addresses**: a tag, three numbers, two bits and the slices. -/
def crecCode : CRecord ℕ → ℕ × ℕ × ℕ × ℕ × Bool × Bool × List (ℕ × ℕ × Bool × ℕ)
  | .iso w ρ f => (0, w, 0, f, ρ, false, [])
  | .move l s ρ f => (1, l, s, f, ρ, false, [])
  | .batch k t sl img => (2, k, 0, t, false, img, sl)

/-- The record of a code. -/
def crecDecode : ℕ × ℕ × ℕ × ℕ × Bool × Bool × List (ℕ × ℕ × Bool × ℕ) → Option (CRecord ℕ)
  | (0, w, _, f, ρ, _, _) => some (.iso w ρ f)
  | (1, l, s, f, ρ, _, _) => some (.move l s ρ f)
  | (2, k, _, t, _, img, sl) => some (.batch k t sl img)
  | _ => none

/-- The encoding of the code of a record on addresses. -/
abbrev cRCB : BitEncoding (ℕ × ℕ × ℕ × ℕ × Bool × Bool × List (ℕ × ℕ × Bool × ℕ)) :=
  prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding BB
    (prodBitEncoding BB (listBitEncoding cSlB))))))

/-- **The bit encoding of a record on addresses.** -/
def crecBits : BitEncoding (CRecord ℕ) where
  encode x := cRCB.encode (crecCode x)
  decode bits := (cRCB.decode bits).bind crecDecode
  decode_encode x := by
    rw [Computability.Encoding.decode_encode]
    cases x <;> rfl

/-- The bit size of a record is the size of its code. -/
theorem crecBits_size (x : CRecord ℕ) : crecBits.size x = cRCB.size (crecCode x) := rfl

/-- Read a record on addresses as its code (the same bits). -/
def crecCodeProgram : Program (CRecord ℕ) (ℕ × ℕ × ℕ × ℕ × Bool × Bool × List (ℕ × ℕ × Bool × ℕ)) crecBits cRCB :=
  Structured.Program.ofEncodedWord cRCB (encodeAsBits crecBits) crecCode fun _ => rfl

/-- Running the program `crecCodeProgram` on `x` returns `crecCode x`. -/
@[simp] theorem crecCodeProgram_run (x : CRecord ℕ) : crecCodeProgram.run x = crecCode x := rfl

/-- **An isolation record on addresses**, input `(w, ρ, f)`. -/
def isoRecFProgram : Program (ℕ × Bool × ℕ) (CRecord ℕ) (prodBitEncoding NB (prodBitEncoding BB NB)) crecBits :=
  let I := prodBitEncoding NB (prodBitEncoding BB NB)
  let code : Program _ (ℕ × ℕ × ℕ × ℕ × Bool × Bool × List (ℕ × ℕ × Bool × ℕ)) I cRCB :=
    (constant I NB 0).fanout ((projectFirst _ _).fanout ((constant I NB 0).fanout
      (((projectSecond BB NB).comp (projectSecond _ _)).fanout (((projectFirst BB NB).comp (projectSecond _ _)).fanout
        ((constant I BB false).fanout (constant I (listBitEncoding cSlB) []))))))
  Structured.Program.ofEncodedWord crecBits ((encodeAsBits cRCB).comp code) (fun x => .iso x.1 x.2.1 x.2.2)
    fun x => by
      simp only [Program.comp_run, encodeAsBits_run, code, Program.fanout_run, constant_run, projectFirst_run,
        projectSecond_run]
      rfl

/-- Running the program `isoRecFProgram` on `(w, ρ, f)` returns `.iso w ρ f`. -/
@[simp] theorem isoRecFProgram_run (w : ℕ) (ρ : Bool) (f : ℕ) : isoRecFProgram.run (w, ρ, f) = .iso w ρ f := rfl

/-- **A move record on addresses**, input `(l, s, ρ, f)`. -/
def moveRecFProgram : Program (ℕ × ℕ × Bool × ℕ) (CRecord ℕ) cSlB crecBits :=
  let I := cSlB
  let code : Program _ (ℕ × ℕ × ℕ × ℕ × Bool × Bool × List (ℕ × ℕ × Bool × ℕ)) I cRCB :=
    (constant I NB 1).fanout ((projectFirst _ _).fanout (((projectFirst NB _).comp (projectSecond _ _)).fanout
      (((projectSecond BB NB).comp ((projectSecond NB _).comp (projectSecond _ _))).fanout
        (((projectFirst BB NB).comp ((projectSecond NB _).comp (projectSecond _ _))).fanout
          ((constant I BB false).fanout (constant I (listBitEncoding cSlB) []))))))
  Structured.Program.ofEncodedWord crecBits ((encodeAsBits cRCB).comp code)
    (fun x => .move x.1 x.2.1 x.2.2.1 x.2.2.2)
    fun x => by
      simp only [Program.comp_run, encodeAsBits_run, code, Program.fanout_run, constant_run, projectFirst_run,
        projectSecond_run]
      rfl

/-- Running the program `moveRecFProgram` on `(l, s, ρ, f)` returns `.move l s ρ f`. -/
@[simp] theorem moveRecFProgram_run (l s : ℕ) (ρ : Bool) (f : ℕ) : moveRecFProgram.run (l, s, ρ, f) = .move l s ρ f :=
  rfl

/-- **A batch record on addresses**, input `(k, t, slices, img)`. -/
def batchRecFProgram : Program (ℕ × ℕ × List (ℕ × ℕ × Bool × ℕ) × Bool) (CRecord ℕ)
    (prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding (listBitEncoding cSlB) BB))) crecBits :=
  let I := prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding (listBitEncoding cSlB) BB))
  let code : Program _ (ℕ × ℕ × ℕ × ℕ × Bool × Bool × List (ℕ × ℕ × Bool × ℕ)) I cRCB :=
    (constant I NB 2).fanout ((projectFirst _ _).fanout ((constant I NB 0).fanout
      (((projectFirst NB _).comp (projectSecond _ _)).fanout ((constant I BB false).fanout
        (((projectSecond _ BB).comp ((projectSecond NB _).comp (projectSecond _ _))).fanout
          ((projectFirst _ BB).comp ((projectSecond NB _).comp (projectSecond _ _))))))))
  Structured.Program.ofEncodedWord crecBits ((encodeAsBits cRCB).comp code)
    (fun x => .batch x.1 x.2.1 x.2.2.1 x.2.2.2)
    fun x => by
      simp only [Program.comp_run, encodeAsBits_run, code, Program.fanout_run, constant_run, projectFirst_run,
        projectSecond_run]
      rfl

/-- Running the program `batchRecFProgram` on `(k, t, sl, img)` returns `.batch k t sl img`. -/
@[simp] theorem batchRecFProgram_run (k t : ℕ) (sl : List (ℕ × ℕ × Bool × ℕ)) (img : Bool) :
    batchRecFProgram.run (k, t, sl, img) = .batch k t sl img := rfl

end SymPlGH.Record.Direct.CompileProg
