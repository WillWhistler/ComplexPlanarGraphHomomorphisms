module

public import SymPlGH.Even.Direct.Compile.CompileProgramDeco

/-!
# The labelled program and the ribbon addresses of a drawing as programs

Lemma 14.23: the labelled word program of the compilation is the word
program of the drawing with one empty node added (`liftWords (p.1.1 ++ [empty])`), and a ribbon lies at
its address in the drawing, capped by the address of the empty node. `drawingProgProgram` and
`drawingAddrProgram` compute them; the address map is the lookup in the table `drawingAddrTable p`
(`tableAddr_drawingAddrTable`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.CompileProg

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct

/-- The code of the lift of a word node, from its code. -/
def liftCode (c : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ × Bool :=
  if c.1 = 1 then (1,c.2.1,0,0,false) else if c.1 = 2 then (1,c.2.1,0,0,true)
  else if c.1 = 3 then (2,c.2.1,c.2.2,0,false) else if c.1 = 4 then (3,c.2.1,0,0,false) else (0,0,0,0,false)

/-- Lifting a word node code is the code of the lifted node. -/
theorem liftCode_code (x : WordNode ℕ ℕ) : liftCode (wordNodeCode x) = decoNodeCode (liftWordNode x) := by
  rcases x with _ | ⟨a,_ | _⟩ | ⟨l,r⟩ | i <;> rfl

/-- The code of the lift of a word node. -/
def liftCodeProgram : Program (WordNode ℕ ℕ) (ℕ × ℕ × ℕ × ℕ × Bool) wordNodeBits dCB :=
  let I := wordNodeBits
  let c : Program _ (ℕ × ℕ × ℕ) I CodeB := wordNodeCodeProgram
  let t : Program _ ℕ I NB := (projectFirst NB _).comp c
  let a : Program _ ℕ I NB := (projectFirst NB NB).comp ((projectSecond NB _).comp c)
  let b : Program _ ℕ I NB := (projectSecond NB NB).comp ((projectSecond NB _).comp c)
  let isTag (k : ℕ) : Program _ Bool I BB := equal.comp (t.fanout (constant I NB k))
  let code (x y z : Program _ ℕ I NB) (o : Bool) : Program _ (ℕ × ℕ × ℕ × ℕ × Bool) I dCB :=
    x.fanout (y.fanout (z.fanout ((constant I NB 0).fanout (constant I BB o))))
  let zero : Program _ ℕ I NB := constant I NB 0
  ifProgram (isTag 1) (code (constant I NB 1) a zero false) (ifProgram (isTag 2) (code (constant I NB 1) a zero true)
    (ifProgram (isTag 3) (code (constant I NB 2) a b false) (ifProgram (isTag 4) (code (constant I NB 3) a zero false)
      (code zero zero zero false))))

/-- Running the program `liftCodeProgram` on `x` returns `decoNodeCode (liftWordNode x)`. -/
theorem liftCodeProgram_run (x : WordNode ℕ ℕ) : liftCodeProgram.run x = decoNodeCode (liftWordNode x) := by
  rw [← liftCode_code]
  rcases x with _ | ⟨a,_ | _⟩ | ⟨l,r⟩ | i <;>
    simp [liftCodeProgram, liftCode, wordNodeCode, equal_run, constant_run, projectFirst_run, projectSecond_run]

/-- **The labelled program of a drawing**: its word program and one empty node, lifted. -/
def drawingProgProgram : Program MacroState DecoProgram macroStateBits decoProgramBits :=
  let I := macroStateBits
  let ws : Program _ WordProgram I WPB := (projectFirst _ _).comp (projectFirst _ _)
  let codes : Program _ (List (ℕ × ℕ × ℕ × ℕ × Bool)) I (listBitEncoding dCB) :=
    (appendFramedList dCB).comp (((mapFramedList liftCodeProgram).comp ws).fanout
      (constant I (listBitEncoding dCB) [(0,0,0,0,false)]))
  Structured.Program.ofEncodedWord decoProgramBits ((encodeAsBits (listBitEncoding dCB)).comp codes)
    (fun p => liftWords (p.1.1 ++ [WordNode.empty])) fun p => by
      have : codes.run p = (liftWords (p.1.1 ++ [WordNode.empty])).map decoNodeCode := by
        simp [codes, ws, liftWords, appendFramedList_run, mapFramedList_run, constant_run, projectFirst_run,
          liftCodeProgram_run, liftWordNode, decoNodeCode, Function.comp_def]
      simp only [Program.comp_run, encodeAsBits_run, this]
      exact listBitEncoding_encode_map_of_encode_eq decoNodeBits dCB decoNodeCode (fun _ => rfl) _

/-- Running the program `drawingProgProgram` on `p` returns `liftWords (p.1.1 ++ [WordNode.empty])`. -/
theorem drawingProgProgram_run (p : MacroState) :
    drawingProgProgram.run p = liftWords (p.1.1 ++ [WordNode.empty]) := rfl

/-- The ribbon address table of a drawing, each address capped by the address of the empty node. -/
def drawingAddrTable (p : MacroState) : List (ℕ × ℕ) := p.1.2.1.map fun r => (r.1,min r.2 p.1.1.length)

/-- Looking up in a table with values capped at `L` gives the capped value. -/
theorem lookup_map_min (L : ℕ) (e : ℕ) : ∀ t : List (ℕ × ℕ),
    (t.map fun r => (r.1,min r.2 L)).lookup e = (t.lookup e).map fun v => min v L
  | [] => rfl
  | r :: t => by
    by_cases h : e = r.1
    · subst h; simp [List.lookup]
    · have hb : (e == r.1) = false := by simp [h]
      simp only [List.map_cons, List.lookup, hb]
      exact lookup_map_min L e t

/-- **The ribbon addresses of the drawing are lookups in its capped table.** -/
theorem tableAddr_drawingAddrTable (p : MacroState) (e : ℕ) :
    tableAddr (drawingAddrTable p) e = min ((p.1.2.1.lookup e).getD 0) p.1.1.length := by
  unfold tableAddr drawingAddrTable
  rw [lookup_map_min]
  cases p.1.2.1.lookup e <;> simp

/-- **The ribbon address table of a drawing.** -/
def drawingAddrProgram : Program MacroState (List (ℕ × ℕ)) macroStateBits tableB :=
  let I := macroStateBits
  let L : Program _ ℕ I NB := (lengthFramedList wordNodeBits).comp ((projectFirst _ _).comp (projectFirst _ _))
  let tbl : Program _ (List (ℕ × ℕ)) I tableB := (projectFirst tableB _).comp ((projectSecond _ _).comp (projectFirst _ _))
  let entry : Program ((ℕ × ℕ) × ℕ) (ℕ × ℕ) (prodBitEncoding (prodBitEncoding NB NB) NB) (prodBitEncoding NB NB) :=
    ((projectFirst NB NB).comp (projectFirst _ _)).fanout
      (ifProgram (lessThan.comp (((projectSecond NB NB).comp (projectFirst _ _)).fanout (projectSecond _ _)))
        ((projectSecond NB NB).comp (projectFirst _ _)) (projectSecond _ _))
  (mapFramedList entry).comp ((attachRetainedToFramedList (prodBitEncoding NB NB) NB).comp (tbl.fanout L))

/-- Running the program `drawingAddrProgram` on `p` returns `drawingAddrTable p`. -/
theorem drawingAddrProgram_run (p : MacroState) : drawingAddrProgram.run p = drawingAddrTable p := by
  simp only [drawingAddrProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    lengthFramedList_run, mapFramedList_run, attachRetainedToFramedList_run, List.map_map, drawingAddrTable]
  apply List.map_congr_left
  intro r _
  simp only [Function.comp_apply, Program.fanout_run, Program.comp_run, projectFirst_run, projectSecond_run,
    ifProgram_run, lessThan_run]
  by_cases h : r.2 < p.1.1.length
  · simp [h, Nat.min_eq_left (Nat.le_of_lt h)]
  · simp [h, Nat.min_eq_right (Nat.le_of_not_lt h)]

end SymPlGH.Record.Direct.CompileProg
