module

public import SymPlGH.Even.Direct.Compile.CompileProgramReads

/-!
# Decorated word programs as programs

See Lemma 14.34. The bit encoding of decorated word programs (`decoNodeBits`: one code of
a tag, three numbers and an orientation per node), and the erasure of a decorated program to its word
program (`eraseProgram`, whose run is `eraseDecorated`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured

/-- The code of a node of a decorated word program. -/
def decoNodeCode : DecoNode → ℕ × ℕ × ℕ × ℕ × Bool
  | .empty => (0,0,0,0,false)
  | .letter ((x,o),(y,z)) => (1,x,y,z,o)
  | .cat l r => (2,l,r,0,false)
  | .dual i => (3,i,0,0,false)
  | .deco h i => (4,h,i,0,false)

/-- The node of a code. -/
def decoNodeDecode : ℕ × ℕ × ℕ × ℕ × Bool → Option DecoNode
  | (0,_,_,_,_) => some .empty
  | (1,x,y,z,o) => some (.letter ((x,o),(y,z)))
  | (2,l,r,_,_) => some (.cat l r)
  | (3,i,_,_,_) => some (.dual i)
  | (4,h,i,_,_) => some (.deco h i)
  | _ => none

/-- The bit encoding of a code of a decorated node. -/
abbrev decoCodeBits : BitEncoding (ℕ × ℕ × ℕ × ℕ × Bool) :=
  prodBitEncoding natBitEncoding (prodBitEncoding natBitEncoding (prodBitEncoding natBitEncoding
    (prodBitEncoding natBitEncoding boolBitEncoding)))

/-- **The bit encoding of a node of a decorated word program.** -/
def decoNodeBits : BitEncoding DecoNode where
  encode x := decoCodeBits.encode (decoNodeCode x)
  decode bits := (decoCodeBits.decode bits).bind decoNodeDecode
  decode_encode x := by
    rw [Computability.Encoding.decode_encode]
    rcases x with _ | ⟨⟨x,o⟩,⟨y,z⟩⟩ | ⟨l,r⟩ | i | ⟨h,i⟩ <;> rfl

/-- The bit encoding of a decorated word program. -/
abbrev decoProgramBits : BitEncoding DecoProgram := listBitEncoding decoNodeBits

namespace CompileProg

/-- The bit encoding of a decorated node code. -/
abbrev dCB : BitEncoding (ℕ × ℕ × ℕ × ℕ × Bool) := decoCodeBits

/-- Read a decorated node as its code (the same bits). -/
def decoCodeProgram : Program DecoNode (ℕ × ℕ × ℕ × ℕ × Bool) decoNodeBits dCB :=
  Structured.Program.ofEncodedWord dCB (encodeAsBits decoNodeBits) decoNodeCode fun _ => rfl

/-- Running the program `decoCodeProgram` on `x` returns `decoNodeCode x`. -/
@[simp] theorem decoCodeProgram_run (x : DecoNode) : decoCodeProgram.run x = decoNodeCode x := rfl
/-- The code of the erasure of a node at its address, from its code. -/
def eraseCode (k : ℕ) (c : ℕ × ℕ × ℕ × ℕ × Bool) : ℕ × ℕ × ℕ :=
  if c.1 = 1 then (if c.2.2.2.2 then 2 else 1,c.2.1,0)
  else if c.1 = 2 then (3,c.2.1,c.2.2.1)
  else if c.1 = 3 then (4,c.2.1,0)
  else if c.1 = 4 then (3,c.2.2.1,k)
  else (0,0,0)


/-- `(k, node) ↦` the code of the erasure of the node at the address `k`. -/
def eraseEntryProgram : Program (ℕ × DecoNode) (ℕ × ℕ × ℕ) (prodBitEncoding NB decoNodeBits) CodeB :=
  let I := prodBitEncoding NB decoNodeBits
  let k : Program _ ℕ I NB := projectFirst _ _
  let c : Program _ (ℕ × ℕ × ℕ × ℕ × Bool) I dCB := decoCodeProgram.comp (projectSecond _ _)
  let tag : Program _ ℕ I NB := (projectFirst NB _).comp c
  let a1 : Program _ ℕ I NB := (projectFirst NB _).comp ((projectSecond NB _).comp c)
  let a2 : Program _ ℕ I NB := (projectFirst NB _).comp ((projectSecond NB _).comp ((projectSecond NB _).comp c))
  let o : Program _ Bool I BB := (projectSecond NB BB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp
    ((projectSecond NB _).comp c)))
  let isTag (t : ℕ) : Program _ Bool I BB := equal.comp (tag.fanout (constant I NB t))
  let code (x y z : Program _ ℕ I NB) : Program _ (ℕ × ℕ × ℕ) I CodeB := x.fanout (y.fanout z)
  let zero : Program _ ℕ I NB := constant I NB 0
  ifProgram (isTag 1) (code (ifProgram o (constant I NB 2) (constant I NB 1)) a1 zero)
    (ifProgram (isTag 2) (code (constant I NB 3) a1 a2)
      (ifProgram (isTag 3) (code (constant I NB 4) a1 zero)
        (ifProgram (isTag 4) (code (constant I NB 3) a2 k) (code zero zero zero))))

/-- Running the program `eraseEntryProgram` on `(k,x)` returns `wordNodeCode (x.eraseAt k)`. -/
theorem eraseEntryProgram_run (k : ℕ) (x : DecoNode) : eraseEntryProgram.run (k,x) = wordNodeCode (x.eraseAt k) := by
  simp only [eraseEntryProgram, ifProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    decoCodeProgram_run, equal_run, constant_run]
  rcases x with _ | ⟨⟨x,o⟩,⟨y,z⟩⟩ | ⟨l,r⟩ | i | ⟨h,i⟩
  · simp [decoNodeCode, DecoNode.eraseAt, wordNodeCode]
  · cases o <;> simp [decoNodeCode, DecoNode.eraseAt, wordNodeCode]
  · simp [decoNodeCode, DecoNode.eraseAt, wordNodeCode]
  · simp [decoNodeCode, DecoNode.eraseAt, wordNodeCode]
  · simp [decoNodeCode, DecoNode.eraseAt, wordNodeCode]

/-- **The erasure of a decorated word program**, as the codes of its nodes. -/
def eraseCodesProgram : Program DecoProgram (List (ℕ × ℕ × ℕ)) decoProgramBits (listBitEncoding CodeB) :=
  (mapFramedList eraseEntryProgram).comp (enumerateFramedList decoNodeBits)

/-- Running the program `eraseCodesProgram` on `ps` returns `(eraseDecorated ps).map wordNodeCode`. -/
theorem eraseCodesProgram_run (ps : DecoProgram) :
    eraseCodesProgram.run ps = (eraseDecorated ps).map wordNodeCode := by
  simp only [eraseCodesProgram, Program.comp_run, enumerateFramedList_run, mapFramedList_run, eraseDecorated]
  apply List.ext_getElem <;> simp [eraseEntryProgram_run]

/-- **The erasure of a decorated word program** (`eraseDecorated`). -/
def eraseProgram : Program DecoProgram WordProgram decoProgramBits WPB :=
  Structured.Program.ofEncodedWord WPB ((encodeAsBits (listBitEncoding CodeB)).comp eraseCodesProgram) eraseDecorated
    fun ps => by
      simp only [Program.comp_run, encodeAsBits_run, eraseCodesProgram_run]
      exact (listBitEncoding_encode_map_of_encode_eq wordNodeBits CodeB wordNodeCode (fun _ => rfl) _)

/-- Running the program `eraseProgram` on `ps` returns `eraseDecorated ps`. -/
@[simp] theorem eraseProgram_run (ps : DecoProgram) : eraseProgram.run ps = eraseDecorated ps := rfl

end CompileProg

end SymPlGH.Record.Direct
