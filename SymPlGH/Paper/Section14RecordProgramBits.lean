module

public import SymPlGH.Paper.Section14RecordP1Bits
public import SymPlGH.Complexity.EncodingTransport
public import SymPlGH.Complexity.Structured.OfPolytime
public import SymPlGH.Even.Direct.Core.CoreListOps

/-!
# The record as data of the machines (proof of Lemma 14.23)

The machines of the run read and write a record field by field. Its encoding `recordData` writes the fields of the
record (`Record.fields`) as nested pairs and lists: the dart code by its five fields, a tree by its tokens
(`RTree.code`), an item, a base-vector form and a node of an expression by their fields, and the program by
`wordNodeBits`. The machines that read a field (`graphP`, `vertexTreesP`, …) and the machine that assembles a record
from its fields (`recordP`) change no bit.

`castP` reads the output of a machine as another value with the same bits; `castInP` does the same for the input.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured

/-! ## Machines that change no bit -/

/-- A machine read with another output of the same bits. -/
def castP {I A B : Type} {eI : BitEncoding I} {eA : BitEncoding A} (eB : BitEncoding B)
    (p : Program I A eI eA) (f : I → B) (h : ∀ i, eA.encode (p.run i) = eB.encode (f i)) : Program I B eI eB :=
  Program.ofPolytime eI eB f
    (PolytimeComputable.transport_encoding (rawFunction := p.run) id f (fun _ => rfl) h p.polytime)

@[simp] theorem castP_run {I A B : Type} {eI : BitEncoding I} {eA : BitEncoding A} (eB : BitEncoding B)
    (p : Program I A eI eA) (f : I → B) (h : ∀ i, eA.encode (p.run i) = eB.encode (f i)) (i : I) :
    (castP eB p f h).run i = f i := rfl

/-- A machine read with another input of the same bits. -/
def castInP {I J A : Type} {eI : BitEncoding I} {eA : BitEncoding A} (eJ : BitEncoding J)
    (p : Program I A eI eA) (g : J → I) (h : ∀ j, eI.encode (g j) = eJ.encode j) : Program J A eJ eA :=
  Program.ofPolytime eJ eA (p.run ∘ g)
    (PolytimeComputable.transport_encoding (rawFunction := p.run) g (p.run ∘ g) h (fun _ => rfl) p.polytime)

@[simp] theorem castInP_run {I J A : Type} {eI : BitEncoding I} {eA : BitEncoding A} (eJ : BitEncoding J)
    (p : Program I A eI eA) (g : J → I) (h : ∀ j, eI.encode (g j) = eJ.encode j) (j : J) :
    (castInP eJ p g h).run j = p.run (g j) := rfl

/-- The encoding of a type through an injective map into an encoded type: the bits of the image. -/
def injBits {α β : Type} (e : BitEncoding β) (f : α → β) (hf : Function.Injective f) : BitEncoding α where
  encode a := e.encode (f a)
  decode bits := by
    classical
    exact (e.decode bits).bind fun b => if h : ∃ a, f a = b then some h.choose else none
  decode_encode a := by
    classical
    simp only [Computability.Encoding.decode_encode, Option.bind_some]
    split_ifs with h
    · exact congrArg some (hf h.choose_spec)
    · exact absurd ⟨a, rfl⟩ h

@[simp] theorem injBits_encode {α β : Type} (e : BitEncoding β) (f : α → β) (hf : Function.Injective f) (a : α) :
    (injBits e f hf).encode a = e.encode (f a) := rfl

theorem injBits_size {α β : Type} (e : BitEncoding β) (f : α → β) (hf : Function.Injective f) (a : α) :
    (injBits e f hf).size a = e.size (f a) := rfl

/-- The machine that writes a value of `injBits` as its image. -/
def injOutP {α β : Type} (e : BitEncoding β) (f : α → β) (hf : Function.Injective f) :
    Program α β (injBits e f hf) e :=
  castP e (Program.identity (injBits e f hf)) f fun _ => rfl

@[simp] theorem injOutP_run {α β : Type} (e : BitEncoding β) (f : α → β) (hf : Function.Injective f) (a : α) :
    (injOutP e f hf).run a = f a := rfl

/-! ## The encodings of the parts of a record -/

/-- Numbers. -/
abbrev NB : BitEncoding ℕ := natBitEncoding
/-- Booleans. -/
abbrev BB : BitEncoding Bool := boolBitEncoding
/-- Lists of numbers. -/
abbrev LNB : BitEncoding (List ℕ) := listBitEncoding natBitEncoding

theorem RTree.code_injective : Function.Injective RTree.code := rtree_prefixFree.injective

/-- **A tree**: its tokens. -/
def rtreeBits : BitEncoding RTree := injBits LNB RTree.code RTree.code_injective

/-- The fields of a node of an expression. -/
abbrev enodeFieldsBits : BitEncoding ENodeFields :=
  prodBitEncoding NB (prodBitEncoding LNB (prodBitEncoding LNB (prodBitEncoding LNB (optionBitEncoding rtreeBits))))

theorem ENode.fields_injective : Function.Injective ENode.fields := by
  intro a b h
  have ha : ENode.ofFields a.fields = some a := by
    cases a with
    | transport p w inv => cases inv <;> rfl
    | _ => rfl
  have hb : ENode.ofFields b.fields = some b := by
    cases b with
    | transport p w inv => cases inv <;> rfl
    | _ => rfl
  rw [h, hb] at ha
  exact (Option.some.inj ha).symm

/-- **A node of an expression**: its fields. -/
def enodeBits : BitEncoding ENode := injBits enodeFieldsBits ENode.fields ENode.fields_injective

/-- The fields of an item. -/
def RItem.toFields (i : RItem) : ℕ × Option Bool × ℕ := (i.key, i.side, i.node)

theorem RItem.toFields_injective : Function.Injective RItem.toFields := by
  rintro ⟨_, _, _⟩ ⟨_, _, _⟩ h
  simp only [RItem.toFields, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  rfl

/-- **An item**: its key, side and node. -/
def ritemBits : BitEncoding RItem :=
  injBits (prodBitEncoding NB (prodBitEncoding (optionBitEncoding BB) NB)) RItem.toFields RItem.toFields_injective

/-- The fields of a base-vector form. -/
def BVForm.toFields (b : BVForm) : ℕ × Option ℕ × Option ℕ × ℕ := (b.node, b.right, b.left, b.map)

theorem BVForm.toFields_injective : Function.Injective BVForm.toFields := by
  rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h
  simp only [BVForm.toFields, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  rfl

/-- **A base-vector form**: its fields. -/
def bvformBits : BitEncoding BVForm :=
  injBits (prodBitEncoding NB (prodBitEncoding (optionBitEncoding NB) (prodBitEncoding (optionBitEncoding NB) NB)))
    BVForm.toFields BVForm.toFields_injective

/-- The fields of a dart code. -/
abbrev DartFields := ℕ × List ℕ × List ℕ × List Bool × List Bool × List ℕ

/-- The encoding of the fields of a dart code. -/
abbrev dartFieldsBits : BitEncoding DartFields :=
  prodBitEncoding NB (prodBitEncoding LNB (prodBitEncoding LNB
    (prodBitEncoding (listBitEncoding BB) (prodBitEncoding (listBitEncoding BB) LNB))))

/-- The fields of a dart code. -/
def DartCode.toFields (d : DartCode) : DartFields := (d.count, d.left, d.right, d.shore, d.shaded, d.cornerNames)

/-- The dart code of its fields. -/
def DartCode.ofFields (p : DartFields) : DartCode := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2⟩

theorem DartCode.toFields_injective : Function.Injective DartCode.toFields := by
  rintro ⟨_, _, _, _, _, _⟩ ⟨_, _, _, _, _, _⟩ h
  simp only [DartCode.toFields, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
  rfl

/-- **A dart code**: its fields. -/
def dartBits : BitEncoding DartCode := injBits dartFieldsBits DartCode.toFields DartCode.toFields_injective

/-- **The program of the strings.** -/
abbrev programBits : BitEncoding WordProgram := listBitEncoding wordNodeBits

/-- A vertex tree with its root dart. -/
abbrev vtreeBits : BitEncoding (ℕ × RTree) := prodBitEncoding NB rtreeBits

/-- A stretch: its edge and its hanging trees with their sides. -/
abbrev stretchBits : BitEncoding (ℕ × List (Bool × RTree)) :=
  prodBitEncoding NB (listBitEncoding (prodBitEncoding BB rtreeBits))

/-- A face: its darts, its reading and the node of its content. -/
abbrev faceBits : BitEncoding (List ℕ × List (List RItem) × ℕ) :=
  prodBitEncoding LNB (prodBitEncoding (listBitEncoding (listBitEncoding ritemBits)) NB)

/-- The encoding of the fields of a record. -/
abbrev recordFieldsBits : BitEncoding RecordFields :=
  prodBitEncoding dartBits (prodBitEncoding (listBitEncoding vtreeBits) (prodBitEncoding (listBitEncoding stretchBits)
    (prodBitEncoding (listBitEncoding faceBits) (prodBitEncoding programBits (prodBitEncoding (listBitEncoding enodeBits)
      (prodBitEncoding (listBitEncoding bvformBits) NB))))))

/-- The record of its fields. -/
def Record.ofFields (p : RecordFields) : Record :=
  ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2⟩

theorem Record.fields_injective : Function.Injective Record.fields := by
  rintro ⟨_, _, _, _, _, _, _, _⟩ ⟨_, _, _, _, _, _, _, _⟩ h
  simp only [Record.fields, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
  rfl

/-- **The encoding of a record by its fields.** -/
def recordData : BitEncoding Record := injBits recordFieldsBits Record.fields Record.fields_injective

/-! ## Reading and writing the fields -/

section Fields

variable {I : Type} {eI : BitEncoding I}

/-- The fields of a record. -/
def fieldsP (r : Program I Record eI recordData) : Program I RecordFields eI recordFieldsBits :=
  (injOutP recordFieldsBits Record.fields Record.fields_injective).comp r

@[simp] theorem fieldsP_run (r : Program I Record eI recordData) (i : I) : (fieldsP r).run i = (r.run i).fields := rfl

/-- **A record from programs of its fields.** -/
def recordP (g : Program I DartCode eI dartBits) (v : Program I (List (ℕ × RTree)) eI (listBitEncoding vtreeBits))
    (s : Program I (List (ℕ × List (Bool × RTree))) eI (listBitEncoding stretchBits))
    (f : Program I (List (List ℕ × List (List RItem) × ℕ)) eI (listBitEncoding faceBits))
    (w : Program I WordProgram eI programBits) (e : Program I (List ENode) eI (listBitEncoding enodeBits))
    (b : Program I (List BVForm) eI (listBitEncoding bvformBits)) (q : Program I ℕ eI NB) :
    Program I Record eI recordData :=
  castP recordData (g.fanout (v.fanout (s.fanout (f.fanout (w.fanout (e.fanout (b.fanout q)))))))
    (fun i => ⟨g.run i, v.run i, s.run i, f.run i, w.run i, e.run i, b.run i, q.run i⟩) fun _ => rfl

@[simp] theorem recordP_run (g : Program I DartCode eI dartBits)
    (v : Program I (List (ℕ × RTree)) eI (listBitEncoding vtreeBits))
    (s : Program I (List (ℕ × List (Bool × RTree))) eI (listBitEncoding stretchBits))
    (f : Program I (List (List ℕ × List (List RItem) × ℕ)) eI (listBitEncoding faceBits))
    (w : Program I WordProgram eI programBits) (e : Program I (List ENode) eI (listBitEncoding enodeBits))
    (b : Program I (List BVForm) eI (listBitEncoding bvformBits)) (q : Program I ℕ eI NB) (i : I) :
    (recordP g v s f w e b q).run i = ⟨g.run i, v.run i, s.run i, f.run i, w.run i, e.run i, b.run i, q.run i⟩ := rfl

variable (r : Program I Record eI recordData)

/-- The dart code of a record. -/
def graphP : Program I DartCode eI dartBits :=
  (projectFirst dartBits _).comp (fieldsP r)

/-- The vertex trees of a record. -/
def vertexTreesP : Program I (List (ℕ × RTree)) eI (listBitEncoding vtreeBits) :=
  (projectFirst _ _).comp ((projectSecond dartBits _).comp (fieldsP r))

/-- The stretches of a record. -/
def stretchesP : Program I (List (ℕ × List (Bool × RTree))) eI (listBitEncoding stretchBits) :=
  (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond dartBits _).comp (fieldsP r)))

/-- The faces of a record. -/
def facesP : Program I (List (List ℕ × List (List RItem) × ℕ)) eI (listBitEncoding faceBits) :=
  (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond dartBits _).comp
    (fieldsP r))))

/-- The program of a record. -/
def programP : Program I WordProgram eI programBits :=
  (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp
    ((projectSecond dartBits _).comp (fieldsP r)))))

/-- The expressions of a record. -/
def exprsP : Program I (List ENode) eI (listBitEncoding enodeBits) :=
  (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp
    ((projectSecond _ _).comp ((projectSecond dartBits _).comp (fieldsP r))))))

/-- The base-vector forms of a record. -/
def formsP : Program I (List BVForm) eI (listBitEncoding bvformBits) :=
  (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp
    ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond dartBits _).comp (fieldsP r)))))))

/-- The exponent of a record. -/
def qP : Program I ℕ eI NB :=
  (projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp
    ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond dartBits _).comp (fieldsP r)))))))

@[simp] theorem graphP_run (i : I) : (graphP r).run i = (r.run i).graph := rfl
@[simp] theorem vertexTreesP_run (i : I) : (vertexTreesP r).run i = (r.run i).vertexTrees := rfl
@[simp] theorem stretchesP_run (i : I) : (stretchesP r).run i = (r.run i).stretches := rfl
@[simp] theorem facesP_run (i : I) : (facesP r).run i = (r.run i).faces := rfl
@[simp] theorem programP_run (i : I) : (programP r).run i = (r.run i).program := rfl
@[simp] theorem exprsP_run (i : I) : (exprsP r).run i = (r.run i).exprs := rfl
@[simp] theorem formsP_run (i : I) : (formsP r).run i = (r.run i).forms := rfl
@[simp] theorem qProgram_run (i : I) : (qP r).run i = (r.run i).q := rfl

/-- The fields of a dart code. -/
def dartFieldsP (g : Program I DartCode eI dartBits) : Program I DartFields eI dartFieldsBits :=
  (injOutP dartFieldsBits DartCode.toFields DartCode.toFields_injective).comp g

/-- **A dart code from programs of its fields.** -/
def dartP (c : Program I ℕ eI NB) (l rt : Program I (List ℕ) eI LNB)
    (sh sd : Program I (List Bool) eI (listBitEncoding BB)) (cn : Program I (List ℕ) eI LNB) :
    Program I DartCode eI dartBits :=
  castP dartBits (c.fanout (l.fanout (rt.fanout (sh.fanout (sd.fanout cn)))))
    (fun i => ⟨c.run i, l.run i, rt.run i, sh.run i, sd.run i, cn.run i⟩) fun _ => rfl

@[simp] theorem dartP_run (c : Program I ℕ eI NB) (l rt : Program I (List ℕ) eI LNB)
    (sh sd : Program I (List Bool) eI (listBitEncoding BB)) (cn : Program I (List ℕ) eI LNB) (i : I) :
    (dartP c l rt sh sd cn).run i = ⟨c.run i, l.run i, rt.run i, sh.run i, sd.run i, cn.run i⟩ := rfl

/-- The number of darts of a dart code. -/
def countP (g : Program I DartCode eI dartBits) : Program I ℕ eI NB :=
  (projectFirst NB _).comp (dartFieldsP g)

/-- The rotation of a dart code. -/
def leftP (g : Program I DartCode eI dartBits) : Program I (List ℕ) eI LNB :=
  (projectFirst LNB _).comp ((projectSecond NB _).comp (dartFieldsP g))

@[simp] theorem countP_run (g : Program I DartCode eI dartBits) (i : I) : (countP g).run i = (g.run i).count := rfl
@[simp] theorem leftP_run (g : Program I DartCode eI dartBits) (i : I) : (leftP g).run i = (g.run i).left := rfl

/-- **An item from programs of its fields.** -/
def ritemP (k : Program I ℕ eI NB) (s : Program I (Option Bool) eI (optionBitEncoding BB)) (p : Program I ℕ eI NB) :
    Program I RItem eI ritemBits :=
  castP ritemBits (k.fanout (s.fanout p)) (fun i => ⟨k.run i, s.run i, p.run i⟩) fun _ => rfl

@[simp] theorem ritemP_run (k : Program I ℕ eI NB) (s : Program I (Option Bool) eI (optionBitEncoding BB))
    (p : Program I ℕ eI NB) (i : I) : (ritemP k s p).run i = ⟨k.run i, s.run i, p.run i⟩ := rfl

/-- **A node of an expression from a program of its fields**, given the node they are the fields of. -/
def enodeP (p : Program I ENodeFields eI enodeFieldsBits) (e : I → ENode) (h : ∀ i, p.run i = (e i).fields) :
    Program I ENode eI enodeBits :=
  castP enodeBits p e fun i => by rw [h]; rfl

@[simp] theorem enodeP_run (p : Program I ENodeFields eI enodeFieldsBits) (e : I → ENode)
    (h : ∀ i, p.run i = (e i).fields) (i : I) : (enodeP p e h).run i = e i := rfl

/-- The fields of a node of an expression. -/
def enodeFieldsP (e : Program I ENode eI enodeBits) : Program I ENodeFields eI enodeFieldsBits :=
  (injOutP enodeFieldsBits ENode.fields ENode.fields_injective).comp e

@[simp] theorem enodeFieldsP_run (e : Program I ENode eI enodeBits) (i : I) :
    (enodeFieldsP e).run i = (e.run i).fields := rfl

/-- **A tree from a program of its tokens**, given the tree they are the tokens of. -/
def rtreeP (p : Program I (List ℕ) eI LNB) (t : I → RTree) (h : ∀ i, p.run i = (t i).code) :
    Program I RTree eI rtreeBits :=
  castP rtreeBits p t fun i => by rw [h]; rfl

@[simp] theorem rtreeP_run (p : Program I (List ℕ) eI LNB) (t : I → RTree) (h : ∀ i, p.run i = (t i).code) (i : I) :
    (rtreeP p t h).run i = t i := rfl

/-- The tokens of a tree. -/
def rtreeCodeP (t : Program I RTree eI rtreeBits) : Program I (List ℕ) eI LNB :=
  (injOutP LNB RTree.code RTree.code_injective).comp t

@[simp] theorem rtreeCodeP_run (t : Program I RTree eI rtreeBits) (i : I) : (rtreeCodeP t).run i = (t.run i).code :=
  rfl

end Fields

end SymPlGH.Paper.Section14Record
