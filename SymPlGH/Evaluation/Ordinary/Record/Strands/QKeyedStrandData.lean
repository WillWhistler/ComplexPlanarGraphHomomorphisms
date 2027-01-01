module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.TagConds

/-!
# Strand data of type Q read off by keys from the matrix parts of the atoms

See Lemma 17.27. The letters
of the strand data of a record of type Q are read off by keys from the matrix parts of the atoms (the sector-blind
matrix parts of the bit split), at the strand lists of the tuples of matrix parts: the same letters as for the
blocks of the atoms of an ordinary record (`keyFrL`, `keyFrRL`, `keyPlainML`), on the coordinates of the matrix parts
(`qKeyFrL`, `qKeyFrRL`, `qKeyPlainML`). The data are the matrix parts, the carriers and the index tuples of the lines
(`QKeyBlocks`); from a family of matrix parts at tag lists they are its matrix parts at the configurations, the tags
and the labels of the roles (`QTagKeyBlocks`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record Strand LabelProp CodeLegs
open Matrix
open scoped Matrix BigOperators

section QData

variable {G : Type} [CommGroup G] [DecidableEq G] {N : ℕ} {W : Type}
  {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W)
  {n : ℕ} {d : ℕ} [NeZero d] (tagTr : Fin d → G) {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  (trX : Bool → J₀ → Fin d → G) (dim₀ : Fin T.letters → ℕ) (κ : Lp.K →+* ℂ)
  {sd : ℕ} [NeZero sd] (crd : G × Fin n ↪ Fin sd) (par : Fin sd → ZMod 2)

/-- **The matrices of matrix parts of an atom.** -/
abbrev QAtomBlock (a : Fin (T.signature.coupons + T.letters)) : Type :=
  Matrix (WordIdx dim₀ ((withReaders T.signature).output a))
    (WordIdx dim₀ ((withReaders T.signature).input a)) ℂ

/-- **The matrix parts of the atoms read off by keys**: of the guarded roles at a configuration and a label, of the root
at a label, of the counit and of a reader at a tag and a label, the unions of the matrix parts of each grade of the
plain roles at a label (a block role by its coupon), the carriers, the keys of the edge, the exchanges, the fields and
the odd leaves, and the index pairs of the strands of the lines at the labels. -/
structure QKeyBlocks where
  copy : Fin d → Fin d → Fin d → J₀ → QAtomBlock dim₀ (Fin.castAdd T.letters (ρ.coupon .copy))
  split : (b : Bool) → Fin d → Fin d → Fin d → J₀ → QAtomBlock dim₀ (Fin.castAdd T.letters (ρ.coupon (.split b)))
  cup : (b : Bool) → Fin d → Fin d → Fin d → J₀ → QAtomBlock dim₀ (Fin.castAdd T.letters (ρ.coupon (.cup b)))
  cap : (b : Bool) → Fin d → Fin d → Fin d → J₀ → QAtomBlock dim₀ (Fin.castAdd T.letters (ρ.coupon (.cap b)))
  edge : (b : Bool) → Fin d → Fin d → Fin d → J₀ → QAtomBlock dim₀ (Fin.castAdd T.letters (ρ.coupon (.edge b)))
  evenField : (r : Fin N) → Fin d → Fin d → Fin d → J₀ →
    QAtomBlock dim₀ (Fin.castAdd T.letters (ρ.coupon (.evenField r)))
  oddField : (r : Fin N) → (b : Bool) → Fin d → Fin d → Fin d → J₀ →
    QAtomBlock dim₀ (Fin.castAdd T.letters (ρ.coupon (.oddField r b)))
  oddLeaf : (r : Fin N) → (b : Bool) → Fin d → Fin d → Fin d → J₀ →
    QAtomBlock dim₀ (Fin.castAdd T.letters (ρ.coupon (.oddLeaf r b)))
  root : J₀ → QAtomBlock dim₀ (Fin.castAdd T.letters (ρ.coupon .root))
  counit : Fin d → J₀ → QAtomBlock dim₀ (Fin.castAdd T.letters (ρ.coupon .counit))
  reader : (x : Fin T.letters) → Fin d → J₀ → QAtomBlock dim₀ (Fin.natAdd T.signature.coupons x)
  exch : (ℓ : LineLetter N) → (b : Bool) → Fin d → Fin d → Fin d → J₀ →
    QAtomBlock dim₀ (Fin.castAdd T.letters (ρ.coupon (.exch ℓ b)))
  swap : (ℓ ℓ' : LineLetter N) → J₀ → G → QAtomBlock dim₀ (Fin.castAdd T.letters (ρ.coupon (.swap ℓ ℓ')))
  block : (c : Fin T.signature.coupons) → J₀ → G → QAtomBlock dim₀ (Fin.castAdd T.letters c)
  cCopy : Fin 3
  cSplit : Bool → Fin 5
  cCup : Bool → Fin 5
  cCap : Bool → Fin 4
  cEdge : Bool → Fin 4
  kEdge : Bool → Fin 4 → Prop
  cEven : Fin N → Fin 3
  cOdd : Fin N → Bool → Fin 4
  cLeaf : Fin N → Bool → Fin 3
  cReader : (x : Fin T.letters) → Fin (sOf ρ x)
  cExch : LineLetter N → Bool → Fin 6
  kExch : LineLetter N → Bool → Fin 6 → Prop
  kEven : Fin N → Fin 3 → Prop
  kOdd : Fin N → Bool → Fin 4 → Prop
  kLeaf : Fin N → Bool → Fin 3 → Prop
  lineIdx : LineLetter N → J₀ → Fin n × Fin n



variable {ρ dim₀}

variable (K : QKeyBlocks ρ dim₀ (G := G) (n := n) (d := d) (J₀ := J₀))
  (str : ∀ w : List (Fin T.letters), WordIdx dim₀ w → List (Fin sd))

/-- **The letters of the guarded roles read off by keys** from their blocks at the configuration and the label, the edge
and the line exchange from their blocks multiplied entrywise by the sign of their crossings, the edge, the line
exchanges, the fields and the odd leaves by their sets of keys at the reference of their blocks (Lemma 17.27), the
counit from its block at the tag of its input. -/
def qKeyFrL [NeZero n] : Slot N T.letters T.signature.coupons → Fin d → Fin d → Fin d → J₀ → Matrix (Fin n) (Fin n) Lp.K
  | .copyR, v, v₁, v₂, l => keyLetters κ (copyPos crd) K.cCopy (fun o i => K.copy v v₁ v₂ l o i)
      (fun o => str _ o) (fun i => str _ i) 0
  | .copyC, v, v₁, v₂, l => keyLetters κ (copyPos crd) K.cCopy (fun o i => K.copy v v₁ v₂ l o i)
      (fun o => str _ o) (fun i => str _ i) 1
  | .copyU, v, v₁, v₂, l => keyLetters κ (copyPos crd) K.cCopy (fun o i => K.copy v v₁ v₂ l o i)
      (fun o => str _ o) (fun i => str _ i) 2
  | .split b j, v, v₁, v₂, l => keyLetters κ (splitPos crd) (K.cSplit b)
      (fun o i => K.split b v v₁ v₂ l o i) (fun o => str _ o) (fun i => str _ i) j
  | .cup b j, v, v₁, v₂, l => keyLetters κ (cupPos crd) (K.cCup b) (fun o i => K.cup b v v₁ v₂ l o i)
      (fun o => str _ o) (fun i => str _ i) j
  | .cap b j, v, v₁, v₂, l => keyLetters κ (capPos crd) (K.cCap b) (fun o i => K.cap b v v₁ v₂ l o i)
      (fun o => str _ o) (fun i => str _ i) j
  | .edge b j, v, v₁, v₂, l => keySetLetters κ (K.kEdge b) (K.cEdge b)
      (keyRefOf (edgePos crd) (fun o i => κ (edgeSign par (str _ i)) * K.edge b v v₁ v₂ l o i)
        (fun o => str _ o) (fun i => str _ i)) (edgePos crd)
      (fun o i => κ (edgeSign par (str _ i)) * K.edge b v v₁ v₂ l o i)
      (fun o => str _ o) (fun i => str _ i) j
  | .even r j, v, v₁, v₂, l => keySetLetters κ (K.kEven r) (K.cEven r)
      (keyRefOf (evenFieldPos crd) (fun o i => K.evenField r v v₁ v₂ l o i) (fun o => str _ o)
        (fun i => str _ i)) (evenFieldPos crd) (fun o i => K.evenField r v v₁ v₂ l o i)
      (fun o => str _ o) (fun i => str _ i) j
  | .oddF r b j, v, v₁, v₂, l => keySetLetters κ (K.kOdd r b) (K.cOdd r b)
      (keyRefOf (oddFieldPos crd) (fun o i => K.oddField r b v v₁ v₂ l o i) (fun o => str _ o)
        (fun i => str _ i)) (oddFieldPos crd)
      (fun o i => K.oddField r b v v₁ v₂ l o i) (fun o => str _ o) (fun i => str _ i) j
  | .leaf r b j, v, v₁, v₂, l => keySetLetters κ (K.kLeaf r b) (K.cLeaf r b)
      (keyRefOf (oddLeafPos crd) (fun o i => K.oddLeaf r b v v₁ v₂ l o i) (fun o => str _ o)
        (fun i => str _ i)) (oddLeafPos crd)
      (fun o i => K.oddLeaf r b v v₁ v₂ l o i) (fun o => str _ o) (fun i => str _ i) j
  | .exch ℓ b j, v, v₁, v₂, l => keySetLetters κ (K.kExch ℓ b) (K.cExch ℓ b)
      (keyRefOf (exchPos crd) (fun o i => κ (exchSg par (str _ i)) * K.exch ℓ b v v₁ v₂ l o i)
        (fun o => str _ o) (fun i => str _ i)) (exchPos crd)
      (fun o i => κ (exchSg par (str _ i)) * K.exch ℓ b v v₁ v₂ l o i)
      (fun o => str _ o) (fun i => str _ i) j
  | .counitU, v, _, _, l => keyLetters κ (counitPos crd) 0 (fun o i => K.counit v l o i)
      (fun o => str _ o) (fun i => str _ i) 0
  | _, _, _, _, _ => 0

/-- **The letter of a reader slot read off by keys**: on a line, at the unit transition, the entry one at the
index of its strand at the label (a reader on the even slots, a mark on the odd ones of each strand); on another
letter, at the transition of its reader (`keyReaderTr`), the reader letter read off by keys from the block of the
tag. -/
def qKeyReader [NeZero n] (a : Fin T.letters) (j : Fin 4) (v : Fin d) (h : G) (l : J₀) : Matrix (Fin n) (Fin n) Lp.K :=
  match letterOf ρ a with
  | some (.line r b) => if h = 1 then
      Matrix.single (lineIdxAt (K.lineIdx (r, b) l) j) (lineIdxAt (K.lineIdx (r, b) l) j) 1 else 0
  | _ => if hj : h = keyReaderTr ρ tagTr trX a v l ∧ j.val < sOf ρ a then
      keyLetters κ (readerPos crd (sOf ρ a)) (K.cReader a) (fun o i => K.reader a v l o i)
        (fun o => str _ o) (fun i => str _ i) ⟨j.val, hj.2⟩ else 0

open Classical in
/-- **The letter of a grade reader slot read off by keys**, the class reader of the tag (Lemma 17.27): at the transition
of the tag, the diagonal indicator of the indices on the strand of the inputs of the nonzero entries of the block of
the reader of the letter at the tag and the label. -/
def qKeyGradeReader [NeZero n] (a : Fin T.letters) (j : Fin 4) (v : Fin d) (h : G) (l : J₀) :
    Matrix (Fin n) (Fin n) Lp.K :=
  if h = tagTr v then
    Matrix.diagonal fun μ => if ∃ (o : WordIdx dim₀
        ((withReaders T.signature).output (Fin.natAdd T.signature.coupons a)))
        (i : WordIdx dim₀ ((withReaders T.signature).input (Fin.natAdd T.signature.coupons a))),
        K.reader a v l o i ≠ 0 ∧ crdAt crd (str _ i) j.val = μ then 1 else 0
  else 0

/-- **The reader letters read off by keys**, and the grade reader letters as the class readers of the tags. -/
def qKeyFrRL [NeZero n] : Slot N T.letters T.signature.coupons → Fin d → G → J₀ → Matrix (Fin n) (Fin n) Lp.K
  | .reader a j, v, h, l => qKeyReader tagTr trX κ crd K str a j v h l
  | .gradeReader a j, v, h, l => qKeyGradeReader tagTr crd K str a j v h l
  | _, _, _, _ => 0

open Classical in
/-- **The plain letters read off by keys**: the root from its block at the label at the unit transition, a line swap
and a collected block from the unions of their blocks of each grade at the label, keeping the transitions, and the cup
of a line as the entry one at its strands at the label. The letters of a collected block sit
after the strands of its lines, two fewer than its output strands; the letters of the collected blocks are read at the
coupons of the collected blocks only, zero at the other coupons. -/
def qKeyPlainML [NeZero n] : Slot N T.letters T.signature.coupons → J₀ → Matrix (Fin sd) (Fin sd) Lp.K
  | .rootU, l => gradedL crd (moveL 1 1 (keyLetters κ (rootPos crd) 0 (fun o i => K.root l o i)
      (fun o => str _ o) (fun i => str _ i) 0))
  | .swap ℓ ℓ', l => gradedL crd (blockL id fun g => keyLetters κ (swapPos crd) 0
      (fun o i => κ (swapSg par (str _ i)) * K.swap ℓ ℓ' l g o i)
      (fun o => str _ o) (fun i => str _ i) 0)
  | .blockA c j, l => if ∃ w, c = ρ.coupon (.block w) then gradedL crd (blockL id fun g => keyLetters κ
      (blockPos crd (strandLen (sOf ρ) ((withReaders T.signature).output (Fin.castAdd T.letters c)) - 2)) 1
      (fun o i => K.block c l g o i) (fun o => str _ o) (fun i => str _ i) j) else 0
  | .lineCup ℓ, l => Matrix.single (crd (1, (K.lineIdx ℓ l).2)) (crd (1, (K.lineIdx ℓ l).1)) 1
  | _, _ => 0


end QData

section QTags

variable {G : Type} [CommGroup G] [DecidableEq G] {N : ℕ} {W : Type}
  {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W)
  {n : ℕ} {d : ℕ} [NeZero d] (tagTr : Fin d → G) {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀]
  (lineR : LineLetter N → Equiv.Perm J₀) {dim₀ : Fin T.letters → ℕ}
  (Bl : List (Fin d) → ∀ a : RefAtom (withReaders T.signature), J₀ → J₀ →
    Matrix (WordIdx dim₀ ((withReaders T.signature).output a.1)) (WordIdx dim₀ ((withReaders T.signature).input a.1)) ℂ)

/-- **The matrix part of a guarded role** at a configuration and the label of its left face: the matrix part of its
family at the tags of the configuration between the label and the end of its steps. -/
def qGuardBlk (k : CompiledRole N W) (τ : Config d) (l : J₀) : QAtomBlock dim₀ (Fin.castAdd T.letters (ρ.coupon k)) :=
  Bl (cfgList τ) (Fin.castAdd T.letters (ρ.coupon k), refs₀) l (endOf ρ tagTr lineR k τ l)

/-- **The matrix parts of the atoms from a family of matrix parts at tag lists**: the guarded roles at their
configurations, the counit at the configuration of its tag, the readers at their tags, the root, the given unions of
the matrix parts of the line swaps and of the collected blocks, the carriers of the role producers and of the readers
(those of `TagKeyBlocks`), the keys of the edge and of the exchanges (by default their carriers), and the index pairs
of the strands of the lines. -/
def QTagKeyBlocks
    (swapU : ∀ ℓ ℓ' : LineLetter N, J₀ → G → QAtomBlock dim₀ (Fin.castAdd T.letters (ρ.coupon (.swap ℓ ℓ'))))
    (blockU : ∀ c : Fin T.signature.coupons, J₀ → G → QAtomBlock dim₀ (Fin.castAdd T.letters c))
    (lineIdx : LineLetter N → J₀ → Fin n × Fin n)
    (kEdge : Bool → Fin 4 → Prop := fun b j => j = if b then 2 else 1)
    (kExch : LineLetter N → Bool → Fin 6 → Prop := fun _ b j => j = if b then 2 else 1)
    (kEven : Fin N → Fin 3 → Prop := fun _ j => j = 0) (kOdd : Fin N → Bool → Fin 4 → Prop := fun _ _ j => j = 3)
    (kLeaf : Fin N → Bool → Fin 3 → Prop := fun _ _ j => j = 1) :
    QKeyBlocks ρ dim₀ (G := G) (n := n) (d := d) (J₀ := J₀) where
  copy v v₁ v₂ l := qGuardBlk ρ tagTr lineR Bl .copy (v, v₁, v₂) l
  split b v v₁ v₂ l := qGuardBlk ρ tagTr lineR Bl (.split b) (v, v₁, v₂) l
  cup b v v₁ v₂ l := qGuardBlk ρ tagTr lineR Bl (.cup b) (v, v₁, v₂) l
  cap b v v₁ v₂ l := qGuardBlk ρ tagTr lineR Bl (.cap b) (v, v₁, v₂) l
  edge b v v₁ v₂ l := qGuardBlk ρ tagTr lineR Bl (.edge b) (v, v₁, v₂) l
  evenField r v v₁ v₂ l := qGuardBlk ρ tagTr lineR Bl (.evenField r) (v, v₁, v₂) l
  oddField r b v v₁ v₂ l := qGuardBlk ρ tagTr lineR Bl (.oddField r b) (v, v₁, v₂) l
  oddLeaf r b v v₁ v₂ l := qGuardBlk ρ tagTr lineR Bl (.oddLeaf r b) (v, v₁, v₂) l
  root l := Bl [] (Fin.castAdd T.letters (ρ.coupon .root), refs₀) l l
  counit v l := qGuardBlk ρ tagTr lineR Bl .counit (v, v, v) l
  reader x v l := Bl [v] (Fin.natAdd T.signature.coupons x, readerRefs 0) l (tagTr v • l)
  exch ℓ b v v₁ v₂ l := qGuardBlk ρ tagTr lineR Bl (.exch ℓ b) (v, v₁, v₂) l
  swap := swapU
  block := blockU
  cCopy := 0
  cSplit b := if b then 2 else 1
  cCup b := if b then 3 else 2
  cCap b := if b then 1 else 2
  cEdge b := if b then 2 else 1
  kEdge := kEdge
  cEven _ := 0
  cOdd _ _ := 3
  cLeaf _ _ := 1
  cReader x := readerCarrier ρ x
  cExch _ b := if b then 2 else 1
  kExch := kExch
  kEven := kEven
  kOdd := kOdd
  kLeaf := kLeaf
  lineIdx := lineIdx

end QTags

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
