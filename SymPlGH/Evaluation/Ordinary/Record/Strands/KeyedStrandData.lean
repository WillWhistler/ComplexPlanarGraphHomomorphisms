module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.BlockKeys
public import SymPlGH.Evaluation.Ordinary.Record.Strands.CopyKeys
public import SymPlGH.Evaluation.Ordinary.Record.Strands.FieldKeys
public import SymPlGH.Evaluation.Ordinary.Record.Strands.CupEdgeKeys
public import SymPlGH.Evaluation.Ordinary.Record.Strands.UnitKeys
public import SymPlGH.Evaluation.Ordinary.Record.Strands.ReaderKeys
public import SymPlGH.Evaluation.Ordinary.Record.Strands.KeyedLettersRef

/-!
# Strand data read off by keys from the blocks of the atoms

See Lemma 17.27. The letters of the strand data are read off by keys from the blocks of the atoms in the
coordinates of the frames: a guarded role at a configuration and a label from its block there, signed for the edge
and the line exchange, the counit from its block at the tag of its input (`keyFrL`); a reader of a
sort letter at its tag from its block, at the transition of the tag on `A` and of the frame on a typed `X`
(`keyReaderTr`), a grade reader as the class reader of its tag (`keyGradeReader`), a reader or a mark of
a line from the strands of the line at the label (`keyFrRL`); a plain role at a label from the union of its blocks of
each grade, the root from its block, and the cup of a line as the entry at its strands (`keyPlainML`). The data are
the blocks, the carriers and the index tuples of the lines (`KeyBlocks`). The letters take the forms the role lemmas
read off (`keyFrL_copy`, …, `keyPlainML_block`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record Strand LabelProp CodeLegs
open Matrix
open scoped Matrix BigOperators

/-! ## Letters of the compiled letters -/

section LetterOf

variable {N : ℕ} {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables Lp}
  (ρ : CompiledRoles T N W)

open Classical in
/-- **The compiled letter of a letter**, when it is one. -/
def letterOf (a : Fin T.letters) : Option (CompiledLetter N) :=
  if h : ∃ x, ρ.letter x = a then some h.choose else none

/-- Reading back the letter of a compiled letter recovers it. -/
theorem letterOf_letter (x : CompiledLetter N) : letterOf ρ (ρ.letter x) = some x := by
  have h : ∃ x', ρ.letter x' = ρ.letter x := ⟨x, rfl⟩
  unfold letterOf
  rw [dite_eq_left h]
  exact congrArg some (ρ.letter_injective h.choose_spec)

end LetterOf

/-- The index of a strand of a line among the index pair of the line: the first for the even slots, the second for
the odd ones. -/
def lineIdxAt {n : ℕ} (p : Fin n × Fin n) (j : Fin 4) : Fin n := if j.val % 2 = 0 then p.1 else p.2

section Data

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {G : Type} [CommGroup G] [DecidableEq G] {N : ℕ} {W : Type}
  {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W)
  {n : ℕ} {d : ℕ} [NeZero d] (tagTr : Fin d → G)
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀] (trX : Bool → J₀ → Fin d → G)
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader)
  (σ' : Fin T.letters → ι) (κ : Lp.K →+* ℂ)
  {sd : ℕ} [NeZero sd] (crd : G × Fin n ↪ Fin sd) (par : Fin sd → ZMod 2)

/-- **The matrices of an atom** in the coordinates of the total fibres of its words. -/
abbrev AtomBlock (a : Fin (T.signature.coupons + T.letters)) : Type :=
  Matrix (WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).output a))
    (WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).input a)) ℂ

/-- **The blocks of the atoms read off by keys**: of the guarded roles at a configuration and a label, of the root at a
label, of the counit and of a reader at a tag and a label, the unions of the blocks of each grade of the plain roles at
a label (a block role by its coupon), the carriers, the keys of the edge, the exchanges, the fields and the odd leaves,
and the index pairs of the strands of the lines at the labels. -/
structure KeyBlocks where
  copy : Fin d → Fin d → Fin d → J₀ → AtomBlock Φ σ' (Fin.castAdd T.letters (ρ.coupon .copy))
  split : (b : Bool) → Fin d → Fin d → Fin d → J₀ → AtomBlock Φ σ' (Fin.castAdd T.letters (ρ.coupon (.split b)))
  cup : (b : Bool) → Fin d → Fin d → Fin d → J₀ → AtomBlock Φ σ' (Fin.castAdd T.letters (ρ.coupon (.cup b)))
  cap : (b : Bool) → Fin d → Fin d → Fin d → J₀ → AtomBlock Φ σ' (Fin.castAdd T.letters (ρ.coupon (.cap b)))
  edge : (b : Bool) → Fin d → Fin d → Fin d → J₀ → AtomBlock Φ σ' (Fin.castAdd T.letters (ρ.coupon (.edge b)))
  evenField : (r : Fin N) → Fin d → Fin d → Fin d → J₀ →
    AtomBlock Φ σ' (Fin.castAdd T.letters (ρ.coupon (.evenField r)))
  oddField : (r : Fin N) → (b : Bool) → Fin d → Fin d → Fin d → J₀ →
    AtomBlock Φ σ' (Fin.castAdd T.letters (ρ.coupon (.oddField r b)))
  oddLeaf : (r : Fin N) → (b : Bool) → Fin d → Fin d → Fin d → J₀ →
    AtomBlock Φ σ' (Fin.castAdd T.letters (ρ.coupon (.oddLeaf r b)))
  root : J₀ → AtomBlock Φ σ' (Fin.castAdd T.letters (ρ.coupon .root))
  counit : Fin d → J₀ → AtomBlock Φ σ' (Fin.castAdd T.letters (ρ.coupon .counit))
  reader : (x : Fin T.letters) → Fin d → J₀ → AtomBlock Φ σ' (Fin.natAdd T.signature.coupons x)
  exch : (ℓ : LineLetter N) → (b : Bool) → Fin d → Fin d → Fin d → J₀ →
    AtomBlock Φ σ' (Fin.castAdd T.letters (ρ.coupon (.exch ℓ b)))
  swap : (ℓ ℓ' : LineLetter N) → J₀ → G → AtomBlock Φ σ' (Fin.castAdd T.letters (ρ.coupon (.swap ℓ ℓ')))
  block : (c : Fin T.signature.coupons) → J₀ → G → AtomBlock Φ σ' (Fin.castAdd T.letters c)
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

variable {ρ Φ σ'}

/-- **The strand coordinates of a tuple of coordinates of the total fibres** in frames on index tuples. -/
abbrev tupStrands (Fr : GradedFramesOn Φ (someL σ') G n (sOf ρ))
    (tup : ∀ x (l l' : J₀), Φ.Idx (.letter (someL σ' x)) l l' → Fin (sOf ρ x) → Fin n) {w : List (Fin T.letters)}
    (o : WordIdx (pdim Φ (someL σ')) w) : List (Fin sd) :=
  toListS (sOf ρ) w (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup w o)

variable (K : KeyBlocks ρ Φ σ' (G := G) (n := n) (d := d)) (Fr : GradedFramesOn Φ (someL σ') G n (sOf ρ))
  (tup : ∀ x (l l' : J₀), Φ.Idx (.letter (someL σ' x)) l l' → Fin (sOf ρ x) → Fin n)

/-- **The letters of the guarded roles read off by keys** from their blocks at the configuration and the label, the
edge and the line exchange from their blocks multiplied entrywise by the sign of their crossings, the edge, the line
exchanges, the fields and the odd leaves by their sets of keys at the reference of their blocks (Lemma 17.27), the
counit from its block at the tag of its input. -/
def keyFrL [NeZero n] : Slot N T.letters T.signature.coupons → Fin d → Fin d → Fin d → J₀ → Matrix (Fin n) (Fin n) Lp.K
  | .copyR, v, v₁, v₂, l => keyLetters κ (copyPos crd) K.cCopy (fun o i => K.copy v v₁ v₂ l o i)
      (fun o => tupStrands crd Fr tup o) (fun i => tupStrands crd Fr tup i) 0
  | .copyC, v, v₁, v₂, l => keyLetters κ (copyPos crd) K.cCopy (fun o i => K.copy v v₁ v₂ l o i)
      (fun o => tupStrands crd Fr tup o) (fun i => tupStrands crd Fr tup i) 1
  | .copyU, v, v₁, v₂, l => keyLetters κ (copyPos crd) K.cCopy (fun o i => K.copy v v₁ v₂ l o i)
      (fun o => tupStrands crd Fr tup o) (fun i => tupStrands crd Fr tup i) 2
  | .split b j, v, v₁, v₂, l => keyLetters κ (splitPos crd) (K.cSplit b)
      (fun o i => K.split b v v₁ v₂ l o i) (fun o => tupStrands crd Fr tup o) (fun i => tupStrands crd Fr tup i) j
  | .cup b j, v, v₁, v₂, l => keyLetters κ (cupPos crd) (K.cCup b) (fun o i => K.cup b v v₁ v₂ l o i)
      (fun o => tupStrands crd Fr tup o) (fun i => tupStrands crd Fr tup i) j
  | .cap b j, v, v₁, v₂, l => keyLetters κ (capPos crd) (K.cCap b) (fun o i => K.cap b v v₁ v₂ l o i)
      (fun o => tupStrands crd Fr tup o) (fun i => tupStrands crd Fr tup i) j
  | .edge b j, v, v₁, v₂, l => keySetLetters κ (K.kEdge b) (K.cEdge b)
      (keyRefOf (edgePos crd) (fun o i => κ (edgeSign par (tupStrands crd Fr tup i)) * K.edge b v v₁ v₂ l o i)
        (fun o => tupStrands crd Fr tup o) (fun i => tupStrands crd Fr tup i)) (edgePos crd)
      (fun o i => κ (edgeSign par (tupStrands crd Fr tup i)) * K.edge b v v₁ v₂ l o i)
      (fun o => tupStrands crd Fr tup o) (fun i => tupStrands crd Fr tup i) j
  | .even r j, v, v₁, v₂, l => keySetLetters κ (K.kEven r) (K.cEven r)
      (keyRefOf (evenFieldPos crd) (fun o i => K.evenField r v v₁ v₂ l o i) (fun o => tupStrands crd Fr tup o)
        (fun i => tupStrands crd Fr tup i)) (evenFieldPos crd) (fun o i => K.evenField r v v₁ v₂ l o i)
      (fun o => tupStrands crd Fr tup o) (fun i => tupStrands crd Fr tup i) j
  | .oddF r b j, v, v₁, v₂, l => keySetLetters κ (K.kOdd r b) (K.cOdd r b)
      (keyRefOf (oddFieldPos crd) (fun o i => K.oddField r b v v₁ v₂ l o i) (fun o => tupStrands crd Fr tup o)
        (fun i => tupStrands crd Fr tup i)) (oddFieldPos crd)
      (fun o i => K.oddField r b v v₁ v₂ l o i) (fun o => tupStrands crd Fr tup o) (fun i => tupStrands crd Fr tup i) j
  | .leaf r b j, v, v₁, v₂, l => keySetLetters κ (K.kLeaf r b) (K.cLeaf r b)
      (keyRefOf (oddLeafPos crd) (fun o i => K.oddLeaf r b v v₁ v₂ l o i) (fun o => tupStrands crd Fr tup o)
        (fun i => tupStrands crd Fr tup i)) (oddLeafPos crd)
      (fun o i => K.oddLeaf r b v v₁ v₂ l o i) (fun o => tupStrands crd Fr tup o) (fun i => tupStrands crd Fr tup i) j
  | .exch ℓ b j, v, v₁, v₂, l => keySetLetters κ (K.kExch ℓ b) (K.cExch ℓ b)
      (keyRefOf (exchPos crd) (fun o i => κ (exchSg par (tupStrands crd Fr tup i)) * K.exch ℓ b v v₁ v₂ l o i)
        (fun o => tupStrands crd Fr tup o) (fun i => tupStrands crd Fr tup i)) (exchPos crd)
      (fun o i => κ (exchSg par (tupStrands crd Fr tup i)) * K.exch ℓ b v v₁ v₂ l o i)
      (fun o => tupStrands crd Fr tup o) (fun i => tupStrands crd Fr tup i) j
  | .counitU, v, _, _, l => keyLetters κ (counitPos crd) 0 (fun o i => K.counit v l o i)
      (fun o => tupStrands crd Fr tup o) (fun i => tupStrands crd Fr tup i) 0
  | _, _, _, _, _ => 0

variable (ρ) in
/-- **The transition of the reader of a letter at a tag and a label**: on a typed `X` the transition `trX` of the
coordinates of its frame from the label, on another letter the transition of the tag. -/
def keyReaderTr (a : Fin T.letters) (v : Fin d) (l : J₀) : G :=
  match letterOf ρ a with
  | some (.odd o) => trX o l v
  | _ => tagTr v

/-- **The letter of a reader slot read off by keys**: on a line, at the unit transition, the entry one at the
index of its strand at the label (a reader on the even slots, a mark on the odd ones of each strand); on another
letter, at the transition of its reader (`keyReaderTr`), the reader letter read off by keys from the block of the
tag. -/
def keyReader [NeZero n] (a : Fin T.letters) (j : Fin 4) (v : Fin d) (h : G) (l : J₀) : Matrix (Fin n) (Fin n) Lp.K :=
  match letterOf ρ a with
  | some (.line r b) => if h = 1 then
      Matrix.single (lineIdxAt (K.lineIdx (r, b) l) j) (lineIdxAt (K.lineIdx (r, b) l) j) 1 else 0
  | _ => if hj : h = keyReaderTr ρ tagTr trX a v l ∧ j.val < sOf ρ a then
      keyLetters κ (readerPos crd (sOf ρ a)) (K.cReader a) (fun o i => K.reader a v l o i)
        (fun o => tupStrands crd Fr tup o) (fun i => tupStrands crd Fr tup i) ⟨j.val, hj.2⟩ else 0

open Classical in
/-- **The letter of a grade reader slot read off by keys**, the class reader of the tag (Lemma 17.27): at the
transition of the tag, the diagonal indicator of the indices on the strand of the inputs of the nonzero entries of the
block of the reader of the letter at the tag and the label. -/
def keyGradeReader [NeZero n] (a : Fin T.letters) (j : Fin 4) (v : Fin d) (h : G) (l : J₀) :
    Matrix (Fin n) (Fin n) Lp.K :=
  if h = tagTr v then
    Matrix.diagonal fun μ => if ∃ (o : WordIdx (pdim Φ (someL σ'))
        ((withReaders T.signature).output (Fin.natAdd T.signature.coupons a)))
        (i : WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).input (Fin.natAdd T.signature.coupons a))),
        K.reader a v l o i ≠ 0 ∧ crdAt crd (tupStrands crd Fr tup i) j.val = μ then 1 else 0
  else 0

/-- **The reader letters read off by keys**, and the grade reader letters as the class readers of the tags. -/
def keyFrRL [NeZero n] : Slot N T.letters T.signature.coupons → Fin d → G → J₀ → Matrix (Fin n) (Fin n) Lp.K
  | .reader a j, v, h, l => keyReader tagTr trX κ crd K Fr tup a j v h l
  | .gradeReader a j, v, h, l => keyGradeReader tagTr crd K Fr tup a j v h l
  | _, _, _, _ => 0

open Classical in
/-- **The plain letters read off by keys**: the root from its block at the label at the unit transition, a line swap
and a collected block from the unions of their blocks of each grade at the label, keeping the transitions, and the cup
of a line as the entry one at its strands at the label. The letters of a collected block sit
after the strands of its lines, two fewer than its output strands; the letters of the collected blocks are read at the
coupons of the collected blocks only, zero at the other coupons. -/
def keyPlainML [NeZero n] : Slot N T.letters T.signature.coupons → J₀ → Matrix (Fin sd) (Fin sd) Lp.K
  | .rootU, l => gradedL crd (moveL 1 1 (keyLetters κ (rootPos crd) 0 (fun o i => K.root l o i)
      (fun o => tupStrands crd Fr tup o) (fun i => tupStrands crd Fr tup i) 0))
  | .swap ℓ ℓ', l => gradedL crd (blockL id fun g => keyLetters κ (swapPos crd) 0
      (fun o i => κ (swapSg par (tupStrands crd Fr tup i)) * K.swap ℓ ℓ' l g o i)
      (fun o => tupStrands crd Fr tup o) (fun i => tupStrands crd Fr tup i) 0)
  | .blockA c j, l => if ∃ w, c = ρ.coupon (.block w) then gradedL crd (blockL id fun g => keyLetters κ
      (blockPos crd (strandLen (sOf ρ) ((withReaders T.signature).output (Fin.castAdd T.letters c)) - 2)) 1
      (fun o i => K.block c l g o i) (fun o => tupStrands crd Fr tup o) (fun i => tupStrands crd Fr tup i) j) else 0
  | .lineCup ℓ, l => Matrix.single (crd (1, (K.lineIdx ℓ l).2)) (crd (1, (K.lineIdx ℓ l).1)) 1
  | _, _ => 0

/-- **The strand pair of a line at a label** as a coordinate of the line. -/
def keyCL (ℓ : LineLetter N) (l : J₀) : Fin (strandDim (d := sd) (sOf ρ) (ρ.letter (CompiledLetter.ofLine ℓ))) :=
  trCoord crd 1 fun j : Fin (sOf ρ (ρ.letter (CompiledLetter.ofLine ℓ))) =>
    if j.val = 0 then (K.lineIdx ℓ l).1 else (K.lineIdx ℓ l).2

omit [NeZero d] in
/-- The strands of a line at a label are the coordinates of its index pair at the unit transition. -/
theorem digits_keyCL (ℓ : LineLetter N) (l : J₀) :
    digits (sOf ρ) (ρ.letter (CompiledLetter.ofLine ℓ)) (keyCL crd K ℓ l) =
      [crd (1, (K.lineIdx ℓ l).1), crd (1, (K.lineIdx ℓ l).2)] := by
  unfold keyCL
  rw [digits_trCoord]
  apply List.ext_getElem
  · rw [List.length_ofFn, sOf_ofLine]
    rfl
  · intro i h₁ h₂
    rw [List.getElem_ofFn]
    have hi : i < 2 := by simpa using h₂
    interval_cases i <;> simp

omit [NeZero d] in
/-- **The cup of a line read off by keys accepts only the strands of the line at the label.** -/
theorem keyPlainML_lineCup [NeZero n] (ℓ : LineLetter N) (l : J₀) (y x : Fin sd)
    (h : keyPlainML κ crd par K Fr tup (.lineCup ℓ) l y x ≠ 0) :
    [x, y] = digits (sOf ρ) (ρ.letter (CompiledLetter.ofLine ℓ)) (keyCL crd K ℓ l) := by
  rw [digits_keyCL]
  simp only [keyPlainML, Matrix.single_apply, ne_eq, ite_eq_right_iff, Classical.not_imp] at h
  obtain ⟨⟨rfl, rfl⟩, -⟩ := h
  rfl

omit [CommGroup G] [NeZero d] in
/-- **The copy letters read off by keys** are the keyed letters of its block. -/
theorem keyFrL_copy [NeZero n] (v v₁ v₂ : Fin d) (l : J₀) (j : Fin 3) :
    keyFrL κ crd par K Fr tup (![Slot.copyR, Slot.copyC, Slot.copyU] j) v v₁ v₂ l =
      keyLetters κ (copyPos crd) K.cCopy (fun o i => K.copy v v₁ v₂ l o i)
        (fun o => toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o))
        (fun i => toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i)) j := by
  fin_cases j <;> rfl

omit [NeZero d] in
/-- **The reader letters of a sort letter read off by keys** at the transition of its reader are the keyed letters of
its block. -/
theorem keyFrRL_sort [NeZero n] (x : CompiledLetter N) (hx : IsSortT ρ (ρ.letter x)) (h4 : sOf ρ (ρ.letter x) ≤ 4)
    (v : Fin d) (l : J₀) (j : Fin (sOf ρ (ρ.letter x))) :
    keyFrRL tagTr trX κ crd K Fr tup (.reader (ρ.letter x) ⟨j % 4, Nat.mod_lt _ (by norm_num)⟩) v
      (keyReaderTr ρ tagTr trX (ρ.letter x) v l) l =
      keyLetters κ (readerPos crd (sOf ρ (ρ.letter x))) (K.cReader (ρ.letter x))
        (fun o i => K.reader (ρ.letter x) v l o i)
        (fun o => toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o))
        (fun i => toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i)) j := by
  have hj : j.val % 4 = j.val := Nat.mod_eq_of_lt (lt_of_lt_of_le j.2 h4)
  have hc : True ∧ j.val % 4 < sOf ρ (ρ.letter x) := ⟨trivial, by rw [hj]; exact j.2⟩
  cases x with
  | line r b => exact absurd rfl (hx (r, b))
  | even =>
    simp only [keyFrRL, keyReader, letterOf_letter]
    rw [dite_eq_left hc]
    congr 1
    exact Fin.ext hj
  | odd b =>
    simp only [keyFrRL, keyReader, letterOf_letter]
    rw [dite_eq_left hc]
    congr 1
    exact Fin.ext hj

omit [NeZero d] in
/-- **The reader letters of a sort letter read off by keys vanish off the transition of its reader.** -/
theorem keyFrRL_sort_off [NeZero n] (x : CompiledLetter N) (hx : IsSortT ρ (ρ.letter x)) (l : J₀) (j : Fin 4)
    (v : Fin d) (h : G) (hh : h ≠ keyReaderTr ρ tagTr trX (ρ.letter x) v l) :
    keyFrRL tagTr trX κ crd K Fr tup (.reader (ρ.letter x) j) v h l = 0 := by
  have hc : ¬ (h = keyReaderTr ρ tagTr trX (ρ.letter x) v l ∧ j.val < sOf ρ (ρ.letter x)) := fun hc => hh hc.1
  cases x with
  | line r b => exact absurd rfl (hx (r, b))
  | even =>
    simp only [keyFrRL, keyReader, letterOf_letter]
    rw [dite_eq_right hc]
  | odd b =>
    simp only [keyFrRL, keyReader, letterOf_letter]
    rw [dite_eq_right hc]

omit [NeZero d] in
/-- **The grade reader letters vanish off the transition of the tag.** -/
theorem keyFrRL_grade_off [NeZero n] (a : Fin T.letters) (l : J₀) (j : Fin 4) (v : Fin d) (h : G)
    (hh : h ≠ tagTr v) : keyFrRL tagTr trX κ crd K Fr tup (.gradeReader a j) v h l = 0 := by
  simp only [keyFrRL, keyGradeReader]
  exact ite_eq_right hh

omit [NeZero d] in
/-- **The reader letters of a line read off by keys vanish off the unit transition.** -/
theorem keyFrRL_line_off [NeZero n] (m : LineLetter N) (l : J₀) (j : Fin 4) (v : Fin d) (h : G) (hh : h ≠ 1) :
    keyFrRL tagTr trX κ crd K Fr tup (.reader (ρ.letter (CompiledLetter.ofLine m)) j) v h l = 0 := by
  simp only [keyFrRL, keyReader, letterOf_letter, CompiledLetter.ofLine]
  exact ite_eq_right hh

omit [NeZero d] in
/-- **The reader letters of a line read off by keys** are one at the index of the strand of the line at the label. -/
theorem keyFrRL_line [NeZero n] (m : LineLetter N) (l : J₀) (j : Fin 4) (v : Fin d) :
    keyFrRL tagTr trX κ crd K Fr tup (.reader (ρ.letter (CompiledLetter.ofLine m)) j) v 1 l =
      Matrix.single (lineIdxAt (K.lineIdx m l) j) (lineIdxAt (K.lineIdx m l) j) 1 := by
  simp only [keyFrRL, keyReader, letterOf_letter, CompiledLetter.ofLine, ↓reduceIte]

omit [NeZero d] in
/-- **A nonzero diagonal reader entry of a line read off by keys** sits at the strand of the line at the label: the
first for the slots `0`, `2`, the second for `1`, `3`. -/
theorem keyFrRL_line_supp [NeZero n] (m : LineLetter N) (l : J₀) (j : Fin 4) (v : Fin d) (z : Fin sd)
    (hz : rdDiag crd (keyFrRL tagTr trX κ crd K Fr tup) (.reader (ρ.letter (CompiledLetter.ofLine m)) j) v l z ≠
      0) :
    z = crd (1, lineIdxAt (K.lineIdx m l) j) := by
  obtain ⟨g, μ, rfl, hF⟩ := exists_of_readerL_diag_ne crd hz
  by_cases hg : g = 1
  · subst hg
    rw [keyFrRL_line, Matrix.single_apply] at hF
    by_cases hμ : lineIdxAt (K.lineIdx m l) j = μ
    · rw [hμ]
    · exact absurd (by rw [ite_eq_right (fun h => hμ h.1)]) hF
  · exact absurd (by rw [keyFrRL_line_off tagTr trX κ crd K Fr tup m l j v g hg, Matrix.zero_apply]) hF

omit [NeZero d] in
/-- **The reader letters read off by keys at the slots the plain roles read are diagonal**: the readers and marks of
a line are entries one on the diagonal, the grade readers of `A` diagonal indicators of the classes of the tags. -/
theorem keyFrRL_isDiag [NeZero n] (s : Slot N T.letters T.signature.coupons) (v : Fin d) (h : G) (l : J₀)
    (hs : PlainRd ρ s) : (keyFrRL tagTr trX κ crd K Fr tup s v h l).IsDiag := by
  intro μ ν hμν
  rcases hs with ⟨m, j, rfl⟩ | ⟨j, rfl⟩
  · show keyReader tagTr trX κ crd K Fr tup (ρ.letter (CompiledLetter.ofLine m)) j v h l μ ν = 0
    simp only [keyReader, letterOf_letter, CompiledLetter.ofLine]
    by_cases hc : h = 1
    · rw [ite_eq_left hc, Matrix.single_apply]
      exact ite_eq_right fun hc => hμν (hc.1.symm.trans hc.2)
    · rw [ite_eq_right hc, Matrix.zero_apply]
  · show keyGradeReader tagTr crd K Fr tup (ρ.letter .even) j v h l μ ν = 0
    unfold keyGradeReader
    split_ifs
    · exact Matrix.diagonal_apply_ne _ hμν
    · rfl

omit [Fintype J₀] [DecidableEq J₀] [NeZero d] in
/-- The strands of the lines of a collected block are two fewer than its output strands. -/
theorem block_offset (w : W) :
    strandLen (sOf ρ) ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.block w)))) - 2 =
      2 * (ρ.words w).length := by
  have h2 : ∀ L : List (LineLetter N),
      (L.map fun ℓ => sOf ρ (ρ.letter (CompiledLetter.ofLine ℓ))).sum = 2 * L.length := by
    intro L
    induction L with
    | nil => rfl
    | cons a L ih =>
      rw [List.map_cons, List.sum_cons, ih, sOf_ofLine, List.length_cons]
      ring
  rw [block_output ρ w, strandLen, List.map_append, List.map_map, List.sum_append,
    show (sOf ρ ∘ fun ℓ => ρ.letter (CompiledLetter.ofLine ℓ)) =
      fun ℓ => sOf ρ (ρ.letter (CompiledLetter.ofLine ℓ)) from rfl, h2]
  simp [sOf_even]

omit [NeZero d] in
/-- **The letters of a collected block read off by keys** keep the transitions with the keyed letters of the union of
its blocks of each grade, after the strands of its lines. -/
theorem keyPlainML_block [NeZero n] (w : W) (l : J₀) (j : Fin 2) :
    keyPlainML κ crd par K Fr tup (.blockA (ρ.coupon (.block w)) j) l =
      gradedL crd (blockL id fun g => keyLetters κ (blockPos crd (2 * (ρ.words w).length)) 1
        (fun o i => K.block (ρ.coupon (.block w)) l g o i) (fun o => tupStrands crd Fr tup o)
        (fun i => tupStrands crd Fr tup i) j) := by
  simp only [keyPlainML]
  rw [ite_eq_left ⟨w, rfl⟩, block_offset]

/-- **The strand pair of a line at a label**: the coordinates of its index pair at the unit transition. -/
abbrev keyCS (m : LineLetter N) (l : J₀) : Fin sd × Fin sd :=
  (crd (1, (K.lineIdx m l).1), crd (1, (K.lineIdx m l).2))

omit [NeZero d] in
/-- **The reader letters of a line read off by keys accept only the strands of the line at the label.** -/
theorem keyFrRL_line_codes [NeZero n] (m : LineLetter N) (v : Fin d) (l : J₀) (z : Fin sd) :
    (rdDiag crd (keyFrRL tagTr trX κ crd K Fr tup) (.reader (ρ.letter (CompiledLetter.ofLine m)) ⟨0, by norm_num⟩)
        v l z ≠ 0 → z = (keyCS crd K m l).1) ∧
      (rdDiag crd (keyFrRL tagTr trX κ crd K Fr tup) (.reader (ρ.letter (CompiledLetter.ofLine m)) ⟨1, by norm_num⟩)
        v l z ≠ 0 → z = (keyCS crd K m l).2) :=
  ⟨fun h => keyFrRL_line_supp tagTr trX κ crd K Fr tup m l _ v z h,
    fun h => keyFrRL_line_supp tagTr trX κ crd K Fr tup m l _ v z h⟩

omit [Fintype J₀] [DecidableEq J₀] [CommGroup G] [DecidableEq G] [NeZero d] in
/-- The sort letters have one to four strands. -/
theorem sOf_sort_bounds (x : CompiledLetter N) (hx : IsSortT ρ (ρ.letter x)) :
    0 < sOf ρ (ρ.letter x) ∧ sOf ρ (ρ.letter x) ≤ 4 := by
  cases x with
  | line r b => exact absurd rfl (hx (r, b))
  | even => rw [sOf_even]; omega
  | odd b => rw [sOf_odd]; omega

end Data

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
