module

public import SymPlGH.Even.Direct.Table.TableProducts
public import SymPlGH.Even.Direct.WordProjections
public import SymPlGH.Even.Direct.BentNaturality
public import SymPlGH.Problem.NativeSource.NativeSourceOnePassageTape

/-!
# A word of old letters as one native packet

See Section 14. A word of old
letters of the table of an even datum, based at the source one, is the successive packet of the packets of its
keys, the genuine dual packet at a flagged letter: its cut is the ordered product of the cuts of the letters, its
passages the successive passages, and the coordinates of the table are those of the letters, a unitary change of
the occupied chart of the packet.

* `OrientedSegment`, `orientedSegment`: the packet of an oriented key (the genuine dual for the flag `true`).
* `EvenTableLetters.WordChain`: a packet from a source to the source one read as a word of old letters.
* `EvenTableLetters.WordPacket`: the same, based at the source one.
* `EvenTableLetters.exists_wordPacket`: every word of old letters based at the source one is so read.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.NativeOwner SymPlGH.TwoSorted SymPlGH.TwoSorted.FieldReaderCycle
open scoped BigOperators Matrix Kronecker

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  (D : FramedProductData P₀ R₀)
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  (DL : NativeBankShoreData L) (DR : NativeBankShoreData T)
  (C : D.RightEntranceCarriers DR.control period phasePeriod)

/-- **The packet of an oriented key** (Theorem 14.1): its end sources, its signed physical word with currents,
and the packet on the index set of the key. -/
structure OrientedSegment (k : EntranceTableKey D period phasePeriod DL DR) where
  first : NativeSourceUnit period phasePeriod
  last : NativeSourceUnit period phasePeriod
  arity : ℕ
  word : Fin arity → Bool
  currents : Fin arity → D.residuePalette.PortCurrent
  packet : NativeMarkedSourcePacket (C.source DL.control) first last word currents
    (entranceTableSegment D DL DR C k).Index

/-- The packet of a key read in the orientation `o`: the packet itself, or its genuine dual with the reversed
source path. -/
def orientedSegment (k : EntranceTableKey D period phasePeriod DL DR) : Bool → OrientedSegment D DL DR C k
  | false => ⟨_, _, _, _, _, (entranceTableSegment D DL DR C k).packet⟩
  | true => ⟨_, _, _, _, _, (entranceTableSegment D DL DR C k).packet.dual⟩

/-- The table word of a word of oriented keys. -/
def tableWordOf (KW : List (EntranceTableKey D period phasePeriod DL DR × Bool)) : Word :=
  KW.map fun p => (tableLetterIndex D DL DR p.1, p.2)

/-- **A chain of oriented keys** from the source `src` back to the source one: each packet starts at the end
source of the packet before it. -/
def KeyChain : NativeSourceUnit period phasePeriod → List (EntranceTableKey D period phasePeriod DL DR × Bool) → Prop
  | src, [] => src = nativeSourceOne C.large
  | src, p :: KW => (orientedSegment D DL DR C p.1 p.2).first = src ∧
      KeyChain (orientedSegment D DL DR C p.1 p.2).last KW

variable {D DL DR C}

namespace EvenTableLetters

variable (E : EvenTableLetters D DL DR C)

/-- **A packet read as a word of old letters** (Theorem 14.1): a packet from the source `src` to the source
one whose physical word and currents are those of the word `V`, with a change of coordinates `coord` from the
occupied chart of the packet to the coordinates of the table, carrying the packet passages to the word blocks of
both strands and the chart to the coordinate isometry of the word. -/
structure WordChain (V : Word) (src : NativeSourceUnit period phasePeriod) where
  arity : ℕ
  word : Fin arity → Bool
  currents : Fin arity → D.residuePalette.PortCurrent
  Index : Type
  [fintypeIndex : Fintype Index]
  [decidableIndex : DecidableEq Index]
  packet : NativeMarkedSourcePacket (C.source DL.control) src (nativeSourceOne C.large) word currents Index
  coord : Matrix (WordAssign E.dim V) Index ℂ
  fine : List.ofFn word = wordFine E.fine V
  current : List.ofFn currents = wordCurrent D.residuePalette E.current V
  transport : ∀ s, IsBlockTransport (letterWordPassage (E.passMatrix s) V) (packetPassage packet s).operator coord
  embedRead : ∀ (o : WordAssign E.dim V) (y : Fin arity → Fin q ⊕ Fin q),
    E.K.complexEmbedding (wordEmbed E.fine E.embed V (WordAssign.toList V o) (List.ofFn y)) =
      (packet.cut.chart * coordᴴ) y o

attribute [instance] WordChain.fintypeIndex WordChain.decidableIndex

/-- **A word of old letters as a packet based at the source one** (Theorem 14.1 and Lemma 14.20). -/
abbrev WordPacket (V : Word) := E.WordChain V (nativeSourceOne C.large)

/-- The comparison of the coordinates of the letter of a key with the occupied chart of its packet. -/
def keyCoord (k : EntranceTableKey D period phasePeriod DL DR) :
    Matrix (Fin (E.dim (tableLetterIndex D DL DR k))) (entranceTableSegment D DL DR C k).Index ℂ :=
  Matrix.of fun a x => ((E.J k)ᴴ * (entranceTableSegment D DL DR C k).packet.cut.chart)
    ((E.eX k).symm (Fin.cast (E.dim_index k) a)) x

/-- **The passages of the letter of a key** are the transports of the passages of its packet (Theorem 14.1). -/
theorem keyTransport (s : Bool) (k : EntranceTableKey D period phasePeriod DL DR) :
    IsBlockTransport (E.passMatrix s (tableLetterIndex D DL DR k, false))
      (packetPassage (entranceTableSegment D DL DR C k).packet s).operator (E.keyCoord k) :=
  IsBlockTransport.ofNatBlock (E.dim_index k) _ (keyTransport_iso D DL DR C E.S E.J E.range k) (E.eX k) _ _
    (fun j i a b => by
      change E.K.complexEmbedding (E.pass s (tableLetterIndex D DL DR k, false) j i a b) = _
      rw [E.pass_index s k false]
      exact E.passRead k s j i a b)

/-- The passage through a flagged letter is the mate of the passage through the letter (Theorem 14.1). -/
theorem passMatrix_flag (s : Bool) (n : ℕ) (hn : n ∈ E.oldLetters) :
    E.passMatrix s (n, true) = checkerboardMatePassage (E.passMatrix s (n, false)) := by
  ext ⟨a, j⟩ ⟨i, b⟩
  simp only [passMatrix, checkerboardMatePassage, passageBlock, Matrix.of_apply]
  exact congrArg E.K.complexEmbedding (E.mate s (n, false) hn j i a b)

omit [Nonempty (Fin q)] in
/-- The passage of the dual packet is the mate of the passage. -/
theorem packetPassage_dual {a b : NativeSourceUnit period phasePeriod} {n : ℕ} {u : Fin n → Bool}
    {p : Fin n → D.residuePalette.PortCurrent} {X : Type} [Fintype X] [DecidableEq X]
    (A : NativeMarkedSourcePacket (C.source DL.control) a b u p X) (s : Bool) :
    (packetPassage A.dual s).operator = checkerboardMatePassage (packetPassage A s).operator := by
  cases s <;> rfl

/-- The coordinates of the letter of a key are the occupied chart of its packet changed by `keyCoord`. -/
theorem key_embed (k : EntranceTableKey D period phasePeriod DL DR) (a : Fin (E.dim (tableLetterIndex D DL DR k)))
    (y : Fin (entranceTableSegment D DL DR C k).arity → Fin q ⊕ Fin q) :
    E.K.complexEmbedding (E.embed (tableLetterIndex D DL DR k) a.val (List.ofFn y)) =
      ((entranceTableSegment D DL DR C k).packet.cut.chart * (E.keyCoord k)ᴴ) y a := by
  have read := E.embed_read k (Fin.cast (E.dim_index k) a) y
  simp only [Fin.val_cast] at read
  rw [read]
  set A := (entranceTableSegment D DL DR C k).packet.cut.chart
  have back : A * ((E.J k)ᴴ * A)ᴴ = E.J k := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, ← Matrix.mul_assoc, ← E.range k,
      Matrix.mul_assoc, E.iso k, Matrix.mul_one]
  have e := congrFun (congrFun back y) ((E.eX k).symm (Fin.cast (E.dim_index k) a))
  rw [← e]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, keyCoord, Matrix.of_apply]
  rfl

/-- The change of coordinates of an oriented key: `keyCoord` for the letter, its conjugate for the dual. -/
def orientedCoord (k : EntranceTableKey D period phasePeriod DL DR) :
    Bool → Matrix (Fin (E.dim (tableLetterIndex D DL DR k))) (entranceTableSegment D DL DR C k).Index ℂ
  | false => E.keyCoord k
  | true => (E.keyCoord k).map star

/-- **The packet of an oriented key read in the table** (Theorem 14.1): a change of coordinates carrying its
passages to the blocks of the oriented letter and its chart to the coordinates of the oriented letter, with the
physical word and the currents of the oriented letter. -/
theorem orientedSegment_spec (k : EntranceTableKey D period phasePeriod DL DR) (o : Bool) :
      (∀ s, IsBlockTransport (E.passMatrix s (tableLetterIndex D DL DR k, o))
        (packetPassage (orientedSegment D DL DR C k o).packet s).operator (E.orientedCoord k o)) ∧
      (∀ (a : Fin (E.dim (tableLetterIndex D DL DR k))) (y : Fin (orientedSegment D DL DR C k o).arity → Fin q ⊕ Fin q),
        E.K.complexEmbedding (orEmbed E.embed (tableLetterIndex D DL DR k, o) a.val (List.ofFn y)) =
          ((orientedSegment D DL DR C k o).packet.cut.chart * (E.orientedCoord k o)ᴴ) y a) ∧
      List.ofFn (orientedSegment D DL DR C k o).word = orFine E.fine (tableLetterIndex D DL DR k, o) ∧
      List.ofFn (orientedSegment D DL DR C k o).currents =
        orCurrent D.residuePalette E.current (tableLetterIndex D DL DR k, o) := by
  have old : tableLetterIndex D DL DR k ∈ E.oldLetters := (E.mem_oldLetters _).mpr ⟨k, rfl⟩
  cases o
  · refine ⟨fun s => E.keyTransport s k, fun a y => ?_, ?_, ?_⟩
    · simp only [orEmbed, Bool.false_eq_true, ite_false]
      exact E.key_embed k a y
    · simp only [orFine, Bool.false_eq_true, ite_false]
      exact (E.fine_key k).symm
    · simp only [orCurrent, Bool.false_eq_true, ite_false]
      exact (E.current_key k).symm
  · refine ⟨fun s => ?_, fun a y => ?_, ?_, ?_⟩
    · rw [E.passMatrix_flag s _ old]
      change IsBlockTransport _ (packetPassage (entranceTableSegment D DL DR C k).packet.dual s).operator _
      rw [packetPassage_dual]
      exact (E.keyTransport s k).mate
    · simp only [orEmbed, ite_true, E.star_emb]
      have hy : (List.ofFn y).reverse = List.ofFn (y ∘ Fin.rev) := (ofFn_comp_rev y).symm
      rw [hy, E.key_embed k a (y ∘ Fin.rev)]
      change star (((entranceTableSegment D DL DR C k).packet.cut.chart * (E.keyCoord k)ᴴ) (y ∘ Fin.rev) a) =
        (MarkedRectangularOperator.reverseDualProbeChart (entranceTableSegment D DL DR C k).packet.cut.chart * ((E.keyCoord k).map star)ᴴ) y a
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply, MarkedRectangularOperator.reverseDualProbeChart,
        Matrix.of_apply, star_sum, star_mul', star_star]
    · simp only [orFine, ite_true]
      change List.ofFn ((entranceTableSegment D DL DR C k).word ∘ Fin.rev) = _
      rw [ofFn_comp_rev, E.fine_key k]
    · simp only [orCurrent, ite_true]
      change List.ofFn (fun i => -(entranceTableSegment D DL DR C k).currents i.rev) = _
      rw [E.current_key k, show (fun i => -(entranceTableSegment D DL DR C k).currents i.rev) =
        (fun i => -(entranceTableSegment D DL DR C k).currents i) ∘ Fin.rev from rfl, ofFn_comp_rev, List.map_ofFn]
      rfl

/-- The empty word is the empty packet at the source one. -/
def emptyChain : E.WordChain [] (nativeSourceOne C.large) where
  arity := 0
  word := Fin.elim0
  currents := 0
  Index := Unit
  packet := NativeMarkedSourcePacket.empty DL.control DR.control
  coord := Matrix.of fun _ _ => 1
  fine := rfl
  current := by simp [wordCurrent]
  transport s := by
    refine ⟨by
      ext ⟨⟩ ⟨⟩
      change ∑ _x : Unit, star (1 : ℂ) * 1 = (1 : Matrix Unit Unit ℂ) () ()
      simp, fun j i => ?_⟩
    ext ⟨⟩ ⟨⟩
    cases s <;>
    · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Fintype.univ_unit,
        Finset.sum_singleton, mul_one, star_one, one_mul]
      change (if (j : Fin q) = i then (1 : ℂ) else 0) = star ((1 : Matrix (Fin q) (Fin q) ℂ) i j)
      by_cases h : j = i
      · subst h; simp
      · simp [h, Ne.symm h]
  embedRead o y := by
    have hy : List.ofFn y = [] := by simp
    rw [hy]
    simp only [WordAssign.toList, wordEmbed, map_one, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      star_one, mul_one, Fintype.univ_unit, Finset.sum_singleton]
    rfl

omit [Nonempty (Fin q)] in
/-- The passage of the successive packet is the successive carrier passage. -/
theorem packetPassage_successive {a b c : NativeSourceUnit period phasePeriod} {n m : ℕ} {u : Fin n → Bool}
    {v : Fin m → Bool} {p : Fin n → D.residuePalette.PortCurrent} {p' : Fin m → D.residuePalette.PortCurrent}
    {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (A : NativeMarkedSourcePacket (C.source DL.control) a b u p X)
    (B : NativeMarkedSourcePacket (C.source DL.control) b c v p' Y) (s : Bool) :
    (packetPassage (A.successive DL.control DR.control B) s).operator =
      successiveCarrierPassage (packetPassage A s).operator (packetPassage B s).operator := by
  cases s <;> rfl

omit [Nonempty (Fin q)] in
/-- The ordered product chart at an appended index is the product of the charts. -/
theorem orderedProductChart_append_entry {n m : ℕ} {X Y : Type} (A : Matrix (Fin n → Fin q ⊕ Fin q) X ℂ)
    (B : Matrix (Fin m → Fin q ⊕ Fin q) Y ℂ) (u : Fin n → Fin q ⊕ Fin q) (v : Fin m → Fin q ⊕ Fin q) (x : X) (z : Y) :
    MarkedRectangularOperator.orderedProductChart A B (Fin.append u v) (x, z) = A u x * B v z := by
  change (A ⊗ₖ B) ((Fin.appendEquiv n m).symm ((Fin.appendEquiv n m) (u, v))) (x, z) = _
  rw [Equiv.symm_apply_apply, Matrix.kronecker_apply]

omit [Nonempty (Fin q)] in
/-- The word chart times a Kronecker product at an appended index is the product of the two parts. -/
theorem wordChart_mul_kronecker {n m : ℕ} {X Y X' Y' : Type} [Fintype X] [Fintype Y]
    (A : Matrix (Fin n → Fin q ⊕ Fin q) X ℂ) (B : Matrix (Fin m → Fin q ⊕ Fin q) Y ℂ)
    (TA : Matrix X' X ℂ) (TB : Matrix Y' Y ℂ) (u : Fin n → Fin q ⊕ Fin q) (v : Fin m → Fin q ⊕ Fin q)
    (a : X') (t : Y') :
    (MarkedRectangularOperator.orderedProductChart A B * (TA ⊗ₖ TB)ᴴ) (Fin.append u v) (a, t) =
      (A * TAᴴ) u a * (B * TBᴴ) v t := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
    orderedProductChart_append_entry, star_mul', Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun x _ => ?_
  ring

/-- **A letter followed by a word** (Theorem 14.1): the packet of an oriented key followed by a packet read as a
word, on the successive packet, is read as the longer word. -/
def consChain (k : EntranceTableKey D period phasePeriod DL DR) (o : Bool) {V : Word}
    (tail : E.WordChain V (orientedSegment D DL DR C k o).last) :
    E.WordChain ((tableLetterIndex D DL DR k, o) :: V) (orientedSegment D DL DR C k o).first :=
  let S := orientedSegment D DL DR C k o
  let Tk := E.orientedCoord k o
  have spec := E.orientedSegment_spec k o
  { arity := S.arity + tail.arity
    word := Fin.append S.word tail.word
    currents := Fin.append S.currents tail.currents
    Index := (entranceTableSegment D DL DR C k).Index × tail.Index
    packet := S.packet.successive DL.control DR.control tail.packet
    coord := Tk ⊗ₖ tail.coord
    fine := by
      rw [List.ofFn_fin_append, spec.2.2.1, tail.fine]
      simp [wordFine]
    current := by
      rw [List.ofFn_fin_append, spec.2.2.2, tail.current]
      simp [wordCurrent]
    transport := fun s => by
      rw [packetPassage_successive]
      exact (spec.1 s).successive (tail.transport s)
    embedRead := fun o' y => by
      obtain ⟨a, t⟩ := o'
      have hy : y = Fin.append (fun i => y (Fin.castAdd tail.arity i)) (fun i => y (Fin.natAdd S.arity i)) :=
        (Fin.append_castAdd_natAdd).symm
      rw [hy]
      change E.K.complexEmbedding (wordEmbed E.fine E.embed ((tableLetterIndex D DL DR k, o) :: V)
        (a.val :: WordAssign.toList V t) (List.ofFn (Fin.append _ _))) =
        (MarkedRectangularOperator.orderedProductChart S.packet.cut.chart tail.packet.cut.chart *
          (Tk ⊗ₖ tail.coord)ᴴ) (Fin.append _ _) (a, t)
      rw [wordChart_mul_kronecker, List.ofFn_fin_append]
      have len : (orFine E.fine (tableLetterIndex D DL DR k, o)).length =
          (List.ofFn fun i => y (Fin.castAdd tail.arity i)).length := by
        rw [← spec.2.2.1, List.length_ofFn, List.length_ofFn]
      simp only [wordEmbed, len, List.take_left', List.drop_left', map_mul]
      rw [spec.2.1 a, tail.embedRead t] }

/-- **A chain of oriented keys as one packet** (Theorem 14.1 and Lemma 14.20): the successive packet of the oriented
keys, ending with the empty packet at the source one, read as the table word of the keys. -/
def wordChain : (KW : List (EntranceTableKey D period phasePeriod DL DR × Bool)) →
    (src : NativeSourceUnit period phasePeriod) → KeyChain D DL DR C src KW →
    E.WordChain (tableWordOf D DL DR KW) src
  | [], _, rfl => E.emptyChain
  | p :: KW, _, ⟨rfl, h⟩ => E.consChain p.1 p.2 (wordChain KW _ h)

/-- The key of a numbered letter. -/
def keyOf (_E : EvenTableLetters D DL DR C) (n : ℕ) : EntranceTableKey D period phasePeriod DL DR :=
  keyAt (tableLetterIndex D DL DR) (defaultKey D DL DR C) n

/-- The table letter index of the key of an old letter is the letter. -/
theorem index_keyOf {n : ℕ} (hn : n ∈ E.oldLetters) : tableLetterIndex D DL DR (E.keyOf n) = n := by
  obtain ⟨k, rfl⟩ := (E.mem_oldLetters n).mp hn
  rw [keyOf, keyAt_index _ _ (tableLetterIndex_injective D DL DR)]

/-- The letter path of an indexed letter is the first and last unit of its segment. -/
theorem letterPath_index (k : EntranceTableKey D period phasePeriod DL DR) (o : Bool) :
    letterPathOf E.letterPath (tableLetterIndex D DL DR k, o) =
      ((orientedSegment D DL DR C k o).first.val.val, (orientedSegment D DL DR C k o).last.val.val) := by
  have hk : keyAt (tableLetterIndex D DL DR) (defaultKey D DL DR C) (tableLetterIndex D DL DR k) = k :=
    keyAt_index _ _ (tableLetterIndex_injective D DL DR) k
  cases o <;> simp [letterPathOf, letterPath, keyPath, hk, orientedSegment]

omit [Nonempty (Fin q)] in
/-- Units with the same value are equal. -/
theorem unit_ext {a b : NativeSourceUnit period phasePeriod} (h : a.val.val = b.val.val) : a = b :=
  Subtype.ext (Fin.ext h)

/-- A word of keys whose table word is based at a source chains its packets from that source to the source one. -/
theorem keyChain_of_pathChain : ∀ (KW : List (EntranceTableKey D period phasePeriod DL DR × Bool))
    (src : NativeSourceUnit period phasePeriod),
    PathChain E.letterPath src.val.val (tableWordOf D DL DR KW) → KeyChain D DL DR C src KW
  | [], src, h => unit_ext (h.trans rfl)
  | p :: KW, src, h => by
      obtain ⟨h1, h2⟩ := h
      rw [E.letterPath_index p.1 p.2] at h1 h2
      exact ⟨unit_ext h1, keyChain_of_pathChain KW _ h2⟩

/-- **Every word of old letters based at the source one is one native packet** (Theorem 14.1 and Lemma 14.20): the
successive packet of the packets of its letters (the genuine dual at a flagged letter), read as the word in the
coordinates of the table. -/
theorem exists_wordPacket (V : Word) (old : ∀ a ∈ V, a.1 ∈ E.oldLetters)
    (based : PathChain E.letterPath 1 V) : Nonempty (E.WordPacket V) := by
  let KW := V.map fun x => (E.keyOf x.1, x.2)
  have hKW : tableWordOf D DL DR KW = V := by
    simp only [KW, tableWordOf, List.map_map]
    conv_rhs => rw [← List.map_id V]
    refine List.map_congr_left fun x hx => ?_
    simp [E.index_keyOf (old x hx)]
  have chain : KeyChain D DL DR C (nativeSourceOne C.large) KW :=
    E.keyChain_of_pathChain KW _ (by rw [hKW]; exact based)
  rw [← hKW]
  exact ⟨E.wordChain KW _ chain⟩

end EvenTableLetters

end SymPlGH.Record.Direct
