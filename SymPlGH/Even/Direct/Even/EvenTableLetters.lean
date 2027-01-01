module

public import SymPlGH.Even.Direct.Table.TableKeyCubes
public import SymPlGH.Even.Direct.Table.TableLetterSide
public import SymPlGH.Even.Direct.Table.TableTransfer
public import SymPlGH.Even.Direct.CarrierMaximalCodeReads
public import SymPlGH.Even.Direct.KeyCodeReads

/-!
# The letters of the replay table of an even datum

Lemma 14.13 (Lemma 14.13),
Lemma 14.21 (Section 14), Lemmas 14.24 and 14.32 (Section 14). The old letters of the
replay table are the keys of the datum (carries, bank currents, pads), numbered by `tableLetterIndex`.
`EvenTableLetters` collects, over one exact conjugation-closed field, an entrance letter for every key,
the letter side and the code side of the table, the passage of every code through every letter, and the
source cube of every oriented letter. From it:

* the letter data `dim`, `fine`, `current`, `embed`, `letterPath`, the strand blocks `pass` and the code
  blocks `codePass` of the table, with the codes `Q_R`, `Q_L`, `D_R` numbered `0, 1, 2` and the reader of a
  letter (Lemma 13.23: `D_R` for a carry, `Q_s` for a current or a pad of the shore `s`);
* the laws `magic`, `mate`, `codeMagic`, `codeMate`, the actual letters (`actualLetter`), the code
  crossings (the clause `codes` of `ReplayTable.ActualFor`) and the four laws of the host passage of
  the blocks (`hostUnit`, `hostReadsP`, `hostReadsQ`, `hostProduct`);
* `exists_evenTableLetters`: the data over any exact field containing the field of the datum.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator
  FieldReaderCycle SymPlGH.Envelope
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Matrix

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  (D : FramedProductData P₀ R₀)
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  (DL : NativeBankShoreData L) (DR : NativeBankShoreData T)
  (C : D.RightEntranceCarriers DR.control period phasePeriod)

/-- The key standing for the numbers that name no letter: the pad of the shore L on the path `1 → 1`. -/
def defaultKey : EntranceTableKey D period phasePeriod DL DR :=
  .inr (.inl (false, nativeSourceOne C.large, nativeSourceOne C.large))

/-- The code of a number: `Q_R`, `Q_L`, `D_R` are `0`, `1`, `2` (every larger number reads `D_R`). -/
def codeOfNat : ℕ → EntranceCode
  | 0 => .right
  | 1 => .left
  | _ => .classCode

/-- **The reader of a key** (for Lemma 14.13): a carry is read by the class code `D_R`, a current of
`Bank_L` (at the source `1` or as a field current) and a pad of the shore L by `Q_L`, a current of `Bank_R` and
a pad of the shore R by `Q_R`. -/
def keyReader : EntranceTableKey D period phasePeriod DL DR → Fin 3
  | .inl (.inl _) => 2
  | .inl (.inr (.inl _)) => 1
  | .inl (.inr (.inr _)) => 0
  | .inr (.inl (false, _, _)) => 1
  | .inr (.inl (true, _, _)) => 0
  | .inr (.inr (.inl _)) => 1
  | .inr (.inr (.inr _)) => 0

/-- **The letters of the replay table of an even datum** (for Lemma 14.20): the
field with the field of the datum and a star, an entrance letter for every key, the letter side and the
code side of the table, the code passages, and the source cube of every oriented letter. -/
structure EvenTableLetters where
  K : ExactFieldPresentation
  starRing : StarRing K.K
  ι : D.presentation.field.K →+* K.K
  ι_emb : ∀ z, K.complexEmbedding (ι z) = D.presentation.field.complexEmbedding z
  star_emb : ∀ z, K.complexEmbedding (star z) = star (K.complexEmbedding z)
  letter : EntranceTableKey D period phasePeriod DL DR → EntranceLetter D.residuePalette ι
  /-- The orthonormal coordinates of the letters: another chart of the range of the packet of each key. -/
  S : EntranceTableKey D period phasePeriod DL DR → Type
  fS : ∀ k, Fintype (S k)
  dS : ∀ k, DecidableEq (S k)
  eX : ∀ k, S k ≃ Fin (letter k).dim
  J : ∀ k, Matrix (Fin (entranceTableSegment D DL DR C k).arity → Fin q ⊕ Fin q) (S k) ℂ
  iso : ∀ k, (J k)ᴴ * J k = 1
  range : ∀ k, J k * (J k)ᴴ = (entranceTableSegment D DL DR C k).packet.cut.chart *
    (entranceTableSegment D DL DR C k).packet.cut.chartᴴ
  read : ∀ k (a : Fin (letter k).dim) y, K.complexEmbedding ((letter k).embed a (List.ofFn y)) = J k y ((eX k).symm a)
  /-- The coordinates of the codes. -/
  Ec : ∀ c : EntranceCode, EntranceCodeType D (L := L) (T := T) DR c → (Fin (entranceCodeLength c) → Fin q ⊕ Fin q) → K.K
  Eread : ∀ c z y, K.complexEmbedding (Ec c z y) = entranceCodeChart D DL DR C c y z
  /-- Every code passes every letter (for Lemma 14.20). -/
  codeReads : ∀ k c, KeyCodeRead D DL DR C k c
  /-- The probe placements of the codes through the two strands at every source (for Lemma 14.20). -/
  probeL : NativeSourceUnit period phasePeriod → (c : EntranceCode) → NativeProbePlacement D.residuePalette
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
    D.presentation.field.complexEmbedding false (entranceCodeWord c) (entranceCodeChart D DL DR C c)
  probeR : NativeSourceUnit period phasePeriod → (c : EntranceCode) → NativeProbePlacement D.residuePalette
    (rightCarryColour q q) D.presentation.field.complexEmbedding true (entranceCodeWord c)
    (entranceCodeChart D DL DR C c)
  /-- The passage of a code through `A_L` at the source `t` is `c^t` (Lemma 14.24). -/
  probeL_pass : ∀ t c, (probeL t c).passage = codeStrandL D DL DR C t c
  /-- The passage of a code through `A_R` at the source `t` is `c^t` (Lemma 14.24). -/
  probeR_pass : ∀ t c, (probeR t c).passage = codeStrandR D DL DR C t c
  /-- Every code passage is a restriction of physical passages (for Lemma 14.20). -/
  codeRestricted : ∀ k c, KeyCodeRestricted D DL DR C probeL probeR k c (codeReads k c)
  fine_segment : ∀ k, (letter k).fine = List.ofFn (entranceTableSegment D DL DR C k).word
  current_segment : ∀ k, (letter k).current = List.ofFn (entranceTableSegment D DL DR C k).currents
  /-- The strand blocks of each letter are the passages of its packet in the coordinates `J`. -/
  passRead : ∀ k s j i a b, K.complexEmbedding ((letter k).pass s j i a b) =
    natBlock (reindexPassage (eX k) (Equiv.refl (Fin q))
      (transportCodePassage ((J k)ᴴ * (entranceTableSegment D DL DR C k).packet.cut.chart)
        (packetPassage (entranceTableSegment D DL DR C k).packet s).operator)) j i a b
  /-- Every oriented letter has the source cube of its path (Theorem 14.1). -/
  cube : ∀ a : Letter, (∃ k, tableLetterIndex D DL DR (period := period) (phasePeriod := phasePeriod) k = a.1) →
    LetterCube (sideDim (tableLetterIndex D DL DR) (defaultKey D DL DR C)
        (tableKeyLetters D DL DR C letter S fS dS eX J iso range read)) q
      (keyedPass (tableLetterIndex D DL DR) letter false) (keyedPass (tableLetterIndex D DL DR) letter true) a
      (unitCrossing D ι (letterPathOf (keyPath D DL DR C (defaultKey D DL DR C)) a).1)
      (unitCrossing D ι (letterPathOf (keyPath D DL DR C (defaultKey D DL DR C)) a).2)

attribute [instance] EvenTableLetters.starRing

namespace EvenTableLetters

variable {D DL DR C} (E : EvenTableLetters D DL DR C)

attribute [instance] EvenTableLetters.fS EvenTableLetters.dS

/-- The letter side of the table. -/
def Ls : KeyLetters D.residuePalette E.K.K E.K.complexEmbedding (EntranceTableKey D period phasePeriod DL DR) :=
  tableKeyLetters D DL DR C E.letter E.S E.fS E.dS E.eX E.J E.iso E.range E.read

/-- The code side of the table. -/
def Ts : TableCodes D.residuePalette E.K.K E.K.complexEmbedding EntranceCode :=
  tableKeyCodesSide D DL DR C E.Ec E.Eread

/-- The passage of every code through every letter. -/
def reads (k : EntranceTableKey D period phasePeriod DL DR) (c : EntranceCode) :
    CodeLetterRead D.residuePalette D.presentation.field.complexEmbedding (E.Ls.word k) (E.Ls.currents k)
      (E.Ls.chart k) (E.Ts.word c) (E.Ts.currents c) (E.Ts.chart c) :=
  E.codeReads k c

/-- The fine word of a letter is the word of its key. -/
theorem fine_letter (k : EntranceTableKey D period phasePeriod DL DR) : (E.letter k).fine = List.ofFn (E.Ls.word k) :=
  E.fine_segment k

/-- The currents of a letter are the currents of its key. -/
theorem current_letter (k : EntranceTableKey D period phasePeriod DL DR) :
    (E.letter k).current = List.ofFn (E.Ls.currents k) :=
  E.current_segment k

/-- The dimension of a letter is the dimension of its key. -/
theorem dim_letter (k : EntranceTableKey D period phasePeriod DL DR) : (E.letter k).dim = E.Ls.dim k := rfl

/-- The embedding of a letter is the embedding of its key. -/
theorem embed_letter (k : EntranceTableKey D period phasePeriod DL DR) (a : E.Ls.Y k) (y : Fin (E.Ls.n k) → Fin q ⊕ Fin q) :
    (E.letter k).embed (E.Ls.eY k a) (List.ofFn y) = E.Ls.E k a y := rfl

/-- The word of a letter key is the word of its entrance segment. -/
theorem word_key (k : EntranceTableKey D period phasePeriod DL DR) :
    List.ofFn (E.Ls.word k) = List.ofFn (entranceTableSegment D DL DR C k).word := rfl

/-- The currents of a letter key are those of its entrance segment. -/
theorem currents_key (k : EntranceTableKey D period phasePeriod DL DR) :
    List.ofFn (E.Ls.currents k) = List.ofFn (entranceTableSegment D DL DR C k).currents := rfl

/-- The number of a key. -/
abbrev index : EntranceTableKey D period phasePeriod DL DR → ℕ := tableLetterIndex D DL DR

/-- The old letters: the numbers of all keys. -/
def oldLetters (_E : EvenTableLetters D DL DR C) : List ℕ := List.range (Fintype.card (EntranceTableKey D period phasePeriod DL DR))

/-- The old letters are the table letter indices. -/
theorem mem_oldLetters (x : ℕ) : x ∈ E.oldLetters ↔
    ∃ k, tableLetterIndex D DL DR (period := period) (phasePeriod := phasePeriod) k = x := by
  simp only [oldLetters, List.mem_range]
  constructor
  · intro hx
    exact ⟨(Fintype.equivFin _).symm ⟨x, hx⟩, by simp [tableLetterIndex]⟩
  · rintro ⟨k, rfl⟩
    exact (Fintype.equivFin _ k).isLt

/-- The dimension of a letter. -/
def dim : ℕ → ℕ := sideDim (tableLetterIndex D DL DR) (defaultKey D DL DR C) E.Ls

/-- The physical word of a letter. -/
def fine : ℕ → List Bool := sideFine (tableLetterIndex D DL DR) (defaultKey D DL DR C) E.Ls

/-- The currents of a letter. -/
def current : ℕ → List D.residuePalette.PortCurrent := sideCurrent (tableLetterIndex D DL DR) (defaultKey D DL DR C) E.Ls

/-- The coordinates of a letter. -/
def embed : ℕ → ℕ → List (Fin q ⊕ Fin q) → E.K.K := sideEmbed (tableLetterIndex D DL DR) (defaultKey D DL DR C) E.Ls

/-- The source path of a letter. -/
def letterPath (_E : EvenTableLetters D DL DR C) : ℕ → ℕ × ℕ := keyPath D DL DR C (defaultKey D DL DR C)

/-- The blocks of the passage of the strand `s` (`false` for `A_L`). -/
def pass (s : Bool) : Blocks E.K.K := keyedPass (tableLetterIndex D DL DR) E.letter s

/-- The blocks of the passage of the code numbered `c`. -/
def codePass (c : ℕ) : Blocks E.K.K :=
  keyedCodePass (ι := E.ι) (tableLetterIndex D DL DR) E.Ls E.Ts E.reads (codeOfNat c)

/-- The number of colours of the code numbered `c`. -/
def codeSize (c : ℕ) : ℕ := E.Ts.size (codeOfNat c)

/-- The reader of a letter (Lemma 13.23). -/
def reader (x : ℕ) : Fin 3 := keyReader D DL DR (keyAt (tableLetterIndex D DL DR) (defaultKey D DL DR C) x)

/-- The physical word of the code numbered `c`. -/
def codeWord (c : ℕ) : List Bool := codeWordOf E.Ts (codeOfNat c)

/-- The currents of the code numbered `c`. -/
def codeCurrent (c : ℕ) : List D.residuePalette.PortCurrent := codeCurrentOf E.Ts (codeOfNat c)

/-- The coordinates of the code numbered `c`. -/
def codeEmbed (c : ℕ) : ℕ → List (Fin q ⊕ Fin q) → E.K.K := codeEmbedOf E.Ts (codeOfNat c)

/-- The block of the datum in the table field, the Hadamard matrix of the table. -/
def H : Matrix (Fin q) (Fin q) E.K.K := powerBlock D E.ι 1

/-- The dimension at a table letter index is the dimension of the letter. -/
theorem dim_index (k : EntranceTableKey D period phasePeriod DL DR) : E.dim (tableLetterIndex D DL DR k) = (E.letter k).dim := by
  rw [E.dim_letter k]
  exact sideDim_index _ E.Ls (tableLetterIndex_injective D DL DR) k

/-- **The strand passages are magic** (Theorem 14.1). -/
theorem magic (s : Bool) : MagicBlocks E.dim E.oldLetters q (E.pass s) :=
  magic_keyedPass _ E.letter (tableLetterIndex_injective D DL DR) E.dim E.dim_index E.oldLetters
    (fun x hx => (E.mem_oldLetters x).mp hx) s

/-- **The mates of the dual letters** (Theorem 14.1). -/
theorem mate (s : Bool) (x : Letter) (hx : x.1 ∈ E.oldLetters) (j i a b : ℕ) :
    E.pass s (x.1, !x.2) j i a b = E.pass s x i j b a :=
  keyedPass_mate _ E.letter (tableLetterIndex_injective D DL DR) s x ((E.mem_oldLetters x.1).mp hx) j i a b

/-- **The code passages are magic** (Lemma 14.24). -/
theorem codeMagic (c : ℕ) : MagicBlocks E.dim E.oldLetters (E.codeSize c) (E.codePass c) :=
  magic_keyedCodePass _ E.Ls E.Ts E.reads E.star_emb E.ι_emb (tableLetterIndex_injective D DL DR) E.dim
    (fun k => sideDim_index _ E.Ls (tableLetterIndex_injective D DL DR) k) E.oldLetters
    (fun x hx => (E.mem_oldLetters x).mp hx) (codeOfNat c)

/-- **The code mates of the dual letters** (Lemma 14.24). -/
theorem codeMate (c : ℕ) (x : Letter) (hx : x.1 ∈ E.oldLetters)
    (j i a b : ℕ) : E.codePass c (x.1, !x.2) j i a b = E.codePass c x i j b a :=
  keyedCodePass_mate _ E.Ls E.Ts E.reads (tableLetterIndex_injective D DL DR) (codeOfNat c) x
    ((E.mem_oldLetters x.1).mp hx) j i a b

/-- The entrance letter of a key read in the coordinates of the table. -/
def tableLetter (k : EntranceTableKey D period phasePeriod DL DR) : EntranceLetter D.residuePalette E.ι :=
  (E.letter k).withEmbed (E.embed (tableLetterIndex D DL DR k))
    (sideEmbed_agree E.ι _ E.Ls (tableLetterIndex_injective D DL DR) (E.letter k) k (E.dim_letter k)
      (E.fine_letter k) (E.embed_letter k))

/-- The fine word at a table letter index is the fine word of the letter. -/
theorem fine_index (k : EntranceTableKey D period phasePeriod DL DR) :
    E.fine (tableLetterIndex D DL DR k) = (E.tableLetter k).fine := by
  change _ = (E.letter k).fine
  rw [E.fine_letter k]
  exact sideFine_index _ E.Ls (tableLetterIndex_injective D DL DR) k

/-- The current at a table letter index is the current of the letter. -/
theorem current_index (k : EntranceTableKey D period phasePeriod DL DR) :
    E.current (tableLetterIndex D DL DR k) = (E.tableLetter k).current := by
  change _ = (E.letter k).current
  rw [E.current_letter k]
  exact sideCurrent_index _ E.Ls (tableLetterIndex_injective D DL DR) k

/-- The passage at a table letter index is the oriented passage of the letter. -/
theorem pass_index (s : Bool) (k : EntranceTableKey D period phasePeriod DL DR) (o : Bool) :
    E.pass s (tableLetterIndex D DL DR k, o) = orientedPass ((E.tableLetter k).pass s) o :=
  keyedPass_index _ E.letter (tableLetterIndex_injective D DL DR) s k o

/-- **The physical word of a letter is that of the packet of its key** (for Lemma 14.20). -/
theorem fine_key (k : EntranceTableKey D period phasePeriod DL DR) :
    E.fine (tableLetterIndex D DL DR k) = List.ofFn (entranceTableSegment D DL DR C k).word := by
  rw [E.fine_index k]
  change (E.letter k).fine = _
  rw [E.fine_letter k, E.word_key k]

/-- **The currents of a letter are those of the packet of its key** (for Lemma 14.20). -/
theorem current_key (k : EntranceTableKey D period phasePeriod DL DR) :
    E.current (tableLetterIndex D DL DR k) = List.ofFn (entranceTableSegment D DL DR C k).currents := by
  rw [E.current_index k]
  change (E.letter k).current = _
  rw [E.current_letter k, E.currents_key k]

/-- **The code passages of a letter are placed crossings** (Lemma 14.24), the clause `codes` of
`ReplayTable.ActualFor` at the letter of `k`. -/
theorem codeCrossing (c : ℕ) (k : EntranceTableKey D period phasePeriod DL DR) (o : Bool) :
    ∃ κ : E.K.K, κ ≠ 0 ∧
      ∃ G : MarkedRectangularOperator D.residuePalette
        (Fin.append (E.codeWord c).get (orFine E.fine (tableLetterIndex D DL DR k, o)).get)
        (Fin.append (orFine E.fine (tableLetterIndex D DL DR k, o)).get (E.codeWord c).get)
        (Fin.append (currentAt D.residuePalette (E.codeCurrent c))
          (currentAt D.residuePalette (orCurrent D.residuePalette E.current (tableLetterIndex D DL DR k, o))))
        (Fin.append (currentAt D.residuePalette (orCurrent D.residuePalette E.current (tableLetterIndex D DL DR k, o)))
          (currentAt D.residuePalette (E.codeCurrent c))),
      ∀ j i a b, j < E.codeSize c → i < E.codeSize c → a < E.dim (tableLetterIndex D DL DR k) →
        b < E.dim (tableLetterIndex D DL DR k) →
        E.codePass c (tableLetterIndex D DL DR k, o) j i a b = κ *
          ∑ y : Fin (orFine E.fine (tableLetterIndex D DL DR k, o)).length → Fin q ⊕ Fin q,
            ∑ y' : Fin (E.codeWord c).length → Fin q ⊕ Fin q,
            ∑ z' : Fin (E.codeWord c).length → Fin q ⊕ Fin q,
            ∑ z : Fin (orFine E.fine (tableLetterIndex D DL DR k, o)).length → Fin q ⊕ Fin q,
              star (orEmbed E.embed (tableLetterIndex D DL DR k, o) a (List.ofFn y)) *
                star (E.codeEmbed c j (List.ofFn y')) *
                E.ι (G.table (Fin.append y y') (Fin.append z' z)) * E.codeEmbed c i (List.ofFn z') *
                  orEmbed E.embed (tableLetterIndex D DL DR k, o) b (List.ofFn z) :=
  keyed_codeCrossing E.ι _ E.Ls E.Ts (tableLetterIndex_injective D DL DR) E.reads E.star_emb E.ι_emb
    (codeOfNat c) k o

/-- The matrix `H` is a Hadamard matrix. -/
theorem hadamard : E.H.IsHadamard := by
  apply SymPlGH.Record.Direct.isHadamard_of_map E.K.complexEmbedding_injective E.star_emb
  have e : E.H.map E.K.complexEmbedding = Matrix.of fun i j => D.presentation.field.complexEmbedding (D.presentation.block i j) := by
    ext i j
    simp [H, powerBlock, E.ι_emb]
  rw [e]
  exact C.hadamard

/-- The number `q` is nonzero in the field. -/
theorem q_nonzero : (q : E.K.K) ≠ 0 := by
  have : CharZero E.K.K := E.K.charZero
  exact Nat.cast_ne_zero.mpr C.positive.ne'

/-- The host passage of a word: the blocks of the host passage `Γ^W` (Theorem 14.1). -/
def hostBlock (W : Word) (t s : List ℕ) : Matrix (Fin q) (Fin q) E.K.K →ₗ[E.K.K] Matrix (Fin q) (Fin q) E.K.K :=
  hostPassage E.dim E.H (E.pass false) (E.pass true) W t s

/-- **The host passage fixes the unit** (Lemma 14.13). -/
theorem hostUnit : ∀ W : Word, (∀ a ∈ W, a.1 ∈ E.oldLetters) →
    PathChain E.letterPath 1 W → ∀ t s, Valid E.dim W t → Valid E.dim W s →
      E.hostBlock W t s 1 = if t = s then 1 else 0 :=
  hostPassage_unit_of_magic E.hadamard E.q_nonzero (E.magic false) (E.magic true) E.letterPath

/-- **The host passage reads the corners of the shore L** (Lemma 14.13). -/
theorem hostReadsP : ∀ W : Word, (∀ a ∈ W, a.1 ∈ E.oldLetters) →
    PathChain E.letterPath 1 W → ∀ t s, Valid E.dim W t → Valid E.dim W s →
      ∀ x : Fin q, E.hostBlock W t s (checkerboardRowProjection x) =
        ∑ z : Fin q, wordBlock q (E.pass false) W z.val x.val t s • checkerboardRowProjection z :=
  hostPassage_readsP_of_magic E.hadamard E.q_nonzero (E.magic true) E.letterPath

/-- **The host passage reads the corners of the shore R** (Lemma 14.13). -/
theorem hostReadsQ : ∀ W : Word, (∀ a ∈ W, a.1 ∈ E.oldLetters) →
    PathChain E.letterPath 1 W → ∀ t s, Valid E.dim W t → Valid E.dim W s →
      ∀ y : Fin q, E.hostBlock W t s (checkerboardColumnProjection E.H y) =
        ∑ w : Fin q, wordBlock q (E.pass true) W w.val y.val t s • checkerboardColumnProjection E.H w :=
  hostPassage_readsQ_of_magic E.hadamard E.q_nonzero (E.magic false) E.letterPath

/-- **The host passage is natural for the host product** Lemma 14.7. -/
theorem hostProduct : ∀ W : Word, (∀ a ∈ W, a.1 ∈ E.oldLetters) →
    PathChain E.letterPath 1 W → ∀ t s, Valid E.dim W t → Valid E.dim W s →
      ∀ M N, E.hostBlock W t s (M * N) =
        sumOver E.dim W (fun m => E.hostBlock W t m M * E.hostBlock W m s N) :=
  hostPassage_product_of_cubes E.hadamard E.q_nonzero (E.magic false) (E.magic true) (unitCrossing D E.ι) rfl
    E.letterPath fun a ha => E.cube a ((E.mem_oldLetters a.1).mp ha)

end EvenTableLetters

/-- **The letters of the replay table exist** (Lemmas 14.21 and 14.24): over any exact field
`F₀` containing the field of the datum (and the roots of Theorem 14.1); the maximal codes pass the carriers by
`carrierMaximalCodeReads`. -/
theorem exists_evenTableLetters (F₀ : ExactFieldPresentation) (lift : D.presentation.field.K →ₐ[ℚ] F₀.K)
    (keep : ∀ z, F₀.complexEmbedding (lift z) = D.presentation.field.complexEmbedding z)
    (fixed : ∀ n ≤ q, ∃ root : D.presentation.field.K, D.presentation.field.complexEmbedding root = balancedCopyScale n) :
    ∃ (E : EvenTableLetters D DL DR C) (old : F₀.K →ₐ[ℚ] E.K.K),
      (∀ z, E.K.complexEmbedding (old z) = F₀.complexEmbedding z) ∧ E.ι = old.toRingHom.comp lift.toRingHom := by
  obtain ⟨K, old, st, keepK, starK, letter, S, fS, dS, eX, J, iso, range, read, Ec, Eread, -, fc, passRead⟩ :=
    exists_tableKeyCodes D DL DR C (period := period) (phasePeriod := phasePeriod) F₀ lift keep fixed (carrierMaximalCodeReads D DL DR C)
  obtain ⟨reads, hreads⟩ := exists_keyCodeReads D DL DR C (period := period) (phasePeriod := phasePeriod) fixed
  have hι : ∀ z, K.complexEmbedding ((old.toRingHom.comp lift.toRingHom) z) = D.presentation.field.complexEmbedding z :=
    fun z => by
      change K.complexEmbedding (old (lift z)) = _
      rw [keepK, keep]
  refine ⟨⟨K, st, old.toRingHom.comp lift.toRingHom, hι, starK, letter, S, fS, dS, eX, J, iso, range, read, Ec, Eread,
    reads, tableProbeL D DL DR C fixed, tableProbeR D DL DR C fixed, tableProbeL_passage D DL DR C fixed,
    tableProbeR_passage D DL DR C fixed, hreads, fun k => (fc k).1, fun k => (fc k).2, passRead,
    fun a ha => keyCube D DL DR C letter S eX J range passRead (defaultKey D DL DR C) starK hι _
      (fun k => sideDim_index _ (tableKeyLetters D DL DR C letter S fS dS eX J iso range read)
        (tableLetterIndex_injective D DL DR) k) a ha⟩, old, keepK, rfl⟩

end SymPlGH.Record.Direct
