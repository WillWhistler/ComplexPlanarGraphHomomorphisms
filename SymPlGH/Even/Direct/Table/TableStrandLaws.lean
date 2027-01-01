module

public import SymPlGH.Even.Direct.LetterRange
public import SymPlGH.Even.Direct.LetterOppositeCable

/-!
# The strand laws of the letter transports of the replay table

Lemma 14.13. Every letter `y` of the replay table of an even datum transports every current
`M` of the bank of the shore `s` to a current `N = tr y M` of the same bank (`EvenTableLetters.letterRange`), by the
letter transport `β_(y,M)`: the coordinates of the cable of `e_b ⊗ M_a` through `End(A_s)`
(`TransportLabel.letterTransport`). The transports of the two banks together give the letter transports of the
table (`letterTr`, `letterBeta`; a letter that is no bank current is fixed and transported by zero). They are
natural for the passages of both strands (`stepNatural_strand`): for the own strand of a current by the own square
of Lemma 14.13, with the own blocks of Lemma 14.13 (`OwnBankBlocks`); for the opposite strand by the opposite square,
the
current read at each source with the restricted cable of the source crossing (`strandBlocks`), the cable identity
of every letter coming from its source cube (Theorem 14.1). At the source one the blocks `strandBlocks` are the table
blocks, given the opposite blocks of Lemma 14.13 (`OppositeBankBlocks`, `strandBlocks_one`).

* `strandBank`, `strandCoord`, `shoreTr`, `letterTr`, `shoreBeta`, `letterBeta`, `bankCross`, `strandBlocks`.
* `OwnBankBlocks`, `OppositeBankBlocks`.
* `shoreTr_mem`, `letterTr_mem`, `stepNatural_strand`, `strandBlocks_one`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted
open scoped BigOperators

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
  {C : D.RightEntranceCarriers DR.control period phasePeriod}

namespace EvenTableLetters

variable (E : EvenTableLetters D DL DR C)

omit [Nonempty (Fin q)] in
/-- The bank key is injective. -/
theorem bankKey_injective (s : Bool) :
    Function.Injective (bankKey (period := period) (phasePeriod := phasePeriod) DL DR s) := by
  cases s
  · intro M N h
    exact Sum.inl_injective (Sum.inr_injective (Sum.inl_injective h))
  · intro M N h
    exact Sum.inr_injective (Sum.inr_injective (Sum.inl_injective h))

omit [Nonempty (Fin q)] in
/-- The bank letter is injective. -/
theorem bankLetter_injective (s : Bool) :
    Function.Injective (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR s) :=
  fun _ _ h => bankKey_injective s (tableLetterIndex_injective D DL DR h)

omit [Nonempty (Fin q)] in
/-- Left and right bank letters are distinct. -/
theorem bankLetter_disjoint (M : TableBank DL DR false) (N : TableBank DL DR true) :
    bankLetter (period := period) (phasePeriod := phasePeriod) DL DR false M ≠
      bankLetter (period := period) (phasePeriod := phasePeriod) DL DR true N := by
  intro h
  have := tableLetterIndex_injective D DL DR h
  simp [bankKey] at this

/-- The letters of the currents of the bank of the shore `s`. -/
def strandBank (s : Bool) : Set ℕ := Set.range (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR s)

omit [Nonempty (Fin q)] in
/-- A letter of one strand bank is not in the other. -/
theorem strandBank_disjoint (s : Bool) (x : ℕ) (hx : x ∈ strandBank (period := period) (phasePeriod := phasePeriod)
    (DL := DL) (DR := DR) s) : x ∉ strandBank (period := period) (phasePeriod := phasePeriod) (DL := DL) (DR := DR) (!s) := by
  rintro ⟨N, hN⟩
  obtain ⟨M, hM⟩ := hx
  cases s
  · exact bankLetter_disjoint M N (hM.trans hN.symm)
  · exact bankLetter_disjoint N M (hN.trans hM.symm)

/-- The coordinates of a letter of the bank of the shore `s` at the matrix entry `(u, v)` of `End(A_s)` (zero on
the other letters). -/
def strandCoord (s : Bool) (x a u v : ℕ) : E.K.K :=
  if h : ∃ M, bankLetter (period := period) (phasePeriod := phasePeriod) DL DR s M = x then
    E.tableBankCoord s h.choose a u v else 0

/-- The strand coordinate of a bank letter is its bank coordinate. -/
theorem strandCoord_bankLetter (s : Bool) (M : TableBank DL DR s) :
    E.strandCoord s (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR s M) = E.tableBankCoord s M := by
  have h : ∃ N, bankLetter (period := period) (phasePeriod := phasePeriod) DL DR s N =
      bankLetter (period := period) (phasePeriod := phasePeriod) DL DR s M := ⟨M, rfl⟩
  funext a u v
  simp only [strandCoord, h, dite_true]
  rw [bankLetter_injective s h.choose_spec]

/-- The key of the letter `y` (the default key if `y` names no key). -/
def strandKey (y : Letter) : EntranceTableKey D period phasePeriod DL DR :=
  keyAt (tableLetterIndex D DL DR) (defaultKey D DL DR C) y.1

/-- The table letter index of the strand key of an old letter is its name. -/
theorem index_strandKey (y : Letter) (hy : y.1 ∈ E.oldLetters) :
    tableLetterIndex D DL DR (strandKey (C := C) y) = y.1 := by
  obtain ⟨k, hk⟩ := (E.mem_oldLetters y.1).mp hy
  rw [strandKey, ← hk, keyAt_index _ _ (tableLetterIndex_injective D DL DR)]

/-- **The transport through a letter on the bank of the shore `s`** (for Lemma 14.13): the current `N` of
`EvenTableLetters.letterRange`; the other letters are fixed. -/
def shoreTr (s : Bool) (y : Letter) (x : ℕ) : ℕ :=
  if h : ∃ M, bankLetter (period := period) (phasePeriod := phasePeriod) DL DR s M = x then
    bankLetter (period := period) (phasePeriod := phasePeriod) DL DR s (E.letterRange s (strandKey (C := C) y) y.2 h.choose).choose
  else x

/-- The shore transport of a bank letter is the bank letter of the transported member. -/
theorem shoreTr_bankLetter (s : Bool) (y : Letter) (M : TableBank DL DR s) :
    E.shoreTr s y (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR s M) =
      bankLetter (period := period) (phasePeriod := phasePeriod) DL DR s
        (E.letterRange s (strandKey (C := C) y) y.2 M).choose := by
  have h : ∃ N, bankLetter (period := period) (phasePeriod := phasePeriod) DL DR s N =
      bankLetter (period := period) (phasePeriod := phasePeriod) DL DR s M := ⟨M, rfl⟩
  simp only [shoreTr, h, dite_true]
  exact congrArg (fun N => bankLetter (period := period) (phasePeriod := phasePeriod) DL DR s
    (E.letterRange s (strandKey (C := C) y) y.2 N).choose) (bankLetter_injective s h.choose_spec)

/-- The shore transport keeps the strand bank. -/
theorem shoreTr_mem (s : Bool) (y : Letter) (x : ℕ)
    (hx : x ∈ strandBank (period := period) (phasePeriod := phasePeriod) (DL := DL) (DR := DR) s) :
    E.shoreTr s y x ∈ strandBank (period := period) (phasePeriod := phasePeriod) (DL := DL) (DR := DR) s := by
  obtain ⟨M, rfl⟩ := hx
  rw [shoreTr_bankLetter]
  exact ⟨_, rfl⟩

/-- The shore transport fixes letters outside the strand bank. -/
theorem shoreTr_not_mem (s : Bool) (y : Letter) (x : ℕ)
    (hx : x ∉ strandBank (period := period) (phasePeriod := phasePeriod) (DL := DL) (DR := DR) s) :
    E.shoreTr s y x = x := by
  have h : ¬ ∃ M, bankLetter (period := period) (phasePeriod := phasePeriod) DL DR s M = x := hx
  simp only [shoreTr, h, dite_false]

open Classical in
/-- **The letter transports of the table, on the currents** (Section 14): the transport of a current of either
bank through a letter; the letters that are no bank currents are fixed. -/
def letterTr (y : Letter) (x : ℕ) : ℕ :=
  if x ∈ strandBank (period := period) (phasePeriod := phasePeriod) (DL := DL) (DR := DR) false then
    E.shoreTr false y x else E.shoreTr true y x

/-- The letter transport of a strand bank letter is its shore transport. -/
theorem letterTr_of_mem (s : Bool) (y : Letter) (x : ℕ)
    (hx : x ∈ strandBank (period := period) (phasePeriod := phasePeriod) (DL := DL) (DR := DR) s) :
    E.letterTr y x = E.shoreTr s y x := by
  cases s
  · simp [letterTr, hx]
  · have := strandBank_disjoint true x hx
    simp only [Bool.not_true] at this
    simp [letterTr, this]

/-- The letter transport keeps the strand bank. -/
theorem letterTr_mem (s : Bool) (y : Letter) (x : ℕ)
    (hx : x ∈ strandBank (period := period) (phasePeriod := phasePeriod) (DL := DL) (DR := DR) s) :
    E.letterTr y x ∈ strandBank (period := period) (phasePeriod := phasePeriod) (DL := DL) (DR := DR) s := by
  rw [E.letterTr_of_mem s y x hx]
  exact E.shoreTr_mem s y x hx

/-- The letter transport fixes letters outside both strand banks. -/
theorem letterTr_of_not_mem (y : Letter) (x : ℕ)
    (hL : x ∉ strandBank (period := period) (phasePeriod := phasePeriod) (DL := DL) (DR := DR) false)
    (hR : x ∉ strandBank (period := period) (phasePeriod := phasePeriod) (DL := DL) (DR := DR) true) :
    E.letterTr y x = x := by
  simp only [letterTr, hL, ite_false]
  exact E.shoreTr_not_mem true y x hR

/-- The letter transport keeps the old letters. -/
theorem letterTr_oldLetters (y : Letter) (x : ℕ) (hx : x ∈ E.oldLetters) : E.letterTr y x ∈ E.oldLetters := by
  by_cases hL : x ∈ strandBank (period := period) (phasePeriod := phasePeriod) (DL := DL) (DR := DR) false
  · obtain ⟨M, hM⟩ := E.letterTr_mem false y x hL
    exact (E.mem_oldLetters _).mpr ⟨_, hM⟩
  by_cases hR : x ∈ strandBank (period := period) (phasePeriod := phasePeriod) (DL := DL) (DR := DR) true
  · obtain ⟨M, hM⟩ := E.letterTr_mem true y x hR
    exact (E.mem_oldLetters _).mpr ⟨_, hM⟩
  rw [E.letterTr_of_not_mem y x hL hR]
  exact hx

/-- The letter transport of a current of the bank of the shore `s` (for Lemma 14.13): the coordinates of the cable of
`e_b ⊗ M_a` through `End(A_s)` in the coordinates of the transported current. -/
def shoreBeta (s : Bool) (y : Letter) (M n j b a : ℕ) : E.K.K :=
  TransportLabel.letterTransport q (E.dim y.1) (E.pass s y) (E.strandCoord s M) (E.strandCoord s (E.shoreTr s y M))
    n j b a

open Classical in
/-- **The letter transports of the table** (for Lemma 14.13): the transport of a current of either bank, zero on the
letters that are no bank currents. -/
def letterBeta (y : Letter) (M n j b a : ℕ) : E.K.K :=
  if M ∈ strandBank (period := period) (phasePeriod := phasePeriod) (DL := DL) (DR := DR) false then
    E.shoreBeta false y M n j b a
  else if M ∈ strandBank (period := period) (phasePeriod := phasePeriod) (DL := DL) (DR := DR) true then
    E.shoreBeta true y M n j b a
  else 0

/-- The letter factor of a strand bank letter is its shore factor. -/
theorem letterBeta_of_mem (s : Bool) (y : Letter) (M : ℕ)
    (hM : M ∈ strandBank (period := period) (phasePeriod := phasePeriod) (DL := DL) (DR := DR) s) :
    E.letterBeta y M = E.shoreBeta s y M := by
  funext n j b a
  cases s
  · simp [letterBeta, hM]
  · have := strandBank_disjoint true M hM
    simp only [Bool.not_true] at this
    simp [letterBeta, this, hM]

/-- The letter factor of a letter outside both strand banks, in closed form. -/
theorem letterBeta_of_not_mem (y : Letter) (M : ℕ)
    (hL : M ∉ strandBank (period := period) (phasePeriod := phasePeriod) (DL := DL) (DR := DR) false)
    (hR : M ∉ strandBank (period := period) (phasePeriod := phasePeriod) (DL := DL) (DR := DR) true) :
    E.letterBeta y M = fun _ _ _ _ => 0 := by
  funext n j b a
  simp [letterBeta, hL, hR]

/-- The source crossing `s_p` read for the opposite passage of a current of the bank of the shore `s`: the
crossing for `Bank_L` (Lemma 14.13), its inverse for `Bank_R` (Lemma 14.13). -/
def bankCross : Bool → ℕ → ℕ → ℕ → ℕ → ℕ → E.K.K
  | false, p => fun l y f x => unitCrossing D E.ι p f l y x
  | true, p => fun l y f x => star (unitCrossing D E.ι p y x f l)

open Classical in
/-- **The blocks of a current read at the source `p` for the strand `s`** (for Lemma 14.13): for a current of the
bank of the other shore, the restriction of the cable of the source crossing `s_p` (Lemma 14.13); for every
other letter, the table blocks. -/
def strandBlocks (s : Bool) (p M : ℕ) : ℕ → ℕ → ℕ → ℕ → E.K.K :=
  if M ∈ strandBank (period := period) (phasePeriod := phasePeriod) (DL := DL) (DR := DR) (!s) then
    TransportLabel.currentOpposite (q := q) (E.bankCross (!s) p) (E.strandCoord (!s)) M
  else E.pass s (M, false)

/-- **The own blocks of the currents of a bank** (Lemma 14.13): `R_(z x)(a', a) = q conj(M_a'(x, z)) M_a(x, z)` for
the passage of the strand `A_s` through the letter of a current of the bank of the shore `s`. -/
def OwnBankBlocks (s : Bool) : Prop :=
  ∀ (M : TableBank DL DR s) (z x a' a : ℕ), z < q → x < q →
    a' < E.dim (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR s M) →
    a < E.dim (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR s M) →
    E.pass s (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR s M, false) z x a' a =
      q * star (E.tableBankCoord s M a' x z) * E.tableBankCoord s M a x z

/-- **The opposite blocks of the currents of a bank** (Lemma 14.13): the passage of the opposite strand
through the letter of a current of the bank of the shore `s` is the restriction of the cable of the crossing
`s_1` (of its inverse for the shore R) through `End(A_s)`. -/
def OppositeBankBlocks (s : Bool) : Prop :=
  ∀ (M : TableBank DL DR s) (c y a' a : ℕ), c < q → y < q →
    a' < E.dim (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR s M) →
    a < E.dim (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR s M) →
    E.pass (!s) (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR s M, false) c y a' a =
      TransportLabel.currentOpposite (q := q) (E.bankCross s 1) (E.strandCoord s)
        (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR s M) c y a' a

/-- The own blocks in the coordinates `strandCoord` on the letters of a bank. -/
theorem ownBlocks_strand (s : Bool) (own : E.OwnBankBlocks s) (x : ℕ)
    (hx : x ∈ strandBank (period := period) (phasePeriod := phasePeriod) (DL := DL) (DR := DR) s)
    (z x' a' a : ℕ) (hz : z < q) (hx' : x' < q) (ha' : a' < E.dim x) (ha : a < E.dim x) :
    E.pass s (x, false) z x' a' a = q * star (E.strandCoord s x a' x' z) * E.strandCoord s x a x' z := by
  obtain ⟨M, rfl⟩ := hx
  rw [E.strandCoord_bankLetter]
  exact own M z x' a' a hz hx' ha' ha

/-- **The two range facts of a letter on the bank of the shore `s`** (for Lemma 14.13), in the coordinates
`strandCoord` and with the transport `shoreTr`, from `EvenTableLetters.letterRange`. -/
theorem shore_range (s : Bool) (y : Letter) (hy : y.1 ∈ E.oldLetters) (M : ℕ)
    (hM : M ∈ strandBank (period := period) (phasePeriod := phasePeriod) (DL := DL) (DR := DR) s) :
    (∀ b a u v j, b < E.dim y.1 → a < E.dim M → u < q → v < q → j < E.dim y.1 →
      ∑ n : Fin (E.dim (E.shoreTr s y M)), E.strandCoord s (E.shoreTr s y M) n.val u v *
        TransportLabel.letterTransport q (E.dim y.1) (E.pass s y) (E.strandCoord s M)
          (E.strandCoord s (E.shoreTr s y M)) n.val j b a =
        TransportLabel.letterCable q (E.dim y.1) (E.pass s y) b (E.strandCoord s M a) u v j) ∧
    (∀ n' b'' b₀ k j, n' < E.dim (E.shoreTr s y M) → b'' < E.dim y.1 → b₀ < E.dim y.1 → k < q → j < q →
      ∑ a₀ : Fin (E.dim M), TransportLabel.letterTransport q (E.dim y.1) (E.pass s y) (E.strandCoord s M)
          (E.strandCoord s (E.shoreTr s y M)) n' b'' b₀ a₀.val * star (E.strandCoord s M a₀.val k j) =
        ∑ u : Fin q, ∑ v : Fin q, star (E.strandCoord s (E.shoreTr s y M) n' u.val v.val) *
          ∑ c : Fin (E.dim y.1), E.pass s y j v.val b'' c.val * E.pass s y k u.val c.val b₀) := by
  obtain ⟨M₀, rfl⟩ := hM
  have spec := (E.letterRange s (strandKey (C := C) y) y.2 M₀).choose_spec
  rw [E.shoreTr_bankLetter, E.strandCoord_bankLetter, E.strandCoord_bankLetter]
  generalize (E.letterRange s (strandKey (C := C) y) y.2 M₀).choose = N at spec ⊢
  rw [E.index_strandKey y hy] at spec
  exact spec

/-- The blocks of a magic passage are orthogonal projections down a column. -/
theorem pass_colOrth (s : Bool) (y : Letter) (hy : y.1 ∈ E.oldLetters) (j k b₃ b'' c : ℕ) (hj : j < q)
    (hk : k < q) (hb₃ : b₃ < q) (hb'' : b'' < E.dim y.1) (hc : c < E.dim y.1) :
    ∑ c' : Fin (E.dim y.1), E.pass s y j k b'' c'.val * E.pass s y b₃ k c'.val c =
      if j = b₃ then E.pass s y j k b'' c else 0 := by
  split_ifs with e
  · subst e
    exact (E.magic s).idempotent y hy j k hj hk b'' c hb'' hc
  · exact (E.magic s).orthogonal y hy j b₃ k hj hb₃ hk e b'' c hb'' hc

/-- The entrywise power `H^u` of the block of the datum at the exponent of a source is a Hadamard matrix. -/
theorem powerBlock_source_hadamard (a : FieldReaderCycle.NativeSourceUnit period phasePeriod) :
    (powerBlock D E.ι a.val.val).IsHadamard := by
  apply SymPlGH.Record.Direct.isHadamard_of_map E.K.complexEmbedding_injective E.star_emb
  have e : (powerBlock D E.ι a.val.val).map E.K.complexEmbedding = (C.source DL.control a).matrix := by
    ext i j
    change E.K.complexEmbedding (E.ι (D.presentation.block i j) ^ a.val.val) = _
    rw [← map_pow, E.ι_emb]
    rfl
  rw [e]
  exact (C.source DL.control a).hadamard

/-- The two ends of the source path of a letter are exponents of sources. -/
theorem letterPath_sources (y : Letter) :
    ∃ a b : FieldReaderCycle.NativeSourceUnit period phasePeriod, letterPathOf E.letterPath y = (a.val.val, b.val.val) := by
  obtain ⟨x, o⟩ := y
  cases o
  · exact ⟨_, _, rfl⟩
  · exact ⟨_, _, rfl⟩

/-- The power blocks of the letter path are Hadamard matrices. -/
theorem letterPath_hadamard (y : Letter) :
    (powerBlock D E.ι (letterPathOf E.letterPath y).1).IsHadamard ∧
      (powerBlock D E.ι (letterPathOf E.letterPath y).2).IsHadamard := by
  obtain ⟨a, b, e⟩ := E.letterPath_sources y
  rw [e]
  exact ⟨E.powerBlock_source_hadamard a, E.powerBlock_source_hadamard b⟩

/-- **The cable identity of every letter for the opposite strand** (Section 14), from its source cube
(Theorem 14.1): on the bank of the shore `s` the own blocks are those of `A_s`, the opposite blocks those of
`A_(!s)`, and the crossings `bankCross s` at the first and last source of the letter. -/
theorem letter_oppositeCable (s : Bool) (y : Letter) (hy : y.1 ∈ E.oldLetters) :
    TransportLabel.OppositeCable (q := q) (d := E.dim y.1) (E.pass s y) (E.pass (!s) y)
      (E.bankCross s (letterPathOf E.letterPath y).1) (E.bankCross s (letterPathOf E.letterPath y).2) := by
  have cube := E.cube y ((E.mem_oldLetters y.1).mp hy)
  obtain ⟨hHa, hHb⟩ := E.letterPath_hadamard y
  cases s
  · exact oppositeCable_of_cube_left (dim := E.dim) (hL := E.pass false) (hR := E.pass true) hHa hHb E.q_nonzero cube
  · exact oppositeCable_of_cube_right (dim := E.dim) (hL := E.pass false) (hR := E.pass true) hHa E.q_nonzero cube

/-- **The strand laws of the letter transports** (for Lemma 14.13): the letter transports of the table are natural for
the passage of each strand, a current of the own bank read with the table blocks (the own square, with the own
blocks of Lemma 14.13), a current of the other bank read at each source with the restricted cable of the source
crossing (the opposite square). -/
theorem stepNatural_strand (s : Bool) (ownL : E.OwnBankBlocks false) (ownR : E.OwnBankBlocks true) :
    TransportLabel.StepNatural E.dim E.letterTr E.letterBeta q (E.pass s) (E.strandBlocks s) E.letterPath
      {x | x ∈ E.oldLetters} := by
  have own : ∀ t : Bool, E.OwnBankBlocks t := fun t => by cases t; exact ownL; exact ownR
  intro y hy M _ i j hi hj n' b'' b a hn' hb'' hb ha
  by_cases hS : M ∈ strandBank (period := period) (phasePeriod := phasePeriod) (DL := DL) (DR := DR) s
  · have hN := E.shoreTr_mem s y M hS
    have hN' := strandBank_disjoint s _ hN
    have hM' := strandBank_disjoint s _ hS
    rw [E.letterTr_of_mem s y M hS] at hn' ⊢
    rw [E.letterBeta_of_mem s y M hS]
    simp only [strandBlocks, hN', hM', ite_false]
    have eN : ∀ (k : Fin q) (n₀ : Fin (E.dim (E.shoreTr s y M))), E.pass s (E.shoreTr s y M, false) k.val i n' n₀.val =
        q * star (E.strandCoord s (E.shoreTr s y M) n' i k.val) * E.strandCoord s (E.shoreTr s y M) n₀.val i k.val :=
      fun k n₀ => E.ownBlocks_strand s (own s) _ hN k.val i n' n₀.val k.isLt hi hn' n₀.isLt
    have eM : ∀ (k : Fin q) (a₀ : Fin (E.dim M)), E.pass s (M, false) j k.val a₀.val a =
        q * star (E.strandCoord s M a₀.val k.val j) * E.strandCoord s M a k.val j :=
      fun k a₀ => E.ownBlocks_strand s (own s) _ hS j k.val a₀.val a hj k.isLt a₀.isLt ha
    simp only [eN, eM]
    have rng := E.shore_range s y hy M hS
    exact TransportLabel.letterTransport_ownSquare (E.strandCoord s M) (E.strandCoord s (E.shoreTr s y M))
      (fun z x a' a => q * star (E.strandCoord s M a' x z) * E.strandCoord s M a x z)
      (fun z x a' a => q * star (E.strandCoord s (E.shoreTr s y M) a' x z) * E.strandCoord s (E.shoreTr s y M) a x z)
      (E.pass_colOrth s y hy) (fun k u i' b₀ b' hk hu hi' hb₀ hb' =>
        (E.magic s).rowOrthogonal y hy k u i' hk hu hi' b₀ b' hb₀ hb')
      (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) rng.1 rng.2 i j hi hj n' b'' b a hn' hb'' hb ha
  by_cases hO : M ∈ strandBank (period := period) (phasePeriod := phasePeriod) (DL := DL) (DR := DR) (!s)
  · have hN := E.shoreTr_mem (!s) y M hO
    rw [E.letterTr_of_mem (!s) y M hO] at hn' ⊢
    rw [E.letterBeta_of_mem (!s) y M hO]
    simp only [strandBlocks, hN, hO, ite_true]
    have rng := E.shore_range (!s) y hy M hO
    have cable := E.letter_oppositeCable (!s) y hy
    rw [Bool.not_not] at cable
    exact TransportLabel.letterTransport_oppositeSquare (E.pass (!s) y) (E.pass s y) _ _
      (E.strandCoord (!s) M) (E.strandCoord (!s) (E.shoreTr (!s) y M)) _ _
      (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) cable rng.1 rng.2 i j hi hj n' b'' b a hn' hb'' hb ha
  · have hL : M ∉ strandBank (period := period) (phasePeriod := phasePeriod) (DL := DL) (DR := DR) false := by
      cases s
      · exact hS
      · simpa using hO
    have hR : M ∉ strandBank (period := period) (phasePeriod := phasePeriod) (DL := DL) (DR := DR) true := by
      cases s
      · simpa using hO
      · exact hS
    rw [E.letterBeta_of_not_mem y M hL hR]
    simp

/-- **The blocks `strandBlocks` at the source one are the table blocks** (Lemma 14.13), given the
opposite blocks of the currents of both banks. -/
theorem strandBlocks_one_lt (s : Bool) (oppL : E.OppositeBankBlocks false) (oppR : E.OppositeBankBlocks true)
    (M : ℕ) (j i a' a : ℕ) (hj : j < q) (hi : i < q) (ha' : a' < E.dim M) (ha : a < E.dim M) :
    E.strandBlocks s 1 M j i a' a = E.pass s (M, false) j i a' a := by
  have opp : ∀ t : Bool, E.OppositeBankBlocks t := fun t => by cases t; exact oppL; exact oppR
  by_cases hO : M ∈ strandBank (period := period) (phasePeriod := phasePeriod) (DL := DL) (DR := DR) (!s)
  · simp only [strandBlocks, hO, ite_true]
    obtain ⟨N, rfl⟩ := hO
    have e := opp (!s) N j i a' a hj hi ha' ha
    rw [Bool.not_not] at e
    exact e.symm
  · simp only [strandBlocks, hO, ite_false]

/-- The coordinates of a letter vanish above its dimension. -/
theorem embed_eq_zero_of_le (x a : ℕ) (c : List (Fin q ⊕ Fin q)) (ha : E.dim x ≤ a) : E.embed x a c = 0 := by
  unfold embed sideEmbed listChart
  split_ifs with h
  · exact absurd h.1 (not_lt.mpr ha)
  · rfl

/-- The strand coordinate beyond the dimension is zero. -/
theorem strandCoord_eq_zero_of_le (s : Bool) (x a u v : ℕ) (ha : E.dim x ≤ a) : E.strandCoord s x a u v = 0 := by
  unfold strandCoord
  split_ifs with h
  · unfold tableBankCoord
    split_ifs
    · rw [h.choose_spec]
      exact E.embed_eq_zero_of_le x a _ ha
    · rfl
  · rfl

/-- The blocks of the strand passages of a letter vanish out of range. -/
theorem pass_eq_zero_of_not_lt (s : Bool) (x : ℕ) (hx : x ∈ E.oldLetters) (j i a' a : ℕ)
    (h : ¬ (j < q ∧ i < q ∧ a' < E.dim x ∧ a < E.dim x)) : E.pass s (x, false) j i a' a = 0 := by
  obtain ⟨k, rfl⟩ := (E.mem_oldLetters x).mp hx
  rw [E.pass_index s k false, E.dim_index k] at *
  apply E.K.complexEmbedding_injective
  rw [map_zero]
  change E.K.complexEmbedding ((E.letter k).pass s j i a' a) = 0
  rw [E.passRead k s j i a' a]
  have h' : ¬ (a' < (E.letter k).dim ∧ a < (E.letter k).dim ∧ j < q ∧ i < q) :=
    fun h' => h ⟨h'.2.2.1, h'.2.2.2, h'.1, h'.2.1⟩
  simp only [natBlock, h', dite_false]

omit [Nonempty (Fin q)] in
/-- The crossing entry outside the ranges is zero. -/
theorem crossingEntry_eq_zero {K' : Type} [Field K'] [StarRing K'] (H : Matrix (Fin q) (Fin q) K') (f c y x : ℕ)
    (h : q ≤ f ∨ q ≤ c ∨ q ≤ y ∨ q ≤ x) : crossingEntry H f c y x = 0 := by
  unfold crossingEntry natEntry
  rcases h with h | h | h | h <;> simp [not_lt.mpr h]

/-- The bank crossing beyond `q` on the left is zero. -/
theorem bankCross_eq_zero_left (t : Bool) (p l y u u' : ℕ) (hy : q ≤ y) : E.bankCross t p l y u u' = 0 := by
  cases t
  · exact crossingEntry_eq_zero _ _ _ _ _ (Or.inr (Or.inr (Or.inl hy)))
  · change star (crossingEntry _ _ _ _ _) = 0
    rw [crossingEntry_eq_zero _ _ _ _ _ (Or.inl hy), star_zero]

/-- The bank crossing beyond `q` on the right is zero. -/
theorem bankCross_eq_zero_right (t : Bool) (p l c v' v : ℕ) (hc : q ≤ c) : E.bankCross t p l c v' v = 0 :=
  E.bankCross_eq_zero_left t p l c v' v hc

/-- **The blocks `strandBlocks` at the source one are the table blocks** (for Lemma 14.13), given the
opposite blocks of the currents of both banks; out of range both sides vanish. -/
theorem strandBlocks_one (s : Bool) (oppL : E.OppositeBankBlocks false) (oppR : E.OppositeBankBlocks true)
    (M : ℕ) (hM : M ∈ E.oldLetters) (j i a' a : ℕ) :
    E.strandBlocks s 1 M j i a' a = E.pass s (M, false) j i a' a := by
  by_cases hr : j < q ∧ i < q ∧ a' < E.dim M ∧ a < E.dim M
  · exact E.strandBlocks_one_lt s oppL oppR M j i a' a hr.1 hr.2.1 hr.2.2.1 hr.2.2.2
  rw [E.pass_eq_zero_of_not_lt s M hM j i a' a hr]
  by_cases hO : M ∈ strandBank (period := period) (phasePeriod := phasePeriod) (DL := DL) (DR := DR) (!s)
  · simp only [strandBlocks, hO, ite_true, TransportLabel.currentOpposite, TransportLabel.currentCode]
    simp only [not_and_or, not_lt] at hr
    rcases hr with h | h | h | h
    · simp [E.bankCross_eq_zero_right _ _ _ j _ _ h]
    · simp [E.bankCross_eq_zero_left _ _ _ i _ _ h]
    · simp [E.strandCoord_eq_zero_of_le _ M a' _ _ h]
    · simp [E.strandCoord_eq_zero_of_le _ M a _ _ h]
  · simp only [strandBlocks, hO, ite_false]
    exact E.pass_eq_zero_of_not_lt s M hM j i a' a hr

/-- The table bank coordinate at values is the embedding at the channel numbering. -/
theorem tableBankCoord_fin (s : Bool) (M : TableBank DL DR s) (a : ℕ) (u v : Fin q) :
    E.tableBankCoord s M a u.val v.val = E.embed (E.bankN s M) a
      (List.ofFn (physicalChannelNumbering (bankShoreColour q s) (u, v))) := by
  simp only [tableBankCoord, u.isLt, v.isLt, and_self, dite_true]

/-- The own blocks of Lemma 14.13 written with the coordinates of the bank letter give `OwnBankBlocks`. -/
theorem ownBankBlocks_of (s : Bool)
    (own : ∀ (M : TableBank DL DR s) (z x a' a : ℕ) (hz : z < q) (hx : x < q),
      a' < E.dim (E.bankN s M) → a < E.dim (E.bankN s M) →
      E.pass s (E.bankN s M, false) z x a' a =
        (q : E.K.K) * star (E.embed (E.bankN s M) a'
            (List.ofFn (physicalChannelNumbering (bankShoreColour q s) (⟨x, hx⟩, ⟨z, hz⟩)))) *
          E.embed (E.bankN s M) a (List.ofFn (physicalChannelNumbering (bankShoreColour q s) (⟨x, hx⟩, ⟨z, hz⟩)))) :
    E.OwnBankBlocks s := by
  intro M z x a' a hz hx ha' ha
  rw [own M z x a' a hz hx ha' ha, ← E.tableBankCoord_fin s M a' ⟨x, hx⟩ ⟨z, hz⟩,
    ← E.tableBankCoord_fin s M a ⟨x, hx⟩ ⟨z, hz⟩]

/-- The opposite blocks of Lemma 14.13 for `Bank_L`, written with the coordinates of the bank letter, give
`OppositeBankBlocks false`. -/
theorem oppositeBankBlocks_false_of
    (opp : ∀ (M : TableBank DL DR false) (c y a' a : ℕ), c < q → y < q →
      a' < E.dim (E.bankN false M) → a < E.dim (E.bankN false M) →
      E.pass true (E.bankN false M, false) c y a' a =
        ∑ u : Fin q, ∑ v : Fin q,
          star (E.embed (E.bankN false M) a' (List.ofFn (physicalChannelNumbering (bankShoreColour q false) (u, v)))) *
            ∑ l : Fin q, ∑ u' : Fin q, ∑ v' : Fin q,
              unitCrossing D E.ι 1 u.val l.val y u'.val *
                E.embed (E.bankN false M) a (List.ofFn (physicalChannelNumbering (bankShoreColour q false) (u', v'))) *
                unitCrossing D E.ι 1 v'.val l.val c v.val) :
    E.OppositeBankBlocks false := by
  intro M c y a' a hc hy ha' ha
  refine (opp M c y a' a hc hy ha' ha).trans ?_
  rw [TransportLabel.currentOpposite, TransportLabel.currentCode, E.strandCoord_bankLetter]
  simp only [E.tableBankCoord_fin]
  rfl

/-- The opposite blocks of Lemma 14.13 for `Bank_R` (the inverse crossing), written with the coordinates of the
bank letter, give `OppositeBankBlocks true`. -/
theorem oppositeBankBlocks_true_of
    (opp : ∀ (M : TableBank DL DR true) (c y a' a : ℕ), c < q → y < q →
      a' < E.dim (E.bankN true M) → a < E.dim (E.bankN true M) →
      E.pass false (E.bankN true M, false) c y a' a =
        ∑ u : Fin q, ∑ v : Fin q,
          star (E.embed (E.bankN true M) a' (List.ofFn (physicalChannelNumbering (bankShoreColour q true) (u, v)))) *
            ∑ l : Fin q, ∑ u' : Fin q, ∑ v' : Fin q,
              star (unitCrossing D E.ι 1 y u'.val u.val l.val) *
                E.embed (E.bankN true M) a (List.ofFn (physicalChannelNumbering (bankShoreColour q true) (u', v'))) *
                star (unitCrossing D E.ι 1 c v.val v'.val l.val)) :
    E.OppositeBankBlocks true := by
  intro M c y a' a hc hy ha' ha
  refine (opp M c y a' a hc hy ha' ha).trans ?_
  rw [TransportLabel.currentOpposite, TransportLabel.currentCode, E.strandCoord_bankLetter]
  simp only [E.tableBankCoord_fin]
  rfl

/-- **The strand laws of the letter transports of the table** (for Lemma 14.13): the letter transports are natural
for both strands, the blocks of the currents at the source one are the table blocks, and the transport keeps the
old letters and each bank; from the own and opposite blocks of the bank letters (Lemma 14.13). -/
theorem strandLaws (ownL : E.OwnBankBlocks false) (ownR : E.OwnBankBlocks true)
    (oppL : E.OppositeBankBlocks false) (oppR : E.OppositeBankBlocks true) :
    (∀ s, TransportLabel.StepNatural E.dim E.letterTr E.letterBeta q (E.pass s) (E.strandBlocks s) E.letterPath
      {x | x ∈ E.oldLetters}) ∧
    (∀ s, ∀ M ∈ E.oldLetters, ∀ j i a' a, E.strandBlocks s 1 M j i a' a = E.pass s (M, false) j i a' a) ∧
    (∀ y M, M ∈ E.oldLetters → E.letterTr y M ∈ E.oldLetters) ∧
    (∀ s y M, M ∈ strandBank (period := period) (phasePeriod := phasePeriod) (DL := DL) (DR := DR) s →
      E.letterTr y M ∈ strandBank (period := period) (phasePeriod := phasePeriod) (DL := DL) (DR := DR) s) :=
  ⟨fun s => E.stepNatural_strand s ownL ownR, fun s M hM j i a' a => E.strandBlocks_one s oppL oppR M hM j i a' a,
    fun y M hM => E.letterTr_oldLetters y M hM, fun s y M hM => E.letterTr_mem s y M hM⟩

end EvenTableLetters

end SymPlGH.Record.Direct
