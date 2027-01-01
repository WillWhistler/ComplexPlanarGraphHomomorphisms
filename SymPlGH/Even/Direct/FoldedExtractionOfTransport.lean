module

public import SymPlGH.Even.Direct.FoldedExtractionOfVacua
public import SymPlGH.Even.Direct.Even.EvenTableTransport
public import SymPlGH.Even.Direct.TransportFields
public import SymPlGH.Even.Direct.Table.TableTransportVacuumWord
public import SymPlGH.Even.Direct.Table.TableStrandLawsClosed
public import SymPlGH.Even.Direct.Table.TableTransfer

/-!
# The transports of the folded extraction of an even replay table

See Section 14. On the replay
table of an even datum whose transport label is the transport of the table (`EvenTableLetters.tableTransport`), the
transport label read as a state is the bent fold of the letter transports of the bank currents
(`EvenTableInputs.replayTable_transportState`, the hypothesis of `TransportFields`). The current transported through a
word is `trW E.letterTr`; the transport fields of the folded extraction follow from the letter laws of the table:

* `fold_transportedOld`, `fold_transportedCons`, `fold_transportFoldLaw` (Section 14);
* `fold_transportNatural_strand`: the transport is natural for the passages of both strands (Section 14, from
  `EvenTableLetters.strandLaws_closed`);
* `fold_transportNatural_code`: the transport is natural for the passage of every code other than the class code
  (Section 14), from the code squares of the letter transports read in `ℂ` (`EvenTableLetters.TransportCodeSquares`),
  through the injective complex embedding of the table field (`MagicBlocks.map`,
  `TransportLabel.map_transportLabelEntry`, `IsNaturalState.of_map`);
* `fold_transportVacuum`, `fold_transportMem` (Section 14), with the scale `EvenTableLetters.transportScaleOf`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.TwoSorted
open scoped BigOperators

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}

section Embed

variable {K L' : Type} [Field K] [StarRing K] [Field L'] [StarRing L'] (φ : K →+* L')
  (star_map : ∀ z, φ (star z) = star (φ z))

include star_map in
/-- **The magic laws of a passage hold for its image under a star-compatible embedding** (Theorem 14.1: the
laws of the table are polynomial identities in its entries and their conjugates). -/
theorem MagicBlocks.map {dim : ℕ → ℕ} {letters : List ℕ} {n : ℕ} {h : Blocks K} (M : MagicBlocks dim letters n h) :
    MagicBlocks dim letters n (mapBlocks φ h) where
  idempotent x hx j i hj hi a b ha hb := by
    simpa only [mapBlocks, map_sum, map_mul] using congrArg φ (M.idempotent x hx j i hj hi a b ha hb)
  selfAdjoint x hx j i a b := by
    simpa only [mapBlocks, star_map] using congrArg φ (M.selfAdjoint x hx j i a b)
  orthogonal x hx j k i hj hk hi ne a b ha hb := by
    simpa only [mapBlocks, map_sum, map_mul, map_zero] using congrArg φ (M.orthogonal x hx j k i hj hk hi ne a b ha hb)
  rowOrthogonal x hx j i k hj hi hk a b ha hb := by
    have e := congrArg φ (M.rowOrthogonal x hx j i k hj hi hk a b ha hb)
    simp only [map_sum, map_mul] at e
    simp only [mapBlocks]
    rw [e]
    split_ifs <;> simp
  column x hx i hi a b ha hb := by
    have e := congrArg φ (M.column x hx i hi a b ha hb)
    simp only [map_sum] at e
    simp only [mapBlocks]
    rw [e]
    split_ifs <;> simp
  row x hx j hj a b ha hb := by
    have e := congrArg φ (M.row x hx j hj a b ha hb)
    simp only [map_sum] at e
    simp only [mapBlocks]
    rw [e]
    split_ifs <;> simp

namespace TransportLabel

variable (dim : ℕ → ℕ) (tr : Letter → ℕ → ℕ) (β : Letter → ℕ → ℕ → ℕ → ℕ → ℕ → K)

omit [StarRing K] [StarRing L'] in
/-- An embedding commutes with the transport through a word. -/
theorem map_transportFold (X : Word) : ∀ (M : ℕ) (o i : List ℕ),
    φ (transportFold dim tr β X M o i) =
      transportFold dim tr (fun y M n j b a => φ (β y M n j b a)) X M o i := by
  induction X with
  | nil =>
      intro M o i
      match o, i with
      | [n], [a] =>
          simp only [transportFold]
          split_ifs <;> simp
      | [], _ => simp [transportFold]
      | [_], [] => simp [transportFold]
      | [_], _ :: _ :: _ => simp [transportFold]
      | _ :: _ :: _, _ => simp [transportFold]
  | cons y X ih =>
      intro M o i
      match o, i with
      | n :: b' :: o, b :: i => simp only [transportFold, map_sum, map_mul, ih]
      | [], _ => simp [transportFold]
      | [_], _ => simp [transportFold]
      | _ :: _ :: _, [] => simp [transportFold]

include star_map in
/-- **A star-compatible embedding commutes with the transport label** read as a state (for Lemma 14.13). -/
theorem map_transportLabelEntry (W : Word) (idx : List ℕ) :
    φ (transportLabelEntry dim tr β W idx) =
      transportLabelEntry dim tr (fun y M n j b a => φ (β y M n j b a)) W idx := by
  unfold transportLabelEntry
  dsimp only
  split_ifs
  · simp only [bendState, star_map, map_transportFold]
  · exact map_zero φ

end TransportLabel

end Embed

namespace EvenTableLetters

variable (E : EvenTableLetters D DL DR C)

/-- The flagged vacuum read at the letter of a bank current is the vacuum of that current. -/
theorem strandVac_bankN (s : Bool) (M : TableBank DL DR s) (l : List ℕ) :
    E.strandVac s (E.bankN s M) l = E.strandVacuum s M l := by
  have h : ∃ M', bankLetter (period := period) (phasePeriod := phasePeriod) DL DR s M' = E.bankN s M := ⟨M, rfl⟩
  rw [strandVac, dite_eq_left h, bankLetter_injective s h.choose_spec]

/-- **The scale of the transport of a current through a word** (for Lemma 14.13): `σ_M σ_N⁻¹` on the bank of the current
`M`, `N` the transported current and `σ` the unit relating the flagged vacuum of a current to the row sums of its
coordinates; one off the banks. -/
def transportScaleOf (X : Word) (M : ℕ) : E.K.Kˣ :=
  match E.bankAt M with
  | some ⟨s, _⟩ => E.strandScale s M * (E.strandScale s (trW E.letterTr X M))⁻¹
  | none => 1

/-- The transport scale of a bank letter is the ratio of the strand scales. -/
theorem transportScaleOf_bankN (X : Word) (s : Bool) (M : TableBank DL DR s) :
    E.transportScaleOf X (E.bankN s M) =
      E.strandScale s (E.bankN s M) * (E.strandScale s (trW E.letterTr X (E.bankN s M)))⁻¹ := by
  rw [transportScaleOf, E.bankAt_bankN]

/-- The current transported through a word stays in the bank of the shore `s`. -/
theorem trW_strandBank (s : Bool) (X : Word) (M : ℕ)
    (hM : M ∈ strandBank (period := period) (phasePeriod := phasePeriod) (DL := DL) (DR := DR) s) :
    trW E.letterTr X M ∈ strandBank (period := period) (phasePeriod := phasePeriod) (DL := DL) (DR := DR) s :=
  TransportLabel.trW_mem E.letterTr _ (fun y M hM => E.letterTr_mem s y M hM) X M hM

/-- **The code squares of the letter transports** (Lemma 14.34 for a transport, with the frame cables of the two
currents; Section 14), read in `ℂ`, where the passages of the codes through the strands are given: for every code
other than the class code `D_R` (numbered `2`), complex blocks `hcC c p M` of the passage of the code through a
current read at the source `p`, equal at the source one to the blocks of the table, with which the letter transports
of the table are natural for the passage of the code. -/
def TransportCodeSquares : Prop :=
  ∃ hcC : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℂ,
    (∀ c ≤ 2, c ≠ 2 → TransportLabel.StepNatural E.dim E.letterTr
      (fun y M n j b a => E.K.complexEmbedding (E.letterBeta y M n j b a)) (E.codeSize c)
      (mapBlocks E.K.complexEmbedding (E.codePass c)) (hcC c) E.letterPath {x | x ∈ E.oldLetters}) ∧
    ∀ c ≤ 2, c ≠ 2 → ∀ M ∈ E.oldLetters, ∀ j i a' a,
      hcC c 1 M j i a' a = E.K.complexEmbedding (E.codePass c (M, false) j i a' a)

end EvenTableLetters

namespace EvenTableInputs

variable {E : EvenTableLetters D DL DR C} {St : Bool → Type} {Cat : Type} [∀ s, Fintype (St s)] [Fintype Cat]
  (I : EvenTableInputs E St Cat) (FD : I.FieldDecoderSquares) (typing : RouteTyping)

/-- **The transport label of the replay table read as a state** (for Lemma 14.13): when the
transport entry of the inputs is
the transport of the table, the transport label on every word is the bent fold of the letter transports. -/
theorem replayTable_transportState (hI : I.transportEntry = E.tableTransport) (W : Word) (y : List ℕ) :
    (I.replayTable FD typing).old.coupon (I.replayTable FD typing).transportLabel [] W y [] =
      TransportLabel.transportLabelEntry (I.replayTable FD typing).old.dim E.letterTr E.letterBeta W y := by
  change I.tableCoupon tableTransportLabel [] W y [] = TransportLabel.transportLabelEntry E.dim E.letterTr E.letterBeta W y
  rw [I.tableCoupon_transport, hI, E.tableTransport_state]

/-- The vacuum coupon of a bank current, read on the dual of its letter, is the flagged vacuum of the table at
that letter. -/
theorem tableCoupon_vacuum_strandVac (s : Bool) (M : TableBank DL DR s) (N : ℕ) (hN : E.bankN s M = N)
    (l : List ℕ) :
    I.tableCoupon (labelNumber (.vacuum s M : TableLabel (TableBank DL DR) St Cat)) [] [(N, true)] l [] =
      E.strandVac s N l := by
  subst hN
  rw [I.tableCoupon_vacuum_entry, E.strandVac_bankN]
  cases s <;> rfl

/-- **The field `transportedOld`** (for Lemma 14.13): the transported current of an old letter is an old letter. -/
theorem fold_transportedOld : ∀ X M, M ∈ (I.replayTable FD typing).oldLetters →
    trW E.letterTr X M ∈ (I.replayTable FD typing).oldLetters := fun X M hM =>
  TransportLabel.trW_mem E.letterTr {x | x ∈ E.oldLetters} (fun y M hM => E.letterTr_oldLetters y M hM) X M hM

omit [∀ s, Fintype (St s)] [Fintype Cat] in
/-- **The field `transportedCons`** (for Lemma 14.13): the current passes the rest of the word first. -/
theorem fold_transportedCons : ∀ y X M, trW E.letterTr (y :: X) M = trW E.letterTr [y] (trW E.letterTr X M) :=
  fun y X M => TransportLabel.transportedCons_of_letters E.letterTr y X M

/-- **The field `transportFoldLaw`** (for Lemma 14.13): the transport through a word is the fold of the letter
transports. -/
theorem fold_transportFoldLaw (hI : I.transportEntry = E.tableTransport) :
    ∀ (y : Letter) (X : Word) (M : ℕ) (b : ℕ) (x : List ℕ) (a n b' : ℕ) (x' : List ℕ),
      x.length = X.length → x'.length = X.length →
      (I.replayTable FD typing).old.coupon (I.replayTable FD typing).transportLabel []
          (transportWord (y :: X) M (trW E.letterTr (y :: X) M)) ((b :: x) ++ [a] ++ (b' :: x').reverse ++ [n]) [] =
        ∑ m : Fin ((I.replayTable FD typing).old.dim (trW E.letterTr X M)),
          (I.replayTable FD typing).old.coupon (I.replayTable FD typing).transportLabel []
              (transportWord X M (trW E.letterTr X M)) (x ++ [a] ++ x'.reverse ++ [m.val]) [] *
            (I.replayTable FD typing).old.coupon (I.replayTable FD typing).transportLabel []
              (transportWord [y] (trW E.letterTr X M) (trW E.letterTr (y :: X) M)) ([b] ++ [m.val] ++ [b'] ++ [n]) [] :=
  fun y X M b x a n b' x' hx hx' =>
    TransportLabel.transportFoldLaw_of_letters (I.replayTable FD typing) E.letterTr E.letterBeta
      (I.replayTable_transportState FD typing hI) y X M b x a n b' x' hx hx'

/-- **The strand part of the field `transportNatural`** (for Lemma 14.13): through every word of old
letters based at the
source one, the transport label read on the type of the transport is natural for the passages of both strands. -/
theorem fold_transportNatural_strand (hI : I.transportEntry = E.tableTransport) :
    ∀ X M, (∀ a ∈ X, a.1 ∈ (I.replayTable FD typing).oldLetters) → M ∈ (I.replayTable FD typing).oldLetters →
      PathChain (I.replayTable FD typing).letterPath 1 X →
      ∀ s, IsNaturalState (I.replayTable FD typing).old.dim (I.replayTable FD typing).q
        ((I.replayTable FD typing).pass s) (transportWord X M (trW E.letterTr X M))
        (fun y => (I.replayTable FD typing).old.coupon (I.replayTable FD typing).transportLabel []
          (transportWord X M (trW E.letterTr X M)) y []) := by
  intro X M hX hM based s
  simp only [I.replayTable_transportState FD typing hI]
  obtain ⟨stepS, oneS, closed, -⟩ := E.strandLaws_closed
  exact TransportLabel.isNaturalState_transportLabelEntry E.dim E.letterTr E.letterBeta q (E.pass s) (E.strandBlocks s)
    E.letterPath E.oldLetters (E.magic s) (E.mate s) (stepS s) closed (oneS s) X M hX hM based

/-- **The code part of the field `transportNatural`** (for Lemma 14.13): through every word of old letters based
at the source one, the transport label read on the type of the transport is natural for the passage of every code
other than the class code, given the code squares of the letter transports. -/
theorem fold_transportNatural_code (hI : I.transportEntry = E.tableTransport) (codes : E.TransportCodeSquares) :
    ∀ X M, (∀ a ∈ X, a.1 ∈ (I.replayTable FD typing).oldLetters) → M ∈ (I.replayTable FD typing).oldLetters →
      PathChain (I.replayTable FD typing).letterPath 1 X →
      ∀ c ≤ (I.replayTable FD typing).codes, c ≠ 2 →
        IsNaturalState (I.replayTable FD typing).old.dim ((I.replayTable FD typing).codeSize c)
          ((I.replayTable FD typing).codePass c) (transportWord X M (trW E.letterTr X M))
          (fun y => (I.replayTable FD typing).old.coupon (I.replayTable FD typing).transportLabel []
            (transportWord X M (trW E.letterTr X M)) y []) := by
  intro X M hX hM based c hc hc2
  simp only [I.replayTable_transportState FD typing hI]
  obtain ⟨hcC, stepC, oneC⟩ := codes
  obtain ⟨-, -, closed, -⟩ := E.strandLaws_closed
  refine IsNaturalState.of_map E.K.complexEmbedding_injective ?_
  simp only [TransportLabel.map_transportLabelEntry E.K.complexEmbedding E.star_emb]
  exact TransportLabel.isNaturalState_transportLabelEntry E.dim E.letterTr _ (E.codeSize c)
    (mapBlocks E.K.complexEmbedding (E.codePass c)) (hcC c) E.letterPath E.oldLetters
    ((E.codeMagic c).map E.K.complexEmbedding E.star_emb)
    (fun x hx j i a b => congrArg E.K.complexEmbedding (E.codeMate c x hx j i a b)) (stepC c hc hc2) closed
    (oneC c hc hc2) X M hX hM based

/-- **The field `transportVacuum`** (for Lemma 14.13): through every word of old letters, the
transport carries the vacuum
of a current of a bank to the scale `σ_M σ_N⁻¹` times the vacuum of the transported current. -/
theorem fold_transportVacuum (hI : I.transportEntry = E.tableTransport) :
    ∀ s, ∀ ω ∈ (I.replayTable FD typing).vacua s, ∀ X : Word, (∀ a ∈ X, a.1 ∈ (I.replayTable FD typing).oldLetters) →
      PathChain (I.replayTable FD typing).letterPath 1 X → ∀ x x' : List ℕ,
      Valid (I.replayTable FD typing).old.dim X x → Valid (I.replayTable FD typing).old.dim X x' →
      ∀ n, n < (I.replayTable FD typing).old.dim (trW E.letterTr X (I.foldVacLetter ω)) →
        ∑ a : Fin ((I.replayTable FD typing).old.dim (I.foldVacLetter ω)),
            (I.replayTable FD typing).old.coupon (I.replayTable FD typing).transportLabel []
              (transportWord X (I.foldVacLetter ω) (trW E.letterTr X (I.foldVacLetter ω)))
              (x ++ [a.val] ++ x'.reverse ++ [n]) [] *
            (I.replayTable FD typing).old.coupon ω [] [(I.foldVacLetter ω, true)] [a.val] [] =
          (E.transportScaleOf X (I.foldVacLetter ω) : E.K.K) * (if x' = x then 1 else 0) *
            (I.replayTable FD typing).old.coupon (I.foldVacuumOf (trW E.letterTr X (I.foldVacLetter ω))) []
              [(trW E.letterTr X (I.foldVacLetter ω), true)] [n] [] := by
  intro s ω hω X hX _ x x' vx vx' n hn
  obtain ⟨M, rfl⟩ := mem_vacua (I.replayTable_fit FD typing) s ω hω
  rw [I.foldVacLetter_vacuum] at hn ⊢
  obtain ⟨M₁, hM₁⟩ := E.trW_strandBank s X (E.bankN s M) ⟨M, rfl⟩
  change E.bankN s M₁ = trW E.letterTr X (E.bankN s M) at hM₁
  have hv : I.foldVacuumOf (trW E.letterTr X (E.bankN s M)) =
      labelNumber (.vacuum s M₁ : TableLabel (TableBank DL DR) St Cat) := by
    rw [← hM₁, I.foldVacuumOf_bankN]
  rw [hv, E.transportScaleOf_bankN]
  simp only [I.replayTable_transportState FD typing hI]
  change ∑ a : Fin (E.dim (E.bankN s M)),
      TransportLabel.transportLabelEntry E.dim E.letterTr E.letterBeta
          (transportWord X (E.bankN s M) (trW E.letterTr X (E.bankN s M))) (x ++ [a.val] ++ x'.reverse ++ [n]) *
        I.tableCoupon (labelNumber (.vacuum s M : TableLabel (TableBank DL DR) St Cat)) [] [(E.bankN s M, true)]
          [a.val] [] =
    ((E.strandScale s (E.bankN s M) * (E.strandScale s (trW E.letterTr X (E.bankN s M)))⁻¹ : E.K.Kˣ) : E.K.K) *
        (if x' = x then 1 else 0) *
      I.tableCoupon (labelNumber (.vacuum s M₁ : TableLabel (TableBank DL DR) St Cat)) []
        [(trW E.letterTr X (E.bankN s M), true)] [n] []
  rw [I.tableCoupon_vacuum_strandVac s M₁ _ hM₁]
  simp only [I.tableCoupon_vacuum_strandVac s M _ rfl]
  rw [Units.val_mul]
  exact E.transportVacuum_strand s X hX (E.bankN s M) ⟨M, rfl⟩ x x' vx vx' n hn

/-- **The field `transportMem`** (for Lemma 14.13): the transported current of a vacuum of a bank is a current of that
bank, with its vacuum. -/
theorem fold_transportMem : ∀ s, ∀ ω ∈ (I.replayTable FD typing).vacua s, ∀ X : Word,
    (∀ a ∈ X, a.1 ∈ (I.replayTable FD typing).oldLetters) → PathChain (I.replayTable FD typing).letterPath 1 X →
      I.foldVacuumOf (trW E.letterTr X (I.foldVacLetter ω)) ∈ (I.replayTable FD typing).vacua s ∧
        I.foldVacLetter (I.foldVacuumOf (trW E.letterTr X (I.foldVacLetter ω))) = trW E.letterTr X (I.foldVacLetter ω) := by
  intro s ω hω X _ _
  obtain ⟨M, rfl⟩ := mem_vacua (I.replayTable_fit FD typing) s ω hω
  rw [I.foldVacLetter_vacuum]
  obtain ⟨M₁, hM₁⟩ := E.trW_strandBank s X (E.bankN s M) ⟨M, rfl⟩
  change E.bankN s M₁ = trW E.letterTr X (E.bankN s M) at hM₁
  rw [← hM₁, I.foldVacuumOf_bankN, I.foldVacLetter_vacuum]
  exact ⟨I.vacuum_mem_vacua FD typing s M₁, rfl⟩

end EvenTableInputs

end SymPlGH.Record.Direct
