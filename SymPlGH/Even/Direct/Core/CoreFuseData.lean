module

public import SymPlGH.Even.Direct.Core.CoreEventOps
public import SymPlGH.Even.Direct.Core.CoreWordTables
public import SymPlGH.Even.Direct.White.WhitePetalFuseWrite
public import SymPlGH.Statement.ScalarLedgerPrograms

/-!
# The finite data of the fusion

Lemmas 14.13, 14.20, 14.23 and 14.37: the fusion of a
disk of old nodes reads the folded extraction of the table through finitely many values: the vacua of the two shores and
the letters of their currents, the vacuum of a current, the one-letter transports of the bank currents through the old
letters, the product letters and adjoint products of two currents, the current cup of every vacuum, through which the
gather unglues it, and the decoder of every vacuum, which a fold grafts (`FuseTables`, with `FuseTables.Correct`: the
values are those of the extraction, the bank
currents contain the currents of the vacua and are closed under the one-letter transports, and the transport through
the empty word is the identity). The transport of a current through an old word is then the running current of the
one-letter transports (`FuseTables.Correct.trW_eq`), and on the indices of the bank currents it is the map of the word
of the letter tables (`FuseTables.wrap`, `FuseTables.Correct.wordMap_idx`), read off the tables of the nodes of a word
program in one pass.

The scales of the fusion are units of the table field; a ledger records them (`ScaleLedgers`): a ledger of the strand
scale of every bank current at its shore, of every adjoint product of two currents, of `q`, and of the scale
`d_Q^(1/2)` of the decoder of every vacuum, with `ScaleLedgers.Correct`: the transport scale of a current of a vacuum
through an old word based at the source one is the quotient of the strand scales of the current before and after the
word, and the adjoint product scales, `q` and the scales of the vacuum decoders are the values of their ledgers.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct.CoreProg

open SymPlGH SymPlGH.NativeOwner SymPlGH.UnitEquation SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record SymPlGH.Record.Direct

/-! ## The tables -/

/-- **The finite tables of the fusion**: the vacua of the shores `true` and `false` in order, the letter of the current
of every vacuum, the vacuum of every bank current, the bank currents, the old letters, the one-letter transports of the
bank currents through the old letters in both orientations, the product letters and the adjoint products of two
currents, the transport label, the current cup of every vacuum and the decoder of every vacuum. -/
structure FuseTables where
  vacT : List ℕ
  vacF : List ℕ
  vacLetter : List (ℕ × ℕ)
  vacuumOf : List (ℕ × ℕ)
  currents : List ℕ
  oldLetters : List ℕ
  transport1 : List ((Letter × ℕ) × ℕ)
  productLetter : List ((ℕ × ℕ) × ℕ)
  productAdjoint : List ((ℕ × ℕ) × ℕ)
  transportLabel : ℕ
  currentCup : List (ℕ × ℕ)
  vacDecoder : List (ℕ × ℕ)

namespace FuseTables

variable (tab : FuseTables)

/-- The letter of the current of a vacuum. -/
def letterOf (ω : ℕ) : ℕ := (tab.vacLetter.lookup ω).getD 0

/-- The vacuum of a current. -/
def vacOf (M : ℕ) : ℕ := (tab.vacuumOf.lookup M).getD 0

/-- The current after one letter. -/
def tr1 (y : Letter) (M : ℕ) : ℕ := (tab.transport1.lookup (y, M)).getD M

/-- The product letter of two currents. -/
def prodL (L R : ℕ) : ℕ := (tab.productLetter.lookup (L, R)).getD 0

/-- The adjoint product of two currents. -/
def prodA (L R : ℕ) : ℕ := (tab.productAdjoint.lookup (L, R)).getD 0

/-- The current cup of a vacuum. -/
def cupOf (ω : ℕ) : ℕ := (tab.currentCup.lookup ω).getD 0

/-- The decoder of a vacuum. -/
def decOf (ω : ℕ) : ℕ := (tab.vacDecoder.lookup ω).getD 0

/-- The letters of the currents of the vacua of both shores. -/
def vacLetters : List ℕ := (tab.vacT ++ tab.vacF).map tab.letterOf

/-- The vacua of a shore. -/
def vacua (s : Bool) : List ℕ := if s then tab.vacT else tab.vacF

end FuseTables

variable {K : Type} [Field K] [StarRing K]

/-- **The tables are those of the folded extraction**: on the vacua, the bank currents and the old letters they give
the values of the extraction; the bank currents contain the currents of the vacua and are closed under the one-letter
transports through the old letters; the transport through the empty word is the identity. -/
structure FuseTables.Correct (T : ReplayTable K) (X : T.FoldedExtraction) (tab : FuseTables) : Prop where
  vacT : tab.vacT = T.vacua true
  vacF : tab.vacF = T.vacua false
  vacLetter : ∀ s, ∀ ω ∈ T.vacua s, tab.vacLetter.lookup ω = some (X.vacLetter ω)
  currentsVac : ∀ s, ∀ ω ∈ T.vacua s, X.vacLetter ω ∈ tab.currents
  vacuumOf : ∀ M ∈ tab.currents, tab.vacuumOf.lookup M = some (X.vacuumOf M)
  oldLetters : tab.oldLetters = T.oldLetters
  transport1 : ∀ y : Letter, y.1 ∈ T.oldLetters → ∀ M ∈ tab.currents,
    tab.transport1.lookup (y, M) = some (X.transported [y] M)
  transportClosed : ∀ y : Letter, y.1 ∈ T.oldLetters → ∀ M ∈ tab.currents, X.transported [y] M ∈ tab.currents
  transportNil : ∀ M ∈ tab.currents, X.transported [] M = M
  productLetter : ∀ L ∈ tab.currents, ∀ R ∈ tab.currents,
    tab.productLetter.lookup (L, R) = some (X.productLetter L R)
  productAdjoint : ∀ L ∈ tab.currents, ∀ R ∈ tab.currents,
    tab.productAdjoint.lookup (L, R) = some (X.productAdjoint L R)
  transportLabel : tab.transportLabel = T.transportLabel
  currentCup : ∀ s, ∀ ω ∈ T.vacua s, tab.currentCup.lookup ω = some (X.currentCup ω)
  vacDecoder : ∀ s, ∀ ω ∈ T.vacua s, tab.vacDecoder.lookup ω = some (X.vacDecoder ω)

namespace FuseTables.Correct

variable {T : ReplayTable K} {X : T.FoldedExtraction} {tab : FuseTables} (h : tab.Correct T X)
include h

/-- The table letter of a vacuum is its vacuum letter. -/
theorem letterOf_eq {s : Bool} {ω : ℕ} (hω : ω ∈ T.vacua s) : tab.letterOf ω = X.vacLetter ω := by
  simp [FuseTables.letterOf, h.vacLetter s ω hω]

/-- The table cup of a vacuum is its current cup. -/
theorem cupOf_eq {s : Bool} {ω : ℕ} (hω : ω ∈ T.vacua s) : tab.cupOf ω = X.currentCup ω := by
  simp [FuseTables.cupOf, h.currentCup s ω hω]

/-- The table decoder of a vacuum is its vacuum decoder. -/
theorem decOf_eq {s : Bool} {ω : ℕ} (hω : ω ∈ T.vacua s) : tab.decOf ω = X.vacDecoder ω := by
  simp [FuseTables.decOf, h.vacDecoder s ω hω]

/-- The table vacuum of a current is its vacuum. -/
theorem vacOf_eq {M : ℕ} (hM : M ∈ tab.currents) : tab.vacOf M = X.vacuumOf M := by
  simp [FuseTables.vacOf, h.vacuumOf M hM]

/-- The table transport of an old letter is its transported current. -/
theorem tr1_eq {y : Letter} (hy : y.1 ∈ T.oldLetters) {M : ℕ} (hM : M ∈ tab.currents) :
    tab.tr1 y M = X.transported [y] M := by
  simp [FuseTables.tr1, h.transport1 y hy M hM]

/-- The table product letter of two currents is their product letter. -/
theorem prodL_eq {L R : ℕ} (hL : L ∈ tab.currents) (hR : R ∈ tab.currents) :
    tab.prodL L R = X.productLetter L R := by
  simp [FuseTables.prodL, h.productLetter L hL R hR]

/-- The table product adjoint of two currents is their product adjoint. -/
theorem prodA_eq {L R : ℕ} (hL : L ∈ tab.currents) (hR : R ∈ tab.currents) :
    tab.prodA L R = X.productAdjoint L R := by
  simp [FuseTables.prodA, h.productAdjoint L hL R hR]

/-- **The current after an old word is the running current of the one-letter transports**, and a bank current. -/
theorem trW_eq : ∀ (Y : Word), (∀ a ∈ Y, a.1 ∈ T.oldLetters) → ∀ M ∈ tab.currents,
    Direct.trW tab.tr1 Y M = X.transported Y M ∧ X.transported Y M ∈ tab.currents
  | [], _, M, hM => ⟨by rw [h.transportNil M hM]; rfl, by rw [h.transportNil M hM]; exact hM⟩
  | y :: Y, hY, M, hM => by
      have hy : y.1 ∈ T.oldLetters := hY y List.mem_cons_self
      obtain ⟨e, mem⟩ := trW_eq Y (fun a ha => hY a (List.mem_cons_of_mem y ha)) M hM
      have ht : Direct.trW tab.tr1 (y :: Y) M = tab.tr1 y (Direct.trW tab.tr1 Y M) := rfl
      rw [ht, e, h.tr1_eq hy mem, ← X.transportedCons]
      exact ⟨rfl, by rw [X.transportedCons]; exact h.transportClosed y hy _ mem⟩

/-- The vacuum letters of the table are those of the extraction. -/
theorem vacLetters_eq : tab.vacLetters = X.vacLetters := by
  unfold FuseTables.vacLetters ReplayTable.FoldedExtraction.vacLetters
  rw [h.vacT, h.vacF]
  apply List.map_congr_left
  intro ω hω
  rcases List.mem_append.mp hω with hω | hω
  · exact h.letterOf_eq hω
  · exact h.letterOf_eq hω

end FuseTables.Correct

/-! ## The transports on the indices of the currents -/

namespace FuseTables

variable (tab : FuseTables)

/-- The table of a letter on the indices of the bank currents. -/
def letterTab (y : Letter) : Tab := tab.currents.map fun M => tab.currents.idxOf (tab.tr1 y M)

/-- **The letter tables of the transports**: every old letter in both orientations. -/
def wrap : WrapData :=
  ⟨tab.currents.length, tab.oldLetters.flatMap fun a => [((a, false), tab.letterTab (a, false)),
    ((a, true), tab.letterTab (a, true))]⟩

end FuseTables

/-- The table of a letter in a list of tables of the letters of a list in both orientations. -/
theorem lookup_pairTabs (f : Letter → Tab) (y : Letter) : ∀ l : List ℕ, y.1 ∈ l →
    (l.flatMap fun a => [((a, false), f (a, false)), ((a, true), f (a, true))]).lookup y = some (f y)
  | [], hy => absurd hy List.not_mem_nil
  | b :: bs, hy => by
      obtain ⟨a, o⟩ := y
      by_cases hab : a = b
      · subst hab
        cases o
        · simp [List.lookup_cons]
        · have hne : ((a, true) == (a, false)) = false := beq_false_of_ne (by simp)
          simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.lookup_cons, hne,
            beq_self_eq_true]
      · have h1 : ((a, o) == (b, false)) = false := by simp [hab]
        have h2 : ((a, o) == (b, true)) = false := by simp [hab]
        simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.lookup_cons, h1, h2]
        exact lookup_pairTabs f (a, o) bs (by simpa [hab] using hy)

namespace FuseTables.Correct

variable {T : ReplayTable K} {X : T.FoldedExtraction} {tab : FuseTables} (h : tab.Correct T X)
include h

/-- The table of an old letter maps the index of a bank current to the index of the current after the letter. -/
theorem wrapFun_idx {y : Letter} (hy : y.1 ∈ T.oldLetters) {M : ℕ} (hM : M ∈ tab.currents) :
    tab.wrap.wrapFun y (tab.currents.idxOf M) = tab.currents.idxOf (X.transported [y] M) := by
  have hy' : y.1 ∈ tab.oldLetters := by rw [h.oldLetters]; exact hy
  have hlt : tab.currents.idxOf M < tab.currents.length := List.idxOf_lt_length_of_mem hM
  have hw : tab.wrap.wrapT y = tab.letterTab y := by
    simp only [WrapData.wrapT, FuseTables.wrap]
    rw [lookup_pairTabs tab.letterTab y _ hy', Option.getD_some]
  simp only [WrapData.wrapFun, hw, tabApply, FuseTables.letterTab]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlt, Option.map_some,
    Option.getD_some, List.getElem_idxOf hlt, h.tr1_eq hy hM]

/-- **The map of an old word on the indices of the bank currents** is the transport through the word. -/
theorem wordMap_idx : ∀ (Y : Word), (∀ a ∈ Y, a.1 ∈ T.oldLetters) → ∀ M ∈ tab.currents,
    tab.wrap.wordMap Y (tab.currents.idxOf M) = tab.currents.idxOf (X.transported Y M)
  | [], _, M, hM => by simp [WrapData.wordMap, h.transportNil M hM]
  | y :: Y, hY, M, hM => by
      have hy : y.1 ∈ T.oldLetters := hY y List.mem_cons_self
      have hYo : ∀ a ∈ Y, a.1 ∈ T.oldLetters := fun a ha => hY a (List.mem_cons_of_mem y ha)
      have ih := wordMap_idx Y hYo M hM
      have mem := (h.trW_eq Y hYo M hM).2
      simp only [WrapData.wordMap, List.foldr_cons, Function.comp_apply] at ih ⊢
      rw [ih, h.wrapFun_idx hy mem, ← X.transportedCons]

end FuseTables.Correct

/-! ## The ledgers of the scales -/

/-- **The ledgers of the scales of the fusion**: of the strand scale of a bank current at a shore, of the adjoint
product of two currents, of `q`, and of the scale of the decoder of a vacuum. -/
structure ScaleLedgers (G : Type) [CommGroup G] (k : ℕ) where
  strand : List ((Bool × ℕ) × ScalarLedger G k)
  adjoint : List ((ℕ × ℕ) × ScalarLedger G k)
  q : ScalarLedger G k
  vac : List (ℕ × ScalarLedger G k)

namespace ScaleLedgers

variable {G : Type} [CommGroup G] {k : ℕ} (lt : ScaleLedgers G k)

/-- The ledger of the strand scale of a current at a shore. -/
def strandOf (s : Bool) (M : ℕ) : ScalarLedger G k := (lt.strand.lookup (s, M)).getD 1

/-- The ledger of the adjoint product scale of two currents. -/
def adjointOf (L R : ℕ) : ScalarLedger G k := (lt.adjoint.lookup (L, R)).getD 1

/-- The ledger of the scale of the decoder of a vacuum. -/
def vacScaleOf (ω : ℕ) : ScalarLedger G k := (lt.vac.lookup ω).getD 1

end ScaleLedgers

/-- **The ledgers are those of the scales of the folded extraction**, through a value map `val`. -/
structure ScaleLedgers.Correct {T : ReplayTable K} (X : T.FoldedExtraction) {G : Type} [CommGroup G] {k : ℕ}
    (val : ScalarLedger G k →* K) (lt : ScaleLedgers G k) : Prop where
  transport : ∀ s, ∀ ω ∈ T.vacua s, ∀ Xw : Word, (∀ a ∈ Xw, a.1 ∈ T.oldLetters) → PathChain T.letterPath 1 Xw →
    (X.transportScale Xw (X.vacLetter ω) : K) =
      val (lt.strandOf s (X.vacLetter ω)) * (val (lt.strandOf s (X.transported Xw (X.vacLetter ω))))⁻¹
  adjoint : ∀ s, ∀ ω₁ ∈ T.vacua s, ∀ ω₂ ∈ T.vacua s,
    (X.productAdjointScale (X.vacLetter ω₁) (X.vacLetter ω₂) : K) = val (lt.adjointOf (X.vacLetter ω₁) (X.vacLetter ω₂))
  q : (T.q : K) = val lt.q
  vac : ∀ s, ∀ ω ∈ T.vacua s, (X.vacScale ω : K) = val (lt.vacScaleOf ω)

end SymPlGH.Record.Direct.CoreProg
