module

public import SymPlGH.Paper.Section14PlusDirectionsPlusCong
public import SymPlGH.Paper.Section14PlusDiscPrograms

/-!
# The direction query at `D⁺` (proof of Lemma 14.36)

The code of the direction of a value of a disc of `D⁺` (`plusDirCodeC`) is the pair of the index of the direction of
the value among the directions of the expansion, the index `r` off the list (`lineIdxSucc`), and the top label of the
disc (`plusTopOf`). The query of the code is a program: a query of the index of the line and a query of the index of
the top label, combined by a finite-domain program (`pairCodeP`, `plusDirQ`); a query of the code of a label gives a
query of the index of its slot permutation (`plusTopQ`). It reads the map of the directions of the fold
(`plusDirQ_read`): at a tuple of `Inv` naming labels, the index of the line and the top label are read by the two
queries; the index of the
line is the code of the direction query of the shapes (`dirCode`) whenever the direction of the value is among the directions
(`lineIdxSucc_eq_castSucc_dirCode`, `castSuccP`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.StepsDiscs
open Matrix SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Paper.StepsDirections SymPlGH.Paper.MovingNames
open SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Summation SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (NB)
open SymPlGH.Paper.Decorations SymPlGH.Paper.Section14RecordKit

attribute [local instance] Classical.propDecidable

/-! ## The index of a line and the pair code -/

section Generic

variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V] {r : ℕ}

variable (K) in
/-- **The index of the direction of a value** among the directions `dir`, the index `r` off the list: the first part
of the direction code `dirCodeSucc`. -/
def lineIdxSucc (dir : Fin r → V) (w : V) : Fin (r + 1) :=
  if h : ∃ i, dir i = lineDir K w then (Classical.choose h).castSucc else Fin.last r

/-- **On the directions, the index of the line is the code of the direction** (the code `dirCode` of the direction
query), as an index below `r`. -/
theorem lineIdxSucc_eq_castSucc_dirCode [NeZero r] {dir : Fin r → V} (hinj : Function.Injective dir) {w : V}
    (hw : lineDir K w ∈ Set.range dir) : lineIdxSucc K dir w = (dirCode K dir w).castSucc := by
  unfold lineIdxSucc
  split_ifs with h
  · congr 1
    apply hinj
    rw [Classical.choose_spec h, dir_dirCode hw]
  · exact absurd hw h

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {M : MoritaLines R laws} [Fintype R.Perms]

/-- **The direction code is the pair of the index of the line and the index of the top label.** -/
theorem dirCodeSucc_eq_pair (dir : Fin r → M.PRow) (g : R.Perms) (w : M.PRow) :
    dirCodeSucc dir g w = finProdFinEquiv (lineIdxSucc L.K dir w, Fintype.equivFin R.Perms g) := by
  unfold dirCodeSucc lineIdxSucc
  rfl

end Generic

section Programs

variable {I : Type} {eI : BitEncoding I}

/-- **The pair code of two queries**: the index of the pair of their values, by a finite-domain program. -/
def pairCodeP {a b : ℕ} (P₁ : Program I (Fin a) eI (finBitEncoding a)) (P₂ : Program I (Fin b) eI (finBitEncoding b)) :
    Program I (Fin (a * b)) eI (finBitEncoding (a * b)) :=
  (ofFiniteDomain (prodBitEncoding (finBitEncoding a) (finBitEncoding b)) (finBitEncoding (a * b))
    fun p : Fin a × Fin b => finProdFinEquiv p).comp (P₁.fanout P₂)

@[simp] theorem pairCodeP_run {a b : ℕ} (P₁ : Program I (Fin a) eI (finBitEncoding a))
    (P₂ : Program I (Fin b) eI (finBitEncoding b)) (i : I) :
    (pairCodeP P₁ P₂).run i = finProdFinEquiv (P₁.run i, P₂.run i) := by
  simp only [pairCodeP, Program.comp_run, Program.fanout_run, ofFiniteDomain_run]

/-- **An index below `r` as an index below `r + 1`**, by a finite-domain program. -/
def castSuccP {r : ℕ} (P : Program I (Fin r) eI (finBitEncoding r)) : Program I (Fin (r + 1)) eI (finBitEncoding (r + 1)) :=
  (ofFiniteDomain (finBitEncoding r) (finBitEncoding (r + 1)) fun k : Fin r => k.castSucc).comp P

@[simp] theorem castSuccP_run {r : ℕ} (P : Program I (Fin r) eI (finBitEncoding r)) (i : I) :
    (castSuccP P).run i = (P.run i).castSucc := by
  simp only [castSuccP, Program.comp_run, ofFiniteDomain_run]

end Programs

/-! ## The query at `D⁺` -/

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐌" => plusML X (routeTyping X) (concExtra X)
local notation "𝐏" => (plusTDatum X (routeTyping X) (concExtra X)).Perms
/-- The slot width of the expansion of the run. -/
local notation "𝐝" => (plusTDatum X (routeTyping X) (concExtra X)).slotWidth
/-- The inputs of the queries of the fold. -/
local notation "𝐐𝐁" => prodBitEncoding (prodBitEncoding (InputBits D) NB) (listBitEncoding (finBitEncoding 𝐝))

/-- **The query of the top label**: the index of the slot permutation of the code of the label that a query `tQ` of the
label of a variable of the text reads. -/
def plusTopQ (tQ : Program ((Input D × ℕ) × List (Fin 𝐝))
      (Fin (textLabelCount (plusTDatum X (routeTyping X) (concExtra X)))) (𝐐𝐁)
      (finBitEncoding (textLabelCount (plusTDatum X (routeTyping X) (concExtra X))))) :
    Program ((Input D × ℕ) × List (Fin 𝐝)) (Fin (Fintype.card 𝐏)) (𝐐𝐁) (finBitEncoding (Fintype.card 𝐏)) :=
  (ofFiniteDomain (finBitEncoding (textLabelCount (plusTDatum X (routeTyping X) (concExtra X))))
    (finBitEncoding (Fintype.card 𝐏)) fun c => Fintype.equivFin 𝐏 (plusTopDecode X c)).comp tQ

theorem plusTopQ_run (tQ : Program ((Input D × ℕ) × List (Fin 𝐝))
      (Fin (textLabelCount (plusTDatum X (routeTyping X) (concExtra X)))) (𝐐𝐁)
      (finBitEncoding (textLabelCount (plusTDatum X (routeTyping X) (concExtra X))))) (i : (Input D × ℕ) × List (Fin 𝐝)) :
    (plusTopQ X tQ).run i = Fintype.equivFin 𝐏 (plusTopDecode X (tQ.run i)) := by
  simp only [plusTopQ, Program.comp_run, ofFiniteDomain_run]

/-- **The direction query at `D⁺`**: the pair code of a query of the index of the line and a query of the index of the
top label. -/
def plusDirQ {r : ℕ} (lineQ : Program ((Input D × ℕ) × List (Fin 𝐝)) (Fin (r + 1)) (𝐐𝐁) (finBitEncoding (r + 1)))
    (topQ : Program ((Input D × ℕ) × List (Fin 𝐝)) (Fin (Fintype.card 𝐏)) (𝐐𝐁) (finBitEncoding (Fintype.card 𝐏))) :
    Program ((Input D × ℕ) × List (Fin 𝐝)) (Fin ((r + 1) * Fintype.card 𝐏)) (𝐐𝐁)
      (finBitEncoding ((r + 1) * Fintype.card 𝐏)) :=
  pairCodeP lineQ topQ

variable {DiscKey : Type} {words : List GroupWordNode}
  (Kd : (r₀ : Record) → (t : PlusClosedText X Cp r₀) → DiscKey → PlusKeyDisc X r₀ t words)
  (S : Section14Concrete X Cp) (discKeys : Input D → List DiscKey) (dflt : DiscKey)

/-- **At a tuple naming labels, the direction of the fold is the pair code** of the index of the line of the value and
the top label of the disc. -/
theorem plusDirMap_eq_pair (Cf : FramedCyclicPresentation D period) (finite : Cf.HasFiniteRawType) (N : ℕ)
    {x : Input D} {z : Fin (plusFoldArity X S x) → Fin 𝐝} {ℓ : PlusTextLabels X (plusFoldText X S x)}
    (h : plusFoldNames X S x z = some ℓ) (i : ℕ) :
    plusDiscDirCode X S (plusDiscVal X Kd S) (plusDirCodeC X Kd S Cf finite N) discKeys dflt x i z =
      finProdFinEquiv (lineIdxSucc (routeLetters X).K.K (plusDir X Cf finite N)
          (plusDiscVal X Kd S x ((discKeys x).getD i dflt) ℓ),
        Fintype.equivFin 𝐏 (plusTopOf X Kd S x ((discKeys x).getD i dflt) ℓ)) := by
  rw [plusDiscDirCode_of_names X S _ _ _ _ h]
  exact dirCodeSucc_eq_pair _ _ _

/-- **At a tuple naming no labels, the direction of the fold is `0`.** -/
theorem plusDirMap_of_none (Cf : FramedCyclicPresentation D period) (finite : Cf.HasFiniteRawType) (N : ℕ)
    {x : Input D} {z : Fin (plusFoldArity X S x) → Fin 𝐝} (h : plusFoldNames X S x z = none) (i : ℕ) :
    plusDiscDirCode X S (plusDiscVal X Kd S) (plusDirCodeC X Kd S Cf finite N) discKeys dflt x i z = 0 := by
  unfold plusDiscDirCode
  rw [h]

/-- **At a closed text, every tuple of `Inv` names labels.** -/
theorem plusFoldNames_of_dom {x : Input D} {r₀ : Record} {t : PlusClosedText X Cp r₀}
    (ht : plusFoldText X S x = some ⟨r₀, t⟩) {z : Fin (plusFoldArity X S x) → Fin 𝐝}
    (hz : plusFoldDom X S words x z) : ∃ ℓ, plusFoldNames X S x z = some ℓ := by
  have key : ∀ o : Option (Σ r : Record, PlusClosedText X Cp r), o = some ⟨r₀, t⟩ →
      ∀ z : Fin (plusTextArity X o) → Fin 𝐝, plusTextDom X words o z → ∃ ℓ, plusTextNames X o z = some ℓ := by
    rintro o rfl z hz
    exact plusLab_isSome (runWs X Cp r₀) t.hE words hz
  exact key _ ht z hz

/-- **The direction query reads the directions of the fold** (the odd labels of the field `read` of the fold): on
`Inv`, at an input with a closed text, when the query of the line reads the index of the line of the value of the disc
of the entry and the query of the top label reads the index of the top label of the disc, at the labels the tuple
names, the query computes the direction `plusDiscDirCode`; at an input without a closed text (the empty tuple) when the
two queries read the parts of the code `0`. -/
theorem plusDirQ_read (Cf : FramedCyclicPresentation D period) (finite : Cf.HasFiniteRawType) (N : ℕ)
    (lineQ : Program ((Input D × ℕ) × List (Fin 𝐝)) (Fin (plusDirR X Cf finite N + 1)) (𝐐𝐁)
      (finBitEncoding (plusDirR X Cf finite N + 1)))
    (topQ : Program ((Input D × ℕ) × List (Fin 𝐝)) (Fin (Fintype.card 𝐏)) (𝐐𝐁) (finBitEncoding (Fintype.card 𝐏)))
    (hline : ∀ x i z ℓ, plusFoldDom X S words x z → plusFoldNames X S x z = some ℓ →
      lineQ.run ((x, i), List.ofFn z) = lineIdxSucc (routeLetters X).K.K (plusDir X Cf finite N)
        (plusDiscVal X Kd S x ((discKeys x).getD i dflt) ℓ))
    (htop : ∀ x i z ℓ, plusFoldDom X S words x z → plusFoldNames X S x z = some ℓ →
      topQ.run ((x, i), List.ofFn z) = Fintype.equivFin 𝐏 (plusTopOf X Kd S x ((discKeys x).getD i dflt) ℓ))
    (hnone : ∀ x i, plusFoldText X S x = none → finProdFinEquiv (lineQ.run ((x, i), []), topQ.run ((x, i), [])) = 0) :
    ∀ x i z, plusFoldDom X S words x z →
      (plusDirQ X lineQ topQ).run ((x, i), List.ofFn z) =
        plusDiscDirCode X S (plusDiscVal X Kd S) (plusDirCodeC X Kd S Cf finite N) discKeys dflt x i z := by
  intro x i z hz
  unfold plusDirQ
  rw [pairCodeP_run]
  cases ho : plusFoldText X S x with
  | none =>
      cases hn : plusFoldNames X S x z with
      | none =>
          rw [plusDirMap_of_none X Kd S discKeys dflt Cf finite N hn]
          have hz0 : List.ofFn z = [] := by
            rw [List.ofFn_eq_nil_iff]
            change plusTextArity X (plusFoldText X S x) = 0
            rw [ho]
          rw [hz0]
          exact hnone x i ho
      | some ℓ =>
          rw [plusDirMap_eq_pair X Kd S discKeys dflt Cf finite N hn, hline x i z ℓ hz hn,
            htop x i z ℓ hz hn]
  | some p =>
      obtain ⟨r₀, t⟩ := p
      obtain ⟨ℓ, hn⟩ := plusFoldNames_of_dom X S ho hz
      rw [plusDirMap_eq_pair X Kd S discKeys dflt Cf finite N hn, hline x i z ℓ hz hn,
        htop x i z ℓ hz hn]

/-- **The query of the line from the code of the direction** (the direction query `dirCode` of the shapes): on tuples
whose value has its direction among the directions, the index below `r` of the code is the index of the line. -/
theorem castSuccP_read_line (Cf : FramedCyclicPresentation D period) (finite : Cf.HasFiniteRawType) (N : ℕ)
    [NeZero (plusDirR X Cf finite N)]
    (dQ : Program ((Input D × ℕ) × List (Fin 𝐝)) (Fin (plusDirR X Cf finite N)) (𝐐𝐁)
      (finBitEncoding (plusDirR X Cf finite N)))
    {x : Input D} {i : ℕ} {z : Fin (plusFoldArity X S x) → Fin 𝐝} {w : (𝐌).PRow}
    (hd : dQ.run ((x, i), List.ofFn z) = dirCode (routeLetters X).K.K (plusDir X Cf finite N) w)
    (hw : lineDir (routeLetters X).K.K w ∈ Set.range (plusDir X Cf finite N)) :
    (castSuccP dQ).run ((x, i), List.ofFn z) = lineIdxSucc (routeLetters X).K.K (plusDir X Cf finite N) w := by
  rw [castSuccP_run, hd, lineIdxSucc_eq_castSucc_dirCode (plusDir_injective X Cf finite N) hw]

/-- **The value of the disc of a key at a closed text has its direction among the directions of the expansion**, when
the disc has its facts. -/
theorem plusDiscVal_mem_dir (Cf : FramedCyclicPresentation D period) (finite : Cf.HasFiniteRawType) (N : ℕ)
    {x : Input D} {r₀ : Record} {t : PlusClosedText X Cp r₀} (ht : plusFoldText X S x = some ⟨r₀, t⟩) (k : DiscKey)
    (hK : (Kd r₀ t k).Facts N) (ℓ : PlusTextLabels X (plusFoldText X S x)) :
    lineDir (routeLetters X).K.K (plusDiscVal X Kd S x k ℓ) ∈ Set.range (plusDir X Cf finite N) := by
  have key : ∀ o : Option (Σ r : Record, PlusClosedText X Cp r), o = some ⟨r₀, t⟩ →
      ∀ ℓ' : PlusTextLabels X o, lineDir (routeLetters X).K.K (plusKeyVal X Kd o k ℓ') ∈
        Set.range (plusDir X Cf finite N) := by
    rintro o rfl ℓ'
    exact plusDir_spec X Cf finite N (Kd r₀ t k).lift (Kd r₀ t k).expr ((Kd r₀ t k).labK ℓ') hK.port_le
      (Kd r₀ t k).front (Kd r₀ t k).front_letters hK.lines (Kd r₀ t k).station
  exact key _ ht ℓ

end SymPlGH.Paper.Section14Record
