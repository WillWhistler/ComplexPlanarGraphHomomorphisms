module

public import SymPlGH.Paper.Section14PlusC1EntryTi
public import SymPlGH.Paper.Section14PlusC1Q1DescProg

/-!
# The entries of the legs of an entry of Rule 1 at the leaves of their letters, as programs (proof of Lemma 14.36)

Every leg of an entry of Rule 1 is a hidden reader: its coordinate is a turn coordinate of the cap of an enclosing
pairing. At the letter of `T` at the cap carrying the turn of the leg (printed by `capLP` at the coordinate of the leg),
the entry program of the leaves (`c1Q1DescP`) gives the key of the labelled leaf of the letter with its occurrence and
the variable at the start of its run. The program `c1Q1LegsP` lists these entries for the legs in their order, and
`c1Q1ExtP` appends them to the entries of the hidden turns (`c1Q1LegsP_run`, `c1Q1ExtP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.StepsDiscs SymPlGH.Paper.Section14Composite
open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute
  SymPlGH.Paper.Section14RecordKit
open SymPlGH.Record.Direct.CompileProg (NB BB TB)
open SymPlGH.Paper.MovingNames
open SymPlGH.Record.Direct.CoreProg (wordLens mapWithProgram mapWithProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (appP appP_run)
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (isNatProgram isNatProgram_run)

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'} {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W)

set_option quotPrecheck false
set_option hygiene false
/-- The stations. -/
local notation "𝐎" => Equiv.Perm (ClassVariant D DL DR C) × Fin (plusML X (routeTyping X) (concExtra X)).blocks
/-- The inputs of the programs of an entry. -/
local notation "𝐉" => (ℕ × (DiscEntry (plusDataAt X (routeTyping X) (concExtra X)) × 𝐎)) × Input D
/-- The encoding of the inputs of the programs of an entry. -/
local notation "𝐈𝐁" => prodBitEncoding (prodBitEncoding NB (prodBitEncoding (discEntryBits _) (finTypeBits _)))
  (InputBits D)
local notation "𝐂" => (concreteCat X : PlusCatalogue (plusDataAt X (routeTyping X) (concExtra X)))
local notation "𝐀" => Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X))
local notation "𝐋" => plusRunList' X H.concrete (plusSeamCands X)

variable (legPosP : Program (Input D × ℕ) (List ℕ) (prodBitEncoding (InputBits D) NB) (listBitEncoding NB))
  (capLP : Program (Input D × ℕ) (ℕ × ℕ) (prodBitEncoding (InputBits D) NB) (prodBitEncoding NB NB))

/-- **The entries of the legs of an entry of Rule 1**, as a program: for every position of a leg printed by
`legPosP`, in their order, the entry (`c1Q1DescP`) of the letter of `T` printed by `capLP` at the coordinate of the
front there (`legFvRootP`). -/
def c1Q1LegsP : Program 𝐉 (List ((ℕ × List (ℕ × ℕ) × ℕ) × ℕ)) 𝐈𝐁 (listBitEncoding (prodBitEncoding OccB NB)) :=
  mapWithProgram (legPosP.comp (c1EntXTP X))
    ((c1Q1DescP X H.concrete).comp (((projectSecond _ (InputBits D)).comp (projectSecond NB 𝐈𝐁)).fanout
      (capLP.comp (((projectSecond _ (InputBits D)).comp (projectSecond NB 𝐈𝐁)).fanout
        ((legFvRootP X H).comp ((projectSecond NB 𝐈𝐁).fanout (projectFirst NB 𝐈𝐁)))))))

set_option maxHeartbeats 4000000 in
/-- **The program prints the entries of the legs of an entry of Rule 1**: at an entry `(local pt lam b)` of the list
at the root with seams, for every position of a leg of the arrangement code of `b` in their order, the entry of the
letter printed by `capLP` at the coordinate of the front there. -/
theorem c1Q1LegsP_run
    (hlp : ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
      ∀ t (ht : t < (𝐋 x).length), ∀ (p : Word) (lam : Option (Term Letter 𝐀)) (b : Body Letter 𝐀),
        ((𝐋 x)[t]'ht).1 = .local p lam b →
        legPosP.run (x, t) = c1LegPosE (arrBodyItems 𝐂 r.program (plusX X (routeTyping X) (concExtra X)).letterOf b) [[]])
    (rotT : Record → ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → List PlusVarKey) → List PlusVarKey)
    (rotD : Record → ℕ → ℕ → ℕ → ℕ → ℕ → List PlusVarKey → List PlusVarKey)
    (s₁ : Fin (plusTDatum X (routeTyping X) (concExtra X)).slotWidth) (hS : PlusRootStarts X H.concrete)
    {x : Input D} {r : Record} {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root))
    {tT : PlusClosedText X Cp r} (hT : plusFoldText X H.concrete x = some ⟨r, tT⟩)
    {t : ℕ} (ht : t < (𝐋 x).length) {pt : Word} {lam : Option (Term Letter 𝐀)} {b : Body Letter 𝐀}
    (hδ : ((𝐋 x)[t]'ht).1 = .local pt lam b) :
    (c1Q1LegsP X H legPosP capLP).run ((t, plusRunEntry' X H.concrete (plusSeamCands X) x ((𝐋 x)[t]'ht)), x) =
      (c1LegPosE (arrBodyItems 𝐂 r.program (plusX X (routeTyping X) (concExtra X)).letterOf b) [[]]).map fun m =>
        (c1Q1DescP X H.concrete).run (x, capLP.run
          (x, (plusKeyFrontVars X r (plusRootRunOf X H.concrete rotT rotD s₁ hS x r tT).tD.E (plusRunLeaf X)
            (plusSeamRootDisc X (Cp := Cp) r) ((𝐋 x)[t]'ht).2.1).getD m 0)) := by
  simp only [c1Q1LegsP, mapWithProgram_run, Program.comp_run, c1EntXTP, Program.fanout_run, projectFirst_run,
    projectSecond_run]
  rw [hlp x r root h t ht pt lam b hδ]
  refine List.map_congr_left fun m hm => ?_
  rw [legFvRootP_run_legs X H rotT rotD s₁ hS h hT ht hδ m hm]

/-- The entries of the legs are as many as the positions of the legs printed. -/
theorem c1Q1LegsP_length (y : 𝐉) :
    ((c1Q1LegsP X H legPosP capLP).run y).length = (legPosP.run (y.2, y.1.1)).length := by
  simp [c1Q1LegsP, mapWithProgram_run, Program.comp_run, c1EntXTP]

variable (q1P : Program 𝐉 (List ((ℕ × List (ℕ × ℕ) × ℕ) × ℕ)) 𝐈𝐁 (listBitEncoding (prodBitEncoding OccB NB)))

/-- **The entries of the hidden turns followed by the entries of the legs**, as a program. -/
def c1Q1ExtP : Program 𝐉 (List ((ℕ × List (ℕ × ℕ) × ℕ) × ℕ)) 𝐈𝐁 (listBitEncoding (prodBitEncoding OccB NB)) :=
  appP q1P (c1Q1LegsP X H legPosP capLP)

theorem c1Q1ExtP_run (y : 𝐉) :
    (c1Q1ExtP X H legPosP capLP q1P).run y = q1P.run y ++ (c1Q1LegsP X H legPosP capLP).run y := by
  simp only [c1Q1ExtP, appP_run]

/-! ## The entries of the hidden turns only at entries with a local tensor -/

/-- The tag of the disc of an entry: `1` at a disc of Rule 1 with a local tensor in its port. -/
def c1EntDiscTagP : Program 𝐉 ℕ 𝐈𝐁 NB :=
  (projectFirst NB _).comp ((projectFirst _ _).comp ((projectSecond _ _).comp (projectFirst _ _)))

theorem c1EntDiscTagP_run (y : 𝐉) : (c1EntDiscTagP X).run y = y.1.2.1.1 := by
  simp [c1EntDiscTagP]

variable (q1L : Program 𝐉 (List ((ℕ × List (ℕ × ℕ) × ℕ) × ℕ)) 𝐈𝐁 (listBitEncoding (prodBitEncoding OccB NB)))

/-- **The entries of the hidden turns of an entry**: those printed by `q1L` at an entry with a local tensor in its
port, none elsewhere. -/
def c1Q1BaseP : Program 𝐉 (List ((ℕ × List (ℕ × ℕ) × ℕ) × ℕ)) 𝐈𝐁 (listBitEncoding (prodBitEncoding OccB NB)) :=
  ifProgram (isNatProgram (c1EntDiscTagP X) 1) q1L (constant _ _ [])

/-- At an entry with a local tensor in its port, the entries printed by `q1L`. -/
theorem c1Q1BaseP_some {x : Input D} {t : ℕ} (ht : t < (𝐋 x).length) {pt : Word} {l : Term Letter 𝐀}
    {b : Body Letter 𝐀} (hδ : ((𝐋 x)[t]'ht).1 = .local pt (some l) b) :
    (c1Q1BaseP X q1L).run ((t, plusRunEntry' X H.concrete (plusSeamCands X) x ((𝐋 x)[t]'ht)), x) =
      q1L.run ((t, plusRunEntry' X H.concrete (plusSeamCands X) x ((𝐋 x)[t]'ht)), x) := by
  have htag : (c1EntDiscTagP X).run ((t, plusRunEntry' X H.concrete (plusSeamCands X) x ((𝐋 x)[t]'ht)), x) = 1 := by
    rw [c1EntDiscTagP_run]
    show discTag ((𝐋 x)[t]'ht).1 = 1
    rw [hδ]
    rfl
  simp only [c1Q1BaseP, ifProgram_run, isNatProgram_run, htag, decide_true, ite_true]

/-- At an entry without a local tensor in its port, no entries. -/
theorem c1Q1BaseP_none {x : Input D} {t : ℕ} (ht : t < (𝐋 x).length) {pt : Word} {b : Body Letter 𝐀}
    (hδ : ((𝐋 x)[t]'ht).1 = .local pt none b) :
    (c1Q1BaseP X q1L).run ((t, plusRunEntry' X H.concrete (plusSeamCands X) x ((𝐋 x)[t]'ht)), x) = [] := by
  have htag : (c1EntDiscTagP X).run ((t, plusRunEntry' X H.concrete (plusSeamCands X) x ((𝐋 x)[t]'ht)), x) = 0 := by
    rw [c1EntDiscTagP_run]
    show discTag ((𝐋 x)[t]'ht).1 = 0
    rw [hδ]
    rfl
  simp only [c1Q1BaseP, ifProgram_run, isNatProgram_run, htag, constant_run]
  rfl

end SymPlGH.Paper.Section14Record
