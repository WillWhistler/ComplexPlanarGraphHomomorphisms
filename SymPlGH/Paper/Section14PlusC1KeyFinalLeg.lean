module

public import SymPlGH.Paper.Section14PlusC1EntryJs
public import SymPlGH.Paper.Section14PlusC1Q1Legs
public import SymPlGH.Paper.Section14PlusC1EntryJsT
public import SymPlGH.Paper.Section14PlusC1KeyFinal

/-!
# The key program of the entries of Rule 1 with the letters of the legs printed per leg (proof of Lemma 14.36)

As `c1KeyFinP'`, with the letter of `T` at the cap carrying the turn of a leg printed by `capLegP` at the entry and the
position of the leg (in place of a program at the coordinate of the leg alone): the entries of the legs
(`c1Q1LegsP'`), the key program (`c1KeyFinP'`) and the data of the legs (`c1ExFinP'`); at every entry
`(local pt lam b)` the key, the pair indices, the entries, the bounds and the items and the last leg are those of
`c1KeyFinal_entry'` with the letters printed per leg (`c1KeyFinal_entry'`), the further names are those of
`c1KeyFinal_names'` (`c1KeyFinal_names'`), and the entries of the legs are labelled leaves carrying the letters
(`c1KeyFinal_legs'`).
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
open SymPlGH.Record.Direct.CoreProg (wordLens mapWithProgram mapWithProgram_run entProgram entProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (appP appP_run)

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
local notation "𝐊" => recordKit X Cp.tagPeriod
local notation "𝐀" => Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X))
local notation "𝐋" => plusRunList' X H.concrete (plusSeamCands X)
local notation "𝐗" => plusX X (routeTyping X) (concExtra X)
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
local notation "𝐌" => plusML X (routeTyping X) (concExtra X)
local notation "𝐄" => (𝐔).withMirrors.signature
local notation "𝐃𝐠" => Record.ribbonDiagram (concreteCat X) (recordKit X Cp.tagPeriod) r

variable (legPosP : Program (Input D × ℕ) (List ℕ) (prodBitEncoding (InputBits D) NB) (listBitEncoding NB))
  (lamC : Program (Input D × ℕ) (CExpr (plusRD X (routeTyping X) (concExtra X)).signature)
    (prodBitEncoding (InputBits D) NB) compressBits)
  (csP : Program (Input D) (List (List Step × ℕ)) (InputBits D) (listBitEncoding (prodBitEncoding stepsBits NB)))
  (posP : Program (Input D × ℕ) (List Step) (prodBitEncoding (InputBits D) NB) stepsBits)
  (kD : Program (Input D) (List CToken) (InputBits D) TB)
  (fP : Program (Input D × ℕ) ℕ (prodBitEncoding (InputBits D) NB) NB)
  (jsD : Program (Input D × List Step) (List ℕ) (prodBitEncoding (InputBits D) stepsBits)
    (listBitEncoding natBitEncoding))
  (capLegP : Program (𝐉 × ℕ) (ℕ × ℕ) (prodBitEncoding 𝐈𝐁 NB) (prodBitEncoding NB NB))
  (q1L : Program 𝐉 (List ((ℕ × List (ℕ × ℕ) × ℕ) × ℕ)) 𝐈𝐁 (listBitEncoding (prodBitEncoding OccB NB)))

/-- **The entries of the legs of an entry of Rule 1**, as a program: for every position `m` of a leg printed by
`legPosP`, in their order, the entry (`c1Q1DescP`) of the letter of `T` printed by `capLegP` at the entry and `m`. -/
def c1Q1LegsP' : Program 𝐉 (List ((ℕ × List (ℕ × ℕ) × ℕ) × ℕ)) 𝐈𝐁 (listBitEncoding (prodBitEncoding OccB NB)) :=
  mapWithProgram (legPosP.comp (c1EntXTP X))
    ((c1Q1DescP X H.concrete).comp (((projectSecond _ (InputBits D)).comp (projectSecond NB 𝐈𝐁)).fanout
      (capLegP.comp ((projectSecond NB 𝐈𝐁).fanout (projectFirst NB 𝐈𝐁)))))

set_option maxHeartbeats 4000000 in
/-- **The program prints the entries of the legs of an entry of Rule 1**: at an entry `(local pt lam b)` of the list
at the root with seams, for every position `m` of a leg of the arrangement code of `b` in their order, the entry of
the letter printed by `capLegP` at the entry and `m`. -/
theorem c1Q1LegsP'_run
    (hlp : ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
      ∀ t (ht : t < (𝐋 x).length), ∀ (p : Word) (lam : Option (Term Letter 𝐀)) (b : Body Letter 𝐀),
        ((𝐋 x)[t]'ht).1 = .local p lam b →
        legPosP.run (x, t) = c1LegPosE (arrBodyItems 𝐂 r.program (plusX X (routeTyping X) (concExtra X)).letterOf b) [[]])
    {x : Input D} {r : Record} {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root))
    {t : ℕ} (ht : t < (𝐋 x).length) {pt : Word} {lam : Option (Term Letter 𝐀)} {b : Body Letter 𝐀}
    (hδ : ((𝐋 x)[t]'ht).1 = .local pt lam b) :
    (c1Q1LegsP' X H legPosP capLegP).run ((t, plusRunEntry' X H.concrete (plusSeamCands X) x ((𝐋 x)[t]'ht)), x) =
      (c1LegPosE (arrBodyItems 𝐂 r.program (plusX X (routeTyping X) (concExtra X)).letterOf b) [[]]).map fun m =>
        (c1Q1DescP X H.concrete).run (x, capLegP.run
          (((t, plusRunEntry' X H.concrete (plusSeamCands X) x ((𝐋 x)[t]'ht)), x), m)) := by
  simp only [c1Q1LegsP', mapWithProgram_run, Program.comp_run, c1EntXTP, Program.fanout_run, projectFirst_run,
    projectSecond_run]
  rw [hlp x r root h t ht pt lam b hδ]

/-- **The entries of an entry of Rule 1**: those of its hidden turns (at an entry with a local tensor) followed by
those of its legs. -/
def c1KeyQ1P' : Program 𝐉 (List ((ℕ × List (ℕ × ℕ) × ℕ) × ℕ)) 𝐈𝐁 (listBitEncoding (prodBitEncoding OccB NB)) :=
  appP (c1Q1BaseP X q1L) (c1Q1LegsP' X H legPosP capLegP)

/-- **The further names of the key of an entry of Rule 1**: the variables of the expansion read at the variables of
its local tensor, then the variables at the starts of its entries. -/
def c1NamesP' : Program 𝐉 (List ℕ) 𝐈𝐁 (listBitEncoding NB) :=
  appP (c1EntJsTP X H jsD kD) (mapWithProgram (c1KeyQ1P' X H legPosP capLegP q1L)
    ((projectSecond OccB NB).comp (entProgram _)))

theorem c1NamesP'_run (y : 𝐉) :
    (c1NamesP' X H legPosP kD jsD capLegP q1L).run y =
      (c1EntJsTP X H jsD kD).run y ++ ((c1KeyQ1P' X H legPosP capLegP q1L).run y).map Prod.snd := by
  simp only [c1NamesP', appP_run, mapWithProgram_run, Program.comp_run, entProgram_run, projectSecond_run]

/-- **The key program of the entries of Rule 1.** -/
def c1KeyFinP' : Program 𝐉 (PlusPairKey X) 𝐈𝐁 (pairKeyB X) :=
  c1KeyP X (c1KeyQ1P' X H legPosP capLegP q1L) (c1LegTiP X H legPosP lamC csP posP kD fP) (c1EntJsTP X H jsD kD)

/-- **The program of the data of the legs of the entries of Rule 1** (`exP`), at the bounds `c1LegDk` and `M`. -/
def c1ExFinP' (M : ℕ) : Program 𝐉 (C1LegEx (c1LegDk X) M) 𝐈𝐁 (finTypeBits _) :=
  c1LegExCP (c1LegTiP X H legPosP lamC csP posP kD fP) (c1NamesP' X H legPosP kD jsD capLegP q1L) (c1LegDk X) M

/-- The key program prints the key from the pair indices and the further names. -/
theorem c1KeyFinP'_run (y : 𝐉) :
    (c1KeyFinP' X H legPosP lamC csP posP kD fP jsD capLegP q1L).run y =
      c1KeyT X (c1Q1Atoms X ((c1KeyQ1P' X H legPosP capLegP q1L).run y))
        ((c1LegTiP X H legPosP lamC csP posP kD fP).run y) ((c1NamesP' X H legPosP kD jsD capLegP q1L).run y) := by
  rw [c1KeyFinP', c1KeyP_run, c1NamesP'_run]

set_option maxHeartbeats 16000000 in
/-- **The key program and the data of the legs at an entry of Rule 1** (proof of Lemma 14.36): at an entry
`(local pt lam b)` of the list at the root with seams, with `legPos` the positions of the legs of the arrangement code
of `b`, `fv` the coordinates of the front of the entry and `τ m` the pair index printed at `fv[m]`:
the key printed is `c1KeyT` at the atoms of the entries, the pair indices `legPos.map τ` and the further names; the
entries are those of the hidden turns (none without a local tensor) followed, for the legs in their order, by the
entries of the letters printed by `capLegP` at their coordinates; the data of the legs printed fits its bounds, with the
kinds `τ m % 2 == 1` in the order of the legs, the even pair indices and the length of the name component; and the
items and the last leg read at the shortened code at it are `c1ItemsE`, `c1TailE` of the code at the numbers of the
front `c1NumOfE` at that length, any kinds agreeing with the parities of the pair indices at the legs, the positions of
the legs and the number of the even pair indices. The bound `B` of the numbers of labels of the local tensors bounds
the variables of the local tensor and, through `hq1L`, the hidden turns. -/
theorem c1KeyFinal_entry'
    (hlp : ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
      ∀ t (ht : t < (𝐋 x).length), ∀ (p : Word) (lam : Option (Term Letter 𝐀)) (b : Body Letter 𝐀),
        ((𝐋 x)[t]'ht).1 = .local p lam b → legPosP.run (x, t) = c1LegPosE (arrBodyItems 𝐂 r.program 𝐗.letterOf b) [[]])
    (hjs : ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
      ∀ tD : PlusDiscText X Cp r, tD.IsRoot' (plusSeamCands X) root →
      ∀ p, jsD.run (x, p) = entryVarIds (entryVarCounts tD.Δ.family) p)
    {B : ℕ}
    (hB : ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
      ∀ tD : PlusDiscText X Cp r, tD.IsRoot' (plusSeamCands X) root →
        ∀ {t : ℕ} {u : Word} {l : Term Letter 𝐀} {b : Body Letter 𝐀} {p : List Step},
          tD.Δ.family[t]? = some (Disc.local u (some l) b, p) →
          ∀ {a b' : List (Fin (𝐔).letters)} {el : Expr (𝐔).signature a b'} {qs : List ℕ},
            CExpr.expandVars 𝐗 (runWs X Cp r) (flatten 𝐂 r.program l) = some (⟨a, b', el⟩, qs) →
            Expr.arity el ≤ B)
    (hq1L : ∀ y : 𝐉, (q1L.run y).length ≤ B) {M : ℕ} (hM : c1LegDk X + (B + (B + c1LegDk X)) ≤ M)
    (rotT : Record → ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → List PlusVarKey) → List PlusVarKey)
    (rotD : Record → ℕ → ℕ → ℕ → ℕ → ℕ → List PlusVarKey → List PlusVarKey)
    (s₁ : Fin (plusTDatum X (routeTyping X) (concExtra X)).slotWidth) (hS : PlusRootStarts X H.concrete)
    {x : Input D} {r : Record} {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root))
    {tT : PlusClosedText X Cp r} (hT : plusFoldText X H.concrete x = some ⟨r, tT⟩)
    {t : ℕ} (ht : t < (𝐋 x).length) {pt : Word} {lam : Option (Term Letter 𝐀)} {b : Body Letter 𝐀}
    (hδ : ((𝐋 x)[t]'ht).1 = .local pt lam b) :
    let y : 𝐉 := ((t, plusRunEntry' X H.concrete (plusSeamCands X) x ((𝐋 x)[t]'ht)), x)
    let fv := plusKeyFrontVars X r (plusRootRunOf X H.concrete rotT rotD s₁ hS x r tT).tD.E (plusRunLeaf X)
      (plusSeamRootDisc X (Cp := Cp) r) ((𝐋 x)[t]'ht).2.1
    let τ : ℕ → ℕ := fun m =>
      (c1PairIdxDP X H (legFvRootToksP X H) (legFvRootLensP X H) lamC csP posP kD fP).run (x, fv.getD m 0)
    let legPos := c1LegPosE (arrBodyItems 𝐂 r.program 𝐗.letterOf b) [[]]
    let ex := (c1ExFinP' X H legPosP lamC csP posP kD fP jsD capLegP q1L M).run y
    let js' := (c1NamesP' X H legPosP kD jsD capLegP q1L).run y
    (c1KeyFinP' X H legPosP lamC csP posP kD fP jsD capLegP q1L).run y =
        c1KeyT X (c1Q1Atoms X ((c1KeyQ1P' X H legPosP capLegP q1L).run y)) (legPos.map τ) js' ∧
      (c1LegTiP X H legPosP lamC csP posP kD fP).run y = legPos.map τ ∧
      (c1KeyQ1P' X H legPosP capLegP q1L).run y =
        (if lam.isSome then q1L.run y else []) ++
          legPos.map (fun m => (c1Q1DescP X H.concrete).run (x, capLegP.run (y, m))) ∧
      legPos.length ≤ c1LegDk X ∧ legPos.length + js'.length ≤ M ∧
      ex.1.1 = legPos.map (fun m => τ m % 2 == 1) ∧
      (ex.2.1 : ℕ) = ((legPos.map τ).filter fun i => i % 2 == 0).length ∧
      (ex.2.2 : ℕ) = legPos.length + js'.length ∧
      ∀ (kinds : ℕ → Bool), (∀ m ∈ legPos, kinds m = (τ m % 2 == 1)) →
        ∀ (r₁ r₂ : ℕ) (ρ : Equiv.Perm (ClassVariant D DL DR C)) {r' : ℕ} (l : Fin r'),
          c1ItemsFC X r₁ r₂ (arrBodyItems 𝐂 r.program 𝐗.letterOf b, [[]]) ex ρ l = c1ItemsE (M := 𝐌) (S := 𝐄) (𝐓𝐋𝐔) (arrBodyItems 𝐂 r.program 𝐗.letterOf b) [[]]
            (c1NumOfE X r₁ r₂ (legPos.length + js'.length) kinds legPos
              ((legPos.map τ).filter fun i => i % 2 == 0).length l) ∧
          c1TailFC X r₁ r₂ (arrBodyItems 𝐂 r.program 𝐗.letterOf b, [[]]) ex ρ l =
            c1TailE (R := plusTDatum X (routeTyping X) (concExtra X)) (S := 𝐄) (arrBodyItems 𝐂 r.program 𝐗.letterOf b) [[]]
              (c1NumOfE X r₁ r₂ (legPos.length + js'.length) kinds legPos
                ((legPos.map τ).filter fun i => i % 2 == 0).length l) := by
  intro y fv τ legPos ex js'
  have hti : (c1LegTiP X H legPosP lamC csP posP kD fP).run y = legPos.map τ :=
    c1LegTiP_run X H legPosP lamC csP posP kD fP hlp rotT rotD s₁ hS h hT ht hδ
  have hlen := (c1LegTiP_length_le X H kD legPosP lamC csP posP fP hlp rotT rotD s₁ hS h hT ht hδ).1
  -- the entries
  have hlegs := c1Q1LegsP'_run X H legPosP capLegP hlp h ht hδ
  have hbase : (c1Q1BaseP X q1L).run y = (if lam.isSome then q1L.run y else []) := by
    cases lam with
    | some l => rw [c1Q1BaseP_some X H q1L ht hδ]; rfl
    | none => rw [c1Q1BaseP_none X H q1L ht hδ]; rfl
  have hq1 : (c1KeyQ1P' X H legPosP capLegP q1L).run y =
      (if lam.isSome then q1L.run y else []) ++
        legPos.map (fun m => (c1Q1DescP X H.concrete).run (x, capLegP.run (y, m))) := by
    rw [c1KeyQ1P', appP_run, hbase, hlegs]
  -- the bound of the further names
  have hE := plusRootRunOf_expand X H.concrete rotT rotD s₁ hS hT
  rw [← plusSeamRootDisc_eq X H h] at hE
  have hΔ' := plusRunDisc'_at_run X H h
  rw [← plusSeamRootDisc_eq X H h] at hΔ'
  let tD : PlusDiscText X Cp r := ⟨plusSeamRootDisc X (Cp := Cp) r, _, _, hE⟩
  have hΔ : tD.IsRoot' (plusSeamCands X) root := hΔ'
  have hjsl : ((c1EntJsTP X H jsD kD).run y).length ≤ B := by
    rw [c1EntJsTP_length, hjs x r root h tD hΔ, entryVarIds, List.length_range']
    exact c1EntVarCount_le_root X H h tD hΔ (hB x r root h tD hΔ) _
  have hbq : ((if lam.isSome then q1L.run y else []) : List _).length ≤ B := by
    split_ifs
    · exact hq1L y
    · exact Nat.zero_le _
  have hk : legPos.length ≤ c1LegDk X := hlen
  have hjs' : js'.length ≤ B + (B + c1LegDk X) := by
    show ((c1NamesP' X H legPosP kD jsD capLegP q1L).run y).length ≤ _
    rw [c1NamesP'_run, List.length_append, List.length_map, hq1, List.length_append, List.length_map]
    exact Nat.add_le_add hjsl (Nat.add_le_add hbq hk)
  have hl : legPos.length + js'.length ≤ M := (Nat.add_le_add hk hjs').trans hM
  obtain ⟨hx1, hx2, hx3⟩ := c1LegExCP_of_pairIdx (c1LegTiP X H legPosP lamC csP posP kD fP)
    (c1NamesP' X H legPosP kD jsD capLegP q1L) (c1LegDk X) M (arrBodyItems 𝐂 r.program 𝐗.letterOf b, [[]]) τ y hti hk hl
  refine ⟨?_, hti, hq1, hk, hl, hx1, hx2, hx3, fun kinds hkinds r₁ r₂ ρ r' l => ⟨?_, ?_⟩⟩
  · rw [c1KeyFinP'_run, hti]
  · exact c1ItemsFC_legExCP X (c1LegTiP X H legPosP lamC csP posP kD fP) (c1NamesP' X H legPosP kD jsD capLegP q1L)
      (c1LegDk X) M r₁ r₂ (arrBodyItems 𝐂 r.program 𝐗.letterOf b, [[]]) τ y hti hk hl kinds hkinds ρ l
  · exact c1TailFC_legExCP X (c1LegTiP X H legPosP lamC csP posP kD fP) (c1NamesP' X H legPosP kD jsD capLegP q1L)
      (c1LegDk X) M r₁ r₂ (arrBodyItems 𝐂 r.program 𝐗.letterOf b, [[]]) τ y hti hk hl kinds hkinds ρ l

set_option maxHeartbeats 4000000 in
/-- **The further names of the key of an entry of Rule 1 in the form of the codes of the key**: the variables
`c1VarIdxT` of `T` with the keys of the variable indices of the entry (the number of the variables of `T` at a variable
with no key), then the variables at the starts of the entries. -/
theorem c1KeyFinal_names'
    (hjs : ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
      ∀ tD : PlusDiscText X Cp r, tD.IsRoot' (plusSeamCands X) root →
      ∀ p, jsD.run (x, p) = entryVarIds (entryVarCounts tD.Δ.family) p)
    (rotD : ℕ → ℕ → ℕ → ℕ → ℕ → List PlusVarKey → List PlusVarKey)
    (rotT : Record → ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → List PlusVarKey) → List PlusVarKey)
    (rotD' : Record → ℕ → ℕ → ℕ → ℕ → ℕ → List PlusVarKey → List PlusVarKey)
    (s₁ : Fin (plusTDatum X (routeTyping X) (concExtra X)).slotWidth) (hS : PlusRootStarts X H.concrete)
    {x : Input D} {r : Record} {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root))
    {tT : PlusClosedText X Cp r} (hT : plusFoldText X H.concrete x = some ⟨r, tT⟩)
    (hD : kD.run x = (Record.discKeys' 𝐂 𝐊 (plusSeamCands X) r rotD root).map keyTok)
    (hlen : (Record.textKeys 𝐂 𝐊 (rotTextKeys 𝐂 r.program (r.exprLegs 𝐊)) r).length = tT.ps.length)
    {t : ℕ} (ht : t < (𝐋 x).length) :
    (c1NamesP' X H legPosP kD jsD capLegP q1L).run ((t, plusRunEntry' X H.concrete (plusSeamCands X) x ((𝐋 x)[t]'ht)), x) =
      (entryVarIds (entryVarCounts (plusSeamRootDisc X (Cp := Cp) r).family) ((𝐋 x)[t]'ht).2.1).map
          (c1VarIdxT (Record.textKeys 𝐂 𝐊 (rotTextKeys 𝐂 r.program (r.exprLegs 𝐊)) r)
            (Record.discKeys' 𝐂 𝐊 (plusSeamCands X) r rotD root) tT.ps.length) ++
        ((c1KeyQ1P' X H legPosP capLegP q1L).run
          ((t, plusRunEntry' X H.concrete (plusSeamCands X) x ((𝐋 x)[t]'ht)), x)).map Prod.snd := by
  have hE := plusRootRunOf_expand X H.concrete rotT rotD' s₁ hS hT
  rw [← plusSeamRootDisc_eq X H h] at hE
  have hΔ' := plusRunDisc'_at_run X H h
  rw [← plusSeamRootDisc_eq X H h] at hΔ'
  let tD : PlusDiscText X Cp r := ⟨plusSeamRootDisc X (Cp := Cp) r, _, _, hE⟩
  have hΔ : tD.IsRoot' (plusSeamCands X) root := hΔ'
  rw [c1NamesP'_run, c1EntJsTP_run X H jsD kD hjs rotD h tT tD hΔ hD hlen]
  rfl

set_option maxHeartbeats 4000000 in
/-- **The entries of the legs are labelled leaves carrying the letters of the caps** (Lemma 14.47): given the entries
of the leaves of the letters of caps (`hcapSpec`, the cap form of `c1Q1DescP_spec_cup`) and letters printed by `capLegP`
at the coordinates of the legs that are letters of caps of the text off the colour (`hcapL`), the entry of every leg is
a labelled leaf with the occurrence on its path, the variable at the start of its run, and the letter `0` of the leaf
at the occurrence is the letter printed. -/
theorem c1KeyFinal_legs'
    (hcapSpec : ∀ {x : Input D} {r : Record} {root : ℕ}, (H.concrete.pieces.run x).outcome = some (r, root) →
      ∀ {ℓ : ℕ × ℕ} {w : ℕ} {b : Bool} {a : Letter},
        (ℓ.1, CExpr.cap (w, b)) ∈ leavesFrom (runText X Cp r) 0 → w < (𝐂).n0 r.program →
        (portWordAt (runWs X Cp r) (w, b))[ℓ.2]? = some a → (𝐂).isColour a = false →
        ((c1Q1DescP X H.concrete).run (x, ℓ)).1.1 < (𝐃𝐠).nNodes ∧
          (𝐃𝐠).progNode ((c1Q1DescP X H.concrete).run (x, ℓ)).1.1 = .leaf ∧
          Record.LabelLeaf (Cat := 𝐂) (K := 𝐊) (r := r) ((c1Q1DescP X H.concrete).run (x, ℓ)).1.1 ∧
          ((c1Q1DescP X H.concrete).run (x, ℓ)).1.2 ∈ (𝐃𝐠).path ((c1Q1DescP X H.concrete).run (x, ℓ)).1.1 ∧
          Record.startVar 𝐂 𝐊 r ((c1Q1DescP X H.concrete).run (x, ℓ)).1.1 = ((c1Q1DescP X H.concrete).run (x, ℓ)).2 ∧
          blockLetter (runWs X Cp r) ((c1Q1DescP X H.concrete).run (x, ℓ)).1.1
            (Record.occOf 𝐂 𝐊 r ((c1Q1DescP X H.concrete).run (x, ℓ)).1.2) 0 = ℓ)
    {x : Input D} {r : Record} {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root))
    (y : 𝐉) (legPos : List ℕ)
    (hcapL : ∀ m ∈ legPos, ∃ (w : ℕ) (b : Bool) (a : Letter),
      ((capLegP.run (y, m)).1, CExpr.cap (w, b)) ∈ leavesFrom (runText X Cp r) 0 ∧ w < (𝐂).n0 r.program ∧
      (portWordAt (runWs X Cp r) (w, b))[(capLegP.run (y, m)).2]? = some a ∧ (𝐂).isColour a = false) :
    ∀ m ∈ legPos,
      let ℓ := capLegP.run (y, m)
      let e := (c1Q1DescP X H.concrete).run (x, ℓ)
      e.1.1 < (𝐃𝐠).nNodes ∧ (𝐃𝐠).progNode e.1.1 = .leaf ∧ Record.LabelLeaf (Cat := 𝐂) (K := 𝐊) (r := r) e.1.1 ∧
        e.1.2 ∈ (𝐃𝐠).path e.1.1 ∧ Record.startVar 𝐂 𝐊 r e.1.1 = e.2 ∧
        blockLetter (runWs X Cp r) e.1.1 (Record.occOf 𝐂 𝐊 r e.1.2) 0 = ℓ := by
  intro m hm
  obtain ⟨w, b, a, hcap, hwn, ha, hcol⟩ := hcapL m hm
  exact hcapSpec h hcap hwn ha hcol

end SymPlGH.Paper.Section14Record
