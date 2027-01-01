module

public import SymPlGH.Paper.Section14PlusC1PairIdxD
public import SymPlGH.Paper.Section14PlusC1LegPosProg
public import SymPlGH.Paper.Section14PlusLegFvRoot
public import SymPlGH.Paper.Section14PlusC1EntryInputs
public import SymPlGH.Paper.Section14PlusDiscFamilyVarRoot
public import SymPlGH.Paper.Section14PlusC1Q1Final

/-!
# The pair indices of the legs of an entry of Rule 1, as a program (proof of Lemma 14.36)

At an entry of Rule 1 of the list at the root with seams, the program `c1LegTiP` prints, at every position of a leg of the
arrangement code of its body (`c1LegPosE`, in their order), the pair index (`c1PairIdxDP`) of the coordinate of the
front of the entry at that position (`plusKeyFrontVars`): `c1LegTiP_run`. The programs it is built from exist at once
(`c1EntryTi_exists`), with the facts that give the pair index its meaning (`c1PairIdxDP_spec`).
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
  (lamC : Program (Input D × ℕ) (CExpr (plusRD X (routeTyping X) (concExtra X)).signature)
    (prodBitEncoding (InputBits D) NB) compressBits)
  (csP : Program (Input D) (List (List Step × ℕ)) (InputBits D) (listBitEncoding (prodBitEncoding stepsBits NB)))
  (posP : Program (Input D × ℕ) (List Step) (prodBitEncoding (InputBits D) NB) stepsBits)
  (kD : Program (Input D) (List CToken) (InputBits D) TB)
  (fP : Program (Input D × ℕ) ℕ (prodBitEncoding (InputBits D) NB) NB)

/-- The input and the index of an entry. -/
def c1EntXTP : Program 𝐉 (Input D × ℕ) 𝐈𝐁 (prodBitEncoding (InputBits D) NB) :=
  (projectSecond _ (InputBits D)).fanout ((projectFirst NB _).comp (projectFirst _ (InputBits D)))

/-- **The pair indices of the legs of an entry of Rule 1**, as a program: at every position of a leg printed by
`legPosP`, the pair index of the coordinate of the front there (`legFvRootP`). -/
def c1LegTiP : Program 𝐉 (List ℕ) 𝐈𝐁 (listBitEncoding NB) :=
  mapWithProgram (legPosP.comp (c1EntXTP X))
    ((c1PairIdxDP X H (legFvRootToksP X H) (legFvRootLensP X H) lamC csP posP kD fP).comp
      (((projectSecond _ (InputBits D)).comp (projectSecond NB 𝐈𝐁)).fanout
        ((legFvRootP X H).comp ((projectSecond NB 𝐈𝐁).fanout (projectFirst NB 𝐈𝐁)))))

set_option maxHeartbeats 4000000 in
/-- **The program prints the pair indices of the legs of an entry of Rule 1**: at an entry `(local pt lam b)` of the
list at the root with seams, the pair index of the coordinate of the front at every position of a leg of the
arrangement code of `b`, in their order. -/
theorem c1LegTiP_run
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
    (c1LegTiP X H legPosP lamC csP posP kD fP).run ((t, plusRunEntry' X H.concrete (plusSeamCands X) x ((𝐋 x)[t]'ht)), x) =
      (c1LegPosE (arrBodyItems 𝐂 r.program (plusX X (routeTyping X) (concExtra X)).letterOf b) [[]]).map fun m =>
        (c1PairIdxDP X H (legFvRootToksP X H) (legFvRootLensP X H) lamC csP posP kD fP).run
          (x, (plusKeyFrontVars X r (plusRootRunOf X H.concrete rotT rotD s₁ hS x r tT).tD.E (plusRunLeaf X)
            (plusSeamRootDisc X (Cp := Cp) r) ((𝐋 x)[t]'ht).2.1).getD m 0) := by
  simp only [c1LegTiP, mapWithProgram_run, Program.comp_run, c1EntXTP, Program.fanout_run, projectFirst_run,
    projectSecond_run]
  rw [hlp x r root h t ht pt lam b hδ]
  refine List.map_congr_left fun m hm => ?_
  rw [legFvRootP_run_legs X H rotT rotD s₁ hS h hT ht hδ m hm]

set_option maxHeartbeats 4000000 in
/-- **The programs of the pair indices of the legs exist** (proof of Lemma 14.36): the positions of the legs of the
entries (`legPosP`), the local tensors (`lamC`), the numbers of the variables of the entries (`csP`) and the positions
of the entries of the family (`posP`) of the disc with seams of the root. -/
theorem c1EntryTi_exists :
    ∃ (legPosP : Program (Input D × ℕ) (List ℕ) (prodBitEncoding (InputBits D) NB) (listBitEncoding NB))
      (lamC : Program (Input D × ℕ) (CExpr (plusRD X (routeTyping X) (concExtra X)).signature)
        (prodBitEncoding (InputBits D) NB) compressBits)
      (csP : Program (Input D) (List (List Step × ℕ)) (InputBits D) (listBitEncoding (prodBitEncoding stepsBits NB)))
      (posP : Program (Input D × ℕ) (List Step) (prodBitEncoding (InputBits D) NB) stepsBits),
      (∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
        ∀ t (ht : t < (𝐋 x).length), ∀ (p : Word) (lam : Option (Term Letter 𝐀)) (b : Body Letter 𝐀),
          ((𝐋 x)[t]'ht).1 = .local p lam b →
          legPosP.run (x, t) =
            c1LegPosE (arrBodyItems 𝐂 r.program (plusX X (routeTyping X) (concExtra X)).letterOf b) [[]]) ∧
      ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
        ∀ tD : PlusDiscText X Cp r, tD.IsRoot' (plusSeamCands X) root →
          (∃ Δs, DRel 𝐂 r.program Δs tD.Δ ∧ (legFvRootToksP X H).run x = Disc.stoks 𝐂 r.program Δs ∧
            (legFvRootLensP X H).run x = wordLens (𝐂.plusProgram r.program)) ∧
          (∀ {t : ℕ} {u : Word} {l : Term Letter 𝐀} {b : Body Letter 𝐀} {p : List Step},
            tD.Δ.family[t]? = some (Disc.local u (some l) b, p) → lamC.run (x, t) = flatten 𝐂 r.program l) ∧
          csP.run x = entryVarCounts tD.Δ.family ∧
          ∀ {t : ℕ} {e : Disc Letter 𝐀 × List Step}, tD.Δ.family[t]? = some e → posP.run (x, t) = e.2 := by
  obtain ⟨legPosP, hlp⟩ := c1EntryLegPos_exists X H
  obtain ⟨lamC, hlam⟩ := c1EntryLam_exists X H
  obtain ⟨cs, ks, -, hc⟩ := discVarPrograms_exists X H
  obtain ⟨posP, hpos⟩ := c1PosP_exists X H
  refine ⟨legPosP, lamC, cs, posP, hlp, fun x r root h tD hΔ => ⟨legFvRootData_spec X H h tD hΔ, ?_,
    (hc x r root h tD hΔ).1, fun {t} {e} he => hpos x r root h tD hΔ he⟩⟩
  intro t u l b p hft
  obtain ⟨a, b', el, qs, hl, -, -, -⟩ := c1LocalWindow_root X H h tD hΔ (List.mem_of_getElem? hft)
  exact hlam x r root h tD hΔ hft hl

end SymPlGH.Paper.Section14Record
