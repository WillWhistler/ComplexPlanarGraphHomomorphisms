module

public import SymPlGH.Paper.Section14PlusDiscCOffCapP
public import SymPlGH.Paper.Section14PlusDiscFamilySeamConcrete
public import SymPlGH.Paper.Section14PlusTextDiscPrime
public import SymPlGH.Paper.Section14PlusDiscFamilyOffLeaf
public import SymPlGH.Paper.Section14CompositeRotationDiscSeamCands

/-!
# The coordinates of the disc of the root with seams at every outcome (proof of Lemma 14.36)

At every outcome of the run, the tokens of the symbolic disc with seams of the root and the lengths of the words of the
program of the expansion are printed by programs on the inputs (`coRootData_exists`); the symbolic disc spells the
disc of every closed text of the root with seams. So, for every program of a position, the coordinate `offAt` and the
number of labels `subArity` of the part of the term at the position in the expansion of the closed text are a program
(`coRootPos_spec`), and so are the coordinates `plusCapV` of the readers of every pairing of its family on a path
(`coRootCap_spec`).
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
open SymPlGH.Record.Direct.CoreProg (wordLens wordLensProgram wordLensProgram_run)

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
local notation "𝐑" => routeTyping X
local notation "𝐞𝐱" => concExtra X
local notation "𝐂" => (concreteCat X : PlusCatalogue (plusDataAt X (routeTyping X) (concExtra X)))
local notation "𝐊" => recordKit X Cp.tagPeriod
local notation "𝐂𝐏" => concreteCataloguePrograms X
local notation "𝐊𝐏" => datumKitPrograms X Cp.tagPeriod

variable (S : Section14Concrete X Cp)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 480000 in
/-- **The tokens of the symbolic disc with seams of the root and the lengths of the words of the program of the
expansion, as programs on the inputs**: at every outcome, for every closed text of the root with seams, the tokens are
those of a symbolic disc spelling its disc. -/
theorem coRootData_exists (hmc : S.pieces.MapCosts) :
    ∃ (toksP : Program (Input D) (List (DTok (plusDataAt X 𝐑 𝐞𝐱))) (InputBits D) (dtoksBits _))
      (lensP : Program (Input D) (List ℕ) (InputBits D) LNB),
      ∀ x r root, (S.pieces.run x).outcome = some (r, root) →
        ∀ tD : PlusDiscText X Cp r, tD.IsRoot' (plusSeamCands X) root →
          ∃ Δs, DRel 𝐂 r.program Δs tD.Δ ∧ toksP.run x = Disc.stoks 𝐂 r.program Δs ∧
            lensP.run x = wordLens (𝐂.plusProgram r.program) := by
  obtain ⟨toksP, htoks⟩ := discRootToksS_exists X S (plusSeamCands X) hmc
    (detTreeP 𝐂𝐏 𝐊𝐏 (discLegCP (Cp := Cp) X) (discLegCOf (Cp := Cp) X) (discLegCP_run X))
    (fun i t w ts c m hc hb hm => detTreeP_run 𝐂𝐏 𝐊𝐏 (discLegCP (Cp := Cp) X)
      (discLegCOf (Cp := Cp) X) (discLegCP_run X) i t w ts c hc hb m hm)
  refine ⟨toksP, wordLensProgram.comp (plusDiscWsP X S), ?_⟩
  intro x r root h tD hroot
  obtain ⟨Δs, hΔs, hDR⟩ := sDiscAtS_of_discAt' X S (plusSeamCands X) h hroot
  exact ⟨Δs, hDR, htoks x r root h Δs hΔs, by rw [Program.comp_run, plusDiscWsP_run X S h, wordLensProgram_run]⟩

variable {I : Type} {eI : BitEncoding I}

/-- **The coordinate and the number of labels of the part at a position of the term of the closed text of the root
with seams**, as a program, from programs of the tokens and the lengths of `coRootData_exists`, of the inputs and of a
position: at a position of a part, `offAt` and `subArity` of the expansion of the closed text; nothing elsewhere. -/
theorem coRootPos_spec (toksP : Program (Input D) (List (DTok (plusDataAt X 𝐑 𝐞𝐱))) (InputBits D) (dtoksBits _))
    (lensP : Program (Input D) (List ℕ) (InputBits D) LNB) (inP : Program I (Input D) eI (InputBits D))
    (pathP : Program I (List Step) eI stepsBits) (y : I) {r : Record} (tD : PlusDiscText X Cp r) {Δs : SDisc _}
    (hDR : DRel 𝐂 r.program Δs tD.Δ) (ht : toksP.run (inP.run y) = Disc.stoks 𝐂 r.program Δs)
    (hl : lensP.run (inP.run y) = wordLens (𝐂.plusProgram r.program)) :
    (coSPosP (lensP.comp inP) (toksP.comp inP) pathP).run y =
      ((tD.Δ.term (plusKinds 𝐂 r.program)).sub (pathP.run y)).map fun _ =>
        (offAt tD.E (pathP.run y), subArity tD.E (pathP.run y)) :=
  coSPosP_run (lensP.comp inP) (toksP.comp inP) y
    (coLW_valid X 𝐑 𝐞𝐱 (𝐂.plusProgram r.program))
    (plusCatalogue_wordsListed X (routeBlocks X) (routeBanks X) r.program) hDR tD.hE
    (by rw [Program.comp_run, hl]) (by rw [Program.comp_run, ht]) pathP

/-- **The coordinates of the readers of every pairing of the family of the closed text of the root with seams on a
path**, as programs on `(y, ℓ)` and `((y, ℓ), i)`. -/
theorem coRootCap_spec (toksP : Program (Input D) (List (DTok (plusDataAt X 𝐑 𝐞𝐱))) (InputBits D) (dtoksBits _))
    (lensP : Program (Input D) (List ℕ) (InputBits D) LNB) (inP : Program I (Input D) eI (InputBits D))
    (pathP : Program I (List Step) eI stepsBits)
    (hdual : ∀ a, (plusDataAt X 𝐑 𝐞𝐱).X.letterOf (dualLetter a) =
      (plusDataAt X 𝐑 𝐞𝐱).R.dual ((plusDataAt X 𝐑 𝐞𝐱).X.letterOf a))
    (y : I) {r : Record} (tD : PlusDiscText X Cp r) {Δs : SDisc _}
    (hDR : DRel 𝐂 r.program Δs tD.Δ) (ht : toksP.run (inP.run y) = Disc.stoks 𝐂 r.program Δs)
    (hl : lensP.run (inP.run y) = wordLens (𝐂.plusProgram r.program))
    {qp : List Step} {dd : Disc Letter (Section14Composite.Piece (plusDataAt X 𝐑 𝐞𝐱))} {Lw Y Rw : Word}
    {a : Section14Composite.Piece (plusDataAt X 𝐑 𝐞𝐱)} (hq : (.pairing dd Lw Y Rw a, qp) ∈ tD.Δ.family)
    (hp : qp <+: pathP.run y) :
    (capLenP (lensP.comp inP) (toksP.comp inP) pathP).run (y, qp.length) =
        (plusCapV 𝐂 r.program hdual tD.E qp (.pairing dd Lw Y Rw a)).length ∧
      ∀ i < (plusCapV 𝐂 r.program hdual tD.E qp (.pairing dd Lw Y Rw a)).length,
        (capVP (lensP.comp inP) (toksP.comp inP) pathP).run ((y, qp.length), i) =
          (plusCapV 𝐂 r.program hdual tD.E qp (.pairing dd Lw Y Rw a)).getD i 0 :=
  capVP_spec (lensP.comp inP) (toksP.comp inP) pathP hdual y
    (coLW_valid X 𝐑 𝐞𝐱 (𝐂.plusProgram r.program))
    (plusCatalogue_wordsListed X (routeBlocks X) (routeBanks X) r.program) hDR tD.hE
    (by rw [Program.comp_run, hl]) (by rw [Program.comp_run, ht]) hq hp

end SymPlGH.Paper.Section14Record
