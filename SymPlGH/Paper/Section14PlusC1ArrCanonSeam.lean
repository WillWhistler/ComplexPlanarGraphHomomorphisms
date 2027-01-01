module

public import SymPlGH.Paper.Section14PlusC1SeamConcrete
public import SymPlGH.Paper.Section14PlusC1ArrCanonProg

/-!
# The shortened arrangement code of a key of Rule 1 at the root with seams, as a program (Lemma 14.36)

At an outcome, at a row of the list at the root with seams whose disc is a construction (C1), with or without a local
tensor in its port, the items of the arrangement of its body with its fronts shortened (`arrCanon`), cut at `N`
letters and `Dn` items, are printed by one program of the input and the row (`c1ArrItemsPSC_exists`): the machine of
`arrItemsPC` over the tokens of the body, with the permutations of the strings read off the table of the permutations
of the oriented words of the expansion (`rOffPermP`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.StepsDiscs SymPlGH.Paper.Section14Composite
open Matrix SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Paper.StepsDirections SymPlGH.Paper.MovingNames
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (NB BB PB TB windowsProgram windowsProgram_run)
open SymPlGH SymPlGH.Core
open SymPlGH.Paper.Decorations SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute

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
local notation "𝐏" => plusDataAt X 𝐑 𝐞𝐱
local notation "𝐬𝐜" => plusSeamCands X
/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X 𝐑 𝐞𝐱) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X 𝐑 𝐞𝐱)
/-- The readers of the letters of the datum of the expansion. -/
local notation "𝐫𝐝" => fun a => (plusRD X 𝐑 𝐞𝐱).readerCount a
/-- The readers of the typed letters at the lifts. -/
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X 𝐑 𝐞𝐱 (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) l a
/-- The coupon matrices of the expansion with mirrors. -/
local notation "𝐦𝐌" => routeMatM (plusCore X 𝐑 𝐞𝐱) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)
/-- The number of the label codes. -/
local notation "𝐝𝐋" => textLabelCount (plusTDatum X 𝐑 𝐞𝐱)



variable {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1280000 in
/-- **The cut items of the arrangement of the body of a key of Rule 1 at the root with seams, with the fronts
shortened, as a program** of the input and the row of the key in the list at the root with seams (Lemma 14.36): at an
outcome, at a row whose disc is a construction (C1) with or without a local tensor in its port, the items of the
arrangement of its body with every front replaced by a shortest word with its permutation, cut at `N` letters and `Dn`
items. -/
theorem c1ArrItemsPSC_exists (N Dn : ℕ) :
    ∃ P : Program (Input D × ℕ) (ArrBItems (𝐏).R.letters N Dn) (prodBitEncoding (InputBits D) NB)
        (arrItemsBits (𝐏).R.letters N Dn),
      ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
        ∀ t (ht : t < (plusRunList' X H.concrete 𝐬𝐜 x).length),
          ∀ (p : Word) (lam : Option (Term Letter (SymPlGH.Paper.Section14Composite.Piece 𝐏)))
            (b : Body Letter (SymPlGH.Paper.Section14Composite.Piece 𝐏)),
            (plusRunList' X H.concrete 𝐬𝐜 x)[t].1 = .local p lam b →
            P.run (x, t) = itemsClip (arrCanon (𝐓𝐋𝐔).σ (arrBodyItems 𝐂 r.program (𝐏).X.letterOf b, [[]])).1 := by
  obtain ⟨toksP, htoks⟩ := discRootToksS_exists X H.concrete 𝐬𝐜 H.mapCosts
    (detTreeP 𝐂𝐏 𝐊𝐏 (discLegCP (Cp := Cp) X) (discLegCOf (Cp := Cp) X) (discLegCP_run X))
    (fun i t w ts c m hc hb hm => detTreeP_run 𝐂𝐏 𝐊𝐏 (discLegCP (Cp := Cp) X)
      (discLegCOf (Cp := Cp) X) (discLegCP_run X) i t w ts c hc hb m hm)
  obtain ⟨jp, hj⟩ := plusFamilyRowPS_exists X H
  refine ⟨arrItemsPC (𝐏).R.letters N Dn (𝐓𝐋𝐔).σ (𝐂𝐏).letterOf
    (fun d => rOffPermP (𝐓𝐋𝐔) (𝐏).X (𝐂𝐏).letterOf (𝐂𝐏).letterOf_run d)
    (c1BodyToksAP (toksP.comp (projectFirst _ _)) jp)
    ((windowsProgram N).comp ((plusDiscWsP X H.concrete).comp (projectFirst _ _)))
    ((plusDiscWsP X H.concrete).comp (projectFirst _ _)), ?_⟩
  intro x r root h t ht p lam b hb
  obtain ⟨Δs, hΔs, hDR⟩ := sDiscAtS_of_discAt' X H.concrete 𝐬𝐜 h (plusRunDisc'_at_run X H h)
  have hfam := hj x r root h t ht
  rw [hb] at hfam
  exact c1ArrItemsPC_run (𝐓𝐋𝐔).σ 𝐂 r.program (𝐂𝐏).letterOf
    (fun d => rOffPermP (𝐓𝐋𝐔) (𝐏).X (𝐂𝐏).letterOf (𝐂𝐏).letterOf_run d)
    ((windowsProgram N).comp ((plusDiscWsP X H.concrete).comp (projectFirst _ _)))
    ((plusDiscWsP X H.concrete).comp (projectFirst _ _)) (toksP.comp (projectFirst _ _)) jp (𝐏).X.letterOf
    (𝐂𝐏).letterOf_run (fun d ws' s => rOffPermP_run (𝐓𝐋𝐔) (𝐏).X (𝐂𝐏).letterOf (𝐂𝐏).letterOf_run d ws' s) (x, t)
    (by rw [Program.comp_run, Program.comp_run, projectFirst_run, plusDiscWsP_run X H.concrete h, windowsProgram_run])
    (by rw [Program.comp_run, projectFirst_run, plusDiscWsP_run X H.concrete h])
    hDR (by rw [Program.comp_run, projectFirst_run]; exact htoks x r root h Δs hΔs) rfl hfam

end SymPlGH.Paper.Section14Record
