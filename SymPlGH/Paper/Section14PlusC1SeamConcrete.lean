module

public import SymPlGH.Paper.Section14PlusDiscSeamFamily
public import SymPlGH.Paper.Section14PlusC1ArrConcrete
public import SymPlGH.Paper.Section14PlusC1BankConcrete

/-!
# The arrangement code and the nodes of the local tensor of a key of Rule 1 at the root with seams (Lemma 14.36)

At an outcome, at a row of the list at the root with seams whose disc is a construction (C1) with a local tensor in its
port, the cut items of the arrangement of its body are printed by one program of the input and the row
(`c1ArrItemsPS_exists`); at a disc of the family of the disc with seams of the root, the nodes of the local tensor in
its port are printed by one program (`c1NodesPS_exists`).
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



open SymPlGH.Record.Direct.CoreProg (inProgram inProgram_run)


open SymPlGH.Record.Direct.CoreProg (inProgram inProgram_run)

variable {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 640000 in
/-- **The cut items of the arrangement of the body of a key of Rule 1 at the root with seams, as a program** of the input and the row of the
key in the list at the root with seams (Lemma 14.36): at an outcome, at a row whose disc is a construction (C1) with a local tensor
in its port, with no words at the discs and the legs, the items of the arrangement of its body cut at `N` letters and
`Dn` items. -/
theorem c1ArrItemsPS_exists (N Dn : ℕ) :
    ∃ P : Program (Input D × ℕ) (ArrBItems (𝐏).R.letters N Dn) (prodBitEncoding (InputBits D) NB)
        (arrItemsBits (𝐏).R.letters N Dn),
      ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
        ∀ t (ht : t < (plusRunList' X H.concrete 𝐬𝐜 x).length),
          ∀ (p : Word) (l : Term Letter (SymPlGH.Paper.Section14Composite.Piece 𝐏)) (b : Body Letter (SymPlGH.Paper.Section14Composite.Piece 𝐏)),
            (plusRunList' X H.concrete 𝐬𝐜 x)[t].1 = .local p (some l) b →
            P.run (x, t) = itemsClip (arrBodyItems 𝐂 r.program (𝐏).X.letterOf b) := by
  obtain ⟨toksP, htoks⟩ := discRootToksS_exists X H.concrete 𝐬𝐜 H.mapCosts
    (detTreeP 𝐂𝐏 𝐊𝐏 (discLegCP (Cp := Cp) X) (discLegCOf (Cp := Cp) X) (discLegCP_run X))
    (fun i t w ts c m hc hb hm => detTreeP_run 𝐂𝐏 𝐊𝐏 (discLegCP (Cp := Cp) X)
      (discLegCOf (Cp := Cp) X) (discLegCP_run X) i t w ts c hc hb m hm)
  obtain ⟨jp, hj⟩ := plusFamilyRowPS_exists X H
  refine ⟨arrItemsP (𝐏).R.letters N Dn (𝐂𝐏).letterOf (c1BodyToksP (toksP.comp (projectFirst _ _)) jp)
    ((windowsProgram N).comp ((plusDiscWsP X H.concrete).comp (projectFirst _ _))), ?_⟩
  intro x r root h t ht p l b hb
  obtain ⟨Δs, hΔs, hDR⟩ := sDiscAtS_of_discAt' X H.concrete 𝐬𝐜 h (plusRunDisc'_at_run X H h)
  have hfam := hj x r root h t ht
  rw [hb] at hfam
  exact c1ArrItemsP_run 𝐂 r.program (toksP.comp (projectFirst _ _)) jp (𝐂𝐏).letterOf
    ((windowsProgram N).comp ((plusDiscWsP X H.concrete).comp (projectFirst _ _))) (𝐏).X.letterOf
    (𝐂𝐏).letterOf_run (x, t) (by
      rw [Program.comp_run, Program.comp_run, projectFirst_run, plusDiscWsP_run X H.concrete h, windowsProgram_run])
    hDR (by rw [Program.comp_run, projectFirst_run]; exact htoks x r root h Δs hΔs) rfl hfam

set_option maxHeartbeats 4000000 in
/-- **The nodes of the local tensor in the port of a disc (C1) of the family of the disc with seams of the root, as a program**
(Lemma 14.36): at a disc whose expansion has strings of at most `N` letters, the nodes in prefix order of the expansion
of its local tensor, every node of which has words of at most `plusBndN X N` letters. -/
theorem c1NodesPS_exists (N : ℕ) :
    ∃ P : Program (Input D × ℕ) (List (NTok (plusRD X 𝐑 𝐞𝐱).letters (plusRD X 𝐑 𝐞𝐱).signature.coupons (plusBndN X N)))
        (prodBitEncoding (InputBits D) NB) (listBitEncoding (ntokBits (plusBndN X N) (S₀ := (plusRD X 𝐑 𝐞𝐱).signature))),
      ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
        ∀ Δ, Record.discAt' 𝐂 (Record.discLeg 𝐂 𝐊 r) 𝐬𝐜 𝐊 r root = some Δ →
          ∀ (t : ℕ) (δ : Disc Letter (SymPlGH.Paper.Section14Composite.Piece (plusDataAt X 𝐑 𝐞𝐱))) (pos : List Step),
            Δ.family[t]? = some (δ, pos) →
            ∀ (p : Word) (l : Term Letter (SymPlGH.Paper.Section14Composite.Piece (plusDataAt X 𝐑 𝐞𝐱)))
              (b : Body Letter (SymPlGH.Paper.Section14Composite.Piece (plusDataAt X 𝐑 𝐞𝐱))),
              δ = .local p (some l) b →
              ∀ {u w : List (Fin (plusRD X 𝐑 𝐞𝐱).letters)} (eΛ : OExpr (plusRD X 𝐑 𝐞𝐱).signature u w) (pΛ : List ℕ),
                CExpr.expandVars (plusX X 𝐑 𝐞𝐱) (𝐂.plusProgram r.program) (flatten 𝐂 r.program l) =
                  some (⟨u, w, eΛ⟩, pΛ) → u.length ≤ N → w.length ≤ N →
                P.run (x, t) = preN (plusBndN X N) eΛ ∧ Narrow (plusBndN X N) eΛ := by
  classical
  obtain ⟨lamC, hlamC⟩ := discLamCS_exists X H.concrete H.mapCosts
    (detTreeP (concreteCataloguePrograms X) (datumKitPrograms X Cp.tagPeriod) (discLegCP (Cp := Cp) X)
      (discLegCOf (Cp := Cp) X) (discLegCP_run X))
    (fun i t w ts c m hc hb hm => detTreeP_run (concreteCataloguePrograms X) (datumKitPrograms X Cp.tagPeriod)
      (discLegCP (Cp := Cp) X) (discLegCOf (Cp := Cp) X) (discLegCP_run X) i t w ts c hc hb m hm) N
  let N' := plusBndN X N
  let B := plusBndM X N
  let Ls := catLs 𝐂
  let keyP := (localKeyP Ls B (plusTrLabel X 𝐑) (S := (plusRD X 𝐑 𝐞𝐱).signature)).comp
    (((plusDiscWsP X H.concrete).comp (projectFirst (InputBits D) NB)).fanout lamC)
  refine ⟨(preKeyP Ls B (plusTrLabel X 𝐑) N' (plusX X 𝐑 𝐞𝐱)).comp keyP, ?_⟩
  intro x r root hout Δ hΔ t δ pos hfam p l b hδ u w eΛ pΛ hexp hu hw
  obtain ⟨hports, hn⟩ := plusEntry_narrowS X H.concrete N x r root hout Δ hΔ t δ pos hfam p l b hδ eΛ pΛ hexp hu hw
  have hc := hlamC x r root hout Δ hΔ t δ pos hfam p l b hδ eΛ pΛ hexp hu hw
  have hws := plusDiscWsP_run X H.concrete hout
  have htab : ∀ l u v, l ≠ plusTrLabel X 𝐑 → (plusX X 𝐑 𝐞𝐱).table l u v = none := fun l u v hl => by
    show plusTableT X 𝐑 𝐞𝐱 l u v = none
    simp [plusTableT, hl]
  refine ⟨?_, hn⟩
  simp only [keyP, Program.comp_run, Program.fanout_run, projectFirst_run, localKeyP_run, hc, hws]
  exact preKeyP_localKey Ls B (plusTrLabel X 𝐑) N' (plusX X 𝐑 𝐞𝐱) htab _ _ hexp hports

end SymPlGH.Paper.Section14Record
