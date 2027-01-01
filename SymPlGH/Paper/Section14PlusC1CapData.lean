module

public import SymPlGH.Paper.Section14PlusC1CapFold
public import SymPlGH.Paper.Section14PlusC1CupDataOutcome

/-!
# The further data programs of the rows of the parts of the pairings (Lemma 14.36)

The first items of a map of a rotated form are read from the table of the legs (`keyRotMapItemsP`, as
`keyRotItemsP` for a rotation). At the outcome of the run, the leaf program of the data of the rows of the cups gives
the leaves of the caps, and the first items program is right, at every marked node (`capData_outcome`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run)

variable {P : PlusData} {K : RecordKit}
  {I : Type} {eI : BitEncoding I} (recP : Program I Record eI recordData)
  (legsP : Program I (List (Option (List Item × List Item))) eI LAccB)

/-- First items of the target of the map of a rotated form at its cut, computed from the leg table. -/
def keyRotMapItemsP :
    Program (I × ℕ) (Option (List Item)) (prodBitEncoding eI NB) (optionBitEncoding ItemsB) :=
  let E := getDP (projectSecond eI NB) (exprsP (recP.comp (projectFirst eI NB))) (.cup 0)
  let leg := envLP (legsP.comp (projectFirst eI NB)) E 2
  let ws := programP (recP.comp (projectFirst eI NB))
  obindProgram (placeItemsP ws (numP E 3) leg) ([], []) ((optionSome ItemsB).comp srcE)

theorem keyRotMapItemsP_run (x : I) (i : ℕ) {tR tL j k : ℕ}
    (hE : (recP.run x).exprs[i]? = some (.rotMap tR tL j k))
    (hL : (legsP.run x).getD j none = (recP.run x).exprLegs K j) :
    (keyRotMapItemsP recP legsP).run (x, i) = Record.rotMapItems K (recP.run x) j k := by
  have hg : (recP.run x).exprs.getD i (.cup 0) = .rotMap tR tL j k := by
    simp only [List.getD_eq_getElem?_getD, hE, Option.getD_some]
  simp only [keyRotMapItemsP, obindProgram_run, placeItemsP_run, envLP_run, Program.comp_run, projectFirst_run,
    programP_run, getDP_run, projectSecond_run, exprsP_run, numP_run, hg, ENode.fields, List.getD_cons_zero,
    List.getD_cons_succ, hL, optionSome_run, Record.rotMapItems, Record.rotData]
  cases ((recP.run x).exprLegs K j).bind (fun la => splitItems (recP.run x).program k la.2) <;> rfl

end SymPlGH.Paper.Section14Composite

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.Section14Composite
open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute
  SymPlGH.Paper.Section14RecordKit
open SymPlGH.Record.Direct.CompileProg (NB BB PB TB)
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

/-- **The further data programs of the rows of the parts of the pairings are right at every marked node of the closed
record of every outcome of the run.** -/
theorem capData_outcome (hmc : S.pieces.MapCosts) :
    ∀ x r root, (S.pieces.run x).outcome = some (r, root) →
      ∀ i, i < r.exprs.length → keyMark r i = true →
        CapData 𝐂 𝐊 (plusRecP X S)
          (offAtP 𝐂𝐏 𝐊𝐏 (toTokensP (keyRunLegCP (Cp := Cp) X)) (plusRecP X S) (𝐊.arity + 1) 5)
          (keyRotMapItemsP (plusRecP X S) (discLegsP X S)) i x (r.exprs.getD i (.cup 0)) := by
  intro x r root h i hin hm
  have hr := plusRecP_run X S h
  obtain ⟨hc, -, -, -, hi, hp, -, -, -, -⟩ := S.pieces.outcome_spec h
  have hn := below_nodup_outcome X Cp.tagPeriod hi hc
  have he := plusRoot_outcome X Cp.tagPeriod hi hp hc
  have hL : (discLegsP X S).run x = legsFrom 𝐊 r.program [] r.exprs := by
    rw [Program.comp_run, hr]
    exact S.fullLegsP_outcome hmc h
  subst r
  have hE : ((plusRecP X S).run x).exprs[i]? = some (((plusRecP X S).run x).exprs.getD i (.cup 0)) := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hin]
  simp only [keyMark, decide_eq_true_eq] at hm
  have ho : ∀ p : List Step, p.length ≤ 5 →
      KOffOK 𝐂 𝐊 (offAtP 𝐂𝐏 𝐊𝐏 (toTokensP (keyRunLegCP (Cp := Cp) X)) (plusRecP X S) (𝐊.arity + 1) 5)
        ((plusRecP X S).run x) x i p := by
    intro p hp
    have hs' := plusAt_of_marked ((plusRecP X S).run x) _ hi he hm
    exact offAtP_xAt 𝐂𝐏 𝐊𝐏 (toTokensP (keyRunLegCP (Cp := Cp) X)) (plusRecP X S) 5 x hi hn
      (keyLegTokens_run 𝐂 𝐊 (keyRunLegCP (Cp := Cp) X) ((plusRecP X S).run x)
        (runLegP_run_stdLegS 𝐂 𝐊 𝐂𝐏 𝐊𝐏 (𝐂𝐏).letterOf 𝐊.arity (𝐂𝐏).letterOf_run _ hi.fixedArity)) hm hs' p hp
  generalize hEq : ((plusRecP X S).run x).exprs.getD i (.cup 0) = E at hE
  cases E with
  | close a n p => exact ho _ (by decide)
  | rotate a k => exact ho _ (by decide)
  | rotMap tR tL j k =>
      refine ⟨ho _ (by decide), keyRotMapItemsP_run (plusRecP X S) (discLegsP X S) x i hE ?_⟩
      rw [hL]
      rfl
  | _ => trivial

end SymPlGH.Paper.Section14Record
