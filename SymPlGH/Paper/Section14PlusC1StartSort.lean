module
public import SymPlGH.Paper.Section14PlusC1LegDesc
public import SymPlGH.Paper.Section14PlusTableRead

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

local notation "𝐗" => plusX X (routeTyping X) (concExtra X)
local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))

private theorem c1_start_kind_zero {K : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum K}
    {G : Type} [Group G] {n : ℕ} {S : CouponSignature n} (U : LiftedLetters R n G)
    {u v : List (Fin n)} (e : Expr S u v) :
    (U.liftKinds 1 e).getD 0 .unit = .perm := by
  cases e <;> rfl

/-- A kind index specifies the start sort of a reader, with the given default at a permutation. -/
def c1StartKindSort (s₀ : (𝐓𝐃).sorts) (k : Fin ((𝐓𝐃).letters + 1)) : (𝐓𝐃).sorts :=
  match Expr.kindShape k with
  | .reader b => (𝐓𝐃).letterSort b
  | _ => s₀

/-- Read the start sort from the list of kinds at the lifts of the variables of the original text. -/
def c1StartSortP (s₀ : (𝐓𝐃).sorts) :
    Program (Input D × ℕ) (𝐓𝐃).sorts (prodBitEncoding (InputBits D) NB) (finTypeBits _) :=
  (ofFiniteDomain (finBitEncoding _) (finTypeBits _) (c1StartKindSort X s₀)).comp
    (EvenProg.getDP (projectSecond (InputBits D) NB)
      ((plusKDP X H.concrete).comp (projectFirst (InputBits D) NB)) 0)

/-- Out-of-range queries also agree because coordinate zero is the top permutation. -/
theorem c1StartSortP_run (s₀ : (𝐓𝐃).sorts) {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root)) (tT : PlusClosedText X Cp r) (v : ℕ) :
    (c1StartSortP X H s₀).run (x, v) = c1StartSort X tT s₀ v := by
  rw [c1StartSortP, Program.comp_run, ofFiniteDomain_run, EvenProg.getDP_run, Program.comp_run,
    projectFirst_run, projectSecond_run, plusKDP_run X H.concrete x r root h tT.hE]
  unfold c1StartKindSort c1StartSort
  by_cases hv : v < tT.ps.length
  · have hlt : tT.ps.getD v 0 < ((𝐓𝐋𝐔).liftKinds 1 tT.E).length := by
      rw [(𝐓𝐋𝐔).length_liftKinds 1 tT.E, List.getD_eq_getElem _ _ hv]
      exact (CExpr.expandVars_spec (𝐗) (runWs X Cp r) _ tT.hE).2 _ (List.getElem_mem hv)
    rw [List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using hv), List.getElem_ofFn,
      (𝐓𝐋𝐔).kindShape_kindIndex_liftKindAt, List.getD_eq_getElem _ _ hlt]
    simp only [LiftedLetters.liftKindAt, List.get_eq_getElem, Fin.val_cast,
      List.getD_eq_getElem _ _ hv]
    rfl
  · have he : tT.ps.getD v 0 = 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_gt hv)]
      rfl
    rw [he, c1_start_kind_zero (𝐓𝐋𝐔) tT.E, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_right hv]
    rfl

end SymPlGH.Paper.Section14Record
