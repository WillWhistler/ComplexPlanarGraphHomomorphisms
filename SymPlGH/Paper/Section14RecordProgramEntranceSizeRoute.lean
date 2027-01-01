module

public import SymPlGH.Paper.Section14RecordProgramEntranceSize
public import SymPlGH.Paper.Section14RecordKitMachines
public import SymPlGH.Paper.Section14RecordKitFormOpsInst

/-!
# The fixed scalars of the entrance at the matrix of the datum (Lemma 14.21, proof of Lemma 14.23)

At the matrix of the datum the fixed scalars of the entrance with forms are indices of the fixed finite lists of the
kit: the scalars of the keys of the vertices and of the edges, of the products of two scales of transports and of the
inverses of the scales of the gather maps. So they lie below one bound that does not depend on the instance
(`routeEntrance_scalars`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14RecordKit

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.CopyPartition SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.Paper.WireSystemRoute SymPlGH.Decision.Even.Exist SymPlGH.Decision.Even.Open
  SymPlGH.Paper.Section14Record SymPlGH.Record SymPlGH.Source SymPlGH.Complexity.Structured
open scoped Classical

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q}
  {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
      D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
    {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)]
    [DecidableEq (ClassVariant D DL DR C)] (r : ℕ)

/-- The bound of the fixed scalars of the entrance at the matrix of the datum. -/
def entranceScalarBound : ℕ :=
  8 * (rotPairs X).length + 8 * (gatherScales X).length + 4 * (routeKeys X r).length + 16

theorem rotConst_lt_bound (R L : Option ℕ) (Q : Word) : rotConst X R L Q < entranceScalarBound X r := by
  have key : ∀ k, k ≤ (rotPairs X).length → 4 * (2 * k) + 3 < entranceScalarBound X r := by
    intro k hk; unfold entranceScalarBound; omega
  exact key _ List.idxOf_le_length

theorem gatherConst_lt_bound (R₁ L₁ R₂ L₂ : Option ℕ) : gatherConst X R₁ L₁ R₂ L₂ < entranceScalarBound X r := by
  have key : ∀ k, k ≤ (gatherScales X).length → 4 * (2 * k + 1) + 3 < entranceScalarBound X r := by
    intro k hk; unfold entranceScalarBound; omega
  exact key _ List.idxOf_le_length

theorem vscalar_lt_bound (k : ℕ) : (routeCodes X r).vscalar k < entranceScalarBound X r := by
  show (routeVscalarP X r).run k < _
  simp only [routeVscalarP, keyTableP, fixedFiniteValueTableProgram_run, List.getElem?_map]
  unfold entranceScalarBound
  rcases h : (List.range (routeKeys X r).length)[(List.range (routeKeys X r).length).idxOf k]? with _ | i
  · simp
  · have hi := List.mem_range.1 (List.mem_of_getElem? h)
    simp only [Option.map_some, Option.getD_some, keyScalarIdx]
    omega

theorem escalar_lt_bound : (routeCodes X r).escalar < entranceScalarBound X r := by
  show edgeScalar < _
  unfold edgeScalar entranceScalarBound
  omega

/-- **The fixed scalars of the entrance at the matrix of the datum** lie below `entranceScalarBound`, whatever the
instance, the weights, the base-vector forms of the boxes and the bank wires. -/
theorem routeEntrance_scalars {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D' : FramedProductData P R}
    (x : Input D') (wt : PublicExteriorSite (seedGraph x) → ℕ) (B : EntranceBoxData) (banks : List ℕ) :
    ∀ e ∈ (entranceWithForms (routeCodes X r) x wt (routeFormOps X r) B banks).exprs, ∀ c a,
      e = .scalar c a → c < entranceScalarBound X r :=
  entranceWithForms_scalars (routeCodes X r) x wt (routeFormOps X r) B banks
    (fun R L Q => rotConst_lt_bound X r R L Q) (fun R₁ L₁ R₂ L₂ => gatherConst_lt_bound X r R₁ L₁ R₂ L₂)
    (fun v => vscalar_lt_bound X r (wt v)) (escalar_lt_bound X r)

/-- **The fixed scalars of the records of the run at the matrix of the datum** lie below one bound, when the moves
write no fixed scalar beyond one. -/
theorem routeRun_scalars {decs : Bool → List ℕ} {PM : SymPlGH.Decision.Even.PlaneMaps (kit (routeBlocks X)).dim ℂ}
    {Pd : PlusData} {Cat : PlusCatalogue Pd} {mops : MoveKind → Record → ℕ → Option Record}
    (wt : (x : Input D) → PublicExteriorSite (seedGraph x) → ℕ) (B : EntranceBoxData) (banks : List ℕ)
    (hent : EntranceSpec D (recordKit X r) (kit (routeBlocks X)) (routeBlocks X).letters decs PM Cat
      fun x => entranceWithForms (routeCodes X r) x (wt x) (routeFormOps X r) B banks)
    (hm : ∀ kind, MoveSpec D (recordKit X r) (kit (routeBlocks X)) (routeBlocks X).letters decs PM kind (mops kind))
    (hentT : ∀ x, ExprsTgtShape (entranceWithForms (routeCodes X r) x (wt x) (routeFormOps X r) B banks).exprs)
    (hmp : ∀ kind, MoveSpecPlus Cat (recordKit X r) D (kit (routeBlocks X)) (routeBlocks X).letters decs PM kind
      (mops kind))
    (hd : ∀ kind, MoveSpecTgtShape D (recordKit X r) (kit (routeBlocks X)) (routeBlocks X).letters decs PM kind
      (mops kind))
    (hc : MovesClose D (recordKit X r) (kit (routeBlocks X)) (routeBlocks X).letters decs PM mops)
    (hs : ∀ kind, ∃ m, MoveSpecScalars D (recordKit X r) (kit (routeBlocks X)) (routeBlocks X).letters decs PM kind
      (mops kind) m) :
    ∃ M, ∀ x, ∀ r' ∈ (recordRun D (fun x => entranceWithForms (routeCodes X r) x (wt x) (routeFormOps X r) B banks)
      selectMove mops x).records, ∀ e ∈ r'.exprs, ∀ c a, e = .scalar c a → c < M :=
  entranceWithFormsRun_scalars (routeCodes X r) wt (routeFormOps X r) B banks hent hm hentT hmp hd hc hs
    (fun R L Q => rotConst_lt_bound X r R L Q) (fun R₁ L₁ R₂ L₂ => gatherConst_lt_bound X r R₁ L₁ R₂ L₂)
    (vscalar_lt_bound X r) (escalar_lt_bound X r)

end Route

end SymPlGH.Paper.Section14RecordKit
