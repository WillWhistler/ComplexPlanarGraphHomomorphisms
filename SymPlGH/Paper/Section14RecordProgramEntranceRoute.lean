module

public import SymPlGH.Paper.Section14RecordProgramGather
public import SymPlGH.Paper.Section14RecordProgramFormsRecord
public import SymPlGH.Paper.Section14RecordProgramFormsRoute
public import SymPlGH.Paper.Section14RecordAssemblyConcrete

/-!
# The machine of the entrance at the matrix of the datum (Lemma 14.21, proof of Lemma 14.23)

At the matrix of the datum the bank wires of the boxes of the entrance are fixed finite tables over the key indices
and over the shores and grades (`concreteBoxMachines`). With the machines of the codes (`routeEntranceMachines`),
of the rotations (`rotWireP`, `rotConstP`), of the gather maps (`gatherRP`, `gatherLP`, `gatherTagP`,
`gatherConstP`) and of the wires (`wireP`) they make the machines of the entrance with forms
(`routeFormMachines`). The weight code of the machines gives the weights of the vertices (`siteWeight_routeWeight`),
so the machine of the entrance with forms writes the record of the entrance at the matrix of the datum
(`concreteEntranceP`, `concreteEntranceP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14RecordKit

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.CopyPartition SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.Paper.WireSystemRoute SymPlGH.Decision.Even.Exist SymPlGH.Decision.Even.Open
  SymPlGH.Paper.Section14Record SymPlGH.Complexity SymPlGH.Complexity.Structured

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

/-! ## The boxes -/

/-- The bank wires of the box `w_f` of a key. -/
def vboxOf (p : Bool × List ℕ × ℕ) : Option ℕ × Option ℕ :=
  if h : (routeKeyState X r p).1 < (routeEnt X).fieldCount p.1 then
    ((recordKit_vboxMap X r _ h).choose, (recordKit_vboxMap X r _ h).choose_spec.choose)
  else (none, none)

theorem vboxBanks_eq_vboxOf (k : ℕ) : vboxBanks X r k = vboxOf X r (keyAt X r k) := by
  unfold vboxBanks vboxOf keyStateIdx
  rfl

theorem vboxBanks_congr {k k' : ℕ} (h : keyAt X r k = keyAt X r k') : vboxBanks X r k = vboxBanks X r k' := by
  rw [vboxBanks_eq_vboxOf, vboxBanks_eq_vboxOf, h]

theorem vboxBanks_of_ge {k : ℕ} (hk : (routeKeys X r).length ≤ k) :
    vboxBanks X r k = vboxBanks X r (routeKeys X r).length := by
  refine vboxBanks_congr X r ?_
  unfold keyAt
  rw [List.getD_eq_default _ _ hk, List.getD_eq_default _ _ le_rfl]

/-- The bank wire of a side of the box `w_f` of a key index, by a table. -/
def vboxBankP (side : Bool) : Program ℕ (Option ℕ) NB optNB :=
  fixedFiniteValueTableProgram NB optNB (List.range (routeKeys X r).length)
    (fun k => if side then (vboxBanks X r k).1 else (vboxBanks X r k).2)
    (if side then (vboxBanks X r (routeKeys X r).length).1 else (vboxBanks X r (routeKeys X r).length).2)

theorem vboxBankP_run (side : Bool) (k : ℕ) :
    (vboxBankP X r side).run k = if side then (vboxBanks X r k).1 else (vboxBanks X r k).2 := by
  refine fixedTable_run _ _ _ _ _ (fun k' hk' => ?_) k
  rw [vboxBanks_of_ge X r (by simpa using hk')]

/-- The shore and the corner of a split box. -/
def shoreCornerP : Program (Bool × ℕ × ℕ) (Bool × ℕ) bnnBits (prodBitEncoding BB NB) :=
  (projectFirst BB _).fanout ((projectSecond NB NB).comp (projectSecond BB _))

/-- The bank wire of a side of the split box of a corner, by a table. -/
def splitBankP (side : Bool) : Program (Bool × ℕ × ℕ) (Option ℕ) bnnBits optNB :=
  (fixedFiniteValueTableProgram (prodBitEncoding BB NB) optNB (shoreGrades X)
    (fun p => if side then (splitBanks X r p.1 p.2).1 else (splitBanks X r p.1 p.2).2) none).comp
    ((shoreGradeP X).comp shoreCornerP)

theorem splitBankP_run (side s : Bool) (m j : ℕ) :
    (splitBankP X r side).run (s, m, j) =
      if side then (splitBanks X r s (gradeOf (routeEnt X).N j)).1
      else (splitBanks X r s (gradeOf (routeEnt X).N j)).2 := by
  have e : ((shoreGradeP X).comp shoreCornerP).run (s, m, j) = (s, gradeOf (routeEnt X).N j) := by
    simp only [Program.comp_run, shoreCornerP, Program.fanout_run, projectFirst_run,
      projectSecond_run, shoreGradeP_run]
  simp only [splitBankP, Program.comp_run] at e ⊢
  rw [e]
  exact fixedFiniteValueTableProgram_mem _ _ _ _ _ _ (mem_shoreGrades X s (gradeOf_le_N X j))

/-- **The machines of the bank wires and labels of the boxes of the entrance at the matrix of the datum.** -/
def concreteBoxMachines : EntranceBoxMachines (concreteBoxes X r) where
  wR := vboxBankP X r true
  wL := vboxBankP X r false
  wTag := routeWboxMapP X r
  sR := splitBankP X r true
  sL := splitBankP X r false
  sTag := (routeSplitMapP X).comp shoreCornerP
  wR_run k := by rw [vboxBankP_run]; rfl
  wL_run k := by rw [vboxBankP_run]; rfl
  wTag_run _ := rfl
  sR_run s m j := by rw [splitBankP_run]; rfl
  sL_run s m j := by rw [splitBankP_run]; rfl
  sTag_run s m j := by
    simp only [Program.comp_run, shoreCornerP, Program.fanout_run, projectFirst_run,
      projectSecond_run]
    rfl

/-! ## The machines of the entrance with forms -/

/-- **The machines of the entrance with forms at the matrix of the datum.** -/
def routeFormMachines :
    EntranceFormMachines (routeCodes X r) (routeWeight X r) (recordKit X r) (routeFormOps X r) (concreteBoxes X r) where
  toEntranceMachines := routeEntranceMachines X r
  wR := (concreteBoxMachines X r).wR
  wL := (concreteBoxMachines X r).wL
  wTag := (concreteBoxMachines X r).wTag
  sR := (concreteBoxMachines X r).sR
  sL := (concreteBoxMachines X r).sL
  sTag := (concreteBoxMachines X r).sTag
  rotWire := rotWireP X
  rotConst := rotConstP X
  gatherR := gatherRP X
  gatherL := gatherLP X
  gatherTag := gatherTagP X
  gatherConst := gatherConstP X
  wire := wireP
  wR_run := (concreteBoxMachines X r).wR_run
  wL_run := (concreteBoxMachines X r).wL_run
  wTag_run := (concreteBoxMachines X r).wTag_run
  sR_run := (concreteBoxMachines X r).sR_run
  sL_run := (concreteBoxMachines X r).sL_run
  sTag_run := (concreteBoxMachines X r).sTag_run
  rotWire_run := rotWireP_run X
  rotConst_run := rotConstP_run X
  gatherR_run := gatherRP_run X
  gatherL_run := gatherLP_run X
  gatherTag_run := gatherTagP_run X
  gatherConst_run := gatherConstP_run X
  wire_run := wireP_run X r
  gatherSlack := gatherSlackR X
  gatherR_le := gatherRP_le X
  gatherL_le := gatherLP_le X

/-! ## The weights -/

/-- **The weight code of the machines is the index of the key.** -/
theorem routeWeight_idxOf (s : Bool) (mk : List ℕ) (m : ℕ) :
    routeWeight X r s mk m = (routeKeys X r).idxOf (vertexKey (framedFieldsOf D) r (routeEnt X).N s mk m) := by
  unfold routeWeight routeWeightP
  rw [Program.comp_run, vertexKeyProgram_run]
  exact fixedTable_run _ _ _ _ _ (fun k hk => List.idxOf_eq_length hk) _

/-- **The weights of the vertices read off the weight code are the indices of their keys.** -/
theorem siteWeight_routeWeight (x : Input D) : siteWeight x (routeWeight X r) = routeWt X r x := by
  funext v
  rw [siteWeight, routeWeight_idxOf, ← siteMarkList_eq]
  rfl

end Route

/-! ## The machine of the entrance -/

section Concrete

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} (Cp : FramedCyclicPresentation D period')

/-- **The machine of the entrance at the matrix of the datum** (Lemma 14.21). -/
def concreteEntranceP : Program (Input D) Record (InputBits D) recordData :=
  entranceFormsProgram (D := D) (routeFormMachines X Cp.tagPeriod)

/-- **The machine of the entrance writes the record of the entrance at the matrix of the datum.** -/
theorem concreteEntranceP_run (x : Input D) : (concreteEntranceP X Cp).run x = concreteEntrance X Cp x := by
  rw [concreteEntranceP, entranceFormsProgram_run, siteWeight_routeWeight]
  rfl

end Concrete

end SymPlGH.Paper.Section14RecordKit
