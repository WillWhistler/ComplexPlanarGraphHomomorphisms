module

public import SymPlGH.Problem.Numbered.NumberedQrimSourceRecovery
public import SymPlGH.Problem.Qrim.QrimDegenerateSource
public import SymPlGH.Complexity.Structured.Conditional

/-!
# The Q-rim query for every nonempty connected typed source

The two issued shape tests use the literal reserved column marks
and the old binary tape. The query and scalar decoder use the
same tests, so the fallback only charges the free global tag.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom PlanarHom.Complexity PlanarHom.PrescribedDomains
open PlanarHom.FixedGadgetNetwork SymPlGH.TypedPendant
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.TwoSorted.TwinPhaseCompletionData (nativeColourTag)
open SymPlGH SymPlGH.Statement SymPlGH.Complexity.Structured SymPlGH.Reduction.Exact
open scoped Classical Matrix


/-- The common typed source promise before testing for column marks
or old edges. -/
def ConnectedQrimSource {b u : ℕ} (B : Fin b → Fin 2 → Fin 2 → Prop)
    (T : Fin u → Fin 2 → Prop) (ret : Fin b) (tag : Fin 2) (g : MixedCode) : Prop :=
  EncodedGraph (QrimSourcePolicy B ret tag) T g ∧ (GraphComponentCode.support g).Connected ∧ 0 < g.vertices

abbrev Code_connectedQrimSourceRecovery := MixedCode.encoding.toFinEncoding
abbrev BoolCodec := PlanarHom.Complexity.BitEncoding.bool

def qrimHasColumnsProgram (u : ℕ) (tag : Fin 2) : Program MixedCode Bool Code_connectedQrimSourceRecovery boolBitEncoding :=
  ((fp_qrimSourceShoreRows (u+(1-tag).val)).comp
    (ListPredicateMachines.fp_any BoolCodec id (fp_id BoolCodec))).toLocalProgram boolBitEncoding (fun _ => rfl)

def qrimHasEdgesProgram : Program MixedCode Bool Code_connectedQrimSourceRecovery boolBitEncoding :=
  let E := GraphComponentMachines.edgeCode
  (MixedCode.fp_edges.comp (ListPredicateMachines.fp_any E (fun _ => true)
    (fp_const E BoolCodec true))).toLocalProgram boolBitEncoding (fun _ => rfl)

theorem qrimHasColumns_iff (u : ℕ) (tag : Fin 2) (g : MixedCode) :
    (qrimHasColumnsProgram u tag).run g = true ↔ true ∈ qrimSourceShoreRows (u+(1-tag).val) g := by
  change (qrimSourceShoreRows (u+(1-tag).val) g).any id = true ↔ _
  simp [List.any_eq_true]

theorem qrimHasEdges_iff (g : MixedCode) :
    qrimHasEdgesProgram.run g = true ↔ 0 < g.edges.length := by
  change g.edges.any (fun _ => true) = true ↔ _
  cases g.edges <;> simp

variable {l r b u : ℕ} {F : ExactFieldPresentation} {Q : Type} [Fintype Q]
local notation "Colour" => Fin (l+r)
local notation "Domain" => crossDomains l r

set_option maxHeartbeats 600000 in
/-- The same one-query reduction, including the original row-only
and connected edge-free cases. -/
def connectedPaidQrimSourceRecovery
    (M : Fin b → Matrix Colour Colour F.K) (U : Fin u → Colour → F.K)
    (B : Fin b → Fin 2 → Fin 2 → Prop) (T : Fin u → Fin 2 → Prop)
    (cross maskP maskQ paidP oldReturn : Fin b) (tag : Fin 2) (h : ℕ) (price width : F.Kˣ)
    (normalized : ∀ a b : Domain tag, M paidP a.val b.val = M maskP a.val b.val / (width : F.K))
    (rowSymmetric : ∀ a b : Domain tag, M maskP a.val b.val = M maskP b.val a.val)
    (paid : ∀ (a : Domain tag) (i : Domain (1-tag)) (b : Domain tag) (j : Domain (1-tag)),
      typedBoundaryGraphValue (qrimCrossingGraph h) (M ∘ qrimCrossingLabels cross maskP maskQ h)
        nativeColourTag (qrimCrossingSort tag) ![i.val,a.val,j.val,b.val] =
        (price : F.K) * M maskP a.val b.val * M maskQ i.val j.val)
    (left :
      let P : Matrix (Domain tag) (Domain tag) F.K := fun a b => M maskP a.val b.val / (width : F.K)
      let R : Matrix (Domain tag) (Domain tag) F.K := fun a b => M oldReturn a.val b.val
      P * R = R)
    (right :
      let P : Matrix (Domain tag) (Domain tag) F.K := fun a b => M maskP a.val b.val / (width : F.K)
      let R : Matrix (Domain tag) (Domain tag) F.K := fun a b => M oldReturn a.val b.val
      R * P = R)
    (qTag : Colour → Q) (qWidth : ℕ) (positive : 0 < qWidth)
    (uniform : ∀ i : Domain (1-tag), Nat.card {j : Domain (1-tag) // qTag j.val = qTag i.val} = qWidth)
    (mask : ∀ i j : Domain (1-tag), M maskQ i.val j.val = if qTag i.val = qTag j.val then 1 else 0)
    (crossAt : B cross tag (1-tag)) (rowAt : B maskP tag tag)
    (columnAt : B maskQ (1-tag) (1-tag)) (paidAt : B paidP tag tag) :
    let sourceGood := ConnectedQrimSource B T oldReturn tag
    let values := F.toValueCodecPresentation.bitEncoding
    ProgramRecovery (SymPlGH.BitEncoding.restrict Code_connectedQrimSourceRecovery sourceGood)
      (SymPlGH.BitEncoding.restrict Code_connectedQrimSourceRecovery (EncodedGraph B T)) values values
      (fun input : {g // sourceGood g} => MixedCode.totalEvaluation (taggedComponentMatrices (Q := Q) M)
        (extendedUnaries (fun j (x : Q × Colour) => U j x.2) (taggedComponentDomains Domain (1-tag) qTag))
        (fun _ => 1) input.val)
      (fun input : {g // EncodedGraph B T g} =>
        MixedCode.totalEvaluation M (extendedUnaries U Domain) (fun _ => 1) input.val) := by
  intro sourceGood values
  letI : CharZero F.K := F.charZero
  let size : F.Kˣ := Units.mk0 (qWidth : F.K) (Nat.cast_ne_zero.mpr positive.ne')
  let paidCase := numberedPaidQrimSourceRecovery M U B T cross maskP maskQ paidP oldReturn tag h price width
    normalized rowSymmetric paid left right qTag qWidth positive uniform mask crossAt rowAt columnAt paidAt
  let hasColumns := qrimHasColumnsProgram u tag
  let hasEdges := qrimHasEdgesProgram
  let old := Program.identity Code_connectedQrimSourceRecovery
  let source := numberedQrimSourceInputProgram u tag
  let paidPrint := numberedPaidQrimQueryProgram cross maskP maskQ paidP tag h u oldReturn.val
  let withColumns := (selectByBool Code_connectedQrimSourceRecovery).comp (hasEdges.fanout ((paidPrint.comp source).fanout old))
  let graph := (selectByBool Code_connectedQrimSourceRecovery).comp (hasColumns.fanout (withColumns.fanout old))
  have output (g : MixedCode) :
      graph.run g =
        if hasColumns.run g then
          if hasEdges.run g then paidPrint.run (source.run g) else g
        else g := rfl
  let write := graph.restrictInput |>.certifyOutput (predicate := EncodedGraph B T)
      (fun input : {g // sourceGood g} => by
    rw [Program.restrictInput_run,output]
    have oldLegal := qrimTypedSource_forget oldReturn tag input.val input.property.1
    split_ifs with col edge
    · exact numberedPaidQrimSourceQuery_encoded B T cross maskP maskQ paidP oldReturn tag h
        crossAt rowAt columnAt paidAt input.val input.property.1 input.property.2.1
        ((qrimHasEdges_iff input.val).mp edge)
    · exact oldLegal
    · exact oldLegal)
  let pair := prodBitEncoding Code_connectedQrimSourceRecovery values
  let first := projectFirst Code_connectedQrimSourceRecovery values
  let answer := projectSecond Code_connectedQrimSourceRecovery values
  let paidValue := (numberedPaidQrimRecoveryProgram F (price*width) size oldReturn.val).comp
    ((source.comp first).fanout answer)
  let rowPrice := constant pair values (Fintype.card Q : F.K)
  let rowValue := F.toValueCodecPresentation.multiplicationProgram.comp (rowPrice.fanout answer)
  let columnValue := (selectByBool values).comp ((hasEdges.comp first).fanout (paidValue.fanout answer))
  let recover := (selectByBool values).comp ((hasColumns.comp first).fanout (columnValue.fanout rowValue))
  have valueAt (g : MixedCode) (z : F.K) :
      recover.run (g,z) = if hasColumns.run g then
        if hasEdges.run g then paidValue.run (g,z) else z
      else (Fintype.card Q : F.K) * z := rfl
  refine ⟨write,recover.restrictFirstInput,?_⟩
  rintro ⟨g,typed,connected,nonempty⟩
  let oldValue (q : MixedCode) := MixedCode.totalEvaluation M (extendedUnaries U Domain) (fun _ => 1) q
  let tagged (q : MixedCode) := MixedCode.totalEvaluation (taggedComponentMatrices (Q := Q) M)
    (extendedUnaries (fun j (x : Q × Colour) => U j x.2) (taggedComponentDomains Domain (1-tag) qTag))
    (fun _ => 1) q
  change recover.run (g,oldValue (graph.run g)) = tagged g
  rw [output,valueAt]
  by_cases col : hasColumns.run g = true
  · by_cases edge : hasEdges.run g = true
    · have ready : NumberedQrimSource B T oldReturn tag g := ⟨typed,connected,
        (qrimHasEdges_iff g).mp edge,(qrimHasColumns_iff u tag g).mp col⟩
      simp only [ite_eq_left col,ite_eq_left edge]
      exact paidCase.correct ⟨g,ready⟩
    · have empty : g.edges = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_not_pos
        (fun pos => edge ((qrimHasEdges_iff g).mpr pos)))
      have fallback := qrimTypedSource_fallbackValue g oldReturn tag typed connected nonempty M U Domain qTag (Or.inr
          empty)
      simp only [ite_eq_left col,ite_eq_right edge]
      have present := (qrimHasColumns_iff u tag g).mp col
      exact (fallback.trans (ite_eq_left present)).symm
  · have absent : ¬ true ∈ qrimSourceShoreRows (u+(1-tag).val) g :=
      fun found => col ((qrimHasColumns_iff u tag g).mpr found)
    have fallback := qrimTypedSource_fallbackValue g oldReturn tag typed connected nonempty M U Domain qTag (Or.inl
        absent)
    simp only [ite_eq_right col]
    exact (fallback.trans (ite_eq_right absent)).symm

end SymPlGH.TwoSorted
