module

public import SymPlGH.Problem.Qrim.QrimNumberedRecovery
public import SymPlGH.Problem.Qrim.QrimTaggedLanguageRead
public import SymPlGH.Problem.Qrim.QrimTypedSourceCut
public import SymPlGH.Reduction.ProgramRecoveryFiniteQuery
public import SymPlGH.Complexity.Structured.ProofErasedSubtype

/-!
# Query the tagged language on the original paid Q-rim source

An actual proof-erased typed input pays exactly one numbered graph
query. Its ordinary oracle answer is corrected using the measured
number of paid crossings and new Q sites.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom PlanarHom.Complexity PlanarHom.PrescribedDomains
open PlanarHom.FixedGadgetNetwork SymPlGH.TypedPendant
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.TwoSorted.TwinPhaseCompletionData (nativeColourTag nativeColourTag_eq_iff)
open SymPlGH SymPlGH.Statement SymPlGH.Complexity.Structured SymPlGH.Reduction.Exact
open scoped Classical Matrix


/-- A connected, edgeful typed source with at least one actual
vertex on its Q shore, found in the original reserved marks. -/
def NumberedQrimSource {b u : ℕ} (B : Fin b → Fin 2 → Fin 2 → Prop)
    (T : Fin u → Fin 2 → Prop) (ret : Fin b) (tag : Fin 2) (g : MixedCode) : Prop :=
  EncodedGraph (QrimSourcePolicy B ret tag) T g ∧
    (GraphComponentCode.support g).Connected ∧ 0 < g.edges.length ∧
    true ∈ qrimSourceShoreRows (u+(1-tag).val) g

variable {l r b u : ℕ} {F : ExactFieldPresentation} {Q : Type} [Fintype Q]
local notation "Colour" => Fin (l+r)
local notation "Domain" => crossDomains l r

set_option maxHeartbeats 800000 in
/-- The actual costed graph transform and recovery for the Q-rim,
with the exact ordinary oracle language and the tagged source value. -/
def numberedPaidQrimSourceRecovery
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
    let sourceGood := NumberedQrimSource B T oldReturn tag
    let values := F.toValueCodecPresentation.bitEncoding
    ProgramRecovery
      (SymPlGH.BitEncoding.restrict MixedCode.encoding.toFinEncoding sourceGood)
      (SymPlGH.BitEncoding.restrict MixedCode.encoding.toFinEncoding (EncodedGraph B T))
      values values
      (fun input : {g // sourceGood g} => MixedCode.totalEvaluation (taggedComponentMatrices (Q := Q) M)
        (extendedUnaries (fun j (x : Q × Colour) => U j x.2) (taggedComponentDomains Domain (1-tag) qTag))
        (fun _ => 1) input.val)
      (fun input : {g // EncodedGraph B T g} => MixedCode.totalEvaluation M
        (extendedUnaries U Domain) (fun _ => 1) input.val) := by
  intro sourceGood values
  letI : CharZero F.K := F.charZero
  let size : F.Kˣ := Units.mk0 (qWidth : F.K) (Nat.cast_ne_zero.mpr positive.ne')
  let sides := numberedQrimSourceInputProgram u tag
  let print := numberedPaidQrimQueryProgram cross maskP maskQ paidP tag h u oldReturn.val
  let graph := (print.comp sides).restrictInput (predicate := sourceGood)
  let write := graph.certifyOutput (predicate := EncodedGraph B T) (fun input =>
    numberedPaidQrimSourceQuery_encoded B T cross maskP maskQ paidP oldReturn tag h crossAt rowAt columnAt paidAt
      input.val input.property.1 input.property.2.1 input.property.2.2.1)
  let first := projectFirst MixedCode.encoding.toFinEncoding values
  let second := projectSecond MixedCode.encoding.toFinEncoding values
  let recover := ((numberedPaidQrimRecoveryProgram F (price*width) size oldReturn.val).comp
    ((sides.comp first).fanout second)).restrictFirstInput (predicate := sourceGood)
  refine ⟨write,recover,?_⟩
  rintro ⟨g,legal,connected,edgeful,column⟩
  obtain ⟨raw,valid,δ,typed,drawing,entered⟩ := legal
  have same : g = withDomains (unaryTypes := u) raw δ :=
    Option.some.inj ((MixedCode.encoding.decode_encode g).symm.trans entered)
  subst g
  let w := withDomains (unaryTypes := u) raw δ
  have plane : w.PlanarValid b (u+2) := ⟨withDomains_valid raw valid δ,drawing⟩
  let flags := qrimSourceShoreRows (u+(1-tag).val) w
  have flagsRead (v : Fin w.vertices) : flags.getD v.val false = decide (δ v = 1-tag) :=
    qrimSourceShoreRows_atVertex raw δ tag v
  rw [qrimSourceShoreRows_withDomains] at column
  obtain ⟨root,trueAt⟩ := List.mem_ofFn.mp column
  have rootColumn : flags.getD root.val false = true := (flagsRead root).trans trueAt
  have domainsRead (t : Fin 2) (c : Colour) :
      extendedUnaries U Domain (Fin.natAdd u t) c = if nativeColourTag c = t then 1 else 0 := by
    simp only [extendedUnaries,Fin.addCases_right,indicator,nativeColourTag_eq_iff]
  obtain ⟨rowEdge,crossEdge⟩ := qrimSourceCut_incidence B T raw valid δ oldReturn tag typed
  have marks := qrimSourceShoreRows_marks raw δ tag (u := u)
  have paidRead := (numberedPaidQrimQueryProgram_recovers w plane connected edgeful flags M
    (extendedUnaries U Domain) domainsRead cross maskP maskQ paidP oldReturn tag h price width
    normalized rowSymmetric paid left right qTag qWidth positive uniform mask marks root rootColumn rowEdge crossEdge).2
  let target := (numberedPaidQrimQueryProgram cross maskP maskQ paidP tag h u oldReturn.val).run (w,flags)
  change (numberedPaidQrimRecoveryProgram F (price*width) size oldReturn.val).run
    ((w,flags),MixedCode.totalEvaluation M (extendedUnaries U Domain) (fun _ => 1) target) =
    MixedCode.totalEvaluation (taggedComponentMatrices (Q := Q) M)
      (extendedUnaries (fun j (x : Q × Colour) => U j x.2) (taggedComponentDomains Domain (1-tag) qTag))
      (fun _ => 1) w
  refine paidRead.trans ?_
  have shores : (fun v : Fin w.vertices => flags.getD v.val false) = (fun v => decide (δ v = 1-tag)) :=
    funext flagsRead
  rw [shores]
  exact qrimTaggedMixedValue_eq_taggedComponent raw valid δ M U Domain (1-tag) qTag

end SymPlGH.TwoSorted
