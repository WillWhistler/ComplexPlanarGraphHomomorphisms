module

public import SymPlGH.Problem.Qrim.QrimTypedAssignments
public import SymPlGH.Problem.Qrim.QrimCompiledCutSum
public import SymPlGH.Problem.Qrim.QrimSharedLaneContraction
public import SymPlGH.Problem.Qrim.QrimOriginalUnaryWeights

/-!
# Exact value of the issued paid Q-rim query

The same compiled output is evaluated by summing its private
template interiors, actual row cuts and private column colours, in
that order. Both corrections are the counts printed by the writer.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.QrimPlacedRows

open PlanarHom PlanarHom.Complexity PlanarHom.FixedGadgetNetwork PlanarHom.MultiGraph
open PlanarHom.MultiGraph.PlaneDrawing SymPlGH.Complexity.Structured Kasteleyn
open PlanarHom.HomogeneousSourceOrientation SymPlGH.TypedPendant
open SymPlGH.TwoSorted.TwinPhaseCompletionData (nativeColourTag nativeColourTag_eq_iff)
open scoped Classical Matrix BigOperators


attribute [local irreducible] numberedQrimNetworkProgram numberedQrimContactRowsProgram numberedQrimVerticesProgram

variable {g : MixedCode} {b domains l r : ℕ} {valid : g.Valid b (domains+2)} {K T : Type} [Field K] [Fintype T]
  {D : PlaneDrawing (g.toMultiGraph valid)} {A : ExactRibbonAtlas D}
  {returns : Finset (Fin g.edges.length)} {column : Fin g.vertices → Bool}
  (C : QrimPlacedRows A returns column) (input : QrimRowsInput)
  (component : {part // part ∈ numberedQrimRowPartsProgram.run input.1} ≃
    QrimRowComponent (g.toMultiGraph valid) returns column)
  (read : ∀ p, numberedQrimOneContactRowProgram.run (input,p.val) =
    (p.val.headD 0,(C.row (component p)).contour.word.map
      (realQrimContact (G := g.toMultiGraph valid) Fin.valEmbedding Fin.valEmbedding column)))

local notation "Colour" => Fin (l+r)
local notation "Domain" => crossDomains l r

local instance compiledSharedSiteDecidableEq : DecidableEq C.SharedSite := Classical.decEq _
local instance compiledPrivateSiteDecidableEq : DecidableEq C.PrivateColumnSite := Classical.decEq _

abbrev QrimCompiledValue.issued := numberedQrimVerticesProgram.run (numberedQrimContactRowsProgram.run input)
open QrimCompiledValue

abbrev QrimCompiledValue.network (paidP paidQ : Fin b) (tag : Fin 2) :=
  (numberedQrimNetworkProgram paidP.val paidQ.val tag domains).run
    (g,numberedQrimContactRowsProgram.run input)

private abbrev Old (tag : Fin 2) := OccupiedQrimOriginal (l := l) (r := r) (column := column) tag

private theorem sum_original_typed (U : Fin (domains+2) → Colour → K)
    (domain : ∀ t c, U (Fin.natAdd domains t) c = if nativeColourTag c = t then 1 else 0)
    (tag : Fin 2) (marks : HasOriginalQrimMarks column tag domains)
    (f : (Fin g.vertices → Colour) → K) :
    (∑ a : Old (column := column) tag, f (fun v => (a v).val) *
      (g.unaries.map (MixedCode.unaryValue g.vertices (domains+2) U (fun v => (a v).val))).prod) =
      ∑ a : Fin g.vertices → Colour, f a * (g.unaries.map (MixedCode.unaryValue g.vertices (domains+2) U a)).prod := by
  let legal (a : Fin g.vertices → Colour) := ∀ v, a v ∈ Domain (qrimOldTag column tag v)
  let term (a : Fin g.vertices → Colour) := f a * (g.unaries.map (MixedCode.unaryValue g.vertices (domains+2) U a)).prod
  let same := Equiv.subtypePiEquivPi (p := fun v : Fin g.vertices => fun x : Colour =>
    x ∈ Domain (qrimOldTag column tag v))
  calc
    _ = ∑ a : {a // legal a}, term a.val := Fintype.sum_equiv same.symm _ _ (fun _ => rfl)
    _ = ∑ a, if legal a then term a else 0 := by
      rw [← Finset.sum_filter,Finset.sum_subtype _ (p := legal) (fun a => by simp)]
    _ = _ := Finset.sum_congr rfl fun a _ => by
      by_cases live : legal a
      · rw [ite_eq_left live]
      · obtain ⟨v,missing⟩ := not_forall.mp live
        have wrong : nativeColourTag (a v) ≠ qrimOldTag column tag v :=
          fun h => missing ((nativeColourTag_eq_iff _ _).mp h)
        have zero := originalQrimUnary_off column tag U domain marks a v wrong
        rw [ite_eq_right live,zero,mul_zero]

private def originalUnaryProduct (U : Fin (domains+2) → Colour → K)
    (a : Fin g.vertices → Colour) : K :=
  (g.unaries.map (MixedCode.unaryValue g.vertices (domains+2) U a)).prod

private def originalEdgeProduct (M : Fin b → Matrix Colour Colour K)
    (a : Fin g.vertices → Colour) : K :=
  ∏ e, M (originalPlacedBinaryLabel valid e)
    (a ((g.toMultiGraph valid).src e)) (a ((g.toMultiGraph valid).dst e))

private def completedRimProduct {Y : Type} (Q : Y → Y → K) (columnColour : C.Column → Y)
    (fresh : C.PrivateColumnSite → Y) : K :=
  ∏ c : QrimRowComponent (g.toMultiGraph valid) returns column,
    ((qRimEdges (C.wireSites c)).map (fun e =>
      let a := Sum.elim columnColour (fun p => fresh (C.wirePrivateEquiv ⟨c,p⟩))
      Q (a e.1) (a e.2))).prod

private def templateProduct (M : Fin b → Matrix Colour Colour K) (U : Fin (domains+2) → Colour → K)
    (cross maskP maskQ paidP : Fin b) (tag : Fin 2) (h : ℕ) (a : C.SharedSite → Colour) : K :=
  let kit := qrimCrossingTemplate cross maskP maskQ tag h domains
  let chart := C.numberedQrimNetworkSiteEquiv input component read paidP maskQ tag
  ∏ d : QrimReturnDart C.activeReturns, templateSignature kit M U
    (C.numberedQrimCouponColours input component read cross maskP maskQ paidP tag h (a ∘ chart.symm) d)

private def sharedTerm (M : Fin b → Matrix Colour Colour K) (U : Fin (domains+2) → Colour → K)
    (cross maskP maskQ paidP : Fin b) (tag : Fin 2) (h : ℕ) (a : C.SharedSite → Colour) : K :=
  let w := network (g := g) (domains := domains) input paidP maskQ tag
  let chart := C.numberedQrimNetworkSiteEquiv input component read paidP maskQ tag
  factor w.base M U (a ∘ chart.symm) * C.templateProduct input component read M U cross maskP maskQ paidP tag h a

private def columnColours (tag : Fin 2) (old : Old (l := l) (r := r) (column := column) tag) (v : C.Column) :
    Domain (1-tag) :=
  ⟨(old v.val).val,by simpa only [qrimOldTag,v.property,ite_true] using (old v.val).property⟩

omit [Fintype T] in
private theorem summed_shared_cuts
    (M : Fin b → Matrix Colour Colour K) (U : Fin (domains+2) → Colour → K)
    (domain : ∀ t c, U (Fin.natAdd domains t) c = if nativeColourTag c = t then 1 else 0)
    (cross maskP maskQ paidP oldReturn : Fin b) (tag : Fin 2) (h : ℕ) (price width : K)
    (widthNonzero : width ≠ 0)
    (normalized : ∀ a b : Domain tag, M paidP a.val b.val = M maskP a.val b.val / width)
    (rowSymmetric : ∀ a b : Domain tag, M maskP a.val b.val = M maskP b.val a.val)
    (paid : ∀ (a : Domain tag) (i : Domain (1-tag)) (b : Domain tag) (j : Domain (1-tag)),
      typedBoundaryGraphValue (qrimCrossingGraph h) (M ∘ qrimCrossingLabels cross maskP maskQ h)
        nativeColourTag (qrimCrossingSort tag) ![i.val,a.val,j.val,b.val] =
        price * M maskP a.val b.val * M maskQ i.val j.val)
    (left :
      let P : Matrix (Domain tag) (Domain tag) K := fun a b => M maskP a.val b.val / width
      let R : Matrix (Domain tag) (Domain tag) K := fun a b => M oldReturn a.val b.val
      P * R = R)
    (right :
      let P : Matrix (Domain tag) (Domain tag) K := fun a b => M maskP a.val b.val / width
      let R : Matrix (Domain tag) (Domain tag) K := fun a b => M oldReturn a.val b.val
      R * P = R)
    (bearing : ∀ e ∈ returns, originalPlacedBinaryLabel valid e = oldReturn)
    (qTag : Colour → T)
    (mask : ∀ i j : Domain (1-tag), M maskQ i.val j.val = if qTag i.val = qTag j.val then 1 else 0)
    (old : Old (column := column) tag)
    (fresh : C.PrivateColumnSite → Domain (1-tag)) :
    let oldColour (v : Fin g.vertices) := (old v).val
    (∑ cut : {e // e ∈ C.activeReturns} → Fin 4 → Domain tag,
      C.sharedTerm input component read M U cross maskP maskQ paidP tag h
        (C.sharedOccupiedColours tag oldColour fresh cut)) =
    (price * width)^(2*C.activeReturns.card) * (originalEdgeProduct (valid := valid) M oldColour *
      originalUnaryProduct (g := g) U oldColour) *
      C.completedRimProduct (fun x y : Domain (1-tag) => M maskQ x.val y.val) (C.columnColours tag old) fresh := by
  intro oldColour
  let w := network (g := g) (domains := domains) input paidP maskQ tag
  let term := C.sharedTerm input component read M U cross maskP maskQ paidP tag h
  let rawGate := C.templateProduct input component read M U cross maskP maskQ paidP tag h
  let edge := originalEdgeProduct (valid := valid) M
  let unary := originalUnaryProduct (g := g) U
  let Q (x y : Domain (1-tag)) := M maskQ x.val y.val
  let columnColour := C.columnColours tag old
  have symmetry (x y : Domain (1-tag)) : Q x y = Q y x := by
    unfold Q
    rw [mask,mask]
    simp only [eq_comm]
  have rowColour (v : Fin g.vertices) (row : column v = false) : oldColour v ∈ Domain tag := by
    simpa only [qrimOldTag,row,Bool.false_eq_true,ite_false] using (old v).property
  let lane (fresh : C.PrivateColumnSite → Domain (1-tag)) :=
    ∏ e : C.RimEdge, Q (fresh (C.rimLaneSource e)) (Sum.elim columnColour fresh (C.rimLaneTarget e))
  let paidThrough (fresh : C.PrivateColumnSite → Domain (1-tag)) :=
    ∏ d : QrimReturnDart C.activeReturns, Q (fresh (.inr (d,false))) (fresh (.inr (d,true)))
  let cycles := C.completedRimProduct Q columnColour
  change (∑ cut : {e // e ∈ C.activeReturns} → Fin 4 → Domain tag,
    term (C.sharedOccupiedColours tag oldColour fresh cut)) =
    (price * width)^(2*C.activeReturns.card) * (edge oldColour * unary oldColour) * cycles fresh
  let layout := qrimCouponLayout g.vertices (issued input)
  have words : w.base.edges =
      (qrimClippedOccurrencesProgram paidP.val).run (layout.2,g.edges) ++
        (qrimNumberedLaneOccurrencesProgram maskQ.val).run (layout.1,numberedQrimContactRowsProgram.run input) := by
    change ((numberedQrimNetworkProgram paidP.val maskQ.val tag domains).run
      (g,numberedQrimContactRowsProgram.run input)).base.edges = _
    simp only [numberedQrimNetworkProgram_run,qrimCouponLayoutProgram_run]
    rfl
  have each (fresh : C.PrivateColumnSite → Domain (1-tag))
      (cut : {e // e ∈ C.activeReturns} → Fin 4 → Domain tag) :
      let a := C.sharedOccupiedColours tag oldColour fresh cut
      term a = ((∏ e, C.qrimPlacedClippedFactor paidP M a e) * rawGate a) *
        (lane fresh * unary oldColour) := by
    intro a
    have laneRead :
        (∏ e : C.RimEdge, M maskQ (a (.inl (.inr (C.rimLaneSource e))))
          (a (.inl ((C.rimLaneTarget e).map Subtype.val id)))) = lane fresh := by
      refine Finset.prod_congr rfl fun e _ => ?_
      rcases C.rimLaneTarget e with v | p <;> rfl
    change factor w.base M U (a ∘ (C.numberedQrimNetworkSiteEquiv input component read paidP maskQ tag).symm) *
        rawGate a = _
    unfold factor
    rw [words,List.map_append,List.prod_append,
      C.actualQrimBase_clippedProduct input component read paidP maskQ tag M a,
      C.actualQrimBase_laneProduct input component read paidP maskQ tag M a,
      C.actualQrimBase_unaryProduct_occupied input component read paidP maskQ tag U domain oldColour fresh cut,
      laneRead]
    unfold unary originalUnaryProduct
    ring
  simp_rw [each fresh]
  rw [← Finset.sum_mul]
  have paidCuts := C.compiledQrimCuts_sum input component read M U domain cross maskP maskQ paidP oldReturn tag h
    price width widthNonzero normalized rowSymmetric symmetry paid left right bearing oldColour rowColour fresh
  dsimp only at paidCuts
  change (∑ cut : {e // e ∈ C.activeReturns} → Fin 4 → Domain tag,
    (∏ e, C.qrimPlacedClippedFactor paidP M (C.sharedOccupiedColours tag oldColour fresh cut) e) *
      rawGate (C.sharedOccupiedColours tag oldColour fresh cut)) *
    (lane fresh * unary oldColour) = _
  rw [show (∑ cut : {e // e ∈ C.activeReturns} → Fin 4 → Domain tag,
    (∏ e, C.qrimPlacedClippedFactor paidP M (C.sharedOccupiedColours tag oldColour fresh cut) e) *
      rawGate (C.sharedOccupiedColours tag oldColour fresh cut)) =
    (price * width)^(2*C.activeReturns.card) * edge oldColour * paidThrough fresh from paidCuts]
  have gather : lane fresh * paidThrough fresh = cycles fresh :=
    C.sharedLaneProduct_eq_cycles Q (fun i => qTag i.val) mask columnColour fresh
  rw [← gather]
  ring

include read in
omit [Fintype T] in
private theorem summed_rim_columns (M : Fin b → Matrix Colour Colour K) (maskQ : Fin b) (tag : Fin 2)
    (qTag : Colour → T) (qWidth : ℕ)
    (uniform : ∀ i : Domain (1-tag), Nat.card {j : Domain (1-tag) // qTag j.val = qTag i.val} = qWidth)
    (mask : ∀ i j : Domain (1-tag), M maskQ i.val j.val = if qTag i.val = qTag j.val then 1 else 0)
    (connected : ∀ u v, (g.toMultiGraph valid).componentSetoid Finset.univ u v)
    (root : Fin g.vertices) (rootColumn : column root = true)
    (old : Old (column := column) tag) :
    (∑ fresh : C.PrivateColumnSite → Domain (1-tag),
      C.completedRimProduct (fun x y : Domain (1-tag) => M maskQ x.val y.val) (C.columnColours tag old) fresh) =
    (qWidth : K)^(issued input).2.length * C.placedCoverage.value (fun v => qTag (old v).val) := by
  have contracted := C.numberedQrimColumnBlock_sum (Y := Domain (1-tag)) (Q := T) (K := K)
    input Fin.valEmbedding Fin.valEmbedding component read connected root rootColumn
    (fun i => qTag i.val) qWidth uniform (fun x y => M maskQ x.val y.val) mask
    (C.columnColours tag old) (fun v => qTag (old v).val) (fun _ => rfl)
  refine Eq.trans ?_ contracted
  refine Finset.sum_congr (Finset.ext fun _ => by simp) fun fresh _ => ?_
  unfold completedRimProduct
  exact Finset.prod_congr (Finset.ext fun _ => by simp) (fun _ _ => rfl)

include read in
/-- The issued planar query has the exact mixed tagged value up to
the two independently counted, fixed field factors. -/
theorem actualQrimCompile_value
    (M : Fin b → Matrix Colour Colour K) (U : Fin (domains+2) → Colour → K)
    (domain : ∀ t c, U (Fin.natAdd domains t) c = if nativeColourTag c = t then 1 else 0)
    (cross maskP maskQ paidP oldReturn : Fin b) (tag : Fin 2) (h : ℕ) (price width : K)
    (widthNonzero : width ≠ 0)
    (normalized : ∀ a b : Domain tag, M paidP a.val b.val = M maskP a.val b.val / width)
    (rowSymmetric : ∀ a b : Domain tag, M maskP a.val b.val = M maskP b.val a.val)
    (paid : ∀ (a : Domain tag) (i : Domain (1-tag)) (b : Domain tag) (j : Domain (1-tag)),
      typedBoundaryGraphValue (qrimCrossingGraph h) (M ∘ qrimCrossingLabels cross maskP maskQ h)
        nativeColourTag (qrimCrossingSort tag) ![i.val,a.val,j.val,b.val] =
        price * M maskP a.val b.val * M maskQ i.val j.val)
    (left :
      let P : Matrix (Domain tag) (Domain tag) K := fun a b => M maskP a.val b.val / width
      let R : Matrix (Domain tag) (Domain tag) K := fun a b => M oldReturn a.val b.val
      P * R = R)
    (right :
      let P : Matrix (Domain tag) (Domain tag) K := fun a b => M maskP a.val b.val / width
      let R : Matrix (Domain tag) (Domain tag) K := fun a b => M oldReturn a.val b.val
      R * P = R)
    (bearing : ∀ e ∈ returns, originalPlacedBinaryLabel valid e = oldReturn)
    (qTag : Colour → T) (qWidth : ℕ)
    (uniform : ∀ i : Domain (1-tag), Nat.card {j : Domain (1-tag) // qTag j.val = qTag i.val} = qWidth)
    (mask : ∀ i j : Domain (1-tag), M maskQ i.val j.val = if qTag i.val = qTag j.val then 1 else 0)
    (marks : HasOriginalQrimMarks column tag domains)
    (connected : ∀ u v, (g.toMultiGraph valid).componentSetoid Finset.univ u v)
    (root : Fin g.vertices) (rootColumn : column root = true) :
    let w := network (g := g) (domains := domains) input paidP maskQ tag
    let q := compile [qrimCrossingTemplate cross maskP maskQ tag h domains] w
    (∑ σ : Fin q.vertices → Colour, factor q M U σ) =
      (price * width)^(issued input).1.1.length * (qWidth : K)^(issued input).2.length *
        qTaggedMixedValue (g.toMultiGraph valid) column qTag
          (fun e x y => M (originalPlacedBinaryLabel valid e) x y) (qrimOriginalUnaryWeight g valid U) := by
  intro w q
  let chart := C.numberedQrimNetworkSiteEquiv input component read paidP maskQ tag
  let term := C.sharedTerm input component read M U cross maskP maskQ paidP tag h
  have outer :
      (∑ σ : Fin q.vertices → Colour, factor q M U σ) = ∑ a, term a := by
    rw [C.actualQrimCompile_boundarySum input component read cross maskP maskQ paidP tag h M U]
    let readdress := chart.symm.arrowCongr (Equiv.refl Colour)
    refine Fintype.sum_equiv readdress _ _ fun σ => ?_
    have same : (readdress σ) ∘ chart.symm = σ := by
      funext v
      change σ (chart (chart.symm v)) = σ v
      rw [chart.apply_symm_apply]
    change _ = (fun a => factor w.base M U a *
      ∏ d : QrimReturnDart C.activeReturns, templateSignature
        (qrimCrossingTemplate cross maskP maskQ tag h domains) M U
        (C.numberedQrimCouponColours input component read cross maskP maskQ paidP tag h a d))
      ((readdress σ) ∘ chart.symm)
    rw [same]
  have off (a : C.SharedSite → Colour)
      (wrong : ¬ ∀ e, nativeColourTag (a e) = C.sharedQrimTag tag e) : term a = 0 := by
    change factor w.base M U (a ∘ chart.symm) *
      C.templateProduct input component read M U cross maskP maskQ paidP tag h a = 0
    unfold factor
    rw [C.actualQrimBase_unaryProduct_off input component read paidP maskQ tag U domain marks a wrong,mul_zero,zero_mul]
  rw [outer,C.sum_sharedQrim_occupied tag term off]
  let unary := originalUnaryProduct (g := g) U
  let edge := originalEdgeProduct (valid := valid) M
  let scale := (price * width)^(2 * C.activeReturns.card) * (qWidth : K)^(issued input).2.length
  have byOld (old : Old (column := column) tag) :
      (∑ fresh : C.PrivateColumnSite → Domain (1-tag),
        ∑ cut : {e // e ∈ C.activeReturns} → Fin 4 → Domain tag,
          term (C.sharedOccupiedColours tag (fun v => (old v).val) fresh cut)) =
      scale * (edge (fun v => (old v).val) * unary (fun v => (old v).val) *
        C.placedCoverage.value (fun v => qTag (old v).val)) := by
    let oldColour (v : Fin g.vertices) := (old v).val
    let cycles := C.completedRimProduct
      (fun x y : Domain (1-tag) => M maskQ x.val y.val) (C.columnColours tag old)
    have perRim :
        (∑ fresh : C.PrivateColumnSite → Domain (1-tag), ∑ cut : {e // e ∈ C.activeReturns} → Fin 4 → Domain tag,
          term (C.sharedOccupiedColours tag oldColour fresh cut)) =
        ∑ fresh : C.PrivateColumnSite → Domain (1-tag),
          (price * width)^(2*C.activeReturns.card) * (edge oldColour * unary oldColour) * cycles fresh :=
      Finset.sum_congr rfl fun fresh _ =>
        C.summed_shared_cuts input component read M U domain cross maskP maskQ paidP oldReturn tag h price width
          widthNonzero normalized rowSymmetric paid left right bearing qTag mask old fresh
    rw [perRim,← Finset.mul_sum]
    have columnsRead :
        (∑ fresh : C.PrivateColumnSite → Domain (1-tag), cycles fresh) =
          (qWidth : K)^(issued input).2.length * C.placedCoverage.value (fun v => qTag (oldColour v)) :=
      C.summed_rim_columns input (component := component) read M maskQ tag qTag qWidth uniform mask connected root
          rootColumn old
    rw [columnsRead]
    unfold scale
    ring
  simp_rw [byOld]
  rw [← Finset.mul_sum]
  let oldWeight (a : Fin g.vertices → Colour) := edge a * C.placedCoverage.value (qTag ∘ a)
  have old_read :
      (∑ old : Old (column := column) tag, edge (fun v => (old v).val) * unary (fun v => (old v).val) *
        C.placedCoverage.value (fun v => qTag (old v).val)) =
      ∑ a : Fin g.vertices → Colour,
        edge a * (∏ v, qrimOriginalUnaryWeight g valid U v (a v)) * C.placedCoverage.value (qTag ∘ a) := by
    calc
      _ = ∑ old : Old (column := column) tag, oldWeight (fun v => (old v).val) * unary (fun v => (old v).val) :=
        Finset.sum_congr rfl fun old _ => by
          simp only [oldWeight,Function.comp_def]
          ring
      _ = ∑ a : Fin g.vertices → Colour, oldWeight a * unary a := sum_original_typed U domain tag marks oldWeight
      _ = _ := by
        refine Finset.sum_congr rfl fun a _ => ?_
        unfold oldWeight unary originalUnaryProduct
        rw [qrim_original_unary_product g valid U a]
        ring
  rw [old_read]
  have tagged := C.placedCoverage.fieldSum_eq_taggedMixedValue connected root rootColumn qTag
    (fun e x y => M (originalPlacedBinaryLabel valid e) x y) (qrimOriginalUnaryWeight g valid U)
  have sumRead :
      (∑ a : Fin g.vertices → Colour, edge a * (∏ v, qrimOriginalUnaryWeight g valid U v (a v)) *
        C.placedCoverage.value (qTag ∘ a)) = qTaggedMixedValue (g.toMultiGraph valid) column qTag
          (fun e x y => M (originalPlacedBinaryLabel valid e) x y) (qrimOriginalUnaryWeight g valid U) := by
    let _ : DecidableEq (Fin g.vertices) := fun a b => Classical.propDecidable (a = b)
    calc
      _ = ∑ a : Fin g.vertices → Colour, edge a * (∏ v, qrimOriginalUnaryWeight g valid U v (a v)) *
          C.placedCoverage.value (qTag ∘ a) :=
        Finset.sum_congr (Finset.ext fun _ => by simp) (fun _ _ => rfl)
      _ = _ := tagged
  rw [sumRead]
  rw [C.numberedQrim_dart_count input Fin.valEmbedding Fin.valEmbedding component read]

end SymPlGH.TwoSorted.QrimPlacedRows
