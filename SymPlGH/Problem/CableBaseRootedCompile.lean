module

public import SymPlGH.Problem.CableBaseRooted
public import PlanarHom.BinaryDivisionMachine

/-!
# The rooted compilation of width `w` with the block on one strand

The writer prints the network with the free root tied to the strand `s₀` of
one edge of every component of the cable (`rootNetOfBy`). The printed graph is
plane (one tie per component: every component is redrawn with its tied vertex
on its outer face, `rootNetworkBy_planarValid`), connected when the drawings
join their ports (`rootNetworkBy_connected`), and has the rooted value of the
palette restricted to the block of the strand `s₀` (`base_rooted_value`). This
is `RootedHolantCompile` with the colour of the strand `s₀`
(`rooted_base_cable_compile_on`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Cable

open PlanarHom PlanarHom.MultiGraph PlanarHom.Complexity PlanarHom.Complexity.MixedCode PlanarHom.FixedGadgetNetwork
open PlanarHom.GraphComponentCode PlanarHom.Complexity.PairProjectionMachines
open SymPlGH.OrderedGateFamily SymPlGH.HolantNetwork SymPlGH.Statement SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact SymPlGH.Bridge PlanarCounting.Statement SymPlGH.MixedRootedClass
open SymPlGH.Hardness.Ordinary
open scoped Classical

/-- The network with the free root tied to the variables `tg part`, from a base
count and the numeric rows. -/
def rootNetOfBy (L tie V : ℕ) (tg : List ℕ → ℕ) (lrows rrows : List NumericRow) : Network where
  base := ⟨1 + V, (parts ⟨V, (lrows ++ rrows).flatMap numericRowEdges, []⟩).map
    (fun part => (0, 1 + tg part, tie)), []⟩
  gates := (lrows ++ rrows.map fun r => (L + r.1, r.2)).map (NumericRow.shift 1)

/-- The rooted gate network is polynomial-time computable from polynomial-time computable
    ingredients. -/
theorem fp_rootNetOfBy {α : Type} {ea : Complexity.BitEncoding α} (L tie : ℕ) {tg : List ℕ → ℕ}
    (htg : FP BitEncoding.nat.list BitEncoding.nat tg) {V : α → ℕ} {lrows rrows : α → List NumericRow}
    (hV : FP ea BitEncoding.unaryNat V) (hl : FP ea gateEncoding.list lrows) (hr : FP ea gateEncoding.list rrows) :
    FP ea networkEncoding (fun a => rootNetOfBy L tie (V a) tg (lrows a) (rrows a)) := by
  have rows := (hl.pair hr).comp (ListMutationMachines.fp_append gateEncoding)
  have edges : FP ea edgeItemEncoding.list (fun a => (lrows a ++ rrows a).flatMap numericRowEdges) :=
    ((rows.comp (PlanarHom.ListMapMachines.fp_map _ _ _ fp_numericRowEdges)).comp
      (ListFlattenMachines.fp_flatten _)).congr (fun a => by simp [List.flatMap_def])
  have graph : FP ea MixedCode.encoding
      (fun a => (⟨V a, (lrows a ++ rrows a).flatMap numericRowEdges, []⟩ : MixedCode)) :=
    (hV.pair (edges.pair (fp_const _ unaryItemEncoding.list []))).transportOutput (fun _ => rfl)
  have item : FP BitEncoding.nat.list edgeItemEncoding (fun part : List ℕ => (0, 1 + tg part, tie)) :=
    ((fp_const _ BitEncoding.nat 0).pair ((htg.comp fp_onePlus).pair
      (fp_const _ BitEncoding.nat tie))).transportOutput (fun _ => rfl)
  have rootEdges := (graph.comp GraphComponentMachines.fp_parts).comp
    (PlanarHom.ListMapMachines.fp_map _ _ _ item)
  have vertices : FP ea BitEncoding.unaryNat (fun a => 1 + V a) :=
    (hV.comp UnaryArithmeticMachines.fp_succ).congr (fun _ => by simp [Nat.add_comm])
  have base : FP ea MixedCode.encoding
      (fun a => (⟨1 + V a, (parts ⟨V a, (lrows a ++ rrows a).flatMap numericRowEdges, []⟩).map
        (fun part => (0, 1 + tg part, tie)), []⟩ : MixedCode)) :=
    (vertices.pair (rootEdges.pair (fp_const _ unaryItemEncoding.list []))).transportOutput (fun _ => rfl)
  have gates : FP ea gateEncoding.list
      (fun a => (lrows a ++ (rrows a).map fun r => (L + r.1, r.2)).map (NumericRow.shift 1)) :=
    ((hl.pair (hr.comp (PlanarHom.ListMapMachines.fp_map _ _ _ (fp_shiftLabel L)))).comp
      (ListMutationMachines.fp_append gateEncoding)).comp (PlanarHom.ListMapMachines.fp_map _ _ _ fp_shiftRow)
  exact (base.pair gates).transportOutput (fun _ => rfl)

/-- On the numeric form of a code, the network from rows is the gate network
with the free root tied to the variables `tg part`. -/
theorem rootNetOfBy_eq (L tie : ℕ) (tg : List ℕ → ℕ) (code : RawCode)
    (leftCount : ∀ x : Fin code.edgeCount, (sidePorts code.left).count x = 1) :
    rootNetOfBy L tie (numericVertices code.toNumeric) tg code.toNumeric.2.1 code.toNumeric.2.2 =
      rootNetworkBy L tie tg code := by
  have hg := congrArg Network.gates (numericRootNetwork_eq L tie code leftCount)
  have hv : numericVariableGraph code.toNumeric = variableGraph code := numericVariableGraph_eq code leftCount
  show (⟨⟨1 + numericVertices code.toNumeric,
      (parts (numericVariableGraph code.toNumeric)).map (fun part => (0, 1 + tg part, tie)), []⟩,
      (numericRootNetwork L tie code.toNumeric).gates⟩ : Network) = ⟨⟨1 + code.edgeCount, rootEdgesBy tie tg code, []⟩,
      (rootNetwork L tie code).gates⟩
  rw [hg, hv, numericVertices_eq code leftCount]
  rfl

variable {w : ℕ}

/-- The rooted gate network of the cable of a code is the rooted cable network. -/
theorem rootNetOfBy_cable (L tie : ℕ) (s₀ : Fin w) (code : RawCode)
    (leftCount : ∀ x : Fin code.edgeCount, (sidePorts code.left).count x = 1) :
    rootNetOfBy L tie (numericVertices code.toNumeric * w) (cableTarget w s₀)
      (code.toNumeric.2.1.map (numericCableRow w false 0)) (code.toNumeric.2.2.map (numericCableRow w true 0)) =
      rootNetworkBy L tie (cableTarget w s₀) (cableCode w code) := by
  have h1 := numericVertices_eq (cableCode w code) (cable_leftCount code leftCount)
  rw [numericVertices_eq code leftCount, ← rootNetOfBy_eq L tie _ (cableCode w code) (cable_leftCount code leftCount),
    h1, cableCode_toNumeric]
  rfl

/-- The cable target is computable in polynomial time. -/
theorem fp_cableTarget (s₀ : Fin w) : FP BitEncoding.nat.list BitEncoding.nat (cableTarget w s₀) :=
  ((((ListDecompositionMachines.fp_headD BitEncoding.nat 0).pair (fp_const _ BitEncoding.nat w)).comp
    BinaryArithmetic.fp_division).comp (fp_fst BitEncoding.nat BitEncoding.nat)).comp (fp_affine w s₀.val)
    |>.congr (fun _ => rfl)

/-- At the strand `s₀`, the restriction by strands is the restriction by colours. -/
theorem restrictBlockBy_strand {d : ℕ} {C Bk A : Type} [Field A] (colour : Fin d ≃ (Fin w → C))
    (s₀ : Fin w) (pal : Palette A d) (blockOf : C → Bk) (β : Bk) :
    restrictBlockBy pal (fun x => blockOf (colour x s₀) = β) = restrictBlock pal blockOf (fun x => colour x s₀) β :=
  rfl

variable {d b : ℕ} (pal : Presentation d) {F : ExactFieldPresentation}
variable {C Bk : Type} [Fintype C] {M : Fin b → Matrix C C F.K} {colour : Fin d ≃ (Fin w → C)}
variable {ι : pal.K →+* F.K}
variable (drawLeft : ∀ i : Fin pal.palette.left.length, CableDrawing w ι M colour false (pal.palette.left.get i))
variable (drawRight : ∀ i : Fin pal.palette.right.length, CableDrawing w ι M colour true (pal.palette.right.get i))
variable (tie bt : Fin b) (s₀ : Fin w)

/-- The base cable graph with its root is polynomial-time computable. -/
theorem fp_baseCablePair :
    FP (PlanarHom.Complexity.BitEncoding.ofLocal (planeInputBitEncoding pal))
      (PlanarHom.Complexity.BitEncoding.nat.prod MixedCode.encoding)
      (fun input : PlaneInput pal => (0, baseCableGraph pal drawLeft drawRight tie bt s₀ input.val)) := by
  have numeric : FP (PlanarHom.Complexity.BitEncoding.ofLocal (planeInputBitEncoding pal))
      (PlanarHom.Complexity.BitEncoding.ofLocal numericCodeBitEncoding)
      (fun input : PlaneInput pal => input.val.toNumeric) :=
    FP.ofLocalProgram (Gaussian.rawCodeToNumericProgram.comp
      (Program.ofPolytime (planeInputBitEncoding pal) rawCodeBitEncoding Subtype.val
        (ClosedOfficialEncoding.planeInput_rawCode_polytime pal)))
  have V : FP (PlanarHom.Complexity.BitEncoding.ofLocal numericCodeBitEncoding) BitEncoding.unaryNat
      (fun code : NumericCode => numericVertices code * w) :=
    (((FP.ofLocalProgram numericVerticesProgram).comp PlanarHom.SourceUnaryRecode.fp_recode).congr
      (fun code => numericVerticesProgram_run code)).comp (fp_unaryMul w)
  have lr : FP (PlanarHom.Complexity.BitEncoding.ofLocal numericCodeBitEncoding) gateEncoding.list
      (fun code : NumericCode => code.2.1.map (numericCableRow w false 0)) :=
    ((fp_sideRows true).comp (PlanarHom.ListMapMachines.fp_map _ _ _ (fp_numericCableRow w false 0))).congr
      (fun _ => by simp)
  have rr : FP (PlanarHom.Complexity.BitEncoding.ofLocal numericCodeBitEncoding) gateEncoding.list
      (fun code : NumericCode => code.2.2.map (numericCableRow w true 0)) :=
    ((fp_sideRows false).comp (PlanarHom.ListMapMachines.fp_map _ _ _ (fp_numericCableRow w true 0))).congr
      (fun _ => by simp)
  have h := (numeric.comp (fp_rootNetOfBy (cablePresentation pal w C colour).palette.left.length bt.val
    (fp_cableTarget s₀) V lr rr)).comp
    (fp_compile (templates (drawnFamily (cablePresentation pal w C colour).palette
      (cableLeft pal drawLeft) (cableRight pal drawRight) tie)))
  exact ((fp_const _ PlanarHom.Complexity.BitEncoding.nat 0).pair h).congr (fun input => by
    simp only [Function.comp_apply]
    rw [rootNetOfBy_cable _ _ s₀ _ input.property.1.2.2.1])

/-- The rooted writer with the block on the strand `s₀`. -/
def baseCableWriter :
    Program (PlaneInput pal) (ℕ × MixedCode) (planeInputBitEncoding pal)
      (PlanarHom.Complexity.BitEncoding.nat.prod MixedCode.encoding).toFinEncoding :=
  (fp_baseCablePair pal drawLeft drawRight tie bt s₀).toLocalProgram _ (fun _ => rfl)

/-- The base cable writer returns root zero and the base cable graph. -/
theorem baseCableWriter_run (input : PlaneInput pal) :
    (baseCableWriter pal drawLeft drawRight tie bt s₀).run input =
      (0, baseCableGraph pal drawLeft drawRight tie bt s₀ input.val) :=
  PlanarHom.Complexity.FP.toLocalProgram_run _ _ _ input

/-- For positive width, the base cable graph of a well-formed plane code is planar valid. -/
theorem baseCableGraph_planarValid (hw : 0 < w) (code : RawCode) (well : code.WellFormed pal.palette)
    (plane : code.IsPlane) : (baseCableGraph pal drawLeft drawRight tie bt s₀ code).PlanarValid b 0 := by
  have cwell := cable_wellFormed colour pal.palette code well
  refine rootNetworkBy_planarValid (leftTemplate (cablePresentation pal w C colour).palette (cableLeft pal drawLeft) tie)
    (rightTemplate (cablePresentation pal w C colour).palette (cableRight pal drawRight)) (cableCode w code)
    (fits_of_wellFormed _ _ cwell) cwell.2.2.1 cwell.2.2.2 (cableTarget_in code well.2.2.1 s₀) bt.val bt.isLt
    (cableCode_isPlane code well.2.2.1 well.2.2.2 hw plane) ?_
  intro k hk p
  induction k using Fin.addCases with
  | left i =>
    revert p
    rw [show family (fun i => ((cablePresentation pal w C colour).palette.left.get i).arity)
        (fun i => ((cablePresentation pal w C colour).palette.right.get i).arity)
        (leftTemplate (cablePresentation pal w C colour).palette (cableLeft pal drawLeft) tie)
        (rightTemplate (cablePresentation pal w C colour).palette (cableRight pal drawRight)) (Fin.castAdd _ i) =
      ⟨_, leftTemplate (cablePresentation pal w C colour).palette (cableLeft pal drawLeft) tie i⟩ from family_left _ _ i]
    let := (cableLeft pal drawLeft i).fintypeV
    let := (cableLeft pal drawLeft i).fintypeE
    exact stemmed_port_edge (cableLeft pal drawLeft i).graph (cableLeft pal drawLeft i).drawing
      (cableLeft pal drawLeft i).kind tie
  | right j => simp at hk

/-- The base cable graph is connected. -/
theorem baseCableGraph_connected (code : RawCode) (well : code.WellFormed pal.palette)
    (connL : ∀ i, DrawingConn (drawLeft i).graph) (connR : ∀ i, DrawingConn (drawRight i).graph) :
    (GraphComponentCode.support (baseCableGraph pal drawLeft drawRight tie bt s₀ code)).Connected := by
  have cwell := cable_wellFormed colour pal.palette code well
  refine rootNetworkBy_connected (leftTemplate (cablePresentation pal w C colour).palette (cableLeft pal drawLeft) tie)
    (rightTemplate (cablePresentation pal w C colour).palette (cableRight pal drawRight)) (cableCode w code)
    (fits_of_wellFormed _ _ cwell) bt.val bt.isLt (cableTarget_in code well.2.2.1 s₀) (fun k => ?_)
  refine Fin.addCases (fun i => ?_) (fun j => ?_) k
  · rw [show family (fun i => ((cablePresentation pal w C colour).palette.left.get i).arity)
        (fun i => ((cablePresentation pal w C colour).palette.right.get i).arity)
        (leftTemplate (cablePresentation pal w C colour).palette (cableLeft pal drawLeft) tie)
        (rightTemplate (cablePresentation pal w C colour).palette (cableRight pal drawRight)) (Fin.castAdd _ i) =
      ⟨_, leftTemplate (cablePresentation pal w C colour).palette (cableLeft pal drawLeft) tie i⟩ from family_left _ _ i]
    let := (cableLeft pal drawLeft i).fintypeV
    let := (cableLeft pal drawLeft i).fintypeE
    exact stemmed_conn (cableLeft pal drawLeft i).graph (cableLeft pal drawLeft i).drawing
      (cableLeft pal drawLeft i).kind tie (castDrawing_conn _ _ (connL _))
  · rw [show family (fun i => ((cablePresentation pal w C colour).palette.left.get i).arity)
        (fun i => ((cablePresentation pal w C colour).palette.right.get i).arity)
        (leftTemplate (cablePresentation pal w C colour).palette (cableLeft pal drawLeft) tie)
        (rightTemplate (cablePresentation pal w C colour).palette (cableRight pal drawRight)) (Fin.natAdd _ j) =
      ⟨_, rightTemplate (cablePresentation pal w C colour).palette (cableRight pal drawRight) j⟩ from family_right _ _ j]
    let := (cableRight pal drawRight j).fintypeV
    let := (cableRight pal drawRight j).fintypeE
    exact ofDrawing_conn (cableRight pal drawRight j).graph (cableRight pal drawRight j).drawing
      (cableRight pal drawRight j).kind (castDrawing_conn _ _ (connR _))

variable (good : MixedCode → Prop)
variable (hgood : ∀ code : RawCode, code.WellFormed pal.palette → code.IsPlane →
  good (baseCableGraph pal drawLeft drawRight tie bt s₀ code))
variable (blockOf : C → Bk) (hbt : ∀ x y, M bt x y = if blockOf x = blockOf y then 1 else 0)
variable (blockLocal : ∀ σ ∈ pal.palette.left ++ pal.palette.right, ∀ x : Fin σ.arity → Fin d,
  (∃ p p', blockOf (colour (x p) s₀) ≠ blockOf (colour (x p') s₀)) → σ.table x = 0)
variable (connL : ∀ i, DrawingConn (drawLeft i).graph) (connR : ∀ i, DrawingConn (drawRight i).graph)

include hgood hbt blockLocal connL connR in
/-- **The rooted planar compiler of width `w` with the block on the strand `s₀`.**
It is the rooted compilation `RootedHolantCompile` for the colour of the strand
`s₀`, for every `w > 0` and every `s₀`. -/
theorem rooted_base_cable_compile_on (hw : 0 < w) (tieId : M tie = 1) :
    RootedHolantCompileOn good pal F M ι (fun x => colour x s₀) blockOf := by
  refine ⟨⟨baseCableWriter pal drawLeft drawRight tie bt s₀, fun input => ?_, fun input c₀ => ?_⟩⟩
  · rw [baseCableWriter_run]
    have conn := baseCableGraph_connected pal drawLeft drawRight tie bt s₀ input.val input.property.1 connL connR
    refine ⟨⟨baseCableGraph_planarValid pal drawLeft drawRight tie bt s₀ hw input.val input.property.1
      input.property.2, conn, ?_⟩, hgood input.val input.property.1 input.property.2⟩
    obtain ⟨v⟩ := conn.nonempty
    exact v.pos
  · rw [baseCableWriter_run]
    exact (base_rooted_value pal drawLeft drawRight tie bt s₀ blockOf hbt blockLocal hw input.val input.property.1
      tieId c₀).trans (by rw [restrictBlockBy_strand])

end SymPlGH.Cable
