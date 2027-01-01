module

public import SymPlGH.Problem.CablePairRooted

/-!
# The writer of the compiled cable with two roots

The network with the two free roots `0`, `1` is printed in polynomial time from
the numeric rows of a code (`pairNetOfBy`, `fp_pairNetOfBy`); on the numeric
form of a code it is the gate network `pairRootNetworkBy` (`pairNetOfBy_eq`),
and for the cable of a code it ties the roots to the strands `s₀`, `s₁`
(`pairNetOfBy_cable`). The writer of the compiled cable with two roots of a
plane input (`pairCableWriter`) prints `((0, 1), pairCableGraph …)`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Cable

open PlanarHom PlanarHom.MultiGraph PlanarHom.Complexity PlanarHom.Complexity.MixedCode PlanarHom.FixedGadgetNetwork
open PlanarHom.GraphComponentCode PlanarHom.Complexity.PairProjectionMachines
open SymPlGH.OrderedGateFamily SymPlGH.HolantNetwork SymPlGH.Statement SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact SymPlGH.Bridge PlanarCounting.Statement
open scoped Classical

/-- The network with the two free roots tied to the variables `tg₀ part`,
`tg₁ part`, from a base count and the numeric rows. -/
def pairNetOfBy (L t₀ t₁ V : ℕ) (tg₀ tg₁ : List ℕ → ℕ) (lrows rrows : List NumericRow) : Network where
  base := ⟨2 + V, (parts ⟨V, (lrows ++ rrows).flatMap numericRowEdges, []⟩).map (fun part => (0, 2 + tg₀ part, t₀)) ++
    (parts ⟨V, (lrows ++ rrows).flatMap numericRowEdges, []⟩).map (fun part => (1, 2 + tg₁ part, t₁)), []⟩
  gates := (lrows ++ rrows.map fun r => (L + r.1, r.2)).map (NumericRow.shift 2)

/-- Adding two is polynomial-time computable. -/
theorem fp_twoPlus : FP BitEncoding.nat BitEncoding.nat (fun x => 2 + x) :=
  ((fp_const _ BitEncoding.nat 2).pair (fp_id BitEncoding.nat)).comp BinaryArithmetic.fp_addition

/-- Shifting a row by two is polynomial-time computable. -/
theorem fp_shiftRowTwo : FP gateEncoding gateEncoding (NumericRow.shift 2) :=
  ((fp_fst BitEncoding.nat BitEncoding.nat.list).pair ((fp_snd BitEncoding.nat BitEncoding.nat.list).comp
    (PlanarHom.ListMapMachines.fp_map _ _ _ fp_twoPlus))).transportOutput (fun _ => rfl)

/-- The two-rooted gate network is polynomial-time computable from polynomial-time computable
    ingredients. -/
theorem fp_pairNetOfBy {α : Type} {ea : Complexity.BitEncoding α} (L t₀ t₁ : ℕ) {tg₀ tg₁ : List ℕ → ℕ}
    (htg₀ : FP BitEncoding.nat.list BitEncoding.nat tg₀) (htg₁ : FP BitEncoding.nat.list BitEncoding.nat tg₁)
    {V : α → ℕ} {lrows rrows : α → List NumericRow}
    (hV : FP ea BitEncoding.unaryNat V) (hl : FP ea gateEncoding.list lrows) (hr : FP ea gateEncoding.list rrows) :
    FP ea networkEncoding (fun a => pairNetOfBy L t₀ t₁ (V a) tg₀ tg₁ (lrows a) (rrows a)) := by
  have rows := (hl.pair hr).comp (ListMutationMachines.fp_append gateEncoding)
  have edges : FP ea edgeItemEncoding.list (fun a => (lrows a ++ rrows a).flatMap numericRowEdges) :=
    ((rows.comp (PlanarHom.ListMapMachines.fp_map _ _ _ fp_numericRowEdges)).comp
      (ListFlattenMachines.fp_flatten _)).congr (fun a => by simp [List.flatMap_def])
  have graph : FP ea MixedCode.encoding
      (fun a => (⟨V a, (lrows a ++ rrows a).flatMap numericRowEdges, []⟩ : MixedCode)) :=
    (hV.pair (edges.pair (fp_const _ unaryItemEncoding.list []))).transportOutput (fun _ => rfl)
  have item₀ : FP BitEncoding.nat.list edgeItemEncoding (fun part : List ℕ => (0, 2 + tg₀ part, t₀)) :=
    ((fp_const _ BitEncoding.nat 0).pair ((htg₀.comp fp_twoPlus).pair
      (fp_const _ BitEncoding.nat t₀))).transportOutput (fun _ => rfl)
  have item₁ : FP BitEncoding.nat.list edgeItemEncoding (fun part : List ℕ => (1, 2 + tg₁ part, t₁)) :=
    ((fp_const _ BitEncoding.nat 1).pair ((htg₁.comp fp_twoPlus).pair
      (fp_const _ BitEncoding.nat t₁))).transportOutput (fun _ => rfl)
  have ps := graph.comp GraphComponentMachines.fp_parts
  have rootEdges := ((ps.comp (PlanarHom.ListMapMachines.fp_map _ _ _ item₀)).pair
    (ps.comp (PlanarHom.ListMapMachines.fp_map _ _ _ item₁))).comp (ListMutationMachines.fp_append edgeItemEncoding)
  have vertices : FP ea BitEncoding.unaryNat (fun a => 2 + V a) :=
    ((hV.comp UnaryArithmeticMachines.fp_succ).comp UnaryArithmeticMachines.fp_succ).congr
      (fun _ => by simp only [Function.comp_apply]; omega)
  have base : FP ea MixedCode.encoding
      (fun a => (⟨2 + V a, (parts ⟨V a, (lrows a ++ rrows a).flatMap numericRowEdges, []⟩).map
        (fun part => (0, 2 + tg₀ part, t₀)) ++ (parts ⟨V a, (lrows a ++ rrows a).flatMap numericRowEdges, []⟩).map
        (fun part => (1, 2 + tg₁ part, t₁)), []⟩ : MixedCode)) :=
    (vertices.pair (rootEdges.pair (fp_const _ unaryItemEncoding.list []))).transportOutput (fun _ => rfl)
  have gates : FP ea gateEncoding.list
      (fun a => (lrows a ++ (rrows a).map fun r => (L + r.1, r.2)).map (NumericRow.shift 2)) :=
    ((hl.pair (hr.comp (PlanarHom.ListMapMachines.fp_map _ _ _ (fp_shiftLabel L)))).comp
      (ListMutationMachines.fp_append gateEncoding)).comp (PlanarHom.ListMapMachines.fp_map _ _ _ fp_shiftRowTwo)
  exact (base.pair gates).transportOutput (fun _ => rfl)

/-- On the numeric form of a code, the network from rows is the gate network
with the two free roots. -/
theorem pairNetOfBy_eq (L t₀ t₁ : ℕ) (tg₀ tg₁ : List ℕ → ℕ) (code : RawCode)
    (leftCount : ∀ x : Fin code.edgeCount, (sidePorts code.left).count x = 1) :
    pairNetOfBy L t₀ t₁ (numericVertices code.toNumeric) tg₀ tg₁ code.toNumeric.2.1 code.toNumeric.2.2 =
      pairRootNetworkBy L t₀ t₁ tg₀ tg₁ code := by
  have hv : numericVariableGraph code.toNumeric = variableGraph code := numericVariableGraph_eq code leftCount
  show (⟨⟨2 + numericVertices code.toNumeric,
      (parts (numericVariableGraph code.toNumeric)).map (fun part => (0, 2 + tg₀ part, t₀)) ++
      (parts (numericVariableGraph code.toNumeric)).map (fun part => (1, 2 + tg₁ part, t₁)), []⟩,
      (numericGates L code.toNumeric).map (NumericRow.shift 2)⟩ : Network) =
    ⟨⟨2 + code.edgeCount, pairRootEdgesBy t₀ t₁ tg₀ tg₁ code, []⟩,
      code.left.map (rowGate 0 2) ++ code.right.map (rowGate L 2)⟩
  rw [hv, numericVertices_eq code leftCount]
  simp only [numericGates, RawCode.toNumeric, List.map_map, List.map_append, pairRootEdgesBy]
  congr 2
  · apply List.map_congr_left
    intro row _
    simp [rowGate, Row.toNumeric, NumericRow.shift]
  · apply List.map_congr_left
    intro row _
    simp [rowGate, Row.toNumeric, NumericRow.shift]

variable {w : ℕ}

/-- The two-rooted gate network of the cable of a code is the two-rooted cable network. -/
theorem pairNetOfBy_cable (L t₀ t₁ : ℕ) (s₀ s₁ : Fin w) (code : RawCode)
    (leftCount : ∀ x : Fin code.edgeCount, (sidePorts code.left).count x = 1) :
    pairNetOfBy L t₀ t₁ (numericVertices code.toNumeric * w) (cableTarget w s₀) (cableTarget w s₁)
      (code.toNumeric.2.1.map (numericCableRow w false 0)) (code.toNumeric.2.2.map (numericCableRow w true 0)) =
      pairRootNetworkBy L t₀ t₁ (cableTarget w s₀) (cableTarget w s₁) (cableCode w code) := by
  have h1 := numericVertices_eq (cableCode w code) (cable_leftCount code leftCount)
  rw [numericVertices_eq code leftCount, ← pairNetOfBy_eq L t₀ t₁ _ _ (cableCode w code)
    (cable_leftCount code leftCount), h1, cableCode_toNumeric]
  rfl

variable {d b : ℕ} (pal : Presentation d) {F : ExactFieldPresentation}
variable {C : Type} [Fintype C] {M : Fin b → Matrix C C F.K} {colour : Fin d ≃ (Fin w → C)}
variable {ι : pal.K →+* F.K}
variable (drawLeft : ∀ i : Fin pal.palette.left.length, CableDrawing w ι M colour false (pal.palette.left.get i))
variable (drawRight : ∀ i : Fin pal.palette.right.length, CableDrawing w ι M colour true (pal.palette.right.get i))
variable (tie bt₀ bt₁ : Fin b) (s₀ s₁ : Fin w)

/-- The input encoding of a graph with two roots. -/
abbrev pairRootedBits := (PlanarHom.Complexity.BitEncoding.nat.prod PlanarHom.Complexity.BitEncoding.nat).prod
  MixedCode.encoding

/-- The two-rooted cable graph with its roots is polynomial-time computable. -/
theorem fp_pairCable :
    FP (PlanarHom.Complexity.BitEncoding.ofLocal (planeInputBitEncoding pal)) pairRootedBits
      (fun input : PlaneInput pal => ((0, 1), pairCableGraph pal drawLeft drawRight tie bt₀ bt₁ s₀ s₁ input.val)) := by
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
  have h := (numeric.comp (fp_pairNetOfBy (cablePresentation pal w C colour).palette.left.length bt₀.val bt₁.val
    (fp_cableTarget s₀) (fp_cableTarget s₁) V lr rr)).comp
    (fp_compile (templates (drawnFamily (cablePresentation pal w C colour).palette
      (cableLeft pal drawLeft) (cableRight pal drawRight) tie)))
  have roots : FP (PlanarHom.Complexity.BitEncoding.ofLocal (planeInputBitEncoding pal))
      (PlanarHom.Complexity.BitEncoding.nat.prod PlanarHom.Complexity.BitEncoding.nat) (fun _ => ((0 : ℕ), (1 : ℕ))) :=
    (fp_const _ PlanarHom.Complexity.BitEncoding.nat 0).pair (fp_const _ PlanarHom.Complexity.BitEncoding.nat 1)
  exact (roots.pair h).congr (fun input => by
    simp only [Function.comp_apply]
    rw [pairNetOfBy_cable _ _ _ s₀ s₁ _ input.property.1.2.2.1])

/-- **The writer of the compiled cable with two roots.** -/
def pairCableWriter :
    Program (PlaneInput pal) ((ℕ × ℕ) × MixedCode) (planeInputBitEncoding pal) pairRootedBits.toFinEncoding :=
  (fp_pairCable pal drawLeft drawRight tie bt₀ bt₁ s₀ s₁).toLocalProgram _ (fun _ => rfl)

/-- The pair cable writer writes the cable pair. -/
theorem pairCableWriter_run (input : PlaneInput pal) :
    (pairCableWriter pal drawLeft drawRight tie bt₀ bt₁ s₀ s₁).run input =
      ((0, 1), pairCableGraph pal drawLeft drawRight tie bt₀ bt₁ s₀ s₁ input.val) :=
  PlanarHom.Complexity.FP.toLocalProgram_run _ _ _ input

end SymPlGH.Cable
