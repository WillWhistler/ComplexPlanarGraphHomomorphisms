module

public import SymPlGH.Problem.HolantRootedConnected
public import SymPlGH.Problem.HolantRootedWriter
public import SymPlGH.Problem.HolantDrawnCompile
public import SymPlGH.Hardness.Ordinary.RootedCompile

/-!
# The rooted planar compiler of a palette of drawn signatures

The writer prints the compiled network with the free root `0` from the numeric
form of a plane code; the printed graph is plane (`rootedGraph_planarValid`),
connected (`rootedGraph_connected`) and its rooted value at every colour is the
Holant value of the palette restricted to the block of that colour
(`rootedValue_eq_holant`). Together these are the rooted compilation
`RootedHolantCompile` (`rooted_holant_compile_on`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.HolantNetwork

open PlanarHom PlanarHom.MultiGraph PlanarHom.Complexity PlanarHom.Complexity.MixedCode PlanarHom.FixedGadgetNetwork
open SymPlGH.OrderedGateFamily SymPlGH.Statement SymPlGH.Complexity.Structured
open SymPlGH.Bridge PlanarCounting.Statement SymPlGH.MixedRootedClass SymPlGH.Hardness.Ordinary
open scoped Classical

variable {d b : ℕ} (pal : Presentation d) {F : ExactFieldPresentation}
variable {C Bk : Type} [Fintype C] {M : Fin b → Matrix C C F.K} {colour : Fin d ≃ C}
variable {ι : pal.K →+* F.K}
variable (drawLeft : ∀ i : Fin pal.palette.left.length, BinaryDrawing ι M colour (pal.palette.left.get i))
variable (drawRight : ∀ i : Fin pal.palette.right.length, BinaryDrawing ι M colour (pal.palette.right.get i))
variable (tie bt : Fin b)

/-- The rooted compiled graph of a plane input, printed from its numeric form. -/
theorem fp_rootedPair :
    FP (PlanarHom.Complexity.BitEncoding.ofLocal (planeInputBitEncoding pal))
      (PlanarHom.Complexity.BitEncoding.nat.prod MixedCode.encoding)
      (fun input : PlaneInput pal => (0, rootedGraph pal.palette drawLeft drawRight tie bt input.val)) := by
  have numeric : FP (PlanarHom.Complexity.BitEncoding.ofLocal (planeInputBitEncoding pal))
      (PlanarHom.Complexity.BitEncoding.ofLocal numericCodeBitEncoding)
      (fun input : PlaneInput pal => input.val.toNumeric) :=
    FP.ofLocalProgram (Gaussian.rawCodeToNumericProgram.comp
      (Program.ofPolytime (planeInputBitEncoding pal) rawCodeBitEncoding Subtype.val
        (ClosedOfficialEncoding.planeInput_rawCode_polytime pal)))
  have h := (numeric.comp (fp_numericRootNetwork pal.palette.left.length bt.val)).comp
    (fp_compile (templates (rootedFamily pal.palette drawLeft drawRight tie bt)))
  exact ((fp_const _ PlanarHom.Complexity.BitEncoding.nat 0).pair h).congr (fun input => by
    simp only [Function.comp_apply]
    rw [numericRootNetwork_eq _ _ _ input.property.1.2.2.1])

/-- **The rooted writer**: the free root `0` and the rooted compiled graph. -/
def rootedWriter :
    Program (PlaneInput pal) (ℕ × MixedCode) (planeInputBitEncoding pal)
      (PlanarHom.Complexity.BitEncoding.nat.prod MixedCode.encoding).toFinEncoding :=
  (fp_rootedPair pal drawLeft drawRight tie bt).toLocalProgram _ (fun _ => rfl)

/-- The rooted writer returns root zero and the rooted graph. -/
theorem rootedWriter_run (input : PlaneInput pal) :
    (rootedWriter pal drawLeft drawRight tie bt).run input =
      (0, rootedGraph pal.palette drawLeft drawRight tie bt input.val) :=
  PlanarHom.Complexity.FP.toLocalProgram_run _ _ _ input

variable (good : MixedCode → Prop)
variable (hgood : ∀ code : RawCode, code.WellFormed pal.palette → code.IsPlane →
  good (rootedGraph pal.palette drawLeft drawRight tie bt code))
variable (blockOf : C → Bk) (hbt : ∀ x y, M bt x y = if blockOf x = blockOf y then 1 else 0)
variable (blockLocal : ∀ σ ∈ pal.palette.left ++ pal.palette.right, ∀ x : Fin σ.arity → Fin d,
  (∃ p q, blockOf (colour (x p)) ≠ blockOf (colour (x q))) → σ.table x = 0)
variable (hconnL : ∀ i, PortConnected (drawLeft i).graph) (hconnR : ∀ i, PortConnected (drawRight i).graph)

include hgood hbt blockLocal hconnL hconnR in
/-- **The rooted planar compiler of a palette of drawn signatures**: when the
signatures vanish off the blocks of `blockOf`, the block tie `bt` is the block
indicator, the stem label `tie` is the identity, and every vertex of every
drawing is joined to a port. -/
theorem rooted_holant_compile_on (tieId : M tie = 1) :
    RootedHolantCompileOn good pal F M ι colour blockOf := by
  refine ⟨⟨rootedWriter pal drawLeft drawRight tie bt, fun input => ?_, fun input c₀ => ?_⟩⟩
  · rw [rootedWriter_run]
    have well := input.property.1
    have conn := rootedGraph_connected pal.palette drawLeft drawRight tie bt hconnL hconnR input.val well
    refine ⟨⟨rootedGraph_planarValid pal.palette drawLeft drawRight tie bt input.val well input.property.2,
      conn, ?_⟩, hgood input.val well input.property.2⟩
    obtain ⟨v⟩ := conn.nonempty
    exact v.pos
  · rw [rootedWriter_run]
    exact rootedValue_eq_holant (drawLeft := drawLeft) (drawRight := drawRight) (bt := bt) blockOf hbt blockLocal
      input.val input.property.1 tieId c₀

end SymPlGH.HolantNetwork
