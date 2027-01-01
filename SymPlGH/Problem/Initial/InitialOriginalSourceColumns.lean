module

public import SymPlGH.Problem.Initial.InitialLeftMixedSourceColumns
public import SymPlGH.Problem.Initial.InitialRightMixedSourceColumns
public import SymPlGH.Problem.Initial.InitialNativeRailEnds

/-!
# Read the original marked source columns
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.Bridge.RotationWheel SymPlGH.NativeOwner
open SymPlGH.TwoSorted FieldReaderCycle FramedProductData RightEntranceCarriers
open SymPlGH.TwoSorted.NativeSourceOneRoster SymPlGH.TwoSorted.NativeSourceOneRoster.EntranceCompletion
open PlanarHom MultiGraph PlanarHom.MultiGraph.PlaneDrawing SymPlGH.PlaneDrawing Kasteleyn PlanarityLRRealization
open scoped Classical Matrix BigOperators

variable {q period phasePeriod : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {D : FramedProductData P R} [Nonempty (Fin q)]
  {LM : NativeUniformCodeModel (P := D.transpose.presentation) D.transpose.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
    D.presentation.field.complexEmbedding}
  {QM : NativeUniformCodeModel (P := D.transpose.presentation) D.transpose.residuePalette true
    (rightCarryColour q q) D.presentation.field.complexEmbedding}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
    D.presentation.field.complexEmbedding}
  {Q : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (rightCarryColour q q) D.presentation.field.complexEmbedding}
  (ML : NativeBankShoreData LM) (MR : NativeBankShoreData QM)
  (DL : NativeBankShoreData L) (DR : NativeBankShoreData Q)
  (M : D.transpose.RightEntranceCarriers MR.control period phasePeriod)
  (C : D.RightEntranceCarriers DR.control period phasePeriod)
  (divides : phasePeriod ∣ period) (twoPower : ∃ a : ℕ, phasePeriod = 2^a)
  (x : FieldedNonzeroConnectedInput D.residuePalette)

local notation "graph" => x.val.val.val.val.graph
local notation "roster" => initialMixedSourceRoster ML MR DL DR M C divides
local notation "slot" => initialMixedSourceSlot MR DR M C divides twoPower x

local notation "run" => ((fieldedNonzeroConnectedSeedProgram D.residuePalette).run x).val
local notation "G" => checkerboardNativeRailSkeleton graph (run).success (run).seed
local notation "Raw" => EntranceWithHosts (fun e => (initialMixedOriginalSegment ML MR DL DR M C divides ((slot) e)).Index) (Fin q)

local notation "Site" => PublicExteriorSite graph
local notation "Wire" => CheckerboardNativeWire graph (run).success
local notation "Outlet[" v "]" => {e : Wire // (G).src e = .inl v}
/-- One coefficient for each original exterior mark and angle. -/
def initialOriginalExteriorCoefficient : Site → Fin q → ℂ
  | .inl v => originalLeftSiteCoefficient MR M divides twoPower x v
  | .inr v => OriginalRightSiteDecoder.originalRightSiteCoefficient (DR := DR) (C := C) (divides := divides)
      (twoPower := twoPower) (x := x) (v := v)

/-- The marked colour selects the original signed and host columns
on the actual outgoing wires of the same site. -/
def initialOriginalExteriorColumn : ∀ (v : Site) (e : Outlet[v]), Fin q → (Raw) e.val → ℂ
  | .inl v, e => originalLeftMixedColumn ML MR DL DR M C divides twoPower x v e
  | .inr v, e => OriginalRightSiteDecoder.originalRightMixedColumn
      (initialMixedRightCutRead ML MR DL DR M C divides twoPower x v) e

local notation "coeff" => initialOriginalExteriorCoefficient MR DR M C divides twoPower x
local notation "columns" => initialOriginalExteriorColumn ML MR DL DR M C divides twoPower x

omit [Nonempty (Fin q)] in
theorem sourceSite_exists (w : Wire) : ∃ v : Site, (G).src w = .inl v :=
  checkerboardNativeRailSkeleton_src_site graph (run).success (run).seed w

/-- The source site of a wire. -/
def initialOriginalWireSite (w : Wire) : Site := Classical.choose (sourceSite_exists x w)

omit [Nonempty (Fin q)] in
/-- The source of each wire is its original wire site. -/
theorem initialOriginalWireSite_owns (w : Wire) : (G).src w = .inl (initialOriginalWireSite x w) :=
  Classical.choose_spec (sourceSite_exists x w)

/-- The same exterior column at a wire, indexed by the one global
assignment of exterior colours. -/
def initialOriginalWireColumn (σ : Site → Fin q) (e : Wire) : (Raw) e → ℂ :=
  let v := initialOriginalWireSite x e
  (columns) v ⟨e,initialOriginalWireSite_owns x e⟩ (σ v)


end SymPlGH.Record
