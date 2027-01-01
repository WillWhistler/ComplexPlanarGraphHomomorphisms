module

public import SymPlGH.Even.Direct.RouteEntry.RouteEntryDomR
public import SymPlGH.Even.Direct.RouteWalk.RouteWalkFamFacts
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Util.KernelTerms

/-!
# The points of the domain of a text of the route pass the domain program of its entry

Lemmas 14.36 and 14.37. At every input, the codes of every
point of the domain of the text of the walk lie in the domain of the entry (`routeFam_hRD`), which the program of the
domain accepts (`routeDomPAt_of_dom`): `routeDomPAt_of_rwD`. Hence the image of the domain of the text under its codes
(`RouteDzImage`) lies in the tuples accepted by the program (`routeDzImage_dom`) and contains the codes of every point
of the domain (`routeDzImage_mem`): the domain `D` of the facts of a context with its conditions `hDdom` and `hDz`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB)
open scoped BigOperators

section Route

open SymPlGH.Bridge SymPlGH.Core SymPlGH.UnitEquation SymPlGH.TwoSorted SymPlGH.Record
open SymPlGH.Evaluation.Odd SymPlGH.Decision.Spaces
open SymPlGH.Source SymPlGH.Record.Direct.CoreProg
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.Decision.Even.Exist
open SymPlGH.Record.Direct.CutGraph

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

variable (d : ℕ) [NumberField (Fld D d)] [DecidableEq (routeLetters X).K.K] {n : ℕ}
  (Cp : FramedCyclicPresentation D n) (finite : Cp.HasFiniteRawType)

set_option quotPrecheck false
set_option hygiene false

local notation "𝐂" => routeTD X (routeTyping X)
local notation "𝐂₀" => routeDatumAt X (routeTyping X)
local notation "𝐟" => rangeSection (routeLetters X).K
local notation "𝐜" => starRingEnd (routeLetters X).K.K
local notation "𝐗" => (routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table
local notation "𝔞" => copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X)
  (routeSort_full X))
local notation "𝐩" => fun x => ((routeDesignAt X d Cp finite).replay.run x).1
local notation "𝐡𝐩" => routeReaders_pos X (routeML X)
local notation "𝐓𝐏" => letterSrcTablePieces (transportLabel := (routeTable X (routeTyping X)).transportLabel)
  (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
  (routeTableSide X).NT.listOne
local notation "𝐏𝐟" => routeFamPf X 𝐩 𝐡𝐩 (fun _ => 𝐓𝐏) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite)
  (routeEnvS X d Cp finite)
local notation "𝐜𝐟" => routeFamCf X 𝐩 𝐡𝐩 (routeEnvS X d Cp finite)
local notation "𝐡𝐄" => fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose_spec
local notation "DT" x:max => rwD 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) 𝐂₀
  (routeTwist X (routeTyping X)) 𝔞 (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X))
  (le_refl _) (routeML X) 𝐗 (routeSlotTwistR X) (𝐏𝐟 x) (𝐜𝐟 x) ((𝐡𝐄) x)
local notation "CZ" x:max => rwCz 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) 𝐂₀ (le_refl _)
  (textLabelCode (routeTDatum X)) 𝐗 (𝐏𝐟 x) (𝐜𝐟 x) ((𝐡𝐄) x)

/-- **The codes of every point of the domain of the text of the walk at an input pass the domain program of the
entry** (Lemmas 14.36 and 14.37): they lie in the domain of the entry (`routeFam_hRD`), which the program accepts
(`routeDomPAt_of_dom`). -/
theorem routeDomPAt_of_rwD (x : Input D) (t) (ht : (DT x) t) :
    (routeDomPAt X d Cp finite).run (x, List.ofFn ((CZ x) t)) = true := by
  have h := routeFam_hRD X (readerCount_le_textLabelCount (routeTDatum X)) (routeML X) 𝐏𝐟 𝐜𝐟 (𝐡𝐄) x t ht
  kernel_exact kapp% (routeDomPAt_of_dom X d Cp finite x (List.ofFn ((CZ x) t))) h

/-- **The image of the domain of the text of the walk at an input under its codes.** -/
def RouteDzImage (x : Input D) :
    (Fin ((fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose) x).length →
      Fin (textLabelCount (routeTDatum X))) → Prop :=
  fun zc => ∃ t, (DT x) t ∧ (CZ x) t = zc

/-- **The image of the domain under its codes passes the domain program of the entry**: the condition `hDdom` of
the facts of a context at the image. -/
theorem routeDzImage_dom (x : Input D) :
    ∀ z, RouteDzImage X d Cp finite x z → (routeDomPAt X d Cp finite).run (x, List.ofFn z) = true := by
  rintro _ ⟨t, ht, rfl⟩
  kernel_exact kapp% (routeDomPAt_of_rwD X d Cp finite x t) ht

/-- **The codes of every point of the domain lie in its image**: the condition `hDz` of the facts of a context at
the image. -/
theorem routeDzImage_mem (x : Input D) (t) (ht : (DT x) t) : RouteDzImage X d Cp finite x ((CZ x) t) :=
  ⟨t, ht, rfl⟩

end Route

end SymPlGH.Record.Direct
