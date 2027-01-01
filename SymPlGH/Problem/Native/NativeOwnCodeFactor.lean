module

public import SymPlGH.Core.OwnCodeExchangeLaws
public import SymPlGH.Problem.Native.NativeOwnCodeSelfExchange
public import SymPlGH.Problem.Native.NativeCodeSeedFromWire
public import SymPlGH.Problem.Ordinary.OrdinaryCodeDiagramPlacement
public import SymPlGH.Problem.Native.NativeCopyPassageHalfBraid
public import SymPlGH.Problem.Native.NativeThreeCodeBank
public import SymPlGH.Problem.NativeFine.NativeFineDiagram

/-!
# Place the maximal code factor at its original two-site chart

The maximal code uses the genuine self passage on the occupied atom
chart. The literal seed retains the generators on that same chart.
The five-rail test uses the original self passage and a real COPY.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator Matrix
open scoped Classical Matrix

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} (D : FramedProductData P R)
  {C : Type} [Fintype C] [DecidableEq C] [Nonempty C] {n : ℕ} {word : Fin n → Bool}
  {J : Matrix (Fin n → Fin l ⊕ Fin r) C ℂ}
  {I : Type} [Fintype I] [DecidableEq I] {side : Bool} {colour : I ↪ Fin l ⊕ Fin r}

local notation "pal" => D.residuePalette
local notation "emb" => D.presentation.field.complexEmbedding

omit [Nonempty C] in
private theorem native_self_uniform_point (X : NativeProbeExchange pal emb word word J J) (a : C) :
    passageBlock X.exchange a a *ᵥ (fun _ : C => (1 : ℂ)) = fun _ => 1 := by
  funext c
  simpa only [Matrix.mulVec,dotProduct,mul_one,passageBlock,ite_true] using X.units.second c a a

/-- The pure self braid uses the genuine self cable three times
and the original value of the unit at its third strand. -/
theorem FramedProductData.native_own_code_probe_half_braid
    (control : CheckerboardEncoderControl pal side colour emb)
    (V : NativeProbePlacement pal colour emb side word J)
    (X : NativeProbeExchange pal emb word word J J)
    (finite : (ResidueBoundaryGadget.rays pal
      (operatorContour (fiveRailWord word word word) (fiveRailWord word word word))).Finite) :
    ProbeHalfBraid X.exchange X.exchange X.exchange := by
  have cable : X.exchange ∈ D.neutralCodeMapBank (Fin.append word word) (Fin.append word word)
      (orderedProductChart J J) (orderedProductChart J J) :=
    ⟨X.placement,emb X.scale,(map_ne_zero emb).mpr X.scaleLive,X.read⟩
  have copy : coordinateCopy (C := C) ∈ D.neutralCodeMapBank word (Fin.append word word)
      J (orderedProductChart J J) :=
    ⟨V.copy,emb V.copyScale,(map_ne_zero emb).mpr V.copyLive,V.copyRead⟩
  have wire : (1 : Matrix C C ℂ) ∈ D.neutralCodeMapBank word word J J :=
    ⟨V.identity,emb V.identityScale,(map_ne_zero emb).mpr V.identityLive,by
      simpa only [Matrix.mul_one] using V.identityRead⟩
  let unit : C → ℂ := fun _ => 1
  have live : unit ≠ 0 := fun h => one_ne_zero (congrFun h (Classical.choice ‹Nonempty C›))
  exact D.probeHalfBraid_of_nativeCopyPassages V.chartIso V.chartIso V.chartIso
    X.exchange X.exchange X.exchange X.iso X.coiso X.coiso X.coiso
    X.copyLeft X.copyRight X.copyLeft X.copyLeft X.units unit live
    (native_self_uniform_point D X) (native_self_uniform_point D X) cable cable cable copy copy wire wire wire
    control.mirror control.edge control.left control.right finite

namespace NativeProbeExchange

variable {D} {s : Bool} {L : Matrix (Fin 2 → Fin l ⊕ Fin r) C ℂ}
  (X : NativeProbeExchange D.residuePalette D.presentation.field.complexEmbedding
    (neutralChannelWord s) (neutralChannelWord s) L L)

omit [Fintype C] [DecidableEq C] [Nonempty C] in
private theorem code_pair_chart (L : Matrix (Fin 2 → Fin l ⊕ Fin r) C ℂ) :
    codePairInclusion L 2 = (orderedProductChart L L).submatrix id (twoCodeIndex C) := by
  rw [← codePairInclusion_concatenate L 1 1,codePairInclusion_one]
  rfl

omit [DecidableEq C] [Nonempty C] in
theorem codePairPlacement_sandwich (L : Matrix (Fin 2 → Fin l ⊕ Fin r) C ℂ)
    (E : Matrix (C × C) (C × C) ℂ) :
    codePairInclusion L 2 * E.submatrix (twoCodeIndex C) (twoCodeIndex C) * (codePairInclusion L 2)ᴴ =
      orderedProductChart L L * E * (orderedProductChart L L)ᴴ := by
  rw [code_pair_chart, Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv]
  rfl

omit [Nonempty C] in
/-- Placement of the code generator uses precisely the paid
self cable, keeping its signed current and field unit. -/
def placedOwnCodeExchange : SupportedNeutralOperator (R := pal) (side := s) emb
    (codePairInclusion L 2) (codePairInclusion L 2) (X.exchange.submatrix (twoCodeIndex C) (twoCodeIndex C)) := by
  have word : Fin.append (neutralChannelWord s) (neutralChannelWord s) = fun _ => s := by
    funext i
    fin_cases i <;> rfl
  refine ⟨X.placement.castWordsAndCurrents word word rfl rfl,emb X.scale,
    (map_ne_zero emb).mpr X.scaleLive,?_⟩
  rw [table_castWordsAndCurrents,X.read,codePairPlacement_sandwich]

end NativeProbeExchange

variable {D} {U X : Type} [Fintype X] [DecidableEq X]
  {target : Bool} {bankColour : X ↪ Fin l ⊕ Fin r} [Nonempty I]
  (Q : NativeUniformCodeModel D.residuePalette side colour D.presentation.field.complexEmbedding)
  (B : NativeBankShoreData Q)

local notation "Atom" => Fin Q.split.blockCount
local notation "host" => neutralChannelWord side
local notation "anchor" => Q.physicalCodeAtomProbeChart B.root

private alias ownWord_constant := SymPlGH.TwoSorted.neutralChannelWord_constant

private def exchangeRechart {u u' : Fin n → Bool}
    {G H : Matrix (Fin n → Fin l ⊕ Fin r) C ℂ} (e : u = u') (h : G = H)
    (Y : NativeProbeExchange pal emb u u G G) : NativeProbeExchange pal emb u' u' H H :=
  e ▸ h ▸ Y

omit [Nonempty C] in
private theorem exchange_rechart_matrix {u u' : Fin n → Bool}
    {G H : Matrix (Fin n → Fin l ⊕ Fin r) C ℂ} (e : u = u') (h : G = H)
    (Y : NativeProbeExchange pal emb u u G G) : (exchangeRechart e h Y).exchange = Y.exchange := by
  subst u' H
  rfl

omit [Nonempty C] [Fintype X] [DecidableEq X] in
private def probeRechart {u u' : Fin n → Bool}
    {G H : Matrix (Fin n → Fin l ⊕ Fin r) C ℂ} (e : u = u') (h : G = H)
    (V : NativeProbePlacement pal colour emb side u G) : NativeProbePlacement pal colour emb side u' H :=
  e ▸ h ▸ V

omit [Nonempty I] [Nonempty C] [Fintype X] [DecidableEq X] in
private theorem probe_rechart_heq {u u' : Fin n → Bool}
    {G H : Matrix (Fin n → Fin l ⊕ Fin r) C ℂ} (e : u = u') (h : G = H)
    (V : NativeProbePlacement pal colour emb side u G) : HEq (probeRechart e h V) V := by
  subst u' H
  rfl

set_option maxRecDepth 1750 in
/-- Assemble the regular-bank factor from the original generated probes.
The chosen seed and marked self exchange read the literal source chart,
with separate rays at the self braid and the requested bank shore. -/
theorem FramedProductData.exists_ownCodeRegularBankFactor_withUnit
    (V : NativeProbePlacement pal colour emb side host anchor)
    (vacuum : ∀ a : Atom, passageBlock V.passage B.root a = Q.split.codeAtom a)
    (source : U → NativeProbePlacement pal bankColour emb target host anchor)
    (finiteSelf : (ResidueBoundaryGadget.rays pal
      (operatorContour (Fin.append host host) (Fin.append host host))).Finite)
    (finiteBraid : (ResidueBoundaryGadget.rays pal
      (operatorContour (fiveRailWord host host host) (fiveRailWord host host host))).Finite)
    (finiteBank : (ResidueBoundaryGadget.rays pal
      (operatorContour (fiveRailWord host host (fun _ : Fin 1 => target))
        (fiveRailWord host host (fun _ : Fin 1 => target)))).Finite) :
    ∃ F : NativeRegularBankFactor D target bankColour U Atom,
      F.width = 2 ∧ F.shore = side ∧
        HEq ((F.placement.inclusion 1).submatrix id (oneCodeIndex Atom).symm) anchor ∧
        (∀ u, HEq (F.probes u) (source u)) ∧ CodeDiagramWord.UnitRead F.seed := by
  let _ : Nonempty Atom := ⟨B.root⟩
  have blocks := checkerboardBlockProjections_of_copyNatural V.passage V.iso V.coiso V.copyNatural V.probeUnit
  have picked (g a : Atom) : passageBlock V.passage g a * Q.split.codeAtom a =
      if g = B.root then Q.split.codeAtom a else 0 := by
    rw [← vacuum a, blocks.columnProduct]
    by_cases same : g = B.root <;> simp [same]
  obtain ⟨Y,_,adj,inv,diag⟩ := Q.exists_paidOwnCodeSelfExchange B.root V B.control vacuum picked
    B.finiteHost finiteSelf
  let S := ordinaryCodeSeed B.root Y.exchange
  have exchangeRead : S.exchange = Y.exchange.submatrix (twoCodeIndex Atom) (twoCodeIndex Atom) := rfl
  have seedCopy := ordinaryCodeSeed_copyRead B.root Y.exchange
  have seedUnit := ordinaryCodeSeed_unitRead B.root Y.exchange
  have seedVacuum := ordinaryCodeSeed_vacuumRead B.root Y.exchange
  have edit : SupportedNeutralOperator (R := pal) (side := side) emb
      (codePairInclusion anchor 2) (codePairInclusion anchor 2) S.exchange := Y.placedOwnCodeExchange
  obtain ⟨L,chart⟩ := Q.exists_nativeCodeDiagramPlacement_of_neutralWire_withChart B.root S
    seedCopy seedUnit seedVacuum B.line B.typed B.control.complete B.control.wire B.control.wireScale
    B.control.wireScale.ne_zero B.control.readWire edit
  let e : host = fun _ : Fin (2*1) => side := ownWord_constant side
  have braid := D.native_own_code_probe_half_braid B.control V Y finiteBraid
  have both := successiveCablePassage_unitary Y.exchange Y.exchange Y.iso Y.coiso Y.iso Y.coiso
  have copy : MatrixPassNatural Y.exchange (successiveCablePassage Y.exchange Y.exchange)
      (coordinateCopy (C := Atom)) := by
    simpa only [Matrix.conjTranspose_conjTranspose] using Y.copyLeft.adjoint both.2 Y.iso
  have fixed (c : Atom) (a : Fin 2 → Atom) :
      S.exchange a (fun _ => c) = if a = (fun _ => c) then 1 else 0 := by
    have h := congrFun₂ diag (twoCodeIndex Atom a) c
    rw [Matrix.mul_apply] at h
    simp only [coordinateCopy,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at h
    have eq : (twoCodeIndex Atom a) = (c,c) ↔ a = (fun _ => c) := by
      change _ = twoCodeIndex Atom (fun _ => c) ↔ _
      exact (twoCodeIndex Atom).injective.eq_iff
    change Y.exchange (twoCodeIndex Atom a) (c,c) = _
    simpa only [eq] using h
  let F : NativeRegularBankFactor D target bankColour U Atom := {
    width := 2
    shore := side
    seed := S
    placement := L
    probes u := probeRechart e chart.symm (source u)
    exchange := exchangeRechart e chart.symm Y
    exchangeRead := by rw [exchange_rechart_matrix,exchangeRead]
    square := by
      rw [exchangeRead,Matrix.submatrix_mul_equiv,inv,Matrix.submatrix_one_equiv]
    braid := satisfiesAdjacentBraid_of_selfProbeHalfBraid _ braid
    adjoint := by rw [exchangeRead,Matrix.conjTranspose_submatrix,adj]
    fixed := fixed
    copyRead := seedCopy
    natural := satisfiesCopyNaturality_of_selfProbeCopy _ copy
    finite := e ▸ finiteBank }
  exact ⟨F,rfl,rfl,heq_of_eq chart,(fun u => probe_rechart_heq e chart.symm (source u)),seedUnit⟩

end SymPlGH.TwoSorted
