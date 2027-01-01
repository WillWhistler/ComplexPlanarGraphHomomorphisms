module

public import SymPlGH.Problem.Native.NativeOriginalOwnCodeProbe
public import SymPlGH.Problem.Native.NativeSignedCodePlacement
public import SymPlGH.Problem.CurrentMatrixHostCube
public import SymPlGH.Core.RestrictedProbePassageLaw

/-!
# Generate the opposite-source probe on the original maximal code

The paired physical source crossing is taken at one exact
source. Its restriction to the same maximal atom chart uses
the native signed code passage and actual field price. The
physical unit and COPY are preserved in the original order.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.TwoSorted

open SymPlGH CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator Matrix
open scoped Classical Matrix Kronecker

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]

private theorem signedSourceCable_uniformHost
    (S : Matrix (I × I) (I × I) ℂ) (u : ProbeExchangeUnits S) (sIso : Sᴴ * S = 1)
    (sCoiso : S * Sᴴ = 1) (J : Matrix (I × I) G ℂ) (jIso : Jᴴ * J = 1)
    (smallIso : let C := restrictProbePassage J (successiveCablePassage S S)ᴴ; Cᴴ * C = 1)
    (g a : G) :
    let L := (restrictProbePassage J (successiveCablePassage S S)ᴴ)ᴴ
    passageBlock L g a *ᵥ (1 : I → ℂ) = if g = a then 1 else 0 := by
  intro L
  let t := unitCarrierPassage (H := I)
  let η : Matrix I Unit ℂ := Matrix.of fun _ _ => 1
  have point : S * ((1 : Matrix I I ℂ) ⊗ₖ η) = (η ⊗ₖ (1 : Matrix I I ℂ)) * tᴴ := by
    rw [matrixCarrierNaturality_iff_block]
    intro b c
    ext x ⟨⟩
    change (∑ y : I, S (x,b) (c,y) * 1) = ∑ z : Unit, (1 : ℂ) * tᴴ (z,b) (c,())
    have rhs : (∑ z : Unit, (1 : ℂ) * tᴴ (z,b) (c,())) = if b = c then 1 else 0 := by
      rw [Fintype.sum_unique,one_mul]
      change star ((1 : Matrix I I ℂ) c b) = _
      by_cases same : b = c
      · subst b; simp
      · simp [same,Ne.symm same]
    rw [rhs]
    simpa only [mul_one] using u.second x b c
  have natural := successiveCablePassage_carrierNaturality tᴴ tᴴ S S η point point
  let T := unitCarrierPassage (H := I × I)
  have pair : successiveCablePassage tᴴ tᴴ = Tᴴ := by
    ext ⟨⟨⟩,b,d⟩ ⟨⟨a,c⟩,⟨⟩⟩
    change ((passageBlock tᴴ b a) * (passageBlock tᴴ d c)) () () = _
    rw [Matrix.mul_apply,Fintype.sum_unique]
    change star ((1 : Matrix I I ℂ) a b) * star ((1 : Matrix I I ℂ) c d) =
      star ((1 : Matrix (I × I) (I × I) ℂ) (a,c) (b,d))
    by_cases left : a = b <;> by_cases right : c = d <;> simp [Matrix.one_apply,left,right]
  rw [pair] at natural
  have uT := unitCarrierPassage_unitary (X := I × I)
  have uR := successiveCablePassage_unitary S S sIso sCoiso sIso sCoiso
  have forward := matrixCarrierNaturality_inverse Tᴴ (successiveCablePassage S S) η natural
    (by rw [Matrix.conjTranspose_conjTranspose]; exact uT.1) uR.1
  rw [Matrix.conjTranspose_conjTranspose] at forward
  let C := restrictProbePassage J (successiveCablePassage S S)ᴴ
  let T₀ := unitCarrierPassage (H := G)
  have tCut : restrictProbePassage J T = T₀ := by
    ext ⟨i,⟨⟩⟩ ⟨⟨⟩,j⟩
    change (Jᴴ * (1 : Matrix (I × I) (I × I) ℂ) * J) i j = (1 : Matrix G G ℂ) i j
    rw [Matrix.mul_one,jIso]
  have compressed := forward.restrictProbe J
  rw [tCut] at compressed
  change C * (η ⊗ₖ (1 : Matrix G G ℂ)) = ((1 : Matrix G G ℂ) ⊗ₖ η) * T₀ at compressed
  have backward : Cᴴ * ((1 : Matrix G G ℂ) ⊗ₖ η) =
      (η ⊗ₖ (1 : Matrix G G ℂ)) * T₀ᴴ := by
    calc
      _ = Cᴴ * (((1 : Matrix G G ℂ) ⊗ₖ η) * T₀) * T₀ᴴ := by
        rw [Matrix.mul_assoc Cᴴ,Matrix.mul_assoc _ T₀ T₀ᴴ,unitCarrierPassage_unitary.2,Matrix.mul_one]
      _ = _ := by rw [← compressed,← Matrix.mul_assoc Cᴴ,smallIso,Matrix.one_mul]
  have read := (matrixCarrierNaturality_iff_block T₀ᴴ Cᴴ η).mp backward g a
  funext x
  have entry := congrFun₂ read x ()
  have cut : passageBlock T₀ᴴ g a () () = star ((1 : Matrix G G ℂ) a g) := rfl
  change (∑ y : I, passageBlock L g a x y * 1) =
    ∑ i : Unit, (1 : ℂ) * passageBlock T₀ᴴ g a i () at entry
  simp only [Fintype.sum_unique,one_mul,cut] at entry
  by_cases same : g = a
  · subst a
    simpa only [Matrix.one_apply_eq,star_one,ite_true,Pi.one_apply,
      Matrix.mulVec,dotProduct] using entry
  · simpa only [Matrix.one_apply_ne (Ne.symm same),star_zero,
      same,ite_false,Pi.zero_apply,Pi.one_apply,Matrix.mulVec,dotProduct] using entry

namespace NativeBankShoreData

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {side oppositeSide : Bool}
  [inhabited : Nonempty I]
  {colour oppositeColour : I ↪ Fin l ⊕ Fin r} {emb : P.field.K →+* ℂ}
  {Q : NativeUniformCodeModel R side colour emb} (B : NativeBankShoreData Q)
  (control : CheckerboardEncoderControl R oppositeSide oppositeColour emb)

local notation "Atom" => Fin Q.split.blockCount
local notation "J" => Q.codeAtomProbeChart B.root
local notation "K" => Q.physicalCodeAtomProbeChart B.root
local notation "host" => neutralChannelWord side
local notation "site" => (fun _ : Fin 1 => oppositeSide)
local notation "H" => (physicalPinChart (singleHostNumbering oppositeColour))

private theorem appendZero (m n : ℕ) :
    Fin.append (0 : Fin m → R.PortCurrent) (0 : Fin n → R.PortCurrent) = 0 := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · exact Fin.append_left _ _ j
  · exact Fin.append_right _ _ j

omit [DecidableEq G] [Fintype G] in
private def originalPlacedSourcePacket
    (S : PlacedCheckerboardSource R oppositeSide side oppositeColour colour emb) :
    NativePacketPassage control.hostPacketCut side colour where
  operator := checkerboardSourceCrossing S.matrix
  blocks := checkerboardSourceCrossing_blocks S.hadamard
  placed := S.placed.castWordsAndCurrents rfl rfl (appendZero 1 1).symm (appendZero 1 1).symm
  scale := S.scale
  read := by
    rw [table_castWordsAndCurrents]
    exact S.read

include inhabited control in
omit [Fintype G] [DecidableEq G] in
set_option maxRecDepth 1700 in
/-- Build the actual opposite-shore probe of an original code by
crossing the two original source wires, both at the same source. -/
theorem exists_originalOppositeCodeProbe
    (S : PlacedCheckerboardSource R oppositeSide side oppositeColour colour emb)
    (V : NativeProbePlacement R colour emb side host K) :
    ∃ T : NativeProbePlacement R oppositeColour emb oppositeSide host K,
      T.passage =
        (restrictProbePassage J (successiveCablePassage (checkerboardSourceCrossing S.matrix)
          (checkerboardSourceCrossing S.matrix))ᴴ)ᴴ := by
  let _ : Nonempty Atom := ⟨B.root⟩
  let W := originalPlacedSourcePacket control S
  let L := restrictProbePassage J W.sameShoreEnd
  obtain ⟨T,chart,_,⟨paid⟩,copy,_,_,unit,_⟩ := Q.exists_paidSignedCodePassage W B.control B.root B.finiteHost B.line
  have small := restrictProbePassage_unitary J (Q.codeAtomProbeChart_isometry B.root)
    W.sameShoreEnd W.sameShoreEnd_unitary.1 (Q.signedMatrixEnd_keeps_code W B.control B.root B.finiteHost)
  have copyNatural : MatrixPassNatural (successiveCablePassage Lᴴ Lᴴ) Lᴴ (coordinateCopy (C := Atom))ᴴ := copy
  let η := Matrix.of (fun (_ : Atom) (_ : Unit) => (1 : ℂ))
  have baseUnit : MatrixPassNatural unitCarrierPassage Lᴴ η := unit
  have probeUnit : ∀ g, ∑ a, passageBlock Lᴴ g a = 1 := by
    intro g
    simpa only [η,Matrix.of_apply,one_smul] using (matrixPassNatural_unitPoint_iff Lᴴ η).mp baseUnit g
  let cross := checkerboardSourceCrossing S.matrix
  have crossUnit := checkerboardSourceCrossing_unitary S.hadamard
  have hostUnit := signedSourceCable_uniformHost cross (checkerboardSourceCrossing_exchangeUnits S.hadamard)
    crossUnit.1 crossUnit.2 J (Q.codeAtomProbeChart_isometry B.root) small.1
  have charge : (T.tensor control.hostPacketCut).multiplier (control.hostPacketCut.tensor T) paid.scale =
      emb (paid.scale : P.field.K) := by
    change emb (paid.scale : P.field.K) * (↑((1 * T.gauge) / (T.gauge * 1)) : ℂ) = _
    simp
  let G : MarkedRectangularOperator R (Fin.append host site) (Fin.append site host) 0 0 :=
    paid.placed.castWordsAndCurrents rfl rfl
    (by funext p; fin_cases p <;> rfl) (by funext p; fin_cases p <;> rfl)
  have read : G.table.map emb = emb (paid.scale : P.field.K) •
      (orderedProductChart H K * Lᴴ * (orderedProductChart K H)ᴴ) := by
    rw [table_castWordsAndCurrents]
    have value := paid.read
    change _ = _ • (orderedProductChart H T.chart * Lᴴ * (orderedProductChart T.chart H)ᴴ) at value
    rw [charge,chart] at value
    exact value
  let result : NativeProbePlacement R oppositeColour emb oppositeSide host K := {
    chartIso := V.chartIso
    reversedWord := V.reversedWord
    chartDual := V.chartDual
    passage := Lᴴ
    iso := by simpa only [Matrix.conjTranspose_conjTranspose] using small.2
    coiso := by simpa only [Matrix.conjTranspose_conjTranspose] using small.1
    hostUnit := hostUnit
    probeUnit := probeUnit
    copyNatural := copyNatural
    identity := V.identity
    identityScale := V.identityScale
    identityLive := V.identityLive
    identityRead := V.identityRead
    copy := V.copy
    copyScale := V.copyScale
    copyLive := V.copyLive
    copyRead := V.copyRead
    placement := G
    placementScale := paid.scale
    placementLive := paid.scale.ne_zero
    placementRead := read }
  exact ⟨result,rfl⟩

end NativeBankShoreData
end SymPlGH.TwoSorted

namespace SymPlGH.TwoSorted.FramedProductData

open SymPlGH CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator Matrix
open scoped Matrix

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {side oppositeSide : Bool}
  {U I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  {colour oppositeColour : I ↪ Fin l ⊕ Fin r} (D : FramedProductData P R)
  {Q : NativeUniformCodeModel D.residuePalette side colour D.presentation.field.complexEmbedding}
  (B : NativeBankShoreData Q)

local notation "Atom" => Fin Q.split.blockCount
local notation "J" => Q.physicalCodeAtomProbeChart B.root
local notation "pal" => D.residuePalette
local notation "emb" => D.presentation.field.complexEmbedding

/-- The opposite regular bank uses the one fixed original
code and the actual powered source crossings separately at
every source label. -/
theorem exists_originalOppositeCodeRegularBankFactor_withUnit
    (control : CheckerboardEncoderControl pal oppositeSide oppositeColour emb)
    (sources : U → PlacedCheckerboardSource pal oppositeSide side oppositeColour colour emb)
    (root : D.presentation.field.K) (rootRead : emb root = Q.codeAtomLength B.root)
    (finite : ∀ n (word : Fin n → Bool), (ResidueBoundaryGadget.rays pal word).Finite) :
    ∃ F : NativeRegularBankFactor D oppositeSide oppositeColour U Atom,
      F.width = 2 ∧ F.shore = side ∧
        HEq ((F.placement.inclusion 1).submatrix id (oneCodeIndex Atom).symm) J ∧ CodeDiagramWord.UnitRead F.seed := by
  obtain ⟨V,_,vacuum⟩ := B.exists_originalOwnCodeProbe root rootRead
  let source u := (B.exists_originalOppositeCodeProbe control (sources u) V).choose
  obtain ⟨F,width,shore,chart,_,unit⟩ := D.exists_ownCodeRegularBankFactor_withUnit (U := U) Q B V vacuum source
    (finite _ _) (finite _ _) (finite _ _)
  exact ⟨F,width,shore,chart,unit⟩

end SymPlGH.TwoSorted.FramedProductData
