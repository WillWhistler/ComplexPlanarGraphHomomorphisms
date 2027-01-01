module

public import SymPlGH.Problem.Native.NativeOwnCodeRectangle
public import SymPlGH.Problem.Native.NativeOwnCodeFactor

/-!
# Generate the maximal-code probe from the original bank

The identity-current rectangle, the same original identity and
its reflected product share the occupied code chart. The sole
additional normalization is the fixed Hilbert–Schmidt length
of a code atom, read in the chosen coefficient field.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.TwoSorted.NativeBankShoreData

open SymPlGH CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator Matrix
open scoped Matrix

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {side : Bool}
  {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  {colour : I ↪ Fin l ⊕ Fin r} {emb : P.field.K →+* ℂ}
  {C : NativeUniformCodeModel R side colour emb} (B : NativeBankShoreData C)

local notation "Atom" => Fin C.split.blockCount
local notation "J" => C.physicalCodeAtomProbeChart B.root
local notation "host" => neutralChannelWord side

/-- Both generators and the original own passage are actual
placements, and the vacuum row reads the same original atom. -/
theorem exists_originalOwnCodeProbe (root : P.field.K) (rootRead : emb root = C.codeAtomLength B.root) :
    ∃ V : NativeProbePlacement R colour emb side host J,
      V.passage = B.originalOwnCodePassage ∧ ∀ a,
        passageBlock V.passage B.root a = C.split.codeAtom a := by
  obtain ⟨I₀,u,uLive,identity⟩ := C.exists_nativeCodeAtomProbeIdentity B.control.complete B.root
  let S := ordinaryCodeSeed B.root (1 : Matrix (Atom × Atom) (Atom × Atom) ℂ)
  obtain ⟨copy,s,sLive,copyRead⟩ := C.exists_paidOriginalCodeCopy B.root S
    (ordinaryCodeSeed_copyRead B.root _) B.control root rootRead
  obtain ⟨pass,c,passRead⟩ := B.exists_originalOwnCodeRectangle
  have laws := B.originalOwnCodePassage_laws
  dsimp only at laws
  let V : NativeProbePlacement R colour emb side host J := {
    chartIso := C.physicalCodeAtomProbeChart_isometry B.root
    reversedWord := by funext i; fin_cases i <;> rfl
    chartDual := C.physicalCodeAtomProbeChart_selfDual B.root
    passage := B.originalOwnCodePassage
    iso := laws.1
    coiso := laws.2.1
    hostUnit := laws.2.2.2.1
    probeUnit := laws.2.2.1.rowSum
    copyNatural := (matrixPassNatural_copyProduct_iff _).mpr laws.2.2.1.rowProduct
    identity := I₀
    identityScale := u
    identityLive := uLive
    identityRead := identity
    copy := copy
    copyScale := s
    copyLive := sLive
    copyRead := copyRead
    placement := pass
    placementScale := c
    placementLive := c.ne_zero
    placementRead := passRead }
  exact ⟨V,rfl,laws.2.2.2.2⟩

end SymPlGH.TwoSorted.NativeBankShoreData

namespace SymPlGH.TwoSorted.FramedProductData

open SymPlGH CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator Matrix
open scoped Matrix

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {side : Bool} {U : Type}
  {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  {colour : I ↪ Fin l ⊕ Fin r} (D : FramedProductData P R)
  {C : NativeUniformCodeModel D.residuePalette side colour D.presentation.field.complexEmbedding}
  (B : NativeBankShoreData C)

local notation "Atom" => Fin C.split.blockCount
local notation "host" => neutralChannelWord side
local notation "J" => C.physicalCodeAtomProbeChart B.root
local notation "pal" => D.residuePalette
local notation "emb" => D.presentation.field.complexEmbedding

/-- The same-shore member of the real regular bank uses an
actual constant probe on this one source chart. -/
theorem exists_originalOwnCodeRegularBankFactor_withUnit
    (root : D.presentation.field.K) (rootRead : emb root = C.codeAtomLength B.root)
    (finite : ∀ n (word : Fin n → Bool), (ResidueBoundaryGadget.rays pal word).Finite) :
    ∃ F : NativeRegularBankFactor D side colour U Atom,
      F.width = 2 ∧ F.shore = side ∧
        HEq ((F.placement.inclusion 1).submatrix id (oneCodeIndex Atom).symm) J ∧ CodeDiagramWord.UnitRead F.seed := by
  obtain ⟨V,_,vacuum⟩ := B.exists_originalOwnCodeProbe root rootRead
  obtain ⟨F,width,shore,chart,_,unit⟩ := D.exists_ownCodeRegularBankFactor_withUnit (U := U) C B V vacuum (fun _ => V)
    (finite _ _) (finite _ _) (finite _ _)
  exact ⟨F,width,shore,chart,unit⟩

end SymPlGH.TwoSorted.FramedProductData
