module

public import SymPlGH.Problem.Marked.MarkedBankCurrentProduct
public import SymPlGH.Problem.Native.NativeBankProductPassages

/-!
# The actual same-shore product rows of the fixed bank

Two input bank labels determine the product support and the
coisometry into its chosen chart. The product and its adjoint
intertwine both passages and the passages of every code, and preserve the specified vacua.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.Core SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I : Type} [Fintype I] [DecidableEq I] {side oppositeSide : Bool}
  {colour oppositeColour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ}
  (C : NativeUniformCodeModel R side colour embed)

local notation "Atom" => Fin C.split.blockCount
local notation "A₀" => C.split.codeAtom
local notation "host" => neutralChannelWord side
local notation "Id" => (1 : Matrix I I ℂ)
local notation "η" => (1 : I → ℂ)
local notation "SourceCrossing" => PlacedCheckerboardSource R side oppositeSide colour oppositeColour embed
local notation "cross[" s "]" => checkerboardSourceCrossing (PlacedCheckerboardSource.matrix s)
local notation "oppositeSite" => (fun _ : Fin 1 => oppositeSide)
local notation "oppositeChart" => physicalPinChart (singleHostNumbering oppositeColour)

/-- One bank product row with the exact original marked product,
its field scale, and the equations for its adjoint. -/
structure BankCurrentProduct
    (control : CheckerboardEncoderControl R side colour embed)
    (root : Atom) (classes : Setoid I)
    (left right : ActualCurrentBank C root classes)
    (a b c : SourceCrossing) where
  output : ActualCurrentBank C root classes
  product : Matrix Atom (Atom × Atom) ℂ
  coisometry : product * productᴴ = 1
  vacuum : product *ᵥ Pi.single (root,root) 1 = Pi.single root 1
  adjointVacuum : productᴴ *ᵥ Pi.single root 1 = Pi.single (root,root) 1
  scale : P.field.Kˣ
  read :
    let G := C.markedBankCurrentProduct control left.selected right.selected output.selected
    let J := C.unnormalizedPhysicalAtomChart left.selected.representative root
    let K := C.unnormalizedPhysicalAtomChart right.selected.representative root
    let L := C.unnormalizedPhysicalAtomChart output.selected.representative root
    G.table.map embed = embed (scale : P.field.K) • (L * product * (orderedProductChart J K)ᴴ) ∧
      (G.adjoint control.mirror).table.map embed = embed (control.conjugate (scale : P.field.K)) •
        (orderedProductChart J K * productᴴ * Lᴴ)
  own :
    let s : ℂ := Real.sqrt (Fintype.card I : ℝ)
    let J := C.carriedAtomProbeChart left.selected.representative root
    let K := C.carriedAtomProbeChart right.selected.representative root
    let L := C.carriedAtomProbeChart output.selected.representative root
    let first := checkerboardCurrentOppositePassage s J
    let second := checkerboardCurrentOppositePassage s K
    let target := checkerboardCurrentOppositePassage s L
    let input := successiveCarrierPassage first second
    target * (Id ⊗ₖ product) = (product ⊗ₖ Id) * input ∧
      input * (Id ⊗ₖ productᴴ) = (productᴴ ⊗ₖ Id) * target
  opposite :
    let J := C.carriedAtomProbeChart left.selected.representative root
    let K := C.carriedAtomProbeChart right.selected.representative root
    let L := C.carriedAtomProbeChart output.selected.representative root
    let first := restrictProbePassage J (mixedProbePassage cross[a] cross[b])
    let second := restrictProbePassage K (mixedProbePassage cross[b] cross[c])
    let target := restrictProbePassage L (mixedProbePassage cross[a] cross[c])
    let input := successiveCarrierPassage first second
    target * (Id ⊗ₖ product) = (product ⊗ₖ Id) * input ∧
      input * (Id ⊗ₖ productᴴ) = (productᴴ ⊗ₖ Id) * target
  /-- The product and its adjoint intertwine the passages of every code with an actual probe
  placement through the strand (for Lemma 14.13). -/
  code : ∀ {n : ℕ} {D : Type} [Fintype D] [DecidableEq D] [Nonempty D] {probe : Fin n → Bool}
      {Jp : Matrix (Fin n → Fin l ⊕ Fin r) D ℂ} (V : NativeProbePlacement R colour embed side probe Jp),
    let first := restrictProbePassage (C.carriedAtomProbeChart left.selected.representative root) V.matrixPassage
    let second := restrictProbePassage (C.carriedAtomProbeChart right.selected.representative root) V.matrixPassage
    let target := restrictProbePassage (C.carriedAtomProbeChart output.selected.representative root) V.matrixPassage
    let input := successiveCarrierPassage first second
    target * ((1 : Matrix D D ℂ) ⊗ₖ product) = (product ⊗ₖ (1 : Matrix D D ℂ)) * input ∧
      input * ((1 : Matrix D D ℂ) ⊗ₖ productᴴ) = (productᴴ ⊗ₖ (1 : Matrix D D ℂ)) * target

namespace NativeUniformCodeModel

variable [Nonempty I]

/-- Construct the product row from two actual bank labels.
Its output label is the occupied support of the series of
their native channels. No square root is added to the field. -/
theorem exists_bankCurrentProduct
    (control : CheckerboardEncoderControl R side colour embed)
    (finiteHost : (ResidueBoundaryGadget.rays R (operatorContour host host)).Finite)
    (finiteSite : (ResidueBoundaryGadget.rays R host).Finite)
    (root : Atom) (line : ∀ a, A₀ a *ᵥ η = if a = root then η else 0)
    (classes : Setoid I) (size : ℕ) (sizeLive : 0 < size)
    (sizes : ∀ i, (matrixAverageClass classes i).card = size)
    (average : A₀ root = (matrixClassAverage classes).map Complex.ofReal)
    (left right : ActualCurrentBank C root classes)
    (a b c : SourceCrossing)
    (E : MarkedRectangularOperator R oppositeSite oppositeSite 0 0) (e : P.field.Kˣ)
    (readE : E.table.map embed = embed (e : P.field.K) • (oppositeChart * oppositeChartᴴ)) :
    Nonempty (BankCurrentProduct C control root classes left right a b c) := by
  let M := left.selected
  let N := right.selected
  have marked : A₀ root *ᵥ η = η := (line root).trans (ite_eq_left rfl)
  obtain ⟨p,leftAtoms⟩ := C.carriedCurrent_atomPermutation_of_channel control finiteHost root marked M
  obtain ⟨q,rightAtoms⟩ := C.carriedCurrent_atomPermutation_of_channel control finiteHost root marked N
  obtain ⟨Product,product⟩ := C.exists_nativeBasedCurrentProduct control finiteHost M N q rightAtoms
  let output := ActualCurrentBank.label Product
  let T := output.selected
  have same : Product.occupiedRange = T.occupiedRange := (ActualCurrentBank.selected_range output).symm
  let J := C.carriedAtomProbeChart Product.representative root
  let K := C.carriedAtomProbeChart T.representative root
  let U := Kᴴ * J
  obtain ⟨_,iso,coiso,_,diag,fixed,_⟩ := Product.chartChange_sameRange T marked same
  change Uᴴ * U = 1 at iso
  change U * Uᴴ = 1 at coiso
  let F := permutedAtomProduct q
  let M₁₂ := U * F
  have fCoiso : F * Fᴴ = 1 := permutedAtomProduct_coisometry q
  have mCoiso : M₁₂ * M₁₂ᴴ = 1 := by
    change (U * F) * (U * F)ᴴ = 1
    rw [Matrix.conjTranspose_mul U F, Matrix.mul_assoc U, ← Matrix.mul_assoc F, fCoiso, Matrix.one_mul, coiso]
  have fixedRoot := C.basedCurrent_atomPermutation_fixedRoot line N q rightAtoms
  have uVacuum : U *ᵥ Pi.single root 1 = Pi.single root 1 := by
    rw [Matrix.mulVec_single_one]
    funext x
    by_cases same : x = root
    · subst x
      simpa only [Matrix.col_apply, Pi.single_eq_same] using fixed
    · have absent : (Pi.single root 1 : Atom → ℂ) x = 0 := by simp [same]
      exact (show U x root = 0 from diag x root same).trans absent.symm
  have uAdjoint : Uᴴ *ᵥ Pi.single root 1 = Pi.single root 1 := by
    have h := congrArg (Uᴴ *ᵥ ·) uVacuum
    rw [Matrix.mulVec_mulVec, iso, Matrix.one_mulVec] at h
    exact h.symm
  have vac : M₁₂ *ᵥ Pi.single (root,root) 1 = Pi.single root 1 := by
    change (U * F) *ᵥ Pi.single (root,root) 1 = _
    rw [← Matrix.mulVec_mulVec, show F *ᵥ Pi.single (root,root) 1 = _ from
      permutedAtomProduct_vacuum q root fixedRoot, uVacuum]
  have mateVac : M₁₂ᴴ *ᵥ Pi.single root 1 = Pi.single (root,root) 1 := by
    change (U * F)ᴴ *ᵥ Pi.single root 1 = _
    rw [Matrix.conjTranspose_mul U F, ← Matrix.mulVec_mulVec, uAdjoint]
    exact permutedAtomProduct_adjoint_vacuum q root fixedRoot
  obtain ⟨scaleLive,read,adjointRead⟩ := C.table_map_markedBankCurrentProduct control marked
    M N Product T product same q rightAtoms
  let scale := ((T.projectorScale : P.field.K) * (control.wireScale : P.field.K)^3 *
    ((M.projectorScale : P.field.K) * (N.projectorScale : P.field.K))) / (C.split.size root : P.field.K)^2
  exact ⟨{
    output := output
    product := M₁₂
    coisometry := mCoiso
    vacuum := vac
    adjointVacuum := mateVac
    scale := Units.mk0 scale scaleLive
    read := ⟨read,adjointRead⟩
    own := C.bankCurrentProduct_own finiteSite marked size sizeLive sizes average
      M N Product T product same p q leftAtoms rightAtoms
    opposite := C.bankCurrentProduct_opposite control finiteHost marked M N Product T product same q rightAtoms
      a b c E e readE
    code := fun V => C.bankCurrentProduct_code control finiteHost marked M N Product T product same q
      rightAtoms V }⟩

end NativeUniformCodeModel
end SymPlGH.TwoSorted
