module

public import SymPlGH.Problem.Paid.PaidPairedCodeExchange
public import SymPlGH.Problem.NativeFine.NativeFineCodeInverse

/-!
# The native paired fine-code exchange

Both directions of the self-cable are restricted along the same
atom chart. Cabling and restricting again gives the symmetric
exchange on the two occupied copies of the fine code.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.NativeNeutralProbeFamily

open SymPlGH SymPlGH.CopyPartition Matrix SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Classical Matrix Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {Z : Type} {V : Z → Type} [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
  [∀ j, Nonempty (V j)] [Nonempty (Fin l ⊕ Fin r)]
  (F : NativeNeutralProbeFamily R V) (i : Z)

local notation "emb" => P.field.complexEmbedding
local notation "Site" => V i
local notation "J" => F.chart i
local notation "Pair" => orderedProductChart J J
local notation "word" => neutralChannelWord (F.shore i)
local notation "site" => (fun _ : Fin 1 => F.shore i)
local notation "cross" => (NativeProbeExchange.exchange (F.exchange i i))
local notation "Id" => (1 : Matrix (V i) (V i) ℂ)

omit [Nonempty (Fin l ⊕ Fin r)] in
private theorem zeroAppend (n m : ℕ) :
    Fin.append (0 : Fin n → R.PortCurrent) (0 : Fin m → R.PortCurrent) = 0 := by
  funext i
  exact Fin.addCases (fun j => Fin.append_left _ _ j) (fun j => Fin.append_right _ _ j) i

/-- The physical paired exchange of the common fine-code atoms
is an actual involution at the original four-slot cut. -/
theorem paid_selfPairedCodeExchange
    {E : Matrix (Site × Site) (Site × Site) ℂ} (D : SplitExpectationModel Site E)
    (root : Fin D.blockCount) (rankOne : ∀ a, D.multiplicity a = 1)
    (uniform : ∀ a, D.size a = D.size root)
    (code : D.commutantChannel ∈ R.currentCodeMapBank word word 0 0 Pair Pair)
    (native : SupportedAnchoredExpectation (I := Site) R word 0 Pair E)
    (common : ∀ A, SupportedAnchoredExpectation (I := Site) R word 0 Pair A → E * A = E ∧ A * E = E)
    (real : ∀ x a, star (J x a) = J x a)
    (M : MarkedMirrorPlacement R) (conj : P.field.K →+* P.field.K)
    (keep : ∀ t, emb (conj t) = star (emb t))
    (edge : ∀ a b, emb (P.block a b ^ (M.period - 1)) = star (emb (P.block a b)))
    (left : ∀ j a, emb (P.leftFields.get (M.leftLabel j) a) = star (emb (P.leftFields.get j a)))
    (right : ∀ j b, emb (P.rightFields.get (M.rightLabel j) b) = star (emb (P.rightFields.get j b)))
    (finite : (ResidueBoundaryGadget.rays R (operatorContour word word)).Finite) :
    let B := D.uniformAtomChart root
    let H := Pair * B
    let reverse := (Id ⊗ₖ B)ᴴ * (successiveCablePassage cross cross * (B ⊗ₖ Id))
    let ex := restrictProbePassage B (successiveCarrierPassage reverse reverse)
    ex ∈ R.currentCodeMapBank (Fin.append word word) (Fin.append word word) 0 0
      (orderedProductChart H H) (orderedProductChart H H) ∧ exᴴ = ex ∧ ex * ex = 1 := by
  intro B H reverse ex
  let X := F.exchange i i
  let next := restrictBetweenCurrentCharts B B (successiveCarrierPassage cross cross)
  obtain ⟨_,placed,iso,coiso,inverse,forwardRead,reverseRead⟩ :=
    F.paid_selfCodeInverse i D root rankOne uniform code native common real M conj keep edge left right finite
  change reverse = nextᴴ at inverse
  have reverseIso : reverseᴴ * reverse = 1 := by rw [inverse,Matrix.conjTranspose_conjTranspose,coiso]
  have reverseCoiso : reverse * reverseᴴ = 1 := by rw [inverse,Matrix.conjTranspose_conjTranspose,iso]
  have reverseReadClean : MatrixPassNatural reverse (successiveCablePassage cross cross) B := reverseRead
  have nextRead : successiveCarrierPassage cross cross * (Id ⊗ₖ B) = (B ⊗ₖ Id) * reverseᴴ := by
    rw [inverse,Matrix.conjTranspose_conjTranspose]
    exact forwardRead
  have paidProjection : B * Bᴴ ∈ R.currentCodeMapBank word word 0 0 Pair Pair := by
    rw [show B * Bᴴ = D.commutantChannel from D.uniformAtomChart_projection root rankOne uniform]
    exact code
  have h := R.currentCodeMapBank_pairedCodeExchange J B (F.isometry i)
    (D.uniformAtomChart_isometry root rankOne uniform) cross X.iso X.coiso reverse reverseIso reverseCoiso
    reverseReadClean nextRead (F.wire i) (by simpa only [zeroAppend] using paidProjection)
    (by simpa only [zeroAppend] using placed)
  simpa only [zeroAppend] using h

end SymPlGH.TwoSorted.NativeNeutralProbeFamily
