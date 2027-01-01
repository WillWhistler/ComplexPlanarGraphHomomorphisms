module

public import SymPlGH.Problem.NativeFine.NativeFineRoundTripAnchors
public import SymPlGH.Problem.SupportedCodeHostCommutation
public import SymPlGH.Problem.SupportedFineUniformCode
public import SymPlGH.Problem.Ordinary.OrdinaryPairRoundTrip

/-!
# The native fine round trip fixes the common code

Both cup passages use the original exchange and its placed inverse.
The third-site coefficients of the paid square commute with the
transposed code, giving transparency on every vectorized code matrix.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.CopyPartition Matrix SymPlGH.TwoSorted.MarkedRectangularOperator
open SymPlGH.ChannelProjection (entries)
open scoped Classical Matrix Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I : Type} [Fintype I] [DecidableEq I]

local notation "emb" => P.field.complexEmbedding
local notation "one" => (1 : Matrix I I ℂ)
local notation "Colour" => Fin l ⊕ Fin r

private theorem NativeProbeExchange.carrier_cup {side : Bool}
    {J : Matrix (Fin 1 → Colour) I ℂ}
    (X : NativeProbeExchange R emb (fun _ : Fin 1 => side) (fun _ : Fin 1 => side) J J)
    (v : I → ℂ) :
    successiveCarrierPassage X.exchange X.exchange *ᵥ (fun p => v p.1 * one p.2.1 p.2.2) =
      fun p => one p.1.1 p.1.2 * v p.2 := by
  let A := X.exchange
  have mirror : oppositeProbePassage A = A := by
    ext p q
    exact (probeExchange_reflection A X.iso X.coiso X.copyLeft X.copyRight p q).symm
  have read : mixedProbePassage A A = successiveCarrierPassage A A := by
    rw [mixedProbePassage,mirror,successiveCarrierPassage]
  rw [← show mixedProbePassage X.exchange X.exchange = _ from read]
  exact probePassage_flip_point _ _ (fun j i =>
    mixedProbePassage_transparentIdentity A X.iso X.block_resolutions.1.hermitian i j) v

/-- The paid opposite cable carries the matrix cup through the
same uncompressed fine site. -/
theorem NativeProbeExchange.cableCup {side : Bool}
    {J : Matrix (Fin 1 → Colour) I ℂ}
    (X : NativeProbeExchange R emb (fun _ : Fin 1 => side) (fun _ : Fin 1 => side) J J)
    (M : MarkedMirrorPlacement R) (conj : P.field.K →+* P.field.K)
    (keep : ∀ t, emb (conj t) = star (emb t))
    (edge : ∀ a b, emb (P.block a b ^ (M.period - 1)) = star (emb (P.block a b)))
    (left : ∀ j a, emb (P.leftFields.get (M.leftLabel j) a) = star (emb (P.leftFields.get j a)))
    (right : ∀ j b, emb (P.rightFields.get (M.rightLabel j) b) = star (emb (P.rightFields.get j b)))
    (v : I → ℂ) :
    successiveCablePassage X.exchange X.exchange *ᵥ (fun p => one p.1.1 p.1.2 * v p.2) =
      fun p => v p.1 * one p.2.1 p.2.2 := by
  let Y := X.inverse M conj keep edge left right
  let U := successiveCablePassage X.exchange X.exchange
  have fixed := Y.carrier_cup v
  have inverse : successiveCarrierPassage Y.exchange Y.exchange = Uᴴ := by
    change successiveCarrierPassage X.exchangeᴴ X.exchangeᴴ = Uᴴ
    simp only [successiveCarrierPassage,Matrix.conjTranspose_conjTranspose,U]
  rw [inverse] at fixed
  have unit : U * Uᴴ = 1 :=
    (successiveCablePassage_unitary X.exchange X.exchange X.iso X.coiso X.iso X.coiso).2
  change U *ᵥ _ = _
  rw [← fixed,Matrix.mulVec_mulVec,unit,Matrix.one_mulVec]

private theorem atomTranspose_inCode {E : Matrix (I × I) (I × I) ℂ}
    (D : SplitExpectationModel I E) (real : E.map (starRingEnd ℂ) = E)
    (a : Fin D.blockCount) :
    D.commutantChannel *ᵥ entries (D.codeAtom a)ᵀ = entries (D.codeAtom a)ᵀ := by
  apply D.commutantChannel_fixes_of_commutes
  intro Y fixed
  have starFixed : E *ᵥ entries (Y.map (starRingEnd ℂ)) = entries (Y.map (starRingEnd ℂ)) := by
    funext p
    have h := congrArg (starRingEnd ℂ) (congrFun fixed p)
    rw [RingHom.map_mulVec,real] at h
    exact h
  have h := congrArg (fun X : Matrix I I ℂ => X.map (starRingEnd ℂ))
    (D.codeAtom_commutes_of_expectationFixed _ starFixed a).eq
  have recovered : (Y.map (starRingEnd ℂ)).map (starRingEnd ℂ) = Y :=
    Matrix.ext fun i j => star_star (Y i j)
  have turn : (D.codeAtom a).map (starRingEnd ℂ) = (D.codeAtom a)ᵀ :=
    Matrix.ext fun i j => congrArg (fun X : Matrix I I ℂ => X j i) (D.codeAtom_hermitian a).eq
  rw [Matrix.map_mul,Matrix.map_mul,recovered,turn] at h
  exact h

namespace NativeNeutralProbeFamily

variable {Z : Type} {V : Z → Type} [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
  (F : NativeNeutralProbeFamily R V) (i : Z) [Nonempty (V i)] [Nonempty (Fin l ⊕ Fin r)]

local notation "Site" => V i
local notation "J" => F.chart i
local notation "Pair" => orderedProductChart J J
local notation "word" => neutralChannelWord (F.shore i)
local notation "cross" => (NativeProbeExchange.exchange (F.exchange i i))
local notation "rev" => ordinaryReverseThree Site
local notation "square" => ordinaryConjugatedSquare cross
local notation "T" => (Matrix.submatrix square rev rev)

variable {E : Matrix (V i × V i) (V i × V i) ℂ} (D : SplitExpectationModel (V i) E)
variable (rankOne : ∀ a, D.multiplicity a = 1)
variable (native : SupportedAnchoredExpectation (I := V i) R (neutralChannelWord (F.shore i)) 0
    (orderedProductChart (F.chart i) (F.chart i)) E)
variable (common : ∀ B, SupportedAnchoredExpectation (I := V i) R (neutralChannelWord (F.shore i)) 0
    (orderedProductChart (F.chart i) (F.chart i)) B → E * B = E ∧ B * E = E)
variable (real : ∀ x a, star (F.chart i x a) = F.chart i x a)
variable
  (M : MarkedMirrorPlacement R) (conj : P.field.K →+* P.field.K)
  (keep : ∀ t : P.field.K, P.field.complexEmbedding (conj t) = star (P.field.complexEmbedding t))
  (edge : ∀ a b, P.field.complexEmbedding (P.block a b ^ (M.period - 1)) =
    star (P.field.complexEmbedding (P.block a b)))
  (left : ∀ j a, P.field.complexEmbedding (P.leftFields.get (M.leftLabel j) a) =
    star (P.field.complexEmbedding (P.leftFields.get j a)))
  (right : ∀ j b, P.field.complexEmbedding (P.rightFields.get (M.rightLabel j) b) =
    star (P.field.complexEmbedding (P.rightFields.get j b)))
  (finite : (ResidueBoundaryGadget.rays R
    (operatorContour (neutralChannelWord (F.shore i)) (neutralChannelWord (F.shore i)))).Finite)

include rankOne common native real M conj keep edge left right finite in
/-- The actual round trip is the identity beside an arbitrary
host vector for each atom of the original common code. -/
theorem selfRoundTrip_fixesAtom (a : Fin D.blockCount) (v : Site → ℂ) :
    (successiveCablePassage cross cross * successiveCarrierPassage cross cross) *ᵥ
        (fun p => v p.1 * D.codeAtom a p.2.1 p.2.2) =
      fun p => v p.1 * D.codeAtom a p.2.1 p.2.2 := by
  let X := (D.codeAtom a)ᵀ
  have eReal := native.real_of_common J real (fun B h => (common B h).1)
  have placed := F.selfConjugatedSquare_expectation i M conj keep edge left right real finite
  have comm := SupportedAnchoredExpectation.commute_unitaryHost_of_common D rankOne
    (fun B h => (common B h).2) T placed X (atomTranspose_inCode D eReal a)
  have read := comm.eq
  change (Matrix.submatrix square rev rev) * (X ⊗ₖ (1 : Matrix (Site × Site) (Site × Site) ℂ)) = _ at read
  rw [← ordinaryThirdSite_mirror X,Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv] at read
  have commute : Commute square (ordinaryThirdSite X) :=
    Matrix.submatrix_injective (ordinaryReverseThree Site).surjective (ordinaryReverseThree Site).surjective read
  let H := F.exchange i i
  exact ordinaryPairRoundTrip_fixes_atom_of_two_cups cross H.iso H.coiso
    (H.cableCup M conj keep edge left right) H.carrier_cup (D.codeAtom a) commute v

end NativeNeutralProbeFamily

end SymPlGH.TwoSorted
