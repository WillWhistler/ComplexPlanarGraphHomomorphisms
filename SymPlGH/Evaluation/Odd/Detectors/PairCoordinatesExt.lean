module

public import SymPlGH.Evaluation.Odd.Detectors.PairCodeWords
public import SymPlGH.Evaluation.Odd.Detectors.ProjLetters
public import SymPlGH.Evaluation.Odd.Chains.ShorePackages
/-!
# Coordinates of the square of the probe at the chains of the support pair (Lemma 15.16)

Lemma 15.16 (`X` is the lift of `P_B B`, the range of the projection that `P_B`
induces on the corresponding word in `P`; the ranges of actual
orthogonal projections on words are objects).

At the one-shore chains of the support pair built from the packages of both shores (`chainDataPackages`), on the
words with the projection letters (`ChainData.ext`):

* `PairCode.extPowerCoordinates`: coordinates of the two letters of the probe of the left shore in the bimodules
  (`PairCode` at `(SL.toShoreData QL).X`) give **coordinates of the square of the probe of the left chain**
  (`PowerCoordinates`, `n = 2`): the maps are the descents of the maps of the two letters read in the words, the
  actual matrices those whose map is a supported actual map of the words, and the actual projections split by
  their projection letters (`extSplit`); `PairCode.extProductCoordinates`: they carry the COPY product to the product
  of the probe (`ProductCoordinates`); the cup is the Frobenius cup `chainCup` of the square.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Detectors

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Chains.ReadWords SymPlGH.Evaluation.Odd.Chains.BimCat

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
  {W : BimCat F} {seed : 𝟙_ (BimCat F) ⟶ W} {dim : DimData (bimMonoidalDagger (F := F))}
  {hL hR : ℕ} {zL : Fin hL → (𝟙_ (BimCat F) ⟶ 𝟙_ (BimCat F))} {zR : Fin hR → (𝟙_ (BimCat F) ⟶ 𝟙_ (BimCat F))}
  {xR : K} {hxR : ∀ a, xR * a = a * xR} {iR : xR * xR = xR} {sR : star xR = xR} {cL : ℂ}
  {xL : K} {hxL : ∀ a, xL * a = a * xL} {iL : xL * xL = xL} {sL : star xL = xL} {cR : ℂ}
  (SL : ShorePackages xR hxR W iR sR cL seed dim zL zR) (QL : ShoreSquares SL)
  (SR : ShorePackages xL hxL W iL sL cR seed dim zR zL) (QR : ShoreSquares SR)
  (zL_idem : ∀ i j, zL i ≫ zL j = if i = j then zL i else 0)
  (zR_idem : ∀ i j, zR i ≫ zR j = if i = j then zR i else 0)
  (zL_sum : ∑ i, zL i = 𝟙 (𝟙_ (BimCat F))) (zR_sum : ∑ j, zR j = 𝟙 (𝟙_ (BimCat F)))
  {L₀ : Type} {read₀ : L₀ → BimCat F} (act₀ : ActualClass (dagger read₀ (bimMonoidalDagger (F := F))))
  (rl : ∀ a, RangeLetterData act₀ (r195Read (pairPre SL QL SR QR zL_idem zR_idem zL_sum zR_sum) a))
  (cup_actual : (liftWire (pairPre SL QL SR QR zL_idem zR_idem zL_sum zR_sum)).cup ∈
    (r195Act _ act₀ rl).actual)
  (cap_actual : (liftWire (pairPre SL QL SR QR zL_idem zR_idem zL_sum zR_sum)).cap ∈
    (r195Act _ act₀ rl).actual)
  (seed_actual : (liftWire (pairPre SL QL SR QR zL_idem zR_idem zL_sum zR_sum)).seed ∈
    (r195Act _ act₀ rl).actual)
  (zL_actual : ∀ i, hmU (pairPre SL QL SR QR zL_idem zR_idem zL_sum zR_sum) (zL i) ∈
    (r195Act _ act₀ rl).actual)
  (zR_actual : ∀ j, hmU (pairPre SL QL SR QR zL_idem zR_idem zL_sum zR_sum) (zR j) ∈
    (r195Act _ act₀ rl).actual)
  (left : ShoreActual (pairPre SL QL SR QR zL_idem zR_idem zL_sum zR_sum) false (r195Act _ act₀ rl))
  (right : ShoreActual (pairPre SL QL SR QR zL_idem zR_idem zL_sum zR_sum) true (r195Act _ act₀ rl))
  (h₀ : ActualFiniteRays act₀) {Y : Type} [Fintype Y] [DecidableEq Y]
  (K₀ : PairCode (SL.toShoreData QL).X allMaps Y)

namespace PairCode

/-- The actual matrices of the coordinates: those whose map of the two letters is a supported actual map of the
words. -/
def ExtBank (Q : Matrix (Y × Y) (Y × Y) ℂ) : Prop :=
  ∃ h : K₀.natural Q, (hm (B := r195Read (pairPre SL QL SR QR zL_idem zR_idem zL_sum zR_sum))
    (X := .tensor (.letter (.D false)) (.letter (.D false))) (Y := .tensor (.letter (.D false)) (.letter (.D false)))
    (K₀.map Q h)) ∈ (r195Act _ act₀ rl).actual

/-- The coordinates of the two letters read in the words of the support pair. -/
def wordCode : PairCode (liftProbe (pairPre SL QL SR QR zL_idem zR_idem zL_sum zR_sum) false) (r195Act _ act₀ rl) Y :=
  PairCode.liftWords (pairPre SL QL SR QR zL_idem zR_idem zL_sum zR_sum) false K₀ (r195Act _ act₀ rl)
    (ExtBank SL QL SR QR zL_idem zR_idem zL_sum zR_sum act₀ rl K₀) (fun Q h hb => by
      obtain ⟨h', hm'⟩ := hb
      exact hm')

end PairCode

end SymPlGH.Evaluation.Odd.Detectors
