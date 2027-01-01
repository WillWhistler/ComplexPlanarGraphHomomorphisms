module

public import SymPlGH.Problem.Marked.MarkedConjugateMixedProbe
public import SymPlGH.Problem.Native.NativeSaturatedProbePlacement

/-!
# Saturated current preservation from the two actual passages

The two physical passages use the primal and genuine dual probe
charts. Their successive placement, exact conjugate, and planar
outer trace produce the native twirl with all scalars retained.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeUniformCodeModel

open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Classical

variable {l r b : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I D Z : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  [Fintype D] [DecidableEq D] [Nonempty D] [Fintype Z] {side : Bool}
  {colour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ}
  {probe : Fin b → Bool} (C : NativeUniformCodeModel R side colour embed)

local notation "site" => (fun _ : Fin 1 => side)
local notation "host" => neutralChannelWord side
local notation "pins" => physicalChannelNumbering colour
local notation "S" => physicalPinChart (singleHostNumbering colour)
local notation "η" => (fun _ : I => (1 : ℂ))

/-- Both native passages and the genuine dual chart suffice to
prove unitary preservation of the saturated current under finite
rays, without a separate twirl placement or a rank hypothesis. -/
theorem nativeSaturatedProbeCable_of_actualPassages
    (complete : ∀ x, shoreSide x = side → x ∈ Set.range colour)
    (finite : (ResidueBoundaryGadget.rays R (operatorContour host host)).Finite)
    (A B : Matrix (I×D) (D×I) ℂ)
    (aIso : Aᴴ*A = 1) (aCoiso : A*Aᴴ = 1) (bIso : Bᴴ*B = 1) (bCoiso : B*Bᴴ = 1)
    (aHerm : ∀ k i, (passageBlock A k i).IsHermitian)
    (hostUnitA : ∀ k i, passageBlock A k i *ᵥ η = if k = i then η else 0)
    (hostUnitB : ∀ k j, passageBlock B k j *ᵥ η = if k = j then η else 0)
    (probeUnitA : ∀ k, ∑ i, passageBlock A k i = 1)
    (probeUnitB : ∀ k, ∑ j, passageBlock B k j = 1)
    (U : Matrix (I×I) Z ℂ) {mass : ℕ} (positive : 0 < mass)
    (source : NativeAnchoredChannel R host pins embed (normalizedGramChannel U mass))
    (saturation : normalizedGramChannel U mass * C.expectation = normalizedGramChannel U mass)
    (J : Matrix (Fin b → Fin l ⊕ Fin r) D ℂ) (jIso : Jᴴ*J = 1)
    (E : MarkedRectangularOperator R probe probe 0 0)
    (G : MarkedRectangularOperator R (Fin.append probe site) (Fin.append site probe) 0 0)
    (H : MarkedRectangularOperator R (Fin.append (probe ∘ Fin.rev) site) (Fin.append site (probe ∘ Fin.rev)) 0 0)
    (wire : MarkedRectangularOperator R site site 0 0)
    (mirror : MarkedMirrorPlacement R) (conjugate : P.field.K →+* P.field.K)
    (compatible : ∀ z, embed (conjugate z) = star (embed z))
    (edge : ∀ x y, P.block x y ^ (mirror.period-1) = conjugate (P.block x y))
    (left : ∀ m x, P.leftFields.get (mirror.leftLabel m) x = conjugate (P.leftFields.get m x))
    (right : ∀ m x, P.rightFields.get (mirror.rightLabel m) x = conjugate (P.rightFields.get m x))
    (e t sA sB : P.field.K) (eLive : e ≠ 0) (tLive : t ≠ 0) (aLive : sA ≠ 0) (bLive : sB ≠ 0)
    (identity : ∀ i j : I, wire.table (singleHostNumbering colour i) (singleHostNumbering colour j) =
      if i = j then t else 0)
    (readE : E.table.map embed = embed e • (J * Jᴴ))
    (readA : G.table.map embed = embed sA • (orderedProductChart S J * A * (orderedProductChart J S)ᴴ))
    (readB : H.table.map embed = embed sB •
      (orderedProductChart S (reverseDualProbeChart J) * B * (orderedProductChart (reverseDualProbeChart J) S)ᴴ)) :
    let W := mixedProbePassage A B
    Wᴴ*W = 1 ∧ W*Wᴴ = 1 ∧
      (W *ᵥ ·) '' (probeCurrent (D := D) (krausColumnSpan U) : Set (D×(I×I) → ℂ)) =
        {v | ∀ j, (fun p => v (p,j)) ∈ krausColumnSpan U} ∧
      ∃ L : MarkedRectangularOperator R (Fin.append probe host) (Fin.append host probe) 0 0,
        L.table.map embed = embed (t^2 * sA * sB) •
          (orderedProductChart (physicalPinChart pins) J * W *
            (orderedProductChart J (physicalPinChart pins))ᴴ) := by
  obtain ⟨wireOut,wireIn⟩ := singleHostIdentity_bothReads colour complete wire t identity
  obtain ⟨L,lRead⟩ := exists_placedMixedProbe colour J complete jIso A B wire G H embed t sA sB
    wireOut wireIn readA readB
  let s := t^2 * sA * sB
  have live : s ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero _ tLive) aLive) bLive
  obtain ⟨jBar,eBar,sBar,L',E',eRead,lRead'⟩ := exists_conjugatedMixedProbeResources colour J jIso A B L E mirror
    embed conjugate compatible edge left right e s eLive live readE lRead
  have invariant := C.nativeSaturatedProbeCable_of_placement complete finite A B aIso aCoiso bIso bCoiso aHerm
    hostUnitA hostUnitB probeUnitA probeUnitB U positive source saturation (J.map (starRingEnd ℂ)) jBar E' L'
    mirror conjugate compatible (fun x y => by rw [edge,compatible]) (fun m x => by rw [left,compatible])
    (fun m x => by rw [right,compatible]) (conjugate e) (conjugate s) eBar sBar eRead lRead'
  exact ⟨invariant.1,invariant.2.1,invariant.2.2,L,lRead⟩

end SymPlGH.TwoSorted.NativeUniformCodeModel
