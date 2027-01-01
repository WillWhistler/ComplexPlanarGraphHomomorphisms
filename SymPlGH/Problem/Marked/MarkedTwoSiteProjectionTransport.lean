module

public import SymPlGH.Problem.Marked.MarkedFiniteProjectionTransport
public import SymPlGH.Problem.Marked.MarkedThreePortPartialTrace

/-!
# Finite-ray transport of a two-site projection

The trace closes only the neutral probe. The two host currents
remain on their original exterior so the marginal's physical
powers occur in the same finite-ray hypothesis.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false

namespace SymPlGH.TwoSorted.ResiduePalette

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Classical Matrix Kronecker

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)
  {C X : Type} [Fintype C] [DecidableEq C] [Nonempty C] [Fintype X] [DecidableEq X]
  {side : Bool} {host : Fin 2 → Bool} {hc : Fin 2 → R.PortCurrent}

local notation "probe" => (fun _ : Fin 1 => side)
local notation "zero" => (0 : Fin 1 → R.PortCurrent)
local notation "emb" => P.field.complexEmbedding

/-- A paid projection fixing the carrier anchor is preserved by
an actual unitary with both unit flips. Its marginal takes powers
on the same two-site host, with the original signed currents. -/
theorem commutes_projection_of_finiteTwoSiteRays
    (J : Matrix (Fin 1 → Fin l ⊕ Fin r) C ℂ)
    (K : Matrix (Fin 2 → Fin l ⊕ Fin r) X ℂ)
    (jIso : Jᴴ * J = 1) (kIso : Kᴴ * K = 1)
    (Q : Matrix X X ℂ) (T : Matrix (X × C) (C × X) ℂ)
    (iso : Tᴴ * T = 1) (adj : Q.IsHermitian) (idem : IsIdempotentElem Q)
    (η : X → ℂ) (ε : C → ℂ) (ηLive : η ≠ 0) (εLive : ε ≠ 0)
    (anchor : Q *ᵥ η = η)
    (hostFlip : ∀ x : C → ℂ, T *ᵥ (fun p => x p.1 * η p.2) = fun p => η p.1 * x p.2)
    (probeFlip : ∀ x : X → ℂ, T *ᵥ (fun p => ε p.1 * x p.2) = fun p => x p.1 * ε p.2)
    (projection : Q ∈ R.currentCodeMapBank host host hc hc K K)
    (wire : (1 : Matrix C C ℂ) ∈ R.currentCodeMapBank probe probe zero zero J J)
    (actual : T ∈ R.currentCodeMapBank (Fin.append probe host) (Fin.append host probe)
      (Fin.append zero hc) (Fin.append hc zero) (orderedProductChart J K) (orderedProductChart K J))
    (M : MarkedMirrorPlacement R) (conj : P.field.K →+* P.field.K)
    (keep : ∀ a, emb (conj a) = star (emb a))
    (edge : ∀ a b, emb (P.block a b ^ (M.period-1)) = star (emb (P.block a b)))
    (left : ∀ i a, emb (P.leftFields.get (M.leftLabel i) a) = star (emb (P.leftFields.get i a)))
    (right : ∀ i b, emb (P.rightFields.get (M.rightLabel i) b) = star (emb (P.rightFields.get i b)))
    (finite : (ResidueBoundaryGadget.rays R (operatorContour host host)).Finite) :
    T * ((1 : Matrix C C ℂ) ⊗ₖ Q) = (Q ⊗ₖ (1 : Matrix C C ℂ)) * T := by
  obtain ⟨mate,h,hLive,mateRead⟩ := R.currentCodeMapBank_adjoint M edge left right conj keep actual
  obtain ⟨proj,q,qLive,projRead⟩ := projection
  obtain ⟨ident,e,eLive,identRead⟩ := wire
  obtain ⟨cross,g,gLive,crossRead⟩ := actual
  have unitRead : ident.table.map emb = emb e • (J * Jᴴ) := by
    simpa only [Matrix.mul_one] using identRead
  obtain ⟨marginal,read⟩ := exists_placedRangeMarginal_of_mate K J kIso jIso Q T proj ident cross mate
    emb (emb q) (emb e) (emb g) (emb h) projRead unitRead crossRead mateRead (fun U => by
      refine ⟨U.traceLastOfThree,fun y x => ?_⟩
      rw [table_traceLastOfThree]
      exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin l ⊕ Fin r)).symm _ _ (fun _ => rfl))
  have amountLive : emb g * ((emb e * emb q) * emb h) * (Fintype.card C : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero ((map_ne_zero emb).mpr gLive)
      (mul_ne_zero (mul_ne_zero ((map_ne_zero emb).mpr eLive) ((map_ne_zero emb).mpr qLive))
        ((map_ne_zero emb).mpr hLive))) (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have powers := marginal.finite_serialPowerRays_of_supportedRead emb K kIso
    (anchoredProjectionMarginal T Q) _ amountLive read finite
  exact anchoredProjection_commute_of_two_units T Q iso adj idem η ε ηLive εLive anchor hostFlip probeFlip powers

end SymPlGH.TwoSorted.ResiduePalette
