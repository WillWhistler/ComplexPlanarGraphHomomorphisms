module

public import SymPlGH.Problem.Marked.MarkedTwoSiteProjectionTransport
public import SymPlGH.Problem.Marked.MarkedRectangularPartialTrace

@[expose] public section

attribute [local simp] Function.swap

/-!
# Finite-ray transport of a paid projection through the passage of a probe word

Lemma 13.3, for a passing word of any length at zero currents: a paid
projection on the host fixing the host anchor is preserved by an actual unitary passage of a probe word
through the host when the passage flips the host anchor and a unit of the probe word. The marginal of
the transported projection closes the whole probe word by the trailing planar trace
(`exists_neutralTraceLastWord`), so its serial powers are read on the host and lie on finitely many
rays; the two units then identify the transported projection with the original one
(`anchoredProjection_commute_of_two_units`). This is the word form of the two-site lemma
`commutes_projection_of_finiteTwoSiteRays`, whose probe is one site.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.ResiduePalette

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Classical Matrix Kronecker

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)
  {C X : Type} [Fintype C] [DecidableEq C] [Nonempty C] [Fintype X] [DecidableEq X]
  {n a : ℕ} {probe : Fin n → Bool} {host : Fin a → Bool}

local notation "emb" => P.field.complexEmbedding

private theorem zero_append' (b c : ℕ) :
    Fin.append (0 : Fin b → R.PortCurrent) (0 : Fin c → R.PortCurrent) = 0 := by
  funext k
  exact Fin.addCases (fun j => Fin.append_left _ _ j) (fun j => Fin.append_right _ _ j) k

/-- The trailing closure of a probe word at zero currents, for operators whose currents are the
concatenation of zero currents. -/
private theorem exists_traceLast_append (U : MarkedRectangularOperator R (Fin.append host probe)
    (Fin.append host probe) (Fin.append (0 : Fin a → R.PortCurrent) (0 : Fin n → R.PortCurrent))
    (Fin.append (0 : Fin a → R.PortCurrent) (0 : Fin n → R.PortCurrent))) :
    ∃ H : MarkedRectangularOperator R host host (0 : Fin a → R.PortCurrent) (0 : Fin a → R.PortCurrent),
      ∀ y x, H.table y x = ∑ z : Fin n → Fin l ⊕ Fin r, U.table (Fin.append y z) (Fin.append x z) := by
  have key : ∀ (c : Fin (a + n) → R.PortCurrent), c = (fun _ => 0) →
      ∀ V : MarkedRectangularOperator R (Fin.append host probe) (Fin.append host probe) c c,
      ∃ H : MarkedRectangularOperator R host host (fun _ => 0) (fun _ => 0),
        ∀ y x, H.table y x = ∑ z : Fin n → Fin l ⊕ Fin r, V.table (Fin.append y z) (Fin.append x z) := by
    intro c hc V
    subst hc
    exact V.exists_neutralTraceLastWord probe
  exact key _ (zero_append' R a n) U

/-- **A paid projection fixing the host anchor is preserved by an actual unitary passage of a probe
word with both unit flips** (the two-unit range lemma for a probe word, at zero currents): the marginal
closes the whole probe word by the trailing planar trace, and its powers are read on the host. -/
theorem commutes_projection_of_finiteWordRays
    (J : Matrix (Fin n → Fin l ⊕ Fin r) C ℂ) (K : Matrix (Fin a → Fin l ⊕ Fin r) X ℂ)
    (jIso : Jᴴ * J = 1) (kIso : Kᴴ * K = 1)
    (Q : Matrix X X ℂ) (T : Matrix (X × C) (C × X) ℂ)
    (iso : Tᴴ * T = 1) (adj : Q.IsHermitian) (idem : IsIdempotentElem Q)
    (η : X → ℂ) (ε : C → ℂ) (ηLive : η ≠ 0) (εLive : ε ≠ 0)
    (anchor : Q *ᵥ η = η)
    (hostFlip : ∀ x : C → ℂ, T *ᵥ (fun p => x p.1 * η p.2) = fun p => η p.1 * x p.2)
    (probeFlip : ∀ x : X → ℂ, T *ᵥ (fun p => ε p.1 * x p.2) = fun p => x p.1 * ε p.2)
    (projection : Q ∈ R.currentCodeMapBank host host 0 0 K K)
    (wire : (1 : Matrix C C ℂ) ∈ R.currentCodeMapBank probe probe 0 0 J J)
    (actual : T ∈ R.currentCodeMapBank (Fin.append probe host) (Fin.append host probe) 0 0
      (orderedProductChart J K) (orderedProductChart K J))
    (M : MarkedMirrorPlacement R) (conj : P.field.K →+* P.field.K)
    (keep : ∀ a, emb (conj a) = star (emb a))
    (edge : ∀ a b, emb (P.block a b ^ (M.period-1)) = star (emb (P.block a b)))
    (left : ∀ i a, emb (P.leftFields.get (M.leftLabel i) a) = star (emb (P.leftFields.get i a)))
    (right : ∀ i b, emb (P.rightFields.get (M.rightLabel i) b) = star (emb (P.rightFields.get i b)))
    (finite : (ResidueBoundaryGadget.rays R (operatorContour host host)).Finite) :
    T * ((1 : Matrix C C ℂ) ⊗ₖ Q) = (Q ⊗ₖ (1 : Matrix C C ℂ)) * T := by
  have actual' : T ∈ R.currentCodeMapBank (Fin.append probe host) (Fin.append host probe)
      (Fin.append (0 : Fin n → R.PortCurrent) (0 : Fin a → R.PortCurrent))
      (Fin.append (0 : Fin a → R.PortCurrent) (0 : Fin n → R.PortCurrent))
      (orderedProductChart J K) (orderedProductChart K J) := by
    rw [zero_append', zero_append']
    exact actual
  obtain ⟨mate,h,hLive,mateRead⟩ := R.currentCodeMapBank_adjoint M edge left right conj keep actual'
  obtain ⟨proj,q,qLive,projRead⟩ := projection
  obtain ⟨ident,e,eLive,identRead⟩ := wire
  obtain ⟨cross,g,gLive,crossRead⟩ := actual'
  have unitRead : ident.table.map emb = emb e • (J * Jᴴ) := by
    simpa only [Matrix.mul_one] using identRead
  obtain ⟨marginal,read⟩ := exists_placedRangeMarginal_of_mate K J kIso jIso Q T proj ident cross mate
    emb (emb q) (emb e) (emb g) (emb h) projRead unitRead crossRead mateRead
    (fun U => exists_traceLast_append R U)
  have amountLive : emb g * ((emb e * emb q) * emb h) * (Fintype.card C : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero ((map_ne_zero emb).mpr gLive)
      (mul_ne_zero (mul_ne_zero ((map_ne_zero emb).mpr eLive) ((map_ne_zero emb).mpr qLive))
        ((map_ne_zero emb).mpr hLive))) (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have powers := marginal.finite_serialPowerRays_of_supportedRead emb K kIso
    (anchoredProjectionMarginal T Q) _ amountLive read finite
  exact anchoredProjection_commute_of_two_units T Q iso adj idem η ε ηLive εLive anchor hostFlip probeFlip powers

end SymPlGH.TwoSorted.ResiduePalette
