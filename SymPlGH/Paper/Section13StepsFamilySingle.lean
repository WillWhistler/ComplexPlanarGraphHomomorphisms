module

public import SymPlGH.Paper.Section13StepsSingleParts
public import SymPlGH.Paper.Section13StepsFamilyNumbering
public import SymPlGH.Paper.Section13StepsFamilyTree

/-!
# Numbered parts are single, for a family of label wires (Lemmas 13.23 and 13.29(d))

For a family of label wires `F` with the slots of the list wire listed by `sort`, as many numbers of
each wire as labels, and orthonormal coordinates `R` of the algebra of numberings `N`:

* `fam_ract_eq_rho`: the right action of `N` on `N ⊗ Y` is `Π^* (1 ⊗ rm) Π`, read through the
  passage `Π` of the list wire through the carrier;
* `fam_numberedParts_single`: Lemma 13.23 for the family, the simple summands of `N` given by
  matrix units: for a decomposition of a carrier by the wire `L_s` with projections of rank at most
  one, carried by projections of rank at most one, the numbered parts are an orthogonal resolution
  of `N ⊗ Y` and each is single;
* `fam_numberedParts_traceForm`: the trace form of the bounds, `tr(λ(e_b(0,0)) Θ_j) ≤ s_b` and
  `tr(ρ(e_c(0,0)) Θ_j) ≤ s_c`, the form of `ComplexRecordData.TwoSidedLine`.

A single label wire is the family with one wire, so that these are also the statements for one
label wire.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsFamilySingle

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Evaluation.Odd.Record
open SymPlGH.Paper.StepsNumberedAlgebra SymPlGH.Paper.StepsFamilyNumbering
open SymPlGH.Paper.StepsFamilyTree SymPlGH.Paper.StepsSingleParts
open scoped Matrix Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k)

/-- **The right action of the algebra of numberings of the family, read through the passage**:
`w ↦ Π^* (1 ⊗ rm_w) Π` with `Π = F.compPass P sort R.ι`. -/
theorem fam_ract_eq_rho {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y) (w : Fin k → ℂ) :
    (famAlg R).ract (F.compPass P sort R.ι) w = rhoPass (famAlg R) (F.compPass P sort R.ι) w := by
  have e := passRightAct_eq_numbered (famRegAlg R) (famRegAlg_assoc R) (famRegAlg_mul_unit R)
    (famRefPass R P) (passLeft_of_passMul (famRegAlg R) (famRefPass R P) (famRefPass_productLaw R P))
    (famRefPass_unit R P) w
  exact e.symm

/-- **Lemma 13.23 for a family of label wires**, the simple summands of the algebra of numberings
`N` given by matrix units `W`. Let the wire `L_s` decompose a carrier `Y` by projections
`Q_a = θ(e_a ⊗ ·)` of rank at most one, `θ` commuting with the passages of every wire, and let the
decomposition be carried by projections `Q'_a` of rank at most one. Then `N ⊗ Y` is the orthogonal
sum of the ranges of the numbered parts `Θ_j`, and each range is single: the multiplicity of every
pair of summands is `0` or `1`, each summand lies in at most one pair of multiplicity `1` on the left
and at most one on the right, and the two summands of such a pair have the same size. -/
theorem fam_numberedParts_single (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s))
    (W : Wedderburn (famAlg R)) (s : σ) {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y)
    (θ : Matrix Y (F.X s × Y) ℂ) (hθ : CodeFamily.Carrier.Hom ((F.lineCarrier s).tensor P) P θ)
    (herm : ∀ a, (NumWires.decQ θ a).IsHermitian)
    (idem : ∀ a, NumWires.decQ θ a * NumWires.decQ θ a = NumWires.decQ θ a)
    (sum : ∑ a, NumWires.decQ θ a = 1) (rank : ∀ a, (NumWires.decQ θ a).rank ≤ 1)
    (Q' : F.X s → Matrix Y Y ℂ) (carried : (famWires R full).IsCarried (F.compPass P sort R.ι) θ Q')
    (rank' : ∀ a, (Q' a).rank ≤ 1) :
    ((∀ j, (famAlg R).IsMap ((famWires R full).Theta θ j)) ∧
      (∀ j, ((famWires R full).Theta θ j)ᴴ = (famWires R full).Theta θ j) ∧
      (∀ j j', (famWires R full).Theta θ j * (famWires R full).Theta θ j' =
        if j = j' then (famWires R full).Theta θ j else 0) ∧
      ∑ j, (famWires R full).Theta θ j = (famAlg R).O ⊗ₖ (1 : Matrix Y Y ℂ)) ∧
    ∀ j, IsSingle (famAlg R) W (F.compPass P sort R.ι)
      (LinearMap.range ((famWires R full).Theta θ j).mulVecLin) :=
  numberedParts_single W (famWires R full) (famPass R full P)
    (fun w _ => fam_ract_eq_rho R P w) s θ herm idem sum rank
    (fun j => fam_Theta_commutes R full s P θ hθ j) Q' carried rank'

/-- **The trace form of Lemma 13.23 for a family of label wires**: under the hypotheses of
`fam_numberedParts_single`, `tr(λ(e_b(0,0)) Θ_j) ≤ s_b` and `tr(ρ(e_c(0,0)) Θ_j) ≤ s_c` for every
number `j` and all summands `b`, `c`; this is the form of `ComplexRecordData.TwoSidedLine`
(`twoSidedLine_of_actionForms`). -/
theorem fam_numberedParts_traceForm (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s))
    (W : Wedderburn (famAlg R)) (s : σ) {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y)
    (θ : Matrix Y (F.X s × Y) ℂ)
    (idem : ∀ a, NumWires.decQ θ a * NumWires.decQ θ a = NumWires.decQ θ a)
    (rank : ∀ a, (NumWires.decQ θ a).rank ≤ 1)
    (Q' : F.X s → Matrix Y Y ℂ) (carried : (famWires R full).IsCarried (F.compPass P sort R.ι) θ Q')
    (rank' : ∀ a, (Q' a).rank ≤ 1) (j : Fin (F.slotCount sort s)) :
    (∀ b, (((famAlg R).lact (W.e b (W.i0 b) (W.i0 b)) * (famWires R full).Theta θ j).trace).re ≤
        (W.size b : ℝ)) ∧
      (∀ c, (((famAlg R).ract (F.compPass P sort R.ι) (W.e c (W.i0 c) (W.i0 c)) *
        (famWires R full).Theta θ j).trace).re ≤ (W.size c : ℝ)) := by
  obtain ⟨h', hh', hs', right⟩ := carried.2.2 j
  exact traceForm_of_forms W (famPass R full P).iso (famPass R full P).coiso
    (fun w _ => fam_ract_eq_rho R P w) ((famWires R full).γ s j) (NumWires.decQ θ)
    ((famWires R full).inN s j) (fun a => by rw [(famWires R full).mul_same, if_pos rfl])
    ((famWires R full).sum_x s j) idem rank rfl h' Q' (fun a => (hh' a).1) (fun a => (hh' a).2) hs'
    (fun a => (carried.1 a).2) rank' right

end SymPlGH.Paper.StepsFamilySingle
