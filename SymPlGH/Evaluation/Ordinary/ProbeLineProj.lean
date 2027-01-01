module

public import SymPlGH.Evaluation.Ordinary.ProbeRotate
public import SymPlGH.Evaluation.Ordinary.ProbePinchNatural

/-!
# The projection onto a line state is passed by the aggregate probe

Lemma 17.8 (the projection `Q_w` is natural through every neutral object, at every probe of the
neutral category). Let a state `t`
of a word move the aggregate probe by `T`, and a state `t'` of a word move it by `T'`, with a generated
cup `Ω` pairing `t ⊗ t'` to one. The costate `Ω*` is passed by the probe, so `t ⊗ t'` has trivial
transport: otherwise it would move a column of the pinching and `Ω*` would vanish on it
(`core_state_eq_zero`). So `t ⊗ t'` is passed by the probe (`projPasses_of_moves_id`), and bending
its second factor with a generated cap that turns `t'` into `conj t` gives `Q_t = t t*`
(`projPasses_ketBra_of_pair`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Frames SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Parity PlanarHom SymPlGH SymPlGH.FiniteType SymPlGH.Assembly
open OrderedCoordinateMatrix Matrix
open scoped BigOperators Matrix Kronecker

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {n : ℕ} {D : TriangleData n} {C : CodeAtoms (Fin n)}

/-- **A state paired to one by a cup passed by the probe has trivial transport.** -/
theorem transport_id_of_pairing {Z : Word Unit} {s : cI D (codePK C) Z → ℂ}
    {T : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ}
    (hm : ProbeMoves (D := D) (PK := codePK C) C Z s ⇑T)
    {Ω : Matrix (cI D (codePK C) Z) (cI D (codePK C) .empty) ℂ}
    (hΩ : ProjPasses D (codePK C) (pinchChannel C) Ωᴴ)
    (hpair : ∑ z, star (Ω z ()) * s z = 1) :
    ∀ X ∈ probeComm C, T X = X := by
  have hcol : ∀ q, T (pairColumn (pinchChannel C) q) = pairColumn (pinchChannel C) q := by
    intro q
    by_contra hq
    have h0 := core_state_eq_zero hΩ hm (pinchColumn_mem C q) hq ()
    have : ∑ z, Ωᴴ () z * s z = 1 := by
      simpa [Matrix.conjTranspose_apply] using hpair
    rw [h0] at this
    exact zero_ne_one this
  intro X hX
  rw [probeComm_eq_sum_columns hX, map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [map_smul, ← pinchColumn_eq C, hcol q]

/-- Bending the second factor of `t ⊗ t'` with a cap turning `t'` into `conj t` gives `t t*`. -/
theorem bend_ketBra {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (t : α → ℂ) (t' : β → ℂ) (cap : Matrix Unit (β × α) ℂ) (hbend : ∀ y, ∑ y', cap () (y', y) * t' y' = star (t y)) :
    (Matrix.of fun y x => t y * star (t x)) =
      ofEquiv (Equiv.prodUnique α Unit) * (((1 : Matrix α α ℂ) ⊗ₖ cap) *
        (ofEquiv (Equiv.prodAssoc α β α) * (((Matrix.of fun (z : α × β) (_ : Unit) => t z.1 * t' z.2) ⊗ₖ
          (1 : Matrix α α ℂ)) * (ofEquiv (Equiv.uniqueProd α Unit))ᴴ))) := by
  ext y x
  simp only [Matrix.mul_apply, Matrix.of_apply, ofEquiv_apply, Matrix.conjTranspose_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, Fintype.sum_unique,
    Equiv.prodUnique_apply, Equiv.prodAssoc_apply, Equiv.uniqueProd_apply]
  simp [ite_and, Prod.mk.injEq, ite_mul, mul_ite, Finset.sum_ite_eq, Finset.sum_ite_eq', ← hbend,
    Finset.mul_sum, apply_ite (starRingEnd ℂ)]
  rw [Finset.sum_eq_single y (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single x (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp only [ite_true, map_one, mul_one, one_mul]
  ring

/-- **The projection onto a state is passed by the probe**, given a state of a second word moving
the probe, a generated cup pairing the two states to one, and a generated cap turning the second
state into the conjugate of the first. -/
theorem projPasses_ketBra_of_pair (hgen : ∀ {Y Z : Word Unit} {g : Matrix (cI D (codePK C) Z) (cI D (codePK C) Y) ℂ},
      g ∈ (codeAlphabet D (codePK C)).homSpan Y Z → ProjPasses D (codePK C) (pinchChannel C) g)
    (idem : pinchChannel C * pinchChannel C = pinchChannel C)
    (natE : ∀ W : Word Unit, NaturalLeft (codeAlphabet D (codePK C)) (codeCross D (codePK C))
      (X := pair) (X' := pair) (pinchChannel C) W)
    {Y Y' : Word Unit} {t : cI D (codePK C) Y → ℂ} {t' : cI D (codePK C) Y' → ℂ}
    {T T' : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ}
    (hm : ProbeMoves (D := D) (PK := codePK C) C Y t ⇑T) (hmem : ∀ X ∈ probeComm C, T X ∈ probeComm C)
    (hm' : ProbeMoves (D := D) (PK := codePK C) C Y' t' ⇑T')
    {Ω : Matrix (cI D (codePK C) (.tensor Y Y')) (cI D (codePK C) .empty) ℂ}
    (hΩ : Ω ∈ (codeAlphabet D (codePK C)).homSpan .empty (.tensor Y Y'))
    (hpair : ∑ p : cI D (codePK C) Y × cI D (codePK C) Y', star (Ω p ()) * (t p.1 * t' p.2) = 1)
    {cap : Matrix (cI D (codePK C) .empty) (cI D (codePK C) (.tensor Y' Y)) ℂ}
    (hcap : cap ∈ (codeAlphabet D (codePK C)).homSpan (.tensor Y' Y) .empty)
    (hbend : ∀ y, ∑ y', cap () (y', y) * t' y' = star (t y)) :
    ProjPasses D (codePK C) (pinchChannel C) (X := Y) (Y := Y)
      (Matrix.of fun y x => t y * star (t x)) := by
  have hm2 := ProbeMoves.tensor (T₁ := ⇑T) (T₂ := ⇑T') hm hmem hm'
  have hid := transport_id_of_pairing (T := T' ∘ₗ T) hm2
    (hgen ((codeAlphabet D (codePK C)).adjoint_mem hΩ)) hpair
  have hs := projPasses_of_moves_id (pinchColumn_mem C) hm2 hid
  have h1 : ProjPasses D (codePK C) (pinchChannel C) (X := Y) (Y := .tensor .empty Y)
      (ofEquiv (Equiv.uniqueProd (cI D (codePK C) Y) Unit))ᴴ :=
    hgen ((codeAlphabet D (codePK C)).read_mem (.adjoint (.unitL Y)))
  have h2 := hs.tensor_right Y
  have h3 : ProjPasses D (codePK C) (pinchChannel C) (X := .tensor (.tensor Y Y') Y)
      (Y := .tensor Y (.tensor Y' Y))
      (ofEquiv (Equiv.prodAssoc (cI D (codePK C) Y) (cI D (codePK C) Y') (cI D (codePK C) Y))) :=
    hgen ((codeAlphabet D (codePK C)).read_mem (.assoc Y Y' Y))
  have h4 : ProjPasses D (codePK C) (pinchChannel C) (X := .tensor Y (.tensor Y' Y)) (Y := .tensor Y .empty)
      ((1 : Matrix (cI D (codePK C) Y) (cI D (codePK C) Y) ℂ) ⊗ₖ cap) :=
    (hgen hcap).tensor_left Y idem (natE Y)
  have h5 : ProjPasses D (codePK C) (pinchChannel C) (X := .tensor Y .empty) (Y := Y)
      (ofEquiv (Equiv.prodUnique (cI D (codePK C) Y) Unit)) :=
    hgen ((codeAlphabet D (codePK C)).read_mem (.unitR Y))
  have total := (((h1.comp h2).comp h3).comp h4).comp h5
  rw [bend_ketBra t t' cap hbend]
  exact total

end SymPlGH.Evaluation.Ordinary
