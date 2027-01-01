module

public import SymPlGH.Evaluation.Ordinary.Palette.StandardCupFibre
public import SymPlGH.Evaluation.Ordinary.Palette.CutLoopWeights
public import SymPlGH.Evaluation.Symmetric.LabelReindex

/-!
# Cups in the regular fibre over reindexed labels

See Lemmas 17.16, 17.19 and 17.26.
The regular fibre is indexed by a set of simple representatives; the fermionic fibre writes them as pairs `(b, s)` of a
label and an exponent of the fermion, a reindexing of the labels along an equivalence `e : Lab' ≃ Lab`
(`PointedLabels.reindex`). For a cup on two letters the components at the labels `l, m` of the reindexed labels are the
components at `e l, e m` (`cupComp_reindex`): both are the coordinates of the bent basis vectors
(`cupComp_eq_inner_bend₂`), and the fibres of letters at reindexed labels are those at the image labels. So a standard
cup stays standard (`cupStandard_reindex`), the weights of the inner labels are those at the image labels
(`cupWeight_reindex`), and an average of the cup weights over the labels through a map `y` is an average over the
reindexed labels through every map agreeing with `y ∘ e` (`cupWeight_average_reindex`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory Matrix
open SymPlGH.Decision.Spaces SymPlGH.Evaluation.Symmetric SymPlGH.Evaluation.Ordinary
open scoped Matrix BigOperators InnerProductSpace

universe u v

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)]
  {d : MonoidalDagger Q} {Lab Lab' : Type} [Fintype Lab] [DecidableEq Lab] [Fintype Lab'] [DecidableEq Lab']
  (P : PointedLabels d Lab) (e : Lab' ≃ Lab) {L : Type} {F : Alphabet L} (R : GeneratedReading d F)
  {x y : L} (ω : F.homSpan .empty (.tensor (.letter x) (.letter y)))

/-- **The components of a cup on two letters at reindexed labels are the components at the image labels.** -/
theorem cupComp_reindex (l m : Lab') :
    cupComp (R.regularFibre (P.reindex e)) ω l m = cupComp (R.regularFibre P) ω (e l) (e m) := by
  funext i j
  exact (cupComp_eq_inner_bend₂ (P.reindex e) R ω l m i j).trans
    (cupComp_eq_inner_bend₂ P R ω (e l) (e m) i j).symm

/-- **A standard cup on two letters stays standard over reindexed labels.** -/
theorem cupStandard_reindex (h : CupStandard (R.regularFibre P) ω) :
    CupStandard (R.regularFibre (P.reindex e)) ω := by
  intro l m
  rw [cupComp_reindex]
  exact h (e l) (e m)

/-- **The weight of an inner label of a cup is the sum of the squared moduli of its components.** -/
theorem cupWeight_eq_sum_cupComp (a b : Lab) :
    cupWeight P R ω a b = ∑ p : (R.regularFibre P).Idx (.letter x) a b × (R.regularFibre P).Idx (.letter y) b a,
      star (cupComp (R.regularFibre P) ω a b p.1 p.2) * cupComp (R.regularFibre P) ω a b p.1 p.2 :=
  rfl

/-- **The weights of the inner labels of a cup on two letters at reindexed labels are those at the image labels.** -/
theorem cupWeight_reindex (a b : Lab') : cupWeight (P.reindex e) R ω a b = cupWeight P R ω (e a) (e b) := by
  rw [cupWeight_eq_sum_cupComp, cupWeight_eq_sum_cupComp, cupComp_reindex]
  rfl

/-- **An average of the cup weights through a map transports to reindexed labels** (Lemmas 17.19 and 17.26): if at
the base label `e x₀` the weighted sum over the labels of every function of `y` is `qw` times its average, then at
`x₀` the weighted sum over the reindexed labels of every function of a map `y'` with `y (e b) = y' b` is `qw` times
its average over the reindexed labels. -/
theorem cupWeight_average_reindex {Y : Type} (yl : Lab → Y) (yr : Lab' → Y) (hy : ∀ b, yl (e b) = yr b) (x₀ : Lab')
    {qw : ℂ} (h : ∀ g : Y → ℂ, ∑ b, cupWeight P R ω (e x₀) b * g (yl b) =
      qw * ((Fintype.card Lab : ℂ)⁻¹ * ∑ b, g (yl b))) (g : Y → ℂ) :
    ∑ b, cupWeight (P.reindex e) R ω x₀ b * g (yr b) = qw * ((Fintype.card Lab' : ℂ)⁻¹ * ∑ b, g (yr b)) := by
  have h1 : ∑ b, cupWeight (P.reindex e) R ω x₀ b * g (yr b) =
      ∑ b, cupWeight P R ω (e x₀) (e b) * g (yl (e b)) :=
    Finset.sum_congr rfl fun b _ => by rw [cupWeight_reindex, hy]
  have h2 : ∑ b, g (yr b) = ∑ b, g (yl (e b)) := Finset.sum_congr rfl fun b _ => by rw [hy]
  rw [h1, h2, Equiv.sum_comp e (fun b => cupWeight P R ω (e x₀) b * g (yl b)), Equiv.sum_comp e (fun b => g (yl b)),
    Fintype.card_congr e]
  exact h g

end SymPlGH.Evaluation.Ordinary.Palette
