module

public import SymPlGH.Structure.Sheet.Labels
public import SymPlGH.Structure.Sheet.Normalize

@[expose] public section

attribute [local simp] Function.swap

/-!
# The path of length three with conjugate middle edge

Lemma 25.2: for a presentation whose fibres of
labels all have `t_L` rows and `t_R` columns,

  `(D D^* D)(x, y) = D(x, y) · m t_L t_R |λ|² ∏_j c_j(s_j, u_j)`,

with `c(s, s) = 1 + 2|κ|² + κ²` and `c(s, u) = 2 + |κ|² + κ̄/κ` for `s ≠ u`.
The gauges cancel because they have modulus one, the core because
`H H^* H = m H`, and the word sum factors over the axes.
-/

noncomputable section

namespace SymPlGH.Structure

open scoped BigOperators ComplexConjugate Matrix

/-- The factor `c(s, u)` of Lemma 25.3. -/
def cubicFactor (κ : ℂ) (s u : Bool) : ℂ :=
  if s = u then 1 + 2 * (Complex.normSq κ : ℂ) + κ ^ 2
  else 2 + (Complex.normSq κ : ℂ) + conj κ / κ

/-- One axis of the word sum. -/
theorem axis_sum (κ : ℂ) (hκ : κ ≠ 0) (s u : Bool) :
    (∑ u' : Bool, ∑ s' : Bool, (if s = u' then 1 else κ) * conj (if s' = u' then 1 else κ) *
      (if s' = u then 1 else κ)) = (if s = u then 1 else κ) * cubicFactor κ s u := by
  have n : (Complex.normSq κ : ℂ) = κ * conj κ := (Complex.mul_conj κ).symm
  cases s <;> cases u <;> simp [cubicFactor, n]
  all_goals (try field_simp)
  all_goals (try ring)

/-- A double sum over words of a product over axes is the product of the
double sums over the axes. -/
theorem sum_sum_prod {E : Type} [Fintype E] [DecidableEq E] (F : E → Bool → Bool → ℂ) :
    (∑ u : E → Bool, ∑ s : E → Bool, ∏ j, F j (u j) (s j)) = ∏ j, ∑ u, ∑ s, F j u s := by
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Fintype.prod_sum]

variable {l r : ℕ} {A : Fin l → Fin r → ℂ} (G : GridPresentation A)

/-- A finite-order element times its conjugate is one. -/
alias phase_mul_conj := SymPlGH.Structure.mul_conj_tors

/-- A sum over colours of a function of the labels, with fibres of one size. -/
theorem sum_labels {n : ℕ} {C E M : Type} [Fintype C] [Fintype E] [DecidableEq C] [DecidableEq E]
    [AddCommMonoid M] (core : Fin n → C) (word : Fin n → E) (t : ℕ)
    (fibre : ∀ a s, (Finset.univ.filter fun x => core x = a ∧ word x = s).card = t)
    (f : C → E → M) :
    ∑ x, f (core x) (word x) = t • ∑ a, ∑ s, f a s := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ (fun x => (core x, word x))
    (fun x => f (core x) (word x)), Fintype.sum_prod_type, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => f a s), Finset.sum_const]
  · congr 1
    rw [← fibre a s]
    simp [Prod.ext_iff]
  · intro x hx
    simp only [Finset.mem_filter, Prod.ext_iff] at hx
    rw [hx.2.1, hx.2.2]

/-- With proportional classes of one size, every fibre of the left labels
has that size (the classes are the fibres, `rowClassSize_eq`). -/
theorem leftFibre_card (uniform : ∀ x x', rowClassSize A x = rowClassSize A x') (x0 : Fin l)
    (a : G.Core) (s : G.Axis → Bool) :
    (Finset.univ.filter fun x => G.leftCore x = a ∧ G.leftWord x = s).card = rowClassSize A x0 := by
  obtain ⟨x, hx, hw⟩ := G.left_onto a s
  rw [uniform x0 x, G.rowClassSize_eq x, hx, hw]

/-- The same on the right shore. -/
theorem rightFibre_card
    (uniform : ∀ y y', rowClassSize (transposeTable A) y = rowClassSize (transposeTable A) y')
    (y0 : Fin r) (b : G.Core) (u : G.Axis → Bool) :
    (Finset.univ.filter fun y => G.rightCore y = b ∧ G.rightWord y = u).card =
      rowClassSize (transposeTable A) y0 :=
  leftFibre_card G.transpose uniform y0 b u

/-- **(Lemma 25.3).** -/
theorem cubic_entry (tL tR : ℕ)
    (left_fibre : ∀ a s, (Finset.univ.filter fun x => G.leftCore x = a ∧ G.leftWord x = s).card = tL)
    (rightFibre : ∀ b u, (Finset.univ.filter fun y => G.rightCore y = b ∧ G.rightWord y = u).card = tR)
    (x : Fin l) (y : Fin r) :
    (∑ y', ∑ x', A x y' * conj (A x' y') * A x' y) =
      A x y * ((Fintype.card G.Core : ℂ) * tL * tR * Complex.normSq G.scale) *
        ∏ j, cubicFactor (G.axis j) (G.leftWord x j) (G.rightWord y j) := by
  classical
  have term : ∀ y' x', A x y' * conj (A x' y') * A x' y =
      (G.scale * Complex.normSq G.scale * G.leftPhase x * G.rightPhase y) *
        ((G.core (G.leftCore x) (G.rightCore y') * conj (G.core (G.leftCore x') (G.rightCore y')) *
          G.core (G.leftCore x') (G.rightCore y)) *
        (wordFactor G.axis (G.leftWord x) (G.rightWord y') * conj (wordFactor G.axis (G.leftWord x') (G.rightWord y')) *
          wordFactor G.axis (G.leftWord x') (G.rightWord y))) := by
    intro y' x'
    rw [G.entry, G.entry, G.entry]
    have p1 := phase_mul_conj (G.leftPhase_torsion x')
    have p2 := phase_mul_conj (G.rightPhase_torsion y')
    have n : (Complex.normSq G.scale : ℂ) = G.scale * conj G.scale := (Complex.mul_conj _).symm
    simp only [map_mul, n]
    set K := G.scale * G.scale * conj G.scale * G.leftPhase x * G.rightPhase y *
      (G.core (G.leftCore x) (G.rightCore y') * conj (G.core (G.leftCore x') (G.rightCore y')) *
        G.core (G.leftCore x') (G.rightCore y)) *
      (wordFactor G.axis (G.leftWord x) (G.rightWord y') * conj (wordFactor G.axis (G.leftWord x') (G.rightWord y')) *
        wordFactor G.axis (G.leftWord x') (G.rightWord y))
    linear_combination (K * (G.leftPhase x' * conj (G.leftPhase x'))) * p2 + K * p1
  simp_rw [term, ← Finset.mul_sum]
  have inner : ∀ y', (∑ x', (G.core (G.leftCore x) (G.rightCore y') *
        conj (G.core (G.leftCore x') (G.rightCore y')) * G.core (G.leftCore x') (G.rightCore y)) *
      (wordFactor G.axis (G.leftWord x) (G.rightWord y') * conj (wordFactor G.axis (G.leftWord x') (G.rightWord y')) *
        wordFactor G.axis (G.leftWord x') (G.rightWord y))) =
      tL • ∑ a', ∑ s', (G.core (G.leftCore x) (G.rightCore y') * conj (G.core a' (G.rightCore y')) *
        G.core a' (G.rightCore y)) * (wordFactor G.axis (G.leftWord x) (G.rightWord y') * conj (wordFactor G.axis s' (G.rightWord y')) *
        wordFactor G.axis s' (G.rightWord y)) :=
    fun y' => sum_labels G.leftCore G.leftWord tL left_fibre
      (fun a' s' => (G.core (G.leftCore x) (G.rightCore y') * conj (G.core a' (G.rightCore y')) *
        G.core a' (G.rightCore y)) * (wordFactor G.axis (G.leftWord x) (G.rightWord y') * conj (wordFactor G.axis s' (G.rightWord y')) *
        wordFactor G.axis s' (G.rightWord y)))
  simp_rw [inner]
  rw [sum_labels G.rightCore G.rightWord tR rightFibre (fun b' u' => tL • ∑ a', ∑ s',
    (G.core (G.leftCore x) b' * conj (G.core a' b') * G.core a' (G.rightCore y)) *
      (wordFactor G.axis (G.leftWord x) u' * conj (wordFactor G.axis s' u') * wordFactor G.axis s' (G.rightWord y)))]
  simp only [nsmul_eq_mul]
  have split : (∑ b', ∑ u', (tL : ℂ) * (∑ a', ∑ s',
      (G.core (G.leftCore x) b' * conj (G.core a' b') * G.core a' (G.rightCore y)) *
        (wordFactor G.axis (G.leftWord x) u' * conj (wordFactor G.axis s' u') * wordFactor G.axis s' (G.rightWord y)) : ℂ)) =
      (tL : ℂ) * ((∑ b', ∑ a', G.core (G.leftCore x) b' * conj (G.core a' b') * G.core a' (G.rightCore y)) *
        (∑ u', ∑ s', wordFactor G.axis (G.leftWord x) u' * conj (wordFactor G.axis s' u') * wordFactor G.axis s' (G.rightWord y))) := by
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b' _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u' _ => ?_
    rw [Finset.sum_mul_sum]
  rw [split]
  have core : (∑ b', ∑ a', G.core (G.leftCore x) b' * conj (G.core a' b') * G.core a' (G.rightCore y)) =
      (Fintype.card G.Core : ℂ) * G.core (G.leftCore x) (G.rightCore y) := by
    rw [Finset.sum_comm]
    have row : ∀ a', (∑ b', G.core (G.leftCore x) b' * conj (G.core a' b') * G.core a' (G.rightCore y)) =
        (Fintype.card G.Core : ℂ) * (if G.leftCore x = a' then 1 else 0) *
          G.core a' (G.rightCore y) := by
      intro a'
      have h := congrFun (congrFun G.hadamard (G.leftCore x)) a'
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul] at h
      rw [← Finset.sum_mul, ← h]
      rfl
    simp_rw [row]
    simp
  have words : (∑ u', ∑ s', wordFactor G.axis (G.leftWord x) u' * conj (wordFactor G.axis s' u') * wordFactor G.axis s' (G.rightWord y)) =
      wordFactor G.axis (G.leftWord x) (G.rightWord y) *
        ∏ j, cubicFactor (G.axis j) (G.leftWord x j) (G.rightWord y j) := by
    have expand : ∀ u' s', wordFactor G.axis (G.leftWord x) u' * conj (wordFactor G.axis s' u') * wordFactor G.axis s' (G.rightWord y) =
        ∏ j, ((if G.leftWord x j = u' j then 1 else G.axis j) *
          conj (if s' j = u' j then 1 else G.axis j) *
          (if s' j = G.rightWord y j then 1 else G.axis j)) := by
      intro u' s'
      simp only [wordFactor, map_prod, Finset.prod_mul_distrib]
    simp_rw [expand]
    rw [sum_sum_prod (fun j u' s' => (if G.leftWord x j = u' then 1 else G.axis j) *
      conj (if s' = u' then 1 else G.axis j) * (if s' = G.rightWord y j then 1 else G.axis j))]
    simp_rw [axis_sum _ (G.axis_ne_zero _)]
    rw [Finset.prod_mul_distrib]
    rfl
  rw [core, words, G.entry]
  unfold wordFactor
  ring

end SymPlGH.Structure
