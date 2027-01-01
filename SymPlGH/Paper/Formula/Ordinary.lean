module

public import SymPlGH.Paper.Formula.SortedAssembly
public import SymPlGH.Paper.Formula.Purification
public import SymPlGH.Structure.Sheet.Forward

/-!
# Ordinary mode: the zero sheet and the copy-table forms

Theorem 4.1 in ordinary mode. `ordinaryZeroSheet` is the zero sheet
of an ordinary presentation of the lift as a presentation, the restriction
of the lift to the colours of word zero (`EdgeProblem.zeroSheet` in
ordinary mode, `zeroSheet_ordinary`), and `zeroSheet_value` writes its
complex value with the entries `λ θ_x θ_y H(a_x, a_y)` of the presentation.
`exists_momentRatio_of_eq` and `transport_entry_of_eq` state the moment
comparison and the transported entry formula for a presentation of a table
equal to a copy table, as the lift is. `isPurified_norm`: the modulus of an
element of the group of `J` is in that group.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Formula

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Structure SymPlGH.Structure.Grid
open SymPlGH.Assembly SymPlGH.Core
open scoped BigOperators

section Group

variable {U : Type} [CommGroup U] {π : U →* ℚˣ} {γ : U →* ℂˣ}

theorem isPurified_norm (pos : ∀ u, 0 < ((π u : ℚˣ) : ℚ)) {z : ℂ} (hz : IsPurified π z) :
    IsPurified π ((‖z‖ : ℝ) : ℂ) := by
  obtain ⟨ζ, hζ, u, rfl⟩ := hz
  have hn : ‖ζ * (((π u : ℚˣ) : ℚ) : ℂ)‖ = (((π u : ℚˣ) : ℚ) : ℝ) := by
    rw [norm_mul, IsOfFinOrder.norm_eq_one hζ, one_mul, Complex.norm_ratCast]
    exact abs_of_pos (by exact_mod_cast pos u)
  rw [hn]
  have : ((((π u : ℚˣ) : ℚ) : ℝ) : ℂ) = (((π u : ℚˣ) : ℚ) : ℂ) := by push_cast; rfl
  rw [this]
  exact isPurified_prime π u

/-- `exists_momentRatio` for a presentation of a table equal to a copy table. -/
theorem exists_momentRatio_of_eq {l r m n : ℕ} (B : Fin l → Fin r → ℂ) (E : Fin m → Fin l)
    (E' : Fin n → Fin r) (w : Fin l → ℂ) (w' : Fin r → ℂ) {D : Fin m → Fin n → ℂ}
    (hD : D = copyTable B E E' w w') (G : GridPresentation D) (hr : 0 < r) (hn : 0 < n)
    (live : ∀ x y, B x y ≠ 0)
    (onto : Function.Surjective E) (onto' : Function.Surjective E')
    (t : Fin l → ℝ) (ht : ∀ x, 0 < t x) (hw : ∀ x, w x = (t x : ℂ))
    (law : RowProfileLaw B) (k : ℕ)
    (power : ∀ x d, RowActive B x d → rowProfileValue B x d k ≠ 0) (c : ℝ) (hc : 0 < c)
    (mult : ∀ x, ((Finset.univ.filter fun i => E i = x).card : ℂ) =
      ((c * rowLevel B x : ℝ) : ℂ) ^ k)
    (u : Fin l → ℂ) (hu : ∀ x x', rowLevel B x = rowLevel B x' → u x = u x') :
    ∃ R : ℕ → ℂ, ∀ a s d,
      classMoment (fun x => G.leftCore (Function.surjInv onto x))
          (fun x => G.leftWord (Function.surjInv onto x))
          (fun x => G.leftPhase (Function.surjInv onto x) * u x) a s d =
        R d * labelMoment G.leftCore G.leftWord G.leftPhase a s d := by
  subst hD
  exact exists_momentRatio B E E' w w' G hr hn live onto onto' t ht hw law k power c hc mult u hu

/-- `transport_entry` for a presentation of a table equal to a copy table. -/
theorem transport_entry_of_eq {l r m n : ℕ} (B : Fin l → Fin r → ℂ) (E : Fin m → Fin l)
    (E' : Fin n → Fin r) (w : Fin l → ℂ) (w' : Fin r → ℂ) {D : Fin m → Fin n → ℂ}
    (hD : D = copyTable B E E' w w') (G : GridPresentation D)
    (inj : Function.Injective π) (pos : ∀ u, 0 < ((π u : ℚˣ) : ℚ))
    (onto : Function.Surjective E) (onto' : Function.Surjective E')
    (hB : ∀ x y, IsPurified π (B x y)) (hw : ∀ x, IsPurified π (w x))
    (hw' : ∀ y, IsPurified π (w' y)) (x : Fin l) (y : Fin r) :
    transport π γ (B x y) =
      transport π γ G.scale *
        (G.leftPhase (Function.surjInv onto x) / transport π γ (w x)) *
        (G.rightPhase (Function.surjInv onto' y) / transport π γ (w' y)) *
        G.core (G.leftCore (Function.surjInv onto x)) (G.rightCore (Function.surjInv onto' y)) *
        wordFactor (fun ν => transport π γ (G.axis ν)) (G.leftWord (Function.surjInv onto x))
          (G.rightWord (Function.surjInv onto' y)) := by
  subst hD
  exact transport_entry B E E' w w' G inj pos onto onto' hB hw hw' x y

end Group

/-- The zero sheet of an ordinary edge, as a presentation: the restriction to
the colours of word zero (`EdgeProblem.zeroSheet` in ordinary mode). -/
def ordinaryZeroSheet {q : ℕ} (P : Presentation q)
    (G : GridPresentation (EdgeProblem.entry (.ordinary P))) :
    Presentation (EdgeProblem.zeroRowCount (S := .ordinary P) G) :=
  ⟨P.field, ⟨fun i j => P.interaction.table (EdgeProblem.zeroRow (S := .ordinary P) G i)
      (EdgeProblem.zeroRow (S := .ordinary P) G j),
    fun _ _ => P.interaction.symmetric _ _⟩⟩

theorem zeroSheet_ordinary {q : ℕ} (P : Presentation q)
    (G : GridPresentation (EdgeProblem.entry (.ordinary P))) :
    EdgeProblem.zeroSheet (.ordinary P) G = .ordinary (ordinaryZeroSheet P G) := rfl

/-- The complex value of the zero sheet as a sum over the colours of word
zero of the lift, with the entries of the presentation. -/
theorem zeroSheet_value {q : ℕ} (P : Presentation q)
    (G : GridPresentation (EdgeProblem.entry (.ordinary P))) (ordinary : G.IsOrdinary)
    (input : PlaneGraphInput) :
    (ordinaryZeroSheet P G).field.complexEmbedding (value (ordinaryZeroSheet P G) input) =
      ∑ σ : (∀ _ : Fin input.val.vertices,
          {y : Fin (EdgeProblem.ordinary P).rows // G.leftWord y = fun _ => false}),
        ∏ ε, G.scale * G.leftPhase (σ ((input.val.toGraph (Classical.choose input.property)).src
            ε)).1 *
          G.leftPhase (σ ((input.val.toGraph (Classical.choose input.property)).dst ε)).1 *
          G.core (G.leftCore (σ ((input.val.toGraph (Classical.choose input.property)).src ε)).1)
            (G.leftCore (σ ((input.val.toGraph (Classical.choose input.property)).dst ε)).1) := by
  classical
  obtain ⟨hc, hw, hp, -⟩ := ordinary
  let g := input.val.toGraph (Classical.choose input.property)
  let S : EdgeProblem := .ordinary P
  let rows : Fin (EdgeProblem.zeroRowCount (S := S) G) ≃
      {y : Fin (EdgeProblem.ordinary P).rows // G.leftWord y = fun _ => false} :=
    Equiv.ofBijective (fun i => ⟨EdgeProblem.zeroRow (S := S) G i,
      EdgeProblem.zeroRow_word (S := S) G i⟩)
      ⟨fun i j h => EdgeProblem.zeroRow_injective (S := S) G (congrArg Subtype.val h), fun x => by
        obtain ⟨i, hi⟩ := EdgeProblem.zeroRow_onto (S := S) G x.1 x.2
        exact ⟨i, Subtype.ext hi⟩⟩
  have h₀ : value (ordinaryZeroSheet P G) input =
      Grid.homSum g (ordinaryZeroSheet P G).interaction.table := rfl
  rw [h₀, Grid.map_homSum]
  have h₁ := Grid.homSum_equiv g rows
    (fun x y : {y : Fin (EdgeProblem.ordinary P).rows // G.leftWord y = fun _ => false} =>
      P.field.complexEmbedding (P.interaction.table (x.1 : Fin q) (y.1 : Fin q)))
  change Grid.homSum g (fun i j => P.field.complexEmbedding (P.interaction.table
    (rows i).1 (rows j).1)) = _
  rw [h₁]
  unfold Grid.homSum
  refine Finset.sum_congr rfl fun σ _ => Finset.prod_congr rfl fun ε _ => ?_
  have e := G.entry (σ (g.src ε)).1 (σ (g.dst ε)).1
  change P.field.complexEmbedding (P.interaction.table _ _) = _ at e
  refine e.trans ?_
  rw [hc, hp, hw, (σ (g.src ε)).2, (σ (g.dst ε)).2, wordFactor_self, mul_one]

/-- The complex value of a presentation is the graph sum of its complex table. -/
theorem complex_value {q : ℕ} (P : Presentation q) (input : PlaneGraphInput) :
    P.field.complexEmbedding (value P input) =
      Grid.homSum (input.val.toGraph (Classical.choose input.property))
        (fun x y => P.field.complexEmbedding (P.interaction.table x y)) := by
  have hv : value P input =
      Grid.homSum (input.val.toGraph (Classical.choose input.property)) P.interaction.table := rfl
  rw [hv, Grid.map_homSum]

end SymPlGH.Paper.Formula
