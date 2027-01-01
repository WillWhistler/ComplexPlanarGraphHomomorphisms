module

public import SymPlGH.Problem.Twin.TwinMeasure

/-!
# Expansion of finite GH moment data

A moment datum has a finite fibre of labelled amplitude copies above
each quotient colour. Its expanded matrix multiplies the quotient
interaction by one amplitude at each edge end. The expansion's GH
value is the degree-weighted quotient value on every finite multigraph.
This is the exact value identity, including loops
and isolated vertices.
-/

@[expose] public section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement

variable {K : Type} [Field K] {m : ℕ}
variable {Fibre : Fin m → Type}

/-- The labelled colours in the expansion of a finite moment datum. -/
abbrev MomentExpansionColor (Fibre : Fin m → Type) :=
  Σ c : Fin m, Fibre c

/-- The class of an expansion colour. -/
def momentExpansionClass
    (x : MomentExpansionColor Fibre) : Fin m := x.1

/-- The amplitude of an expansion colour. -/
def momentExpansionAmplitude
    (amplitude : ∀ c, Fibre c → K)
    (x : MomentExpansionColor Fibre) : K :=
  amplitude x.1 x.2

/-- The interaction of the moment expansion. -/
def momentExpansionInteraction
    (N : SymmetricInteraction K m)
    (amplitude : ∀ c, Fibre c → K)
    (x y : MomentExpansionColor Fibre) : K :=
  momentExpansionAmplitude amplitude x *
    momentExpansionAmplitude amplitude y * N.table x.1 y.1

/-- The moment expansion of a symmetric interaction is symmetric. -/
theorem momentExpansionInteraction_symmetric
    (N : SymmetricInteraction K m)
    (amplitude : ∀ c, Fibre c → K)
    (x y : MomentExpansionColor Fibre) :
    momentExpansionInteraction N amplitude x y =
      momentExpansionInteraction N amplitude y x := by
  simp only [momentExpansionInteraction]
  rw [N.symmetric]
  ring

variable [∀ c, Fintype (Fibre c)]

/-- The moment is a finite sum over labelled copies, so repeated
amplitudes carry their multiplicity. -/
noncomputable def momentExpansionWeight
    (amplitude : ∀ c, Fibre c → K)
    (c : Fin m) (degree : ℕ) : K :=
  ∑ copy : Fibre c, amplitude c copy ^ degree

private theorem momentExpansionWeight_eq_classSum
    (amplitude : ∀ c, Fibre c → K)
    (c : Fin m) (degree : ℕ) :
    momentExpansionWeight amplitude c degree =
      ∑ x : MomentExpansionColor Fibre,
        if x.1 = c then
          momentExpansionAmplitude amplitude x ^ degree
        else 0 := by
  classical
  simp [momentExpansionWeight, momentExpansionAmplitude,
    Fintype.sum_sigma]

/-- Exact expansion-to-moment equality on any finite multigraph.
The quotient need only be symmetric; no nonzero-amplitude assumption
is needed for this identity. -/
theorem momentExpansion_graphValue_eq_degreeWeighted
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (G : MultiGraph V E)
    (N : SymmetricInteraction K m)
    (amplitude : ∀ c, Fibre c → K) :
    (∑ σ : V → MomentExpansionColor Fibre,
      ∏ e, momentExpansionInteraction N amplitude
        (σ (G.src e)) (σ (G.dst e))) =
    ∑ τ : V → Fin m,
      (∏ e, N.table (τ (G.src e)) (τ (G.dst e))) *
      (∏ v, momentExpansionWeight amplitude
        (τ v) (G.degree v)) := by
  classical
  have h := proportionalMatrix_contraction G
    (momentExpansionInteraction N amplitude) N.table
    (momentExpansionClass (Fibre := Fibre))
    (momentExpansionAmplitude amplitude)
    (fun _ _ => (1 : K))
    (by intro i j; rfl)
  simpa only [momentExpansionClass,
    momentExpansionWeight_eq_classSum,
    mul_one, Finset.prod_const_one] using h

end SymPlGH.GHStatement
