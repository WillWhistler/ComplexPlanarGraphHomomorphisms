/-
Adapted from `planar-homomorphisms-lean/PlanarHom/TypedBipartiteSpectralColorTransport.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/
module

public import PlanarHom.TypedBipartiteSpectralColorTransport

/-! A color chart transports the exact value of every valid typed mixed code.
The input word and its domain-policy certificate are unchanged. -/

@[expose] public section

noncomputable section
open Classical
namespace PlanarHom.TypedBipartiteSpectral
open PlanarHom.Complexity
open PlanarHom.Complexity.MixedCode
open PlanarHom.PrescribedDomains
variable {C E K : Type} [Fintype C] [Fintype E] [Field K]
variable {bt ut dt : ℕ}

/-- Relabelling the colours along a bijection does not change the domain total evaluation. -/
theorem domainTotalEvaluation_color_equiv
    (e : C ≃ E) (M : Fin bt → Matrix E E K)
    (U : Fin ut → E → K) (w : E → K)
    (D : Fin dt → Set E) (g : MixedCode)
    (hg : g.Valid bt (ut + dt)) :
    totalEvaluation (fun l i j => M l (e i) (e j))
      (extendedUnaries (fun l i => U l (e i))
        (fun d => e ⁻¹' D d)) (fun i => w (e i)) g =
    totalEvaluation M (extendedUnaries U D) w g := by
  simp only [totalEvaluation_valid _ _ _ g hg]
  have hu : extendedUnaries (fun l i => U l (e i))
      (fun d => e ⁻¹' D d) =
      fun l i => extendedUnaries U D l (e i) := by
    funext l i
    refine Fin.addCases (fun l => ?_) (fun l => ?_) l
    · simp [extendedUnaries]
    · simp [extendedUnaries, indicator]
  rw [hu]
  rw [totalEvaluation_valid
    (fun l i j => M l (e i) (e j))
    (fun l i => extendedUnaries U D l (e i))
    (fun i => w (e i)) g hg]
  exact evaluate_color_equiv e g hg M (extendedUnaries U D) w

end PlanarHom.TypedBipartiteSpectral
