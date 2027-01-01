module

public import SymPlGH.Evaluation.Odd.Record.ChainBlockLift
public import SymPlGH.Evaluation.Odd.Record.ChainLiftCharts
public import SymPlGH.Evaluation.Odd.Record.Lift.LiftVacuumBlock
public import SymPlGH.Evaluation.Odd.Record.Lift.LiftBlockRestrict
public import SymPlGH.Evaluation.Odd.Record.Lift.LiftHostCut
public import SymPlGH.Evaluation.Odd.Record.Lift.LiftBlockCorners

@[expose] public section

attribute [local simp] Function.swap

/-!
# The scalar laws of the block lifts from the block laws of the host

Lemma 15.17 (`^B_i` is the lift of the block `B_i` at `c` on the whole reference `R`, and `T_i := h_i ^B_i^o`; in the
proof the passage restricts to these spaces, `h_i ^B_i (I − h_i) = 0`, and the other corner vanishes by the adjoint;
the blocks of the vacuum with standard loops; on a minimal available projection the positive traces are one scalar at
every block), Lemma 15.21 (the separability tensor).

Let `ρ : H → X₀` be a coisometry from a host onto a base lift, carrying the product, the unit and the self-passage of
the host to `α` times the compressed chain product, `β` times the compressed chain cup and the symmetry of the base
lift, and let `Q` be a projection of the host under the range of `ρ^* ρ`, central for the product, commuting with the
self-passage, under the support `e` of the product, on whose range the support `h` acts equally on both sides. If `Q`
cuts the host to a block, `Q W Q = d_B⁻¹ (η Q)^* (η Q)` for the separability morphism `W` and `η Q η^* = d_B`, the
cut `Q λ(h)` does too, with norm `d_B` times the central unit of `h` (`supportCut_sepMorW`, `unitSupportCut_norm`),
and the block lift (the range of the block cut on the base lift, with the restricted passages) satisfies the scalar
laws of a block with central support `h` (`liftAlgebraLaws_blockLift`): its compressed product has loop `α²`, its
unit norm `m² α²` times the central unit of `h` when `|β|⁻² d_B = m² α²`, and it satisfies the separability equation.

When `Q` is the host cut `ρ^* L ρ` of a projection `L` of the base lift central for the compressed chain product and
commuting with the symmetry of the base lift, and the range of `ρ^* ρ` is central for the product of the host and
commutes with its self-passage, the centrality of `Q` follows, and the equal action of `h` on both sides of the range
of `Q` follows from its equal action on both sides of the range of `L` (`liftAlgebraLaws_blockLift_hostCut`; the
vanishing corners of the uncut block of Lemma 15.17, `unitCommutes_of_passages`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains.BimCat

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Symmetric

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {H : BimCat F}
  (Q : H ⟶ H) {h : K} (hh : ∀ a, h * a = a * h)

end SymPlGH.Evaluation.Odd.Chains.BimCat

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat
  SymPlGH.Evaluation.Symmetric
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum.OpeningWireFamily

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {K' : Type} [Ring K'] [Algebra ℂ K'] [StarRing K'] {Fo : RefFrobenius K'}
  {π : R.refAlgebra laws →⋆ₐ[ℂ] K'} {P : PullSupport (R.refFrobenius laws) Fo π}
  (Wf : OpeningWireFamily laws π P)
  {p : ℕ} {base : Fin p → Fin R.letters} (ic : Fin R.letters → Wf.ι)

section Block

variable (X₀ : Fin p → BimCat Fo) (ι₀ : ∀ a, X₀ a ⟶ Wf.chainWord [ic (base a), ic (R.dual (base a))])
  (H : Fin p → BimCat Fo) (ρ : ∀ a, H a ⟶ X₀ a) (Q : ∀ a, H a ⟶ H a)
  (hQQ : ∀ a, Q a ≫ Q a = Q a) (hQs : ∀ a, BimCat.adj (Q a) = Q a)
  (hQr : ∀ a, Q a ≫ ρ a ≫ BimCat.adj (ρ a) = Q a)
  (h : Fin p → K') (hh : ∀ a b, h a * b = b * h a) (hhh : ∀ a, h a * h a = h a) (hhs : ∀ a, Star.star (h a) = h a)
  (pc₀ : ∀ (a : Fin p) (c : Fin R.letters), Structure.Passage BimCat.bimMonoidalDagger (X₀ a) (Wf.chainWord [ic c]))
  (hblock : ∀ (a : Fin p) (c : Fin R.letters),
    ((BimCat.adj (blockIncl X₀ H ρ Q hQQ hQs hQr h hh hhh hhs a) ≫ blockIncl X₀ H ρ Q hQQ hQs hQr h hh hhh hhs a) ▷
        Wf.chainWord [ic c]) ≫ (pc₀ a c).map =
      (pc₀ a c).map ≫ (Wf.chainWord [ic c] ◁
        (BimCat.adj (blockIncl X₀ H ρ Q hQQ hQs hQr h hh hhh hhs a) ≫ blockIncl X₀ H ρ Q hQQ hQs hQr h hh hhh hhs a)))
  (κ : ∀ c : Fin p, Wf.chainWord [] ⟶ Wf.chainWord [ic (base c)] ⊗ Wf.chainWord [ic (R.dual (base c))])
  (μc : ∀ a : Fin p, Wf.chainWord ([ic (base a), ic (R.dual (base a))] ++ [ic (base a), ic (R.dual (base a))]) ⟶
    Wf.chainWord [ic (base a), ic (R.dual (base a))])

end Block

section HostCut

variable (X₀ : Fin p → BimCat Fo) (ι₀ : ∀ a, X₀ a ⟶ Wf.chainWord [ic (base a), ic (R.dual (base a))])
  (H : Fin p → BimCat Fo) (ρ : ∀ a, H a ⟶ X₀ a) (hρ : ∀ a, BimCat.adj (ρ a) ≫ ρ a = 𝟙 (X₀ a))
  (L : ∀ a, X₀ a ⟶ X₀ a) (hLL : ∀ a, L a ≫ L a = L a) (hLs : ∀ a, BimCat.adj (L a) = L a)
  (h : Fin p → K') (hh : ∀ a b, h a * b = b * h a) (hhh : ∀ a, h a * h a = h a) (hhs : ∀ a, Star.star (h a) = h a)
  (pc₀ : ∀ (a : Fin p) (c : Fin R.letters), Structure.Passage BimCat.bimMonoidalDagger (X₀ a) (Wf.chainWord [ic c]))
  (hblock : ∀ (a : Fin p) (c : Fin R.letters),
    ((BimCat.adj (blockIncl X₀ H ρ (fun a => hostCut (ρ a) (L a)) (fun a => hostCut_idem (hρ a) (hLL a))
          (fun a => adj_hostCut (hLs a)) (fun a => hostCut_comp_range (hρ a)) h hh hhh hhs a) ≫
        blockIncl X₀ H ρ (fun a => hostCut (ρ a) (L a)) (fun a => hostCut_idem (hρ a) (hLL a))
          (fun a => adj_hostCut (hLs a)) (fun a => hostCut_comp_range (hρ a)) h hh hhh hhs a) ▷
        Wf.chainWord [ic c]) ≫ (pc₀ a c).map =
      (pc₀ a c).map ≫ (Wf.chainWord [ic c] ◁
        (BimCat.adj (blockIncl X₀ H ρ (fun a => hostCut (ρ a) (L a)) (fun a => hostCut_idem (hρ a) (hLL a))
            (fun a => adj_hostCut (hLs a)) (fun a => hostCut_comp_range (hρ a)) h hh hhh hhs a) ≫
          blockIncl X₀ H ρ (fun a => hostCut (ρ a) (L a)) (fun a => hostCut_idem (hρ a) (hLL a))
            (fun a => adj_hostCut (hLs a)) (fun a => hostCut_comp_range (hρ a)) h hh hhh hhs a)))
  (κ : ∀ c : Fin p, Wf.chainWord [] ⟶ Wf.chainWord [ic (base c)] ⊗ Wf.chainWord [ic (R.dual (base c))])
  (μc : ∀ a : Fin p, Wf.chainWord ([ic (base a), ic (R.dual (base a))] ++ [ic (base a), ic (R.dual (base a))]) ⟶
    Wf.chainWord [ic (base a), ic (R.dual (base a))])

end HostCut

end RecordDatum.OpeningWireFamily

end SymPlGH.Evaluation.Odd.Record
