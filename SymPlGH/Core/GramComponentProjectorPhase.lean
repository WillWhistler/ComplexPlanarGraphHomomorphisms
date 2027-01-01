module

public import SymPlGH.Core.GramComponentTopProjector
public import SymPlGH.Statement.QbarNormPhase

/-!
# Top projectors determined by support and phase

The component size is the support cardinality of a Gram row.
Dividing the entry phase by that cardinality gives the top
projector directly and preserves its exact algebraic coefficients.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Core

open SymPlGH.Bridge (qbarComplexEmbedding)
open SymPlGH.Statement (Qbar qbarComplexPhase qbarComplexPhase_embed)
open scoped Classical Matrix

variable {X I J : Type} [Fintype X]

/-- Physical neighbours of a row in the Gram support. -/
def gramRowSupport {K : Type} [Zero K] (H : Matrix X X K) (x : X) : Finset X :=
  Finset.univ.filter (H x · ≠ 0)

/-- The fibre of a component is the row support. -/
theorem GramComponentPhaseChart.fibre_eq_rowSupport {H : Matrix X X ℂ}
    (C : GramComponentPhaseChart H I) (x : X) : C.fibre (C.component x) = gramRowSupport H x := by
  ext y
  simp only [GramComponentPhaseChart.fibre,gramRowSupport,Finset.mem_filter,Finset.mem_univ,true_and,C.support]
  exact eq_comm

/-- The actual entry phase, divided by the physical size of the
row's component, equals the normalized projector entry. -/
theorem GramComponentPhaseChart.componentTopProjection_eq_phase {H : Matrix X X ℂ}
    (C : GramComponentPhaseChart H I) (x y : X) :
    C.componentTopProjection x y = (H x y / (‖H x y‖ : ℂ)) / ((gramRowSupport H x).card : ℂ) := by
  unfold GramComponentPhaseChart.componentTopProjection
  rw [C.fibre_eq_rowSupport x]
  by_cases support : H x y ≠ 0
  · rw [ite_eq_left ((C.support x y).mp support).symm]
    congr 1
    symm
    apply (div_eq_iff (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr support))).mpr
    exact (C.phased x y).trans (by ring)
  · rw [ite_eq_right (fun same => support ((C.support x y).mpr same.symm)),
      not_ne_iff.mp support,zero_div,zero_div]

/-- Equal support and entry phase give the same projector, even
for different component labels and different positive caps. -/
theorem GramComponentPhaseChart.componentTopProjection_eq_of_support_phase
    {H H' : Matrix X X ℂ} (C : GramComponentPhaseChart H I) (C' : GramComponentPhaseChart H' J)
    (support : ∀ x y, H x y ≠ 0 ↔ H' x y ≠ 0)
    (phase : ∀ x y, H x y ≠ 0 → H x y / (‖H x y‖ : ℂ) = H' x y / (‖H' x y‖ : ℂ)) :
    C.componentTopProjection = C'.componentTopProjection := by
  ext x y
  have row : gramRowSupport H x = gramRowSupport H' x := by
    ext z
    simpa only [gramRowSupport,Finset.mem_filter,Finset.mem_univ,true_and] using support x z
  rw [C.componentTopProjection_eq_phase,C'.componentTopProjection_eq_phase,row]
  by_cases h : H x y ≠ 0
  · rw [phase x y h]
  · rw [not_ne_iff.mp h,not_ne_iff.mp (h ∘ (support x y).mpr),zero_div,zero_div]

/-- The coefficient table of the projector in the exact closure. -/
def qbarGramTopProjection (H : Matrix X X Qbar) : Matrix X X Qbar :=
  fun x y => qbarComplexPhase (H x y) / ((gramRowSupport H x).card : Qbar)

/-- The exact projector table agrees with the complex top
projection as soon as the latter has a unit component chart. -/
theorem GramComponentPhaseChart.componentTopProjection_eq_qbar
    (H : Matrix X X Qbar) (C : GramComponentPhaseChart (H.map qbarComplexEmbedding) I) :
    C.componentTopProjection = (qbarGramTopProjection H).map qbarComplexEmbedding := by
  ext x y
  have row : gramRowSupport (H.map qbarComplexEmbedding) x = gramRowSupport H x := by
    ext z
    change z ∈ Finset.univ.filter (fun a => qbarComplexEmbedding (H x a) ≠ 0) ↔
      z ∈ Finset.univ.filter (fun a => H x a ≠ 0)
    rw [Finset.mem_filter,Finset.mem_filter]
    exact and_congr_right (fun _ => map_ne_zero qbarComplexEmbedding)
  rw [C.componentTopProjection_eq_phase,row]
  simp only [Matrix.map_apply,qbarGramTopProjection,map_div₀,qbarComplexPhase_embed,map_natCast]

end SymPlGH.Core
