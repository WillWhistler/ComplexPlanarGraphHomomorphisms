module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.GaugeTags

/-!
# The steps of the labels in the supports of the projectors of the tags in a gauge

See Lemma 17.27.

With gauge data of the tags, a coordinate of a sort letter other than a typed `X` in the support of the projector of a
tag has the tag as the index of its projection, whose family steps the labels by the grade of the tag; a coordinate of
a typed `X` in the support of its projector steps its labels by the tag when its projectors do (`hptX`). So the
projectors of the tags in the gauge step the labels in their supports (`gaugePt_shift`): the hypothesis `hshift` of the
ports of the guarded roles (`ports_one_twoS`, …), in any gauge with gauge data of the tags, in particular the coherent
matrix-unit gauge of type Q.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record Strand LabelProp CodeLegs
open Matrix
open scoped Matrix BigOperators

section Gauge

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {G : Type} [CommGroup G] [DecidableEq G] {N : ℕ} {W : Type}
  {Lp : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W)
  {d : ℕ} (tagTr : Fin d → G)
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀]
  (lineR : LineLetter N → Equiv.Perm J₀) (trXL : Bool → J₀ → J₀ → G)
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {R : RegularFibre F J₀} (P : PlainPalette R line neutral evenSort reader) (gg : FibreGauge R)
  (σ' : Fin T.letters → ι)
  {Gy : Option ι → Type} [∀ y, Fintype (Gy y)] [∀ y, DecidableEq (Gy y)]
  (Tf : ∀ y, Gy y → ∀ a b, Matrix (R.Idx (.letter y) a b) (R.Idx (.letter y) a b) ℂ)
  {M : Option ι → ℕ} (grOf : ∀ y, Gy y → G) (tagged : Option ι → Prop)
  (fam : ∀ y (l l' : J₀), R.Idx (.letter y) l l' → Gy y)
  (mult : ∀ y (l l' : J₀), R.Idx (.letter y) l l' → Fin (M y))
  (tagIx : ∀ x : Fin T.letters, Fin d → Gy (someL σ' x))
  (ptX : ∀ x : Fin T.letters, Fin d →
    Matrix (Fin (pdim (P.gauge gg).fibre (someL σ') x)) (Fin (pdim (P.gauge gg).fibre (someL σ') x)) ℂ)

/-- **The projectors of the tags in a gauge with gauge data of the tags step the labels in their supports by the
tags** when the projectors of a typed `X` do. -/
theorem gaugePt_shift (H : GaugeTags ρ tagTr lineR trXL P gg σ' Tf grOf tagged fam mult tagIx)
    (hptX : ∀ b v s, InSupp (ptX (ρ.letter (.odd b)) v) s →
      (coordLabels (P.gauge gg).fibre (someL σ') (ρ.letter (.odd b)) s).2 =
        tagTr v • (coordLabels (P.gauge gg).fibre (someL σ') (ρ.letter (.odd b)) s).1)
    (x : Fin T.letters) (v : Fin d) (s : Fin (pdim (P.gauge gg).fibre (someL σ') x)) (hx : IsSortT ρ x)
    (h : InSupp (gaugePt ρ P gg σ' fam tagIx ptX x v) s) :
    (coordLabels (P.gauge gg).fibre (someL σ') x s).2 =
      (tagSteps tagTr v : Equiv.Perm J₀) • (coordLabels (P.gauge gg).fibre (someL σ') x s).1 := by
  by_cases hX : ∃ b, ρ.letter (.odd b) = x
  · obtain ⟨b, rfl⟩ := hX
    rw [gaugePt_odd ρ P gg σ' fam tagIx ptX b v] at h
    exact hptX b v s h
  · have hX' : ∀ b, ρ.letter (.odd b) ≠ x := fun b e => hX ⟨b, e⟩
    have hf : famT P gg σ' fam x s = tagIx x v := by
      rw [gaugePt_sort ρ P gg σ' fam tagIx ptX hx hX' v] at h
      by_contra hf
      exact inSupp_diagonal h (ite_eq_right hf)
    show (coordLabels (P.gauge gg).fibre (someL σ') x s).2 = tagTr v • (coordLabels (P.gauge gg).fibre (someL σ') x s).1
    rw [← H.tagGrade x v hx hX', ← hf]
    exact H.tf.shift _ (H.sortTagged x hx hX') _ _ _ (H.nz _ _ _ _)

end Gauge

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
