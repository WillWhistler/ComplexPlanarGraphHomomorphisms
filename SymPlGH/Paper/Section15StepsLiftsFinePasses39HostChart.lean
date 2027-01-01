module

public import SymPlGH.Paper.Section15StepsBothSidesRows

/-!
# Section 15.11, Lemma 15.43(i): passing the product of the host through a chart

A passage `c` through a wire cut by a projection `R`, read through a chart `J` (`J J^* = R` on the range) as a passage
`c'` of the chart coordinates, `c (1 ⊗ J) = (J ⊗ 1) c'`, passes every map `κ J ν (J^* ⊗ J^*)` whose core `ν`
commutes with the passages `c'` (`passesHostMap_of_chart`). On a wire with lists adjoined, passed by `ρ` on the lists
and by a map of carriers `u` on the wire, the concatenation of two factors (the list of the second factor carried past
the first wire, the lists multiplied) commutes with the passages (`concatGen_commutes`).

* `passesHostMap_iff_commutesPass`: passing a map `T₁ ⊗ T₂ → T₃` is commuting with the passages, the source passed
  factor by factor;
* `commutesPass_chart_adjoint`: the adjoint of the chart commutes with the passages;
* `passesHostMap_of_chart`;
* `listThen_left`, `listThen_right`: the two actions of the list algebra commute with `ρ` followed by `u`;
* `concatGen_eq_act`, `concatGen_commutes`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Chart

variable {D X W : Type} [Fintype D] [DecidableEq D] [Fintype X] [DecidableEq X] [Fintype W] [DecidableEq W]

/-- **Passing a map is commuting with the passages**, the source passed factor by factor. -/
theorem passesHostMap_iff_commutesPass {T₁ T₂ T₃ Xo : Type} [Fintype Xo] [DecidableEq Xo] [Fintype T₁]
    [DecidableEq T₁] [Fintype T₂] [DecidableEq T₂] [Fintype T₃] [DecidableEq T₃]
    (c₁ : Matrix (T₁ × Xo) (Xo × T₁) ℂ) (c₂ : Matrix (T₂ × Xo) (Xo × T₂) ℂ) (c₃ : Matrix (T₃ × Xo) (Xo × T₃) ℂ)
    (f : Matrix T₃ (T₁ × T₂) ℂ) :
    PassesHostMap c₁ c₂ c₃ f ↔ CommutesPass (successiveCarrierPassage c₁ c₂) c₃ f := by
  rw [passesHostMap_iff_blocks, commutesPass_iff_block]
  simp only [passageBlock_successiveCarrierPassage]

/-- **The adjoint of a chart commutes with the passages**: if `c (1 ⊗ J) = (J ⊗ 1) c'`, `c^* c = 1 ⊗ R`,
`c' c'^* = 1` and `J^* R = J^*`, then `c' (1 ⊗ J^*) = (J^* ⊗ 1) c`. -/
theorem commutesPass_chart_adjoint (c : Matrix (X × D) (D × X) ℂ) (c' : Matrix (W × D) (D × W) ℂ)
    (J : Matrix X W ℂ) (R : Matrix X X ℂ) (hJ : CommutesPass c' c J)
    (hc : cᴴ * c = (1 : Matrix D D ℂ) ⊗ₖ R) (hc' : c' * c'ᴴ = 1) (hJR : Jᴴ * R = Jᴴ) :
    CommutesPass c c' Jᴴ := by
  unfold CommutesPass at hJ ⊢
  have e1 : ((1 : Matrix D D ℂ) ⊗ₖ Jᴴ) * cᴴ = c'ᴴ * (Jᴴ ⊗ₖ (1 : Matrix D D ℂ)) := by
    have := congrArg conjTranspose hJ
    simpa only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one] using this
  calc c' * ((1 : Matrix D D ℂ) ⊗ₖ Jᴴ) = c' * (((1 : Matrix D D ℂ) ⊗ₖ Jᴴ) * (cᴴ * c)) := by
        rw [hc, ← mul_kronecker_mul, Matrix.one_mul, hJR]
    _ = c' * c'ᴴ * (Jᴴ ⊗ₖ (1 : Matrix D D ℂ)) * c := by
        rw [← Matrix.mul_assoc _ cᴴ, e1]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [hc', Matrix.one_mul]

/-- **A map read through a chart passes the object**: if `μ = κ J ν (J^* ⊗ J^*)` and `ν` commutes with the passages
`c'` of the chart coordinates, then `c` passes `μ`. -/
theorem passesHostMap_of_chart (c : Matrix (X × D) (D × X) ℂ) (c' : Matrix (W × D) (D × W) ℂ)
    (J : Matrix X W ℂ) (R : Matrix X X ℂ) (hJ : CommutesPass c' c J)
    (hc : cᴴ * c = (1 : Matrix D D ℂ) ⊗ₖ R) (hc' : c' * c'ᴴ = 1) (hJR : Jᴴ * R = Jᴴ)
    (μ : Matrix X (X × X) ℂ) (ν : Matrix W (W × W) ℂ) (κ : ℂ) (hμ : μ = κ • (J * ν * (Jᴴ ⊗ₖ Jᴴ)))
    (hν : CommutesPass (successiveCarrierPassage c' c') c' ν) : PassesHostMap c c c μ := by
  rw [passesHostMap_iff_commutesPass, hμ]
  have hA := commutesPass_chart_adjoint c c' J R hJ hc hc' hJR
  have h := ((hA.passKron hA).passComp hν).passComp hJ
  rw [Matrix.mul_assoc]
  exact h.passSmul κ

end Chart

section Lists

variable {F : CodeFamily Bool} {N : ℕ} (w : Fin N → Bool) {Dt Z Y : Type} [Fintype Dt] [DecidableEq Dt]
  [Fintype Z] [DecidableEq Z] [Fintype Y] [DecidableEq Y] (V : F.Carrier Dt) (Wc : F.Carrier Z)

/-- **The left action of the lists commutes with the passage** `ρ` on the lists followed by any passage `u` of the
wire, the fine classes passing the lists by `ρ`. -/
theorem listThen_left (u : Matrix (Z × Dt) (Dt × Z) ℂ) :
    CommutesPass (successiveCarrierPassage (listRhoPass F w V) (successiveCarrierPassage (listRhoPass F w V) u))
      (successiveCarrierPassage (listRhoPass F w V) u) (leftActMap (F := F) w Z) := by
  rw [leftActMap_eq]
  exact (commutesPass_assoc _ _ _).passComp ((rhoPass_mul _ _ _).passKron CommutesPass.passOne)

/-- **The right action of the lists commutes with the passage** `ρ` on the lists followed by a map of carriers `u`. -/
theorem listThen_right (u : Matrix (Z × Dt) (Dt × Z) ℂ) (hu : CodeFamily.Carrier.Hom (V.tensor Wc) (Wc.tensor V) u) :
    CommutesPass (successiveCarrierPassage (successiveCarrierPassage (listRhoPass F w V) u) (listRhoPass F w V))
      (successiveCarrierPassage (listRhoPass F w V) u) (rightActMap (F := F) w Wc) := by
  rw [rightActMap_eq]
  have s1 := (commutesPass_assoc (listRhoPass F w V) u (listRhoPass F w V)).adjoint_of_unitary
    assocMat_unitary.1 assocMat_unitary.2
  have s2 := (CommutesPass.passOne (cX := listRhoPass F w V)).passKron
    (rhoPass_framePassage_comm (w := w) V Wc hu)
  have s3 := listThen_left w V u
  exact (s1.passComp s2).passComp s3

theorem assocMatH_mul_apply {A B E U : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E] [Fintype U] (M : Matrix ((A × B) × E) U ℂ) (a : A) (b : B) (e : E) (u : U) :
    ((Carrier.assocMat A B E)ᴴ * M) (a, (b, e)) u = M ((a, b), e) u := by
  rw [Matrix.mul_apply, Finset.sum_eq_single ((a, b), e)]
  · simp [Carrier.assocMat]
  · rintro ⟨⟨a', b'⟩, e'⟩ _ h
    simp only [Matrix.conjTranspose_apply, Carrier.assocMat, Matrix.of_apply]
    rw [if_neg, star_zero, zero_mul]
    rintro ⟨h1, h2, h3⟩; exact h (by rw [h1, h2, h3])
  · simp

/-- **The concatenation is the right action of the second list on the first factor**, regrouped. -/
theorem concatGen_eq_act :
    concatGen w Wc (Y := Y) = (Carrier.assocMat (F.Tup w) Z Y)ᴴ *
      ((rightActMap (F := F) w Wc ⊗ₖ (1 : Matrix Y Y ℂ)) * Carrier.assocMat (F.Tup w × Z) (F.Tup w) Y) := by
  ext ⟨g, x, y⟩ ⟨⟨a, s⟩, ⟨b, s'⟩⟩
  rw [assocMatH_mul_apply, Carrier.mul_assocMat_apply, concatGen_eq_submatrix]
  simp only [Matrix.submatrix_apply, id_eq, concatSplitGen, genSplit, Equiv.prodAssoc_symm_apply, Matrix.of_apply,
    kroneckerMap_apply, rightActMap, Matrix.one_apply]

/-- **The concatenation commutes with the passages**: the fine classes pass the lists by `ρ`, the first wire by a map
of carriers `u` and the second wire by `u'`. -/
theorem concatGen_commutes (u : Matrix (Z × Dt) (Dt × Z) ℂ) (hu : CodeFamily.Carrier.Hom (V.tensor Wc) (Wc.tensor V) u)
    (u' : Matrix (Y × Dt) (Dt × Y) ℂ) :
    CommutesPass (successiveCarrierPassage (successiveCarrierPassage (listRhoPass F w V) u)
        (successiveCarrierPassage (listRhoPass F w V) u'))
      (successiveCarrierPassage (listRhoPass F w V) (successiveCarrierPassage u u')) (concatGen w Wc (Y := Y)) := by
  rw [concatGen_eq_act]
  have a := commutesPass_assoc (successiveCarrierPassage (listRhoPass F w V) u) (listRhoPass F w V) u'
  have b := (listThen_right w V Wc u hu).passKron (CommutesPass.passOne (cX := u'))
  have c := (commutesPass_assoc (listRhoPass F w V) u u').adjoint_of_unitary assocMat_unitary.1 assocMat_unitary.2
  exact (a.passComp b).passComp c

end Lists

end SymPlGH.Paper.Section15Steps
