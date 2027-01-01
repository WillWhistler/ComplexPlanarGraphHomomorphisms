module

public import SymPlGH.Problem.Ordinary.OrdinaryWordCutCoordinates

/-!
# Product charts of typed ordinary words

The chart is the product of the placed one-site charts in the
original order. It is real and isometric under the corresponding
site hypotheses. Its two intervals and next site give the chart
used by the reflected cap.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open Matrix
open scoped Classical BigOperators

variable {n a b : ℕ} {S C A K : Type} {Code : S → Type}
  (chart : ∀ s, Matrix (Fin 1 → C) (Code s) ℂ)

/-- The product chart in the given port order, including the empty word. -/
def ordinaryWordChart (word : Fin n → S) :
    Matrix (Fin n → C) (OrdinaryWordColours Code word) ℂ :=
  Matrix.of fun pins colours => ∏ i, chart (word i) (fun _ => pins i) (colours i)

/-- If all site charts are real, so is the ordinary word chart. -/
theorem ordinaryWordChart_real
    (real : ∀ s p i, star (chart s p i) = chart s p i)
    (word : Fin n → S) (pins : Fin n → C) (colours : OrdinaryWordColours Code word) :
    star (ordinaryWordChart chart word pins colours) = ordinaryWordChart chart word pins colours := by
  simp only [ordinaryWordChart,Matrix.of_apply,star_prod,real]

/-- If all site charts are isometries, so is the ordinary word chart. -/
theorem ordinaryWordChart_isometry [Fintype C]
    (unit : ∀ s, (chart s)ᴴ * chart s = 1) (word : Fin n → S) :
    (ordinaryWordChart chart word)ᴴ * ordinaryWordChart chart word = 1 := by
  ext x y
  let site (i : Fin n) (p : C) :=
    star (chart (word i) (fun _ => p) (x i)) * chart (word i) (fun _ => p) (y i)
  have siteMass (i : Fin n) : (∑ p : C, site i p) = if x i = y i then 1 else 0 := by
    calc
      _ = ((chart (word i))ᴴ * chart (word i)) (x i) (y i) := by
        rw [Matrix.mul_apply]
        exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) C).symm _ _ (fun _ => rfl)
      _ = _ := by rw [unit,Matrix.one_apply]
  calc
    _ = ∑ pins : Fin n → C, ∏ i, site i (pins i) := by
      simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,ordinaryWordChart,Matrix.of_apply,
        star_prod,site,Finset.prod_mul_distrib]
    _ = ∏ i : Fin n, ∑ p : C, site i p := (Fintype.prod_sum site).symm
    _ = _ := by
      simp_rw [siteMass]
      rw [Matrix.one_apply]
      by_cases equal : x = y
      · simp [equal]
      · obtain ⟨i,unequal⟩ := not_forall.mp (fun h => equal (funext h))
        rw [ite_eq_right equal]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right unequal)

/-- The word chart at a cut factors into the head chart, the site chart and the tail chart. -/
theorem ordinaryWordChart_cut (word : Fin (a+(b+1)) → S)
    (z : Fin a → C) (x : Fin (b+1) → C)
    (u : OrdinaryWordColours Code (ordinaryCutHead word))
    (c : Code (ordinaryCutSite word)) (v : OrdinaryWordColours Code (ordinaryCutTail word)) :
    ordinaryWordChart chart word (Fin.append z x) ((ordinaryWordCutEquiv word).symm (u,(c,v))) =
      ordinaryWordChart chart (ordinaryCutHead word) z u *
        prependSiteChart (chart (ordinaryCutSite word)) (ordinaryWordChart chart (ordinaryCutTail word)) x (c,v) := by
  simp only [ordinaryWordChart,Matrix.of_apply,prependSiteChart]
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left,Fin.append_right,ordinaryWordCutEquiv_head]
  rw [Fin.prod_univ_succ]
  simp only [ordinaryWordCutEquiv_site,ordinaryWordCutEquiv_tail]
  rfl

variable [∀ s, Fintype (Code s)] [Field K]

/-- Split the physical chart read of an entire placed state into
the same prefix and tail factors used by the next reflected cap. -/
theorem ordinaryWordChart_read_cut
    (real : ∀ s p i, star (chart s p i) = chart s p i)
    (word : Fin (a+(b+1)) → S) (coordinates : ∀ s, Code s ↪ A)
    (embed : K →+* ℂ) (f : (Fin (a+(b+1)) → A) → K)
    (table : (Fin (a+(b+1)) → C) → ℂ) (scale : ℂ)
    (entry : ∀ pins, table pins = scale *
      ((ordinaryWordChart chart word) *ᵥ (embed ∘ f ∘ ordinaryWordCoordinates coordinates word)) pins) :
    Matrix.of (fun out inp => table (Fin.append inp out)) =
      scale • (prependSiteChart (chart (ordinaryCutSite word)) (ordinaryWordChart chart (ordinaryCutTail word)) *
        splitOpenCoefficientMatrix embed (ordinaryWordCoordinates coordinates (ordinaryCutHead word))
          (coordinates (ordinaryCutSite word)) (ordinaryWordCoordinates coordinates (ordinaryCutTail word)) f *
        (ordinaryWordChart chart (ordinaryCutHead word))ᴴ) := by
  ext out inp
  simp only [Matrix.of_apply,entry,Matrix.smul_apply,smul_eq_mul]
  congr 1
  rw [Matrix.mulVec,dotProduct,Matrix.mul_apply]
  let E := ordinaryWordCutEquiv (Code := Code) word
  let term (p : OrdinaryWordColours Code (ordinaryCutHead word) ×
      (Code (ordinaryCutSite word) × OrdinaryWordColours Code (ordinaryCutTail word))) :=
    (prependSiteChart (chart (ordinaryCutSite word)) (ordinaryWordChart chart (ordinaryCutTail word)) out p.2 *
      splitOpenCoefficientMatrix embed (ordinaryWordCoordinates coordinates (ordinaryCutHead word))
        (coordinates (ordinaryCutSite word)) (ordinaryWordCoordinates coordinates (ordinaryCutTail word)) f p.2 p.1) *
      star (ordinaryWordChart chart (ordinaryCutHead word) inp p.1)
  calc
    _ = ∑ p, term p := by
      apply Fintype.sum_equiv E
      intro p
      rcases hp : E p with ⟨z,c,x⟩
      have read : p = (ordinaryWordCutEquiv word).symm (z,(c,x)) := by
        change p = E.symm (z,(c,x))
        rw [← hp,E.symm_apply_apply]
      rw [read]
      simp only [Function.comp_apply,ordinaryWordChart_cut,ordinaryWordCoordinates_cut,term,
        ordinaryWordChart_real chart real,splitOpenCoefficientMatrix,Matrix.of_apply]
      ring
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [term,Matrix.mul_apply,Finset.sum_mul,Matrix.conjTranspose_apply]

end SymPlGH.TwoSorted
