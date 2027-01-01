module

public import SymPlGH.Evaluation.Parity.ChainPhysical

/-!
# The physical value of a graph with corrected degrees

See Lemma 6.7 and Theorem 16.8: take every edge once, every conjugate edge `N - 1` times, and add loops so that every
private vertex has the wanted degree residue modulo a common period `N` of the phases and the
core. With the two marks pinned at the
physical colours `y`, the value of the ordinary edge `c β_x β_x' S` is
`c^{#} ∏ β_{y_i}^{d_i} t^{|Y|}` times the class-level value with `S` and
`S̄` on the edges and the moment `W(T_w)` at every private left vertex
(`pinnedValue_looped`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Evaluation.Parity

open PlanarHom SymPlGH SymPlGH.TwoSorted
open scoped BigOperators Classical

variable {W0 Y EE : Type} [Fintype W0] [Fintype Y] [Fintype EE] [DecidableEq W0] [DecidableEq Y]
  (Γ : MultiGraph ((Fin 2 ⊕ W0) ⊕ Y) EE) (b : EE → Bool) (N : ℕ) (T : W0 → ℕ)

/-- The two marks of the graph. -/
def loopPorts : Fin 2 ↪ (Fin 2 ⊕ W0) ⊕ Y := ⟨fun i => .inl (.inl i), fun i j h => by simpa using h⟩

variable {q n : ℕ} (cls : Fin q → Fin n) (β : Fin q → ℂ) (S : Fin n → Fin n → ℂ) (c t : ℂ)

/-- The physical edge `c β_x β_x' S(i(x), i(x'))`. -/
def physicalEdge : Fin q → Fin q → ℂ := fun x x' => c * β x * β x' * S (cls x) (cls x')

/-- **The physical value of the corrected graph.** -/
theorem pinnedValue_looped (hN : Even N) (h2 : 2 ≤ N) (hT : ∀ w, Even (T w))
    (heven : ∀ v, Even ((Finset.univ.filter fun e => Γ.src e = v).card +
      (Finset.univ.filter fun e => Γ.dst e = v).card))
    (hβ : ∀ x, β x ^ N = 1) (hdiag : ∀ a, S a a = 1) (hconj : ∀ a a', S a a' ^ (N - 1) = star (S a a'))
    (ht : ∀ i, classMoment cls β i 0 = t) (y : Fin 2 → Fin q) :
    pinnedPlaneGraphValue (withLoops Γ)
        (fun e => Matrix.of fun x x' => physicalEdge cls β S c x x' ^ allCopies Γ b N T e)
        (loopPorts (W0 := W0) (Y := Y)) y =
      c ^ (∑ e, allCopies Γ b N T e) *
        (∏ i, β (y i) ^ weightedDegree (withLoops Γ) (allCopies Γ b N T) (.inl (.inl i))) *
        t ^ Fintype.card Y *
        ∑ a : W0 → Fin n, (∏ w, classMoment cls β (a w) (T w)) *
          ∑ z : Y → Fin n, ∏ e, (if b e then star (S (Sum.elim (Sum.elim (fun i => cls (y i)) a) z (Γ.src e))
              (Sum.elim (Sum.elim (fun i => cls (y i)) a) z (Γ.dst e)))
            else S (Sum.elim (Sum.elim (fun i => cls (y i)) a) z (Γ.src e))
              (Sum.elim (Sum.elim (fun i => cls (y i)) a) z (Γ.dst e))) := by
  classical
  set k := allCopies Γ b N T
  set wd := weightedDegree (withLoops Γ) k
  -- the phases collect at the vertices
  have hA (col : (Fin 2 ⊕ W0) ⊕ Y → Fin q) :
      (∏ e, (Matrix.of fun x x' => physicalEdge cls β S c x x' ^ k e) (col ((withLoops Γ).src e)) (col ((withLoops Γ).dst e))) =
        c ^ (∑ e, k e) * ((∏ v, β (col v) ^ wd v) *
          ∏ e, S (cls (col ((withLoops Γ).src e))) (cls (col ((withLoops Γ).dst e))) ^ k e) := by
    simp only [Matrix.of_apply, physicalEdge]
    rw [prod_physical (withLoops Γ) k c β cls S col]
    ring
  unfold pinnedPlaneGraphValue
  conv_lhs => enter [2, col, 2]; rw [hA col]
  -- reassociate the vertices
  let e := Equiv.sumAssoc (Fin 2) W0 Y
  let F : (Fin 2 ⊕ (W0 ⊕ Y) → Fin n) → ℂ := fun cl =>
    ∏ f, S (cl (e ((withLoops Γ).src f))) (cl (e ((withLoops Γ).dst f))) ^ k f
  refine Eq.trans (b := c ^ (∑ f, k f) * ∑ col' : Fin 2 ⊕ (W0 ⊕ Y) → Fin q,
      if ∀ i, col' (.inl i) = y i then (∏ u, β (col' u) ^ wd (e.symm u)) * F (fun u => cls (col' u))
      else 0) ?_ ?_
  · rw [Finset.mul_sum]
    refine Fintype.sum_equiv (e.arrowCongr (Equiv.refl _)) _ _ fun col => ?_
    simp only [Equiv.arrowCongr_apply, Equiv.refl_apply, Function.comp_apply, F]
    have hp : (∀ i, col (loopPorts i) = y i) ↔ ∀ i, col (e.symm (.inl i)) = y i := Iff.rfl
    by_cases h : ∀ i, col (loopPorts i) = y i
    · rw [ite_eq_left h, ite_eq_left (hp.mp h)]
      congr 2
      · exact Fintype.prod_equiv e _ _ fun v => by simp
      · refine Finset.prod_congr rfl fun f _ => ?_
        simp
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (hp.mpr h')), mul_zero]
  rw [pinnedSum_physical y β cls (fun u => wd (e.symm u)) F]
  have hsym : ∀ (f : W0 → Fin n) (g : Y → Fin n),
      (Equiv.sumArrowEquivProdArrow W0 Y (Fin n)).symm (f, g) = Sum.elim f g := fun _ _ => rfl
  rw [← (Equiv.sumArrowEquivProdArrow W0 Y (Fin n)).symm.sum_comp, Fintype.sum_prod_type]
  simp only [hsym, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr]
  -- the moments at the private vertices
  have hmw (a : W0 → Fin n) (w : W0) :
      classMoment cls β (a w) (wd (e.symm (.inr (.inl w)))) = classMoment cls β (a w) (T w) :=
    classMoment_eq_of_modEq cls β N hβ
      (weightedDegree_withLoops_mod Γ b N T hN h2 hT heven (.inl (.inr w)) (fun i h => by cases h)) _
  have hmy (z : Y → Fin n) (u : Y) : classMoment cls β (z u) (wd (e.symm (.inr (.inr u)))) = t := by
    exact (classMoment_eq_of_modEq cls β N hβ
      (weightedDegree_withLoops_mod Γ b N T hN h2 hT heven (.inr u) (fun i h => by cases h)) _).trans (ht _)
  -- the edge factors
  have hF (a : W0 → Fin n) (z : Y → Fin n) :
      F (Sum.elim (fun i => cls (y i)) (Sum.elim a z)) =
        ∏ f, (if b f then star (S (Sum.elim (Sum.elim (fun i => cls (y i)) a) z (Γ.src f))
              (Sum.elim (Sum.elim (fun i => cls (y i)) a) z (Γ.dst f)))
            else S (Sum.elim (Sum.elim (fun i => cls (y i)) a) z (Γ.src f))
              (Sum.elim (Sum.elim (fun i => cls (y i)) a) z (Γ.dst f))) := by
    have hcl : ∀ v, Sum.elim (fun i => cls (y i)) (Sum.elim a z) (e v) =
        Sum.elim (Sum.elim (fun i => cls (y i)) a) z v := by
      rintro ((i | w) | u) <;> rfl
    simp only [F, Fintype.prod_sum_type, hcl]
    have hloop : ∀ v : (Fin 2 ⊕ W0) ⊕ Y,
        S (Sum.elim (Sum.elim (fun i => cls (y i)) a) z ((withLoops Γ).src (.inr v)))
          (Sum.elim (Sum.elim (fun i => cls (y i)) a) z ((withLoops Γ).dst (.inr v))) ^ k (.inr v) = 1 := by
      intro v
      simp only [withLoops, Sum.elim_inr, id, hdiag, one_pow]
    simp only [hloop, Finset.prod_const_one, mul_one]
    refine Finset.prod_congr rfl fun f _ => ?_
    change S _ _ ^ edgeCopies b N f = _
    unfold edgeCopies
    split_ifs with hb
    · exact hconj _ _
    · exact pow_one _
  have he : ∀ i : Fin 2, e.symm (Sum.inl i) = Sum.inl (Sum.inl i) := fun _ => rfl
  simp only [hmw, hmy, hF, Finset.prod_const, Finset.card_univ, he]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun z _ => ?_
  ring

end SymPlGH.Evaluation.Parity
