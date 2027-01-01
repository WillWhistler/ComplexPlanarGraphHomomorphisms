module

public import SymPlGH.Evaluation.Odd.Selection.LoopCentreSpan
public import SymPlGH.Evaluation.Odd.Selection.PairGramTransfer

@[expose] public section

attribute [local simp] Function.swap

/-!
# The Gram and the centre diagram of the comparison code read in the loop basis (Lemma 15.17)

See Lemma 15.17.

Let `Φ` read vectors isometrically and multiplicatively for a product `prod` (`read_gram_sum`), and let `w` be vectors
reading the pair units `t^{ab}_g` of a family of subgroups `S_{ab}` of the live grades of the pairs (the live grades
for the range `J`, the centres `pairCentre` for the centre of `J`), with normalisations `n_{ab}`, so that `f = n w` is
an orthonormal family when `|n_{ab}|² Tr p_a Tr p_b = 1`, and `E = Σ f f^*` the projection onto its span.

* `pairUnitL_mul_cross`, `trace_pairUnitL_cross`: pair units of different pairs multiply to zero and are orthogonal;
* `read_gram_blocks`: **the reading of `prod (E ⊗ E) prod^* w_k` is `|n_{ab}|⁴ Tr p_a Tr p_b |S_{ab}| Φ(w_k)`** for `k`
  of the pair `(a, b)`. With the orthonormal normalisation this is `|S_{ab}| / (Tr p_a Tr p_b)`: for `S = pairLive` the
  Gram `v v^*` of the code on `J_{ab}`, for `S = pairCentre` the diagram of F5 2 at the unit; one eigenvalue of either
  gives the inputs of `pairCount_eq_of_weighted` and `pairCentre_card_eq_of_weighted` with the weights `Tr p_a`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Selection

open Matrix
open scoped BigOperators Kronecker ComplexOrder

namespace LoopSystem

variable {A : MatchingCutAlgebra} {Z : CentralBlocks A} {L : StarSubalgebra ℂ (Matrix A.ι A.ι ℂ)}
  (hzero : ∀ x ∈ L, x ∈ A.part 0 → x ∈ Z.S)

/-- **Pair units of different pairs multiply to zero.** -/
theorem pairUnitL_mul_cross {a b c d : Fin Z.r} (hne : (a, b) ≠ (c, d)) (g h : A.G) :
    pairUnitL Z L hzero a b g * pairUnitL Z L hzero c d h = 0 := by
  unfold pairUnitL
  rw [MatchingCutAlgebra.pairOp_mul]
  by_cases hac : a = c
  · have hbd : b ≠ d := fun e => hne (by rw [hac, e])
    have e : loopUnit Z L hzero b (-g) * loopUnit Z L hzero d (-h) = 0 := by
      rw [← (loopUnit_mem hzero b (-g)).2.2.2, ← (loopUnit_mem hzero d (-h)).2.2.1, Matrix.mul_assoc,
        ← Matrix.mul_assoc (Z.p b), Z.orth hbd, Matrix.zero_mul, Matrix.mul_zero]
    rw [e, kronecker_zero]
  · have e : loopUnit Z L hzero c h * loopUnit Z L hzero a g = 0 := by
      rw [← (loopUnit_mem hzero c h).2.2.2, ← (loopUnit_mem hzero a g).2.2.1, Matrix.mul_assoc,
        ← Matrix.mul_assoc (Z.p c), Z.orth (Ne.symm hac), Matrix.zero_mul, Matrix.mul_zero]
    rw [e, transpose_zero, zero_kronecker]

/-- **Pair units of different pairs are orthogonal for the trace form.** -/
theorem trace_pairUnitL_cross {a b c d : Fin Z.r} (hne : (a, b) ≠ (c, d)) (g h : A.G) :
    ((pairUnitL Z L hzero a b g)ᴴ * pairUnitL Z L hzero c d h).trace = 0 := by
  unfold pairUnitL
  rw [MatchingCutAlgebra.pairOp_star, MatchingCutAlgebra.pairOp_mul, trace_kronecker, trace_transpose]
  by_cases hac : a = c
  · have hbd : b ≠ d := fun e => hne (by rw [hac, e])
    have hb : (loopUnit Z L hzero b (-g))ᴴ * Z.p b = (loopUnit Z L hzero b (-g))ᴴ := by
      rw [← Z.herm b, ← conjTranspose_mul, (loopUnit_mem hzero b (-g)).2.2.1]
    have e : (loopUnit Z L hzero b (-g))ᴴ * loopUnit Z L hzero d (-h) = 0 := by
      rw [← (loopUnit_mem hzero d (-h)).2.2.1, ← hb, Matrix.mul_assoc, ← Matrix.mul_assoc (Z.p b), Z.orth hbd,
        Matrix.zero_mul, Matrix.mul_zero]
    rw [e, trace_zero, mul_zero]
  · have ha : Z.p a * (loopUnit Z L hzero a g)ᴴ = (loopUnit Z L hzero a g)ᴴ := by
      rw [← Z.herm a, ← conjTranspose_mul, (loopUnit_mem hzero a g).2.2.2]
    have e : loopUnit Z L hzero c h * (loopUnit Z L hzero a g)ᴴ = 0 := by
      rw [← (loopUnit_mem hzero c h).2.2.2, ← ha, Matrix.mul_assoc, ← Matrix.mul_assoc (Z.p c),
        Z.orth (Ne.symm hac), Matrix.zero_mul, Matrix.mul_zero]
    rw [e, trace_zero, zero_mul]

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **The reading of the Gram of the product on the span of the pair units of a family of subgroups**: with
`f_{ab,g} = n_{ab} w_{ab,g}` for `g ∈ S_{ab}` (and zero otherwise), for `k ∈ S_{ab}` the reading of
`prod (E ⊗ E) prod^* w_{ab,k}` is `|n_{ab}|⁴ Tr p_a Tr p_b |S_{ab}| Φ(w_{ab,k})`. -/
theorem read_gram_blocks (prod : Matrix V (V × V) ℂ) (Φ : (V → ℂ) →ₗ[ℂ] Matrix (A.ι × A.ι) (A.ι × A.ι) ℂ)
    (hinner : ∀ u v : V → ℂ, ((Φ u)ᴴ * Φ v).trace = star u ⬝ᵥ v)
    (hmul : ∀ u v : V → ℂ, Φ (prod *ᵥ pairFun u v) = Φ u * Φ v)
    (S : Fin Z.r × Fin Z.r → Finset A.G) (hS : ∀ ab, S ab ⊆ pairLive Z L ab.1 ab.2)
    (hsub : ∀ ab, ∀ g ∈ S ab, ∀ k ∈ S ab, k - g ∈ S ab)
    (w : Fin Z.r × Fin Z.r → A.G → (V → ℂ))
    (hw : ∀ ab, ∀ g ∈ S ab, Φ (w ab g) = pairUnitL Z L hzero ab.1 ab.2 g)
    (n : Fin Z.r × Fin Z.r → ℂ) {kb : Fin Z.r × Fin Z.r} {kg : A.G} (hk : kg ∈ S kb) :
    Φ (prod *ᵥ ((∑ i : (Fin Z.r × Fin Z.r) × A.G,
          vecMulVec (if i.2 ∈ S i.1 then n i.1 • w i.1 i.2 else 0)
            (star (if i.2 ∈ S i.1 then n i.1 • w i.1 i.2 else 0))) ⊗ₖ
        (∑ i : (Fin Z.r × Fin Z.r) × A.G,
          vecMulVec (if i.2 ∈ S i.1 then n i.1 • w i.1 i.2 else 0)
            (star (if i.2 ∈ S i.1 then n i.1 • w i.1 i.2 else 0))) *ᵥ (prodᴴ *ᵥ w kb kg))) =
      ((star (n kb) * n kb) ^ 2 * ((Z.p kb.1).trace * (Z.p kb.2).trace) * ((S kb).card : ℂ)) • Φ (w kb kg) := by
  classical
  rw [read_gram_sum prod Φ hinner hmul]
  set t := fun (ab : Fin Z.r × Fin Z.r) (g : A.G) => pairUnitL Z L hzero ab.1 ab.2 g with ht
  have hΦ : ∀ i : (Fin Z.r × Fin Z.r) × A.G, Φ (if i.2 ∈ S i.1 then n i.1 • w i.1 i.2 else 0) =
      if i.2 ∈ S i.1 then n i.1 • t i.1 i.2 else 0 := fun i => by
    split_ifs with h
    · rw [map_smul, hw _ _ h]
    · exact map_zero Φ
  have hterm : ∀ i j : (Fin Z.r × Fin Z.r) × A.G,
      ((Φ (if i.2 ∈ S i.1 then n i.1 • w i.1 i.2 else 0) * Φ (if j.2 ∈ S j.1 then n j.1 • w j.1 j.2 else 0))ᴴ *
          Φ (w kb kg)).trace •
        (Φ (if i.2 ∈ S i.1 then n i.1 • w i.1 i.2 else 0) * Φ (if j.2 ∈ S j.1 then n j.1 • w j.1 j.2 else 0)) =
        if i.1 = kb ∧ j.1 = kb ∧ i.2 ∈ S kb ∧ j.2 ∈ S kb then
          (star (n kb) * n kb) ^ 2 • (((t kb i.2 * t kb j.2)ᴴ * t kb kg).trace • (t kb i.2 * t kb j.2))
        else 0 := by
    intro i j
    rw [hΦ, hΦ, show Φ (w kb kg) = t kb kg from hw _ _ hk]
    obtain ⟨ab, g⟩ := i
    obtain ⟨cd, h⟩ := j
    dsimp only
    by_cases hg : g ∈ S ab
    · by_cases hh : h ∈ S cd
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hg), ite_eq_left_of_eq_true _ _ (eq_true hh)]
        by_cases e : ab = kb ∧ cd = kb
        · obtain ⟨rfl, rfl⟩ := e
          rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨rfl, rfl, hg, hh⟩)]
          simp only [Matrix.smul_mul, Matrix.mul_smul, conjTranspose_smul, trace_smul, smul_eq_mul, smul_smul,
            star_mul']
          congr 1
          ring
        · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun e' : ab = kb ∧ cd = kb ∧ g ∈ S kb ∧ h ∈ S kb =>
            e ⟨e'.1, e'.2.1⟩))]
          by_cases hij : ab = cd
          · subst hij
            have hik : ab ≠ kb := fun h' => e ⟨h', h'⟩
            obtain ⟨c, hc, -⟩ := pairUnitL_mul hzero (hS ab hg) (hS ab hh)
            have hc' : t ab g * t ab h = c • t ab (g + h) := hc
            have h0 : ((t ab (g + h))ᴴ * t kb kg).trace = 0 :=
              trace_pairUnitL_cross hzero (by rwa [Prod.mk.eta, Prod.mk.eta]) _ _
            simp only [Matrix.smul_mul, Matrix.mul_smul, hc', conjTranspose_smul, trace_smul, h0, smul_zero,
              zero_smul]
          · have hm : t ab g * t cd h = 0 := pairUnitL_mul_cross hzero (by rwa [Prod.mk.eta, Prod.mk.eta]) _ _
            simp only [Matrix.smul_mul, Matrix.mul_smul, hm, smul_zero]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hh), ite_eq_right_of_eq_false _ _ (eq_false
          (fun e' : ab = kb ∧ cd = kb ∧ g ∈ S kb ∧ h ∈ S kb => hh (by rw [e'.2.1]; exact e'.2.2.2)))]
        simp
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hg), ite_eq_right_of_eq_false _ _ (eq_false
        (fun e' : ab = kb ∧ cd = kb ∧ g ∈ S kb ∧ h ∈ S kb => hg (by rw [e'.1]; exact e'.2.2.1)))]
      simp
  simp only [hterm]
  have hblock : ∀ (F : A.G → A.G → Matrix (A.ι × A.ι) (A.ι × A.ι) ℂ),
      (∑ i : (Fin Z.r × Fin Z.r) × A.G, ∑ j : (Fin Z.r × Fin Z.r) × A.G,
        if i.1 = kb ∧ j.1 = kb ∧ i.2 ∈ S kb ∧ j.2 ∈ S kb then F i.2 j.2 else 0) =
        ∑ g ∈ S kb, ∑ h ∈ S kb, F g h := by
    intro F
    calc (∑ i : (Fin Z.r × Fin Z.r) × A.G, ∑ j : (Fin Z.r × Fin Z.r) × A.G,
          if i.1 = kb ∧ j.1 = kb ∧ i.2 ∈ S kb ∧ j.2 ∈ S kb then F i.2 j.2 else 0)
        = ∑ g, (if g ∈ S kb then ∑ h, (if h ∈ S kb then F g h else 0) else 0) := by
          rw [Fintype.sum_prod_type, Finset.sum_eq_single kb]
          · refine Finset.sum_congr rfl fun g _ => ?_
            rw [Fintype.sum_prod_type, Finset.sum_eq_single kb]
            · by_cases hg : g ∈ S kb
              · rw [ite_eq_left_of_eq_true _ _ (eq_true hg)]
                refine Finset.sum_congr rfl fun h _ => ?_
                by_cases hh : h ∈ S kb <;> simp [hg, hh]
              · rw [ite_eq_right_of_eq_false _ _ (eq_false hg)]
                exact Finset.sum_eq_zero fun h _ => by simp [hg]
            · intro cd _ hcd
              exact Finset.sum_eq_zero fun h _ => by simp [hcd]
            · intro hn; exact absurd (Finset.mem_univ _) hn
          · intro ab _ hab
            exact Finset.sum_eq_zero fun g _ => Finset.sum_eq_zero fun j _ => by simp [hab]
          · intro hn; exact absurd (Finset.mem_univ _) hn
      _ = ∑ g ∈ S kb, ∑ h ∈ S kb, F g h := by
          rw [Finset.sum_ite_mem, Finset.univ_inter]
          refine Finset.sum_congr rfl fun g _ => ?_
          rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [hblock (fun g h => (star (n kb) * n kb) ^ 2 • (((t kb g * t kb h)ᴴ * t kb kg).trace • (t kb g * t kb h)))]
  simp only [← Finset.smul_sum]
  rw [show Φ (w kb kg) = t kb kg from hw _ _ hk]
  rw [pairUnitL_gram_on hzero (hS kb) (hsub kb) hk, smul_smul, mul_assoc ((star (n kb) * n kb) ^ 2)]

end LoopSystem

end SymPlGH.Evaluation.Odd.Selection
