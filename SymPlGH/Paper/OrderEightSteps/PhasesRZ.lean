module

public import SymPlGH.Paper.OrderEightSteps.Forms
public import SymPlGH.Paper.OrderEightFamily.DiagonalZ

/-!
# The cores `R` and `Z` (Lemma 50.30)

**Lemma 50.30.** A matrix of the lemma with the core `R` or `Z` whose values of `F₁` and `F₃` are
torsion is of group type for `R`; for `Z` it is of group type, or its phases
`θ x = i ^ ω(x) (-1) ^ σ(x)` are of one of the forms (Za), (Zb), (Zc).

The proof is the finite check over the phases, with the tests `F₃` and `F₁`.
-/

@[expose] public section

namespace SymPlGH.Paper.OrderEightSteps

open SymPlGH.Paper.OrderEightFamily SymPlGH.Paper.OrderEight SymPlGH

/-- The property checked over the core `Z`: group type by the test of the form (Q), or one of the
forms (Za), (Zb), (Zc). -/
def propZ (s t : Fin 8 → ZMod 2) : Bool := gtST z4z2Add z4z2Neg zCode s t || testZ s t

theorem checkR_00 : (allVec 3 fun v => phaseBody (n := 8) (coreN 0 0 2 2 0 0 8) false (gtST (xorAdd 8) (id) (classCode 8 8)) (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem checkR_01 : (allVec 3 fun v => phaseBody (n := 8) (coreN 0 0 2 2 0 0 8) false (gtST (xorAdd 8) (id) (classCode 8 8)) (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem checkR_02 : (allVec 3 fun v => phaseBody (n := 8) (coreN 0 0 2 2 0 0 8) false (gtST (xorAdd 8) (id) (classCode 8 8)) (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem checkR_03 : (allVec 3 fun v => phaseBody (n := 8) (coreN 0 0 2 2 0 0 8) false (gtST (xorAdd 8) (id) (classCode 8 8)) (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem checkR_04 : (allVec 3 fun v => phaseBody (n := 8) (coreN 0 0 2 2 0 0 8) false (gtST (xorAdd 8) (id) (classCode 8 8)) (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem checkR_05 : (allVec 3 fun v => phaseBody (n := 8) (coreN 0 0 2 2 0 0 8) false (gtST (xorAdd 8) (id) (classCode 8 8)) (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem checkR_06 : (allVec 3 fun v => phaseBody (n := 8) (coreN 0 0 2 2 0 0 8) false (gtST (xorAdd 8) (id) (classCode 8 8)) (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem checkR_07 : (allVec 3 fun v => phaseBody (n := 8) (coreN 0 0 2 2 0 0 8) false (gtST (xorAdd 8) (id) (classCode 8 8)) (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem checkR_08 : (allVec 3 fun v => phaseBody (n := 8) (coreN 0 0 2 2 0 0 8) false (gtST (xorAdd 8) (id) (classCode 8 8)) (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem checkR_09 : (allVec 3 fun v => phaseBody (n := 8) (coreN 0 0 2 2 0 0 8) false (gtST (xorAdd 8) (id) (classCode 8 8)) (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem checkR_10 : (allVec 3 fun v => phaseBody (n := 8) (coreN 0 0 2 2 0 0 8) false (gtST (xorAdd 8) (id) (classCode 8 8)) (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem checkR_11 : (allVec 3 fun v => phaseBody (n := 8) (coreN 0 0 2 2 0 0 8) false (gtST (xorAdd 8) (id) (classCode 8 8)) (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem checkR_12 : (allVec 3 fun v => phaseBody (n := 8) (coreN 0 0 2 2 0 0 8) false (gtST (xorAdd 8) (id) (classCode 8 8)) (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (Fin.cons 0 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem checkR_13 : (allVec 3 fun v => phaseBody (n := 8) (coreN 0 0 2 2 0 0 8) false (gtST (xorAdd 8) (id) (classCode 8 8)) (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (Fin.cons 0 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem checkR_14 : (allVec 3 fun v => phaseBody (n := 8) (coreN 0 0 2 2 0 0 8) false (gtST (xorAdd 8) (id) (classCode 8 8)) (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (Fin.cons 1 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem checkR_15 : (allVec 3 fun v => phaseBody (n := 8) (coreN 0 0 2 2 0 0 8) false (gtST (xorAdd 8) (id) (classCode 8 8)) (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (Fin.cons 1 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem checkR_half : (allVec 7 fun v => phaseBody (n := 8) (coreN 0 0 2 2 0 0 8) false (gtST (xorAdd 8) (id) (classCode 8 8)) (Fin.cons 1 v)) = true := by
  decide +kernel

/-- The check over the core R, with the tests F₃ and F₁. -/
theorem checkR : phaseCheck (n := 8) (coreN 0 0 2 2 0 0 8) false (gtST (xorAdd 8) (id) (classCode 8 8)) = true :=
  allVec_cons (allVec_cons (allVec_cons (allVec_cons (allVec_cons checkR_00 checkR_01) (allVec_cons checkR_02 checkR_03)) (allVec_cons (allVec_cons checkR_04 checkR_05) (allVec_cons checkR_06 checkR_07))) (allVec_cons (allVec_cons (allVec_cons checkR_08 checkR_09) (allVec_cons checkR_10 checkR_11)) (allVec_cons (allVec_cons checkR_12 checkR_13) (allVec_cons checkR_14 checkR_15)))) checkR_half

theorem checkZ_00 : (allVec 3 fun v => phaseBody (n := 8) (coreN 1 0 2 2 0 0 8) false (propZ) (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem checkZ_01 : (allVec 3 fun v => phaseBody (n := 8) (coreN 1 0 2 2 0 0 8) false (propZ) (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem checkZ_02 : (allVec 3 fun v => phaseBody (n := 8) (coreN 1 0 2 2 0 0 8) false (propZ) (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem checkZ_03 : (allVec 3 fun v => phaseBody (n := 8) (coreN 1 0 2 2 0 0 8) false (propZ) (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem checkZ_04 : (allVec 3 fun v => phaseBody (n := 8) (coreN 1 0 2 2 0 0 8) false (propZ) (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem checkZ_05 : (allVec 3 fun v => phaseBody (n := 8) (coreN 1 0 2 2 0 0 8) false (propZ) (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem checkZ_06 : (allVec 3 fun v => phaseBody (n := 8) (coreN 1 0 2 2 0 0 8) false (propZ) (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem checkZ_07 : (allVec 3 fun v => phaseBody (n := 8) (coreN 1 0 2 2 0 0 8) false (propZ) (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem checkZ_08 : (allVec 3 fun v => phaseBody (n := 8) (coreN 1 0 2 2 0 0 8) false (propZ) (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem checkZ_09 : (allVec 3 fun v => phaseBody (n := 8) (coreN 1 0 2 2 0 0 8) false (propZ) (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem checkZ_10 : (allVec 3 fun v => phaseBody (n := 8) (coreN 1 0 2 2 0 0 8) false (propZ) (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem checkZ_11 : (allVec 3 fun v => phaseBody (n := 8) (coreN 1 0 2 2 0 0 8) false (propZ) (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem checkZ_12 : (allVec 3 fun v => phaseBody (n := 8) (coreN 1 0 2 2 0 0 8) false (propZ) (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (Fin.cons 0 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem checkZ_13 : (allVec 3 fun v => phaseBody (n := 8) (coreN 1 0 2 2 0 0 8) false (propZ) (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (Fin.cons 0 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem checkZ_14 : (allVec 3 fun v => phaseBody (n := 8) (coreN 1 0 2 2 0 0 8) false (propZ) (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (Fin.cons 1 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem checkZ_15 : (allVec 3 fun v => phaseBody (n := 8) (coreN 1 0 2 2 0 0 8) false (propZ) (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (Fin.cons 1 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem checkZ_half : (allVec 7 fun v => phaseBody (n := 8) (coreN 1 0 2 2 0 0 8) false (propZ) (Fin.cons 1 v)) = true := by
  decide +kernel

/-- The check over the core Z, with the tests F₃ and F₁. -/
theorem checkZ : phaseCheck (n := 8) (coreN 1 0 2 2 0 0 8) false (propZ) = true :=
  allVec_cons (allVec_cons (allVec_cons (allVec_cons (allVec_cons checkZ_00 checkZ_01) (allVec_cons checkZ_02 checkZ_03)) (allVec_cons (allVec_cons checkZ_04 checkZ_05) (allVec_cons checkZ_06 checkZ_07))) (allVec_cons (allVec_cons (allVec_cons checkZ_08 checkZ_09) (allVec_cons checkZ_10 checkZ_11)) (allVec_cons (allVec_cons checkZ_12 checkZ_13) (allVec_cons checkZ_14 checkZ_15)))) checkZ_half


section Lemma

variable {C : Type} [Fintype C]

/-- The core `R`. -/
theorem phasesR {M : Matrix C C ℂ} {o : C} (hM : IsQuaternaryTwinnedHadamard M) (h00 : M o o = 1)
    (σ : Fin 8 ≃ C) (hσ : σ 0 = o) (hK : IsLabelledCore M o σ (canonicalCore [0, 0, 2, 2, 0, 0] 8 8))
    (h1 : HasTorsionRatios (pendantValue M)) (h3 : HasTorsionRatios (pathValue M)) :
    IsOfGroupType M :=
  isOfGroupType_of_check (Kn := coreN 0 0 2 2 0 0 8) hM h00 hσ
    (by funext x y; revert x y; decide +kernel) hK checkR
    (gtST_sound eV8 (by decide +kernel) (by decide +kernel) (classCode 8 8) (by decide +kernel) formR
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (c := ⟨1, 0⟩)
      (by decide) (by decide +kernel)) h3 h1 (fun h => absurd h (by decide))

/-- The core `Z`. -/
theorem phasesZ {M : Matrix C C ℂ} {o : C} (hM : IsQuaternaryTwinnedHadamard M) (h00 : M o o = 1)
    (σ : Fin 8 ≃ C) (hσ : σ 0 = o) (hK : IsLabelledCore M o σ (canonicalCore [1, 0, 2, 2, 0, 0] 8 8))
    (h1 : HasTorsionRatios (pendantValue M)) (h3 : HasTorsionRatios (pathValue M)) :
    IsOfGroupType M ∨ ∃ α β γ l c : ZMod 2, ∃ σ₀ : ZMod 2 → ZMod 2 → ZMod 2, σ₀ 0 0 = 0 ∧
      (FormZa (fun x => M (σ x) o) α β c σ₀ ∨ FormZb (fun x => M (σ x) o) α β γ l c σ₀ ∨
        FormZc (fun x => M (σ x) o) α β l c σ₀) := by
  have hKn : coreKx [1, 0, 2, 2, 0, 0] 8 8 = castK (coreN 1 0 2 2 0 0 8) := by
    funext x y; revert x y; decide +kernel
  obtain ⟨s, t, hθ, hsub, hP⟩ := labelled_check (Kx := coreKx [1, 0, 2, 2, 0, 0] 8 8) hM h00 hσ hKn
    hK checkZ h3 h1 (fun h => absurd h (by decide))
  simp only [propZ, Bool.or_eq_true] at hP
  rcases hP with hg | hz
  · left
    have := (equivalentHere_submatrix M σ).isOfGroupType
    rw [hsub] at this
    exact this (gtST_sound eZ4Z2 (by decide +kernel) (by decide +kernel) (zCode) (by decide +kernel)
      formZ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (c := ⟨1, 0⟩) (by decide) (by decide +kernel) s t hg)
  · exact Or.inr (formZ_of_test hθ hz)

/-- **The cores `R` and `Z`** (Lemma 50.30). Let `M` be a matrix of the lemma (`M(o, o) = 1`) with
the core `R` or `Z`, its colours labelled by `σ` as in Theorem 50.23, with the phases
`θ x = M(σ x, o) = i ^ ω(x) (-1) ^ σ(x)`, whose values of `F₁` and `F₃` are torsion. For `R`, `M` is
of group type. For `Z`, either `M` is of group type, or there are bits `α, β, γ, l, c` and a
function `σ₀` of `x₀, x₁` with `σ₀(0) = 0` such that `ω` and `σ` are of the form (Za), (Zb) or
(Zc). -/
theorem phases_RZ {M : Matrix C C ℂ} {o : C} (hM : IsQuaternaryTwinnedHadamard M) (h00 : M o o = 1)
    {b : List (ZMod 4)} (hb : b = [0, 0, 2, 2, 0, 0] ∨ b = [1, 0, 2, 2, 0, 0])
    (σ : Fin 8 ≃ C) (hσ : σ 0 = o) (hK : IsLabelledCore M o σ (canonicalCore b 8 8))
    (h1 : HasTorsionRatios (pendantValue M)) (h3 : HasTorsionRatios (pathValue M)) :
    (b = [0, 0, 2, 2, 0, 0] → IsOfGroupType M) ∧
    (b = [1, 0, 2, 2, 0, 0] → IsOfGroupType M ∨ ∃ α β γ l c : ZMod 2,
      ∃ σ₀ : ZMod 2 → ZMod 2 → ZMod 2, σ₀ 0 0 = 0 ∧
        (FormZa (fun x => M (σ x) o) α β c σ₀ ∨ FormZb (fun x => M (σ x) o) α β γ l c σ₀ ∨
          FormZc (fun x => M (σ x) o) α β l c σ₀)) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · subst h; exact phasesR hM h00 σ hσ hK h1 h3
  · subst h; exact phasesZ hM h00 σ hσ hK h1 h3

end Lemma

end SymPlGH.Paper.OrderEightSteps
