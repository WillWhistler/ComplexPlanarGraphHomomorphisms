module

public import SymPlGH.Paper.Section15PiecesT3_1572

/-!
# Lemma 15.76 ((T3) insertion): a vector of `T ⊗ 𝒩` passed by a word, in coordinates

For the passage `ρ` of a word `Z` through a string `Y` and the passage `c` of `𝒩` through `Z`, the word passes a vector
`F` of `Y ⊗ 𝒩` unchanged when `(ρ ⊗ 1)(e_h ⊗ F) = (1 ⊗ c)(F ⊗ e_h)` for every coordinate `h` of `Z` (`ArcVecPass`).

* `arcVecPass_coeff`: the same, through the inverse passage `c^*` (the coefficient form of (15.arcpass));
* `arcVecPass_nil`, `arcVecPass_cons`: the empty word, and a word passing letter after letter;
* `arcVecPass_of_arc`: a bundle passes `F = C a 1`, the passage `C` of `𝒩` through `Y` after a map `a` from `𝒩` into
  `𝒩 ⊗ Y` that the bundle passes, given the naturality of the passage of `𝒩` for `ρ` and the unit law.

Paper: Lemma 15.76, (15.arcpass) and the proof.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH.Evaluation.Odd.Record SymPlGH.CopyPartition
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

theorem arcVec_sum_rot3 {α β γ M : Type} [Fintype α] [Fintype β] [Fintype γ] [AddCommMonoid M]
    (f : α → β → γ → M) : ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ a, ∑ b, f a b c :=
  (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm

section WordArc

variable {k : ℕ} {Y L L' : Type} [Fintype Y] [DecidableEq Y] [Fintype L] [DecidableEq L] [Fintype L']
  [DecidableEq L']

/-- **A word passes a vector `F` of `Y ⊗ 𝒩` unchanged** (Lemma 15.76, (15.arcpass)): for the passage `ρ` of the word
through `Y` and the passage `c` of `𝒩` through the word, `(ρ ⊗ 1)(e_h ⊗ F) = (1 ⊗ c)(F ⊗ e_h)`. -/
def ArcVecPass (ρ : Matrix (Y × L) (L × Y) ℂ) (c : Matrix (L × Fin k) (Fin k × L) ℂ) (F : Y → Fin k → ℂ) : Prop :=
  ∀ h y h'' s, ∑ y', ρ (y, h'') (h, y') * F y' s = ∑ i, c (h'', s) (i, h) * F y i

/-- **The coefficient form**: through the inverse passage `c^*`, `(1 ⊗ c^*)(ρ ⊗ 1)(e_h ⊗ F) = F ⊗ e_h`. -/
theorem arcVecPass_coeff {ρ : Matrix (Y × L) (L × Y) ℂ} {c : Matrix (L × Fin k) (Fin k × L) ℂ} {F : Y → Fin k → ℂ}
    (hc : cᴴ * c = 1) (hP : ArcVecPass ρ c F) (h j : L) (i : Fin k) (y : Y) :
    ∑ h'', ∑ s, cᴴ (i, j) (h'', s) * ∑ y', ρ (y, h'') (h, y') * F y' s = if h = j then F y i else 0 := by
  have e : ∀ i', ∑ h'', ∑ s, cᴴ (i, j) (h'', s) * c (h'', s) (i', h) = if (i, j) = (i', h) then 1 else 0 := by
    intro i'
    have := congrFun (congrFun hc (i, j)) (i', h)
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply] at this
    exact this
  calc _ = ∑ h'', ∑ s, ∑ i', cᴴ (i, j) (h'', s) * c (h'', s) (i', h) * F y i' := by
        refine Finset.sum_congr rfl fun h'' _ => Finset.sum_congr rfl fun s _ => ?_
        rw [hP h y h'' s, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm
    _ = ∑ i', (∑ h'', ∑ s, cᴴ (i, j) (h'', s) * c (h'', s) (i', h)) * F y i' := by
        rw [arcVec_sum_rot3]
        simp only [Finset.sum_mul]
    _ = _ := by
        simp only [e, Prod.mk.injEq, ite_mul, one_mul, zero_mul]
        by_cases hj : h = j
        · subst hj; simp
        · simp [hj, Ne.symm hj]

/-- **The empty word passes every vector.** -/
theorem arcVecPass_nil {F : Y → Fin k → ℂ} (ρ : Matrix (Y × Unit) (Unit × Y) ℂ)
    (c : Matrix (Unit × Fin k) (Fin k × Unit) ℂ)
    (hρ : ∀ y y', ρ (y, ()) ((), y') = if y = y' then 1 else 0)
    (hc : ∀ s i, c ((), s) (i, ()) = if s = i then 1 else 0) : ArcVecPass ρ c F := by
  rintro ⟨⟩ y ⟨⟩ s
  simp [hρ, hc]

/-- **A word passing letter after letter**: if the first letter and the rest of the word pass `F`, so does the word,
its passage through `Y` and the passage of `𝒩` through it taken letter by letter. -/
theorem arcVecPass_cons {ρZ : Matrix (Y × L) (L × Y) ℂ} {cZ : Matrix (L × Fin k) (Fin k × L) ℂ}
    {ρU : Matrix (Y × L') (L' × Y) ℂ} {cU : Matrix (L' × Fin k) (Fin k × L') ℂ} {F : Y → Fin k → ℂ}
    (ρ : Matrix (Y × (L × L')) ((L × L') × Y) ℂ) (c : Matrix ((L × L') × Fin k) (Fin k × (L × L')) ℂ)
    (hρ : ∀ y l'' w'' h w y', ρ (y, (l'', w'')) ((h, w), y') = ∑ y₂, ρZ (y, l'') (h, y₂) * ρU (y₂, w'') (w, y'))
    (hc : ∀ l'' w'' s i h w, c ((l'', w''), s) (i, (h, w)) = ∑ v, cZ (l'', v) (i, h) * cU (w'', s) (v, w))
    (hZ : ArcVecPass ρZ cZ F) (hU : ArcVecPass ρU cU F) : ArcVecPass ρ c F := by
  unfold ArcVecPass at *
  rintro ⟨h, w⟩ y ⟨l'', w''⟩ s
  simp only [hρ, hc]
  calc ∑ y', (∑ y₂, ρZ (y, l'') (h, y₂) * ρU (y₂, w'') (w, y')) * F y' s
      = ∑ y₂, ρZ (y, l'') (h, y₂) * ∑ y', ρU (y₂, w'') (w, y') * F y' s := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
    _ = ∑ y₂, ρZ (y, l'') (h, y₂) * ∑ v, cU (w'', s) (v, w) * F y₂ v := by simp only [hU]
    _ = ∑ v, cU (w'', s) (v, w) * ∑ y₂, ρZ (y, l'') (h, y₂) * F y₂ v := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ v, cU (w'', s) (v, w) * ∑ i, cZ (l'', v) (i, h) * F y i := by simp only [hZ]
    _ = _ := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **A bundle passes the vector `C a 1`** (Lemma 15.76, (15.arcpass) at one bundle): for a map `a` from `𝒩` into
`𝒩 ⊗ Y` that the bundle passes (`R_{Z,Y}(1_Z ⊗_𝒩 a) = (a ⊗ 1_Z) R_{Z,∅}`), the naturality of the passage of `𝒩`
for the passage `ρ` of the bundle through `Y` (`c_{Y Z}(1 ⊗ ρ) = (ρ ⊗ 1) c_{Z Y}`), the unit law of the passage
`c_Z` and `c_Z c_Z^* = 1`. -/
theorem arcVecPass_of_arc {ρ : Matrix (Y × L) (L × Y) ℂ} {cZ : Matrix (L × Fin k) (Fin k × L) ℂ}
    {cY : Matrix (Y × Fin k) (Fin k × Y) ℂ} {a : Matrix (Fin k × Y) (Fin k × Unit) ℂ} {e : Fin k → ℂ}
    (hunit : ∀ l v h, ∑ u, e u * cZ (l, v) (u, h) = if l = h then e v else 0)
    (hZZ : cZ * cZᴴ = 1)
    (hhom : successiveCarrierPassage cY cZ * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ ρ) =
      (ρ ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * successiveCarrierPassage cZ cY)
    (harc : liftStrandPass (k := k) ρ * passOver cZ a =
      (a ⊗ₖ (1 : Matrix L L ℂ)) * liftStrandPass (k := k) (coordinateCodeExchange (D := L) (X := Unit))) :
    ArcVecPass ρ cZ (fun y s => ∑ u, e u * (cY * a) (y, s) (u, ())) := by
  set X := passOver cZ a with hX
  set F : Y → Fin k → ℂ := fun y s => ∑ u, e u * (cY * a) (y, s) (u, ()) with hF
  have hFe : ∀ y s, F y s = ∑ u, e u * ∑ v, ∑ y₁, cY (y, s) (v, y₁) * a (v, y₁) (u, ()) := by
    intro y s
    simp only [hF, Matrix.mul_apply, Fintype.sum_prod_type]
  -- `(c_Z ⊗ 1) X = (1 ⊗ a)(c_Z ⊗ 1)`
  have hM : (cZ ⊗ₖ (1 : Matrix Y Y ℂ)) * X =
      ((1 : Matrix L L ℂ) ⊗ₖ a).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) *
        (cZ ⊗ₖ (1 : Matrix Unit Unit ℂ)) := by
    rw [hX]
    unfold passOver
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hZZ, Matrix.mul_one,
      Matrix.one_kronecker_one, Matrix.one_mul]
  have P1 : ∀ l v y₁ n h, ∑ m, ∑ l₁, cZ (l, v) (m, l₁) * X ((m, l₁), y₁) ((n, h), ()) =
      ∑ b', a (v, y₁) (b', ()) * cZ (l, b') (n, h) := by
    intro l v y₁ n h
    have := congrFun (congrFun hM ((l, v), y₁)) ((n, h), ())
    simpa [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Matrix.submatrix_apply, Equiv.prodAssoc_apply] using this
  have hA : ∀ m y₂ l₂ n h, ∑ l₁, ∑ y₁, ρ (y₂, l₂) (l₁, y₁) * X ((m, l₁), y₁) ((n, h), ()) =
      if l₂ = h then a (m, y₂) (n, ()) else 0 := by
    intro m y₂ l₂ n h
    have := congrFun (congrFun harc ((m, y₂), l₂)) ((n, h), ())
    simpa [Matrix.mul_apply, Fintype.sum_prod_type, liftStrandPass, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Matrix.submatrix_apply, Equiv.prodAssoc_apply, coordinateCodeExchange, hX] using this
  set T : Matrix (Fin k × (L × Y)) L ℂ := Matrix.of fun p h => ∑ n, e n * X ((p.1, p.2.1), p.2.2) ((n, h), ()) with hT
  set G1 : Matrix ((L × Y) × Fin k) L ℂ := Matrix.of fun p h => if p.1.1 = h then F p.1.2 p.2 else 0 with hG1
  set N : Matrix (Fin k × (Y × L)) L ℂ :=
    Matrix.of fun p h => if p.2.2 = h then ∑ n, e n * a (p.1, p.2.1) (n, ()) else 0 with hN
  -- the column `T` against the passage of `𝒩` through the bundle
  have iA : ∀ l v y₁ h, ∑ m, ∑ l₁, cZ (l, v) (m, l₁) * T (m, (l₁, y₁)) h =
      if l = h then ∑ b', e b' * a (v, y₁) (b', ()) else 0 := by
    intro l v y₁ h
    calc ∑ m, ∑ l₁, cZ (l, v) (m, l₁) * T (m, (l₁, y₁)) h
        = ∑ n, e n * ∑ m, ∑ l₁, cZ (l, v) (m, l₁) * X ((m, l₁), y₁) ((n, h), ()) := by
          simp only [hT, Matrix.of_apply, Finset.mul_sum]
          rw [arcVec_sum_rot3]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
            ring
      _ = ∑ b', a (v, y₁) (b', ()) * ∑ n, e n * cZ (l, b') (n, h) := by
          simp only [P1, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by
          simp only [hunit]
          split_ifs
          · exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
          · simp
  have stepI : successiveCarrierPassage cZ cY * T = G1 := by
    ext ⟨⟨l, y'⟩, s⟩ h
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type, successiveCarrierPassage_apply]
    calc ∑ m, ∑ l₁, ∑ y₁, (∑ v, cZ (l, v) (m, l₁) * cY (y', s) (v, y₁)) * T (m, (l₁, y₁)) h
        = ∑ v, ∑ y₁, cY (y', s) (v, y₁) * ∑ m, ∑ l₁, cZ (l, v) (m, l₁) * T (m, (l₁, y₁)) h := by
          simp only [Finset.sum_mul, Finset.mul_sum]
          refine (Finset.sum_congr rfl fun m _ => arcVec_sum_rot3 _).trans ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [arcVec_sum_rot3]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
            ring
      _ = G1 ((l, y'), s) h := by
          simp only [iA, hG1, Matrix.of_apply]
          split_ifs
          · rw [hFe]
            simp only [Finset.mul_sum]
            conv_lhs => rw [arcVec_sum_rot3]
            exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
              ring
          · simp
  have stepII : ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ ρ) * T = N := by
    ext ⟨m, ⟨y₂, l₂⟩⟩ h
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    calc ∑ l₁, ∑ y₁, ρ (y₂, l₂) (l₁, y₁) * T (m, (l₁, y₁)) h
        = ∑ n, e n * ∑ l₁, ∑ y₁, ρ (y₂, l₂) (l₁, y₁) * X ((m, l₁), y₁) ((n, h), ()) := by
          simp only [hT, Matrix.of_apply, Finset.mul_sum]
          rw [arcVec_sum_rot3]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
            ring
      _ = N (m, (y₂, l₂)) h := by
          simp only [hA, hN, Matrix.of_apply]
          split_ifs <;> simp
  have key : (ρ ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * G1 = successiveCarrierPassage cY cZ * N := by
    rw [← stepI, ← Matrix.mul_assoc, ← hhom, Matrix.mul_assoc, stepII]
  intro h y h'' s
  have e1 := congrFun (congrFun key ((y, h''), s)) h
  have lhs : ((ρ ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * G1) ((y, h''), s) h = ∑ y', ρ (y, h'') (h, y') * F y' s := by
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, hG1]
  have rhs : (successiveCarrierPassage cY cZ * N) ((y, h''), s) h =
      ∑ m, ∑ y₂, (∑ v, cY (y, v) (m, y₂) * cZ (h'', s) (v, h)) * ∑ n, e n * a (m, y₂) (n, ()) := by
    simp [Matrix.mul_apply, Fintype.sum_prod_type, successiveCarrierPassage_apply, hN]
  rw [lhs, rhs] at e1
  change ∑ y', ρ (y, h'') (h, y') * F y' s = ∑ i, cZ (h'', s) (i, h) * F y i
  rw [e1]
  calc ∑ m, ∑ y₂, (∑ v, cY (y, v) (m, y₂) * cZ (h'', s) (v, h)) * ∑ n, e n * a (m, y₂) (n, ())
      = ∑ v, cZ (h'', s) (v, h) * ∑ m, ∑ y₂, cY (y, v) (m, y₂) * ∑ n, e n * a (m, y₂) (n, ()) := by
        simp only [Finset.sum_mul]
        simp only [Finset.mul_sum]
        conv_lhs => rw [arcVec_sum_rot3]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [hFe]
        congr 1
        simp only [Finset.mul_sum]
        conv_lhs => rw [arcVec_sum_rot3]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
          ring

end WordArc

end SymPlGH.Paper.Section15Steps
