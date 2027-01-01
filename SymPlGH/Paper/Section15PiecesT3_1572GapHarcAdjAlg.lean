module

public import SymPlGH.Paper.Section15PiecesT3_1572GapHarcAlg
public import SymPlGH.Paper.Section15PiecesT3_1572GapArc

/-!
# Lemma 15.76 ((T3) insertion): a word passes the adjoint of an arc, in coordinates

For a map `b` from `𝒩 ⊗ Y` to `𝒩` (the adjoint `arc^*` of an arc), the passage `ρ` of a word `Z` through `Y` and the
passage `c` of `𝒩` through `Z`, the word passes the coefficients `F y s` of `b (1 ⊗ e_y)` when
`c (∑ ρ ⊗ F) = e_h ⊗ F` (`ArcDualPass`).

* `arcDualPass_coeff`: the same through the inverse passage `c^*` (the coefficient form);
* `arcDualPass_nil`, `arcDualPass_cons`: the empty word, and a word passing letter after letter;
* `arcDualPass_of_arc`: a bundle whose lift passes `b` passes its coefficients;
* `afterWord_arcAdj`: the operators `X` of the coordinates of a word, exchanging with the left multiplications through
  `Q`, are carried by `b ⊗ 1` to the operators placed after `Y`, given the coefficient form.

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

theorem arcVec_sum_swap22' {α β γ δ M : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [AddCommMonoid M]
    (f : α → β → γ → δ → M) : ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d :=
  (arcVec_sum_rot3 _).trans (Finset.sum_congr rfl fun _ _ => arcVec_sum_rot3 _)

section WordArcDual

variable {k : ℕ} {Y L L' : Type} [Fintype Y] [DecidableEq Y] [Fintype L] [DecidableEq L] [Fintype L']
  [DecidableEq L']

/-- **A word passes the coefficients `F` of a map from `𝒩 ⊗ Y` into `𝒩`** (Lemma 15.76, (15.arcpass) for `arc^*`):
`c (∑_{y₁, h″} ρ_{(y₁ h″),(h y)} F_{y₁} ⊗ e_{h″}) = e_h ⊗ F_y`. -/
def ArcDualPass (ρ : Matrix (Y × L) (L × Y) ℂ) (c : Matrix (L × Fin k) (Fin k × L) ℂ) (F : Y → Fin k → ℂ) : Prop :=
  ∀ h y l i, ∑ h'', ∑ s, c (l, i) (s, h'') * ∑ y₁, ρ (y₁, h'') (h, y) * F y₁ s = if l = h then F y i else 0

/-- **The coefficient form**: `∑_s (c^*)_{(i,j),(h,s)} F_{y′ s} = ∑_y F_{y i} ρ_{(y,j),(h,y′)}`. -/
theorem arcDualPass_coeff {ρ : Matrix (Y × L) (L × Y) ℂ} {c : Matrix (L × Fin k) (Fin k × L) ℂ}
    {F : Y → Fin k → ℂ} (hc : cᴴ * c = 1) (hP : ArcDualPass ρ c F) (h j : L) (i : Fin k) (y' : Y) :
    ∑ s, cᴴ (i, j) (h, s) * F y' s = ∑ y, F y i * ρ (y, j) (h, y') := by
  have e : ∀ s' h'', ∑ l, ∑ s, cᴴ (i, j) (l, s) * c (l, s) (s', h'') = if (i, j) = (s', h'') then 1 else 0 := by
    intro s' h''
    have := congrFun (congrFun hc (i, j)) (s', h'')
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply] at this
    exact this
  calc ∑ s, cᴴ (i, j) (h, s) * F y' s
      = ∑ l, ∑ s, cᴴ (i, j) (l, s) * (if l = h then F y' s else 0) := by
        rw [Finset.sum_eq_single h]
        · simp
        · intro b _ hb; simp [hb]
        · simp
    _ = ∑ l, ∑ s, cᴴ (i, j) (l, s) *
          ∑ h'', ∑ s', c (l, s) (s', h'') * ∑ y₁, ρ (y₁, h'') (h, y') * F y₁ s' := by
        refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun s _ => ?_
        rw [hP h y' l s]
    _ = ∑ h'', ∑ s', (∑ l, ∑ s, cᴴ (i, j) (l, s) * c (l, s) (s', h'')) *
          ∑ y₁, ρ (y₁, h'') (h, y') * F y₁ s' := by
        have g : ∀ G : L → Fin k → ℂ, ∑ l, ∑ s, cᴴ (i, j) (l, s) * ∑ h'', ∑ s', c (l, s) (s', h'') * G h'' s' =
            ∑ h'', ∑ s', (∑ l, ∑ s, cᴴ (i, j) (l, s) * c (l, s) (s', h'')) * G h'' s' := by
          intro G
          simp only [Finset.mul_sum, Finset.sum_mul]
          rw [arcVec_sum_swap22']
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => by ring
        exact g (fun h'' s' => ∑ y₁, ρ (y₁, h'') (h, y') * F y₁ s')
    _ = _ := by
        simp only [e, Prod.mk.injEq, ite_mul, one_mul, zero_mul]
        rw [Finset.sum_eq_single j]
        · rw [Finset.sum_eq_single i]
          · simp only [and_self, ite_true]
            exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
          · intro b _ hb; simp [Ne.symm hb]
          · simp
        · intro b _ hb; refine Finset.sum_eq_zero fun s _ => ?_; simp [Ne.symm hb]
        · simp

/-- **The empty word passes every map.** -/
theorem arcDualPass_nil {F : Y → Fin k → ℂ} (ρ : Matrix (Y × Unit) (Unit × Y) ℂ)
    (c : Matrix (Unit × Fin k) (Fin k × Unit) ℂ)
    (hρ : ∀ y y', ρ (y, ()) ((), y') = if y = y' then 1 else 0)
    (hc : ∀ i s, c ((), i) (s, ()) = if i = s then 1 else 0) : ArcDualPass ρ c F := by
  rintro ⟨⟩ y ⟨⟩ i
  simp [hρ, hc]

/-- **A word passing letter after letter** passes the coefficients of a map from `𝒩 ⊗ Y` into `𝒩`. -/
theorem arcDualPass_cons {ρZ : Matrix (Y × L) (L × Y) ℂ} {cZ : Matrix (L × Fin k) (Fin k × L) ℂ}
    {ρU : Matrix (Y × L') (L' × Y) ℂ} {cU : Matrix (L' × Fin k) (Fin k × L') ℂ} {F : Y → Fin k → ℂ}
    (ρ : Matrix (Y × (L × L')) ((L × L') × Y) ℂ) (c : Matrix ((L × L') × Fin k) (Fin k × (L × L')) ℂ)
    (hρ : ∀ y l'' w'' h w y', ρ (y, (l'', w'')) ((h, w), y') = ∑ y₂, ρZ (y, l'') (h, y₂) * ρU (y₂, w'') (w, y'))
    (hc : ∀ l'' w'' s i h w, c ((l'', w''), s) (i, (h, w)) = ∑ v, cZ (l'', v) (i, h) * cU (w'', s) (v, w))
    (hZ : ArcDualPass ρZ cZ F) (hU : ArcDualPass ρU cU F) : ArcDualPass ρ c F := by
  unfold ArcDualPass at *
  rintro ⟨h, w₀⟩ y ⟨l, w⟩ i
  rw [Fintype.sum_prod_type]
  simp only [hρ, hc]
  calc ∑ l'', ∑ w'', ∑ s, (∑ v, cZ (l, v) (s, l'') * cU (w, i) (v, w'')) *
        ∑ y₁, (∑ y₂, ρZ (y₁, l'') (h, y₂) * ρU (y₂, w'') (w₀, y)) * F y₁ s
      = ∑ l'', ∑ w'', ∑ s, (∑ v, cZ (l, v) (s, l'') * cU (w, i) (v, w'')) *
        ∑ y₂, ρU (y₂, w'') (w₀, y) * ∑ y₁, ρZ (y₁, l'') (h, y₂) * F y₁ s := by
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
        congr 1
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ w'', ∑ v, cU (w, i) (v, w'') * ∑ y₂, ρU (y₂, w'') (w₀, y) *
          ∑ l'', ∑ s, cZ (l, v) (s, l'') * ∑ y₁, ρZ (y₁, l'') (h, y₂) * F y₁ s := by
        have g : ∀ Φ : L → Fin k → Y → ℂ, ∑ l'', ∑ w'', ∑ s, (∑ v, cZ (l, v) (s, l'') * cU (w, i) (v, w'')) *
              ∑ y₂, ρU (y₂, w'') (w₀, y) * Φ l'' s y₂ =
            ∑ w'', ∑ v, cU (w, i) (v, w'') * ∑ y₂, ρU (y₂, w'') (w₀, y) * ∑ l'', ∑ s, cZ (l, v) (s, l'') * Φ l'' s y₂ := by
          intro Φ
          simp only [Finset.sum_mul]
          simp only [Finset.mul_sum]
          conv_lhs => rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun _ _ => ?_
          conv_lhs => rw [arcVec_sum_swap22']
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => by ring
        exact g (fun l'' s y₂ => ∑ y₁, ρZ (y₁, l'') (h, y₂) * F y₁ s)
    _ = ∑ w'', ∑ v, cU (w, i) (v, w'') * ∑ y₂, ρU (y₂, w'') (w₀, y) * (if l = h then F y₂ v else 0) := by
        simp only [hZ]
    _ = if l = h then ∑ w'', ∑ v, cU (w, i) (v, w'') * ∑ y₂, ρU (y₂, w'') (w₀, y) * F y₂ v else 0 := by
        split_ifs <;> simp
    _ = _ := by
        rw [hU]
        by_cases hl : l = h
        · subst hl
          by_cases hw : w = w₀
          · subst hw; simp
          · simp [hw]
        · simp [hl]

/-- **A bundle whose lift passes a map `b` from `𝒩 ⊗ Y` into `𝒩` passes its coefficients `F y s = b(1 ⊗ e_y)_s`**
(Lemma 15.76, (15.arcpass) at one bundle, for `arc^*`): from `R_{Z,∅}(1_Z ⊗_𝒩 b) = (b ⊗ 1_Z) R_{Z,Y}`, the unit law of
the passage `c_Z` and `c_Z c_Z^* = 1`. -/
theorem arcDualPass_of_arc {ρ : Matrix (Y × L) (L × Y) ℂ} {cZ : Matrix (L × Fin k) (Fin k × L) ℂ}
    {b : Matrix (Fin k × Unit) (Fin k × Y) ℂ} {e : Fin k → ℂ}
    (hunit : ∀ l v h, ∑ u, e u * cZ (l, v) (u, h) = if l = h then e v else 0)
    (hZZ : cZ * cZᴴ = 1)
    (harc : liftStrandPass (k := k) (coordinateCodeExchange (D := L) (X := Unit)) * passOver cZ b =
      (b ⊗ₖ (1 : Matrix L L ℂ)) * liftStrandPass (k := k) ρ) :
    ArcDualPass ρ cZ (fun y s => ∑ n, e n * b (s, ()) (n, y)) := by
  set X := passOver cZ b with hX
  have hA : ∀ m l n l' y, X ((m, l), ()) ((n, l'), y) = ∑ y₁, b (m, ()) (n, y₁) * ρ (y₁, l) (l', y) := by
    intro m l n l' y
    have := congrFun (congrFun harc ((m, ()), l)) ((n, l'), y)
    simpa [Matrix.mul_apply, Fintype.sum_prod_type, liftStrandPass, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Matrix.submatrix_apply, Equiv.prodAssoc_apply, coordinateCodeExchange, hX] using this
  have hM : (cZ ⊗ₖ (1 : Matrix Unit Unit ℂ)) * X =
      ((1 : Matrix L L ℂ) ⊗ₖ b).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) *
        (cZ ⊗ₖ (1 : Matrix Y Y ℂ)) := by
    rw [hX]
    unfold passOver
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hZZ, Matrix.mul_one,
      Matrix.one_kronecker_one, Matrix.one_mul]
  have P1 : ∀ l i n h y, ∑ m, ∑ l', cZ (l, i) (m, l') * X ((m, l'), ()) ((n, h), y) =
      ∑ b', b (i, ()) (b', y) * cZ (l, b') (n, h) := by
    intro l i n h y
    have := congrFun (congrFun hM ((l, i), ())) ((n, h), y)
    simpa [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Matrix.submatrix_apply, Equiv.prodAssoc_apply] using this
  intro h y l i
  calc ∑ h'', ∑ s, cZ (l, i) (s, h'') * ∑ y₁, ρ (y₁, h'') (h, y) * ∑ n, e n * b (s, ()) (n, y₁)
      = ∑ s, ∑ h'', cZ (l, i) (s, h'') * ∑ n, e n * X ((s, h''), ()) ((n, h), y) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun h'' _ => ?_
        congr 1
        simp only [hA, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ n, e n * ∑ s, ∑ h'', cZ (l, i) (s, h'') * X ((s, h''), ()) ((n, h), y) := by
        simp only [Finset.mul_sum]
        rw [arcVec_sum_rot3]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
          ring
    _ = ∑ b', b (i, ()) (b', y) * ∑ n, e n * cZ (l, b') (n, h) := by
        simp only [P1, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
        simp only [hunit]
        split_ifs
        · exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
        · simp

end WordArcDual

section ArcAdj

variable {k : ℕ} (A : RegAlgebra (Fin k) ℂ) {Y T W : Type} [Fintype Y] [DecidableEq Y] [Fintype T] [DecidableEq T]
  [Fintype W] [DecidableEq W]

/-- The map `b ⊗ 1` from `(𝒩 ⊗ Y) ⊗ T` to `𝒩 ⊗ T`, for a map `b` from `𝒩 ⊗ Y` into `𝒩`. -/
def arcKronAdj (b : Matrix (Fin k × Unit) (Fin k × Y) ℂ) : Matrix (Fin k × T) ((Fin k × Y) × T) ℂ :=
  Matrix.of fun p r => b (p.1, ()) r.1 * if p.2 = r.2 then 1 else 0

omit [DecidableEq Y] [Fintype T] in
theorem arcKron_conjTranspose (a : Matrix (Fin k × Y) (Fin k × Unit) ℂ) :
    (arcKron (T := T) a)ᴴ = arcKronAdj aᴴ := by
  ext ⟨m, t⟩ ⟨⟨n, y⟩, t'⟩
  simp only [arcKron, arcKronAdj, Matrix.conjTranspose_apply, Matrix.of_apply, star_mul', star_ite, star_one,
    star_zero]
  by_cases ht : t = t' <;> simp [ht, eq_comm]

include A in
/-- **Operators of the coordinates of a word are carried by the adjoint of an arc to the operators placed after the
string** (Lemma 15.76): if the operators `X` exchange with the left multiplications through `Q`, `b C^*` is of
left-multiplication type with coefficients `F`, and the word passes `F` in coordinates
(`∑_s Q_{(i,j),(h,s)} F_{y′ s} = ∑_y F_{y i} PW_{h j}(y, y′)`), then `X_h (b ⊗ 1) = (b ⊗ 1) X_h^{after}`. -/
theorem afterWord_arcAdj (C : Matrix (Y × Fin k) (Fin k × Y) ℂ) (hC : Cᴴ * C = 1) (PW : W → W → Matrix Y Y ℂ)
    (X : W → Matrix (Fin k × T) (Fin k × T) ℂ) (Qc : Matrix (Fin k × W) (W × Fin k) ℂ)
    (hX : ∀ h s, X h * (leftMulR A (Pi.single s 1) ⊗ₖ (1 : Matrix T T ℂ)) =
      ∑ i, ∑ j, Qc (i, j) (h, s) • ((leftMulR A (Pi.single i 1) ⊗ₖ (1 : Matrix T T ℂ)) * X j))
    (b : Matrix (Fin k × Unit) (Fin k × Y) ℂ) (F : Y → Fin k → ℂ)
    (hF : ∀ m y n, (b * Cᴴ) (m, ()) (y, n) = ∑ s, F y s * A.mul m (s, n))
    (hdual : ∀ h j i y', ∑ s, Qc (i, j) (h, s) * F y' s = ∑ y, F y i * PW h j y y')
    (h : W) :
    X h * arcKronAdj b = arcKronAdj b * afterWord C PW h X := by
  set Fcol : Fin k → Matrix Unit Y ℂ := fun s => Matrix.of fun _ y => F y s with hFcol
  set e2 : Fin k × T ≃ Unit × (Fin k × T) := (Equiv.punitProd (Fin k × T)).symm
  set e1 := Equiv.prodAssoc Y (Fin k) T
  set Lk : Fin k → Matrix (Fin k × T) (Fin k × T) ℂ := fun s => leftMulR A (Pi.single s 1) ⊗ₖ (1 : Matrix T T ℂ)
  have hLk : ∀ s m t n t', Lk s (m, t) (n, t') = A.mul m (s, n) * if t = t' then 1 else 0 := by
    intro s m t n t'
    simp only [Lk, Matrix.kroneckerMap_apply, leftMulR, Matrix.of_apply, Pi.single_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.one_apply]
  have hCa : arcKronAdj b * (Cᴴ ⊗ₖ (1 : Matrix T T ℂ)) = (∑ s, Fcol s ⊗ₖ Lk s).submatrix e2 e1 := by
    ext ⟨m, t⟩ ⟨⟨y, n⟩, t'⟩
    have e := hF m y n
    simp only [Matrix.mul_apply, Fintype.sum_prod_type] at e
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, arcKronAdj, Matrix.of_apply,
      Matrix.one_apply, Matrix.submatrix_apply, Matrix.sum_apply, e1, e2, Equiv.prodAssoc_apply,
      Equiv.punitProd_symm_apply, hFcol, hLk]
    simp only [mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    split_ifs with ht
    · exact e
    · simp
  have hPF : ∀ i j, ∑ s, Qc (i, j) (h, s) • Fcol s = Fcol i * PW h j := by
    intro i j
    ext u y'
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, hFcol, Matrix.of_apply]
    exact hdual h j i y'
  have key : ((1 : Matrix Unit Unit ℂ) ⊗ₖ X h) * (∑ s, Fcol s ⊗ₖ Lk s) =
      (∑ s, Fcol s ⊗ₖ Lk s) * (∑ w', PW h w' ⊗ₖ X w') := by
    simp only [Matrix.sum_mul, Matrix.mul_sum, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
    simp only [Lk, hX, gap_kron_finsum, Matrix.kronecker_smul]
    calc _ = ∑ i, ∑ j, (∑ s, Qc (i, j) (h, s) • Fcol s) ⊗ₖ
            ((leftMulR A (Pi.single i 1) ⊗ₖ (1 : Matrix T T ℂ)) * X j) := by
          simp only [gap_finsum_kron, Matrix.smul_kronecker]
          conv_rhs => rw [arcVec_sum_rot3]
      _ = _ := by
          simp only [hPF]
          exact Finset.sum_comm
  have hC1 : (Cᴴ ⊗ₖ (1 : Matrix T T ℂ)) * (C ⊗ₖ (1 : Matrix T T ℂ)) = 1 := by
    rw [← Matrix.mul_kronecker_mul, hC, Matrix.one_mul, Matrix.one_kronecker_one]
  have hXh : X h = ((1 : Matrix Unit Unit ℂ) ⊗ₖ X h).submatrix e2 e2 := by
    ext ⟨m, t⟩ ⟨n, t'⟩
    simp [e2, Matrix.kroneckerMap_apply]
  have hb : arcKronAdj b = arcKronAdj b * (Cᴴ ⊗ₖ (1 : Matrix T T ℂ)) * (C ⊗ₖ (1 : Matrix T T ℂ)) := by
    rw [Matrix.mul_assoc, hC1, Matrix.mul_one]
  unfold afterWord
  conv_lhs => rw [hb, ← Matrix.mul_assoc, hCa, hXh, Matrix.submatrix_mul_equiv, key]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hCa, Matrix.submatrix_mul_equiv]

end ArcAdj

end SymPlGH.Paper.Section15Steps
