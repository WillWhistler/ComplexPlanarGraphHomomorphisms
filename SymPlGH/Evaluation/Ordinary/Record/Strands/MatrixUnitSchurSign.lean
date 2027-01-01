module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.MatrixUnitSchur

/-!
# Signed toggles and the signed cup in the coordinates of a coherent matrix-unit gauge

Left and right multiplication by the two odd generators are commuting odd involutions $l,r$, and the even
involution $lr$ has eigenvalues $(-1)^\sigma$; on each eigenspace an even basis is chosen with its image under $l$ as
the odd basis, and in coordinates $(\sigma,c,u)$, $l$ toggles $c$ and $r$ toggles it with sign $(-1)^\sigma$; the
corner twists at a unit (Lemma 17.27).

In the coordinates of a coherent matrix-unit gauge with a multiplicity of two, let `l` be the plain toggle of the
multiplicity number (`gaugeToggle`). **A self-adjoint involution commuting with the units, the tags and `l` and
exchanging the two multiplicity numbers is the toggle with the sign `(-1)^σ` of a sector `σ` of each tag**
(`eq_gaugeSgnToggle`, the sector `toggleSgnOf`): its entries are real of modulus one, equal on the two copies since it
commutes with `l`, and equal along a tag since it commutes with the units. **A matrix supported on the partner
coordinates, one on the first copy, that carries `l` to the transposed signed toggle is the partner matching with the
sign `(-1)^(σ c)`**
(`eq_signedPartner`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon

open Matrix

variable {ι G' Blk : Type} [Fintype ι] [DecidableEq ι] [DecidableEq G'] [DecidableEq Blk] {B : ℕ}

/-- **The plain toggle of the multiplicity number** in gauge coordinates. -/
def gaugeToggle (fam : ι → G') (mult : ι → Fin 2) (row col : ι → Fin B) : Matrix ι ι ℂ := Matrix.of fun c' c =>
  if fam c' = fam c ∧ mult c' = mult c + 1 ∧ row c' = row c ∧ col c' = col c then 1 else 0

/-- **The toggle of the multiplicity number with the sign of the sector `sg` of the tag.** -/
def gaugeSgnToggle (fam : ι → G') (mult : ι → Fin 2) (row col : ι → Fin B) (sg : G' → Fin 2) : Matrix ι ι ℂ :=
  Matrix.of fun c' c =>
    if fam c' = fam c ∧ mult c' = mult c + 1 ∧ row c' = row c ∧ col c' = col c then (-1 : ℂ) ^ (sg (fam c)).val else 0

open Classical in
/-- **The sector of a tag for a signed toggle**: one when an entry at a coordinate of the tag is `-1`. -/
def toggleSgnOf (fam : ι → G') (A : Matrix ι ι ℂ) (g : G') : Fin 2 :=
  if ∃ c' c, fam c = g ∧ A c' c = -1 then 1 else 0

/-- In the complex numbers `-1` is not `1`. -/
theorem complex_neg_one_ne_one : (-1 : ℂ) ≠ 1 := fun h => by
  have h3 : (1 : ℂ) + 1 = 0 := calc
    (1 : ℂ) + 1 = -1 + 1 := by rw [h]
    _ = 0 := neg_add_cancel 1
  exact two_ne_zero (α := ℂ) (by rw [← one_add_one_eq_two]; exact h3)

omit [DecidableEq Blk] in
/-- **A plain toggle squaring to the identity has a toggled partner of every coordinate.** -/
theorem exists_toggle_of_sq {fam : ι → G'} {mult : ι → Fin 2} {row col : ι → Fin B}
    (hT2 : gaugeToggle fam mult row col * gaugeToggle fam mult row col = 1) (c : ι) :
    ∃ c', fam c' = fam c ∧ mult c' = mult c + 1 ∧ row c' = row c ∧ col c' = col c := by
  obtain ⟨d, hd⟩ := exists_ne_zero (gaugeToggle fam mult row col) hT2 c
  have h : fam c = fam d ∧ mult c = mult d + 1 ∧ row c = row d ∧ col c = col d := by
    by_contra hn
    exact hd (by simp only [gaugeToggle, of_apply, hn, ite_false])
  refine ⟨d, h.1.symm, ?_, h.2.2.1.symm, h.2.2.2.symm⟩
  rw [h.2.1]
  generalize mult d = x
  fin_cases x <;> rfl

/-- **Conjugation by unitaries carries a slide along a matrix to the slide of the conjugates.** -/
theorem gaugeConj_slide {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] (G₁ : Matrix α α ℂ)
    (G₂ : Matrix β β ℂ) (L : Matrix α α ℂ) (Rr : Matrix β β ℂ) (C : Matrix α β ℂ) (h₁ : G₁ᴴ * G₁ = 1)
    (h₂ : G₂ᴴ * G₂ = 1) (h : L * C = C * Rrᵀ) :
    G₁ * L * G₁ᴴ * (G₁ * C * G₂ᵀ) = G₁ * C * G₂ᵀ * (G₂ * Rr * G₂ᴴ)ᵀ := by
  rw [transpose_mul, transpose_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc G₁ᴴ G₁, h₁, Matrix.one_mul, ← Matrix.mul_assoc L C, h, ← Matrix.mul_assoc G₂ᵀ G₂ᴴᵀ,
    ← transpose_mul, h₂, transpose_one, Matrix.one_mul, Matrix.mul_assoc]

/-- Conjugation by a unitary is multiplicative. -/
theorem gaugeConj_mul {α : Type} [Fintype α] [DecidableEq α] (G X Y : Matrix α α ℂ) (h : Gᴴ * G = 1) :
    G * X * Gᴴ * (G * Y * Gᴴ) = G * (X * Y) * Gᴴ := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Gᴴ G, h, Matrix.one_mul]

section Sign

variable {fam : ι → G'} {mult : ι → Fin 2} {row col : ι → Fin B} {blkOf : G' → Blk × Blk}
  (hinj : ∀ c c', fam c = fam c' → mult c = mult c' → row c = row c' → col c = col c' → c = c')
  (hrows : ∀ c r, ∃ c', fam c' = fam c ∧ mult c' = mult c ∧ row c' = r ∧ col c' = col c)
  (hcols : ∀ c q, ∃ c', fam c' = fam c ∧ mult c' = mult c ∧ row c' = row c ∧ col c' = q)
  (A : Matrix ι ι ℂ)
  (hL : ∀ i r s, unitL fam mult row col blkOf i r s * A = A * unitL fam mult row col blkOf i r s)
  (hR : ∀ i r s, unitR fam mult row col blkOf i r s * A = A * unitR fam mult row col blkOf i r s)
  (hF : ∀ g, famProj fam g * A = A * famProj fam g)
  (hP : ∀ k : Fin 2, A * diagonal (fun c => if mult c = k then (1 : ℂ) else 0) =
    diagonal (fun c => if mult c = k + 1 then (1 : ℂ) else 0) * A)
  (hAadj : Aᴴ = A) (hA2 : A * A = 1)
  (hT : gaugeToggle fam mult row col * A = A * gaugeToggle fam mult row col)

private theorem fin2_add_one_add_one (a : Fin 2) : a + 1 + 1 = a := by
  fin_cases a <;> rfl

include hinj hrows hcols hL hR hF hP in
/-- A nonzero entry is at a toggled aligned pair. -/
theorem aligned_of_ne_zero {c' c : ι} (h : A c' c ≠ 0) :
    fam c' = fam c ∧ mult c' = mult c + 1 ∧ row c' = row c ∧ col c' = col c :=
  ⟨fam_eq_of_ne_zero A hF h, mult_toggle_of_ne_zero A hP h, row_eq_of_ne_zero hinj hrows A hL h,
    col_eq_of_ne_zero hinj hcols A hR h⟩

include hinj in
/-- The plain toggle has the entry one exactly at the toggled aligned pairs. -/
theorem gaugeToggle_apply_eq_one {c' c : ι} (h : fam c' = fam c ∧ mult c' = mult c + 1 ∧ row c' = row c ∧
    col c' = col c) : gaugeToggle fam mult row col c' c = 1 := by
  simp only [gaugeToggle, of_apply, h, and_self, ite_true]

include hinj hrows hcols hL hR hF hP hT in
/-- **A matrix commuting with the plain toggle has equal entries at the two orders of a toggled pair.** -/
theorem apply_swap_of_comm {c d : ι} (h : A c d ≠ 0) : A d c = A c d := by
  have hal := aligned_of_ne_zero hinj hrows hcols A hL hR hF hP h
  have hal' : fam d = fam c ∧ mult d = mult c + 1 ∧ row d = row c ∧ col d = col c :=
    ⟨hal.1.symm, by rw [hal.2.1, fin2_add_one_add_one], hal.2.2.1.symm, hal.2.2.2.symm⟩
  have e := congrFun (congrFun hT c) c
  rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single d, Finset.sum_eq_single d] at e
  · rw [gaugeToggle_apply_eq_one hinj hal, gaugeToggle_apply_eq_one hinj hal', one_mul, mul_one] at e
    exact e
  · intro z _ hz
    by_cases h0 : A c z = 0
    · rw [h0, zero_mul]
    · exact absurd (hinj z d ((aligned_of_ne_zero hinj hrows hcols A hL hR hF hP h0).1.symm.trans hal.1)
        (by
          have := (aligned_of_ne_zero hinj hrows hcols A hL hR hF hP h0).2.1
          rw [hal.2.1] at this
          have := congrArg (· + 1) this
          simpa [fin2_add_one_add_one] using this.symm)
        ((aligned_of_ne_zero hinj hrows hcols A hL hR hF hP h0).2.2.1.symm.trans hal.2.2.1)
        ((aligned_of_ne_zero hinj hrows hcols A hL hR hF hP h0).2.2.2.symm.trans hal.2.2.2)) hz
  · simp
  · intro z _ hz
    by_cases h0 : gaugeToggle fam mult row col c z = 0
    · rw [h0, zero_mul]
    · exfalso
      apply hz
      have hc : fam c = fam z ∧ mult c = mult z + 1 ∧ row c = row z ∧ col c = col z := by
        by_contra hn
        exact h0 (by simp only [gaugeToggle, of_apply, hn, ite_false])
      refine hinj z d (hc.1.symm.trans hal.1) ?_ (hc.2.2.1.symm.trans hal.2.2.1) (hc.2.2.2.symm.trans hal.2.2.2)
      rw [hal.2.1] at hc
      have := congrArg (· + 1) hc.2.1
      simpa [fin2_add_one_add_one] using this.symm
  · simp

include hinj hrows hcols hL hR hF hP hAadj hA2 hT in
/-- **The nonzero entries are signs.** -/
theorem apply_sign_of_ne_zero {c d : ι} (h : A c d ≠ 0) : A c d = 1 ∨ A c d = -1 := by
  have hu := toggle_unique hinj hrows hcols A hL hR hF hP
  have hs := star_mul_self_entry mult A hu hAadj hA2 h
  have hre : star (A c d) = A c d := by
    rw [← adj_apply_of A hAadj c d]
    exact apply_swap_of_comm hinj hrows hcols A hL hR hF hP hT h
  rw [hre] at hs
  have : (A c d - 1) * (A c d + 1) = 0 := by ring_nf; rw [sq, hs]; ring
  rcases mul_eq_zero.mp this with h1 | h1
  · exact Or.inl (sub_eq_zero.mp h1)
  · exact Or.inr (eq_neg_of_add_eq_zero_left h1)

include hinj hrows hcols hL hR hF hP hT in
/-- **The nonzero entries are equal along a tag.** -/
theorem apply_eq_of_fam {c₁' c₁ c₂' c₂ : ι} (h₁ : A c₁' c₁ ≠ 0) (h₂ : A c₂' c₂ ≠ 0) (hf : fam c₁ = fam c₂) :
    A c₁' c₁ = A c₂' c₂ := by
  have a₁ := aligned_of_ne_zero hinj hrows hcols A hL hR hF hP h₁
  have a₂ := aligned_of_ne_zero hinj hrows hcols A hL hR hF hP h₂
  by_cases hm : mult c₁ = mult c₂
  · exact apply_eq_of_aligned hinj hrows hcols A hL hR a₁.1 a₂.1 hf (by rw [a₁.2.1, a₂.2.1, hm]) hm a₁.2.2.1
      a₁.2.2.2 a₂.2.2.1 a₂.2.2.2
  · have hm' : mult c₂ = mult c₁ + 1 := by
      generalize mult c₁ = x at hm
      generalize mult c₂ = y at hm
      fin_cases x <;> fin_cases y <;> simp_all
    rw [← apply_swap_of_comm hinj hrows hcols A hL hR hF hP hT h₁]
    have h₁' : A c₁ c₁' ≠ 0 := by rwa [apply_swap_of_comm hinj hrows hcols A hL hR hF hP hT h₁]
    exact apply_eq_of_aligned hinj hrows hcols A hL hR a₁.1.symm a₂.1 (a₁.1.trans hf)
      (by rw [a₂.2.1, hm', fin2_add_one_add_one]) (by rw [a₁.2.1, hm']) a₁.2.2.1.symm a₁.2.2.2.symm a₂.2.2.1
      a₂.2.2.2

include hinj hrows hcols hL hR hF hP hAadj hA2 hT in
/-- **A self-adjoint involution commuting with the units, the tags and the plain toggle and exchanging the two
multiplicity numbers is the toggle with the sign of the sector of the tag** (Section 17, Clifford
summands: `r` toggles `c` with
sign `(-1)^σ`). -/
theorem eq_gaugeSgnToggle : A = gaugeSgnToggle fam mult row col (toggleSgnOf fam A) := by
  classical
  have hu := toggle_unique hinj hrows hcols A hL hR hF hP
  ext c' c
  simp only [gaugeSgnToggle, of_apply]
  by_cases h : A c' c = 0
  · rw [h]
    symm
    refine ite_eq_right_iff.mpr fun hc => ?_
    exfalso
    obtain ⟨d, hd⟩ := exists_ne_zero A hA2 c
    have hdc : A d c ≠ 0 := by rw [adj_apply_of A hAadj c d]; exact star_ne_zero.mpr hd
    have ad := aligned_of_ne_zero hinj hrows hcols A hL hR hF hP hdc
    have : d = c' := hinj d c' (ad.1.trans hc.1.symm) (ad.2.1.trans hc.2.1.symm) (ad.2.2.1.trans hc.2.2.1.symm)
      (ad.2.2.2.trans hc.2.2.2.symm)
    exact (this ▸ hdc) h
  · rw [ite_eq_left (aligned_of_ne_zero hinj hrows hcols A hL hR hF hP h)]
    rcases apply_sign_of_ne_zero hinj hrows hcols A hL hR hF hP hAadj hA2 hT h with h1 | h1
    · have hs : toggleSgnOf fam A (fam c) = 0 := by
        unfold toggleSgnOf
        refine ite_eq_right ?_
        rintro ⟨e', e, he, he'⟩
        have hne : A e' e ≠ 0 := by rw [he']; exact neg_ne_zero.mpr one_ne_zero
        have := apply_eq_of_fam hinj hrows hcols A hL hR hF hP hT hne h he
        rw [he', h1] at this
        exact complex_neg_one_ne_one this
      rw [hs, h1]
      simp
    · have hs : toggleSgnOf fam A (fam c) = 1 := by
        unfold toggleSgnOf
        exact ite_eq_left ⟨c', c, rfl, h1⟩
      rw [hs, h1]
      simp

end Sign

/-! ## The signed cup -/

section Cup

variable {κ₁ κ₂ : Type} [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]
  {fam₁ : κ₁ → G'} {mult₁ : κ₁ → Fin 2} {row₁ col₁ : κ₁ → Fin B}
  {fam₂ : κ₂ → G'} {mult₂ : κ₂ → Fin 2} {row₂ col₂ : κ₂ → Fin B} (ιg : G' → G') (hι : Function.Involutive ιg)
  (inj₁ : ∀ c c', fam₁ c = fam₁ c' → mult₁ c = mult₁ c' → row₁ c = row₁ c' → col₁ c = col₁ c' → c = c')
  (inj₂ : ∀ c c', fam₂ c = fam₂ c' → mult₂ c = mult₂ c' → row₂ c = row₂ c' → col₂ c = col₂ c' → c = c')
  (hpart : ∀ c, ∃ c', fam₁ c' = ιg (fam₂ c) ∧ mult₁ c' = mult₂ c ∧ row₁ c' = col₂ c ∧ col₁ c' = row₂ c)
  (htog : ∀ c, ∃ c', fam₂ c' = fam₂ c ∧ mult₂ c' = mult₂ c + 1 ∧ row₂ c' = row₂ c ∧ col₂ c' = col₂ c)
  (sg : G' → Fin 2) (Cm : Matrix κ₁ κ₂ ℂ)
  (h0 : ∀ x y, Cm x y ≠ 0 → fam₁ x = ιg (fam₂ y) ∧ mult₁ x = mult₂ y ∧ row₁ x = col₂ y ∧ col₁ x = row₂ y)
  (h1 : ∀ x y, fam₁ x = ιg (fam₂ y) ∧ mult₁ x = mult₂ y ∧ row₁ x = col₂ y ∧ col₁ x = row₂ y → mult₂ y = 0 →
    Cm x y = 1)
  (hsl : gaugeToggle fam₁ mult₁ row₁ col₁ * Cm = Cm * (gaugeSgnToggle fam₂ mult₂ row₂ col₂ sg)ᵀ)

include hι inj₁ inj₂ hpart htog h0 h1 hsl in
/-- **A matrix on the partner coordinates, one on the first copy, carrying the plain toggle to the transposed signed
toggle is the partner matching with the sign `(-1)^(σ c)`** of the sector `σ` of the tag and the multiplicity number
`c` of the second coordinate (Lemma 17.27, Clifford summands at a unit). -/
theorem eq_signedPartner : Cm = Matrix.of fun x y =>
    if fam₁ x = ιg (fam₂ y) ∧ mult₁ x = mult₂ y ∧ row₁ x = col₂ y ∧ col₁ x = row₂ y then
      (-1 : ℂ) ^ ((sg (fam₂ y)).val * (mult₂ y).val) else 0 := by
  ext x y
  simp only [of_apply]
  by_cases hP : fam₁ x = ιg (fam₂ y) ∧ mult₁ x = mult₂ y ∧ row₁ x = col₂ y ∧ col₁ x = row₂ y
  · rw [ite_eq_left hP]
    rcases Fin.exists_fin_two.mp ⟨mult₂ y, rfl⟩ with hy | hy
    · rw [h1 x y hP hy, hy]
      simp
    · obtain ⟨y₀, hy₀⟩ := htog y
      have hm₀ : mult₂ y₀ = 0 := by rw [hy₀.2.1, hy]; rfl
      obtain ⟨x₀, hx₀⟩ := hpart y₀
      have e := congrFun (congrFun hsl x₀) y
      rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single x, Finset.sum_eq_single y₀] at e
      · have hT : gaugeToggle fam₁ mult₁ row₁ col₁ x₀ x = 1 := by
          refine gaugeToggle_apply_eq_one inj₁ ⟨?_, ?_, ?_, ?_⟩
          · rw [hx₀.1, hP.1, hy₀.1]
          · rw [hx₀.2.1, hP.2.1, hm₀, hy]; rfl
          · rw [hx₀.2.2.1, hP.2.2.1, hy₀.2.2.2]
          · rw [hx₀.2.2.2, hP.2.2.2, hy₀.2.2.1]
        have hS : (gaugeSgnToggle fam₂ mult₂ row₂ col₂ sg)ᵀ y₀ y = (-1 : ℂ) ^ (sg (fam₂ y₀)).val := by
          rw [transpose_apply]
          simp only [gaugeSgnToggle, of_apply]
          rw [ite_eq_left ⟨hy₀.1.symm, by rw [hy, hm₀]; rfl, hy₀.2.2.1.symm, hy₀.2.2.2.symm⟩]
        rw [hT, one_mul, hS, h1 x₀ y₀ hx₀ hm₀, one_mul, hy₀.1] at e
        rw [e, hy]
        simp
      · intro z _ hz
        by_cases hc : Cm x₀ z = 0
        · rw [hc, zero_mul]
        · exfalso
          apply hz
          have hz' := h0 x₀ z hc
          refine inj₂ z y₀ ?_ (hz'.2.1.symm.trans hx₀.2.1) (hz'.2.2.2.symm.trans hx₀.2.2.2)
            (hz'.2.2.1.symm.trans hx₀.2.2.1)
          have := hz'.1.symm.trans hx₀.1
          rw [← hι (fam₂ z), this, hι]
      · simp
      · intro z _ hz
        by_cases hc : Cm z y = 0
        · rw [hc, mul_zero]
        · exfalso
          apply hz
          have hz' := h0 z y hc
          exact inj₁ z x (hz'.1.trans hP.1.symm) (hz'.2.1.trans hP.2.1.symm) (hz'.2.2.1.trans hP.2.2.1.symm)
            (hz'.2.2.2.trans hP.2.2.2.symm)
      · simp
  · rw [ite_eq_right hP]
    by_contra hne
    exact hP (h0 x y hne)

end Cup

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon
