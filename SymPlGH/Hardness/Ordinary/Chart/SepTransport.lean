module

public import SymPlGH.Hardness.Ordinary.Chart.SepClass
public import SymPlGH.Hardness.Ordinary.Chart.SepTrace

/-!
# From classes to the labels of the hidden law

See Section 35. The core on classes is
the gauged core of the hidden law up to the sign gauge, which cancels in the
word sum since every vertex of the word gadget meets the core an even number
of times (`classTerm_gauge`). Transported along the labelling, the word sum
on classes with the identity `E` of outer label and payload at the two ends of
the last wire is the word sum on labels (`classWord_transport`); on the
support of `E` the gauged core is one (`C_ii(X, X) = 1`). With the identity on
the middle edge the word sum is `h^6 n^2` times the identity (`wordSum_one`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Chart

open SymPlGH.GHStatement
open scoped BigOperators Matrix

/-- **The sign gauge cancels** in the word sum. -/
theorem classTerm_gauge {n : Type} (S S' A M : Matrix n n ℂ) (g : n → ℂ)
    (hg : ∀ x, g x * g x = 1) (hgs : ∀ x, star (g x) = g x)
    (hS : ∀ u v, S u v = g u * g v * S' u v) (c c' b lc m lb la : n) :
    classTerm S A M c c' b lc m lb la = classTerm S' A M c c' b lc m lb la := by
  unfold classTerm
  simp only [hS, star_mul', hgs]
  calc _ = (S' c b * (A c la * S' c la) * S' la b ^ 2 * star (S' la lb) *
      S' lb b ^ 2 * star (S' lb m) ^ 2 * M m b * S' lb lc * star (S' lc m) ^ 2 *
        (A lc c' * star (S' lc c')) * star (S' c' b)) *
      ((g c * g c) * (g c' * g c') * (g b * g b) ^ 3 * (g m * g m) ^ 2 * (g la * g la) ^ 2 *
        (g lb * g lb) ^ 3 * (g lc * g lc) ^ 2) := by ring
    _ = _ := by simp only [hg]; ring

/-- A fivefold sum may be transported along an equivalence. -/
theorem sum5_equiv {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β)
    (F : α → α → α → α → α → ℂ) :
    ∑ b, ∑ lc, ∑ m, ∑ lb, ∑ la, F b lc m lb la =
      ∑ b, ∑ lc, ∑ m, ∑ lb, ∑ la, F (e.symm b) (e.symm lc) (e.symm m) (e.symm lb) (e.symm la) := by
  rw [← e.symm.sum_comp]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← e.symm.sum_comp]
  refine Finset.sum_congr rfl fun lc _ => ?_
  rw [← e.symm.sum_comp]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← e.symm.sum_comp]
  refine Finset.sum_congr rfl fun lb _ => ?_
  rw [← e.symm.sum_comp]

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}

namespace HiddenLaw

variable (H : HiddenLaw P L X)

/-- The word sum with the identity on the middle edge is `h^6 n^2` times the
identity. -/
theorem wordSum_one (u u' : H.Lab) :
    H.wordSum (fun _ => 1) u u' =
      if u = u' then (H.h : ℂ) ^ 6 * ((H.s * 2 ^ H.e : ℕ) : ℂ) ^ 2 else 0 := by
  set n : ℂ := ((H.s * 2 ^ H.e : ℕ) : ℂ)
  have hin : ∀ j Y, H.innerZ (fun _ => 1) u.1 j u.2.1 u'.2.1 Y =
      star (H.C u.1 j u'.2.1 Y) ^ 2 * (if u'.2.1 = u.2.1 then n else 0) := by
    intro j Y
    unfold innerZ
    rw [← H.c_rowOrth u.1 (H.mul u.1 j j) u'.2.1 u.2.1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun Z _ => ?_
    rw [Finset.sum_eq_single Y]
    · rw [H.c_swap u.1 (H.mul u.1 j j) u'.2.1 Z]
      have hu := H.c_unimod (H.mul u.1 j j) j Z Y
      simp only [Matrix.one_apply_eq, one_mul]
      linear_combination (star (H.C u.1 j u'.2.1 Y) ^ 2 * star (H.C u.1 (H.mul u.1 j j) u.2.1 Z) *
        H.C u.1 (H.mul u.1 j j) u'.2.1 Z) * (H.C (H.mul u.1 j j) j Z Y *
          star (H.C (H.mul u.1 j j) j Z Y) + 1) * hu
    · intro Y'' _ h; simp [Matrix.one_apply_ne h]
    · simp
  rw [H.wordSum_eq]
  rcases u with ⟨o, Y, a⟩
  rcases u' with ⟨o', Y', a'⟩
  simp only [hin]
  by_cases ho : o' = o
  · subst ho
    by_cases hY : Y' = Y
    · subst hY
      have e : ∀ j, ∑ Z, H.C o' j Y' Z * star (H.C o' j Y' Z) * H.C o' j Y' Z ^ 2 *
          (star (H.C o' j Y' Z) ^ 2 * n) = n * n := by
        intro j
        rw [show n * n = n * ∑ _Z : Fin H.s × Cube H.e, (1 : ℂ) from by rw [H.sum_one_pay],
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun Z _ => ?_
        have hu := H.c_unimod o' j Y' Z
        linear_combination (n * (1 + H.C o' j Y' Z * star (H.C o' j Y' Z) +
          (H.C o' j Y' Z * star (H.C o' j Y' Z)) ^ 2)) * hu
      simp only [ite_true, e]
      have hU : ∑ j, H.U o' a j * star (H.U o' a' j) * (n * n) =
          (if a = a' then (H.h : ℂ) else 0) * (n * n) := by
        rw [← Finset.sum_mul]
        first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
        have := congrFun (congrFun (H.U_orth o') a) a'
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using this
      rw [hU]
      by_cases ha : a = a'
      · subst ha; simp; ring
      · simp [ha]
    · simp [hY, Ne.symm hY]
  · simp [ho, Ne.symm ho]

end HiddenLaw

namespace DiagonalHiddenLaw

variable (D : DiagonalHiddenLaw P L X)

/-- The labelling of the classes by `(o, Y, a)`. -/
def toLab : Fin L.order ≃ D.Lab :=
  D.label.trans (Equiv.prodCongr (Equiv.refl _) (Equiv.prodAssoc _ _ _).symm)

/-- The core on classes is the gauged core of the hidden law conjugated by the gauge signs. -/
theorem core_eq_Hh (u v : Fin L.order) :
    L.core u v = D.gauge u * D.gauge v * D.Hh (D.toLab u) (D.toLab v) := by
  have h := D.hidden u v
  have e : D.Hh (D.toLab u) (D.toLab v) = D.gauge u * D.gauge v * L.core u v := by
    rw [h]; rfl
  rw [e]
  linear_combination (-(L.core u v) * (D.gauge v * D.gauge v)) * D.toHiddenLaw.gauge_mul_self u -
    L.core u v * D.toHiddenLaw.gauge_mul_self v

/-- The gauged core is one on the E-indicator. -/
theorem eind_mul_Hh (u v : D.Lab) : D.eind u v * D.Hh u v = D.eind u v := by
  unfold HiddenLaw.eind
  split_ifs with h
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.mp h
    simp only at h1 h2
    rw [one_mul]
    unfold HiddenLaw.Hh
    rw [← h1, ← h2, D.diag, D.V_diag, cube_add_self, hamming_zero, pow_zero, D.U_one, D.U_one]
    ring
  · simp

/-- The conjugate gauged core is one on the E-indicator. -/
theorem eind_mul_star_Hh (u v : D.Lab) : D.eind u v * star (D.Hh u v) = D.eind u v := by
  have := D.eind_mul_Hh u v
  by_cases h : (u.1, u.2.1) = (v.1, v.2.1)
  · simp only [HiddenLaw.eind, h, ite_true, one_mul] at this ⊢
    rw [this, star_one]
  · simp [HiddenLaw.eind, h]

/-- The limit of the normalized pump powers on classes: equality of outer
label and payload. -/
def ainf : Matrix (Fin L.order) (Fin L.order) ℂ := fun u v => D.eind (D.toLab u) (D.toLab v)

/-- A middle matrix on classes. -/
def mmat (mm : Fin D.h → Matrix (Fin D.s × Cube D.e) (Fin D.s × Cube D.e) ℂ) :
    Matrix (Fin L.order) (Fin L.order) ℂ := fun u v => D.mof mm (D.toLab u) (D.toLab v)

/-- **Transport** of the word sum on classes to the labels. -/
theorem classWord_transport (mm : Fin D.h → Matrix (Fin D.s × Cube D.e) (Fin D.s × Cube D.e) ℂ)
    (c c' : Fin L.order) :
    classWord L.core D.ainf (D.mmat mm) c c' = D.wordSum mm (D.toLab c) (D.toLab c') := by
  unfold classWord
  simp_rw [classTerm_gauge L.core (fun u v => D.Hh (D.toLab u) (D.toLab v)) D.ainf (D.mmat mm)
    D.gauge D.toHiddenLaw.gauge_mul_self D.toHiddenLaw.star_gauge D.core_eq_Hh]
  rw [sum5_equiv D.toLab]
  unfold HiddenLaw.wordSum
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun lc _ =>
    Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun lb _ =>
      Finset.sum_congr rfl fun la _ => ?_
  simp only [classTerm, ainf, mmat, Equiv.apply_symm_apply]
  have h1 := D.eind_mul_Hh (D.toLab c) la
  have h2 := D.eind_mul_star_Hh lc (D.toLab c')
  calc _ = D.Hh (D.toLab c) b * (D.eind (D.toLab c) la * D.Hh (D.toLab c) la) *
      D.Hh la b ^ 2 * star (D.Hh la lb) * D.Hh lb b ^ 2 * star (D.Hh lb m) ^ 2 * D.mof mm m b *
        D.Hh lb lc * star (D.Hh lc m) ^ 2 * (D.eind lc (D.toLab c') * star (D.Hh lc (D.toLab c'))) *
          star (D.Hh (D.toLab c') b) := by ring
    _ = _ := by rw [h1, h2]

end DiagonalHiddenLaw

end SymPlGH.Hardness.Ordinary.Chart
