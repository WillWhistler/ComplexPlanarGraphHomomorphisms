module

public import SymPlGH.Evaluation.Frames.CodeFamily
public import SymPlGH.Core.Checkerboard.CheckerboardCurrentPassageIsometry

/-!
# Passages of codes graded by translations, and the braid with the code crossings

Let `F` be a finite family of codes and `W` a space carrying, for every code `s`, a family of orthogonal projections
`Π^s_g` indexed by an abelian group `G_s`, self-adjoint, with sum `1`, all of them commuting with each other (the
grades of `W` along the code `s`). Given labellings `e_s : X_s ≃ G_s` of the points of each code by its group, the
**passage graded by translations** of the code `s` through `W` is the passage whose block from the point `x` to the
point `y` is the projection onto the grade `e y - e x`:

  `passageBlock (P_s) y x = Π^s_(e y - e x)`.

* `TranslationGrades`: the grades and the labellings.
* `TranslationGrades.pass`, `passageBlock_pass`: the passage graded by translations.
* `TranslationGrades.pass_magic`, `TranslationGrades.pass_unitary`: it is magic and unitary.
* `TranslationGrades.braid_iff`: its braid with the crossing `cross s t` of two codes holds exactly when the crossing
  is invariant under the translations that occur: `cross s t (v, u) (p + g, q + h) = cross s t (v - h, u - g) (p, q)`
  whenever `Π^s_g Π^t_h ≠ 0`.
* `TranslationGrades.carrier`: under that invariance the passages graded by translations make `W` a carrier of the
  family.
* `TranslationGrades.crossInvariant_of_carrier`: conversely, if some carrier of the family on `W` has its passages
  graded by translations, the crossings are invariant. So a carrier graded by translations exists exactly when the
  crossings are invariant, and it is then unique.
* `TranslationGrades.pi_eq_zero_of_trivial`: a passage with trivial blocks is graded by translations only when every
  grade other than zero vanishes.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {W : Type} [Fintype W] [DecidableEq W]

/-- **Grades of a space along the codes of a family, with the points of each code labelled by its group**: for every
code `s` orthogonal self-adjoint projections `Pi s g` with sum `1`, indexed by an abelian group `G s`, all commuting,
and a labelling `e s` of the points of `s` by `G s`. -/
structure TranslationGrades (F : CodeFamily σ) (W : Type) [Fintype W] [DecidableEq W] where
  G : σ → Type
  [group : ∀ s, AddCommGroup (G s)]
  [fin : ∀ s, Fintype (G s)]
  [dec : ∀ s, DecidableEq (G s)]
  e : ∀ s, F.X s ≃ G s
  Pi : ∀ s, G s → Matrix W W ℂ
  herm : ∀ s g, (Pi s g)ᴴ = Pi s g
  orth : ∀ s g h, Pi s g * Pi s h = if g = h then Pi s g else 0
  sum : ∀ s, ∑ g, Pi s g = 1
  comm : ∀ s t g h, Pi s g * Pi t h = Pi t h * Pi s g

attribute [instance] TranslationGrades.group TranslationGrades.fin TranslationGrades.dec

namespace TranslationGrades

variable (Γ : TranslationGrades F W)

/-- The translate `a + g` of a point of the code `s` by an element of its group. -/
def shift (s : σ) (a : F.X s) (g : Γ.G s) : F.X s := (Γ.e s).symm (Γ.e s a + g)

@[simp] theorem e_shift (s : σ) (a : F.X s) (g : Γ.G s) : Γ.e s (Γ.shift s a g) = Γ.e s a + g := by
  simp [shift]

/-- **The passage of the code `s` through `W` graded by translations.** -/
def pass (s : σ) : Matrix (W × F.X s) (F.X s × W) ℂ :=
  fun yw xw => Γ.Pi s (Γ.e s yw.2 - Γ.e s xw.1) yw.1 xw.2

@[simp] theorem passageBlock_pass (s : σ) (y x : F.X s) :
    passageBlock (Γ.pass s) y x = Γ.Pi s (Γ.e s y - Γ.e s x) := rfl

theorem sum_sub_left (s : σ) (a : F.X s) : ∑ x, Γ.Pi s (Γ.e s a - Γ.e s x) = 1 := by
  rw [← Γ.sum s]
  exact Fintype.sum_equiv ((Γ.e s).trans (Equiv.subLeft (Γ.e s a))) _ _ fun _ => rfl

theorem sum_sub_right (s : σ) (x : F.X s) : ∑ a, Γ.Pi s (Γ.e s a - Γ.e s x) = 1 := by
  rw [← Γ.sum s]
  exact Fintype.sum_equiv ((Γ.e s).trans (Equiv.subRight (Γ.e s x))) _ _ fun _ => rfl

/-- **The passage graded by translations is magic.** -/
theorem pass_magic (s : σ) : CheckerboardBlockProjections (Γ.pass s) where
  hermitian a x := by
    rw [passageBlock_pass]
    exact Γ.herm s _
  rowProduct a x z := by
    simp only [passageBlock_pass, Γ.orth, sub_right_inj, EmbeddingLike.apply_eq_iff_eq]
  columnProduct x a c := by
    simp only [passageBlock_pass, Γ.orth, sub_left_inj, EmbeddingLike.apply_eq_iff_eq]
  rowSum a := by
    simp only [passageBlock_pass]
    exact Γ.sum_sub_left s a
  columnSum x := by
    simp only [passageBlock_pass]
    exact Γ.sum_sub_right s x

/-- **The passage graded by translations is unitary.** -/
theorem pass_unitary (s : σ) : (Γ.pass s)ᴴ * Γ.pass s = 1 ∧ Γ.pass s * (Γ.pass s)ᴴ = 1 :=
  (Γ.pass_magic s).unitary

/-- **The crossing of two codes is invariant under the translations that occur in `W`**:
`cross s t (v, u) (p + g, q + h) = cross s t (v - h, u - g) (p, q)` whenever `Π^s_g Π^t_h ≠ 0`. -/
def CrossInvariant (s t : σ) : Prop :=
  ∀ g h, Γ.Pi s g * Γ.Pi t h ≠ 0 → ∀ (p u : F.X s) (q v : F.X t),
    F.cross s t (v, u) (Γ.shift s p g, Γ.shift t q h) = F.cross s t (Γ.shift t v (-h), Γ.shift s u (-g)) (p, q)

/-- The left side of the braid, summed over the two translations. -/
theorem braid_left (s t : σ) (p u : F.X s) (q v : F.X t) :
    (∑ i : F.X s × F.X t, F.cross s t (v, u) i • (passageBlock (Γ.pass s) i.1 p * passageBlock (Γ.pass t) i.2 q)) =
      ∑ gh : Γ.G s × Γ.G t, F.cross s t (v, u) (Γ.shift s p gh.1, Γ.shift t q gh.2) •
        (Γ.Pi s gh.1 * Γ.Pi t gh.2) := by
  refine Fintype.sum_equiv (((Γ.e s).trans (Equiv.subRight (Γ.e s p))).prodCongr
    ((Γ.e t).trans (Equiv.subRight (Γ.e t q)))) _ _ fun i => ?_
  have h1 : Γ.shift s p (Γ.e s i.1 - Γ.e s p) = i.1 := by simp [shift]
  have h2 : Γ.shift t q (Γ.e t i.2 - Γ.e t q) = i.2 := by simp [shift]
  simp only [passageBlock_pass, Equiv.prodCongr_apply, Prod.map, Equiv.trans_apply, Equiv.subRight_apply, h1, h2]

/-- The right side of the braid, summed over the two translations. -/
theorem braid_right (s t : σ) (p u : F.X s) (q v : F.X t) :
    (∑ j : F.X t × F.X s, F.cross s t j (p, q) • (passageBlock (Γ.pass t) v j.1 * passageBlock (Γ.pass s) u j.2)) =
      ∑ gh : Γ.G s × Γ.G t, F.cross s t (Γ.shift t v (-gh.2), Γ.shift s u (-gh.1)) (p, q) •
        (Γ.Pi s gh.1 * Γ.Pi t gh.2) := by
  refine Fintype.sum_equiv ((Equiv.prodComm _ _).trans (((Γ.e s).trans (Equiv.subLeft (Γ.e s u))).prodCongr
    ((Γ.e t).trans (Equiv.subLeft (Γ.e t v))))) _ _ fun j => ?_
  have h1 : Γ.shift s u (-(Γ.e s u - Γ.e s j.2)) = j.2 := by simp [shift]
  have h2 : Γ.shift t v (-(Γ.e t v - Γ.e t j.1)) = j.1 := by simp [shift]
  simp only [passageBlock_pass, Equiv.trans_apply, Equiv.prodComm_apply, Equiv.prodCongr_apply, Prod.map,
    Prod.fst_swap, Prod.snd_swap, Equiv.subLeft_apply, h1, h2, Γ.comm t s]

/-- Cutting a product of two grades by two grades. -/
theorem cut_grades (s t : σ) (g₀ g : Γ.G s) (h h₀ : Γ.G t) :
    Γ.Pi s g₀ * (Γ.Pi s g * Γ.Pi t h) * Γ.Pi t h₀ =
      if g = g₀ ∧ h = h₀ then Γ.Pi s g₀ * Γ.Pi t h₀ else 0 := by
  rw [← Matrix.mul_assoc, Γ.orth, Matrix.mul_assoc]
  by_cases e1 : g₀ = g
  · subst e1
    rw [ite_eq_left rfl, Γ.orth]
    by_cases e2 : h = h₀
    · subst e2; simp
    · simp [e2]
  · rw [ite_eq_right e1, Matrix.zero_mul]
    have : ¬ (g = g₀ ∧ h = h₀) := fun hh => e1 hh.1.symm
    rw [ite_eq_right this]

/-- Cutting a combination of products of grades picks one coefficient. -/
theorem cut_sum (s t : σ) (c : Γ.G s × Γ.G t → ℂ) (g₀ : Γ.G s) (h₀ : Γ.G t) :
    Γ.Pi s g₀ * (∑ gh : Γ.G s × Γ.G t, c gh • (Γ.Pi s gh.1 * Γ.Pi t gh.2)) * Γ.Pi t h₀ =
      c (g₀, h₀) • (Γ.Pi s g₀ * Γ.Pi t h₀) := by
  rw [Matrix.mul_sum, Matrix.sum_mul]
  simp only [Matrix.mul_smul, Matrix.smul_mul, cut_grades]
  rw [Finset.sum_eq_single (g₀, h₀)]
  · simp
  · intro gh _ hne
    have : ¬ (gh.1 = g₀ ∧ gh.2 = h₀) := fun hh => hne (Prod.ext hh.1 hh.2)
    rw [ite_eq_right this, smul_zero]
  · simp

/-- **The braid of the passages graded by translations with a crossing holds exactly when the crossing is invariant
under the translations that occur.** -/
theorem braid_iff (s t : σ) : ProbeHalfBraid (F.cross s t) (Γ.pass s) (Γ.pass t) ↔ Γ.CrossInvariant s t := by
  constructor
  · intro hb g h hne p u q v
    have e := congrArg (fun M => Γ.Pi s g * M * Γ.Pi t h) (hb p u q v)
    simp only [braid_left, braid_right, cut_sum] at e
    by_contra hc
    apply hne
    have e' := sub_eq_zero.mpr e
    rw [← sub_smul, smul_eq_zero] at e'
    exact e'.resolve_left (sub_ne_zero.mpr hc)
  · intro hi p u q v
    rw [braid_left, braid_right]
    refine Finset.sum_congr rfl fun gh _ => ?_
    by_cases hz : Γ.Pi s gh.1 * Γ.Pi t gh.2 = 0
    · rw [hz, smul_zero, smul_zero]
    · rw [hi gh.1 gh.2 hz p u q v]

/-- **With invariant crossings, the passages graded by translations make `W` a carrier of the family.** -/
def carrier (hinv : ∀ s t, Γ.CrossInvariant s t) : F.Carrier W where
  pass := Γ.pass
  unitary := Γ.pass_unitary
  magic := Γ.pass_magic
  braid s t := (Γ.braid_iff s t).mpr (hinv s t)

@[simp] theorem carrier_pass (hinv : ∀ s t, Γ.CrossInvariant s t) (s : σ) : (Γ.carrier hinv).pass s = Γ.pass s :=
  rfl

/-- A passage is determined by its blocks. -/
theorem pass_eq_of_blocks {s : σ} (P : Matrix (W × F.X s) (F.X s × W) ℂ)
    (h : ∀ y x, passageBlock P y x = Γ.Pi s (Γ.e s y - Γ.e s x)) : P = Γ.pass s := by
  ext ⟨w, y⟩ ⟨x, w'⟩
  exact congrFun (congrFun (h y x) w) w'

/-- **A carrier whose passages are graded by translations forces the crossings to be invariant**, and it is the
carrier of the passages graded by translations. -/
theorem crossInvariant_of_carrier (P : F.Carrier W)
    (h : ∀ s y x, passageBlock (P.pass s) y x = Γ.Pi s (Γ.e s y - Γ.e s x)) (s t : σ) : Γ.CrossInvariant s t := by
  have hs := Γ.pass_eq_of_blocks (P.pass s) (h s)
  have ht := Γ.pass_eq_of_blocks (P.pass t) (h t)
  have hb := P.braid s t
  rw [hs, ht] at hb
  exact (Γ.braid_iff s t).mp hb


/-- **A trivial passage is graded by translations only if all grades but zero vanish**: if the blocks of a passage of
the code `s` are both the identity on the diagonal and zero off it, and `Π^s_(e y - e x)`, then `Π^s_g = 0` for every
`g ≠ 0`. -/
theorem pi_eq_zero_of_trivial {s : σ} (P : Matrix (W × F.X s) (F.X s × W) ℂ)
    (htriv : ∀ y x, passageBlock P y x = if y = x then 1 else 0)
    (h : ∀ y x, passageBlock P y x = Γ.Pi s (Γ.e s y - Γ.e s x)) {g : Γ.G s} (hg : g ≠ 0) : Γ.Pi s g = 0 := by
  have h0 : Γ.Pi s 0 = 1 := by
    have e1 := (h ((Γ.e s).symm 0) ((Γ.e s).symm 0)).symm
    rw [htriv, ite_eq_left rfl, sub_self] at e1
    exact e1
  have e2 := Γ.orth s g 0
  rw [h0, Matrix.mul_one, ite_eq_right hg] at e2
  exact e2

end TranslationGrades

end SymPlGH.Paper.Section15
