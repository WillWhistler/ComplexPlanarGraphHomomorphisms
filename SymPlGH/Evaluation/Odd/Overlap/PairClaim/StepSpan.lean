module

public import SymPlGH.Evaluation.Odd.Overlap.Labelled.BlockModulus
public import SymPlGH.Evaluation.Odd.Overlap.Labelled.LineBasis
public import SymPlGH.Evaluation.Odd.Overlap.PairClaim.WordRead
public import SymPlGH.Evaluation.Odd.Overlap.PairClaim.Dichotomy
public import SymPlGH.Evaluation.Odd.Overlap.PairClaim.Transport

/-!
# The ordered products of the lines of a block word span its labelled algebra

See Section 15.

For line families `u_t` on the sites of a word (homogeneous unitaries, pairwise trace orthogonal,
closed under products up to scalars, the unit among them), the graded products `U_g = mexp g` of
the embedded lines satisfy:

* `U_g` is the operator of the tensor `rowV g` of the site lines (`opOf_rowV`);
* the tensors `colV g` of the adjoint site lines are pairwise orthogonal with squared norm the
  product of the site dimensions (`colV_dot`);
* `U_g U_h` is a multiple of some `U_k` (`mexp_law`), and some `U_g` is the identity
  (`mexp_unit`); so the span of the `U_g` is a unital subalgebra (`lineSub`);
* the span contains the embedding of every site line (`embedAt_mem_lineSpan`), hence every
  algebra of a factorization whose factors it contains (`alg_le_of_factors`).

On a block word with the line bases of the site factorizations (`lineU`), every labelled factor
lies in the span (`factor_le_lineSpan`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace PairWord

open Matrix
open scoped Kronecker
open PlanarCounting.Statement (ExactFieldPresentation)
open GradedDensity (SpinIdx tot unitOf tauI)
open _root_.SymPlGH.Evaluation.Odd.Overlap.Structure
open LabelledProd (bIdx GoodLines rowV colV mexp dsum prodE nprod toB nC)

attribute [local instance high] SymPlGH.Evaluation.Odd.Overlap.Structure.instDecidableEqSpinIdx

variable {L : ExactFieldPresentation} {S : SiteAlphabet} {conj : L.K →+* L.K}
  (C : ActualCollection L S conj)

/-- A homogeneous nonzero matrix has one degree. -/
theorem isHom_deg_unique {n : Type} [Fintype n] [DecidableEq n] {par : n → ZMod 2} {e f : ZMod 2}
    {x : Matrix n n ℂ} (he : Algebra.Super.IsHom par e x) (hf : Algebra.Super.IsHom par f x)
    (hx : x ≠ 0) : e = f := by
  obtain ⟨i, j, hij⟩ : ∃ i j, x i j ≠ 0 := by
    by_contra h; push Not at h; exact hx (Matrix.ext h)
  rw [← he i j hij, hf i j hij]

section Lines

variable (d : Fin S.types → ℕ) (u : ∀ t, Fin (d t) → SiteMat S t) (deg : ∀ t, Fin (d t) → ZMod 2)

/-- **The tensor of the site lines reads the graded product of the embedded lines.** -/
theorem opOf_rowV (w : List (Fin S.types)) (hw : ∀ t ∈ w, GoodLines d u C deg t) (g : bIdx d w) :
    opOf (rowV d u w g) = mexp d u deg w g := by
  ext a b
  change Algebra.Super.sgn (tauI a b) * rowV d u w g (unitOf a b) = _
  rw [LabelledProd.rowV_unitOf, LabelledProd.mexp_apply]
  by_cases h : prodE d u w g a b = 0
  · rw [h, mul_zero, mul_zero]
  · rw [LabelledProd.tauI_eq_sig d u deg C w hw g a b h]

/-- **The tensors of the adjoint site lines are orthogonal.** -/
theorem colV_dot : ∀ (w : List (Fin S.types)), (∀ t ∈ w, GoodLines d u C deg t) →
    ∀ g h : bIdx d w, star (colV d u w g) ⬝ᵥ colV d u w h = if g = h then nprod w else 0
  | [], _, _, _ => by simp [colV, dotProduct, nprod]
  | t :: w, hw, g, h => by
    have ht := hw t List.mem_cons_self
    have ih := colV_dot w (fun t' ht' => hw t' (List.mem_cons_of_mem t ht')) g.2 h.2
    simp only [colV]
    rw [LabelledProd.dot_vkron, LabelledProd.dot_vecOf, conjTranspose_conjTranspose, ih]
    have hsite : trace (u t g.1 * (u t h.1)ᴴ) = if g.1 = h.1 then nC t else 0 := by
      rw [trace_mul_comm]
      by_cases h1 : g.1 = h.1
      · rw [LabelledProd.if_true_of' h1, h1, ht.unitary h.1, trace_one]
      · rw [LabelledProd.if_false_of' h1, ht.orth h.1 g.1 (Ne.symm h1)]
    rw [hsite]
    by_cases h1 : g.1 = h.1 <;> by_cases h2 : g.2 = h.2
    · rw [LabelledProd.if_true_of' h1, LabelledProd.if_true_of' h2,
        LabelledProd.if_true_of' (Prod.ext h1 h2)]; rfl
    · rw [LabelledProd.if_true_of' h1, LabelledProd.if_false_of' h2,
        LabelledProd.if_false_of' (fun e => h2 (congrArg Prod.snd e)), mul_zero]
    · rw [LabelledProd.if_false_of' h1, LabelledProd.if_false_of' (fun e => h1 (congrArg Prod.fst e)),
        zero_mul]
    · rw [LabelledProd.if_false_of' h1, LabelledProd.if_false_of' (fun e => h1 (congrArg Prod.fst e)),
        zero_mul]

/-- The degree of a product of two lines. -/
theorem line_deg {t : Fin S.types} (ht : GoodLines d u C deg t) {a b k : Fin (d t)} {c : ℂ}
    (e : u t a * u t b = c • u t k) : deg t k = deg t a + deg t b := by
  have hab : u t a * u t b ≠ 0 := by
    have := ht.ne
    exact ShiftClock.ne_zero_of_unitary (ShiftClock.unitary_mul (ht.unitary a) (ht.unitary b))
  have h1 : Algebra.Super.IsHom (sitePar S t) (deg t a + deg t b) (u t a * u t b) :=
    (ht.hom a).mul (ht.hom b)
  have h2 : Algebra.Super.IsHom (sitePar S t) (deg t k) (u t a * u t b) := by
    rw [e]; exact (ht.hom k).smul c
  exact isHom_deg_unique h2 h1 hab

variable (hlaw : ∀ t (a b : Fin (d t)), ∃ (c : ℂ) (k : Fin (d t)), u t a * u t b = c • u t k)
include hlaw

/-- **The graded products of the lines multiply up to scalars.** -/
theorem mexp_law : ∀ (w : List (Fin S.types)), (∀ t ∈ w, GoodLines d u C deg t) →
    ∀ g h : bIdx d w, ∃ (c : ℂ) (k : bIdx d w),
      mexp d u deg w g * mexp d u deg w h = c • mexp d u deg w k ∧
        dsum d deg w k = dsum d deg w g + dsum d deg w h
  | [], _, _, _ => ⟨1, (), by simp [mexp], by simp [dsum]⟩
  | t :: w, hw, g, h => by
    have ht := hw t List.mem_cons_self
    obtain ⟨c1, k1, e1⟩ := hlaw t g.1 h.1
    have d1 := line_deg C d u deg ht e1
    obtain ⟨c2, k2, e2, d2⟩ := mexp_law w (fun t' ht' => hw t' (List.mem_cons_of_mem t ht')) g.2 h.2
    refine ⟨Algebra.Super.sgn (dsum d deg w g.2 * deg t h.1) * c1 * c2, (k1, k2), ?_, ?_⟩
    · change ((u t g.1 * ShiftClock.gradPow t (dsum d deg w g.2)) ⊗ₖ mexp d u deg w g.2) *
          ((u t h.1 * ShiftClock.gradPow t (dsum d deg w h.2)) ⊗ₖ mexp d u deg w h.2) =
        _ • ((u t k1 * ShiftClock.gradPow t (dsum d deg w k2)) ⊗ₖ mexp d u deg w k2)
      rw [← mul_kronecker_mul, e2, d2]
      have hc : u t g.1 * ShiftClock.gradPow t (dsum d deg w g.2) *
          (u t h.1 * ShiftClock.gradPow t (dsum d deg w h.2)) =
          (Algebra.Super.sgn (dsum d deg w g.2 * deg t h.1) * c1) •
            (u t k1 * ShiftClock.gradPow t (dsum d deg w g.2 + dsum d deg w h.2)) := by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc (ShiftClock.gradPow t _),
          gradPow_comm t (ht.hom h.1), Matrix.smul_mul, Matrix.mul_assoc, ShiftClock.gradPow_mul,
          Matrix.mul_smul, ← Matrix.mul_assoc, e1, Matrix.smul_mul, smul_smul]
      rw [hc, kronecker_smul, smul_kronecker, smul_smul, mul_comm c2]
    · change deg t k1 + dsum d deg w k2 = deg t g.1 + dsum d deg w g.2 + (deg t h.1 + dsum d deg w h.2)
      rw [d1, d2]; ring

omit hlaw in
/-- **The identity is a graded product of lines.** -/
theorem mexp_unit (hone : ∀ t, ∃ a : Fin (d t), u t a = 1) : ∀ (w : List (Fin S.types)),
    (∀ t ∈ w, GoodLines d u C deg t) →
    ∃ g : bIdx d w, mexp d u deg w g = 1 ∧ dsum d deg w g = 0
  | [], _ => ⟨(), rfl, rfl⟩
  | t :: w, hw => by
    have ht := hw t List.mem_cons_self
    obtain ⟨a, ha⟩ := hone t
    obtain ⟨g, hg, hd⟩ := mexp_unit hone w (fun t' ht' => hw t' (List.mem_cons_of_mem t ht'))
    have hda : deg t a = 0 := by
      have h1 := ht.hom a
      rw [ha] at h1
      obtain ⟨i⟩ := ht.ne
      have := h1 i i (by simp)
      rw [← this, ← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
    refine ⟨(a, g), ?_, ?_⟩
    · change (u t a * ShiftClock.gradPow t (dsum d deg w g)) ⊗ₖ mexp d u deg w g = 1
      rw [ha, hd, hg, ShiftClock.gradPow_zero, Matrix.one_mul, one_kronecker_one]
    · change deg t a + dsum d deg w g = 0
      rw [hda, hd, add_zero]

/-- The span of the graded products of the lines. -/
def lineSpan (w : List (Fin S.types)) : Submodule ℂ (Matrix (SpinIdx S w) (SpinIdx S w) ℂ) :=
  Submodule.span ℂ (Set.range (mexp d u deg w))

/-- When every letter has good lines, the line span is closed under products. -/
theorem lineSpan_mul (w : List (Fin S.types)) (hw : ∀ t ∈ w, GoodLines d u C deg t)
    {x y : Matrix (SpinIdx S w) (SpinIdx S w) ℂ} (hx : x ∈ lineSpan d u deg w)
    (hy : y ∈ lineSpan d u deg w) : x * y ∈ lineSpan d u deg w := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨h, rfl⟩ := hy
      obtain ⟨c, k, e, -⟩ := mexp_law C d u deg hlaw w hw g h
      rw [e]
      exact Submodule.smul_mem _ c (Submodule.subset_span ⟨k, rfl⟩)
    | zero => rw [Matrix.mul_zero]; exact Submodule.zero_mem _
    | add y z _ _ hy hz => rw [Matrix.mul_add]; exact Submodule.add_mem _ hy hz
    | smul c y _ hy => rw [Matrix.mul_smul]; exact Submodule.smul_mem _ c hy
  | zero => rw [Matrix.zero_mul]; exact Submodule.zero_mem _
  | add x z _ _ hx hz => rw [Matrix.add_mul]; exact Submodule.add_mem _ hx hz
  | smul c x _ hx => rw [Matrix.smul_mul]; exact Submodule.smul_mem _ c hx

/-- **The span of the graded products of the lines is a unital subalgebra.** -/
def lineSub (hone : ∀ t, ∃ a : Fin (d t), u t a = 1) (w : List (Fin S.types))
    (hw : ∀ t ∈ w, GoodLines d u C deg t) : Subalgebra ℂ (Matrix (SpinIdx S w) (SpinIdx S w) ℂ) :=
  (lineSpan d u deg w).toSubalgebra
    (by
      obtain ⟨g, hg, -⟩ := mexp_unit C d u deg hone w hw
      rw [← hg]; exact Submodule.subset_span ⟨g, rfl⟩)
    (fun _ _ hx hy => lineSpan_mul C d u deg hlaw w hw hx hy)

omit hlaw in
/-- **The span contains the embedding of every site line.** -/
theorem embedAt_mem_lineSpan (hone : ∀ t, ∃ a : Fin (d t), u t a = 1) (w : List (Fin S.types))
    (hw : ∀ t ∈ w, GoodLines d u C deg t) (p : Fin w.length) (a : Fin (d w[p])) :
    embedAt w p (u w[p] a) ∈ lineSpan d u deg w := by
  classical
  choose a0 ha0 using hone
  set h : (q : Fin w.length) → Fin (d w[q]) := Function.update (fun q => a0 w[q]) p a
  have e := LabelledProd.prodEmbed_eq d u deg C w hw h
  rw [LabelledProd.prod_eq_single w.length _ p (fun q hq => by
      simp only [h, Function.update_of_ne hq, ha0, LabelledProd.embedAt_one])] at e
  simp only [h, Function.update_self] at e
  rw [e]
  exact Submodule.subset_span ⟨_, rfl⟩

end Lines

/-- **An algebra of a factorization lies in a unital subalgebra containing its factors.** -/
theorem alg_le_of_factors {n : Type} [Fintype n] [DecidableEq n] {par : n → ZMod 2}
    (F' : Algebra.Super.Factorization par) (T : Finset (Fin F'.m))
    (A : Subalgebra ℂ (Matrix n n ℂ)) (h : ∀ s ∈ T, ∀ x ∈ (F'.factor s).carrier, x ∈ A) :
    F'.alg T ≤ A := by
  apply Algebra.adjoin_le
  intro x hx
  obtain ⟨s, hs, hx⟩ := Set.mem_iUnion₂.1 hx
  exact h s hs x hx

/-! ## The line bases of the site factorizations -/

section Sites

variable {C}

/-- The site lines satisfy a projective group law. -/
theorem lineU_law {F : ∀ t, SiteFactorization C t} (SL : ∀ t, LabelledProd.SiteLines (F t))
    (t : Fin S.types) (a b : Fin (LabelledProd.lineDim SL t)) :
    ∃ (c : ℂ) (k : Fin (LabelledProd.lineDim SL t)),
      LabelledProd.lineU SL t a * LabelledProd.lineU SL t b = c • LabelledProd.lineU SL t k := by
  obtain ⟨c, hc⟩ := LabelledProd.prodU_law (SL t).B (F t).supercommute
    ((Fintype.equivFin _).symm a) ((Fintype.equivFin _).symm b)
  refine ⟨c, Fintype.equivFin _ ((Fintype.equivFin _).symm a + (Fintype.equivFin _).symm b), ?_⟩
  simp only [LabelledProd.lineU, Equiv.symm_apply_apply]
  exact hc

/-- One of the site lines is the identity. -/
theorem lineU_one {F : ∀ t, SiteFactorization C t} (SL : ∀ t, LabelledProd.SiteLines (F t))
    (t : Fin S.types) : ∃ a : Fin (LabelledProd.lineDim SL t), LabelledProd.lineU SL t a = 1 :=
  ⟨Fintype.equivFin _ 0, by
    simp only [LabelledProd.lineU, Equiv.symm_apply_apply]
    exact LabelledProd.prod_eq_one _ _ fun i => ((SL t).B i).unit⟩

/-- Each factor basis element of a site is one of the labelled lines. -/
theorem factorLine_mem {F : ∀ t, SiteFactorization C t} (SL : ∀ t, LabelledProd.SiteLines (F t))
    (t : Fin S.types) (i : Fin (F t).m) (b : ((SL t).B i).D) :
    ((SL t).B i).u b ∈ Set.range (LabelledProd.lineU SL t) :=
  ⟨Fintype.equivFin _ (Pi.single i b), by
    simp only [LabelledProd.lineU, Equiv.symm_apply_apply]
    exact LabelledProd.prodU_single (SL t).B i b⟩

/-- **Every labelled factor of a block word lies in the span of the graded products of the
lines.** -/
theorem factor_le_lineSpan (F : ∀ t, SiteFactorization C t) (SL : ∀ t, LabelledProd.SiteLines (F t))
    (w : List (Fin S.types))
    (hw : ∀ t ∈ w, GoodLines (LabelledProd.lineDim SL) (LabelledProd.lineU SL) C
      (LabelledProd.lineDeg SL) t)
    (s : Fin (wordFact F w).m) (hs : Wlab F w s) :
    ∀ x ∈ ((wordFact F w).factor s).carrier,
      x ∈ lineSpan (LabelledProd.lineDim SL) (LabelledProd.lineU SL) (LabelledProd.lineDeg SL) w := by
  obtain ⟨⟨p, i⟩, hsq⟩ : ∃ q, slotEquiv F w s = q := ⟨_, rfl⟩
  have hlab : HasLineCode C w[p] ((F w[p]).factor i) := by
    have : Labelled F w (slotEquiv F w s) := hs
    rw [hsq] at this
    exact this
  intro x hx
  obtain ⟨y, hy, rfl⟩ := (mem_factor_iff F w s hsq x).1 hx
  have hy' : y ∈ Submodule.span ℂ (Set.range ((SL w[p]).B i).u) := by
    rw [(SL w[p]).span i hlab]; exact hy
  clear hy hx
  induction hy' using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨b, rfl⟩ := hy
    obtain ⟨a, ha⟩ := factorLine_mem SL w[p] i b
    rw [← ha]
    exact embedAt_mem_lineSpan C _ _ _ (lineU_one SL) w hw p a
  | zero =>
    have := embedAt_smul w p 0 0
    rw [zero_smul, zero_smul] at this
    rw [this]; exact Submodule.zero_mem _
  | add y z _ _ hy hz => rw [embedAt_add]; exact Submodule.add_mem _ hy hz
  | smul c y _ hy => rw [embedAt_smul]; exact Submodule.smul_mem _ c hy

end Sites

end PairWord

end SymPlGH.Evaluation.Odd.Overlap
