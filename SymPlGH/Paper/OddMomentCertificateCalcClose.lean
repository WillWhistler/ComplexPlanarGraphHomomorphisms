module

public import SymPlGH.Paper.OddMomentCertificateCalcCtx
public import SymPlGH.Paper.OddMomentCertificateCalcSym

@[expose] public section

attribute [local simp] Function.swap

/-!
# The spaces `ctx` are closed under composition, adjoints and juxtaposition on the right

Section 43.2, proof of Lemma 43.2, first step: "The spaces `ctx` are closed under composition and
adjoints, and under juxtaposition with the identity of a string of exchangeable wires on the right."
-/

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.OddMomentCertificate

open SymPlGH.Decision.Compile
open scoped BigOperators

/-! ### Flat matrices with dimensions given up to equality -/

theorem fmul_fkron_h {R N Cc r₁ n₁ c₁ r₂ n₂ c₂ : ℕ} (h1 : R = r₁ * r₂) (h2 : N = n₁ * n₂) (h3 : Cc = c₁ * c₂)
    (A B Cm D : FM) : fmul R N Cc (fkron r₁ n₁ r₂ n₂ A B) (fkron n₁ c₁ n₂ c₂ Cm D) =
      fkron r₁ c₁ r₂ c₂ (fmul r₁ n₁ c₁ A Cm) (fmul r₂ n₂ c₂ B D) := by
  subst h1 h2 h3; exact fmul_fkron _ _ _ _ _ _ _ _ _ _

theorem fmul_fkron_g {R N Cc r₁ n₁ c₁ r₂ n₂ c₂ n₁' n₂' : ℕ} (h1 : R = r₁ * r₂) (h2 : N = n₁ * n₂)
    (h3 : Cc = c₁ * c₂) (h4 : n₁' = n₁) (h5 : n₂' = n₂) (A B Cm D : FM) :
    fmul R N Cc (fkron r₁ n₁ r₂ n₂ A B) (fkron n₁' c₁ n₂' c₂ Cm D) =
      fkron r₁ c₁ r₂ c₂ (fmul r₁ n₁ c₁ A Cm) (fmul r₂ n₂ c₂ B D) := by
  subst h1 h2 h3 h4 h5; exact fmul_fkron _ _ _ _ _ _ _ _ _ _

theorem fmul_assoc_h {r n c m r' n' : ℕ} (h1 : r = r') (h2 : n = n') (A B Cm : FM) :
    fmul r n c (fmul r' m n' A B) Cm = fmul r m c A (fmul m n c B Cm) := by
  subst h1 h2; exact fmul_assoc _ _ _ _ _ _ _

theorem fkron_assoc_h {r₁ c₁ r₂ c₂ r₃ c₃ R C' : ℕ} (h1 : R = r₂ * r₃) (h2 : C' = c₂ * c₃) (A B Cm : FM) :
    fkron r₁ c₁ R C' A (fkron r₂ c₂ r₃ c₃ B Cm) = fkron (r₁ * r₂) (c₁ * c₂) r₃ c₃ (fkron r₁ c₁ r₂ c₂ A B) Cm := by
  subst h1 h2; exact fkron_assoc _ _ _ _ _ _ _ _ _

theorem fkron_id_assoc {P r₁ r₂ r₃ c₃ : ℕ} (h : P = r₁ * r₂) (Cm : FM) :
    fkron P P r₃ c₃ (fkron r₁ r₁ r₂ r₂ (fid r₁) (fid r₂)) Cm =
      fkron r₁ r₁ (r₂ * r₃) (r₂ * c₃) (fid r₁) (fkron r₂ r₂ r₃ c₃ (fid r₂) Cm) := by
  subst h; exact (fkron_assoc _ _ _ _ _ _ _ _ _).symm

theorem fadj_fkron_h {R Cc r₁ c₁ r₂ c₂ : ℕ} (h1 : R = r₁ * r₂) (h2 : Cc = c₁ * c₂) (A B : FM) :
    fadj R Cc (fkron r₁ c₁ r₂ c₂ A B) = fkron c₁ r₁ c₂ r₂ (fadj r₁ c₁ A) (fadj r₂ c₂ B) := by
  subst h1 h2; exact fadj_fkron _ _ _ _ _ _

theorem fid_split {n a b : ℕ} (h : n = a * b) : fid n = fkron a a b b (fid a) (fid b) := by
  subst h; exact (fkron_fid a b).symm

theorem fmul_fid_lh {r n c m : ℕ} (h1 : r = m) (h2 : n = m) (A : FM) : fmul r n c (fid m) A = fbox r c A := by
  subst h1 h2
  rw [← fmul_fbox_right, fmul_fid_left (boxed_fbox _ _ _)]

theorem fmul_fid_rh {r n c m : ℕ} (h1 : n = m) (h2 : c = m) (A : FM) : fmul r n c A (fid m) = fbox r c A := by
  subst h1 h2
  rw [← fmul_fbox_left, fmul_fid_right (boxed_fbox _ _ _)]

theorem fbox_fkron_h {r c r₁ c₁ r₂ c₂ : ℕ} (h1 : r = r₁ * r₂) (h2 : c = c₁ * c₂) (A B : FM) :
    fbox r c (fkron r₁ c₁ r₂ c₂ A B) = fkron r₁ c₁ r₂ c₂ A B := by
  subst h1 h2; exact fbox_of_boxed (boxed_fkron _ _ _ _ _ _)

theorem fbox_fmul_h {r c r' c' n : ℕ} (h1 : r = r') (h2 : c = c') (A B : FM) :
    fbox r c (fmul r' n c' A B) = fmul r' n c' A B := by
  subst h1 h2; exact fbox_of_boxed (boxed_fmul _ _ _ _ _)

theorem fkron_split_l {r c r' c' : ℕ} (A B : FM) :
    fkron r c r' c' A B = fmul (r * r') (c * r') (c * c') (fkron r c r' r' A (fid r')) (fkron c c r' c' (fid c) B) := by
  rw [fmul_fkron, fmul_fid_rh rfl rfl, fmul_fid_lh rfl rfl, fkron_fbox_left, fkron_fbox_right]

namespace Calc

variable (K : Calc)

/-- The span of the generating members of `ctx`. -/
abbrev CT (p p' : Std) : Submodule ℂ FM := Submodule.span ℂ (K.TS p p')

variable {K}

theorem genX_append_assoc {U A B C : List Bool} {f : FM} (h : K.GenX U ((A ++ B) ++ C) f) :
    K.GenX U (A ++ (B ++ C)) f := by rwa [List.append_assoc] at h

theorem genX_append_assoc' {U A B C : List Bool} {f : FM} (h : K.GenX U (A ++ (B ++ C)) f) :
    K.GenX U ((A ++ B) ++ C) f := by rwa [List.append_assoc]

/-- **Juxtaposition on the right.** -/
theorem ct_rjux {i i' : Option ℕ} {U U' : List Bool} (W : List Bool) {h : FM} (hh : h ∈ K.CT (i, U) (i', U')) :
    K.J (rl i ++ ux U) (rl i' ++ ux U') (ux W) (ux W) h (K.I (ux W)) ∈ K.CT (i, U ++ W) (i', U' ++ W) := by
  induction hh using Submodule.span_induction with
  | mem h hm =>
    obtain ⟨b, hb, h1, h2, f, hf, rfl⟩ := hm
    refine Submodule.subset_span ⟨b, hb, h1, h2, _, genX_append_assoc (GenX.jux hf (GenX.id W)), ?_⟩
    exact K.term_rjux i i' U U' b.2.1 W b.2.2.2 f
  | zero => simp only [J, fkron_zero_left]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => simp only [J, fkron_add_left] at hx hy ⊢; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => simp only [J, fkron_smul_left] at hx ⊢; exact Submodule.smul_mem _ a hx

/-- `1_{R_i} ⊗ f` lies in `ctx`. -/
theorem ct_id (hR : K.RemRel) {i : Option ℕ} (hi : K.VStd (i, [])) {U U' : List Bool} {f : FM}
    (hf : K.GenX U U' f) : K.J (rl i) (rl i) (ux U) (ux U') (K.I (rl i)) f ∈ K.CT (i, U) (i, U') := by
  refine Submodule.subset_span ⟨_, hR.ids i hi, rfl, rfl, f, by simpa using hf, ?_⟩
  show _ = K.C (rl i ++ ux U) (rl i ++ ux ([] ++ U')) (rl i ++ ux U')
    (K.J (rl i ++ ux []) (rl i) (ux U') (ux U') (K.I (rl i ++ ux [])) (K.I (ux U')))
    (K.J (rl i) (rl i) (ux U) (ux ([] ++ U')) (K.I (rl i)) f)
  simp only [ux_nil, List.append_nil, List.nil_append]
  rw [J_I, C_I_l (B_J _ _ _ _ _ _)]

/-- `b ⊗ 1_{U'}` lies in `ctx`. -/
theorem ct_bm {b : Option ℕ × List Bool × Option ℕ × FM} (hb : b ∈ K.lmaps) (U' : List Bool) :
    K.J (rl b.1 ++ ux b.2.1) (rl b.2.2.1) (ux U') (ux U') b.2.2.2 (K.I (ux U')) ∈
      K.CT (b.1, b.2.1 ++ U') (b.2.2.1, U') := by
  refine Submodule.subset_span ⟨b, hb, rfl, rfl, _, GenX.id (b.2.1 ++ U'), ?_⟩
  show _ = K.C _ _ _ _ (K.J (rl b.1) (rl b.1) (ux (b.2.1 ++ U')) (ux (b.2.1 ++ U')) (K.I (rl b.1)) (K.I (ux (b.2.1 ++ U'))))
  rw [J_I]
  dsimp only
  rw [C_I_r']
  unfold Bx
  exact (fbox_of_boxed ((B_J (K := K) (rl b.1 ++ ux b.2.1) (rl b.2.2.1) (ux U') (ux U') b.2.2.2 (K.I (ux U'))).mono
    (by sz_ring) (by sz_ring))).symm

/-- Precomposition of a member with `1_{R_i} ⊗ F`. -/
theorem term_precomp (i i' : Option ℕ) (U V U' B : List Bool) (bm g F : FM) :
    K.C (rl i ++ ux U) (rl i ++ ux V) (rl i' ++ ux U') (K.term i i' V U' B bm g)
      (K.J (rl i) (rl i) (ux U) (ux V) (K.I (rl i)) F) =
    K.term i i' U U' B bm (K.C (ux U) (ux V) (ux (B ++ U')) g F) := by
  unfold term
  rw [← C_assoc, J_C, C_I_l (B_I _)]

theorem ct_precomp {i i' : Option ℕ} {U V U' : List Bool} {h F : FM} (hh : h ∈ K.CT (i, V) (i', U'))
    (hF : K.GenX U V F) :
    K.C (rl i ++ ux U) (rl i ++ ux V) (rl i' ++ ux U') h (K.J (rl i) (rl i) (ux U) (ux V) (K.I (rl i)) F) ∈
      K.CT (i, U) (i', U') := by
  induction hh using Submodule.span_induction with
  | mem h hm =>
    obtain ⟨b, hb, h1, h2, g, hg, rfl⟩ := hm
    exact Submodule.subset_span ⟨b, hb, h1, h2, _, GenX.comp hF hg, (K.term_precomp _ _ _ _ _ _ _ _ _)⟩
  | zero => simp only [C, fmul_zero_left]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => simp only [C, fmul_add_left] at hx hy ⊢; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => simp only [C, fmul_smul_left] at hx ⊢; exact Submodule.smul_mem _ a hx

/-- `(1 ⊗ f)` after a member. -/
theorem term_postid (i i' : Option ℕ) (U U' V B : List Bool) (bm g f : FM) :
    K.C (rl i ++ ux U) (rl i' ++ ux U') (rl i' ++ ux V) (K.J (rl i') (rl i') (ux U') (ux V) (K.I (rl i')) f)
      (K.term i i' U U' B bm g) =
    K.term i i' U V B bm (K.C (ux U) (ux (B ++ U')) (ux (B ++ V)) (K.J (ux B) (ux B) (ux U') (ux V) (K.I (ux B)) f) g) := by
  unfold term C J I
  rw [← fmul_assoc, fmul_fkron_g (by sz_ring) (by sz_ring) (by sz_ring) rfl rfl, fmul_fid_lh rfl rfl,
    fmul_fid_rh rfl rfl, fkron_fbox_left, fkron_fbox_right, fkron_split_l,
    fmul_assoc_h (by sz_ring) (by sz_ring)]
  rw [fid_split (n := K.sz (rl i ++ ux B)) (a := K.sz (rl i)) (b := K.sz (ux B)) (by sz_ring),
    fkron_id_assoc (P := K.sz (rl i ++ ux B)) (r₁ := K.sz (rl i)) (r₂ := K.sz (ux B)) (by sz_ring),
    fmul_fkron_g (by sz_ring) (by sz_ring) (by sz_ring) rfl (by sz_ring), fmul_fid_lh rfl rfl, fbox_fid' rfl rfl]
  simp only [sz_append, ux_append, Nat.mul_assoc]

theorem ct_postid {i i' : Option ℕ} {U U' V : List Bool} {h f : FM} (hh : h ∈ K.CT (i, U) (i', U'))
    (hf : K.GenX U' V f) :
    K.C (rl i ++ ux U) (rl i' ++ ux U') (rl i' ++ ux V) (K.J (rl i') (rl i') (ux U') (ux V) (K.I (rl i')) f) h ∈
      K.CT (i, U) (i', V) := by
  induction hh using Submodule.span_induction with
  | mem h hm =>
    obtain ⟨b, hb, h1, h2, g, hg, rfl⟩ := hm
    refine Submodule.subset_span ⟨b, hb, h1, h2, _, GenX.comp hg (GenX.jux (GenX.id b.2.1) hf), ?_⟩
    dsimp only at h1 h2 ⊢
    rw [← h2]
    exact K.term_postid i b.2.2.1 U U' V b.2.1 b.2.2.2 g f
  | zero => simp only [C, fmul_zero_right]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => simp only [C, fmul_add_right] at hx hy ⊢; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => simp only [C, fmul_smul_right] at hx ⊢; exact Submodule.smul_mem _ a hx

/-- `(b' ⊗ 1)` after a member. -/
theorem term_postbm (i i' i'' : Option ℕ) (U U'' B B' : List Bool) (bm bm' g : FM) :
    K.C (rl i ++ ux U) (rl i' ++ ux (B' ++ U'')) (rl i'' ++ ux U'')
      (K.J (rl i' ++ ux B') (rl i'') (ux U'') (ux U'') bm' (K.I (ux U''))) (K.term i i' U (B' ++ U'') B bm g) =
    K.C (rl i ++ ux U) (rl i ++ ux ((B ++ B') ++ U'')) (rl i'' ++ ux ([] ++ U''))
      (K.J (rl i ++ ux (B ++ B')) (rl i'' ++ ux []) (ux U'') (ux U'')
        (K.C (rl i ++ ux (B ++ B')) (rl i' ++ ux B') (rl i'') bm'
          (K.J (rl i ++ ux B) (rl i') (ux B') (ux B') bm (K.I (ux B')))) (K.I (ux U'')))
      (K.J (rl i) (rl i) (ux U) (ux ((B ++ B') ++ U'')) (K.I (rl i)) g) := by
  unfold term C J I
  rw [← fmul_assoc, fid_split (n := K.sz (ux (B' ++ U''))) (a := K.sz (ux B')) (b := K.sz (ux U'')) (by sz_ring),
    fkron_assoc_h (R := K.sz (ux (B' ++ U''))) (C' := K.sz (ux (B' ++ U''))) (r₂ := K.sz (ux B'))
      (c₂ := K.sz (ux B')) (r₃ := K.sz (ux U'')) (c₃ := K.sz (ux U'')) (by sz_ring) (by sz_ring),
    fmul_fkron_g (by sz_ring) (by sz_ring) (by sz_ring) (by sz_ring) rfl,
    fmul_fid_lh rfl rfl, fbox_fid' rfl rfl]
  simp only [sz_append, ux_append, ux_nil, List.append_nil, List.nil_append, sz_nil, Nat.mul_one, Nat.mul_assoc]

theorem ct_H1 (hX : K.ExRel) (h1 : K.H1) {b b' : Option ℕ × List Bool × Option ℕ × FM} (hb : b ∈ K.lmaps)
    (hb' : b' ∈ K.lmaps) (he : b'.1 = b.2.2.1) :
    K.C (rl b.1 ++ ux (b.2.1 ++ b'.2.1)) (rl b'.1 ++ ux b'.2.1) (rl b'.2.2.1) b'.2.2.2
      (K.J (rl b.1 ++ ux b.2.1) (rl b.2.2.1) (ux b'.2.1) (ux b'.2.1) b.2.2.2 (K.I (ux b'.2.1))) ∈
      K.CT (b.1, b.2.1 ++ b'.2.1) (b'.2.2.1, []) := by
  have h := h1.2 b hb b' hb' he
  rw [ctx_eq hX (K.symChecks hX)] at h
  convert h using 1
  simp only [cp, jxR, jx, one, C, J, I, stdL_eq, ux, List.map_nil, List.append_nil]

theorem ct_H1adj (hX : K.ExRel) (h1 : K.H1) {b : Option ℕ × List Bool × Option ℕ × FM} (hb : b ∈ K.lmaps) :
    K.A (rl b.1 ++ ux b.2.1) (rl b.2.2.1) b.2.2.2 ∈ K.CT (b.2.2.1, []) (b.1, b.2.1) := by
  have h := h1.1 b hb
  rw [ctx_eq hX (K.symChecks hX)] at h
  convert h using 1
  simp only [ad, A, stdL_eq, ux, List.map_nil, List.append_nil]

theorem ct_postbm (hX : K.ExRel) (h1 : K.H1) {i : Option ℕ} {U U'' : List Bool}
    {b' : Option ℕ × List Bool × Option ℕ × FM} (hb' : b' ∈ K.lmaps) {h : FM}
    (hh : h ∈ K.CT (i, U) (b'.1, b'.2.1 ++ U'')) :
    K.C (rl i ++ ux U) (rl b'.1 ++ ux (b'.2.1 ++ U'')) (rl b'.2.2.1 ++ ux U'')
      (K.J (rl b'.1 ++ ux b'.2.1) (rl b'.2.2.1) (ux U'') (ux U'') b'.2.2.2 (K.I (ux U''))) h ∈
      K.CT (i, U) (b'.2.2.1, U'') := by
  induction hh using Submodule.span_induction with
  | mem h hm =>
    obtain ⟨b, hb, e1, e2, g, hg, rfl⟩ := hm
    dsimp only at e1 e2 ⊢
    subst e1
    have hk := ct_rjux U'' (ct_H1 hX h1 hb hb' e2.symm)
    rw [← e2] at hk
    have hp := ct_precomp hk (genX_append_assoc' hg)
    rw [← e2, term_postbm]
    rw [List.nil_append] at hp ⊢
    exact hp
  | zero => simp only [C, fmul_zero_right]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => simp only [C, fmul_add_right] at hx hy ⊢; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => simp only [C, fmul_smul_right] at hx ⊢; exact Submodule.smul_mem _ a hx

/-- **`ctx` is closed under composition.** -/
theorem ct_comp (hX : K.ExRel) (h1 : K.H1) {i i' i'' : Option ℕ} {U U' U'' : List Bool} {h h' : FM}
    (hh : h ∈ K.CT (i, U) (i', U')) (hh' : h' ∈ K.CT (i', U') (i'', U'')) :
    K.C (rl i ++ ux U) (rl i' ++ ux U') (rl i'' ++ ux U'') h' h ∈ K.CT (i, U) (i'', U'') := by
  induction hh' using Submodule.span_induction with
  | mem h' hm =>
    obtain ⟨b', hb', e1, e2, f', hf', rfl⟩ := hm
    dsimp only at e1 e2 ⊢
    subst e1 e2
    unfold term
    rw [← C_assoc]
    exact ct_postbm hX h1 hb' (ct_postid hh hf')
  | zero => simp only [C, fmul_zero_left]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => simp only [C, fmul_add_left] at hx hy ⊢; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => simp only [C, fmul_smul_left] at hx ⊢; exact Submodule.smul_mem _ a hx

theorem term_adj (i i' : Option ℕ) (U U' B : List Bool) (bm f : FM) :
    K.A (rl i ++ ux U) (rl i' ++ ux U') (K.term i i' U U' B bm f) =
    K.C (rl i' ++ ux U') (rl i ++ ux (B ++ U')) (rl i ++ ux U)
      (K.J (rl i) (rl i) (ux (B ++ U')) (ux U) (K.I (rl i)) (K.A (ux U) (ux (B ++ U')) f))
      (K.J (rl i') (rl i ++ ux B) (ux U') (ux U') (K.A (rl i ++ ux B) (rl i') bm) (K.I (ux U'))) := by
  unfold term
  rw [A_C, A_J, A_I]
  congr 1
  unfold A J I
  rw [fadj_fkron_h (by sz_ring) (by sz_ring), fadj_fid]

/-- **`ctx` is closed under adjoints.** -/
theorem ct_adj (hX : K.ExRel) (h1 : K.H1) {i i' : Option ℕ} {U U' : List Bool} {h : FM}
    (hh : h ∈ K.CT (i, U) (i', U')) : K.A (rl i ++ ux U) (rl i' ++ ux U') h ∈ K.CT (i', U') (i, U) := by
  induction hh using Submodule.span_induction with
  | mem h hm =>
    obtain ⟨b, hb, e1, e2, f, hf, rfl⟩ := hm
    dsimp only at e1 e2 ⊢
    subst e1 e2
    rw [term_adj]
    have hk := ct_rjux U' (ct_H1adj hX h1 hb)
    rw [ux_nil, List.append_nil, List.nil_append] at hk
    exact ct_postid hk (GenX.adj hf)
  | zero => simp only [A, fadj_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => simp only [A, fadj_add] at hx hy ⊢; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => simp only [A, fadj_smul] at hx ⊢; exact Submodule.smul_mem _ _ hx

end Calc

end SymPlGH.Paper.OddMomentCertificate
