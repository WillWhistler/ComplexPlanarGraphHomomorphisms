module

public import SymPlGH.Paper.OddMomentCertificateCalcFront

/-!
# Lemma 43.2, step "Appending a wire": appending maps `ctx` into `ctx`

Section 43.2, proof of Lemma 43.2: for every `h` in `ctx(R_i U, R_{i'} U')` and every wire `L`, the map
`app_{i'U'}(L) (h ⊗ 1_L) app_{iU}(L)^*` lies in `ctx`, part by part (`Calc.ct_app`). For a remainder
`L = R_l` the map `h` is written as `(b ⊗ 1)(1_{R_i} ⊗ f)`: for `b ⊗ 1_{U'}` the passage of `U'` cancels and
what is left is (H3) for `b`, juxtaposed with `1_{U'}` (`Calc.ct_app_bm`); for `1_{R_i} ⊗ f` it is
`c_{U',l}(f ⊗ 1)c_{U,l}^*` (`Calc.ct_RLm`), after the second operation on the front (`Calc.ct_app_f`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.OddMomentCertificate

open SymPlGH.Decision.Compile
open scoped BigOperators

theorem bmc_cancel (q r u p bb : ℕ) (BM CU : FM) (hCU : fmul (r * u) (u * r) (r * u) CU (fadj (r * u) (u * r) CU) = fid (r * u)) :
    fmul (q * (r * u)) (q * (u * r)) (p * (bb * (r * u))) (fkron q q (r * u) (u * r) (fid q) CU)
      (fmul (q * (u * r)) (p * (bb * (u * r))) (p * (bb * (r * u)))
        (fkron (q * u) (p * (bb * u)) r r (fkron q (p * bb) u u BM (fid u)) (fid r))
        (fkron p p (bb * (u * r)) (bb * (r * u)) (fid p) (fkron bb bb (u * r) (r * u) (fid bb) (fadj (r * u) (u * r) CU)))) =
    fkron q (p * bb) (r * u) (r * u) BM (fid (r * u)) := by
  rw [← fkron_assoc_g (R := u * r) (C' := u * r) (P := q * u) (Q := p * (bb * u)) rfl rfl rfl (by ring), fkron_fid,
    fkron_assoc_h (R := bb * (u * r)) (C' := bb * (r * u)) rfl rfl, fkron_fid,
    fmul_fkron_g (by ring) (by ring) (by ring) rfl rfl, fmul_fid_lh rfl rfl, fmul_fid_rh rfl rfl,
    fmul_fkron_g (by ring) (by ring) (by ring) rfl rfl, fmul_fid_lh rfl rfl, fmul_fbox_r' rfl, hCU,
    fbox_fbox, fkron_fbox_left]

theorem bmc_l (a a2 u q r p bb k E : ℕ) (E' CU BM Ee CB : FM)
    (hCU : fmul (r * u) (u * r) (r * u) CU (fadj (r * u) (u * r) CU) = fid (r * u)) :
    fmul (a * (a2 * u)) (q * (u * r)) (k * (E * (bb * u)))
      (fmul (a * (a2 * u)) (q * (r * u)) (q * (u * r)) (fkron (a * a2) (q * r) u u E' (fid u))
        (fkron q q (r * u) (u * r) (fid q) CU))
      (fmul (q * (u * r)) (p * (bb * (u * r))) (k * (E * (bb * u)))
        (fkron (q * u) (p * (bb * u)) r r (fkron q (p * bb) u u BM (fid u)) (fid r))
        (fadj (k * (E * (bb * u))) (p * (bb * (u * r)))
          (fmul (k * (E * (bb * u))) (p * (r * (bb * u))) (p * (bb * (u * r)))
            (fkron (k * E) (p * r) (bb * u) (bb * u) Ee (fid (bb * u)))
            (fkron p p (r * (bb * u)) (bb * (u * r)) (fid p)
              (fmul (r * (bb * u)) (bb * (r * u)) (bb * (u * r)) (fkron (r * bb) (bb * r) u u CB (fid u))
                (fkron bb bb (r * u) (u * r) (fid bb) CU)))))) =
    fmul (a * (a2 * u)) (q * (r * u)) (k * (E * (bb * u))) (fkron (a * a2) (q * r) u u E' (fid u))
      (fmul (q * (r * u)) (p * (bb * (r * u))) (k * (E * (bb * u))) (fkron q (p * bb) (r * u) (r * u) BM (fid (r * u)))
        (fmul (p * (bb * (r * u))) (p * (r * (bb * u))) (k * (E * (bb * u)))
          (fkron p p (bb * (r * u)) (r * (bb * u)) (fid p) (fkron (bb * r) (r * bb) u u (fadj (r * bb) (bb * r) CB) (fid u)))
          (fkron (p * r) (k * E) (bb * u) (bb * u) (fadj (k * E) (p * r) Ee) (fid (bb * u))))) := by
  rw [fadj_fmul (k * (E * (bb * u))) (p * (r * (bb * u))) (p * (bb * (u * r))),
    fadj_fkron_h (R := k * (E * (bb * u))) (Cc := p * (r * (bb * u))) (r₁ := k * E) (by ring) (by ring), fadj_fid,
    fadj_fkron p p (r * (bb * u)) (bb * (u * r)), fadj_fid,
    fadj_fmul (r * (bb * u)) (bb * (r * u)) (bb * (u * r)), fadj_fkron bb bb (r * u) (u * r), fadj_fid,
    fadj_fkron_h (R := r * (bb * u)) (Cc := bb * (r * u)) (r₁ := r * bb) (by ring) (by ring), fadj_fid,
    fid_kron_fmul,
    fmul_assoc (p * (bb * (u * r))) (p * (bb * (r * u))) (p * (r * (bb * u))) (k * (E * (bb * u))),
    ← fmul_assoc (q * (u * r)) (p * (bb * (u * r))) (p * (bb * (r * u))) (k * (E * (bb * u))),
    fmul_assoc (a * (a2 * u)) (q * (r * u)) (q * (u * r)) (k * (E * (bb * u))),
    ← fmul_assoc (q * (r * u)) (q * (u * r)) (p * (bb * (r * u))) (k * (E * (bb * u))),
    bmc_cancel q r u p bb BM CU hCU]

theorem bmc_r (a a2 u q r p bb k E : ℕ) (E' BM Ee CB : FM) :
    fkron (a * a2) (k * (E * bb)) u u
      (fmul (a * a2) (q * r) (k * (E * bb)) E'
        (fmul (q * r) (p * (bb * r)) (k * (E * bb)) (fkron q (p * bb) r r BM (fid r))
          (fadj (k * (E * bb)) (p * (bb * r))
            (fmul (k * (E * bb)) (p * (r * bb)) (p * (bb * r)) (fkron (k * E) (p * r) bb bb Ee (fid bb))
              (fkron p p (r * bb) (bb * r) (fid p) CB)))))
      (fid u) =
    fmul (a * (a2 * u)) (q * (r * u)) (k * (E * (bb * u))) (fkron (a * a2) (q * r) u u E' (fid u))
      (fmul (q * (r * u)) (p * (bb * (r * u))) (k * (E * (bb * u))) (fkron q (p * bb) (r * u) (r * u) BM (fid (r * u)))
        (fmul (p * (bb * (r * u))) (p * (r * (bb * u))) (k * (E * (bb * u)))
          (fkron p p (bb * (r * u)) (r * (bb * u)) (fid p) (fkron (bb * r) (r * bb) u u (fadj (r * bb) (bb * r) CB) (fid u)))
          (fkron (p * r) (k * E) (bb * u) (bb * u) (fadj (k * E) (p * r) Ee) (fid (bb * u))))) := by
  rw [fadj_fmul, fadj_fkron p p (r * bb) (bb * r), fadj_fid,
    fadj_fkron_h (R := k * (E * bb)) (Cc := p * (r * bb)) (r₁ := k * E) (by ring) (by ring), fadj_fid,
    fmul_kron_fid, fmul_kron_fid, fmul_kron_fid]
  simp only [Nat.mul_assoc]
  rw [← fkron_assoc_g (a := q) (b := p * bb) (c := r) (d := r) (R := r * u) (C' := r * u) (P := q * r)
      (Q := p * (bb * r)) rfl rfl rfl (by ring),
    ← fkron_assoc_g (a := p) (b := p) (c := bb * r) (d := r * bb) (R := bb * (r * u)) (C' := r * (bb * u))
      (by ring) (by ring) rfl rfl,
    ← fkron_assoc_g (a := p * r) (b := k * E) (c := bb) (d := bb) (R := bb * u) (C' := bb * u) rfl rfl (by ring)
      (by ring), fkron_fid, fkron_fid]

namespace Calc

variable {K : Calc}

theorem ct_app_bm (hX : K.ExRel) (hR : K.RemRel) (h3 : K.H3) {b : Option ℕ × List Bool × Option ℕ × FM} (hb : b ∈ K.lmaps)
    {l : ℕ} (hl : l < K.nRem) (U' : List Bool) {e e' : Std × FM} (he : e ∈ K.cmpW b.1 (.rem l))
    (he' : e' ∈ K.cmpW b.2.2.1 (.rem l)) :
    K.APm (b.1, b.2.1 ++ U') (b.2.2.1, U') (.rem l) (K.apP (b.1, b.2.1 ++ U') (.rem l) e)
      (K.apP (b.2.2.1, U') (.rem l) e')
      (K.J (rl b.1 ++ ux b.2.1) (rl b.2.2.1) (ux U') (ux U') b.2.2.2 (K.I (ux U'))) ∈
      K.CT (e.1.1, e.1.2 ++ (b.2.1 ++ U')) (e'.1.1, e'.1.2 ++ U') := by
  have hg : ((b.1, b.2.1), (b.2.2.1, ([] : List Bool)), b.2.2.2) ∈
      (K.lmaps.map fun b => ((b.1, b.2.1), (b.2.2.1, ([] : List Bool)), b.2.2.2)) ++
        K.symGens0.map (fun t => (((none : Option ℕ), t.1), ((none : Option ℕ), t.2.1), t.2.2)) :=
    List.mem_append_left _ (List.mem_map.2 ⟨b, hb, rfl⟩)
  have key := (h3 _ hg).2 l hl _ (by rw [app_eq]; exact List.mem_map.2 ⟨e, he, rfl⟩) _
    (by rw [app_eq]; exact List.mem_map.2 ⟨e', he', rfl⟩)
  rw [ctx_eq hX (K.symChecks hX)] at key
  have T := ct_rjux U' key
  dsimp only [apP] at T
  rw [List.append_nil, List.append_assoc] at T
  convert T using 1
  have hCU := cL_coiso hX hR hl U'
  unfold APm apP J I
  rw [cfront_append, show K.cfront (Lt.rem l) [] = fid (K.remDim l) by simp [cfront, one, sz_single, ldim]]
  unfold C J I A cL at *
  simp only [Prod.mk.eta, ssz_eq, xsz_eq, ux_append, ux_nil, List.append_nil, sz_append, sz_single,
    sz_cons, sz_nil, ldim, Nat.mul_assoc, Nat.mul_one, Nat.one_mul, fkron_fid1_r', fkron_fid] at hCU ⊢
  fm_norm
  exact (bmc_l _ _ _ _ _ _ _ _ _ _ _ _ _ _ hCU).trans (bmc_r _ _ _ _ _ _ _ _ _ _ _ _ _).symm

theorem ct_app_f (hW : K.WF) (hX : K.ExRel) (hR : K.RemRel) (h1 : K.H1) (h2 : K.H2) (h3 : K.H3) {i : Option ℕ}
    (hi : K.VStd (i, [])) {l : ℕ} (hl : l < K.nRem) {U V : List Bool} {f : FM} (hf : K.GenX U V f) :
    ∀ a ∈ K.app (i, U) (.rem l), ∀ a'' ∈ K.app (i, V) (.rem l),
      K.APm (i, U) (i, V) (.rem l) a a'' (K.J (rl i) (rl i) (ux U) (ux V) (K.I (rl i)) f) ∈ K.CT a.1 a''.1 := by
  intro a ha a'' ha''
  cases i with
  | none =>
    rw [app_none, List.mem_singleton] at ha ha''
    subst ha ha''
    rw [APm_none]
    exact ct_RLm hX h1 hR h2 h3 hl hf
  | some j =>
    rw [app_eq, List.mem_map] at ha ha''
    obtain ⟨e, he, rfl⟩ := ha
    obtain ⟨e'', he'', rfl⟩ := ha''
    rw [APm_some]
    exact ct_FO2 hW hR hX h1 h2 (hi j rfl) hl he he'' (ct_RLm hX h1 hR h2 h3 hl hf)

theorem APm_zero (p p' : Std) (L : Lt) (a a' : Std × FM) : K.APm p p' L a a' 0 = 0 := by
  unfold APm; simp only [fkron_zero_left, fmul_zero_left, fmul_zero_right]

theorem APm_add (p p' : Std) (L : Lt) (a a' : Std × FM) (x y : FM) :
    K.APm p p' L a a' (x + y) = K.APm p p' L a a' x + K.APm p p' L a a' y := by
  unfold APm; simp only [fkron_add_left, fmul_add_left, fmul_add_right]

theorem APm_smul (p p' : Std) (L : Lt) (a a' : Std × FM) (c : ℂ) (x : FM) :
    K.APm p p' L a a' (c • x) = c • K.APm p p' L a a' x := by
  unfold APm; simp only [fkron_smul_left, fmul_smul_left, fmul_smul_right]

/-- **Appending a wire maps `ctx` into `ctx`.** -/
theorem ct_app (hX : K.ExRel) (hW : K.WF) (hR : K.RemRel) (h1 : K.H1) (h2 : K.H2) (h3 : K.H3)
    {i i' : Option ℕ} {U U' : List Bool} (hi : K.VStd (i, [])) (hi' : K.VStd (i', [])) {L : Lt} (hL : K.VLt L)
    {h : FM} (hh : h ∈ K.CT (i, U) (i', U')) :
    ∀ a ∈ K.app (i, U) L, ∀ a' ∈ K.app (i', U') L,
      fmul (K.ssz a'.1) (K.ssz (i', U') * K.ldim L) (K.ssz a.1) a'.2
        (fmul (K.ssz (i', U') * K.ldim L) (K.ssz (i, U) * K.ldim L) (K.ssz a.1)
          (fkron (K.ssz (i', U')) (K.ssz (i, U)) (K.ldim L) (K.ldim L) h (fid (K.ldim L)))
          (fadj (K.ssz a.1) (K.ssz (i, U) * K.ldim L) a.2)) ∈ K.CT a.1 a'.1 := by
  cases L with
  | ex b =>
    intro a ha a' ha'
    rw [app_ex, List.mem_singleton] at ha ha'
    subst ha ha'
    exact ct_app_ex hX h1 hR hi hi' b hh
  | rem l =>
    have hl : l < K.nRem := hL
    show ∀ a ∈ K.app (i, U) (.rem l), ∀ a' ∈ K.app (i', U') (.rem l), K.APm (i, U) (i', U') (.rem l) a a' h ∈ K.CT a.1 a'.1
    induction hh using Submodule.span_induction with
    | mem h hm =>
      obtain ⟨b, hb, e1, e2, f, hf, rfl⟩ := hm
      dsimp only at e1 e2
      subst e1 e2
      intro a ha a' ha'
      have e : K.term b.1 b.2.2.1 U U' b.2.1 b.2.2.2 f = fmul (K.ssz (b.2.2.1, U')) (K.ssz (b.1, b.2.1 ++ U'))
          (K.ssz (b.1, U)) (K.J (rl b.1 ++ ux b.2.1) (rl b.2.2.1) (ux U') (ux U') b.2.2.2 (K.I (ux U')))
          (K.J (rl b.1) (rl b.1) (ux U) (ux (b.2.1 ++ U')) (K.I (rl b.1)) f) := rfl
      rw [e, APm_comp (q := (b.1, b.2.1 ++ U')) (app_iso hX hR hi (L := .rem l) hl)]
      refine list_sum_mem fun x hx => ?_
      obtain ⟨a'', ha'', rfl⟩ := List.mem_map.1 hx
      have hf' := ct_app_f hW hX hR h1 h2 h3 hi hl hf a ha a'' ha''
      have hb' : K.APm (b.1, b.2.1 ++ U') (b.2.2.1, U') (.rem l) a'' a'
          (K.J (rl b.1 ++ ux b.2.1) (rl b.2.2.1) (ux U') (ux U') b.2.2.2 (K.I (ux U'))) ∈ K.CT a''.1 a'.1 := by
        rw [app_eq, List.mem_map] at ha'' ha'
        obtain ⟨e, he, rfl⟩ := ha''
        obtain ⟨e', he', rfl⟩ := ha'
        exact ct_app_bm hX hR h3 hb hl U' he he'
      exact ct_comp (i := a.1.1) (U := a.1.2) (i' := a''.1.1) (U' := a''.1.2) (i'' := a'.1.1) (U'' := a'.1.2)
        hX h1 hf' hb'
    | zero => intro a _ a' _; rw [APm_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy =>
      intro a ha a' ha'; rw [APm_add]; exact Submodule.add_mem _ (hx a ha a' ha') (hy a ha a' ha')
    | smul c x _ hx => intro a ha a' ha'; rw [APm_smul]; exact Submodule.smul_mem _ c (hx a ha a' ha')

end Calc

end SymPlGH.Paper.OddMomentCertificate
