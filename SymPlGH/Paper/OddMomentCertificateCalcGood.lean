module

public import SymPlGH.Paper.OddMomentCertificateCalcGen

@[expose] public section

attribute [local simp] Function.swap

/-!
# Lemma 43.2 (the context lemma) in every left and right context

Section 43.2, proof of Lemma 43.2, step "Every context": for every generated map `f : X → Y` and every
standard string `p` in front, `enc_{p;Y} (1_p ⊗ f) enc_{p;X}^*` lies in `ctx` (`Calc.good_of_gen`). For a
generator this is the second part of (H2), the exchangeable wires of `p` having been carried through the
generator by the first part of (H2); a string behind is appended wire by wire; a string in front is a part
of an encoding; in a composite the encodings in the middle cancel.
-/

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.OddMomentCertificate

open SymPlGH.Decision.Compile
open scoped BigOperators

theorem conj_core (t t' s s' Q Q' l : ℕ) (A A' E E' M : FM) :
    fmul t' (Q' * l) t (fmul t' (s' * l) (Q' * l) A' (fkron s' Q' l l E' (fid l)))
      (fmul (Q' * l) (Q * l) t (fkron Q' Q l l M (fid l))
        (fadj t (Q * l) (fmul t (s * l) (Q * l) A (fkron s Q l l E (fid l))))) =
    fmul t' (s' * l) t A' (fmul (s' * l) (s * l) t
      (fkron s' s l l (fmul s' Q' s E' (fmul Q' Q s M (fadj s Q E))) (fid l)) (fadj t (s * l) A)) := by
  rw [fadj_fmul, fadj_fkron, fadj_fid, fmul_kron_fid, fmul_kron_fid]
  simp only [fmul_assoc]

theorem ljux_mid (s s' Q x' y' : ℕ) (E E' g : FM) :
    fmul (s' * y') (Q * y') (s * x') (fkron s' Q y' y' E' (fid y'))
      (fmul (Q * y') (Q * x') (s * x') (fkron Q Q y' x' (fid Q) g) (fkron Q s x' x' (fadj s Q E) (fid x'))) =
    fmul (s' * y') (s' * x') (s * x') (fkron s' s' y' x' (fid s') g)
      (fkron s' s x' x' (fmul s' Q s E' (fmul Q Q s (fid Q) (fadj s Q E))) (fid x')) := by
  rw [← fmul_assoc, fmul_fkron, fmul_fkron, fmul_fkron]
  fm_norm

theorem ljux_core (T T' s s' Q x' y' : ℕ) (A2 C2 E E' g : FM) :
    fmul T' (Q * y') T (fmul T' (s' * y') (Q * y') C2 (fkron s' Q y' y' E' (fid y')))
      (fmul (Q * y') (Q * x') T (fkron Q Q y' x' (fid Q) g)
        (fadj T (Q * x') (fmul T (s * x') (Q * x') A2 (fkron s Q x' x' E (fid x'))))) =
    fmul T' (s' * y') T C2 (fmul (s' * y') (s * x') T
      (fmul (s' * y') (s' * x') (s * x') (fkron s' s' y' x' (fid s') g)
        (fkron s' s x' x' (fmul s' Q s E' (fmul Q Q s (fid Q) (fadj s Q E))) (fid x')))
      (fadj T (s * x') A2)) := by
  rw [fadj_fmul, fadj_fkron, fadj_fid, fmul_assoc T' (s' * y') (Q * y') T,
    ← fmul_assoc (Q * y') (Q * x') (s * x') T, ← fmul_assoc (s' * y') (Q * y') (s * x') T, ljux_mid]

theorem gen_core (a a2 u ri y x k E2 : ℕ) (F' CY G F CX : FM)
    (hsl : fmul (y * u) (u * y) (u * x) CY (fkron u u y x (fid u) G) =
      fmul (y * u) (x * u) (u * x) (fkron y x u u G (fid u)) CX)
    (hco : fmul (x * u) (u * x) (x * u) CX (fadj (x * u) (u * x) CX) = fid (x * u)) :
    fmul (a * (a2 * u)) (ri * (u * y)) (k * (E2 * u))
      (fmul (a * (a2 * u)) (ri * (y * u)) (ri * (u * y)) (fkron (a * a2) (ri * y) u u F' (fid u))
        (fkron ri ri (y * u) (u * y) (fid ri) CY))
      (fmul (ri * (u * y)) (ri * (u * x)) (k * (E2 * u)) (fkron (ri * u) (ri * u) y x (fid (ri * u)) G)
        (fadj (k * (E2 * u)) (ri * (u * x))
          (fmul (k * (E2 * u)) (ri * (x * u)) (ri * (u * x)) (fkron (k * E2) (ri * x) u u F (fid u))
            (fkron ri ri (x * u) (u * x) (fid ri) CX)))) =
    fkron (a * a2) (k * E2) u u
      (fmul (a * a2) (ri * y) (k * E2) F'
        (fmul (ri * y) (ri * x) (k * E2) (fkron ri ri y x (fid ri) G) (fadj (k * E2) (ri * x) F)))
      (fid u) := by
  rw [fadj_fmul, fadj_fkron_h (R := k * (E2 * u)) (Cc := ri * (x * u)) (r₁ := k * E2) (by ring) (by ring),
    fadj_fkron ri ri (x * u) (u * x), fadj_fid, fadj_fid, fid_split (n := ri * u) (a := ri) (b := u) rfl,
    ← fkron_assoc, fmul_assoc (a * (a2 * u)) (ri * (y * u)) (ri * (u * y)) (k * (E2 * u)),
    ← fmul_assoc (ri * (y * u)) (ri * (u * y)) (ri * (u * x)) (k * (E2 * u)), ← fid_kron_fmul, hsl,
    ← fmul_assoc (ri * (y * u)) (ri * (u * x)) (ri * (x * u)) (k * (E2 * u)), ← fid_kron_fmul,
    fmul_assoc (y * u) (x * u) (u * x) (x * u), hco, fmul_fid_rh rfl rfl, fbox_fkron_h rfl rfl, fkron_assoc,
    fmul_kron_fid, fmul_kron_fid]
  simp only [Nat.mul_assoc]

namespace Calc

variable (K : Calc)

/-- `enc_{p;Y} (1_p ⊗ F) enc_{p;X}^*` lies in `ctx`, part by part. -/
def GoodAt (p : Std) (X Y : List Lt) (F : FM) : Prop :=
  ∀ e ∈ K.encS p X, ∀ e' ∈ K.encS p Y,
    fmul (K.ssz e'.1) (K.ssz p * K.sz Y) (K.ssz e.1) e'.2
      (fmul (K.ssz p * K.sz Y) (K.ssz p * K.sz X) (K.ssz e.1)
        (fkron (K.ssz p) (K.ssz p) (K.sz Y) (K.sz X) (fid (K.ssz p)) F) (fadj (K.ssz e.1) (K.ssz p * K.sz X) e.2)) ∈
      K.CT e.1 e'.1

/-- The membership in every left context. -/
def Good (X Y : List Lt) (F : FM) : Prop := ∀ p, K.VStd p → K.GoodAt p X Y F

variable {K}

section

variable (hX : K.ExRel) (hW : K.WF) (hR : K.RemRel) (h1 : K.H1) (h2 : K.H2) (h3 : K.H3)
include hX hW hR h1 h2 h3

theorem good_id {X : List Lt} (hXv : K.VL X) : K.Good X X (K.I X) :=
  fun p hp => ct_appS hX hW hR h1 h2 h3 X hXv hp hp (ct_fid hR hp)

theorem good_comp {X Y Z : List Lt} {f g : FM} (hYv : K.VL Y) (hf : K.Good X Y f) (hg : K.Good Y Z g) :
    K.Good X Z (K.C X Y Z g f) := by
  intro p hp e he e'' he''
  unfold C
  rw [fid_kron_fmul, ins K.ssz (encS_iso hW hR hX hp Y hYv).1]
  refine list_sum_mem fun x hx => ?_
  obtain ⟨e', he', rfl⟩ := List.mem_map.1 hx
  exact ct_comp (i := e.1.1) (U := e.1.2) (i' := e'.1.1) (U' := e'.1.2) (i'' := e''.1.1) (U'' := e''.1.2) hX h1
    (hf p hp e he e' he') (hg p hp e' he' e'' he'')

theorem good_adj {X Y : List Lt} {f : FM} (hXv : K.VL X) (hYv : K.VL Y) (hf : K.Good X Y f) :
    K.Good Y X (K.A X Y f) := by
  intro p hp e he e' he'
  have T := ct_adj (i := e'.1.1) (U := e'.1.2) (i' := e.1.1) (U' := e.1.2) hX h1 (hf p hp e' he' e he)
  have hb := (encS_iso hW hR hX hp X hXv).2 e' he'
  convert T using 1
  show _ = fadj (K.ssz e.1) (K.ssz e'.1) _
  rw [fadj_fmul, fadj_fmul, fadj_fadj hb.2, fadj_fkron, fadj_fid, fmul_assoc]
  rfl

theorem good_box {X Y : List Lt} {f g : FM} (hf : K.Good X Y f) (h : K.Bx X Y f = K.Bx X Y g) : K.Good X Y g := by
  intro p hp e he e' he'
  have T := hf p hp e he e' he'
  unfold Bx at h
  rwa [← fkron_fbox_right, ← h, fkron_fbox_right]

end

theorem good_zero (X Y : List Lt) : K.Good X Y 0 := by
  intro p _ e _ e' _
  simp only [fkron_zero_right, fmul_zero_left, fmul_zero_right]
  exact Submodule.zero_mem _

theorem good_add {X Y : List Lt} {f g : FM} (hf : K.Good X Y f) (hg : K.Good X Y g) : K.Good X Y (f + g) := by
  intro p hp e he e' he'
  have := Submodule.add_mem _ (hf p hp e he e' he') (hg p hp e he e' he')
  simpa only [fkron_add_right, fmul_add_left, fmul_add_right] using this

theorem good_smul {X Y : List Lt} {f : FM} (c : ℂ) (hf : K.Good X Y f) : K.Good X Y (c • f) := by
  intro p hp e he e' he'
  have := Submodule.smul_mem _ c (hf p hp e he e' he')
  simpa only [fkron_smul_right, fmul_smul_left, fmul_smul_right] using this

theorem good_rjux (hX : K.ExRel) (hW : K.WF) (hR : K.RemRel) (h1 : K.H1) (h2 : K.H2) (h3 : K.H3) {X Y : List Lt}
    {f : FM} (hXv : K.VL X) (hYv : K.VL Y) (Z : List Lt) (hZ : K.VL Z) (hf : K.Good X Y f) :
    K.Good (X ++ Z) (Y ++ Z) (K.J X Y Z Z f (K.I Z)) := by
  intro p hp e0 he0 e0' he0'
  rw [encS_append] at he0 he0'
  simp only [List.mem_flatMap, List.mem_map] at he0 he0'
  obtain ⟨e, he, a, ha, rfl⟩ := he0
  obtain ⟨e', he', a', ha', rfl⟩ := he0'
  have T := ct_appS hX hW hR h1 h2 h3 Z hZ ((encS_iso hW hR hX hp X hXv).2 e he).1
    ((encS_iso hW hR hX hp Y hYv).2 e' he').1 (hf p hp e he e' he') a ha a' ha'
  convert T using 1
  unfold J I
  rw [sz_append, sz_append, fkron_assoc]
  simp only [← Nat.mul_assoc]
  exact conj_core _ _ _ _ _ _ _ _ _ _ _ _

theorem good_ljux (hX : K.ExRel) (hW : K.WF) (hR : K.RemRel) (h1 : K.H1) (h2 : K.H2) (h3 : K.H3) {X' Y' : List Lt}
    {g : FM} (Y : List Lt) (hYv : K.VL Y) (hX'v : K.VL X') (hg : K.Good X' Y' g) :
    K.Good (Y ++ X') (Y ++ Y') (K.J Y Y X' Y' (K.I Y) g) := by
  intro p hp e0 he0 e0' he0'
  rw [encS_append] at he0 he0'
  simp only [List.mem_flatMap, List.mem_map] at he0 he0'
  obtain ⟨e, he, a, ha, rfl⟩ := he0
  obtain ⟨e', he', c, hc, rfl⟩ := he0'
  have hve := ((encS_iso hW hR hX hp Y hYv).2 e he).1
  have hve' := ((encS_iso hW hR hX hp Y hYv).2 e' he').1
  have h0 := good_id hX hW hR h1 h2 h3 hYv p hp e he e' he'
  dsimp only
  unfold J I
  rw [sz_append, sz_append, fkron_assoc, fkron_fid]
  simp only [← Nat.mul_assoc]
  rw [ljux_core, ins K.ssz (encS_iso hW hR hX hve' X' hX'v).1]
  refine list_sum_mem fun x hx => ?_
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
  have T1 := hg e'.1 hve' b hb c hc
  have T2 := ct_appS hX hW hR h1 h2 h3 X' hX'v hve hve' h0 a ha b hb
  unfold I at T2
  rw [fkron_fid] at T2
  exact ct_comp (i := a.1.1) (U := a.1.2) (i' := b.1.1) (U' := b.1.2) (i'' := c.1.1) (U'' := c.1.2) hX h1 T2 T1

theorem good_gen (hX : K.ExRel) (hW : K.WF) (hR : K.RemRel) (h2 : K.H2) {g : List Lt × List Lt × FM}
    (hg : g ∈ K.gens) : K.Good g.1 g.2.1 g.2.2 := by
  rintro ⟨i, U⟩ hp e0 he0 e0' he0'
  have hrem : i ∈ K.rems := by
    cases i with
    | none => exact List.mem_cons_self
    | some j => exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨j, List.mem_range.2 (hp j rfl), rfl⟩)
  have hin := (h2 g hg).2 i hrem
  rw [encFrom_eq, encFrom_eq] at hin
  rw [encS_std] at he0 he0'
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 he0
  obtain ⟨f', hf', rfl⟩ := List.mem_map.1 he0'
  have Y0 := hin f hf f' hf'
  rw [ctx_eq hX (K.symChecks hX)] at Y0
  have T := ct_rjux U Y0
  have hsl := cU_slide h2 hg U
  have hco := cU_coiso hX hR U g.1 (gens_valid hW hg).1
  convert T using 1
  unfold C J I A at *
  simp only [Prod.mk.eta, ssz_eq, stdL_eq, ux_append, ux_nil, List.append_nil, sz_append, Nat.mul_assoc] at hsl hco ⊢
  exact gen_core _ _ _ _ _ _ _ _ _ _ _ _ _ hsl hco

/-- **Lemma 43.2 in every left context**: for every generated map `f : X → Y` and every standard string
`p`, `enc_{p;Y} (1_p ⊗ f) enc_{p;X}^*` lies in `ctx`. -/
theorem good_of_gen (hX : K.ExRel) (hW : K.WF) (hR : K.RemRel) (h1 : K.H1) (h2 : K.H2) (h3 : K.H3) {X Y : List Lt}
    {f : FM} (h : K.Gen X Y f) : K.Good X Y f := by
  induction h with
  | gen hg => exact good_gen hX hW hR h2 hg
  | id X hXv => exact good_id hX hW hR h1 h2 h3 hXv
  | comp hf _ ihf ihg => exact good_comp hX hW hR h1 h2 h3 (hf.valid hW).2 ihf ihg
  | @jux X Y X' Y' f g hf hg ihf ihg =>
    rw [J_split]
    exact good_comp hX hW hR h1 h2 h3 (VL_append (hf.valid hW).2 (hg.valid hW).1)
      (good_rjux hX hW hR h1 h2 h3 (hf.valid hW).1 (hf.valid hW).2 X' (hg.valid hW).1 ihf)
      (good_ljux hX hW hR h1 h2 h3 Y (hf.valid hW).2 (hg.valid hW).1 ihg)
  | adj hf ih => exact good_adj hX hW hR h1 h2 h3 (hf.valid hW).1 (hf.valid hW).2 ih
  | zero X Y _ _ => exact good_zero X Y
  | add _ _ ihf ihg => exact good_add ihf ihg
  | smul c _ ih => exact good_smul c ih
  | box _ hb ih => exact good_box hX hW hR h1 h2 h3 ih hb

/-- **Lemma 43.2 (the context lemma).** Under (H1) to (H3), for every map `f : X → Y` generated by the
generators, between any two strings, `enc_Y f enc_X^*` lies in `ctx`. -/
theorem context_lemma (hX : K.ExRel) (hW : K.WF) (hR : K.RemRel) (h1 : K.H1) (h2 : K.H2) (h3 : K.H3)
    {X Y : List Lt} {f : FM} (hf : K.Gen X Y f) : K.InCtx (K.enc X) (K.enc Y) (K.sz X) (K.sz Y) f := by
  intro e he e' he'
  have T := good_of_gen hX hW hR h1 h2 h3 hf (none, []) (fun l h => by cases h) e he e' he'
  rw [ctx_eq hX (K.symChecks hX)]
  rw [ssz_none, Nat.one_mul, Nat.one_mul, fkron_fid1_l', fmul_fbox_left] at T
  exact T

end Calc

end SymPlGH.Paper.OddMomentCertificate
