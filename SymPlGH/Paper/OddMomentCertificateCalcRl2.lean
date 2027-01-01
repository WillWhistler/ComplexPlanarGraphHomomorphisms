module

public import SymPlGH.Paper.OddMomentCertificateCalcRl

@[expose] public section

attribute [local simp] Function.swap

/-!
# Lemma 43.2, step "Appending a wire": a map of `𝔈` carried past a remainder lies in `ctx`

`Calc.ct_FO1` is the first operation on the front for one exchangeable wire, and `Calc.ct_RLm` the
membership `c_{U',l}(f ⊗ 1_{R_l})c_{U,l}^* ∈ ctx` for every generated `f`: for the cups, exchanges and
further tensors it is (H3); a string of exchangeable wires to the right passes first and cancels, and one
to the left is treated by the first operation on the front; composition and adjoints are respected.
-/

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.OddMomentCertificate

open SymPlGH.Decision.Compile
open scoped BigOperators

namespace Calc

variable {K : Calc}

theorem genX_cast {U V U' V' : List Bool} {F F' : FM} (h : K.GenX U V F) (hU : U = U') (hV : V = V')
    (hF : F = F') : K.GenX U' V' F' := by subst hU hV hF; exact h

theorem FO1_zero (l : ℕ) (a : Bool) (U V : List Bool) : K.FO1 l a U V 0 = 0 := by
  unfold FO1 C J; simp only [fkron_zero_right, fmul_zero_left, fmul_zero_right]

theorem FO1_add (l : ℕ) (a : Bool) (U V : List Bool) (x y : FM) :
    K.FO1 l a U V (x + y) = K.FO1 l a U V x + K.FO1 l a U V y := by
  unfold FO1 C J; simp only [fkron_add_right, fmul_add_left, fmul_add_right]

theorem FO1_smul (l : ℕ) (a : Bool) (U V : List Bool) (c : ℂ) (x : FM) :
    K.FO1 l a U V (c • x) = c • K.FO1 l a U V x := by
  unfold FO1 C J; simp only [fkron_smul_right, fmul_smul_left, fmul_smul_right]

/-- **The first operation on the front maps `ctx` into `ctx`.** -/
theorem ct_FO1 (hX : K.ExRel) (h1 : K.H1) (hR : K.RemRel) (h2 : K.H2) {l : ℕ} (hl : l < K.nRem) (a : Bool)
    {U V : List Bool} {k : FM} (hk : k ∈ K.CT (some l, U) (some l, V)) :
    K.FO1 l a U V k ∈ K.CT (some l, a :: U) (some l, a :: V) := by
  induction hk using Submodule.span_induction with
  | mem k hm =>
    obtain ⟨b, hb, e1, e2, f, hf, rfl⟩ := hm
    dsimp only at e1 e2 ⊢
    have hc := FO1_comp hR hl a U (b.2.1 ++ V) V
      (K.J [Lt.rem l] [Lt.rem l] (ux U) (ux (b.2.1 ++ V)) (K.I [Lt.rem l]) f)
      (K.J (Lt.rem l :: ux b.2.1) [Lt.rem l] (ux V) (ux V) b.2.2.2 (K.I (ux V)))
    unfold term
    rw [rl] at *
    simp only [Option.elim] at *
    rw [show [Lt.rem l] ++ ux U = Lt.rem l :: ux U from rfl, show [Lt.rem l] ++ ux (b.2.1 ++ V) = Lt.rem l :: ux (b.2.1 ++ V) from rfl,
      show [Lt.rem l] ++ ux V = Lt.rem l :: ux V from rfl, show [Lt.rem l] ++ ux b.2.1 = Lt.rem l :: ux b.2.1 from rfl, hc,
      FO1_bm hR h2 hl a hb e1 e2 V, FO1_id hR hl a U (b.2.1 ++ V) f]
    have hb1 := ct_bm hb (a :: V)
    rw [e1, e2] at hb1
    have hg : K.GenX (a :: (b.2.1 ++ V)) (b.2.1 ++ a :: V)
        (K.J (Lt.ex a :: ux b.2.1) (ux b.2.1 ++ [Lt.ex a]) (ux V) (ux V) (K.cthrough a (ux b.2.1)) (K.I (ux V))) :=
      genX_cast (GenX.jux (cthrough_genX a b.2.1) (GenX.id V)) rfl (by simp) (by
        simp only [J, I, xsz, ux, List.map_append, List.map_cons, List.map_nil])
    have hi := ct_id hR (i := some l) (fun l' h => by cases h; exact hl) hg
    have hm := ct_comp hX h1 hi hb1
    have hf' := ct_id hR (i := some l) (fun l' h => by cases h; exact hl) (GenX.jux (GenX.id [a]) hf)
    have hm2 := ct_comp hX h1 hf' hm
    convert hm2 using 1
    all_goals first
      | rfl
      | (unfold C J I
         simp only [ux, rl, Option.elim, xsz, List.map_append, List.map_cons, List.map_nil, List.cons_append,
           List.nil_append, sz_append, sz_cons, sz_nil, sz_single, Nat.mul_assoc, Nat.mul_one])
  | zero => rw [FO1_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [FO1_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [FO1_smul]; exact Submodule.smul_mem _ c hx

theorem app_none (l : ℕ) (U : List Bool) : K.app (none, U) (.rem l) = [((some l, U), K.cL l U)] := by
  simp only [app, cmpW, List.map_cons, List.map_nil, List.nil_append]
  congr 2
  unfold one cL
  have hb := boxed_cfront (K := K) (Lt.rem l) U
  simp only [ssz, stdL, rl, Option.elim, xsz, ldim, List.nil_append, List.append_nil, List.map_nil, List.singleton_append,
    sz_cons, sz_append, sz_nil, sz_single, Nat.mul_one, Nat.one_mul, fkron_fid, fkron_fid1_l'] at hb ⊢
  rw [fmul_fid_lh rfl rfl, fbox_of_boxed hb, fbox_of_boxed hb]

theorem RLm_zero (l : ℕ) (U V : List Bool) : K.RLm l U V 0 = 0 := by
  unfold RLm C J; simp only [fkron_zero_left, fmul_zero_left, fmul_zero_right]

theorem RLm_add (l : ℕ) (U V : List Bool) (x y : FM) : K.RLm l U V (x + y) = K.RLm l U V x + K.RLm l U V y := by
  unfold RLm C J; simp only [fkron_add_left, fmul_add_left, fmul_add_right]

theorem RLm_smul (l : ℕ) (U V : List Bool) (c : ℂ) (x : FM) : K.RLm l U V (c • x) = c • K.RLm l U V x := by
  unfold RLm C J; simp only [fkron_smul_left, fmul_smul_left, fmul_smul_right]

theorem J_cons_id (a : Bool) (W U V : List Bool) (g : FM) :
    K.J (ux (a :: W)) (ux (a :: W)) (ux U) (ux V) (K.I (ux (a :: W))) g =
      K.J [Lt.ex a] [Lt.ex a] (ux (W ++ U)) (ux (W ++ V)) (K.I [Lt.ex a]) (K.J (ux W) (ux W) (ux U) (ux V) (K.I (ux W)) g) := by
  unfold J I
  simp only [ux, List.map_cons, List.map_append, sz_cons, sz_append, sz_single, sz_nil, Nat.mul_one]
  rw [fid_split (n := K.ldim (Lt.ex a) * K.sz (List.map Lt.ex W)) rfl, fkron_assoc]

theorem ct_RL_left (hX : K.ExRel) (h1 : K.H1) (hR : K.RemRel) (h2 : K.H2) {l : ℕ} (hl : l < K.nRem)
    {U V : List Bool} {g : FM} (hk : K.RLm l U V g ∈ K.CT (some l, U) (some l, V)) : ∀ W : List Bool,
    K.RLm l (W ++ U) (W ++ V) (K.J (ux W) (ux W) (ux U) (ux V) (K.I (ux W)) g) ∈ K.CT (some l, W ++ U) (some l, W ++ V)
  | [] => by
    simp only [ux_nil, List.nil_append]
    rw [show K.J [] [] (ux U) (ux V) (K.I []) g = K.Bx (ux U) (ux V) g by
      unfold J I Bx; rw [sz_nil, fkron_fid1_l'], RLm_Bx]
    exact hk
  | a :: W => by
    rw [J_cons_id]
    exact ct_FO1 hX h1 hR h2 hl a (ct_RL_left hX h1 hR h2 hl hk W) |> fun h => by
      rw [← RLm_cons] at h; exact h

theorem J_split_ux (U₁ V₁ U₂ V₂ : List Bool) (F G : FM) :
    fkron (K.xsz V₁) (K.xsz U₁) (K.xsz V₂) (K.xsz U₂) F G =
      K.C (ux (U₁ ++ U₂)) (ux (V₁ ++ U₂)) (ux (V₁ ++ V₂)) (K.J (ux V₁) (ux V₁) (ux U₂) (ux V₂) (K.I (ux V₁)) G)
        (K.J (ux U₁) (ux V₁) (ux U₂) (ux U₂) F (K.I (ux U₂))) := by
  have h := J_split (K := K) (ux U₁) (ux V₁) (ux U₂) (ux V₂) F G
  unfold C J I at h ⊢
  simp only [ux, xsz, List.map_append, sz_append] at h ⊢
  exact h

/-- **Lemma 43.2, a map of `𝔈` carried past a remainder**: `c_{V,l}(f ⊗ 1_{R_l})c_{U,l}^* ∈ ctx`. -/
theorem ct_RLm (hX : K.ExRel) (h1 : K.H1) (hR : K.RemRel) (h2 : K.H2) (h3 : K.H3) {l : ℕ} (hl : l < K.nRem)
    {U V : List Bool} {f : FM} (hf : K.GenX U V f) : K.RLm l U V f ∈ K.CT (some l, U) (some l, V) := by
  have vl : K.VStd (some l, []) := fun l' h => by cases h; exact hl
  induction hf with
  | @gen t ht =>
    have hg : (((none : Option ℕ), t.1), ((none : Option ℕ), t.2.1), t.2.2) ∈
        (K.lmaps.map fun b => ((b.1, b.2.1), (b.2.2.1, ([] : List Bool)), b.2.2.2)) ++
          K.symGens0.map (fun t => (((none : Option ℕ), t.1), ((none : Option ℕ), t.2.1), t.2.2)) :=
      List.mem_append_right _ (List.mem_map.2 ⟨t, ht, rfl⟩)
    have hi := (h3 _ hg).2 l hl
    simp only [app_none] at hi
    have hm := hi _ (List.mem_singleton_self _) _ (List.mem_singleton_self _)
    rw [ctx_eq hX (K.symChecks hX)] at hm
    convert hm using 1
    unfold RLm C J I A cL
    simp only [ssz, stdL, rl, Option.elim, ux, xsz, ldim, List.nil_append, List.singleton_append, sz_cons, sz_append,
      sz_single, sz_nil, Nat.mul_one, Nat.one_mul]
  | id U =>
    show K.RLm l U U (K.I (ux U)) ∈ _
    rw [RLm_id hX hR hl]
    have h := ct_id hR vl (GenX.id (K := K) U)
    rw [show fid (K.xsz U) = K.I (ux U) from rfl, J_I] at h
    exact h
  | @comp U V W F G _ _ ihF ihG =>
    show K.RLm l U W (K.C (ux U) (ux V) (ux W) G F) ∈ _
    rw [RLm_comp hX hR hl]
    exact ct_comp (i := some l) (i' := some l) (i'' := some l) hX h1 ihF ihG
  | @jux U₁ V₁ U₂ V₂ F G hF hG ihF ihG =>
    rw [J_split_ux, RLm_comp hX hR hl]
    refine ct_comp (i := some l) (i' := some l) (i'' := some l) (U := U₁ ++ U₂) (U' := V₁ ++ U₂) (U'' := V₁ ++ V₂)
      hX h1 ?_ (ct_RL_left hX h1 hR h2 hl ihG V₁)
    rw [RLm_rjux hX hR hl]
    exact ct_rjux (i := some l) (i' := some l) U₂ ihF
  | @adj U V F _ ihF =>
    show K.RLm l V U (K.A (ux U) (ux V) F) ∈ _
    rw [← RLm_adj]
    exact ct_adj (i := some l) (i' := some l) hX h1 ihF
  | zero U V => rw [RLm_zero]; exact Submodule.zero_mem _
  | add _ _ ihF ihG => rw [RLm_add]; exact Submodule.add_mem _ ihF ihG
  | smul c _ ihF => rw [RLm_smul]; exact Submodule.smul_mem _ c ihF
  | @box U V F G _ hb ihF =>
    rw [← RLm_Bx]
    rw [← RLm_Bx] at ihF
    rw [show K.Bx (ux U) (ux V) G = K.Bx (ux U) (ux V) F from hb.symm]
    exact ihF

end Calc

end SymPlGH.Paper.OddMomentCertificate
