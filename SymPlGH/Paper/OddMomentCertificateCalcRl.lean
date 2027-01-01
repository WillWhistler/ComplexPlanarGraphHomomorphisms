module

public import SymPlGH.Paper.OddMomentCertificateCalcPass

/-!
# Carrying a map of `𝔈` past a remainder

Section 43.2, proof of Lemma 43.2, step "Appending a wire": "For a map `f` of `𝔈` from `U` to `U'`, the
map `c_{U',l}(f ⊗ 1_{R_l}) c_{U,l}^*` lies in `ctx`." Here `Calc.RLm l U V f` is that map, and it
respects composition, identities and adjoints.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.OddMomentCertificate

open SymPlGH.Decision.Compile
open scoped BigOperators

theorem fkron_split_r {r c r' c' : ℕ} (A B : FM) :
    fkron r c r' c' A B = fmul (r * r') (r * c') (c * c') (fkron r r r' c' (fid r) B) (fkron r c c' c' A (fid c')) := by
  rw [fmul_fkron, fmul_fid_lh rfl rfl, fmul_fid_rh rfl rfl, fkron_fbox_left, fkron_fbox_right]

theorem fadj_fmul_h {R Cc r n c : ℕ} (h1 : R = r) (h2 : Cc = c) (A B : FM) :
    fadj R Cc (fmul r n c A B) = fmul c n r (fadj n c B) (fadj r n A) := by
  subst h1 h2; exact fadj_fmul _ _ _ _ _

namespace Calc

variable (K : Calc)

/-- The passage `c_{U,l}` of the remainder `R_l` to the front of `U`. -/
abbrev cL (l : ℕ) (U : List Bool) : FM := K.cfront (.rem l) U

/-- **The map `c_{V,l} (f ⊗ 1_{R_l}) c_{U,l}^*`** from `R_l U` to `R_l V`. -/
def RLm (l : ℕ) (U V : List Bool) (f : FM) : FM :=
  K.C (Lt.rem l :: ux U) (ux V ++ [Lt.rem l]) (Lt.rem l :: ux V) (K.cL l V)
    (K.C (Lt.rem l :: ux U) (ux U ++ [Lt.rem l]) (ux V ++ [Lt.rem l])
      (K.J (ux U) (ux V) [Lt.rem l] [Lt.rem l] f (K.I [Lt.rem l]))
      (K.A (ux U ++ [Lt.rem l]) (Lt.rem l :: ux U) (K.cL l U)))

variable {K}

theorem cL_iso (hX : K.ExRel) (hR : K.RemRel) {l : ℕ} (hl : l < K.nRem) (U : List Bool) :
    K.C (ux U ++ [Lt.rem l]) (Lt.rem l :: ux U) (ux U ++ [Lt.rem l]) (K.A (ux U ++ [Lt.rem l]) (Lt.rem l :: ux U) (K.cL l U))
      (K.cL l U) = K.I (ux U ++ [Lt.rem l]) := cfront_iso hX hR (L := .rem l) hl U

theorem cL_coiso (hX : K.ExRel) (hR : K.RemRel) {l : ℕ} (hl : l < K.nRem) (U : List Bool) :
    K.C (Lt.rem l :: ux U) (ux U ++ [Lt.rem l]) (Lt.rem l :: ux U) (K.cL l U)
      (K.A (ux U ++ [Lt.rem l]) (Lt.rem l :: ux U) (K.cL l U)) = K.I (Lt.rem l :: ux U) :=
  cfront_coiso hX hR (L := .rem l) hl U

theorem B_cL (l : ℕ) (U : List Bool) : K.B (ux U ++ [Lt.rem l]) (Lt.rem l :: ux U) (K.cL l U) := boxed_cfront _ U

theorem RLm_comp (hX : K.ExRel) (hR : K.RemRel) {l : ℕ} (hl : l < K.nRem) (U V W : List Bool) (f g : FM) :
    K.RLm l U W (K.C (ux U) (ux V) (ux W) g f) =
      K.C (Lt.rem l :: ux U) (Lt.rem l :: ux V) (Lt.rem l :: ux W) (K.RLm l V W g) (K.RLm l U V f) := by
  unfold RLm
  rw [J_I_C_l, ← C_assoc, ← C_assoc, ← C_assoc,
    C_assoc (Lt.rem l :: ux U) (ux V ++ [Lt.rem l]) (Lt.rem l :: ux V) (ux V ++ [Lt.rem l]), cL_iso hX hR hl V,
    C_I_l (B_C _ _ _ _ _)]

theorem RLm_id (hX : K.ExRel) (hR : K.RemRel) {l : ℕ} (hl : l < K.nRem) (U : List Bool) :
    K.RLm l U U (K.I (ux U)) = K.I (Lt.rem l :: ux U) := by
  unfold RLm
  rw [J_I, C_I_l (B_A _ _ _), cL_coiso hX hR hl U]

theorem RLm_adj (l : ℕ) (U V : List Bool) (f : FM) :
    K.A (Lt.rem l :: ux U) (Lt.rem l :: ux V) (K.RLm l U V f) = K.RLm l V U (K.A (ux U) (ux V) f) := by
  unfold RLm
  rw [A_C, A_C, A_A (B_cL l U), A_J, A_I, C_assoc]

theorem RLm_Bx (l : ℕ) (U V : List Bool) (f : FM) : K.RLm l U V (K.Bx (ux U) (ux V) f) = K.RLm l U V f := by
  unfold RLm; rw [J_Bx_l]

theorem RLm_rjux (hX : K.ExRel) (hR : K.RemRel) {l : ℕ} (hl : l < K.nRem) (U V W : List Bool) (f : FM) :
    K.RLm l (U ++ W) (V ++ W) (K.J (ux U) (ux V) (ux W) (ux W) f (K.I (ux W))) =
      K.J (Lt.rem l :: ux U) (Lt.rem l :: ux V) (ux W) (ux W) (K.RLm l U V f) (K.I (ux W)) := by
  have hcW := cL_coiso hX hR hl W
  unfold C A I cL at hcW
  simp only [sz_cons, sz_append, sz_single, sz_nil, Nat.mul_assoc, Nat.mul_one] at hcW
  unfold RLm cL
  rw [cfront_append, cfront_append]
  unfold C J I A
  simp only [ux_append, sz_append, sz_cons, sz_single, sz_nil, Nat.mul_assoc, Nat.mul_one]
  rw [fadj_fmul_h (by ring) (by ring), fadj_fkron_h (by ring) (by ring), fadj_fkron_h (by ring) (by ring), fadj_fid,
    fadj_fid, ← fkron_assoc, fkron_fid]
  set a := K.ldim (Lt.rem l)
  set u := K.sz (ux U)
  set v := K.sz (ux V)
  set w := K.sz (ux W)
  rw [fmul_assoc (a * (v * w)) (v * (a * w)) (v * (w * a)) (a * (u * w)),
    ← fmul_assoc (v * (a * w)) (v * (w * a)) (u * (w * a)) (a * (u * w)), fmul_fkron, fmul_fid_lh rfl rfl,
    fmul_fid_rh rfl rfl, fkron_fbox_left, fkron_fbox_right,
    ← fmul_assoc (v * (a * w)) (u * (w * a)) (u * (a * w)) (a * (u * w)), fmul_fkron, fmul_fid_rh rfl rfl,
    fkron_fbox_left, hcW]
  rw [fid_split (n := K.ldim (Lt.rem l) * K.sz (ux W)) rfl, fkron_assoc,
    fmul_fkron_g (by ring) (by ring) (by ring) rfl rfl, fmul_fkron_g (by ring) (by ring) (by ring) rfl rfl,
    fmul_fid_lh rfl rfl, fmul_fid_lh rfl rfl, fbox_fid' rfl rfl, fbox_fid' rfl rfl]
  done

/-- **The first operation on the front, for a string of exchangeable wires**:
`(c_{W,l} ⊗ 1_V)(1_W ⊗ k)(c_{W,l}^* ⊗ 1_U)`. -/
def FOW (l : ℕ) (W U V : List Bool) (k : FM) : FM :=
  K.C (Lt.rem l :: (ux W ++ ux U)) (ux W ++ Lt.rem l :: ux V) (Lt.rem l :: (ux W ++ ux V))
    (K.J (ux W ++ [Lt.rem l]) (Lt.rem l :: ux W) (ux V) (ux V) (K.cL l W) (K.I (ux V)))
    (K.C (Lt.rem l :: (ux W ++ ux U)) (ux W ++ Lt.rem l :: ux U) (ux W ++ Lt.rem l :: ux V)
      (K.J (ux W) (ux W) (Lt.rem l :: ux U) (Lt.rem l :: ux V) (K.I (ux W)) k)
      (K.J (Lt.rem l :: ux W) (ux W ++ [Lt.rem l]) (ux U) (ux U) (K.A (ux W ++ [Lt.rem l]) (Lt.rem l :: ux W) (K.cL l W))
        (K.I (ux U))))

theorem RLm_ljux (l : ℕ) (U V W : List Bool) (g : FM) :
    K.RLm l (W ++ U) (W ++ V) (K.J (ux W) (ux W) (ux U) (ux V) (K.I (ux W)) g) = K.FOW l W U V (K.RLm l U V g) := by
  unfold RLm FOW cL
  rw [cfront_append, cfront_append]
  unfold C J I A
  simp only [ux_append, sz_append, sz_cons, sz_single, sz_nil, Nat.mul_assoc, Nat.mul_one]
  rw [fadj_fmul_h (by ring) (by ring), fadj_fkron_h (by ring) (by ring), fadj_fkron_h (by ring) (by ring), fadj_fid,
    fadj_fid, ← fkron_assoc]
  set a := K.ldim (Lt.rem l)
  set u := K.sz (ux U)
  set v := K.sz (ux V)
  set w := K.sz (ux W)
  rw [fmul_assoc (a * (w * v)) (w * (a * v)) (w * (v * a)) (a * (w * u)),
    ← fmul_assoc (w * (a * v)) (w * (v * a)) (w * (u * a)) (a * (w * u)),
    ← fmul_assoc (w * (a * v)) (w * (u * a)) (w * (a * u)) (a * (w * u)),
    fmul_assoc (w * (a * v)) (w * (v * a)) (w * (u * a)) (w * (a * u)), fmul_fkron, fmul_fkron]
  simp only [fmul_fid_l', fbox_fid', fbox_fbox]


/-- **The first operation on the front**: `(c_{a,l} ⊗ 1_V)(1_a ⊗ k)(c_{a,l}^* ⊗ 1_U)` for one exchangeable
wire `a`. -/
def FO1 (l : ℕ) (a : Bool) (U V : List Bool) (k : FM) : FM :=
  K.C (Lt.rem l :: Lt.ex a :: ux U) (Lt.ex a :: Lt.rem l :: ux V) (Lt.rem l :: Lt.ex a :: ux V)
    (K.J [Lt.ex a, Lt.rem l] [Lt.rem l, Lt.ex a] (ux V) (ux V) (K.pass a l) (K.I (ux V)))
    (K.C (Lt.rem l :: Lt.ex a :: ux U) (Lt.ex a :: Lt.rem l :: ux U) (Lt.ex a :: Lt.rem l :: ux V)
      (K.J [Lt.ex a] [Lt.ex a] (Lt.rem l :: ux U) (Lt.rem l :: ux V) (K.I [Lt.ex a]) k)
      (K.J [Lt.rem l, Lt.ex a] [Lt.ex a, Lt.rem l] (ux U) (ux U) (K.A [Lt.ex a, Lt.rem l] [Lt.rem l, Lt.ex a] (K.pass a l))
        (K.I (ux U))))

theorem RLm_cons (l : ℕ) (a : Bool) (Y Y' : List Bool) (h : FM) :
    K.RLm l (a :: Y) (a :: Y') (K.J [Lt.ex a] [Lt.ex a] (ux Y) (ux Y') (K.I [Lt.ex a]) h) =
      K.FO1 l a Y Y' (K.RLm l Y Y' h) := by
  unfold RLm FO1 cL
  have hc : ∀ Z : List Bool, K.cfront (Lt.rem l) (a :: Z) = K.cp (Lt.rem l :: Lt.ex a :: Z.map Lt.ex)
      (Lt.ex a :: Lt.rem l :: Z.map Lt.ex) (Lt.ex a :: Z.map Lt.ex ++ [Lt.rem l])
      (K.jx [Lt.rem l, Lt.ex a] [Lt.ex a, Lt.rem l] (Z.map Lt.ex) (Z.map Lt.ex) (K.pas a (Lt.rem l)) (K.one (Z.map Lt.ex)))
      (K.jx [Lt.ex a] [Lt.ex a] (Lt.rem l :: Z.map Lt.ex) (Z.map Lt.ex ++ [Lt.rem l]) (K.one [Lt.ex a])
        (K.cfront (Lt.rem l) Z)) := fun Z => rfl
  rw [hc, hc]
  unfold C J I A cp jx one pas
  simp only [ux, List.map_cons, List.map_append, sz_append, sz_cons, sz_single, sz_nil, Nat.mul_assoc, Nat.mul_one]
  set r := K.ldim (Lt.rem l)
  set e := K.ldim (Lt.ex a)
  set y := K.sz (List.map Lt.ex Y)
  set y' := K.sz (List.map Lt.ex Y')
  rw [fadj_fmul_h (by ring) (by ring), fadj_fkron_h (by ring) (by ring), fadj_fkron_h (by ring) (by ring), fadj_fid,
    fadj_fid, ← fkron_assoc,
    fmul_assoc (r * (e * y')) (e * (r * y')) (e * (y' * r)) (r * (e * y)),
    ← fmul_assoc (e * (r * y')) (e * (y' * r)) (e * (y * r)) (r * (e * y)),
    ← fmul_assoc (e * (r * y')) (e * (y * r)) (e * (r * y)) (r * (e * y)),
    fmul_assoc (e * (r * y')) (e * (y' * r)) (e * (y * r)) (e * (r * y)), fmul_fkron, fmul_fkron]
  simp only [fmul_fid_l', fbox_fid', fbox_fbox]

theorem pass_iso' (hR : K.RemRel) (a : Bool) {l : ℕ} (hl : l < K.nRem) :
    fmul (K.ldim (Lt.ex a) * K.ldim (Lt.rem l)) (K.ldim (Lt.rem l) * K.ldim (Lt.ex a)) (K.ldim (Lt.ex a) * K.ldim (Lt.rem l))
      (fadj (K.ldim (Lt.rem l) * K.ldim (Lt.ex a)) (K.ldim (Lt.ex a) * K.ldim (Lt.rem l)) (K.pass a l)) (K.pass a l) =
    fid (K.ldim (Lt.ex a) * K.ldim (Lt.rem l)) := by
  have h := (hR.pass a l hl).1
  simp only [cp, ad, one, sz_cons, sz_nil, Nat.mul_one] at h
  exact h

theorem pass_coiso' (hR : K.RemRel) (a : Bool) {l : ℕ} (hl : l < K.nRem) :
    fmul (K.ldim (Lt.rem l) * K.ldim (Lt.ex a)) (K.ldim (Lt.ex a) * K.ldim (Lt.rem l)) (K.ldim (Lt.rem l) * K.ldim (Lt.ex a))
      (K.pass a l) (fadj (K.ldim (Lt.rem l) * K.ldim (Lt.ex a)) (K.ldim (Lt.ex a) * K.ldim (Lt.rem l)) (K.pass a l)) =
    fid (K.ldim (Lt.rem l) * K.ldim (Lt.ex a)) := by
  have h := (hR.pass a l hl).2
  simp only [cp, ad, one, sz_cons, sz_nil, Nat.mul_one] at h
  exact h

theorem FO1_comp (hR : K.RemRel) {l : ℕ} (hl : l < K.nRem) (a : Bool) (U V W : List Bool) (k₁ k₂ : FM) :
    K.FO1 l a U W (K.C (Lt.rem l :: ux U) (Lt.rem l :: ux V) (Lt.rem l :: ux W) k₂ k₁) =
      K.C (Lt.rem l :: Lt.ex a :: ux U) (Lt.rem l :: Lt.ex a :: ux V) (Lt.rem l :: Lt.ex a :: ux W)
        (K.FO1 l a V W k₂) (K.FO1 l a U V k₁) := by
  have hp := pass_iso' hR a hl
  unfold FO1 C J I A
  simp only [ux, sz_append, sz_cons, sz_single, sz_nil, Nat.mul_assoc, Nat.mul_one] at hp ⊢
  set r := K.ldim (Lt.rem l)
  set e := K.ldim (Lt.ex a)
  set u := K.sz (List.map Lt.ex U)
  set v := K.sz (List.map Lt.ex V)
  set w := K.sz (List.map Lt.ex W)
  rw [fmul_assoc (r * (e * w)) (e * (r * w)) (r * (e * v)) (r * (e * u)),
    fmul_assoc (e * (r * w)) (e * (r * v)) (r * (e * v)) (r * (e * u)),
    ← fmul_assoc (e * (r * v)) (r * (e * v)) (e * (r * v)) (r * (e * u)),
    fmul_fkron_g (by ring) (by ring) (by ring) rfl rfl, hp, fmul_fid_lh rfl rfl, fbox_fid' rfl rfl,
    fid_kron_eq (n := e * (r * v)) (by ring), fmul_fid_lh rfl rfl, fbox_fmul' rfl rfl, fid_kron_fmul,
    fmul_assoc (e * (r * w)) (e * (r * v)) (e * (r * u)) (r * (e * u))]

theorem FO1_id (hR : K.RemRel) {l : ℕ} (hl : l < K.nRem) (a : Bool) (U V : List Bool) (g : FM) :
    K.FO1 l a U V (K.J [Lt.rem l] [Lt.rem l] (ux U) (ux V) (K.I [Lt.rem l]) g) =
      K.J [Lt.rem l] [Lt.rem l] (Lt.ex a :: ux U) (Lt.ex a :: ux V) (K.I [Lt.rem l])
        (K.J [Lt.ex a] [Lt.ex a] (ux U) (ux V) (K.I [Lt.ex a]) g) := by
  have hp := pass_coiso' hR a hl
  unfold FO1 C J I A
  simp only [ux, sz_append, sz_cons, sz_single, sz_nil, Nat.mul_assoc, Nat.mul_one] at hp ⊢
  set r := K.ldim (Lt.rem l)
  set e := K.ldim (Lt.ex a)
  set u := K.sz (List.map Lt.ex U)
  set v := K.sz (List.map Lt.ex V)
  rw [fkron_assoc, fkron_fid, ← fmul_assoc (r * (e * v)) (e * (r * v)) (e * (r * u)) (r * (e * u)),
    fmul_fkron_g (by ring) (by ring) (by ring) rfl rfl, fmul_fid_rh rfl rfl, fmul_fid_lh rfl rfl, fkron_fbox_left,
    fkron_fbox_right, fkron_split_r, fmul_assoc_h (by ring) (by ring),
    fmul_fkron_g (by ring) (by ring) (by ring) rfl rfl, hp, fmul_fid_lh rfl rfl, fbox_fid' rfl rfl,
    fid_kron_eq (n := r * (e * u)) (by ring), fmul_fid_rh (by ring) rfl, fbox_fkron_h (by ring) (by ring),
    fid_split (n := r * e) rfl, ← fkron_assoc]

theorem lmap_mem_gens {b : Option ℕ × List Bool × Option ℕ × FM} (hb : b ∈ K.lmaps) :
    (stdL (b.1, b.2.1), stdL (b.2.2.1, []), b.2.2.2) ∈ K.gens :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
    (List.mem_map.2 ⟨b, hb, rfl⟩))))

/-- **An exchangeable wire passing exchangeable wires** is generated by the exchanges. -/
theorem cthrough_genX (a : Bool) : ∀ B : List Bool, K.GenX (a :: B) (B ++ [a]) (K.cthrough a (ux B))
  | [] => GenX.id [a]
  | c :: B => by
    have ih := cthrough_genX a B
    have g1 := GenX.jux (K := K) (GenX.gen (K.mem_symGens0_exch a c)) (GenX.id B)
    have g2 := GenX.jux (K := K) (GenX.id [c]) ih
    refine GenX.box (GenX.comp g1 g2) ?_
    simp only [ux, List.map_cons, cthrough, cp, jx, one, pas, List.cons_append, List.nil_append]
    simp only [xsz, List.map_cons, List.map_append, List.map_nil, List.cons_append, List.nil_append, sz_cons,
      sz_append, sz_single, sz_nil, ldim, Nat.mul_one]

theorem FO1_bm (hR : K.RemRel) (h2 : K.H2) {l : ℕ} (hl : l < K.nRem) (a : Bool)
    {b : Option ℕ × List Bool × Option ℕ × FM} (hb : b ∈ K.lmaps) (e1 : b.1 = some l) (e2 : b.2.2.1 = some l)
    (V : List Bool) :
    K.FO1 l a (b.2.1 ++ V) V (K.J (Lt.rem l :: ux b.2.1) [Lt.rem l] (ux V) (ux V) b.2.2.2 (K.I (ux V))) =
      K.C (Lt.rem l :: Lt.ex a :: ux (b.2.1 ++ V)) (Lt.rem l :: (ux b.2.1 ++ Lt.ex a :: ux V)) (Lt.rem l :: Lt.ex a :: ux V)
        (K.J (Lt.rem l :: ux b.2.1) [Lt.rem l] (Lt.ex a :: ux V) (Lt.ex a :: ux V) b.2.2.2 (K.I (Lt.ex a :: ux V)))
        (K.J [Lt.rem l] [Lt.rem l] (Lt.ex a :: ux (b.2.1 ++ V)) (ux b.2.1 ++ Lt.ex a :: ux V) (K.I [Lt.rem l])
          (K.J (Lt.ex a :: ux b.2.1) (ux b.2.1 ++ [Lt.ex a]) (ux V) (ux V) (K.cthrough a (ux b.2.1)) (K.I (ux V)))) := by
  have hs := (h2 _ (lmap_mem_gens hb)).1 a
  have hp := pass_coiso' hR a hl
  rw [e1, e2] at hs
  simp only [stdL, rl, Option.elim, List.map_nil, List.append_nil, List.singleton_append] at hs
  simp only [cthrough, cp, jxL, jx, one, pas, List.cons_append, List.nil_append] at hs
  unfold FO1 C J I A
  simp only [ux, List.map_append, sz_append, sz_cons, sz_single, sz_nil, Nat.mul_assoc, Nat.mul_one, Nat.one_mul] at hs hp ⊢
  set r := K.ldim (Lt.rem l)
  set e := K.ldim (Lt.ex a)
  set bb := K.sz (List.map Lt.ex b.2.1)
  set v := K.sz (List.map Lt.ex V)
  fm_norm at hs
  rw [fkron_assoc_h (R := r * v) (C' := r * (bb * v)) (r₂ := r) (c₂ := r * bb) (r₃ := v) (c₃ := v) rfl (by ring),
    ← fmul_assoc (r * (e * v)) (e * (r * v)) (e * (r * (bb * v))) (r * (e * (bb * v))),
    fmul_fkron_g (by ring) (by ring) (by ring) rfl rfl, hs,
    fid_split (n := bb * v) (a := bb) (b := v) rfl,
    fkron_assoc_g (P := e * r * bb) (Q := r * e * bb) rfl rfl rfl rfl,
    fmul_fkron_g (by ring) (by ring) (by ring) (by ring) rfl,
    fmul_assoc (r * e) (r * (bb * e)) (e * (r * bb)) (r * e * bb),
    fmul_assoc (r * (bb * e)) (r * (e * bb)) (e * (r * bb)) (r * e * bb),
    fmul_fkron_g (by ring) (by ring) (by ring) rfl rfl, hp]
  simp only [fmul_fid_l', fmul_fid_r', fbox_fid', fbox_fbox, fbox_fmul', fid_kron_eq, fkron_fid]
  rw [fmul_fid_rh (by ring) rfl, fbox_fkron_h (by ring) (by ring), fmul_kron_fid_h rfl rfl rfl,
    ← fkron_assoc_g (R := e * v) (C' := e * v) rfl rfl (by ring) (by ring),
    ← fkron_assoc_g (R := bb * e * v) (C' := e * bb * v) rfl rfl (by ring) (by ring), fkron_fid]
  simp only [Nat.mul_assoc]

end Calc

end SymPlGH.Paper.OddMomentCertificate
