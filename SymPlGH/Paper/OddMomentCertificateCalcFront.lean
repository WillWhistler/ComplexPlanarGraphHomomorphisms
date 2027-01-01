module

public import SymPlGH.Paper.OddMomentCertificateCalcAp

/-!
# Lemma 43.2, the second operation on the front

Section 43.2, proof of Lemma 43.2, "Two operations on the front": put a remainder `R_j` in front of
both ends of a map `k` of `ctx` and apply the comparisons `cmp_{j,l}` and `cmp_{j,l'}`
(`Calc.FO2`); for `k = b ⊗ 1` this is the second part of (H2) for the listed map `b` at `R_j`, the
wires of `B_b` being carried to the front of the exchangeable wires (`Calc.ct_FO2`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.OddMomentCertificate

open SymPlGH.Decision.Compile
open scoped BigOperators

theorem fo2_core (ρ r u v s s'' : ℕ) (E E'' F CU CV : FM) :
    fmul (s'' * v) (ρ * (v * r)) (s * u)
      (fmul (s'' * v) (ρ * (r * v)) (ρ * (v * r)) (fkron s'' (ρ * r) v v E'' (fid v))
        (fkron ρ ρ (r * v) (v * r) (fid ρ) CV))
      (fmul (ρ * (v * r)) (ρ * (u * r)) (s * u) (fkron (ρ * v) (ρ * u) r r (fkron ρ ρ v u (fid ρ) F) (fid r))
        (fadj (s * u) (ρ * (u * r))
          (fmul (s * u) (ρ * (r * u)) (ρ * (u * r)) (fkron s (ρ * r) u u E (fid u))
            (fkron ρ ρ (r * u) (u * r) (fid ρ) CU)))) =
    fmul (s'' * v) (ρ * (r * v)) (s * u) (fkron s'' (ρ * r) v v E'' (fid v))
      (fmul (ρ * (r * v)) (ρ * (r * u)) (s * u)
        (fkron ρ ρ (r * v) (r * u) (fid ρ)
          (fmul (r * v) (v * r) (r * u) CV
            (fmul (v * r) (u * r) (r * u) (fkron v u r r F (fid r)) (fadj (r * u) (u * r) CU))))
        (fkron (ρ * r) s u u (fadj s (ρ * r) E) (fid u))) := by
  rw [fadj_fmul, fadj_fkron, fadj_fid, fadj_fkron_h (by ring) (by ring), fadj_fid, ← fkron_assoc,
    fid_kron_fmul, fid_kron_fmul,
    fmul_assoc (s'' * v) (ρ * (r * v)) (ρ * (v * r)) (s * u),
    fmul_assoc (ρ * (r * v)) (ρ * (v * r)) (ρ * (r * u)) (s * u),
    fmul_assoc (ρ * (v * r)) (ρ * (u * r)) (ρ * (r * u)) (s * u)]

theorem h2bm_core (k k'' e2 E B Br ρj r r' : ℕ) (E'' BM Ee R : FM)
    (hR : fmul (E * B) (Br * E) (E * B) (fadj (Br * E) (E * B) R) R = fid (E * B)) :
    fmul (k'' * e2) (ρj * r') (k * (E * B)) E''
      (fmul (ρj * r') (ρj * (r * B)) (k * (E * B)) (fkron ρj ρj r' (r * B) (fid ρj) BM)
        (fkron (ρj * r) (k * E) B B (fadj (k * E) (ρj * r) Ee) (fid B))) =
    fmul (k'' * e2) (k * (Br * E)) (k * (E * B))
      (fmul (k'' * e2) (ρj * r') (k * (Br * E)) E''
        (fmul (ρj * r') (ρj * (r * B)) (k * (Br * E)) (fkron ρj ρj r' (r * B) (fid ρj) BM)
          (fadj (k * (Br * E)) (ρj * (r * B))
            (fmul (k * (Br * E)) (k * (E * B)) (ρj * (r * B)) (fkron k k (Br * E) (E * B) (fid k) R)
              (fkron (k * E) (ρj * r) B B Ee (fid B))))))
      (fkron k k (Br * E) (E * B) (fid k) R) := by
  rw [fadj_fmul, fadj_fkron_h (R := k * (E * B)) (Cc := ρj * (r * B)) (by ring) (by ring), fadj_fid, fadj_fkron,
    fadj_fid, fmul_assoc (k'' * e2) (ρj * r') (k * (Br * E)) (k * (E * B)),
    fmul_assoc (ρj * r') (ρj * (r * B)) (k * (Br * E)) (k * (E * B)),
    fmul_assoc (ρj * (r * B)) (k * (E * B)) (k * (Br * E)) (k * (E * B)), fmul_fkron, hR,
    fmul_fid_left (boxed_fid k), fkron_fid, fmul_fid_rh rfl rfl, fbox_fkron_h (by ring) (by ring)]

theorem fo2t_mid (ρ r k E B v u : ℕ) (Ee G : FM) :
    fmul (ρ * (r * (B * v))) (ρ * (r * u)) (k * (E * u)) (fkron ρ ρ (r * (B * v)) (r * u) (fid ρ)
      (fkron r r (B * v) u (fid r) G)) (fkron (ρ * r) (k * E) u u Ee (fid u)) =
    fmul (ρ * (r * (B * v))) (k * (E * (B * v))) (k * (E * u)) (fkron (ρ * r) (k * E) (B * v) (B * v) Ee (fid (B * v)))
      (fkron (k * E) (k * E) (B * v) u (fid (k * E)) G) := by
  rw [fkron_assoc_h (R := r * (B * v)) (C' := r * u) rfl rfl, fkron_fid,
    fmul_fkron_g (by ring) (by ring) (by ring) rfl rfl, fmul_fkron_g (by ring) (by ring) (by ring) rfl rfl,
    fmul_fid_lh rfl rfl, fmul_fid_rh rfl rfl, fmul_fid_lh rfl rfl, fmul_fid_rh rfl rfl, fkron_fbox_left,
    fkron_fbox_right]

theorem fo2t_l (k'' e2 v ρ r' r u k E B : ℕ) (E'' BM G Ee : FM) :
    fmul (k'' * (e2 * v)) (ρ * (r' * v)) (k * (E * u)) (fkron (k'' * e2) (ρ * r') v v E'' (fid v))
      (fmul (ρ * (r' * v)) (ρ * (r * u)) (k * (E * u))
        (fkron ρ ρ (r' * v) (r * u) (fid ρ)
          (fmul (r' * v) (r * (B * v)) (r * u) (fkron r' (r * B) v v BM (fid v)) (fkron r r (B * v) u (fid r) G)))
        (fkron (ρ * r) (k * E) u u (fadj (k * E) (ρ * r) Ee) (fid u))) =
    fmul (k'' * (e2 * v)) (ρ * (r' * v)) (k * (E * u)) (fkron (k'' * e2) (ρ * r') v v E'' (fid v))
      (fmul (ρ * (r' * v)) (ρ * (r * (B * v))) (k * (E * u))
        (fkron (ρ * r') (ρ * (r * B)) v v (fkron ρ ρ r' (r * B) (fid ρ) BM) (fid v))
        (fmul (ρ * (r * (B * v))) (k * (E * (B * v))) (k * (E * u))
          (fkron (ρ * r) (k * E) (B * v) (B * v) (fadj (k * E) (ρ * r) Ee) (fid (B * v)))
          (fkron (k * E) (k * E) (B * v) u (fid (k * E)) G))) := by
  rw [fid_kron_fmul, fmul_assoc (ρ * (r' * v)) (ρ * (r * (B * v))) (ρ * (r * u)) (k * (E * u)), fo2t_mid,
    fkron_assoc_h (R := r' * v) (C' := r * (B * v)) (r₂ := r') (c₂ := r * B) rfl (by ring)]

theorem fo2t_r (k'' e2 v ρ r' r u k E B : ℕ) (E'' BM G Ee : FM) :
    fmul (k'' * (e2 * v)) (k * (E * (B * v))) (k * (E * u))
      (fkron (k'' * e2) (k * (E * B)) v v
        (fmul (k'' * e2) (ρ * r') (k * (E * B)) E''
          (fmul (ρ * r') (ρ * (r * B)) (k * (E * B)) (fkron ρ ρ r' (r * B) (fid ρ) BM)
            (fkron (ρ * r) (k * E) B B (fadj (k * E) (ρ * r) Ee) (fid B))))
        (fid v))
      (fkron k k (E * (B * v)) (E * u) (fid k) (fkron E E (B * v) u (fid E) G)) =
    fmul (k'' * (e2 * v)) (ρ * (r' * v)) (k * (E * u)) (fkron (k'' * e2) (ρ * r') v v E'' (fid v))
      (fmul (ρ * (r' * v)) (ρ * (r * (B * v))) (k * (E * u))
        (fkron (ρ * r') (ρ * (r * B)) v v (fkron ρ ρ r' (r * B) (fid ρ) BM) (fid v))
        (fmul (ρ * (r * (B * v))) (k * (E * (B * v))) (k * (E * u))
          (fkron (ρ * r) (k * E) (B * v) (B * v) (fadj (k * E) (ρ * r) Ee) (fid (B * v)))
          (fkron (k * E) (k * E) (B * v) u (fid (k * E)) G))) := by
  rw [fmul_kron_fid, fmul_kron_fid, fkron_assoc_h (R := E * (B * v)) (C' := E * u) rfl rfl, fkron_fid,
    ← fkron_assoc_g (P := ρ * (r * B)) (Q := k * (E * B)) (R := B * v) (C' := B * v) rfl rfl (by ring) (by ring),
    fkron_fid]
  rw [fmul_assoc_h (r' := k'' * e2 * v) (n' := k * (E * B) * v) (by ring) (by ring),
    fmul_assoc_h (r' := ρ * r' * v) (n' := k * (E * B) * v) (by ring) (by ring)]
  simp only [Nat.mul_assoc]

theorem fo2t (k'' e2 v ρ r' r u k E B : ℕ) (E'' BM G Ee : FM) :
    fmul (k'' * (e2 * v)) (ρ * (r' * v)) (k * (E * u)) (fkron (k'' * e2) (ρ * r') v v E'' (fid v))
      (fmul (ρ * (r' * v)) (ρ * (r * u)) (k * (E * u))
        (fkron ρ ρ (r' * v) (r * u) (fid ρ)
          (fmul (r' * v) (r * (B * v)) (r * u) (fkron r' (r * B) v v BM (fid v)) (fkron r r (B * v) u (fid r) G)))
        (fkron (ρ * r) (k * E) u u (fadj (k * E) (ρ * r) Ee) (fid u))) =
    fmul (k'' * (e2 * v)) (k * (E * (B * v))) (k * (E * u))
      (fkron (k'' * e2) (k * (E * B)) v v
        (fmul (k'' * e2) (ρ * r') (k * (E * B)) E''
          (fmul (ρ * r') (ρ * (r * B)) (k * (E * B)) (fkron ρ ρ r' (r * B) (fid ρ) BM)
            (fkron (ρ * r) (k * E) B B (fadj (k * E) (ρ * r) Ee) (fid B))))
        (fid v))
      (fkron k k (E * (B * v)) (E * u) (fid k) (fkron E E (B * v) u (fid E) G)) :=
  (fo2t_l _ _ _ _ _ _ _ _ _ _ _ _ _ _).trans (fo2t_r _ _ _ _ _ _ _ _ _ _ _ _ _ _).symm

namespace Calc

variable (K : Calc)

/-- The part of `app_p(L)` given by the part `e` of the comparison with `L`. -/
def apP (p : Std) (L : Lt) (e : Std × FM) : Std × FM :=
  ((e.1.1, e.1.2 ++ p.2),
    fmul (K.ssz (e.1.1, e.1.2 ++ p.2)) (K.ssz (p.1, []) * K.ldim L * K.xsz p.2) (K.ssz p * K.ldim L)
      (fkron (K.ssz e.1) (K.ssz (p.1, []) * K.ldim L) (K.xsz p.2) (K.xsz p.2) e.2 (fid (K.xsz p.2)))
      (fkron (K.ssz (p.1, [])) (K.ssz (p.1, [])) (K.ldim L * K.xsz p.2) (K.xsz p.2 * K.ldim L)
        (fid (K.ssz (p.1, []))) (K.cfront L p.2)))

theorem rl_some (l : ℕ) : rl (some l) = [Lt.rem l] := rfl

theorem app_eq (p : Std) (L : Lt) : K.app p L = (K.cmpW p.1 L).map (K.apP p L) := rfl

/-- **The second operation on the front**: `(e'' ⊗ 1_V)(1_{R_j} ⊗ k)(e^* ⊗ 1_U)` for parts `e`, `e''`
of the comparisons `cmp_{j,l}`, `cmp_{j,l'}` and `k : R_l U → R_{l'} V`. -/
def FO2 (j l l' : ℕ) (U V : List Bool) (e e'' : Std × FM) (k : FM) : FM :=
  fmul (K.ssz e''.1 * K.xsz V) (K.remDim j * (K.remDim l' * K.xsz V)) (K.ssz e.1 * K.xsz U)
    (fkron (K.ssz e''.1) (K.remDim j * K.remDim l') (K.xsz V) (K.xsz V) e''.2 (fid (K.xsz V)))
    (fmul (K.remDim j * (K.remDim l' * K.xsz V)) (K.remDim j * (K.remDim l * K.xsz U)) (K.ssz e.1 * K.xsz U)
      (fkron (K.remDim j) (K.remDim j) (K.remDim l' * K.xsz V) (K.remDim l * K.xsz U) (fid (K.remDim j)) k)
      (fkron (K.remDim j * K.remDim l) (K.ssz e.1) (K.xsz U) (K.xsz U)
        (fadj (K.ssz e.1) (K.remDim j * K.remDim l) e.2) (fid (K.xsz U))))

variable {K}

theorem APm_none (l : ℕ) (U V : List Bool) (f : FM) :
    K.APm (none, U) (none, V) (.rem l) ((some l, U), K.cL l U) ((some l, V), K.cL l V)
      (K.J (rl none) (rl none) (ux U) (ux V) (K.I (rl none)) f) = K.RLm l U V f := by
  unfold APm RLm C J I A
  simp only [rl, Option.elim, sz_nil, fkron_fid1_l']
  simp only [ssz, stdL, ux, Option.elim, List.nil_append, sz_append, sz_cons, sz_nil, Nat.mul_one, fkron_fbox_left]

theorem APm_some (j l : ℕ) (U V : List Bool) (e e'' : Std × FM) (f : FM) :
    K.APm (some j, U) (some j, V) (.rem l) (K.apP (some j, U) (.rem l) e) (K.apP (some j, V) (.rem l) e'')
      (K.J (rl (some j)) (rl (some j)) (ux U) (ux V) (K.I (rl (some j))) f) =
    K.FO2 j l l U V e e'' (K.RLm l U V f) := by
  unfold APm apP FO2 RLm C J I A cL
  simp only [rl, Option.elim, ssz_app_eq, ssz_some, ssz_split K (some j, U), ssz_split K (some j, V), ldim,
    xsz_eq, sz_append, sz_cons, sz_nil, Nat.mul_assoc, Nat.mul_one]
  set ρ := K.remDim j
  set r := K.remDim l
  set u := K.sz (ux U)
  set v := K.sz (ux V)
  set s := K.ssz e.1
  set s'' := K.ssz e''.1
  exact fo2_core ρ r u v s s'' e.2 e''.2 f _ _

theorem encS_single (p : Std) (L : Lt) : K.encS p [L] = K.app p L := by
  have h := encS_snoc (K := K) p [] L
  rw [List.nil_append] at h
  rw [h, encS_nil]
  simp only [encStep, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  conv_rhs => rw [← List.map_id (K.app p L)]
  refine List.map_congr_left fun f hf => ?_
  have hb : Boxed (K.ssz f.1) (K.ssz p * K.ldim L) f.2 := by
    rw [app_eq, List.mem_map] at hf
    obtain ⟨e, _, rfl⟩ := hf
    exact boxed_fmul _ _ _ _ _
  rw [sz_nil, Nat.mul_one, fkron_fid, fmul_fid_right hb]
  rfl

theorem apP_nil (i : Option ℕ) (L : Lt) (e : Std × FM) :
    K.apP (i, []) L e = ((e.1.1, e.1.2 ++ []), fbox (K.ssz e.1) (K.ssz (i, []) * K.ldim L) e.2) := by
  unfold apP
  simp only [List.append_nil, xsz_nil, Nat.mul_one, Nat.one_mul, fkron_fid1_r']
  congr 1
  rw [show K.cfront L [] = fid (K.ldim L) by simp [cfront, one, sz_single], fkron_fid,
    fmul_fid_right (boxed_fbox _ _ _)]

/-- **The encoding of exchangeable wires** has one part, by a generated isometry. -/
theorem encS_ex_iso (hX : K.ExRel) (hR : K.RemRel) (p : Std) (B : List Bool) : ∃ ρ, K.GenX (p.2 ++ B) (B.reverse ++ p.2) ρ ∧
    FIso (K.xsz (p.2 ++ B)) (K.xsz (B.reverse ++ p.2)) ρ ∧
    K.encS p (ux B) = [((p.1, B.reverse ++ p.2),
      K.J (rl p.1) (rl p.1) (ux (p.2 ++ B)) (ux (B.reverse ++ p.2)) (K.I (rl p.1)) ρ)] := by
  obtain ⟨i, V⟩ := p
  induction B using List.reverseRecOn with
  | nil =>
    refine ⟨fid (K.xsz V), genX_cast (GenX.id V) (by simp) (by simp) rfl,
      fiso_congr (fiso_fid _) (by simp) (by simp), ?_⟩
    simp only [ux_nil, encS_nil, List.reverse_nil, List.nil_append, List.append_nil, J, I, ssz, stdL, rl, xsz, ux,
      List.map_nil]
    rw [fkron_fid, sz_append]
  | append_singleton B b ih =>
    obtain ⟨ρ, hρ, hρi, he⟩ := ih
    refine ⟨fmul (K.xsz (b :: (B.reverse ++ V))) (K.xsz ((B.reverse ++ V) ++ [b])) (K.xsz ((V ++ B) ++ [b]))
      (K.cfront (Lt.ex b) (B.reverse ++ V))
      (fkron (K.xsz (B.reverse ++ V)) (K.xsz (V ++ B)) (K.xsz [b]) (K.xsz [b]) ρ (fid (K.xsz [b]))),
      genX_cast (GenX.comp (GenX.jux hρ (GenX.id [b])) (cfront_genX b (B.reverse ++ V))) (by simp) (by simp) rfl,
      ?_, ?_⟩
    · refine fiso_congr (fiso_fmul (n := K.xsz ((V ++ B) ++ [b])) (m := K.xsz ((B.reverse ++ V) ++ [b]))
        (fiso_congr (fiso_fkron hρi (fiso_fid _)) ?_ ?_)
        (fiso_congr (cfront_iso hX hR (L := Lt.ex b) trivial (B.reverse ++ V)) ?_ ?_)
        ((boxed_fkron _ _ _ _ _ _).mono ?_ ?_)) ?_ ?_
      all_goals (simp only [xsz, List.map_append, List.map_cons, List.map_nil, List.reverse_append, List.reverse_cons,
        List.reverse_nil, List.nil_append, List.append_assoc, List.singleton_append, sz_append, sz_cons, sz_nil,
        sz_single]; try ring)
    rw [ux_append, show ux [b] = [Lt.ex b] from rfl, encS_snoc, he]
    simp only [encStep, app, cmpW, List.flatMap_cons, List.map_cons, List.flatMap_nil, List.map_nil, List.append_nil,
      List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append]
    congr 2
    unfold J I one
    simp only [ssz, stdL, rl, ux, xsz, ldim, List.map_append, List.map_cons, List.map_nil, List.append_assoc,
      List.singleton_append, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      sz_append, sz_cons, sz_nil, sz_single, Nat.mul_assoc, Nat.mul_one]
    set r := K.sz (i.elim [] fun l => [Lt.rem l])
    set e := K.dX b
    set w := K.sz (List.map Lt.ex B.reverse)
    set v := K.sz (List.map Lt.ex V)
    set u := K.sz (List.map Lt.ex B)
    rw [fid_kron_eq (n := r * (e * (w * v))) (by ring), fmul_fid_lh rfl rfl, fbox_fkron_h rfl rfl,
      ← fkron_assoc_g (R := w * (v * e)) (C' := v * (u * e)) (by ring) (by ring) rfl rfl,
      fmul_fkron_g (by ring) (by ring) (by ring) rfl rfl, fmul_fid_lh rfl rfl, fbox_fid' rfl rfl]

/-- **The second part of (H2) for a listed map `b : R_l B → R_{l'}` at the remainder `R_j`**, between the
parts `e`, `e''` of the comparisons: `e'' (1_{R_j} ⊗ b) (e^* ⊗ 1_B)` lies in `ctx`. -/
theorem ct_H2bm (hW : K.WF) (hR : K.RemRel) (hX : K.ExRel) (h1 : K.H1) (h2 : K.H2) {j l l' : ℕ} (hj : j < K.nRem)
    (hl : l < K.nRem) {b : Option ℕ × List Bool × Option ℕ × FM} (hb : b ∈ K.lmaps) (e1 : b.1 = some l)
    (e2 : b.2.2.1 = some l') {e e'' : Std × FM} (he : e ∈ K.cmp j l) (he'' : e'' ∈ K.cmp j l') :
    fmul (K.ssz e''.1) (K.remDim j * K.remDim l') (K.ssz e.1 * K.xsz b.2.1) e''.2
      (fmul (K.remDim j * K.remDim l') (K.remDim j * (K.remDim l * K.xsz b.2.1)) (K.ssz e.1 * K.xsz b.2.1)
        (fkron (K.remDim j) (K.remDim j) (K.remDim l') (K.remDim l * K.xsz b.2.1) (fid (K.remDim j)) b.2.2.2)
        (fkron (K.remDim j * K.remDim l) (K.ssz e.1) (K.xsz b.2.1) (K.xsz b.2.1)
          (fadj (K.ssz e.1) (K.remDim j * K.remDim l) e.2) (fid (K.xsz b.2.1)))) ∈
      K.CT (e.1.1, e.1.2 ++ b.2.1) e''.1 := by
  have hrems : some j ∈ K.rems := List.mem_cons_of_mem _ (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩)
  have hin := (h2 _ (lmap_mem_gens hb)).2 (some j) hrems
  dsimp only at hin
  rw [e1, e2] at hin
  obtain ⟨ρ, hρ, hρi, hρe⟩ := encS_ex_iso hX hR (e.1.1, e.1.2 ++ []) b.2.1
  rw [encFrom_eq, encFrom_eq, show stdL (some l, b.2.1) = [Lt.rem l] ++ ux b.2.1 from rfl,
    show stdL (some l', []) = [Lt.rem l'] from rfl, encS_append,
    encS_single, encS_single, app_eq, app_eq] at hin
  have key := hin _ (List.mem_flatMap.2 ⟨_, List.mem_map.2 ⟨e, he, rfl⟩, by
    rw [apP_nil, hρe]; exact List.mem_map.2 ⟨_, List.mem_singleton_self _, rfl⟩⟩) _
    (List.mem_map.2 ⟨e'', he'', rfl⟩)
  rw [ctx_eq hX (K.symChecks hX)] at key
  have hv : K.VStd (e.1.1, []) := fun l₀ h₀ => hW.cmp j hj l hl e he l₀ h₀
  have hi := ct_id hR hv hρ
  have hc := ct_comp hX h1 hi key
  simp only [apP_nil, List.append_nil] at hc hρi
  convert hc using 1
  unfold C J I
  simp only [Prod.mk.eta, ssz_eq, xsz_eq, rl_some, ux_append, ux_nil, List.append_nil, sz_append, sz_single,
    ldim, Nat.mul_assoc] at hρi ⊢
  fm_norm
  exact h2bm_core _ _ _ _ _ _ _ _ _ _ _ _ _ hρi

/-- **The second operation on the front maps `ctx` into `ctx`.** -/
theorem ct_FO2 (hW : K.WF) (hR : K.RemRel) (hX : K.ExRel) (h1 : K.H1) (h2 : K.H2) {j l l' : ℕ} (hj : j < K.nRem)
    (hl : l < K.nRem) {U V : List Bool} {e e'' : Std × FM} (he : e ∈ K.cmp j l) (he'' : e'' ∈ K.cmp j l')
    {k : FM} (hk : k ∈ K.CT (some l, U) (some l', V)) :
    K.FO2 j l l' U V e e'' k ∈ K.CT (e.1.1, e.1.2 ++ U) (e''.1.1, e''.1.2 ++ V) := by
  have hv : K.VStd (e.1.1, []) := fun l₀ h₀ => hW.cmp j hj l hl e he l₀ h₀
  induction hk using Submodule.span_induction with
  | mem k hm =>
    obtain ⟨b, hb, e1, e2, g, hg, rfl⟩ := hm
    dsimp only at e1 e2 hg ⊢
    have T1 := ct_rjux V (ct_H2bm hW hR hX h1 h2 hj hl hb e1 e2 he he'')
    rw [List.append_assoc] at T1
    have T0 := ct_id hR hv (GenX.jux (GenX.id e.1.2) hg)
    have T := ct_comp hX h1 T0 T1
    convert T using 1
    unfold FO2 term C J I
    simp only [Prod.mk.eta, ssz_eq, xsz_eq, rl_some, ux_append, ux_nil, List.append_nil, sz_append, sz_single,
      sz_cons, sz_nil, ldim, Nat.mul_assoc, Nat.mul_one]
    exact fo2t _ _ _ _ _ _ _ _ _ _ _ _ _ _
  | zero => simp only [FO2, fkron_zero_right, fmul_zero_left, fmul_zero_right]; exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    simp only [FO2, fkron_add_right, fmul_add_left, fmul_add_right] at hx hy ⊢; exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    simp only [FO2, fkron_smul_right, fmul_smul_left, fmul_smul_right] at hx ⊢; exact Submodule.smul_mem _ c hx

end Calc

end SymPlGH.Paper.OddMomentCertificate
