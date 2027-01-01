module

public import SymPlGH.Paper.OddMomentCertificateCalcEnc

/-!
# A string of exchangeable wires passing a string

Section 43.2, proof of Lemma 43.2, step "Every context". The passage `c_{U,X} : U X → X U` of a string
`U` of exchangeable wires through a string `X`, one wire of `X` at a time (`Calc.cU`). It is a
co-isometry (`Calc.cU_coiso`); it passes every generator (`Calc.cU_slide`, from the first part of (H2));
and the encoding from a standard string `R_i U` is the encoding from `R_i` juxtaposed with `1_U`, after
the passage of `U` (`Calc.encS_std`, "from the order chosen in the definition of appending").
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.OddMomentCertificate

open SymPlGH.Decision.Compile
open scoped BigOperators

namespace Calc

variable (K : Calc)

/-- **The passage `c_{U,X}`** of the exchangeable wires `U` through the string `X`. -/
def cU (U : List Bool) : List Lt → FM
  | [] => fid (K.xsz U)
  | L :: X => K.C (ux U ++ L :: X) (L :: (ux U ++ X)) (L :: (X ++ ux U))
      (K.J [L] [L] (ux U ++ X) (X ++ ux U) (K.I [L]) (cU U X))
      (K.J (ux U ++ [L]) (L :: ux U) X X (K.cfront L U) (K.I X))

variable {K}

theorem B_cU (U : List Bool) : ∀ X : List Lt, K.B (ux U ++ X) (X ++ ux U) (K.cU U X)
  | [] => by
    show Boxed _ _ (fid (K.xsz U))
    exact (boxed_fid _).mono (by simp [xsz, ux]) (by simp [xsz, ux])
  | L :: X => B_C _ _ _ _ _

theorem cU_fco (hX : K.ExRel) (hR : K.RemRel) (U : List Bool) : ∀ X : List Lt,
    (∀ l, Lt.rem l ∈ X → l < K.nRem) → FCo (K.sz (ux U ++ X)) (K.sz (X ++ ux U)) (K.cU U X)
  | [], _ => by
    show FCo _ _ (fid (K.xsz U))
    exact fco_congr (fco_fid _) (by simp [xsz, ux]) (by simp [xsz, ux])
  | L :: X, hX' => by
    have hL : K.VLt L := by
      cases L with
      | ex b => trivial
      | rem l => exact hX' l (List.mem_cons_self)
    have ih := cU_fco hX hR U X fun l h => hX' l (List.mem_cons_of_mem _ h)
    unfold cU C J I
    refine fco_fmul (m := K.sz (L :: (ux U ++ X))) ?_ ?_ ?_
    · exact fco_congr (fco_fkron (cfront_coiso hX hR hL U) (fco_fid (K.sz X))) (by sz_ring) (by sz_ring)
    · exact fco_congr (fco_fkron (fco_fid (K.sz [L])) ih) (by sz_ring) (by sz_ring)
    · exact (boxed_fkron _ _ _ _ _ _).mono (by sz_ring) (by sz_ring)

/-- **The passage is a co-isometry.** -/
theorem cU_coiso (hX : K.ExRel) (hR : K.RemRel) (U : List Bool) (X : List Lt)
    (hX' : ∀ l, Lt.rem l ∈ X → l < K.nRem) :
    K.C (X ++ ux U) (ux U ++ X) (X ++ ux U) (K.cU U X) (K.A (ux U ++ X) (X ++ ux U) (K.cU U X)) = K.I (X ++ ux U) :=
  cU_fco hX hR U X hX'

theorem cU_nil : ∀ X : List Lt, K.cU [] X = K.I X
  | [] => rfl
  | L :: X => by
    show K.C _ _ _ (K.J [L] [L] _ _ (K.I [L]) (K.cU [] X)) (K.J _ _ X X (K.cfront L []) (K.I X)) = _
    rw [cU_nil X, show K.cfront L [] = K.I [L] from rfl]
    unfold C J I
    simp only [ux, List.map_nil, List.nil_append, sz_cons, sz_single, sz_append, sz_nil, Nat.mul_one, fkron_fid]
    rw [fmul_fid_lh rfl rfl, fbox_fid' rfl rfl]

theorem cU_consU (b : Bool) (U : List Bool) : ∀ X : List Lt,
    K.cU (b :: U) X = K.C (Lt.ex b :: ux U ++ X) (Lt.ex b :: (X ++ ux U)) (X ++ Lt.ex b :: ux U)
      (K.J (Lt.ex b :: X) (X ++ [Lt.ex b]) (ux U) (ux U) (K.cthrough b X) (K.I (ux U)))
      (K.J [Lt.ex b] [Lt.ex b] (ux U ++ X) (X ++ ux U) (K.I [Lt.ex b]) (K.cU U X))
  | [] => by
    simp only [cU, cthrough, one, C, J, I, xsz, ux, List.map_cons, List.append_nil, List.nil_append]
    simp only [sz_cons, sz_append, sz_single, sz_nil, Nat.mul_one, Nat.one_mul, ldim, fkron_fid]
    rw [fmul_fid_lh rfl rfl, fbox_fid' rfl rfl]
  | L :: X => by
    have ih := cU_consU b U X
    show K.C _ _ _ (K.J [L] [L] _ _ (K.I [L]) (K.cU (b :: U) X)) (K.J _ _ X X (K.cfront L (b :: U)) (K.I X)) = _
    rw [ih]
    rw [show K.cfront L (b :: U) = K.cp (L :: Lt.ex b :: U.map Lt.ex) (Lt.ex b :: L :: U.map Lt.ex)
      (Lt.ex b :: U.map Lt.ex ++ [L])
      (K.jx [L, Lt.ex b] [Lt.ex b, L] (U.map Lt.ex) (U.map Lt.ex) (K.pas b L) (K.one (U.map Lt.ex)))
      (K.jx [Lt.ex b] [Lt.ex b] (L :: U.map Lt.ex) (U.map Lt.ex ++ [L]) (K.one [Lt.ex b]) (K.cfront L U)) from rfl,
      show K.cthrough b (L :: X) = K.cp (L :: X ++ [Lt.ex b]) (L :: Lt.ex b :: X) (Lt.ex b :: L :: X)
      (K.jx [L] [L] (X ++ [Lt.ex b]) (Lt.ex b :: X) (K.one [L]) (K.cthrough b X))
      (K.jx [L, Lt.ex b] [Lt.ex b, L] X X (K.pas b L) (K.one X)) from rfl,
      show K.cU U (L :: X) = K.C (ux U ++ L :: X) (L :: (ux U ++ X)) (L :: (X ++ ux U))
      (K.J [L] [L] (ux U ++ X) (X ++ ux U) (K.I [L]) (K.cU U X))
      (K.J (ux U ++ [L]) (L :: ux U) X X (K.cfront L U) (K.I X)) from rfl]
    unfold C J I cp jx one
    simp only [ux, List.map_cons, List.map_append, List.cons_append, List.nil_append, sz_cons, sz_append, sz_single,
      sz_nil, Nat.mul_assoc, Nat.mul_one, show K.ldim (Lt.ex b) = K.dX b from rfl]
    set e := K.dX b
    set l := K.ldim L
    set u := K.sz (List.map Lt.ex U)
    set x := K.sz X
    rw [fid_kron_fmul, fmul_kron_fid, fmul_kron_fid, fid_kron_fmul]
    simp only [Nat.mul_assoc]
    rw [fmul_assoc (l * (x * (e * u))) (l * (e * (x * u))) (l * (e * (u * x))) (e * (u * (l * x))),
      ← fmul_assoc (l * (e * (x * u))) (l * (e * (u * x))) (e * (l * (u * x))) (e * (u * (l * x))),
      fmul_assoc (l * (x * (e * u))) (l * (e * (x * u))) (e * (l * (x * u))) (e * (u * (l * x))),
      ← fmul_assoc (l * (e * (x * u))) (e * (l * (x * u))) (e * (l * (u * x))) (e * (u * (l * x)))]
    have hm : fmul (l * (e * (x * u))) (l * (e * (u * x))) (e * (l * (u * x)))
        (fkron l l (e * (x * u)) (e * (u * x)) (fid l) (fkron e e (x * u) (u * x) (fid e) (K.cU U X)))
        (fkron (l * (e * u)) (e * (l * u)) x x (fkron (l * e) (e * l) u u (K.pas b L) (fid u)) (fid x)) =
      fmul (l * (e * (x * u))) (e * (l * (x * u))) (e * (l * (u * x)))
        (fkron (l * (e * x)) (e * (l * x)) u u (fkron (l * e) (e * l) x x (K.pas b L) (fid x)) (fid u))
        (fkron e e (l * (x * u)) (l * (u * x)) (fid e) (fkron l l (x * u) (u * x) (fid l) (K.cU U X))) := by
      rw [fkron_assoc, fkron_fid, ← fkron_assoc_g (R := u * x) (C' := u * x) rfl rfl (by ring) (by ring),
        fkron_fid, fmul_fkron_g (by ring) (by ring) (by ring) rfl rfl,
        ← fkron_assoc_g (R := x * u) (C' := x * u) rfl rfl (by ring) (by ring), fkron_fid, fkron_assoc, fkron_fid,
        fmul_fkron_g (by ring) (by ring) (by ring) (by ring) rfl]
      simp only [fmul_fid_l', fmul_fid_r', fbox_fbox]
      done
    rw [hm]
    congr 1
    · exact fkron_assoc_g (by ring) (by ring) rfl rfl _ _ _
    · congr 1
      exact (fkron_assoc_g (by ring) (by ring) (by ring) (by ring) _ _ _).symm

/-- **The passage passes every generator**, by the first part of (H2). -/
theorem cU_slide (h2 : K.H2) {g : List Lt × List Lt × FM} (hg : g ∈ K.gens) (U : List Bool) :
    K.C (ux U ++ g.1) (ux U ++ g.2.1) (g.2.1 ++ ux U) (K.cU U g.2.1) (K.J (ux U) (ux U) g.1 g.2.1 (K.I (ux U)) g.2.2) =
      K.C (ux U ++ g.1) (g.1 ++ ux U) (g.2.1 ++ ux U) (K.J g.1 g.2.1 (ux U) (ux U) g.2.2 (K.I (ux U))) (K.cU U g.1) := by
  obtain ⟨X, Y, G⟩ := g
  have hs := (h2 _ hg).1
  dsimp only at hs ⊢
  induction U with
  | nil =>
    rw [cU_nil, cU_nil]
    unfold C J I
    simp only [ux, List.map_nil, List.nil_append, List.append_nil, sz_nil, fkron_fid1_l', fkron_fid1_r']
    rw [fmul_fid_lh rfl rfl, fmul_fid_rh rfl rfl]
  | cons b U ih =>
    have hb := hs b
    rw [show ux (b :: U) = Lt.ex b :: ux U from rfl, cU_consU, cU_consU]
    unfold cp jxL jx one at hb
    unfold C J I at ih ⊢
    simp only [ux, List.map_cons, List.cons_append, sz_cons, sz_append, sz_single, sz_nil, Nat.mul_assoc, Nat.mul_one,
      show K.ldim (Lt.ex b) = K.dX b from rfl] at ih hb ⊢
    set e := K.dX b
    set u := K.sz (List.map Lt.ex U)
    set x := K.sz X
    set y := K.sz Y
    rw [fmul_assoc (y * (e * u)) (e * (y * u)) (e * (u * y)) (e * (u * x)),
      fid_split (n := e * u) (a := e) (b := u) rfl, ← fkron_assoc, fmul_fkron, ih]
    simp only [fmul_fid_l', fbox_fid']
    rw [fid_kron_fmul, ← fmul_assoc (y * (e * u)) (e * (y * u)) (e * (x * u)) (e * (u * x)), fkron_assoc,
      fmul_fkron_g (by ring) (by ring) (by ring) rfl rfl, hb]
    simp only [fmul_fid_l', fbox_fid']
    rw [fmul_kron_fid, fmul_assoc_h (by ring) (by ring), ← fkron_assoc_g (R := e * u) (C' := e * u) rfl rfl rfl rfl]
    congr 1
    · ring
    · rw [Nat.mul_assoc]

theorem cU_snoc (U : List Bool) (L : Lt) : ∀ X : List Lt,
    K.cU U (X ++ [L]) = K.C (ux U ++ X ++ [L]) (X ++ ux U ++ [L]) (X ++ L :: ux U)
      (K.J X X (ux U ++ [L]) (L :: ux U) (K.I X) (K.cfront L U)) (K.J (ux U ++ X) (X ++ ux U) [L] [L] (K.cU U X) (K.I [L]))
  | [] => by
    show K.C _ _ _ (K.J [L] [L] _ _ (K.I [L]) (K.cU U [])) (K.J _ _ [] [] (K.cfront L U) (K.I [])) = _
    show _ = K.C _ _ _ (K.J [] [] _ _ (K.I []) (K.cfront L U)) (K.J _ _ [L] [L] (fid (K.xsz U)) (K.I [L]))
    unfold C J I
    simp only [ux, xsz, show K.cU U [] = fid (K.xsz U) from rfl, List.append_nil, List.nil_append, List.cons_append,
      sz_cons, sz_append, sz_single, sz_nil, Nat.mul_assoc, Nat.mul_one, Nat.one_mul, fkron_fid, fkron_fid1_l',
      fkron_fid1_r']
    simp only [fmul_fid_l', fmul_fid_r', fbox_fbox, fbox_fid']
  | M :: X => by
    have ih := cU_snoc U L X
    show K.C _ _ _ (K.J [M] [M] _ _ (K.I [M]) (K.cU U (X ++ [L]))) (K.J _ _ (X ++ [L]) (X ++ [L]) (K.cfront M U) (K.I _)) = _
    rw [ih]
    show _ = K.C _ _ _ _ (K.J _ _ [L] [L] (K.C _ _ _ (K.J [M] [M] _ _ (K.I [M]) (K.cU U X))
      (K.J _ _ X X (K.cfront M U) (K.I X))) (K.I [L]))
    unfold C J I
    simp only [ux, List.cons_append, List.append_assoc, List.append_eq, sz_cons, sz_append, sz_single, sz_nil,
      Nat.mul_assoc, Nat.mul_one, Nat.one_mul]
    set m := K.ldim M
    set l := K.ldim L
    set u := K.sz (List.map Lt.ex U)
    set x := K.sz X
    rw [fid_kron_fmul, fmul_kron_fid]
    simp only [Nat.mul_assoc]
    rw [fmul_assoc]
    congr 1
    · rw [fkron_assoc, fkron_fid]
    · congr 1
      · exact fkron_assoc_g (by ring) (by ring) rfl rfl _ _ _
      · rw [fid_split (n := x * l) rfl]
        exact fkron_assoc_g (by ring) (by ring) (by ring) (by ring) _ _ _

theorem std_core (ri rj rc x l u bb cc : ℕ) (C2 PB PU F Q : FM) :
    fmul (rc * (cc * (bb * u))) (rj * (bb * (u * l))) (ri * (u * (x * l)))
      (fmul (rc * (cc * (bb * u))) (rj * (l * (bb * u))) (rj * (bb * (u * l)))
        (fkron (rc * cc) (rj * l) (bb * u) (bb * u) C2 (fid (bb * u)))
        (fkron rj rj (l * (bb * u)) (bb * (u * l)) (fid rj)
          (fmul (l * (bb * u)) (bb * (l * u)) (bb * (u * l)) (fkron (l * bb) (bb * l) u u PB (fid u))
            (fkron bb bb (l * u) (u * l) (fid bb) PU))))
      (fkron (rj * (bb * u)) (ri * (u * x)) l l
        (fmul (rj * (bb * u)) (ri * (x * u)) (ri * (u * x)) (fkron (rj * bb) (ri * x) u u F (fid u))
          (fkron ri ri (x * u) (u * x) (fid ri) Q))
        (fid l)) =
    fmul (rc * (cc * (bb * u))) (ri * (x * (l * u))) (ri * (u * (x * l)))
      (fkron (rc * (cc * bb)) (ri * (x * l)) u u
        (fmul (rc * (cc * bb)) (rj * (bb * l)) (ri * (x * l))
          (fmul (rc * (cc * bb)) (rj * (l * bb)) (rj * (bb * l)) (fkron (rc * cc) (rj * l) bb bb C2 (fid bb))
            (fkron rj rj (l * bb) (bb * l) (fid rj) PB))
          (fkron (rj * bb) (ri * x) l l F (fid l)))
        (fid u))
      (fkron ri ri (x * (l * u)) (u * (x * l)) (fid ri)
        (fmul (x * (l * u)) (x * (u * l)) (u * (x * l)) (fkron x x (l * u) (u * l) (fid x) PU)
          (fkron (x * u) (u * x) l l Q (fid l)))) := by
  rw [fid_kron_fmul, fmul_kron_fid, fmul_kron_fid, fmul_kron_fid, fid_kron_fmul]
  simp only [Nat.mul_assoc]
  rw [fmul_assoc (rc * (cc * (bb * u))) (rj * (l * (bb * u))) (rj * (bb * (u * l))) (ri * (u * (x * l))),
    fmul_assoc (rj * (l * (bb * u))) (rj * (bb * (l * u))) (rj * (bb * (u * l))) (ri * (u * (x * l))),
    ← fmul_assoc (rj * (bb * (l * u))) (rj * (bb * (u * l))) (ri * (x * (u * l))) (ri * (u * (x * l))),
    fmul_assoc (rc * (cc * (bb * u))) (rj * (bb * (l * u))) (ri * (x * (l * u))) (ri * (u * (x * l))),
    fmul_assoc (rc * (cc * (bb * u))) (rj * (l * (bb * u))) (rj * (bb * (l * u))) (ri * (u * (x * l))),
    ← fmul_assoc (rj * (bb * (l * u))) (ri * (x * (l * u))) (ri * (x * (u * l))) (ri * (u * (x * l)))]
  have hY : fmul (rj * (bb * (l * u))) (rj * (bb * (u * l))) (ri * (x * (u * l)))
      (fkron rj rj (bb * (l * u)) (bb * (u * l)) (fid rj) (fkron bb bb (l * u) (u * l) (fid bb) PU))
      (fkron (rj * (bb * u)) (ri * (x * u)) l l (fkron (rj * bb) (ri * x) u u F (fid u)) (fid l)) =
    fmul (rj * (bb * (l * u))) (ri * (x * (l * u))) (ri * (x * (u * l)))
      (fkron (rj * (bb * l)) (ri * (x * l)) u u (fkron (rj * bb) (ri * x) l l F (fid l)) (fid u))
      (fkron ri ri (x * (l * u)) (x * (u * l)) (fid ri) (fkron x x (l * u) (u * l) (fid x) PU)) := by
    rw [fkron_assoc, fkron_fid, ← fkron_assoc_g (R := u * l) (C' := u * l) rfl rfl (by ring) (by ring), fkron_fid,
      fmul_fkron_g (by ring) (by ring) (by ring) rfl rfl,
      ← fkron_assoc_g (R := l * u) (C' := l * u) rfl rfl (by ring) (by ring), fkron_fid, fkron_assoc (r₁ := ri),
      fkron_fid, fmul_fkron_g (by ring) (by ring) (by ring) rfl (by ring)]
    simp only [fmul_fid_l', fmul_fid_r', fkron_fbox_left, fkron_fbox_right]
  rw [hY]
  congr 1
  · rw [fid_split (n := bb * u) rfl]
    refine fkron_assoc_g ?_ ?_ ?_ ?_ _ _ _ <;> ring
  · congr 1
    · refine fkron_assoc_g ?_ ?_ ?_ ?_ _ _ _ <;> ring
    · congr 1
      refine (fkron_assoc_g ?_ ?_ ?_ ?_ _ _ _).symm <;> ring

/-- **The encoding from a standard string `R_i U`** is `(enc_{i;X} ⊗ 1_U)(1_{R_i} ⊗ c_{U,X})`. -/
theorem encS_std (i : Option ℕ) (U : List Bool) (X : List Lt) :
    K.encS (i, U) X = (K.encS (i, []) X).map fun f => ((f.1.1, f.1.2 ++ U),
      K.C (rl i ++ ux U ++ X) (rl i ++ X ++ ux U) (rl f.1.1 ++ ux (f.1.2 ++ U))
        (K.J (rl i ++ X) (stdL f.1) (ux U) (ux U) f.2 (K.I (ux U)))
        (K.J (rl i) (rl i) (ux U ++ X) (X ++ ux U) (K.I (rl i)) (K.cU U X))) := by
  induction X using List.reverseRecOn with
  | nil =>
    rw [encS_nil, encS_nil, List.map_cons, List.map_nil, List.append_nil]
    dsimp only
    rw [List.nil_append]
    congr 2
    unfold C J I
    simp only [show K.cU U [] = fid (K.xsz U) from rfl, ssz, stdL, xsz, ux, rl, List.append_nil, List.map_nil,
      sz_append, sz_nil, Nat.mul_one, Nat.one_mul, fkron_fid]
    try simp only [fmul_fid_l', fbox_fid']
  | append_singleton X L ih =>
    rw [encS_snoc, encS_snoc, ih]
    simp only [encStep, List.flatMap_map, List.map_flatMap, app, List.map_map]
    refine List.flatMap_congr fun f _ => List.map_congr_left fun c _ => ?_
    simp only [Function.comp, Prod.mk.injEq, List.append_assoc, true_and]
    rw [cfront_append, cU_snoc]
    unfold C J I
    simp only [ssz, stdL, xsz, ux, rl, List.map_append, List.map_cons, List.map_nil, List.append_assoc, sz_append,
      sz_cons, sz_single, sz_nil, Nat.mul_assoc, Nat.mul_one, Nat.one_mul]
    set ri := K.sz (i.elim [] fun l => [Lt.rem l])
    set rj := K.sz (f.1.1.elim [] fun l => [Lt.rem l])
    set rc := K.sz (c.1.1.elim [] fun l => [Lt.rem l])
    set x := K.sz X
    set l := K.ldim L
    set u := K.sz (List.map Lt.ex U)
    set bb := K.sz (List.map Lt.ex f.1.2)
    set cc := K.sz (List.map Lt.ex c.1.2)
    exact std_core ri rj rc x l u bb cc c.2 (K.cfront L f.1.2) (K.cfront L U) f.2 (K.cU U X)

end Calc

end SymPlGH.Paper.OddMomentCertificate
