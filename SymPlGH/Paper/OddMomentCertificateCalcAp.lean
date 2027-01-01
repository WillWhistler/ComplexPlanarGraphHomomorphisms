module

public import SymPlGH.Paper.OddMomentCertificateCalcEnc
public import SymPlGH.Paper.OddMomentCertificateCalcPassU

@[expose] public section

attribute [local simp] Function.swap

/-!
# Lemma 43.2, step "Appending a wire": exchangeable wires, and composites

Section 43.2, proof of Lemma 43.2: the map `app_{i'U'}(L) (h ⊗ 1_L) app_{iU}(L)^*` (`Calc.APm`). For an
exchangeable `L` it is juxtaposition on the right followed by exchanges, and it lies in `ctx` with `h`
(`Calc.ct_app_ex`); appending respects composition, `app_q(L)` being an isometry (`Calc.APm_comp`).
-/

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.OddMomentCertificate

open SymPlGH.Decision.Compile
open scoped BigOperators

namespace Calc

variable {K : Calc}

theorem app_ex (i : Option ℕ) (U : List Bool) (b : Bool) :
    K.app (i, U) (.ex b) = [((i, b :: U),
      K.J (rl i) (rl i) (ux (U ++ [b])) (ux (b :: U)) (K.I (rl i)) (K.cfront (.ex b) U))] := by
  simp only [app, cmpW, List.map_cons, List.map_nil, List.singleton_append]
  congr 2
  have hb := boxed_cfront (K := K) (Lt.ex b) U
  unfold J I one
  simp only [ssz, stdL, rl, xsz, ux, ldim, List.map_append, List.map_cons, List.map_nil, List.append_nil,
    List.cons_append, List.nil_append, sz_append, sz_cons, sz_nil, sz_single, Nat.mul_one, Nat.mul_assoc] at hb ⊢
  rw [fkron_fid, fmul_fid_lh (by ring) (by ring), fbox_fkron_h (by ring) (by ring)]

theorem ct_app_ex (hX : K.ExRel) (h1 : K.H1) (hR : K.RemRel) {i i' : Option ℕ} {U U' : List Bool}
    (hi : K.VStd (i, [])) (hi' : K.VStd (i', [])) (b : Bool) {h : FM} (hh : h ∈ K.CT (i, U) (i', U')) :
    fmul (K.ssz (i', b :: U')) (K.ssz (i', U') * K.ldim (.ex b)) (K.ssz (i, b :: U))
      (K.J (rl i') (rl i') (ux (U' ++ [b])) (ux (b :: U')) (K.I (rl i')) (K.cfront (.ex b) U'))
      (fmul (K.ssz (i', U') * K.ldim (.ex b)) (K.ssz (i, U) * K.ldim (.ex b)) (K.ssz (i, b :: U))
        (fkron (K.ssz (i', U')) (K.ssz (i, U)) (K.ldim (.ex b)) (K.ldim (.ex b)) h (fid (K.ldim (.ex b))))
        (fadj (K.ssz (i, b :: U)) (K.ssz (i, U) * K.ldim (.ex b))
          (K.J (rl i) (rl i) (ux (U ++ [b])) (ux (b :: U)) (K.I (rl i)) (K.cfront (.ex b) U)))) ∈
      K.CT (i, b :: U) (i', b :: U') := by
  have T1 := ct_rjux [b] hh
  have T0 := ct_id hR hi (GenX.adj (cfront_genX (K := K) b U))
  have T2 := ct_id hR hi' (cfront_genX (K := K) b U')
  have T := ct_comp (i := i) (i' := i') (i'' := i') (U := b :: U) (U' := U' ++ [b]) (U'' := b :: U') hX h1
    (ct_comp (i := i) (i' := i) (i'' := i') (U := b :: U) (U' := U ++ [b]) (U'' := U' ++ [b]) hX h1 T0 T1) T2
  convert T using 1
  unfold C J I
  simp only [ssz, stdL, rl, xsz, ux, ldim, List.map_append, List.map_cons, List.map_nil, sz_append, sz_cons, sz_single,
    sz_nil, Nat.mul_assoc, Nat.mul_one]
  rw [fadj_fkron_h (by ring) (by ring), fadj_fid]

/-- The map `app_{p'}(L) (h ⊗ 1_L) app_p(L)^*` between the parts `a`, `a'`. -/
def APm (p p' : Std) (L : Lt) (a a' : Std × FM) (h : FM) : FM :=
  fmul (K.ssz a'.1) (K.ssz p' * K.ldim L) (K.ssz a.1) a'.2
    (fmul (K.ssz p' * K.ldim L) (K.ssz p * K.ldim L) (K.ssz a.1)
      (fkron (K.ssz p') (K.ssz p) (K.ldim L) (K.ldim L) h (fid (K.ldim L))) (fadj (K.ssz a.1) (K.ssz p * K.ldim L) a.2))

theorem APm_comp {p q p' : Std} {L : Lt} (hq : PIso K.ssz (K.ssz q * K.ldim L) (K.app q L)) (a a' : Std × FM)
    (h₁ h₂ : FM) :
    K.APm p p' L a a' (fmul (K.ssz p') (K.ssz q) (K.ssz p) h₂ h₁) =
      ((K.app q L).map fun a'' => fmul (K.ssz a'.1) (K.ssz a''.1) (K.ssz a.1) (K.APm q p' L a'' a' h₂)
        (K.APm p q L a a'' h₁)).sum := by
  unfold APm
  have e : ∀ a'' : Std × FM, fmul (K.ssz a'.1) (K.ssz a''.1) (K.ssz a.1)
      (fmul (K.ssz a'.1) (K.ssz p' * K.ldim L) (K.ssz a''.1) a'.2
        (fmul (K.ssz p' * K.ldim L) (K.ssz q * K.ldim L) (K.ssz a''.1)
          (fkron (K.ssz p') (K.ssz q) (K.ldim L) (K.ldim L) h₂ (fid (K.ldim L))) (fadj (K.ssz a''.1) (K.ssz q * K.ldim L) a''.2)))
      (fmul (K.ssz a''.1) (K.ssz q * K.ldim L) (K.ssz a.1) a''.2
        (fmul (K.ssz q * K.ldim L) (K.ssz p * K.ldim L) (K.ssz a.1)
          (fkron (K.ssz q) (K.ssz p) (K.ldim L) (K.ldim L) h₁ (fid (K.ldim L))) (fadj (K.ssz a.1) (K.ssz p * K.ldim L) a.2))) =
      fmul (K.ssz a'.1) (K.ssz p' * K.ldim L) (K.ssz a.1) a'.2
        (fmul (K.ssz p' * K.ldim L) (K.ssz q * K.ldim L) (K.ssz a.1)
          (fkron (K.ssz p') (K.ssz q) (K.ldim L) (K.ldim L) h₂ (fid (K.ldim L)))
          (fmul (K.ssz q * K.ldim L) (K.ssz q * K.ldim L) (K.ssz a.1) (gram (K.ssz q * K.ldim L) (K.ssz a''.1) a''.2)
            (fmul (K.ssz q * K.ldim L) (K.ssz p * K.ldim L) (K.ssz a.1)
              (fkron (K.ssz q) (K.ssz p) (K.ldim L) (K.ldim L) h₁ (fid (K.ldim L)))
              (fadj (K.ssz a.1) (K.ssz p * K.ldim L) a.2)))) := by
    intro a''
    unfold gram
    simp only [fmul_assoc]
  rw [List.map_congr_left fun a'' _ => e a'', ← fmul_lsum_right, ← fmul_lsum_right, ← fmul_lsum_left]
  unfold PIso at hq
  rw [hq, fmul_fid_l' rfl rfl, fbox_fmul' rfl rfl, fmul_kron_fid,
    fmul_assoc (K.ssz p' * K.ldim L) (K.ssz q * K.ldim L) (K.ssz p * K.ldim L) (K.ssz a.1)]

end Calc

end SymPlGH.Paper.OddMomentCertificate
