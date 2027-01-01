module

public import SymPlGH.Paper.OddMomentCertificateCalcCat
public import SymPlGH.Paper.OddMomentCertificateCalcModel

/-!
# The spaces `ctx` of Section 43.2

The members `(b ⊗ 1_{U'})(1_{R_i} ⊗ f)` of the spaces `ctx(R_i U, R_{i'} U')` of (43.ctx), written with
the maps between strings of `OddMomentCertificateCalcCat` (`Calc.term`); with Lemma 43.1 the maps `f`
of `𝔈` may be taken generated (`Calc.ctx_eq`).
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

/-- The remainder `R_i` as a string (`R_0` the empty string). -/
def rl (i : Option ℕ) : List Lt := i.elim [] fun l => [Lt.rem l]

/-- A string of exchangeable wires as a string of wires. -/
def ux (U : List Bool) : List Lt := U.map Lt.ex

theorem stdL_eq (p : Std) : stdL p = rl p.1 ++ ux p.2 := rfl

theorem ux_append (U V : List Bool) : ux (U ++ V) = ux U ++ ux V := List.map_append

theorem ux_nil : ux [] = [] := rfl

theorem ssz_eq (p : Std) : K.ssz p = K.sz (rl p.1 ++ ux p.2) := rfl

theorem ssz_nil (i : Option ℕ) : K.ssz (i, []) = K.sz (rl i) := by
  rw [ssz_eq]; simp [ux]

theorem xsz_eq (U : List Bool) : K.xsz U = K.sz (ux U) := rfl

/-- **The member `(b ⊗ 1_{U'})(1_{R_i} ⊗ f)` of `ctx(R_i U, R_{i'} U')`** for a map `b : R_i B → R_{i'}`
and `f : U → B U'`. -/
def term (i i' : Option ℕ) (U U' B : List Bool) (bm f : FM) : FM :=
  K.C (rl i ++ ux U) (rl i ++ ux (B ++ U')) (rl i' ++ ux U')
    (K.J (rl i ++ ux B) (rl i') (ux U') (ux U') bm (K.I (ux U')))
    (K.J (rl i) (rl i) (ux U) (ux (B ++ U')) (K.I (rl i)) f)

/-- The generating members of `ctx`, with generated maps of `𝔈`. -/
def TS (p p' : Std) : Set FM :=
  {h | ∃ b ∈ K.lmaps, b.1 = p.1 ∧ b.2.2.1 = p'.1 ∧ ∃ f, K.GenX p.2 (b.2.1 ++ p'.2) f ∧
    h = K.term p.1 p'.1 p.2 p'.2 b.2.1 b.2.2.2 f}

theorem term_eq (i i' : Option ℕ) (U U' B : List Bool) (bm f : FM) :
    fmul (K.ssz (i', U')) (K.ssz (i, B ++ U')) (K.ssz (i, U))
      (fkron (K.ssz (i', [])) (K.ssz (i, B)) (K.xsz U') (K.xsz U') bm (fid (K.xsz U')))
      (fkron (K.ssz (i, [])) (K.ssz (i, [])) (K.xsz (B ++ U')) (K.xsz U) (fid (K.ssz (i, []))) f) =
    K.term i i' U U' B bm f := by
  rw [ssz_nil, ssz_nil]; rfl

theorem term_Bx (i i' : Option ℕ) (U U' B : List Bool) (bm f : FM) :
    K.term i i' U U' B bm (K.Bx (ux U) (ux (B ++ U')) f) = K.term i i' U U' B bm f := by
  unfold term; rw [J_Bx_r]

variable {K}

/-- **With Lemma 43.1 the maps of `𝔈` in `ctx` may be taken generated.** -/
theorem ctx_eq (hX : K.ExRel) (hsym : K.calcShape.SymChecks K.calcA) (p p' : Std) :
    K.ctx p p' = Submodule.span ℂ (K.TS p p') := by
  obtain ⟨i, U⟩ := p
  obtain ⟨i', U'⟩ := p'
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro h ⟨b, hb, h1, h2, f, hf, rfl⟩
    refine Submodule.subset_span ⟨b, hb, h1, h2, f, K.genX_of_ex hf, ?_⟩
    dsimp only at h1 h2 ⊢
    rw [h2]
    exact K.term_eq _ _ _ _ _ _ _
  · refine Submodule.span_le.2 ?_
    rintro h ⟨b, hb, h1, h2, f, hf, rfl⟩
    obtain ⟨G, hG, hGe⟩ := K.ex_of_genX hX hsym hf
    refine Submodule.subset_span ⟨b, hb, h1, h2, G, hG, ?_⟩
    dsimp only at h1 h2 ⊢
    rw [h2, term_eq, ← term_Bx K _ _ _ _ _ _ G, ← term_Bx K _ _ _ _ _ _ f]
    exact congrArg _ hGe.symm


end Calc

/-- Proves an equality of dimensions of strings. -/
syntax "sz_ring" : tactic
macro_rules
  | `(tactic| sz_ring) => `(tactic| first | rfl | (simp only [Calc.sz_append, Calc.sz_cons, Calc.sz_nil, Calc.ux, List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.cons_append, List.nil_append, List.append_nil, Nat.mul_one, Nat.one_mul, Nat.mul_assoc]; done) | (simp only [Calc.sz_append, Calc.sz_cons, Calc.sz_nil, Calc.ux, List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.cons_append, List.nil_append, List.append_nil, Nat.mul_one, Nat.one_mul]; ring))

/-- Proves that two maps between strings agree, when they differ only in the strings of equal dimension. -/
syntax "cat_sz" : tactic
macro_rules
  | `(tactic| cat_sz) => `(tactic| first | (simp only [Calc.ux_append, List.append_assoc, List.append_nil, List.nil_append, Calc.ux_nil]; done) | (simp only [Calc.C, Calc.J, Calc.I, Calc.A, Calc.Bx]; congr 1 <;> sz_ring))

namespace Calc

variable (K : Calc)

/-- **Juxtaposition with exchangeable wires on the right.** -/
theorem term_rjux (i i' : Option ℕ) (U U' B W : List Bool) (bm f : FM) :
    K.J (rl i ++ ux U) (rl i' ++ ux U') (ux W) (ux W) (K.term i i' U U' B bm f) (K.I (ux W)) =
      K.term i i' (U ++ W) (U' ++ W) B bm (K.J (ux U) (ux (B ++ U')) (ux W) (ux W) f (K.I (ux W))) := by
  unfold term
  rw [J_I_C_l, J_assoc (rl i) (rl i) (ux U) (ux (B ++ U')) (ux W) (ux W)]
  have e : K.J (rl i ++ ux (B ++ U')) (rl i' ++ ux U') (ux W) (ux W) (K.J (rl i ++ ux B) (rl i') (ux U') (ux U') bm
      (K.I (ux U'))) (K.I (ux W)) = K.J ((rl i ++ ux B) ++ ux U') (rl i' ++ ux U') (ux W) (ux W)
        (K.J (rl i ++ ux B) (rl i') (ux U') (ux U') bm (K.I (ux U'))) (K.I (ux W)) := by cat_sz
  rw [e, J_assoc, J_I]
  cat_sz

end Calc

end SymPlGH.Paper.OddMomentCertificate
