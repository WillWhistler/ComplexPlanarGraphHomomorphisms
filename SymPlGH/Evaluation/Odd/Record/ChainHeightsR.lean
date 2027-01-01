module

public import SymPlGH.Evaluation.Odd.Record.CombFamBoundsR
public import SymPlGH.Evaluation.Odd.Record.ChainHeights
public import SymPlGH.Evaluation.Odd.Record.PassHeights

/-!
# The heights of the chain of the comb over a representation

Theorem 15.20, the proof of Lemma 15.24.

Along the comb over a representation `ρ` whose word map stretches a word of `n` pieces to at most `q n` letters:

* `PhaseComp.WordMap.pieceSplit`, `PhaseComp.WordMap.value_chainOn`: the coordinates of the word of a join split into
  those of its halves, and the value of a chain composite;
* `PhaseComp.rep_sTen_applyR`: **the entries of the matrix of `y ⊗ x_g` on the prefix extended by a letter**, the
  split of the element laws (`ElemLawsR.split`) read on the test columns `e_{(r, i)} ⋆ (1 ⊗ e_j)`;
* `PhaseComp.exists_rep_sTen_boundR`: **for passage coefficients with coordinate bounds geometric in the length of
  the prefix and bounded actions of the letter families**, the bound of the matrix of `y ⊗ x_g` is the bound of the
  matrix of `y` times `c^{k + 2}` in the denominator and `c^{2 (k + 2)}` in the numerator;
* `PhaseComp.exists_zN_opBoundedR`: **the matrices of the flagged members of the chain are operators of the cubic
  budget**, when the corner elements have matrices of the quadratic budget: a flagged member of the next level is a
  projected tensor (`ElemLawsR.proj`), and at the first letter the projected matrix is the projected action of the
  letter family (`ElemLawsR.leaf`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Statement
open RecordDatum JoinCore JoinProg
open scoped BigOperators
open CombExt (pfx clsPfx length_pfx clsPfx_refines)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace PhaseComp

open _root_.SymPlGH.Evaluation.Odd.Record.Height (MatBound OpBounded exists_passRightAct_bound exists_bound_of_fintype
  matBound_pow_of_geom mul_renew_apply chain_den_le chain_num_le chain_step_exp matBound_zero pow_le_two_pow_mul
  mul_le_two_pow_add card_wordIdx_le sDen sNum sDen_pos)

variable {V : VerShared R laws}

/-! ## The coordinates of the word of a join -/

namespace WordMap

variable (ω : WordMap V)

/-- The coordinates of the word of `U ++ W` under a word map split into those of `U` and those of `W`. -/
def pieceSplit (U W : List (Fin V.pieces)) :
    WordIdx R.letterDim (ω.w (U ++ W)) ≃ WordIdx R.letterDim (ω.w U) × WordIdx R.letterDim (ω.w W) :=
  (Equiv.cast (congrArg (WordIdx R.letterDim) (ω.w_append U W))).trans (appendEquiv R.letterDim _ _)

/-- **The value of a chain composite on the word of a join under a word map.** -/
theorem value_chainOn (U W : List (Fin V.pieces)) (Y : Matrix (R.Reg × WordIdx R.letterDim (ω.w U)) (R.Reg × Unit) L.K)
    (Z : Matrix (R.Reg × WordIdx R.letterDim (ω.w W)) (R.Reg × Unit) L.K)
    (q : R.Reg × WordIdx R.letterDim (ω.w (U ++ W))) :
    RightLinVec.value (ω.chainOn U W Y Z) q =
      ∑ t, Y (q.1, (ω.pieceSplit U W q.2).1) (t, ()) * RightLinVec.value Z (t, (ω.pieceSplit U W q.2).2) :=
  RightLinVec.value_chainComp Y Z (q.1, Equiv.cast (congrArg (WordIdx R.letterDim) (ω.w_append U W)) q.2)

end WordMap

variable {A : PhaseAction V} {C : PhaseComp A} {ρ : ElemRep A} {Rch : List (Fin V.pieces) → Prop}
  {Cl : Type} [Fintype Cl] [DecidableEq Cl] {d : ℕ}

/-! ## The matrix of a tensor product with a member of a letter family -/

/-- **The entries of the matrix of `y ⊗ x_g` on the prefix of length `k + 1` extended by the next
letter** (Theorem 15.20;
the split `ElemLawsR.split` read on the test columns `e_{(r, i)} ⋆ (1 ⊗ e_j)`): with the coordinates split as
`(r, i, j)`, the entry at `((r', i', j'), (r, i, j))` is `∑_{k'} ∑_t (ρ_y ρ_t Π_{k'})((r', i'), (r, i)) ·
(X_{k'} e_j)(t, j')`, where `ρ_t` is the transported right action of the basis vector `t`. -/
theorem rep_sTen_applyR {G : List (Fin V.pieces) → Prop} {letCut : List (Fin V.pieces) → R.Reg → L.K}
    {St : ElemStaticR C ρ Rch Cl d} {a : ℕ → Fin V.pieces} {cl : ℕ → Cl}
    {Dn : ∀ k, C.NMor [] (pfx a k)} {xs : (b : Fin V.pieces) → ℕ → A.St [b]}
    (Λ : ElemLawsR G letCut St a cl Dn xs) (k : ℕ) {y : A.St (pfx a (k + 1))} (hy : A.IsOE (pfx a (k + 1)) y)
    (hc : ocut R C.comp y = y) (g : Fin d)
    (q p : R.Reg × WordIdx R.letterDim (ρ.wm.w (pfx a (k + 1) ++ [a (k + 1)]))) :
    ρ.rep (pfx a (k + 1) ++ [a (k + 1)]) (A.sTen y (xs (a (k + 1)) g)) q p =
      ∑ k' : Fin d, ∑ t, (ρ.rep (pfx a (k + 1)) y * passRightAct (R.regAlgebra laws)
          (wordPassage (R.refPassage laws) (ρ.wm.w (pfx a (k + 1)))) (Pi.single t 1) *
          St.Pi (pfx a (k + 1)) (a (k + 1)) k' g)
          (q.1, (ρ.wm.pieceSplit (pfx a (k + 1)) [a (k + 1)] q.2).1)
          (p.1, (ρ.wm.pieceSplit (pfx a (k + 1)) [a (k + 1)] p.2).1) *
        (St.Xs (a (k + 1)) k' *ᵥ RightLinVec.unitVec (ρ.wm.pieceSplit (pfx a (k + 1)) [a (k + 1)] p.2).2)
          (t, (ρ.wm.pieceSplit (pfx a (k + 1)) [a (k + 1)] q.2).2) := by
  classical
  -- the test columns `e_{(r, i)}` of the prefix and `1 ⊗ e_j` of the letter
  obtain ⟨X₁, hX₁⟩ : ∃ X₁ : Matrix (R.Reg × WordIdx R.letterDim (ρ.wm.w (pfx a (k + 1)))) (R.Reg × Unit) L.K,
      X₁ = RightLinVec.extend laws (wordPassage (R.refPassage laws) (ρ.wm.w (pfx a (k + 1))))
        (Pi.single (p.1, (ρ.wm.pieceSplit (pfx a (k + 1)) [a (k + 1)] p.2).1) 1) := ⟨_, rfl⟩
  obtain ⟨X₂, hX₂⟩ : ∃ X₂ : Matrix (R.Reg × WordIdx R.letterDim (ρ.wm.w [a (k + 1)])) (R.Reg × Unit) L.K,
      X₂ = RightLinVec.extend laws (wordPassage (R.refPassage laws) (ρ.wm.w [a (k + 1)]))
        (RightLinVec.unitVec (ρ.wm.pieceSplit (pfx a (k + 1)) [a (k + 1)] p.2).2) := ⟨_, rfl⟩
  have hX₁r : R.RightLinVec laws X₁ := hX₁ ▸ RightLinVec.rightLin_extend laws _ _
  have hX₂r : R.RightLinVec laws X₂ := hX₂ ▸ RightLinVec.rightLin_extend laws _ _
  have hv₁ : RightLinVec.value X₁ = Pi.single (p.1, (ρ.wm.pieceSplit (pfx a (k + 1)) [a (k + 1)] p.2).1) 1 := by
    rw [hX₁, RightLinVec.value_extend]
  have hv₂ : RightLinVec.value X₂ = RightLinVec.unitVec (ρ.wm.pieceSplit (pfx a (k + 1)) [a (k + 1)] p.2).2 := by
    rw [hX₂, RightLinVec.value_extend]
  -- the test column has the value `e_p`
  have hval : RightLinVec.value (ρ.wm.chainOn (pfx a (k + 1)) [a (k + 1)] X₁ X₂) = Pi.single p 1 := by
    funext q'
    have h := RightLinVec.value_chainComp_unitVec laws X₁ (ρ.wm.pieceSplit (pfx a (k + 1)) [a (k + 1)] p.2).2
      (q'.1, Equiv.cast (congrArg (WordIdx R.letterDim) (ρ.wm.w_append (pfx a (k + 1)) [a (k + 1)])) q'.2)
    rw [← hX₂, hv₁] at h
    refine h.trans ?_
    change (Pi.single (p.1, (ρ.wm.pieceSplit (pfx a (k + 1)) [a (k + 1)] p.2).1) 1 :
          R.Reg × WordIdx R.letterDim (ρ.wm.w (pfx a (k + 1))) → L.K)
        (q'.1, (ρ.wm.pieceSplit (pfx a (k + 1)) [a (k + 1)] q'.2).1) *
        (if (ρ.wm.pieceSplit (pfx a (k + 1)) [a (k + 1)] q'.2).2 =
            (ρ.wm.pieceSplit (pfx a (k + 1)) [a (k + 1)] p.2).2
          then (1 : L.K) else 0) =
      (Pi.single p 1 : R.Reg × WordIdx R.letterDim (ρ.wm.w (pfx a (k + 1) ++ [a (k + 1)])) → L.K) q'
    by_cases hq : q' = p
    · subst hq
      simp
    · have hne : ∀ h1 : (q'.1, (ρ.wm.pieceSplit (pfx a (k + 1)) [a (k + 1)] q'.2).1) =
            (p.1, (ρ.wm.pieceSplit (pfx a (k + 1)) [a (k + 1)] p.2).1),
          (ρ.wm.pieceSplit (pfx a (k + 1)) [a (k + 1)] q'.2).2 ≠
            (ρ.wm.pieceSplit (pfx a (k + 1)) [a (k + 1)] p.2).2 :=
        fun h1 h2 => hq (Prod.ext (Prod.mk.inj h1).1
          ((ρ.wm.pieceSplit (pfx a (k + 1)) [a (k + 1)]).injective (Prod.ext (Prod.mk.inj h1).2 h2)))
      rw [Pi.single_apply, Pi.single_apply, ite_eq_right hq]
      by_cases h1 : (q'.1, (ρ.wm.pieceSplit (pfx a (k + 1)) [a (k + 1)] q'.2).1) =
          (p.1, (ρ.wm.pieceSplit (pfx a (k + 1)) [a (k + 1)] p.2).1)
      · rw [ite_eq_left h1, ite_eq_right (hne h1), mul_zero]
      · rw [ite_eq_right h1, zero_mul]
  -- the split read at the row `q`
  have h := congrFun (congrArg RightLinVec.value (Λ.split k y g hy hc X₁ X₂ hX₁r hX₂r)) q
  rw [RightLinVec.value_mul, hval, Matrix.mulVec_single_one, RightLinVec.value_sum, Finset.sum_apply] at h
  refine h.trans (Finset.sum_congr rfl fun k' _ => ?_)
  rw [ρ.wm.value_chainOn]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [mul_renew_apply laws, RightLinVec.value_mul, RightLinVec.value_mul, hv₁, hv₂]
  simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [Matrix.mulVec_single_one, Matrix.col_apply]

/-- **The matrix of `y ⊗ x_g` on the prefix extended by the next letter** (Theorem 15.20): for a
word map stretching a word
of `n` pieces to at most `q n` letters, passage coefficients with a coordinate bound geometric in the length of the
word and letter families acting with one bound, the bound of the matrix of `y` on the prefix of length `k + 1`, times
`c^{k + 2}` in the denominator and `c^{2 (k + 2)}` in the numerator, for one constant `c`. -/
theorem exists_rep_sTen_boundR {qw Eπ Fπ γπ δπ Dv Bv : ℕ} (hEπ : 0 < Eπ) (hγπ : 0 < γπ) (hDv : 0 < Dv) :
    ∃ c : ℕ, ∀ {G : List (Fin V.pieces) → Prop} {letCut : List (Fin V.pieces) → R.Reg → L.K}
      (St : ElemStaticR C ρ Rch Cl d) (a : ℕ → Fin V.pieces) (cl : ℕ → Cl)
      (Dn : ∀ k, C.NMor [] (pfx a k)) (xs : (b : Fin V.pieces) → ℕ → A.St [b]),
      ElemLawsR G letCut St a cl Dn xs → (∀ U, (ρ.wm.w U).length ≤ qw * U.length) →
      (∀ (W : List (Fin V.pieces)) (b : Fin V.pieces) (k' g : Fin d),
        MatBound (recPres L) (Eπ * γπ ^ W.length) (Fπ * δπ ^ W.length) (St.Pi W b k' g)) →
      (∀ (b : Fin V.pieces) (k' : Fin d) (j : WordIdx R.letterDim (ρ.wm.w [b]))
        (q : R.Reg × WordIdx R.letterDim (ρ.wm.w [b])),
        (recPres L).CoordinateBound Dv Bv ((St.Xs b k' *ᵥ RightLinVec.unitVec j) q)) →
      ∀ (k : ℕ) (g : Fin d) (y : A.St (pfx a (k + 1))) (D B : ℕ), A.IsOE (pfx a (k + 1)) y →
        ocut R C.comp y = y → MatBound (recPres L) D B (ρ.rep (pfx a (k + 1)) y) →
          MatBound (recPres L) (D * c ^ (k + 2)) (B * c ^ (2 * (k + 2)))
            (ρ.rep (pfx a (k + 1) ++ [a (k + 1)]) (A.sTen y (xs (a (k + 1)) g))) := by
  obtain ⟨Ep, Fp, γp, δp, hEp, hγp, hp⟩ := exists_passRightAct_bound (R := R) laws
  obtain ⟨dmax, hdmax⟩ := exists_bound_of_fintype R.letterDim
  have hE : 0 < Ep * sDen (recPres L) * Eπ * sDen (recPres L) * Dv * sDen (recPres L) :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hEp (sDen_pos _)) hEπ) (sDen_pos _)) hDv)
      (sDen_pos _)
  have hγq : 0 < γp ^ qw := Nat.pow_pos hγp
  refine ⟨Ep * sDen (recPres L) * Eπ * sDen (recPres L) * Dv * sDen (recPres L) * (γp ^ qw * γπ) *
      (d * (Fintype.card R.Reg * ((recPres L).dimension * (recPres L).dimension *
        (Fintype.card R.Reg * ((recPres L).dimension * (recPres L).dimension *
          (Fintype.card R.Reg * ((recPres L).dimension * (recPres L).dimension * Fp * sNum (recPres L))) * Fπ *
            sNum (recPres L))) * Bv * sNum (recPres L))) + 1) *
      ((dmax + 1) ^ qw * (dmax + 1) ^ qw * ((δp + 1) * γp) ^ qw * δπ + 1),
    fun {G letCut} St a cl Dn xs Λ hq hPi hXs k g y D B hy hc hS => ?_⟩
  have hlen : (pfx a (k + 1)).length = k + 1 := length_pfx a (k + 1)
  have hℓ : (ρ.wm.w (pfx a (k + 1))).length ≤ qw * (k + 1) := by
    have h := hq (pfx a (k + 1))
    rwa [hlen] at h
  have hG := matBound_pow_of_geom (n := k + 1) hE (Nat.mul_pos hγq hγπ) (D := D) (B := B)
    (F := d * (Fintype.card R.Reg * ((recPres L).dimension * (recPres L).dimension *
        (Fintype.card R.Reg * ((recPres L).dimension * (recPres L).dimension *
          (Fintype.card R.Reg * ((recPres L).dimension * (recPres L).dimension * Fp * sNum (recPres L))) * Fπ *
            sNum (recPres L))) * Bv * sNum (recPres L))))
    (δ := (dmax + 1) ^ qw * (dmax + 1) ^ qw * ((δp + 1) * γp) ^ qw * δπ)
    (X := ρ.rep (pfx a (k + 1) ++ [a (k + 1)]) (A.sTen y (xs (a (k + 1)) g)))
  refine hG ?_
  -- the transported right actions on the word of the prefix, at the exponent of its pieces
  have hp' : ∀ t : R.Reg, MatBound (recPres L) (Ep * (γp ^ qw) ^ (k + 1)) (Fp * (((δp + 1) * γp) ^ qw) ^ (k + 1))
      (passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) (ρ.wm.w (pfx a (k + 1))))
        (Pi.single t 1)) := by
    intro t
    have h := hp (ρ.wm.w (pfx a (k + 1))) t
    obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hℓ
    refine (h.scale (γp ^ e) (Nat.pow_pos hγp)).of_eq_le ?_ ?_
    · rw [← pow_mul, he, pow_add]
      ring
    · rw [← pow_mul, he]
      calc Fp * δp ^ (ρ.wm.w (pfx a (k + 1))).length * γp ^ e
          ≤ Fp * ((δp + 1) ^ ((ρ.wm.w (pfx a (k + 1))).length + e) *
              γp ^ ((ρ.wm.w (pfx a (k + 1))).length + e)) := by
            rw [mul_assoc]
            refine Nat.mul_le_mul_left _ (Nat.mul_le_mul ?_ ?_)
            · exact (Nat.pow_le_pow_left (Nat.le_succ δp) _).trans
                (Nat.pow_le_pow_right (Nat.succ_pos δp) (Nat.le_add_right _ _))
            · exact Nat.pow_le_pow_right hγp (Nat.le_add_left _ _)
        _ = Fp * ((δp + 1) * γp) ^ ((ρ.wm.w (pfx a (k + 1))).length + e) := by rw [mul_pow]
  have hπ' : ∀ k' : Fin d, MatBound (recPres L) (Eπ * γπ ^ (k + 1)) (Fπ * δπ ^ (k + 1))
      (St.Pi (pfx a (k + 1)) (a (k + 1)) k' g) := by
    intro k'
    have h := hPi (pfx a (k + 1)) (a (k + 1)) k' g
    rwa [hlen] at h
  have hcard : Fintype.card (R.Reg × WordIdx R.letterDim (ρ.wm.w (pfx a (k + 1)))) ≤
      Fintype.card R.Reg * ((dmax + 1) ^ qw) ^ (k + 1) := by
    rw [Fintype.card_prod, ← pow_mul]
    refine Nat.mul_le_mul_left _ ((card_wordIdx_le R.letterDim hdmax _).trans ?_)
    exact (Nat.pow_le_pow_left (Nat.le_succ dmax) _).trans (Nat.pow_le_pow_right (Nat.succ_pos dmax) hℓ)
  have hpos : 0 < D * (Ep * (γp ^ qw) ^ (k + 1)) * sDen (recPres L) * (Eπ * γπ ^ (k + 1)) * sDen (recPres L) * Dv *
      sDen (recPres L) :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hS.1
      (Nat.mul_pos hEp (Nat.pow_pos hγq))) (sDen_pos _)) (Nat.mul_pos hEπ (Nat.pow_pos hγπ))) (sDen_pos _)) hDv)
      (sDen_pos _)
  have hM : MatBound (recPres L)
      (D * (Ep * (γp ^ qw) ^ (k + 1)) * sDen (recPres L) * (Eπ * γπ ^ (k + 1)) * sDen (recPres L) * Dv *
        sDen (recPres L))
      (d * (Fintype.card R.Reg * ((recPres L).dimension * (recPres L).dimension *
        (Fintype.card (R.Reg × WordIdx R.letterDim (ρ.wm.w (pfx a (k + 1)))) * ((recPres L).dimension *
          (recPres L).dimension * (Fintype.card (R.Reg × WordIdx R.letterDim (ρ.wm.w (pfx a (k + 1)))) *
            ((recPres L).dimension * (recPres L).dimension * B * (Fp * (((δp + 1) * γp) ^ qw) ^ (k + 1)) *
              sNum (recPres L))) * (Fπ * δπ ^ (k + 1)) * sNum (recPres L))) * Bv * sNum (recPres L))))
      (ρ.rep (pfx a (k + 1) ++ [a (k + 1)]) (A.sTen y (xs (a (k + 1)) g))) := by
    refine ⟨hpos, fun q p => ?_⟩
    rw [rep_sTen_applyR Λ k hy hc g q p]
    have hterm := fun (k' : Fin d) (t : R.Reg) =>
      (((hS.mul (hp' t)).mul (hπ' k')).2 (q.1, (ρ.wm.pieceSplit (pfx a (k + 1)) [a (k + 1)] q.2).1)
        (p.1, (ρ.wm.pieceSplit (pfx a (k + 1)) [a (k + 1)] p.2).1)).mul (recPres L)
          (hXs (a (k + 1)) k' (ρ.wm.pieceSplit (pfx a (k + 1)) [a (k + 1)] p.2).2
            (t, (ρ.wm.pieceSplit (pfx a (k + 1)) [a (k + 1)] q.2).2))
    have hin := fun k' => Presentation.CoordinateBound.finset_sum (recPres L) Finset.univ _ _ _ hpos
      fun t _ => hterm k' t
    have hout := Presentation.CoordinateBound.finset_sum (recPres L) Finset.univ _ _ _ hpos fun k' _ => hin k'
    refine hout.mono_numerator (recPres L) (Nat.mul_le_mul ?_ (le_of_eq ?_))
    · rw [Finset.card_univ, Fintype.card_fin]
    · rw [Finset.card_univ]
  refine hM.of_eq_le (by ring) ?_
  calc _ ≤ d * (Fintype.card R.Reg * ((recPres L).dimension * (recPres L).dimension *
        (Fintype.card R.Reg * ((dmax + 1) ^ qw) ^ (k + 1) * ((recPres L).dimension * (recPres L).dimension *
          (Fintype.card R.Reg * ((dmax + 1) ^ qw) ^ (k + 1) * ((recPres L).dimension * (recPres L).dimension * B *
            (Fp * (((δp + 1) * γp) ^ qw) ^ (k + 1)) * sNum (recPres L))) * (Fπ * δπ ^ (k + 1)) *
              sNum (recPres L))) * Bv * sNum (recPres L))) := by
        gcongr
    _ = _ := by ring

/-- **The matrices of the flagged members of the chain of the prefixes are operators of the cubic
budget** (Theorem 15.20):
for a word map stretching a word of `n` pieces to at most `q n` letters, passage coefficients with coordinate bounds
geometric in the length of the word and letter families acting with fixed bounds, one budget `Ko` serves every comb
whose corner elements have matrices of the quadratic budget `Kq`, every record and every level. -/
theorem exists_zN_opBoundedR (hd : 0 < d) {qw Eπ Fπ γπ δπ Dv Bv Dx Bx : ℕ} (hEπ : 0 < Eπ) (hγπ : 0 < γπ)
    (hDv : 0 < Dv) (Kq : ℕ) :
    ∃ Ko : ℕ, ∀ {G : List (Fin V.pieces) → Prop} {letCut : List (Fin V.pieces) → R.Reg → L.K}
      (St : ElemStaticR C ρ Rch Cl d) (a : ℕ → Fin V.pieces) (cl : ℕ → Cl)
      (Dn : ∀ k, C.NMor [] (pfx a k)) (xs : (b : Fin V.pieces) → ℕ → A.St [b]),
      ElemLawsR G letCut St a cl Dn xs → (∀ U, (ρ.wm.w U).length ≤ qw * U.length) →
      (∀ (W : List (Fin V.pieces)) (b : Fin V.pieces) (k' g : Fin d),
        MatBound (recPres L) (Eπ * γπ ^ W.length) (Fπ * δπ ^ W.length) (St.Pi W b k' g)) →
      (∀ (b : Fin V.pieces) (k' : Fin d) (j : WordIdx R.letterDim (ρ.wm.w [b]))
        (q : R.Reg × WordIdx R.letterDim (ρ.wm.w [b])),
        (recPres L).CoordinateBound Dv Bv ((St.Xs b k' *ᵥ RightLinVec.unitVec j) q)) →
      (∀ (b : Fin V.pieces) (k' : Fin d), MatBound (recPres L) Dx Bx (St.Xs b k')) →
      (∀ k, ∃ D B : ℕ, MatBound (recPres L) D B (ρ.rep (pfx a k) (Dn k).1) ∧
        D ≤ 2 ^ (Kq * (k + 1) ^ 2) ∧ B ≤ 2 ^ (Kq * (k + 1) ^ 2)) →
      ∀ (hist : List (CChain.Entry L.K)) (k c : ℕ),
        OpBounded Ko k (ρ.rep (pfx a k) (CChain.zN d (C.elemT a (fun j => (Dn j).1) xs)
          (elemOne a (fun j => (Dn j).1)) hist k c)) := by
  obtain ⟨c, hc⟩ := exists_rep_sTen_boundR (C := C) (ρ := ρ) (Rch := Rch) (Cl := Cl) (d := d) (qw := qw) hEπ hγπ hDv
    (Fπ := Fπ) (δπ := δπ) (Bv := Bv)
  obtain ⟨dmax, hdmax⟩ := exists_bound_of_fintype R.letterDim
  obtain ⟨lam, hlam⟩ : ∃ lam : ℕ, lam = Nat.size (c + Fintype.card R.Reg + (dmax + 1) ^ qw +
      (recPres L).dimension + sDen (recPres L) + sNum (recPres L) + Dx + Bx) := ⟨_, rfl⟩
  have hΛ : c + Fintype.card R.Reg + (dmax + 1) ^ qw + (recPres L).dimension + sDen (recPres L) +
      sNum (recPres L) + Dx + Bx < 2 ^ lam := by
    rw [hlam]
    exact Nat.lt_size_self _
  have hc' : c ≤ 2 ^ lam := by omega
  have hc₀ : Fintype.card R.Reg ≤ 2 ^ lam := by omega
  have hdm' : (dmax + 1) ^ qw ≤ 2 ^ lam := by omega
  have hdim : (recPres L).dimension ≤ 2 ^ lam := by omega
  have hsD : sDen (recPres L) ≤ 2 ^ lam := by omega
  have hsN : sNum (recPres L) ≤ 2 ^ lam := by omega
  have hDx : Dx ≤ 2 ^ lam := by omega
  have hBx : Bx ≤ 2 ^ lam := by omega
  refine ⟨3 * Kq + 14 * lam, fun {G letCut} St a cl Dn xs Λ hqw hPi hXs hXsM hq hist k => ?_⟩
  have hcard : ∀ (k : ℕ),
      Fintype.card (R.Reg × WordIdx R.letterDim (ρ.wm.w (pfx a k))) ≤ 2 ^ (lam * (k + 1)) := by
    intro k
    rw [Fintype.card_prod]
    have hw := card_wordIdx_le R.letterDim hdmax (ρ.wm.w (pfx a k))
    have hℓ : (ρ.wm.w (pfx a k)).length ≤ qw * k := by
      have h := hqw (pfx a k)
      rwa [length_pfx] at h
    have hw' : Fintype.card (WordIdx R.letterDim (ρ.wm.w (pfx a k))) ≤ ((dmax + 1) ^ qw) ^ k := by
      rw [← pow_mul]
      exact hw.trans ((Nat.pow_le_pow_left (Nat.le_succ dmax) _).trans (Nat.pow_le_pow_right (Nat.succ_pos dmax) hℓ))
    calc Fintype.card R.Reg * Fintype.card (WordIdx R.letterDim (ρ.wm.w (pfx a k)))
        ≤ 2 ^ lam * 2 ^ (lam * k) := Nat.mul_le_mul hc₀ (hw'.trans (pow_le_two_pow_mul hdm'))
      _ = 2 ^ (lam * (k + 1)) := by
        rw [← pow_add]
        congr 1
        ring
  have hKo : 2 * Kq + 14 * lam ≤ 3 * Kq + 14 * lam := by omega
  have hKq : Kq ≤ 3 * Kq + 14 * lam := by omega
  -- the corner elements
  have hone : ∀ k, OpBounded (3 * Kq + 14 * lam) k (ρ.rep (pfx a k) (Dn k).1) := by
    intro k
    obtain ⟨D, B, hm, hD, hB⟩ := hq k
    have hle : 2 ^ (Kq * (k + 1) ^ 2) ≤ 2 ^ ((3 * Kq + 14 * lam) * (k + 1) ^ 3) :=
      Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul hKq (Nat.pow_le_pow_right (Nat.succ_pos k) (by norm_num)))
    exact ⟨D, B, hm, hD.trans hle, hB.trans hle⟩
  -- the zero element
  have hzero : ∀ (K : List (Fin V.pieces)) (k : ℕ), OpBounded (3 * Kq + 14 * lam) k (ρ.rep K 0) := by
    intro K k
    rw [show ρ.rep K 0 = 0 from (ElemRep.repL_apply Λ.hρ K 0).symm.trans (map_zero _)]
    exact ⟨1, 0, matBound_zero, Nat.one_le_two_pow, Nat.zero_le _⟩
  induction k with
  | zero =>
    intro c'
    simp only [CChain.zN]
    split_ifs
    · exact hone 0
    · exact hzero _ 0
  | succ k ih =>
    intro c'
    simp only [CChain.zN]
    split_ifs with h1 h2
    · exact hone (k + 1)
    · -- the projected tensor of a flagged member of level `k` with a member of the letter
      have hg : ((CChain.sigAt hist k).getD c' 0 - 1) % d < d := Nat.mod_lt _ hd
      obtain ⟨hy, hyc⟩ := isOE_zN_nmor Λ.hA Dn Λ.isOE_xs hist k (((CChain.sigAt hist k).getD c' 0 - 1) / d)
      obtain ⟨Dq, Bq, hqm, hDq, hBq⟩ := hq (k + 1)
      rw [Λ.proj k _ _ hy]
      rcases k with _ | k
      · -- the first letter: its projected matrix is the projected action of its letter family
        by_cases he : ((CChain.sigAt hist 0).getD c' 0 - 1) / d = 0
        · have hy0 : CChain.zN d (C.elemT a (fun j => (Dn j).1) xs)
              (elemOne a (fun j => (Dn j).1)) hist 0 (((CChain.sigAt hist 0).getD c' 0 - 1) / d) =
              (Dn 0).1 := by
            simp only [CChain.zN, he, ite_true]
            rfl
          rw [hy0]
          have hX := hXsM (a 0) ⟨_, hg⟩
          have key : OpBounded (3 * Kq + 14 * lam) (0 + 1)
              (ρ.rep [a 0] (Dn 1).1 * St.Xs (a 0) ⟨_, hg⟩ * ρ.rep [a 0] (Dn 1).1) := by
            refine ⟨_, _, (hqm.mul hX).mul hqm, ?_, ?_⟩
            · have h := mul_le_two_pow_add (mul_le_two_pow_add (mul_le_two_pow_add (mul_le_two_pow_add hDq hDx)
                hsD) hDq) hsD
              exact h.trans (Nat.pow_le_pow_right (by norm_num) (by norm_num; omega))
            · have h := mul_le_two_pow_add (hcard (0 + 1)) (mul_le_two_pow_add (mul_le_two_pow_add
                (mul_le_two_pow_add (mul_le_two_pow_add hdim hdim) (mul_le_two_pow_add (hcard (0 + 1))
                  (mul_le_two_pow_add (mul_le_two_pow_add (mul_le_two_pow_add (mul_le_two_pow_add hdim hdim) hBq)
                    hBx) hsN))) hBq) hsN)
              exact h.trans (Nat.pow_le_pow_right (by norm_num) (by norm_num; omega))
          exact (congrArg (fun M => OpBounded (3 * Kq + 14 * lam) (0 + 1) M) (Λ.leaf ⟨_, hg⟩)).mpr key
        · have hy0 : CChain.zN d (C.elemT a (fun j => (Dn j).1) xs)
              (elemOne a (fun j => (Dn j).1)) hist 0 (((CChain.sigAt hist 0).getD c' 0 - 1) / d) = 0 := by
            simp only [CChain.zN, he, ite_false]
          rw [hy0]
          have hz : A.sTen (0 : A.St (pfx a 0)) (xs (a 0) (((CChain.sigAt hist 0).getD c' 0 - 1) % d)) = 0 := by
            have h := PhaseAction.sTen_smul_left (A := A) (0 : L.K) (0 : A.St (pfx a 0))
              (xs (a 0) (((CChain.sigAt hist 0).getD c' 0 - 1) % d))
            rwa [zero_smul, zero_smul] at h
          have h0 : ρ.rep (pfx a (0 + 1)) (0 : A.St (pfx a 0 ++ [a 0])) = 0 :=
            (ElemRep.repL_apply Λ.hρ (pfx a (0 + 1)) 0).symm.trans (map_zero _)
          rw [hz, h0, Matrix.mul_zero, Matrix.zero_mul]
          exact ⟨1, 0, matBound_zero, Nat.one_le_two_pow, Nat.zero_le _⟩
      · -- a further letter: the split of the matrix
        obtain ⟨D, B, hyB, hD, hB⟩ := ih (((CChain.sigAt hist (k + 1)).getD c' 0 - 1) / d)
        have hS := hc St a cl Dn xs Λ hqw hPi hXs k ⟨_, hg⟩ _ D B hy hyc hyB
        refine ⟨_, _, (hqm.mul hS).mul hqm, ?_, ?_⟩
        · exact (chain_den_le hDq hD hc' hsD).trans (Nat.pow_le_pow_right (by norm_num) (chain_step_exp hKo))
        · exact (chain_num_le (hcard (k + 1 + 1)) hdim hBq hB hc' hsN).trans
            (Nat.pow_le_pow_right (by norm_num) (chain_step_exp hKo))
    · exact hzero _ (k + 1)

end PhaseComp

end SymPlGH.Evaluation.Odd.Record
