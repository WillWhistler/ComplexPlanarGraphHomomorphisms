module

public import SymPlGH.Evaluation.Odd.Record.CombFamBoundsAt
public import SymPlGH.Evaluation.Odd.Record.ChainHeights
public import SymPlGH.Evaluation.Odd.Record.PassHeights

/-!
# The heights of the chain of the comb at a member of a family

See Section 15.

Along the comb of a word read at the member `i₀`:

* `PhaseWire.sAct_sTen_applyAt`: **the entries of the action of `y ⊗ x_g` on the prefix extended by a letter**, the
  split of the action (`ElemLaws.split`) read on the test columns `e_{(r, i)} ⋆ (1 ⊗ e_j)`: sums over the passage
  coefficients and the registers of products of entries of the action of `y`, of the transported right actions of the
  basis vectors, of the passage coefficients and of the actions of the letter family;
* `PhaseWire.exists_sAct_sTen_boundAt`: **for passage coefficients with coordinate bounds geometric in the length of
  the prefix and bounded actions of the letter families**, the bound of the action of `y ⊗ x_g` is the bound of the
  action of `y` times `c^{k + 2}` in the denominator and `c^{2 (k + 2)}` in the numerator;
* `PhaseWire.exists_zN_opBoundedAt`: **the actions of the flagged members of the chain are operators of the cubic
  budget**, when the corner projections have actions of the quadratic budget: a flagged member of the next level is a
  projected tensor `𝔇 (y ⊗ x_g) 𝔇` (`ElemLaws.proj`), and at the first letter the projected action is the projected
  action of the letter family (`ElemLaws.leaf`).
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

namespace PhaseWire

open VerShared (opCoords classAverageOp chainOn)
open _root_.SymPlGH.Evaluation.Odd.Record.Height (MatBound OpBounded exists_passRightAct_bound exists_bound_of_fintype
  matBound_pow_of_geom mul_renew_apply chain_den_le chain_num_le chain_step_exp matBound_zero pow_le_two_pow_mul
  mul_le_two_pow_add exists_coordinateBound_fintype card_wordIdx_le sDen sNum sDen_pos)

variable {V : VerShared R laws} {A : PhaseAction V} {Wa : PhaseWire A} {F : PhaseFamily A} {i₀ : F.ι}
  {Cl : Type} [Fintype Cl] [DecidableEq Cl] {d : ℕ}

/-- **The entries of the action of `y ⊗ x_g` on the prefix of length `k + 1` extended by the next
letter** (Theorem 15.20;
the split `ElemLaws.split` read on the test columns `e_{(r, i)} ⋆ (1 ⊗ e_j)`): with the coordinates split as
`(r, i, j)`, the entry at `((r', i', j'), (r, i, j))` is `∑_{k'} ∑_t (A_y ρ_t Π_{k'})((r', i'), (r, i)) ·
(X_{k'} e_j)(t, j')`, where `ρ_t` is the transported right action of the basis vector `t`. -/
theorem sAct_sTen_applyAt {St : F.ElemStatic i₀ Cl d} {a : ℕ → Fin V.pieces} {cl : ℕ → Cl}
    {Dn : ∀ k, (F.F i₀).NMor [] (pfx a k)} {xs : (b : Fin V.pieces) → ℕ → A.St [b]}
    (Λ : ElemLaws Wa St a cl Dn xs) (k : ℕ) (hs : (F.trm i₀ (pfx a (k + 1))).isSome) {y : A.St (pfx a (k + 1))}
    (hy : A.IsOE (pfx a (k + 1)) y) (hc : ocut R (F.F i₀).comp y = y) (g : Fin d)
    (q p : R.Reg × WordIdx R.letterDim ((pfx a (k + 1) ++ [a (k + 1)]).map V.base)) :
    Wa.sAct (pfx a (k + 1) ++ [a (k + 1)]) (A.sTen y (xs (a (k + 1)) g)) q p =
      ∑ k' : Fin d, ∑ t, (Wa.sAct (pfx a (k + 1)) y * passRightAct (R.regAlgebra laws)
          (wordPassage (R.refPassage laws) ((pfx a (k + 1)).map V.base)) (Pi.single t 1) *
          St.Pi (pfx a (k + 1)) (a (k + 1)) k' g)
          (q.1, (V.pieceSplit (pfx a (k + 1)) [a (k + 1)] q.2).1)
          (p.1, (V.pieceSplit (pfx a (k + 1)) [a (k + 1)] p.2).1) *
        (St.Xs (a (k + 1)) k' *ᵥ RightLinVec.unitVec (V.pieceSplit (pfx a (k + 1)) [a (k + 1)] p.2).2)
          (t, (V.pieceSplit (pfx a (k + 1)) [a (k + 1)] q.2).2) := by
  classical
  -- the test columns `e_{(r, i)}` of the prefix and `1 ⊗ e_j` of the letter
  obtain ⟨X₁, hX₁⟩ : ∃ X₁ : Matrix (R.Reg × WordIdx R.letterDim ((pfx a (k + 1)).map V.base)) (R.Reg × Unit) L.K,
      X₁ = RightLinVec.extend laws (wordPassage (R.refPassage laws) ((pfx a (k + 1)).map V.base))
        (Pi.single (p.1, (V.pieceSplit (pfx a (k + 1)) [a (k + 1)] p.2).1) 1) := ⟨_, rfl⟩
  obtain ⟨X₂, hX₂⟩ : ∃ X₂ : Matrix (R.Reg × WordIdx R.letterDim ([a (k + 1)].map V.base)) (R.Reg × Unit) L.K,
      X₂ = RightLinVec.extend laws (wordPassage (R.refPassage laws) ([a (k + 1)].map V.base))
        (RightLinVec.unitVec (V.pieceSplit (pfx a (k + 1)) [a (k + 1)] p.2).2) := ⟨_, rfl⟩
  have hX₁r : R.RightLinVec laws X₁ := hX₁ ▸ RightLinVec.rightLin_extend laws _ _
  have hX₂r : R.RightLinVec laws X₂ := hX₂ ▸ RightLinVec.rightLin_extend laws _ _
  have hv₁ : RightLinVec.value X₁ = Pi.single (p.1, (V.pieceSplit (pfx a (k + 1)) [a (k + 1)] p.2).1) 1 := by
    rw [hX₁, RightLinVec.value_extend]
  have hv₂ : RightLinVec.value X₂ = RightLinVec.unitVec (V.pieceSplit (pfx a (k + 1)) [a (k + 1)] p.2).2 := by
    rw [hX₂, RightLinVec.value_extend]
  -- the test column has the value `e_p`
  have hval : RightLinVec.value (V.chainOn (pfx a (k + 1)) [a (k + 1)] X₁ X₂) = Pi.single p 1 := by
    funext q'
    have h := RightLinVec.value_chainComp_unitVec laws X₁ (V.pieceSplit (pfx a (k + 1)) [a (k + 1)] p.2).2
      (q'.1, Equiv.cast (congrArg (WordIdx R.letterDim) (V.mapAppend (pfx a (k + 1)) [a (k + 1)])) q'.2)
    rw [← hX₂, hv₁] at h
    refine h.trans ?_
    change (Pi.single (p.1, (V.pieceSplit (pfx a (k + 1)) [a (k + 1)] p.2).1) 1 :
          R.Reg × WordIdx R.letterDim ((pfx a (k + 1)).map V.base) → L.K)
        (q'.1, (V.pieceSplit (pfx a (k + 1)) [a (k + 1)] q'.2).1) *
        (if (V.pieceSplit (pfx a (k + 1)) [a (k + 1)] q'.2).2 = (V.pieceSplit (pfx a (k + 1)) [a (k + 1)] p.2).2
          then (1 : L.K) else 0) =
      (Pi.single p 1 : R.Reg × WordIdx R.letterDim ((pfx a (k + 1) ++ [a (k + 1)]).map V.base) → L.K) q'
    by_cases hq : q' = p
    · subst hq
      simp
    · have hne : ∀ h1 : (q'.1, (V.pieceSplit (pfx a (k + 1)) [a (k + 1)] q'.2).1) =
            (p.1, (V.pieceSplit (pfx a (k + 1)) [a (k + 1)] p.2).1),
          (V.pieceSplit (pfx a (k + 1)) [a (k + 1)] q'.2).2 ≠ (V.pieceSplit (pfx a (k + 1)) [a (k + 1)] p.2).2 :=
        fun h1 h2 => hq (Prod.ext (Prod.mk.inj h1).1
          ((V.pieceSplit (pfx a (k + 1)) [a (k + 1)]).injective (Prod.ext (Prod.mk.inj h1).2 h2)))
      rw [Pi.single_apply, Pi.single_apply, ite_eq_right hq]
      by_cases h1 : (q'.1, (V.pieceSplit (pfx a (k + 1)) [a (k + 1)] q'.2).1) =
          (p.1, (V.pieceSplit (pfx a (k + 1)) [a (k + 1)] p.2).1)
      · rw [ite_eq_left h1, ite_eq_right (hne h1), mul_zero]
      · rw [ite_eq_right h1, zero_mul]
  -- the split read at the row `q`
  have h := congrFun (congrArg RightLinVec.value (Λ.split k y g hy hc X₁ X₂ hX₁r hX₂r hs)) q
  rw [RightLinVec.value_mul, hval, Matrix.mulVec_single_one, RightLinVec.value_sum, Finset.sum_apply] at h
  refine h.trans (Finset.sum_congr rfl fun k' _ => ?_)
  rw [V.value_chainOn]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [mul_renew_apply laws, RightLinVec.value_mul, RightLinVec.value_mul, hv₁, hv₂]
  simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [Matrix.mulVec_single_one, Matrix.col_apply]

/-- **The action of `y ⊗ x_g` on the prefix extended by the next letter** (Theorem 15.20): for
passage coefficients with a
coordinate bound geometric in the length of the word and letter families acting with one bound, the bound of the
action of `y` on the prefix of length `k + 1`, times `c^{k + 2}` in the denominator and `c^{2 (k + 2)}` in the
numerator, for one constant `c`. -/
theorem exists_sAct_sTen_boundAt {Eπ Fπ γπ δπ Dv Bv : ℕ} (hEπ : 0 < Eπ) (hγπ : 0 < γπ) (hDv : 0 < Dv) :
    ∃ c : ℕ, ∀ (St : F.ElemStatic i₀ Cl d) (a : ℕ → Fin V.pieces) (cl : ℕ → Cl)
      (Dn : ∀ k, (F.F i₀).NMor [] (pfx a k)) (xs : (b : Fin V.pieces) → ℕ → A.St [b]),
      ElemLaws Wa St a cl Dn xs →
      (∀ (W : List (Fin V.pieces)) (b : Fin V.pieces) (k' g : Fin d),
        MatBound (recPres L) (Eπ * γπ ^ W.length) (Fπ * δπ ^ W.length) (St.Pi W b k' g)) →
      (∀ (b : Fin V.pieces) (k' : Fin d) (j : WordIdx R.letterDim ([b].map V.base))
        (q : R.Reg × WordIdx R.letterDim ([b].map V.base)),
        (recPres L).CoordinateBound Dv Bv ((St.Xs b k' *ᵥ RightLinVec.unitVec j) q)) →
      ∀ (k : ℕ) (g : Fin d) (y : A.St (pfx a (k + 1))) (D B : ℕ), (F.trm i₀ (pfx a (k + 1))).isSome →
        A.IsOE (pfx a (k + 1)) y → ocut R (F.F i₀).comp y = y → MatBound (recPres L) D B (Wa.sAct (pfx a (k + 1)) y) →
          MatBound (recPres L) (D * c ^ (k + 2)) (B * c ^ (2 * (k + 2)))
            (Wa.sAct (pfx a (k + 1) ++ [a (k + 1)]) (A.sTen y (xs (a (k + 1)) g))) := by
  obtain ⟨Ep, Fp, γp, δp, hEp, hγp, hp⟩ := exists_passRightAct_bound (R := R) laws
  obtain ⟨dmax, hdmax⟩ := exists_bound_of_fintype R.letterDim
  have hE : 0 < Ep * sDen (recPres L) * Eπ * sDen (recPres L) * Dv * sDen (recPres L) :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hEp (sDen_pos _)) hEπ) (sDen_pos _)) hDv)
      (sDen_pos _)
  refine ⟨Ep * sDen (recPres L) * Eπ * sDen (recPres L) * Dv * sDen (recPres L) * (γp * γπ) *
      (d * (Fintype.card R.Reg * ((recPres L).dimension * (recPres L).dimension *
        (Fintype.card R.Reg * ((recPres L).dimension * (recPres L).dimension *
          (Fintype.card R.Reg * ((recPres L).dimension * (recPres L).dimension * Fp * sNum (recPres L))) * Fπ *
            sNum (recPres L))) * Bv * sNum (recPres L))) + 1) * (dmax * dmax * δp * δπ + 1),
    fun St a cl Dn xs Λ hPi hXs k g y D B hs hy hc hS => ?_⟩
  have hlen : (pfx a (k + 1)).length = k + 1 := length_pfx a (k + 1)
  have hG := matBound_pow_of_geom (n := k + 1) hE (Nat.mul_pos hγp hγπ) (D := D) (B := B)
    (F := d * (Fintype.card R.Reg * ((recPres L).dimension * (recPres L).dimension *
        (Fintype.card R.Reg * ((recPres L).dimension * (recPres L).dimension *
          (Fintype.card R.Reg * ((recPres L).dimension * (recPres L).dimension * Fp * sNum (recPres L))) * Fπ *
            sNum (recPres L))) * Bv * sNum (recPres L))))
    (δ := dmax * dmax * δp * δπ)
    (X := Wa.sAct (pfx a (k + 1) ++ [a (k + 1)]) (A.sTen y (xs (a (k + 1)) g)))
  refine hG ?_
  have hp' : ∀ t : R.Reg, MatBound (recPres L) (Ep * γp ^ (k + 1)) (Fp * δp ^ (k + 1))
      (passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) ((pfx a (k + 1)).map V.base))
        (Pi.single t 1)) := by
    intro t
    have h := hp ((pfx a (k + 1)).map V.base) t
    rwa [List.length_map, hlen] at h
  have hπ' : ∀ k' : Fin d, MatBound (recPres L) (Eπ * γπ ^ (k + 1)) (Fπ * δπ ^ (k + 1))
      (St.Pi (pfx a (k + 1)) (a (k + 1)) k' g) := by
    intro k'
    have h := hPi (pfx a (k + 1)) (a (k + 1)) k' g
    rwa [hlen] at h
  have hcard : Fintype.card (R.Reg × WordIdx R.letterDim ((pfx a (k + 1)).map V.base)) ≤
      Fintype.card R.Reg * dmax ^ (k + 1) := by
    rw [Fintype.card_prod]
    refine Nat.mul_le_mul_left _ ((card_wordIdx_le R.letterDim hdmax _).trans (le_of_eq ?_))
    rw [List.length_map, hlen]
  have hpos : 0 < D * (Ep * γp ^ (k + 1)) * sDen (recPres L) * (Eπ * γπ ^ (k + 1)) * sDen (recPres L) * Dv *
      sDen (recPres L) :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hS.1
      (Nat.mul_pos hEp (Nat.pow_pos hγp))) (sDen_pos _)) (Nat.mul_pos hEπ (Nat.pow_pos hγπ))) (sDen_pos _)) hDv)
      (sDen_pos _)
  have hM : MatBound (recPres L)
      (D * (Ep * γp ^ (k + 1)) * sDen (recPres L) * (Eπ * γπ ^ (k + 1)) * sDen (recPres L) * Dv * sDen (recPres L))
      (d * (Fintype.card R.Reg * ((recPres L).dimension * (recPres L).dimension *
        (Fintype.card (R.Reg × WordIdx R.letterDim ((pfx a (k + 1)).map V.base)) * ((recPres L).dimension *
          (recPres L).dimension * (Fintype.card (R.Reg × WordIdx R.letterDim ((pfx a (k + 1)).map V.base)) *
            ((recPres L).dimension * (recPres L).dimension * B * (Fp * δp ^ (k + 1)) * sNum (recPres L))) *
              (Fπ * δπ ^ (k + 1)) * sNum (recPres L))) * Bv * sNum (recPres L))))
      (Wa.sAct (pfx a (k + 1) ++ [a (k + 1)]) (A.sTen y (xs (a (k + 1)) g))) := by
    refine ⟨hpos, fun q p => ?_⟩
    rw [sAct_sTen_applyAt Λ k hs hy hc g q p]
    have hterm := fun (k' : Fin d) (t : R.Reg) =>
      (((hS.mul (hp' t)).mul (hπ' k')).2 (q.1, (V.pieceSplit (pfx a (k + 1)) [a (k + 1)] q.2).1)
        (p.1, (V.pieceSplit (pfx a (k + 1)) [a (k + 1)] p.2).1)).mul (recPres L)
          (hXs (a (k + 1)) k' (V.pieceSplit (pfx a (k + 1)) [a (k + 1)] p.2).2
            (t, (V.pieceSplit (pfx a (k + 1)) [a (k + 1)] q.2).2))
    have hin := fun k' => Presentation.CoordinateBound.finset_sum (recPres L) Finset.univ _ _ _ hpos
      fun t _ => hterm k' t
    have hout := Presentation.CoordinateBound.finset_sum (recPres L) Finset.univ _ _ _ hpos fun k' _ => hin k'
    refine hout.mono_numerator (recPres L) (Nat.mul_le_mul ?_ (le_of_eq ?_))
    · rw [Finset.card_univ, Fintype.card_fin]
    · rw [Finset.card_univ]
  refine hM.of_eq_le (by ring) ?_
  calc _ ≤ d * (Fintype.card R.Reg * ((recPres L).dimension * (recPres L).dimension *
        (Fintype.card R.Reg * dmax ^ (k + 1) * ((recPres L).dimension * (recPres L).dimension *
          (Fintype.card R.Reg * dmax ^ (k + 1) * ((recPres L).dimension * (recPres L).dimension * B *
            (Fp * δp ^ (k + 1)) * sNum (recPres L))) * (Fπ * δπ ^ (k + 1)) * sNum (recPres L))) * Bv *
              sNum (recPres L))) := by
        gcongr
    _ = _ := by ring

/-- **The actions of the flagged members of the chain of the prefixes are operators of the cubic
budget** (Theorem 15.20):
for passage coefficients with coordinate bounds geometric in the length of the word and letter families acting with
fixed bounds, one budget `Ko` serves every comb whose corner projections have actions of the quadratic budget `Kq`,
every record and every level. -/
theorem exists_zN_opBoundedAt (hd : 0 < d) {Eπ Fπ γπ δπ Dv Bv Dx Bx : ℕ} (hEπ : 0 < Eπ) (hγπ : 0 < γπ)
    (hDv : 0 < Dv) (Kq : ℕ) :
    ∃ Ko : ℕ, ∀ (St : F.ElemStatic i₀ Cl d) (a : ℕ → Fin V.pieces) (cl : ℕ → Cl)
      (Dn : ∀ k, (F.F i₀).NMor [] (pfx a k)) (xs : (b : Fin V.pieces) → ℕ → A.St [b]),
      ElemLaws Wa St a cl Dn xs →
      (∀ (W : List (Fin V.pieces)) (b : Fin V.pieces) (k' g : Fin d),
        MatBound (recPres L) (Eπ * γπ ^ W.length) (Fπ * δπ ^ W.length) (St.Pi W b k' g)) →
      (∀ (b : Fin V.pieces) (k' : Fin d) (j : WordIdx R.letterDim ([b].map V.base))
        (q : R.Reg × WordIdx R.letterDim ([b].map V.base)),
        (recPres L).CoordinateBound Dv Bv ((St.Xs b k' *ᵥ RightLinVec.unitVec j) q)) →
      (∀ (b : Fin V.pieces) (k' : Fin d), MatBound (recPres L) Dx Bx (St.Xs b k')) →
      (∀ k, ∃ D B : ℕ, MatBound (recPres L) D B (PhaseComp.stateMat (pfx a k) (Dn k)) ∧
        D ≤ 2 ^ (Kq * (k + 1) ^ 2) ∧ B ≤ 2 ^ (Kq * (k + 1) ^ 2)) →
      ∀ (hist : List (CChain.Entry L.K)) (k c : ℕ),
        OpBounded Ko k (Wa.sAct (pfx a k) (CChain.zN d ((F.F i₀).elemT a (fun j => (Dn j).1) xs)
          (PhaseComp.elemOne a (fun j => (Dn j).1)) hist k c)) := by
  obtain ⟨c, hc⟩ := exists_sAct_sTen_boundAt (Wa := Wa) (F := F) (i₀ := i₀) (Cl := Cl) (d := d) hEπ hγπ hDv
    (Fπ := Fπ) (δπ := δπ) (Bv := Bv)
  obtain ⟨dmax, hdmax⟩ := exists_bound_of_fintype R.letterDim
  obtain ⟨lam, hlam⟩ : ∃ lam : ℕ, lam = Nat.size (c + Fintype.card R.Reg + dmax + (recPres L).dimension +
      sDen (recPres L) + sNum (recPres L) + Dx + Bx) := ⟨_, rfl⟩
  have hΛ : c + Fintype.card R.Reg + dmax + (recPres L).dimension + sDen (recPres L) + sNum (recPres L) + Dx + Bx <
      2 ^ lam := by
    rw [hlam]
    exact Nat.lt_size_self _
  have hc' : c ≤ 2 ^ lam := by omega
  have hc₀ : Fintype.card R.Reg ≤ 2 ^ lam := by omega
  have hdm' : dmax ≤ 2 ^ lam := by omega
  have hdim : (recPres L).dimension ≤ 2 ^ lam := by omega
  have hsD : sDen (recPres L) ≤ 2 ^ lam := by omega
  have hsN : sNum (recPres L) ≤ 2 ^ lam := by omega
  have hDx : Dx ≤ 2 ^ lam := by omega
  have hBx : Bx ≤ 2 ^ lam := by omega
  have hcard : ∀ (a : ℕ → Fin V.pieces) (k : ℕ),
      Fintype.card (R.Reg × WordIdx R.letterDim ((pfx a k).map V.base)) ≤ 2 ^ (lam * (k + 1)) := by
    intro a k
    rw [Fintype.card_prod]
    have hw := card_wordIdx_le R.letterDim hdmax ((pfx a k).map V.base)
    rw [List.length_map, length_pfx] at hw
    calc Fintype.card R.Reg * Fintype.card (WordIdx R.letterDim ((pfx a k).map V.base))
        ≤ 2 ^ lam * 2 ^ (lam * k) := Nat.mul_le_mul hc₀ (hw.trans (pow_le_two_pow_mul hdm'))
      _ = 2 ^ (lam * (k + 1)) := by
        rw [← pow_add]
        congr 1
        ring
  refine ⟨3 * Kq + 14 * lam, fun St a cl Dn xs Λ hPi hXs hXsM hq hist k => ?_⟩
  have hKo : 2 * Kq + 14 * lam ≤ 3 * Kq + 14 * lam := by omega
  have hKq : Kq ≤ 3 * Kq + 14 * lam := by omega
  -- the corner identities
  have hone : ∀ k, OpBounded (3 * Kq + 14 * lam) k (Wa.sAct (pfx a k) (Dn k).1) := by
    intro k
    rw [Wa.sAct_nmor Λ.hW (Dn k)]
    obtain ⟨D, B, hm, hD, hB⟩ := hq k
    have hle : 2 ^ (Kq * (k + 1) ^ 2) ≤ 2 ^ ((3 * Kq + 14 * lam) * (k + 1) ^ 3) :=
      Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul hKq (Nat.pow_le_pow_right (Nat.succ_pos k) (by norm_num)))
    exact ⟨D, B, hm, hD.trans hle, hB.trans hle⟩
  -- the zero element
  have hzero : ∀ (K : List (Fin V.pieces)) (k : ℕ), OpBounded (3 * Kq + 14 * lam) k (Wa.sAct K 0) := by
    intro K k
    rw [show Wa.sAct K 0 = 0 from map_zero (Wa.sActL K)]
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
      obtain ⟨hy, hyc⟩ := isOE_zN Λ hist k (((CChain.sigAt hist k).getD c' 0 - 1) / d)
      obtain ⟨Dq, Bq, hqm, hDq, hBq⟩ := hq (k + 1)
      rw [Λ.proj k _ _ hy]
      rcases k with _ | k
      · -- the first letter: its projected action is the projected action of its letter family
        by_cases he : ((CChain.sigAt hist 0).getD c' 0 - 1) / d = 0
        · have hy0 : CChain.zN d ((F.F i₀).elemT a (fun j => (Dn j).1) xs)
              (PhaseComp.elemOne a (fun j => (Dn j).1)) hist 0 (((CChain.sigAt hist 0).getD c' 0 - 1) / d) =
              (Dn 0).1 := by
            simp only [CChain.zN, he, ite_true]
            rfl
          rw [hy0]
          have hX := hXsM (a 0) ⟨_, hg⟩
          have key : OpBounded (3 * Kq + 14 * lam) (0 + 1)
              (PhaseComp.stateMat [a 0] (Dn 1) * St.Xs (a 0) ⟨_, hg⟩ * PhaseComp.stateMat [a 0] (Dn 1)) := by
            refine ⟨_, _, (hqm.mul hX).mul hqm, ?_, ?_⟩
            · have h := mul_le_two_pow_add (mul_le_two_pow_add (mul_le_two_pow_add (mul_le_two_pow_add hDq hDx)
                hsD) hDq) hsD
              exact h.trans (Nat.pow_le_pow_right (by norm_num) (by norm_num; omega))
            · have h := mul_le_two_pow_add (hcard a (0 + 1)) (mul_le_two_pow_add (mul_le_two_pow_add
                (mul_le_two_pow_add (mul_le_two_pow_add hdim hdim) (mul_le_two_pow_add (hcard a (0 + 1))
                  (mul_le_two_pow_add (mul_le_two_pow_add (mul_le_two_pow_add (mul_le_two_pow_add hdim hdim) hBq)
                    hBx) hsN))) hBq) hsN)
              exact h.trans (Nat.pow_le_pow_right (by norm_num) (by norm_num; omega))
          exact (congrArg (fun M => OpBounded (3 * Kq + 14 * lam) (0 + 1) M) (Λ.leaf ⟨_, hg⟩)).mpr key
        · have hy0 : CChain.zN d ((F.F i₀).elemT a (fun j => (Dn j).1) xs)
              (PhaseComp.elemOne a (fun j => (Dn j).1)) hist 0 (((CChain.sigAt hist 0).getD c' 0 - 1) / d) = 0 := by
            simp only [CChain.zN, he, ite_false]
          rw [hy0]
          have hz : A.sTen (0 : A.St (pfx a 0)) (xs (a 0) (((CChain.sigAt hist 0).getD c' 0 - 1) % d)) = 0 := by
            have h := PhaseAction.sTen_smul_left (A := A) (0 : L.K) (0 : A.St (pfx a 0))
              (xs (a 0) (((CChain.sigAt hist 0).getD c' 0 - 1) % d))
            rwa [zero_smul, zero_smul] at h
          have h0 : Wa.sAct (pfx a (0 + 1)) (0 : A.St (pfx a 0 ++ [a 0])) = 0 :=
            map_zero (Wa.sActL (pfx a (0 + 1)))
          rw [hz, h0, Matrix.mul_zero, Matrix.zero_mul]
          exact ⟨1, 0, matBound_zero, Nat.one_le_two_pow, Nat.zero_le _⟩
      · -- a further letter: the split of the action, at a prefix the member reaches; else the corner vanishes
        cases hs : F.trm i₀ (pfx a (k + 1 + 1)) with
        | none =>
          rw [PhaseComp.stateMat_eq_zero_of_readers Λ.hA (Dn (k + 1 + 1)) (Λ.hF.trm_none i₀ _ hs),
            Matrix.zero_mul, Matrix.zero_mul]
          exact ⟨1, 0, matBound_zero, Nat.one_le_two_pow, Nat.zero_le _⟩
        | some j =>
          have hs₁ : (F.trm i₀ (pfx a (k + 1))).isSome := by
            have hs₂ : (F.trm i₀ (pfx a (k + 1) ++ [a (k + 1)])).isSome := by
              rw [show pfx a (k + 1) ++ [a (k + 1)] = pfx a (k + 1 + 1) from rfl, hs]
              rfl
            rw [PhaseFamily.trm_left_of_isSome Λ.hF i₀ (pfx a (k + 1)) [a (k + 1)] hs₂]
            rfl
          obtain ⟨D, B, hyB, hD, hB⟩ := ih (((CChain.sigAt hist (k + 1)).getD c' 0 - 1) / d)
          have hS := hc St a cl Dn xs Λ hPi hXs k ⟨_, hg⟩ _ D B hs₁ hy hyc hyB
          refine ⟨_, _, (hqm.mul hS).mul hqm, ?_, ?_⟩
          · exact (chain_den_le hDq hD hc' hsD).trans (Nat.pow_le_pow_right (by norm_num) (chain_step_exp hKo))
          · exact (chain_num_le (hcard a (k + 1 + 1)) hdim hBq hB hc' hsN).trans
              (Nat.pow_le_pow_right (by norm_num) (chain_step_exp hKo))
    · exact hzero _ (k + 1)

end PhaseWire

end SymPlGH.Evaluation.Odd.Record
