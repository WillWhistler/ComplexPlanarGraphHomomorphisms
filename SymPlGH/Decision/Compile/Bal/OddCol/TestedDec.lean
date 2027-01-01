module

public import SymPlGH.Decision.Compile.Bal.OddCol.ColTable
public import SymPlGH.Decision.Compile.Bal.OddCol.DecReplica
public import SymPlGH.Decision.Compile.Bal.OddCol.SortIota

/-!
# The decoding of the tested word on colour lists (Section 44)

Section 44 (the column test only at `V_{L,0} V_{L,0}`, encoded by `2h` copies of `V`, the column `(x_1,x_2)`
being the tensor of `h` copies of `e_{x_1}` followed by `h` copies of `e_{x_2}`, and both letters pulled back
before the scalar test), Section 43 (`J_X`, the encoding of a carrier word).

* `fmul_fadj_wordEnc`: the adjoint of the encoding `J_T` of a carrier word applied to the flat column of a vector
  reads, at the row `x`, the inner product of the encoded literal basis vector `e_x` with the vector;
* `testedDec_flat`: **the decoding of the tested word** `Π^† J₀^†`, `Π = ι_{L,0} ⊗ ι_{L,0}`, is the flat column on
  the lists of two colours whose entry at `(c₁, c₂)` is the inner product of the encoding of `h` copies of `c₁`
  followed by `h` copies of `c₂` with the vector.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OddCol

open CategoryTheory MonoidalCategory Matrix Finset
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal
  SymPlGH.Decision.Compile.Bal.OddPal
open SymPlGH.Decision.Branch SymPlGH.Decision.Diagram
open SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat

universe u v

section Enc

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

/-- **The adjoint of the encoding of a carrier word reads the encoded literal basis** (Section 43): at the row `x`, the
flat column `J_T^† v` is the inner product of the encoding of the literal basis vector `e_x` with `v`. -/
theorem fmul_fadj_wordEnc (G : BimFunctor d F) (D : ChainData d act) {q : ℕ}
    (enc : ∀ b, Fin q → (G.obj (D.letter b)).bim.ι → ℂ) (T : List Bool) (v : (G.obj (D.wordObj T)).bim.ι → ℂ) :
    fmul (q ^ T.length) (Fintype.card (G.obj (D.wordObj T)).bim.ι) 1
        (fadj (Fintype.card (G.obj (D.wordObj T)).bim.ι) (q ^ T.length) (wordEnc G D enc T)) (vecFlat v) =
      fun x j => if x < q ^ T.length ∧ j < 1 then
        star (encVec G D enc T fun r _ => if r = x then 1 else 0) ⬝ᵥ v else 0 := by
  funext x j
  simp only [fmul]
  split_ifs with h
  · obtain rfl : j = 0 := Nat.lt_one_iff.mp h.2
    rw [dotProduct, sum_e (Fintype.equivFin (G.obj (D.wordObj T)).bim.ι)]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.mp hk
    rw [dite_eq_left hk']
    simp only [fadj, wordEnc, h.1, hk', and_self, ite_true]
    rw [vecFlat_apply _ hk', vecFlat_apply _ hk']
    rfl
  · rfl

end Enc

section Tested

variable {cc : CycCode} [NeZero cc.2.2.1]

/-- A product of indicators along a list of colours is the indicator of the constant list. -/
theorem prod_map_ite_eq_replicate {Col : Type} [DecidableEq Col] (c : Col) :
    ∀ zs : List Col, (zs.map fun y => if y = c then (1 : ℂ) else 0).prod =
      if List.replicate zs.length c = zs then 1 else 0
  | [] => by simp
  | z :: zs => by
    rw [List.map_cons, List.prod_cons, prod_map_ite_eq_replicate c zs, List.length_cons, List.replicate_succ]
    by_cases hz : z = c
    · subst hz
      by_cases hzs : List.replicate zs.length z = zs
      · simp [hzs]
      · simp [hzs]
    · have : ¬ (c :: List.replicate zs.length c = z :: zs) := fun e => hz (List.cons.inj e).1.symm
      simp [hz, this]

/-- **The pull back of the tested pair on colour lists** (Section 44): `Π^† = ι_{L,0}^† ⊗ ι_{L,0}^†` applied to a flat
column on the lists of `2h` colours reads it at the list of `h` copies of `c₁` followed by `h` copies of `c₂`. -/
theorem fmul_fadj_testedPull (col : ℕ → ℂ) :
    fmul (litQ cc * litQ cc) (litQ cc ^ (2 ^ (cc.1 + 1) + 2 ^ (cc.1 + 1))) 1
        (fadj (litQ cc ^ (2 ^ (cc.1 + 1) + 2 ^ (cc.1 + 1))) (litQ cc * litQ cc) (testedPull cc (sortIota cc)))
        (fun x j => if x < litQ cc ^ (2 ^ (cc.1 + 1) + 2 ^ (cc.1 + 1)) ∧ j < 1 then col x else 0) =
      flat (C := litC cc) 2 0 fun ys _ => col (idx (ys.flatMap (List.replicate (2 ^ (cc.1 + 1))))) := by
  set h := 2 ^ (cc.1 + 1) with hh
  have hT : testedPull cc (sortIota cc) = fkron (Fintype.card (litC cc) ^ h) (Fintype.card (litC cc))
      (Fintype.card (litC cc) ^ h) (Fintype.card (litC cc))
      (flat (C := litC cc) h 1 fun ys xs => (ys.map fun y => if y = xs.headD 0 then (1 : ℂ) else 0).prod)
      (flat (C := litC cc) h 1 fun ys xs => (ys.map fun y => if y = xs.headD 0 then (1 : ℂ) else 0).prod) := by
    unfold testedPull sortIota copyEnc
    rw [CarrierLetters.sortK_eS, card_litC]
    rfl
  have hP := fkron_flat (C := litC cc) h 1 h 1
    (fun ys xs => (ys.map fun y => if y = xs.headD 0 then (1 : ℂ) else 0).prod)
    (fun ys xs => (ys.map fun y => if y = xs.headD 0 then (1 : ℂ) else 0).prod)
  simp only [pow_one] at hP
  have hA := fadj_flat (C := litC cc) (h + h) (1 + 1) fun y x =>
    (((y.take h).map fun c => if c = (x.take 1).headD 0 then (1 : ℂ) else 0).prod) *
      (((y.drop h).map fun c => if c = (x.drop 1).headD 0 then (1 : ℂ) else 0).prod)
  have hcol : (fun x j => if x < litQ cc ^ (h + h) ∧ j < 1 then col x else 0) =
      flat (C := litC cc) (h + h) 0 fun xs _ => col (idx xs) := by
    funext x j
    simp only [flat, pow_zero, card_litC]
    split_ifs with hx
    · rw [idx_dec (C := litC cc) (by rw [card_litC]; exact hx.1)]
    · rfl
  have hM := fmul_flat (C := litC cc) 2 (h + h) 0
    (fun y x => star ((((x.take h).map fun c => if c = (y.take 1).headD 0 then (1 : ℂ) else 0).prod) *
      (((x.drop h).map fun c => if c = (y.drop 1).headD 0 then (1 : ℂ) else 0).prod)))
    (fun xs _ => col (idx xs))
  rw [pow_zero] at hM
  rw [hT, ← card_litC (cc := cc), hP, show Fintype.card (litC cc) * Fintype.card (litC cc) =
    Fintype.card (litC cc) ^ (1 + 1) by ring, hA, card_litC, hcol, ← card_litC (cc := cc),
    show (1 + 1 : ℕ) = 2 from rfl, hM]
  refine flat_congr fun ys xs hys _ => ?_
  obtain ⟨c₁, c₂, rfl⟩ : ∃ c₁ c₂, ys = [c₁, c₂] := by
    match ys, hys with
    | [c₁, c₂], _ => exact ⟨c₁, c₂, rfl⟩
  have hdelta : ∀ z : List (litC cc), z.length = h + h →
      star ((((z.take h).map fun c => if c = ([c₁, c₂].take 1).headD 0 then (1 : ℂ) else 0).prod) *
        (((z.drop h).map fun c => if c = ([c₁, c₂].drop 1).headD 0 then (1 : ℂ) else 0).prod)) =
      deltaL (List.replicate h c₁ ++ List.replicate h c₂) z := by
    intro z hz
    have h1 : (z.take h).length = h := by rw [List.length_take, hz]; omega
    have h2 : (z.drop h).length = h := by rw [List.length_drop, hz]; omega
    show star ((((z.take h).map fun c => if c = c₁ then (1 : ℂ) else 0).prod) *
      (((z.drop h).map fun c => if c = c₂ then (1 : ℂ) else 0).prod)) = _
    rw [prod_map_ite_eq_replicate, prod_map_ite_eq_replicate, h1, h2]
    unfold deltaL
    by_cases ha : List.replicate h c₁ = z.take h
    · by_cases hb : List.replicate h c₂ = z.drop h
      · simp [ha, hb]
      · have : ¬ (List.replicate h c₁ ++ List.replicate h c₂ = z) := fun e => hb (by
          rw [← e, List.drop_left' (List.length_replicate)])
        simp [hb, this]
    · have : ¬ (List.replicate h c₁ ++ List.replicate h c₂ = z) := fun e => ha (by
        rw [← e, List.take_left' (List.length_replicate)])
      simp [ha, this]
  have hsum : lsum (C := litC cc) (h + h) (fun z => star ((((z.take h).map fun c =>
        if c = ([c₁, c₂].take 1).headD 0 then (1 : ℂ) else 0).prod) *
        (((z.drop h).map fun c => if c = ([c₁, c₂].drop 1).headD 0 then (1 : ℂ) else 0).prod)) *
        col (idx z)) =
      lsum (C := litC cc) (h + h) (fun z => deltaL (List.replicate h c₁ ++ List.replicate h c₂) z * col (idx z)) := by
    unfold lsum
    refine Finset.sum_congr rfl fun j _ => ?_
    beta_reduce
    rw [hdelta _ (length_dec _ _)]
  rw [hsum, lsum_delta_left _ (by rw [List.length_append, List.length_replicate, List.length_replicate])]
  simp [List.flatMap_cons]

variable (cc) in
/-- **The decoding of the tested word on colour lists** (Section 44): `Π^† J₀^† v` for the encoding `J₀` of
`T₀ = W^{2h}` and the pull back `Π = ι_{L,0} ⊗ ι_{L,0}` is the flat column on the lists of two colours whose entry at
`(c₁, c₂)` is the inner product of the encoding of `h` copies of `c₁` followed by `h` copies of `c₂` with `v`. -/
theorem testedDec_flat {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
    [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d}
    {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} (G : BimFunctor d F) (D : ChainData d act)
    (enc : ∀ b, Fin (litQ cc) → (G.obj (D.letter b)).bim.ι → ℂ)
    (v : (G.obj (D.wordObj (List.replicate (2 * 2 ^ (cc.1 + 1)) false))).bim.ι → ℂ) :
    fmul (litQ cc * litQ cc) (litQ cc ^ (List.replicate (2 * 2 ^ (cc.1 + 1)) false).length) 1
        (fadj (litQ cc ^ (List.replicate (2 * 2 ^ (cc.1 + 1)) false).length) (litQ cc * litQ cc)
          (testedPull cc (sortIota cc)))
        (fmul (litQ cc ^ (List.replicate (2 * 2 ^ (cc.1 + 1)) false).length)
          (Fintype.card (G.obj (D.wordObj (List.replicate (2 * 2 ^ (cc.1 + 1)) false))).bim.ι) 1
          (fadj (Fintype.card (G.obj (D.wordObj (List.replicate (2 * 2 ^ (cc.1 + 1)) false))).bim.ι)
            (litQ cc ^ (List.replicate (2 * 2 ^ (cc.1 + 1)) false).length)
            (wordEnc G D enc (List.replicate (2 * 2 ^ (cc.1 + 1)) false))) (vecFlat v)) =
      flat (C := litC cc) 2 0 fun ys _ =>
        star (encVec G D enc (List.replicate (2 * 2 ^ (cc.1 + 1)) false)
          fun r _ => if r = idx (ys.flatMap (List.replicate (2 ^ (cc.1 + 1)))) then 1 else 0) ⬝ᵥ v := by
  rw [fmul_fadj_wordEnc]
  have hlen : (List.replicate (2 * 2 ^ (cc.1 + 1)) false).length = 2 ^ (cc.1 + 1) + 2 ^ (cc.1 + 1) := by
    rw [List.length_replicate, two_mul]
  rw [hlen]
  exact fmul_fadj_testedPull (fun x => star (encVec G D enc (List.replicate (2 * 2 ^ (cc.1 + 1)) false)
    fun r _ => if r = x then 1 else 0) ⬝ᵥ v)

end Tested

end SymPlGH.Decision.Compile.Bal.OddCol
