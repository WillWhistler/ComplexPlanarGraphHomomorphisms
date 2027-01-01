module

public import SymPlGH.Paper.Section15StepsBundlesConcat
public import SymPlGH.Paper.Section15StepsStringsAppend
public import SymPlGH.Paper.Section15StepsLiftsTraces
public import SymPlGH.Paper.Section15StepsLiftsCupMaps
public import SymPlGH.Paper.Section15StepsLiftsLaws

/-!
# Section 15.11, group D10: strings and the cup over the longer lists, carried by `Γ`

For the proof of Lemma 15.56, with the list algebra with further numbers `𝒩' = 𝒩 ⊗ ℛ`:

* `longOut_strAppend`: `Γ` on a juxtaposition of strings, in the coordinates of the two strings.
* `strConcat_eq_concatGen_sub`: the concatenation of strings is the concatenation of a wire with lists and a second wire.
* `longOut_strConcat`: the concatenation of strings over `𝒩'`, carried by `Γ`, is the concatenation over `𝒩` beside
  the product of `ℛ`, the further list of the first string having passed the second.
* `cableBlocks_mulVec_of_blocks`: a vector fixed by every block of the code passages is fixed by every cable.
* `legCup_block`, `longOut_cupMap`: the cup of `Vᵛ V` passes every coarse code unchanged, so `Γ` carries the cup over
  `𝒩'` to the cup over `𝒩` beside `ℛ`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Opened
  SymPlGH.Evaluation.Odd.Structure SymPlGH.TwoSorted
open scoped Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Strings

variable {l r : ℕ} {Pr : Presentation l r} {R : ResiduePalette Pr} {F : CodeFamily Bool} {q : ℕ}
  (K : KindCharts R F q) {N P : ℕ} (s : Fin N → Bool) (t : Fin P → Bool)

/-- `Γ` on a juxtaposition of strings, in the coordinates of the two strings. -/
theorem longOut_strAppend (S S' : List Bool) :
    longOut F s t (K.strCarrier (S ++ S')) =
      (longOut F s t ((K.strCarrier S).tensor (K.strCarrier S'))).submatrix
        (fun p => ((p.1.1, strAppendEquiv S S' p.1.2), p.2)) (fun p => (p.1, strAppendEquiv S S' p.2)) := by
  ext ⟨⟨z, y⟩, r⟩ ⟨z', y₁⟩
  rw [← F.tupJoin_tupSplit t s z']
  simp only [submatrix_apply, longOut_apply]
  congr 1
  change F.framePassage (K.strCarrier (S ++ S')) t (y, r) ((F.tupSplit t s z').2, y₁) = _
  rw [framePassage_append K t S S', F.cableBlocks_tensor (K.strCarrier S) (K.strCarrier S') t]
  rfl

/-- **The concatenation of strings is the concatenation of a wire with lists and a second wire.** -/
theorem strConcat_eq_concatGen_sub {M' : ℕ} (sort : Fin M' → Bool) (S S' : List Bool) :
    strConcat K sort S S' = (concatGen sort (K.strCarrier S) (Y := strType q S')).submatrix
      (fun p => (p.1, strAppendEquiv S S' p.2)) id := by
  ext ⟨g, u⟩ ⟨⟨a, x⟩, ⟨b, y⟩⟩
  simp only [strConcatTo, concatGen, of_apply, submatrix_apply, id]
  rfl

/-- **The concatenation of strings over the longer lists, carried by `Γ`** (proof of Lemma 15.56, (i)–(iii)). -/
theorem longOut_strConcat (S S' : List Bool) :
    longOut F s t (K.strCarrier (S ++ S')) * strConcat K (CodeFamily.appendSort t s) S S' =
      (longConcat F s t (K.strCarrier S) (K.strCarrier S')).submatrix
        (fun p => ((p.1.1, strAppendEquiv S S' p.1.2), p.2)) id *
        (longOut F s t (K.strCarrier S) ⊗ₖ longOut F s t (K.strCarrier S')) := by
  have h := longOut_concatGen F s t (K.strCarrier S) (K.strCarrier S') (Y := strType q S')
  rw [longOut_strAppend, strConcat_eq_concatGen_sub]
  ext p p'
  have e := congrFun (congrFun h ((p.1.1, strAppendEquiv S S' p.1.2), p.2)) p'
  simp only [Matrix.mul_apply, submatrix_apply, id] at e ⊢
  rw [← e]
  exact Fintype.sum_equiv (Equiv.prodCongr (Equiv.refl (F.Tup (CodeFamily.appendSort t s))) (strAppendEquiv S S'))
    _ _ (fun _ => rfl)

/-- **A vector fixed by every block of the code passages is fixed by every cable**, up to the identity of the labels. -/
theorem cableBlocks_mulVec_of_blocks {Y' : Type} [Fintype Y'] [DecidableEq Y'] (Pc : F.Carrier Y') (v : Y' → ℂ)
    (hv : ∀ (r : Bool) (a b : F.X r), passageBlock (Pc.pass r) a b *ᵥ v = if a = b then v else 0) :
    ∀ {M' : ℕ} (u : Fin M' → Bool) (a c : F.Tup u),
      cableBlocks (fun i => Pc.pass (u i)) a c *ᵥ v = if a = c then v else 0
  | 0, u, a, c => by
    have : a = c := funext fun i => i.elim0
    simp [cableBlocks, this]
  | M' + 1, u, a, c => by
    rw [cableBlocks_succ, ← Matrix.mulVec_mulVec,
      cableBlocks_mulVec_of_blocks Pc v hv (fun i : Fin M' => u i.succ) (fun i : Fin M' => a i.succ) (fun i : Fin M' => c i.succ)]
    by_cases h : (fun i : Fin M' => a i.succ) = fun i : Fin M' => c i.succ
    · rw [if_pos h, hv]
      by_cases h0 : a 0 = c 0
      · rw [if_pos h0, if_pos]
        funext i
        refine Fin.cases h0 (fun j => congrFun h j) i
      · rw [if_neg h0, if_neg]
        exact fun e => h0 (congrFun e 0)
    · rw [if_neg h, Matrix.mulVec_zero, if_neg]
      exact fun e => h (funext fun j => congrFun e j.succ)

end Strings

section Shores

open SymPlGH.Evaluation.Odd

variable {q : ℕ} {Pq : Presentation q q} {R₀ : ResiduePalette Pq} {D : FramedProductData Pq R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  (M : pair.ShoreMatrices C finite charts) {N P : ℕ} (s : Fin N → Bool) (t : Fin P → Bool)

/-- **The cup of `Vᵛ V` passes every coarse code unchanged.** -/
theorem legCup_block (r : Bool) (a b : (shoreFamily M).X r) :
    passageBlock (((shoreKindCharts M).strCarrier [false, true]).pass r) a b *ᵥ
        (legCupVec (q := q) [false, true] rfl) = if a = b then legCupVec [false, true] rfl else 0 := by
  have h := legCap_hom M r a b
  rw [show (((shoreKindCharts M).strCarrier []).pass r) = coordinateCodeExchange from rfl,
    coordinateCodeExchange_block] at h
  have hh := (((shoreKindCharts M).strCarrier [false, true]).magic r).hermitian a b
  set B := passageBlock (((shoreKindCharts M).strCarrier [false, true]).pass r) a b with hB
  set c := legCupVec (q := q) [false, true] rfl with hc
  have hcap : ∀ y₁, (legCapVec q) () y₁ = c y₁ := fun _ => rfl
  have hreal : ∀ y₁, star (c y₁) = c y₁ := fun y₁ => by
    simp only [hc, legCupVec]
    split_ifs <;> simp
  have hb : ∀ y y₁, B y y₁ = star (B y₁ y) := fun y y₁ => by
    have := congrFun (congrFun hh.eq y) y₁
    rw [conjTranspose_apply] at this
    exact this.symm
  funext y
  have e := congrFun (congrFun h ()) y
  erw [Matrix.mul_apply, Matrix.mul_apply] at e
  simp only [Fintype.sum_unique, hcap] at e
  have key : (B *ᵥ c) y = star (∑ j, c j * B j y) := by
    simp only [Matrix.mulVec, dotProduct, star_sum, star_mul', hreal]
    exact Finset.sum_congr rfl fun j _ => by rw [hb y j, mul_comm]
  refine (key.trans (congrArg star e.symm)).trans ?_
  by_cases hab : a = b
  · subst hab
    have hcap2 : ∀ (x : Unit) y₁, legCapVec q x y₁ = c y₁ := fun _ _ => rfl
    simp only [if_true]
    change star (∑ x : Unit, (1 : Matrix Unit Unit ℂ) () x * legCapVec q x y) = c y
    simp only [Fintype.sum_unique, one_apply_eq, one_mul]
    exact (congrArg star (hcap2 () y)).trans (hreal y)
  · simp only [if_neg hab]
    change star (∑ x : Unit, (0 : Matrix Unit Unit ℂ) () x * legCapVec q x y) = 0
    simp

/-- **The cup over the longer lists, carried by `Γ`**, is the cup over `𝒩` beside `ℛ`. -/
theorem longOut_cupMap :
    longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier [false, true]) *
        cupMap (shoreFamily M) (q := q) (CodeFamily.appendSort t s) =
      ((cupMap (shoreFamily M) (q := q) s) ⊗ₖ (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)).submatrix
        id ((shoreFamily M).tupJoinEquiv t s).symm := by
  ext ⟨⟨z, y⟩, r⟩ w'
  rw [← (shoreFamily M).tupJoin_tupSplit t s w']
  generalize ((shoreFamily M).tupSplit t s w').1 = w
  generalize ((shoreFamily M).tupSplit t s w').2 = wt
  rw [Matrix.mul_apply, Fintype.sum_prod_type, (shoreFamily M).sum_tupJoin t s]
  simp only [longOut_apply, cupMap, insertVec, of_apply, submatrix_apply, id, kroneckerMap_apply, Matrix.one_apply,
    CodeFamily.tupJoinEquiv, Equiv.coe_fn_symm_mk, (shoreFamily M).tupSplit_tupJoin, (shoreFamily M).tupJoin_eq_iff,
    mul_ite, mul_one, mul_zero, ite_and]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]
  have hc := congrFun (cableBlocks_mulVec_of_blocks ((shoreKindCharts M).strCarrier [false, true])
    (legCupVec (q := q) [false, true] rfl) (legCup_block M) t r wt) y
  simp only [Matrix.mulVec, dotProduct] at hc
  simp only [mul_assoc, ← Finset.mul_sum]
  rw [hc]
  by_cases hz : z = w <;> by_cases hr : r = wt <;> simp [hz, hr] <;>
    first | rw [ite_eq_left hr] | (rw [ite_eq_right hr]; rfl)

end Shores

end SymPlGH.Paper.Section15Steps
