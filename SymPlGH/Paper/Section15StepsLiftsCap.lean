module

public import SymPlGH.Paper.Section15StepsLiftsUnique
public import SymPlGH.Paper.Section15StepsLiftsCross

/-!
# Section 15.11, Lemma 15.43(ii): the cap of the leg is a multiple of a coisometry

At a place `p_c = γ_𝔩(e_a) γ_𝔯(e_b)` whose two labels carry the point flips, the right and the left
multiplications by `p_c` are the same diagonal projection; so the place is central, and the cuts
`P = l(p_c)` of `M = 𝒩 ⊗ V` and `Q = r(p_c)` of `H = 𝒩 ⊗ Vᵛ` are self-adjoint idempotents. The cap
`ev : H ⊗_𝒩 M → 𝒩` of the leg, in ambient coordinates `ev = cup^* ε_{Vᵛ,V} (Q ⊗ P)`, satisfies
`ev ev^* = λ₀` with `λ₀ = |S| |T| / q > 0` at the matrices of the shores.

* `listRight_place`, `listLeft_place`: the two multiplications by the place are the diagonal
  projection onto the lists with the labels `a` at `𝔩` and `b` at `𝔯`; `place_central`.
* `adjRight_place_herm`, `adjRight_place_idem`, `adjLeft_place_herm`, `adjLeft_place_idem`.
* `ptrR_adjRight_place`: the partial trace of `r(p_c)` over the leg is `c 1` when every product of a
  block of the code of `𝔩` out of `a` with a block of the code of `𝔯` out of `b` has the trace `c`.
* `legCap`, `legCap_gram_shore`: **`ev ev^* = λ₀`**, Lemma 15.43(ii), first part.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Codes SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

/-! ### The place as a diagonal projection -/

section Place

variable {F : CodeFamily Bool} {N : ℕ} (sort : Fin N → Bool)

/-- The indicator of the lists with the label `a` at `𝔩` and `b` at `𝔯`. -/
def placeInd (l r : Fin N) (a : F.X (sort l)) (b : F.X (sort r)) : F.Tup sort → ℂ :=
  fun z => (if z l = a then 1 else 0) * (if z r = b then 1 else 0)

theorem listRight_slotPoint {r : Fin N} {x : F.X (sort r)} (flips : F.PointFlips (sort r) x) :
    listRight F sort (listGamma F sort r x) = Matrix.diagonal fun z => if z r = x then 1 else 0 := by
  ext z w
  refine (slotPoint_mul_diag F sort r x flips z w).2.trans ?_
  rw [Matrix.diagonal_apply]
  by_cases h : z = w
  · subst h; simp
  · simp [h]

theorem listLeft_slotPoint {r : Fin N} {x : F.X (sort r)} (flips : F.PointFlips (sort r) x) :
    listLeft F sort (listGamma F sort r x) = Matrix.diagonal fun z => if z r = x then 1 else 0 := by
  ext z w
  refine (slotPoint_mul_diag F sort r x flips z w).1.trans ?_
  rw [Matrix.diagonal_apply]
  by_cases h : z = w
  · subst h; simp
  · simp [h]

/-- **The right multiplication by the place is the diagonal projection.** -/
theorem listRight_place {l r : Fin N} {a : F.X (sort l)} {b : F.X (sort r)} (fa : F.PointFlips (sort l) a)
    (fb : F.PointFlips (sort r) b) :
    listRight F sort (place F sort l r a b) = Matrix.diagonal (placeInd sort l r a b) := by
  rw [place, listRight_mul, listRight_slotPoint sort fa, listRight_slotPoint sort fb, Matrix.diagonal_mul_diagonal]
  congr 1
  funext z
  simp only [placeInd]
  ring

/-- **The left multiplication by the place is the diagonal projection.** -/
theorem listLeft_place {l r : Fin N} {a : F.X (sort l)} {b : F.X (sort r)} (fa : F.PointFlips (sort l) a)
    (fb : F.PointFlips (sort r) b) :
    listLeft F sort (place F sort l r a b) = Matrix.diagonal (placeInd sort l r a b) := by
  rw [place, listLeft_mul, listLeft_slotPoint sort fa, listLeft_slotPoint sort fb, Matrix.diagonal_mul_diagonal]
  rfl

/-- **The place is central.** -/
theorem place_central {l r : Fin N} {a : F.X (sort l)} {b : F.X (sort r)} (fa : F.PointFlips (sort l) a)
    (fb : F.PointFlips (sort r) b) (η : F.Tup sort → ℂ) :
    F.frameProd sort (place F sort l r a b) η = F.frameProd sort η (place F sort l r a b) := by
  have hL := listLeft_place sort fa fb
  have hR := listRight_place sort fa fb
  rw [← hR] at hL
  funext z
  have e1 : F.frameProd sort (place F sort l r a b) η z = ∑ w, listLeft F sort (place F sort l r a b) z w * η w := by
    simp only [CodeFamily.frameProd, listLeft, leftMulM, Matrix.of_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  have e2 : F.frameProd sort η (place F sort l r a b) z = ∑ w, listRight F sort (place F sort l r a b) z w * η w := by
    simp only [CodeFamily.frameProd, listRight, rightMulM, Matrix.of_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [e1, e2, hL]

theorem placeInd_herm (l r : Fin N) (a : F.X (sort l)) (b : F.X (sort r)) :
    (Matrix.diagonal (placeInd sort l r a b))ᴴ = Matrix.diagonal (placeInd sort l r a b) := by
  rw [Matrix.diagonal_conjTranspose]
  congr 1
  funext z
  simp only [placeInd, Pi.star_apply]
  split_ifs <;> simp

theorem placeInd_idem (l r : Fin N) (a : F.X (sort l)) (b : F.X (sort r)) :
    Matrix.diagonal (placeInd sort l r a b) * Matrix.diagonal (placeInd sort l r a b) =
      Matrix.diagonal (placeInd sort l r a b) := by
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext z
  simp only [placeInd]
  split_ifs <;> simp

variable {Y : Type} [Fintype Y] [DecidableEq Y]

theorem adjRight_place_herm (W : F.Carrier Y) {l r : Fin N} {a : F.X (sort l)} {b : F.X (sort r)}
    (fa : F.PointFlips (sort l) a) (fb : F.PointFlips (sort r) b) :
    (adjRight F sort W (place F sort l r a b))ᴴ = adjRight F sort W (place F sort l r a b) := by
  rw [adjRight_eq_conj, listRight_place sort fa fb, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, placeInd_herm,
    Matrix.mul_assoc]

theorem adjRight_place_idem (W : F.Carrier Y) {l r : Fin N} {a : F.X (sort l)} {b : F.X (sort r)}
    (fa : F.PointFlips (sort l) a) (fb : F.PointFlips (sort r) b) :
    adjRight F sort W (place F sort l r a b) * adjRight F sort W (place F sort l r a b) =
      adjRight F sort W (place F sort l r a b) := by
  have hu : F.framePassage W sort * (F.framePassage W sort)ᴴ = 1 :=
    (CodeFamily.cablePass_unitary (fun i => W.pass (sort i)) (fun i => W.magic (sort i))).1
  rw [adjRight_eq_conj, listRight_place sort fa fb]
  calc (F.framePassage W sort)ᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ Matrix.diagonal (placeInd sort l r a b)) *
        F.framePassage W sort * ((F.framePassage W sort)ᴴ *
          ((1 : Matrix Y Y ℂ) ⊗ₖ Matrix.diagonal (placeInd sort l r a b)) * F.framePassage W sort)
      = (F.framePassage W sort)ᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ Matrix.diagonal (placeInd sort l r a b)) *
          (F.framePassage W sort * (F.framePassage W sort)ᴴ) *
          ((1 : Matrix Y Y ℂ) ⊗ₖ Matrix.diagonal (placeInd sort l r a b)) * F.framePassage W sort := by
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [hu, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc ((1 : Matrix Y Y ℂ) ⊗ₖ _), ← Matrix.mul_kronecker_mul, Matrix.one_mul, placeInd_idem]

theorem adjLeft_place_herm {l r : Fin N} {a : F.X (sort l)} {b : F.X (sort r)}
    (fa : F.PointFlips (sort l) a) (fb : F.PointFlips (sort r) b) :
    (adjLeft (Y := Y) F sort (place F sort l r a b))ᴴ = adjLeft F sort (place F sort l r a b) := by
  rw [adjLeft, listLeft_place sort fa fb, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, placeInd_herm]

theorem adjLeft_place_idem {l r : Fin N} {a : F.X (sort l)} {b : F.X (sort r)}
    (fa : F.PointFlips (sort l) a) (fb : F.PointFlips (sort r) b) :
    adjLeft (Y := Y) F sort (place F sort l r a b) * adjLeft F sort (place F sort l r a b) =
      adjLeft F sort (place F sort l r a b) := by
  rw [adjLeft, listLeft_place sort fa fb, ← Matrix.mul_kronecker_mul, placeInd_idem, Matrix.mul_one]

/-- **The partial trace of `r(p_c)` over the leg** is `c 1`, when every product of a block of the code
of `𝔩` out of `a` with a block of the code of `𝔯` out of `b` has the trace `c`. -/
theorem ptrR_adjRight_place (W : F.Carrier Y) (l r : Fin N) (a : F.X (sort l)) (b : F.X (sort r)) (c : ℂ)
    (hB : ∀ b₁ b₂, (passageBlock (W.pass (sort l)) a b₁ * passageBlock (W.pass (sort r)) b b₂).trace = c) :
    ptrR (adjRight F sort W (place F sort l r a b)) = c • 1 := by
  have herm : ∀ (s : Bool) (x y : F.X s), (passageBlock (W.pass s) x y)ᴴ = passageBlock (W.pass s) x y :=
    fun s x y => ((W.magic s).hermitian x y).eq
  rw [place, adjRight_mul, adjRight, adjRight, listGamma, listGamma,
    FrameChain.rightActM_slotPoint F sort W r b, FrameChain.rightActM_slotPoint F sort W l a]
  simp only [herm]
  rw [Finset.sum_mul, ptrR_sum]
  simp only [Finset.mul_sum, ptrR_sum, ← Matrix.mul_kronecker_mul, ptrR_kron]
  have term : ∀ (b₂ : F.X (sort r)) (b₁ : F.X (sort l)),
      (passageBlock (W.pass (sort r)) b b₂ * passageBlock (W.pass (sort l)) a b₁).trace = c := by
    intro b₂ b₁
    rw [Matrix.trace_mul_comm, hB]
  simp only [term, ← Finset.smul_sum]
  congr 1
  simp only [← Matrix.mul_sum, ← Matrix.sum_mul]
  rw [← rightMulM_sum, ← rightMulM_sum, sum_listGamma, sum_listGamma]
  have hR : rightMulM (F.frameMul sort) (F.frameUnit sort) = 1 := listRight_unit F sort
  rw [hR, Matrix.one_mul]

end Place

/-! ### The cap of the leg -/

section Cap

variable {l r : ℕ} {Pr : Presentation l r} {R : ResiduePalette Pr} {F : CodeFamily Bool} {q : ℕ}
  (K : KindCharts R F q) {N : ℕ} (sort : Fin N → Bool)

local notation "G" => F.Tup sort

/-- The action of `η` at the junction of `Vᵛ V`, in coordinates. -/
theorem junctionAt_two_apply (η : G → ℂ) (g : G) (x y : Fin q) (u : strType q []) (g' : G) (x' y' : Fin q)
    (u' : strType q []) :
    junctionAt K sort [false] [true] (T := [false, true]) rfl η (g, (x, (y, u))) (g', (x', (y', u'))) =
      adjRight F sort (K.legCarrier false) η (g, x) (g', x') * (if y = y' then 1 else 0) := by
  change (adjRight F sort (K.strCarrier [false]) η ⊗ₖ (1 : Matrix (strType q [true]) (strType q [true]) ℂ))
      ((g, (x, ())), (y, u)) ((g', (x', ())), (y', u')) = _
  rw [Matrix.kroneckerMap_apply, adjRight_single]
  congr 1
  rcases u with ⟨⟩
  rcases u' with ⟨⟩
  by_cases h : y = y'
  · subst h; simp
  · rw [if_neg h]
    refine Matrix.one_apply_ne ?_
    intro e
    exact h (congrArg Prod.fst e)

theorem sum_strTwo (b c : Bool) (f : strType q [b, c] → ℂ) : ∑ t, f t = ∑ x : Fin q, ∑ y : Fin q, f (x, (y, ())) := by
  rw [show (∑ t, f t) = ∑ x : Fin q, ∑ t : strType q [c], f (x, t) from Fintype.sum_prod_type (f := f)]
  exact Finset.sum_congr rfl fun x _ => sum_strSingle (q := q) c _

/-- The cap against the action at the junction is the partial trace over the dual leg. -/
theorem cap_junction_cup (pc : G → ℂ) :
    (cupMap F (q := q) sort)ᴴ * junctionAt K sort [false] [true] (T := [false, true]) rfl pc * cupMap F sort =
      ptrR (adjRight F sort (K.legCarrier false) pc) := by
  ext g g'
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply, cupMap, insertVec, legCupVec,
    Matrix.of_apply, ptrR]
  simp only [apply_ite star, star_one, star_zero, ite_mul, zero_mul, mul_ite, mul_zero, one_mul, mul_one]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, Finset.sum_mul, Finset.sum_boole]
  simp only [sum_strTwo]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single x (fun y _ hy => by erw [junctionAt_two_apply]; simp [Ne.symm hy]) (by simp)]
  erw [junctionAt_two_apply]
  simp

/-- **The cap is a multiple of a coisometry**: if the cuts are self-adjoint idempotents, the place is
central and the partial trace of `r(p_c)` over the dual leg is `c 1`, then `ev ev^* = c`. -/
theorem legCap_gram (pc : G → ℂ) (hQh : (legHs K sort pc)ᴴ = legHs K sort pc)
    (hQi : legHs K sort pc * legHs K sort pc = legHs K sort pc) (hPh : (legMs (q := q) sort pc)ᴴ = legMs sort pc)
    (hPi : legMs (q := q) sort pc * legMs sort pc = legMs sort pc)
    (hy : ∀ η, F.frameProd sort pc η = F.frameProd sort η pc) (c : ℂ)
    (htr : ptrR (adjRight F sort (K.legCarrier false) pc) = c • 1) :
    legCap K sort pc * (legCap K sort pc)ᴴ = c • 1 := by
  set ε := strConcatTo K sort [false] [true] [false, true] rfl with hε
  set J := junctionAt K sort [false] [true] (T := [false, true]) rfl pc with hJ
  set D := legHs K sort pc ⊗ₖ legMs (q := q) sort pc with hDdef
  have hcoi : ε * εᴴ = 1 := strConcatTo_coisometry K sort [false] [true] [false, true] rfl
  have hbal : ε * ((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ legMs sort pc) =
      ε * (legHs K sort pc ⊗ₖ (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)) := by
    have h := strConcat_balance (K := K) (sort := sort) [false] [true] pc
    exact h
  have hjun : J * ε = ε * (legHs K sort pc ⊗ₖ (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)) := by
    have h := strConcat_junction (K := K) (sort := sort) [false] [true] pc hy
    exact h
  have hD : ε * D = J * ε := by
    rw [hDdef, show legHs K sort pc ⊗ₖ legMs (q := q) sort pc =
        ((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ legMs sort pc) *
          (legHs K sort pc ⊗ₖ (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)) by
        rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one],
      ← Matrix.mul_assoc, hbal, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hQi, Matrix.mul_one, hjun]
  have hDh : Dᴴ = D := by rw [hDdef, Matrix.conjTranspose_kronecker, hQh, hPh]
  have hDi : D * D = D := by rw [hDdef, ← Matrix.mul_kronecker_mul, hQi, hPi]
  calc legCap K sort pc * (legCap K sort pc)ᴴ
      = (cupMap F (q := q) sort)ᴴ * (ε * (D * Dᴴ) * εᴴ) * cupMap F sort := by
        simp only [legCap, hDdef, hε, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    _ = (cupMap F (q := q) sort)ᴴ * J * cupMap F sort := by
        rw [hDh, hDi, hD, Matrix.mul_assoc J, hcoi, Matrix.mul_one, Matrix.mul_assoc]
    _ = c • 1 := by rw [cap_junction_cup, htr]

end Cap

/-! ### At the matrices of the shores -/

section Shores

open SymPlGH.Evaluation.Odd

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}

/-- The distinguished class of rows carries the point flips, at any number of the left kind. -/
theorem shore_flipsL (M : pair.ShoreMatrices C finite charts) {s : Bool} (hs : s = false)
    {a : (outerCodeFamily _ _ M.hL M.hR).X s} (ha : HEq a charts.left.referenceClass) :
    (outerCodeFamily _ _ M.hL M.hR).PointFlips s a := by
  subst hs
  obtain rfl := eq_of_heq ha
  exact M.flipsL

/-- The distinguished class of columns carries the point flips, at any number of the right kind. -/
theorem shore_flipsR (M : pair.ShoreMatrices C finite charts) {t : Bool} (ht : t = true)
    {b : (outerCodeFamily _ _ M.hL M.hR).X t} (hb : HEq b charts.right.referenceClass) :
    (outerCodeFamily _ _ M.hL M.hR).PointFlips t b := by
  subst ht
  obtain rfl := eq_of_heq hb
  exact M.flipsR

/-- **Lemma 15.43(ii), first part: `ev ev^* = λ₀`** with `λ₀ = |S| |T| / q > 0`, at the matrices of the
shores and a place of the distinguished classes. -/
theorem legCap_gram_shore (M : pair.ShoreMatrices C finite charts) {N : ℕ} (sort : Fin N → Bool)
    (lnum rnum : Fin N) (hl : sort lnum = false) (hr : sort rnum = true)
    (a : (outerCodeFamily _ _ M.hL M.hR).X (sort lnum)) (b : (outerCodeFamily _ _ M.hL M.hR).X (sort rnum))
    (ha : HEq a charts.left.referenceClass) (hb : HEq b charts.right.referenceClass) :
    legCap (shoreKindCharts M) sort (place (outerCodeFamily _ _ M.hL M.hR) sort lnum rnum a b) *
        (legCap (shoreKindCharts M) sort (place (outerCodeFamily _ _ M.hL M.hR) sort lnum rnum a b))ᴴ =
      (((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹ : ℝ) : ℂ) • 1 ∧
      0 < (pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹ := by
  have fa := shore_flipsL M hl ha
  have fb := shore_flipsR M hr hb
  have hB := (shore_blockTraces M (sort lnum) (sort rnum) hl hr a b ha hb false).2
  refine ⟨?_, ?_⟩
  · rw [show ((((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹ : ℝ) : ℂ)) =
        (pair.rightSupport.card : ℂ) * pair.leftSupport.card * (q : ℂ)⁻¹ by push_cast; ring]
    exact legCap_gram _ sort _ (adjRight_place_herm sort _ fa fb) (adjRight_place_idem sort _ fa fb)
      (adjLeft_place_herm sort fa fb) (adjLeft_place_idem sort fa fb) (place_central sort fa fb) _
      (ptrR_adjRight_place sort _ lnum rnum a b _ hB)
  · obtain ⟨⟨x, hx⟩⟩ := M.nonemptyS
    obtain ⟨⟨y, hy⟩⟩ := M.nonemptyT
    have hq : (0 : ℝ) < q := by exact_mod_cast Fin.pos x
    have h1 : (0 : ℝ) < pair.rightSupport.card := by exact_mod_cast Finset.card_pos.mpr ⟨x, hx⟩
    have h2 : (0 : ℝ) < pair.leftSupport.card := by exact_mod_cast Finset.card_pos.mpr ⟨y, hy⟩
    positivity

end Shores

end SymPlGH.Paper.Section15Steps
