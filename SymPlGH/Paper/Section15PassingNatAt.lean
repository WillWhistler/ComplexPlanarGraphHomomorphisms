module

public import SymPlGH.Paper.Section15StepsLiftsAnchoredNatural
public import SymPlGH.Paper.Section15StepsLiftsRuleL3CutPassages
public import SymPlGH.Paper.Section15StepsBothSidesBraidSides

/-!
# Section 15.11, (15.passingnat) at a single wire: the maps of `𝔉₁` commute with the passages through `𝒯`

The maps of the kinds (PS1) to (PS3), the anchored projections and the projections onto the objects of grade zero
commute with the passages of the strings through every wire `𝒯` that the fine classes pass with a nonzero transparent
vector (15.passingnat), not only through the padded strings: each step uses only that the passages of the fine
classes through `𝒯` are passages on the range of the cut, with self-adjoint blocks, realisable, satisfying the
Yang–Baxter relation with the passage of the fine classes through each other, with a transparent vector. Here `𝒯` is
an arbitrary string `T` returning to the place (`FinePasses` at `T`), in particular a single leg.

* `NaturalAt`, `naturalAt_iff`: naturality of a map between strings for the cut passages `c` through a wire cut by
  `Q`, block by block;
* `naturalAt_id`, `naturalAt_comp`, `naturalAt_adjoint`, `naturalAt_juxt`, `naturalAt_of_keeps`: the closure
  properties;
* `naturalAt_mul`, `naturalAt_unit`, `naturalAt_cup`, `naturalAt_pass`: the products, units, cups and passages;
* `AnchorBlocksAt`, `passesUnchanged_of_anchorBlocksAt`: the vectors of an anchor pass the wire unchanged;
* `keeps_anchor_at`: (PS3) at a string `T` returning to the place;
* `QMap.naturalAt`, `Anchored.naturalAt`, `FineMap.naturalAt`: every map of `𝔉₁` commutes with the passages through
  `T`;
* `cutComp_natural_of_naturalAt`, `F0Map.cutComp_natural`: (15.passingnat) for `𝔉₀`, the passages of the objects of
  grade zero through `T` cut at the place.

Paper: Lemma 15.43, (PS1)–(PS3), (15.passingnat).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Generic

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {d : FineCodeData M.X charts.right charts.left}
  {Tw : Type} [Fintype Tw] [DecidableEq Tw]
  (c : ∀ b : Bool, Matrix (Tw × fineWire d b) (fineWire d b × Tw) ℂ) (Q : Matrix Tw Tw ℂ)

/-- The passage of a string through the wire, cut by `Q`: `c_L (1 ⊗ Q)`. -/
abbrev cutPassAt (L : List FineLetter) : Matrix (Tw × stringWire d L) (stringWire d L × Tw) ℂ :=
  stringPass d c L * ((1 : Matrix (stringWire d L) (stringWire d L) ℂ) ⊗ₖ Q)

/-- **A map between strings commutes with the cut passages through the wire**: `c_{L'} (g ⊗ 1) = (1 ⊗ g) c_L` on the
range of the cut. -/
def NaturalAt (L L' : List FineLetter) (g : Matrix (stringWire d L') (stringWire d L) ℂ) : Prop :=
  cutPassAt c Q L' * (g ⊗ₖ (1 : Matrix Tw Tw ℂ)) = ((1 : Matrix Tw Tw ℂ) ⊗ₖ g) * cutPassAt c Q L

theorem cutPassAt_block (L : List FineLetter) (a b : stringWire d L) :
    passageBlock (cutPassAt c Q L) a b = cutBlock d c Q L a b :=
  passageBlock_mul_cut _ _ a b

theorem naturalAt_iff {L L' : List FineLetter} (g : Matrix (stringWire d L') (stringWire d L) ℂ) :
    NaturalAt c Q L L' g ↔ ∀ (a' : stringWire d L') (b : stringWire d L),
      ∑ b', g b' b • cutBlock d c Q L' a' b' = ∑ a, g a' a • cutBlock d c Q L a b := by
  unfold NaturalAt
  rw [natural_iff_blocks]
  simp only [cutPassAt_block]

variable {c Q}
variable (hc : ∀ b, PassageOnRange Q (c b)) (hQ : Qᴴ = Q ∧ Q * Q = Q)

include hc hQ in
/-- The cut passage of a string is unitary on the cut space. -/
theorem cutPassAt_unitary (L : List FineLetter) :
    (cutPassAt c Q L)ᴴ * cutPassAt c Q L = (1 : Matrix (stringWire d L) (stringWire d L) ℂ) ⊗ₖ Q ∧
      cutPassAt c Q L * (cutPassAt c Q L)ᴴ = Q ⊗ₖ (1 : Matrix (stringWire d L) (stringWire d L) ℂ) := by
  constructor
  · rw [hostSupply_adj_mul_iff]
    intro a b
    simp only [cutPassAt_block]
    exact cutBlock_adj d _ hc hQ L a b
  · rw [hostSupply_mul_adj_iff]
    intro a b
    simp only [cutPassAt_block]
    exact cutBlock_mul_adj d _ hc hQ L a b

omit hc hQ in
theorem naturalAt_id (L : List FineLetter) : NaturalAt c Q L L 1 := by
  unfold NaturalAt
  rw [Matrix.one_kronecker_one, Matrix.one_kronecker_one, Matrix.mul_one, Matrix.one_mul]

omit hc hQ in
theorem naturalAt_comp {L L' L'' : List FineLetter} {f : Matrix (stringWire d L') (stringWire d L) ℂ}
    {g : Matrix (stringWire d L'') (stringWire d L') ℂ} (hf : NaturalAt c Q L L' f) (hg : NaturalAt c Q L' L'' g) :
    NaturalAt c Q L L'' (g * f) := by
  unfold NaturalAt at *
  have e1 : (g * f) ⊗ₖ (1 : Matrix Tw Tw ℂ) = (g ⊗ₖ (1 : Matrix Tw Tw ℂ)) * (f ⊗ₖ (1 : Matrix Tw Tw ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  have e2 : (1 : Matrix Tw Tw ℂ) ⊗ₖ (g * f) = ((1 : Matrix Tw Tw ℂ) ⊗ₖ g) * ((1 : Matrix Tw Tw ℂ) ⊗ₖ f) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  rw [e1, e2, ← Matrix.mul_assoc, hg, Matrix.mul_assoc, hf, Matrix.mul_assoc]

include hc hQ in
theorem naturalAt_adjoint {L L' : List FineLetter} {f : Matrix (stringWire d L') (stringWire d L) ℂ}
    (hf : NaturalAt c Q L L' f) : NaturalAt c Q L' L fᴴ := by
  unfold NaturalAt at *
  set C₁ := cutPassAt c Q L with hC₁
  set C₂ := cutPassAt c Q L' with hC₂
  obtain ⟨u₁, v₁⟩ := cutPassAt_unitary hc hQ L
  obtain ⟨u₂, v₂⟩ := cutPassAt_unitary hc hQ L'
  rw [← hC₁] at u₁ v₁
  rw [← hC₂] at u₂ v₂
  have hA : (fᴴ ⊗ₖ (1 : Matrix Tw Tw ℂ)) * C₂ᴴ = C₁ᴴ * ((1 : Matrix Tw Tw ℂ) ⊗ₖ fᴴ) := by
    have k := congrArg conjTranspose hf
    simpa only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one] using k
  have p₁ : C₁ * ((1 : Matrix (stringWire d L) (stringWire d L) ℂ) ⊗ₖ Q) = C₁ := by
    rw [← u₁, ← Matrix.mul_assoc]
    exact fixed_of_partialIsometry C₁ (by rw [u₁, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hQ.2])
  have p₂ : (Q ⊗ₖ (1 : Matrix (stringWire d L') (stringWire d L') ℂ)) * C₂ = C₂ := by
    rw [← v₂]
    exact fixed_of_partialIsometry C₂ (by rw [u₂, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hQ.2])
  have kc : ∀ {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] (x : Matrix A B ℂ)
      (y : Matrix Tw Tw ℂ), (x ⊗ₖ (1 : Matrix Tw Tw ℂ)) * ((1 : Matrix B B ℂ) ⊗ₖ y) =
        ((1 : Matrix A A ℂ) ⊗ₖ y) * (x ⊗ₖ (1 : Matrix Tw Tw ℂ)) := fun x y => by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul,
      Matrix.mul_one]
  have kc' : ∀ {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] (x : Matrix A B ℂ)
      (y : Matrix Tw Tw ℂ), (y ⊗ₖ (1 : Matrix A A ℂ)) * ((1 : Matrix Tw Tw ℂ) ⊗ₖ x) =
        ((1 : Matrix Tw Tw ℂ) ⊗ₖ x) * (y ⊗ₖ (1 : Matrix B B ℂ)) := fun x y => by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul,
      Matrix.mul_one]
  calc C₁ * (fᴴ ⊗ₖ (1 : Matrix Tw Tw ℂ))
      = C₁ * ((fᴴ ⊗ₖ (1 : Matrix Tw Tw ℂ)) * ((1 : Matrix (stringWire d L') (stringWire d L') ℂ) ⊗ₖ Q)) := by
        rw [kc, ← Matrix.mul_assoc, p₁]
    _ = C₁ * C₁ᴴ * ((1 : Matrix Tw Tw ℂ) ⊗ₖ fᴴ) * C₂ := by
        rw [← u₂, ← Matrix.mul_assoc (fᴴ ⊗ₖ _), hA]; simp only [Matrix.mul_assoc]
    _ = (1 : Matrix Tw Tw ℂ) ⊗ₖ fᴴ * C₂ := by
        rw [v₁, kc', Matrix.mul_assoc, p₂]

include hc hQ in
theorem naturalAt_juxt {L₁ L₁' L₂ L₂' : List FineLetter} {f₁ : Matrix (stringWire d L₁') (stringWire d L₁) ℂ}
    {f₂ : Matrix (stringWire d L₂') (stringWire d L₂) ℂ} (h₁ : NaturalAt c Q L₁ L₁' f₁)
    (h₂ : NaturalAt c Q L₂ L₂' f₂) :
    NaturalAt c Q (L₁ ++ L₂) (L₁' ++ L₂')
      ((f₁ ⊗ₖ f₂).submatrix (stringAppendEquiv d L₁' L₂') (stringAppendEquiv d L₁ L₂)) := by
  rw [naturalAt_iff] at h₁ h₂ ⊢
  intro a' b
  set e := stringAppendEquiv d L₁ L₂ with he
  set e' := stringAppendEquiv d L₁' L₂' with he'
  have hL : ∑ b', ((f₁ ⊗ₖ f₂).submatrix e' e) b' b • cutBlock d c Q (L₁' ++ L₂') a' b' =
      (∑ x, f₁ x (e b).1 • cutBlock d c Q L₁' (e' a').1 x) * (∑ y, f₂ y (e b).2 • cutBlock d c Q L₂' (e' a').2 y) := by
    rw [sum_smul_mul_sum]
    rw [← e'.sum_comp (fun p => (f₁ p.1 (e b).1 * f₂ p.2 (e b).2) •
      (cutBlock d c Q L₁' (e' a').1 p.1 * cutBlock d c Q L₂' (e' a').2 p.2))]
    refine Finset.sum_congr rfl fun b' _ => ?_
    rw [cutBlock_append c hc hQ L₁' L₂' a' b']
    rfl
  have hR : ∑ a, ((f₁ ⊗ₖ f₂).submatrix e' e) a' a • cutBlock d c Q (L₁ ++ L₂) a b =
      (∑ x, f₁ (e' a').1 x • cutBlock d c Q L₁ x (e b).1) * (∑ y, f₂ (e' a').2 y • cutBlock d c Q L₂ y (e b).2) := by
    rw [sum_smul_mul_sum]
    rw [← e.sum_comp (fun p => (f₁ (e' a').1 p.1 * f₂ (e' a').2 p.2) •
      (cutBlock d c Q L₁ p.1 (e b).1 * cutBlock d c Q L₂ p.2 (e b).2))]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [cutBlock_append c hc hQ L₁ L₂ a b]
    rfl
  rw [hL, hR, h₁, h₂]

omit hc hQ in
/-- **A map commuting with the passage of the string commutes with the cut passage.** -/
theorem naturalAt_of_keeps {L : List FineLetter} {e : Matrix (stringWire d L) (stringWire d L) ℂ}
    (h : ((1 : Matrix Tw Tw ℂ) ⊗ₖ e) * stringPass d c L = stringPass d c L * (e ⊗ₖ (1 : Matrix Tw Tw ℂ))) :
    NaturalAt c Q L L e := by
  unfold NaturalAt cutPassAt
  rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have e1 : e ⊗ₖ Q = (e ⊗ₖ (1 : Matrix Tw Tw ℂ)) * ((1 : Matrix (stringWire d L) (stringWire d L) ℂ) ⊗ₖ Q) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rw [e1, ← Matrix.mul_assoc, ← h, Matrix.mul_assoc]

omit hQ in
include hc in
theorem cutBlockAt_one (l : FineLetter) (u u' : fineWire d l.1) (s s' : stringWire d []) :
    cutBlock d c Q [l] ((stringSplit d l []).symm (u, s)) ((stringSplit d l []).symm (u', s')) =
      passageBlock (c l.1) u u' * Q := by
  rw [cutBlock_cons d _ _ (fun b => (hc b).hostSupply_herm), cutBlock_nil]

omit hQ in
include hc in
theorem cutBlockAt_two (l l' : FineLetter) (u u' : fineWire d l.1) (v v' : fineWire d l'.1)
    (s s' : stringWire d []) :
    cutBlock d c Q [l, l'] ((stringSplit d l [l']).symm (u, (stringSplit d l' []).symm (v, s)))
        ((stringSplit d l [l']).symm (u', (stringSplit d l' []).symm (v', s'))) =
      passageBlock (c l.1) u u' * (passageBlock (c l'.1) v v' * Q) := by
  rw [cutBlock_cons d _ _ (fun b => (hc b).hostSupply_herm), cutBlockAt_one hc]

omit hQ in
include hc in
/-- **The product of the fine classes of a side commutes with the cut passages.** -/
theorem naturalAt_mul (b : Bool) : NaturalAt c Q [(b, false), (b, false)] [(b, false)] (strMul d b) := by
  rw [naturalAt_iff]
  intro a' bb
  obtain ⟨⟨x, s⟩, rfl⟩ : ∃ p, (stringSplit d (b, false) []).symm p = a' := ⟨stringSplit d _ _ a', by simp⟩
  obtain ⟨⟨u1, w⟩, rfl⟩ : ∃ p, (stringSplit d (b, false) [(b, false)]).symm p = bb := ⟨stringSplit d _ _ bb, by simp⟩
  obtain ⟨⟨u2, t⟩, rfl⟩ : ∃ p, (stringSplit d (b, false) []).symm p = w := ⟨stringSplit d _ _ w, by simp⟩
  have hcb := hc b
  have hm : ∀ (y z1 z2 : fineWire d b) (s1 s2 : stringWire d []),
      strMul d b ((stringSplit d (b, false) []).symm (y, s1))
        ((stringSplit d (b, false) [(b, false)]).symm (z1, (stringSplit d (b, false) []).symm (z2, s2))) =
        if y = z1 ∧ y = z2 then 1 else 0 := fun _ _ _ _ _ => rfl
  rw [stringWire_sum_cons, stringWire_sum_cons]
  conv_rhs => enter [2, x1]; rw [stringWire_sum_cons]
  simp only [cutBlockAt_one hc, cutBlockAt_two hc]
  simp only [Fintype.sum_unique, hm, ite_and, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [← Matrix.mul_assoc, PassageOnRange.rowProduct hcb x u2 u1]
  by_cases h : u1 = u2
  · subst h; simp
  · simp [h, Ne.symm h]

include hc hQ in
/-- **The unit of the fine classes of a side commutes with the cut passages.** -/
theorem naturalAt_unit (b : Bool) : NaturalAt c Q [] [(b, false)] (strUnit d b) := by
  rw [naturalAt_iff]
  intro a' bb
  obtain ⟨⟨x, s⟩, rfl⟩ : ∃ p, (stringSplit d (b, false) []).symm p = a' := ⟨stringSplit d _ _ a', by simp⟩
  have hcb := hc b
  rw [stringWire_sum_cons]
  simp only [cutBlockAt_one hc, cutBlock_nil]
  simp only [Fintype.sum_unique, strUnit, Matrix.of_apply, one_smul]
  rw [← Finset.sum_mul, hcb.2.2.2.2.1 x, hQ.2]

include hc hQ in
/-- **The cups of a letter and its dual commute with the cut passages.** -/
theorem naturalAt_cup (b dualFirst : Bool) :
    NaturalAt c Q [] [(b, dualFirst), (b, !dualFirst)] (strCup d b dualFirst) := by
  rw [naturalAt_iff]
  intro a' bb
  obtain ⟨⟨x1, w⟩, rfl⟩ : ∃ p, (stringSplit d (b, dualFirst) [(b, !dualFirst)]).symm p = a' :=
    ⟨stringSplit d _ _ a', by simp⟩
  obtain ⟨⟨x2, s⟩, rfl⟩ : ∃ p, (stringSplit d (b, !dualFirst) []).symm p = w := ⟨stringSplit d _ _ w, by simp⟩
  have hcb := hc b
  have hm : ∀ (y1 y2 : fineWire d b) (s1 : stringWire d []) (s2 : stringWire d []),
      strCup d b dualFirst ((stringSplit d (b, dualFirst) [(b, !dualFirst)]).symm
        (y1, (stringSplit d (b, !dualFirst) []).symm (y2, s1))) s2 = if y1 = y2 then 1 else 0 := fun _ _ _ _ => rfl
  have hm' : strCup d b dualFirst ((stringSplit d (b, dualFirst) [(b, !dualFirst)]).symm
      (x1, (stringSplit d (b, !dualFirst) []).symm (x2, s))) bb = if x1 = x2 then 1 else 0 := hm _ _ _ _
  rw [stringWire_sum_cons]
  conv_lhs => enter [2, y1]; rw [stringWire_sum_cons]
  simp only [cutBlockAt_two hc, cutBlock_nil, Fintype.sum_unique, hm, hm', ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [← Matrix.mul_assoc, hcb.2.2.2.1, ite_mul, zero_mul]
  by_cases h : x1 = x2
  · subst h
    simp only [ite_true]
    rw [← Finset.sum_mul, hcb.2.2.2.2.1 x1, hQ.2]
  · simp [h]

omit hQ in
include hc in
/-- **The passage of Lemma 15.26 commutes with the cut passages**, when the passages of the two sides satisfy the
Yang–Baxter relation with it. -/
theorem naturalAt_pass (i j : Bool) (h : ProbeHalfBraid (finePass d i j) (c i) (c j)) :
    NaturalAt c Q [(i, false), (j, false)] [(j, false), (i, false)] (strPass d i j) := by
  rw [naturalAt_iff]
  intro a' bb
  obtain ⟨⟨y1, w⟩, rfl⟩ : ∃ p, (stringSplit d (j, false) [(i, false)]).symm p = a' := ⟨stringSplit d _ _ a', by simp⟩
  obtain ⟨⟨y2, s⟩, rfl⟩ : ∃ p, (stringSplit d (i, false) []).symm p = w := ⟨stringSplit d _ _ w, by simp⟩
  obtain ⟨⟨u1, w'⟩, rfl⟩ : ∃ p, (stringSplit d (i, false) [(j, false)]).symm p = bb := ⟨stringSplit d _ _ bb, by simp⟩
  obtain ⟨⟨u2, t⟩, rfl⟩ : ∃ p, (stringSplit d (j, false) []).symm p = w' := ⟨stringSplit d _ _ w', by simp⟩
  have hb := h u1 y2 u2 y1
  have hm : ∀ (z1 : fineWire d j) (z2 : fineWire d i) (x1 : fineWire d i) (x2 : fineWire d j)
      (s1 s2 : stringWire d []),
      strPass d i j ((stringSplit d (j, false) [(i, false)]).symm (z1, (stringSplit d (i, false) []).symm (z2, s1)))
        ((stringSplit d (i, false) [(j, false)]).symm (x1, (stringSplit d (j, false) []).symm (x2, s2))) =
        finePass d i j (z1, z2) (x1, x2) := fun _ _ _ _ _ _ => rfl
  rw [stringWire_sum_cons, stringWire_sum_cons]
  conv_lhs => enter [2, z1]; rw [stringWire_sum_cons]
  conv_rhs => enter [2, x1]; rw [stringWire_sum_cons]
  simp only [cutBlockAt_two hc, Fintype.sum_unique, hm]
  simp only [Fintype.sum_prod_type] at hb
  have e1 : ∀ (A : Matrix Tw Tw ℂ) (c : ℂ) (B : Matrix Tw Tw ℂ), c • (A * (B * Q)) = (c • (A * B)) * Q :=
    fun A c B => by rw [smul_mul_assoc, Matrix.mul_assoc]
  simp only [e1, ← Finset.sum_mul]
  rw [hb]

omit hc hQ in
/-- **A vector of a string passes the wire unchanged, on the entries of the cut passage**: `∑_b x(b) B_{y b} = x(y) Q`. -/
def AnchorBlocksAt (c : ∀ b : Bool, Matrix (Tw × fineWire d b) (fineWire d b × Tw) ℂ) (Q : Matrix Tw Tw ℂ)
    (L : List FineLetter) (x : stringWire d L → ℂ) : Prop :=
  ∀ y, ∑ b, x b • cutBlock d c Q L y b = x y • Q

omit hc hQ in
theorem passesUnchanged_of_anchorBlocksAt {L : List FineLetter} {x : stringWire d L → ℂ}
    (h : AnchorBlocksAt c Q L x) : PassesUnchanged (stringPass d c L) Q x := by
  intro t ht
  funext ⟨t', y⟩
  set cb := cutBlock d c Q L
  have e1 : ∀ b, cb y b *ᵥ t = passageBlock (stringPass d c L) y b *ᵥ t := fun b => by
    simp only [cb, cutBlock]
    rw [← Matrix.mulVec_mulVec, ht]
  have e2 : ((∑ b, x b • cb y b) *ᵥ t) t' = ((x y • Q) *ᵥ t) t' := by rw [h y]
  rw [Matrix.sum_mulVec, Matrix.smul_mulVec, ht] at e2
  simp only [Finset.sum_apply, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, e1] at e2
  have key : (stringPass d c L *ᵥ fun p => x p.1 * t p.2) (t', y) =
      ∑ b, x b * (passageBlock (stringPass d c L) y b *ᵥ t) t' := by
    simp only [Matrix.mulVec, dotProduct, passageBlock, Matrix.of_apply]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring
  rw [key, e2]
  exact mul_comm _ _

include hc hQ in
/-- **The cut passage of a string carries the vector `𝟙` across**: `∑_b B_{y b} = Q`. -/
theorem cutBlockAt_rowSum : ∀ (L : List FineLetter) (y : stringWire d L), ∑ b, cutBlock d c Q L y b = Q
  | [], y => by rw [Fintype.sum_unique, cutBlock_nil]
  | l :: L, y => by
      obtain ⟨⟨u, s⟩, rfl⟩ : ∃ p, (stringSplit d l L).symm p = y := ⟨stringSplit d _ _ y, by simp⟩
      have hcl := hc l.1
      rw [stringWire_sum_cons]
      simp only [cutBlock_cons d _ _ (fun b => (hc b).hostSupply_herm), ← Matrix.mul_sum, cutBlockAt_rowSum L s]
      rw [← Finset.sum_mul, hcl.2.2.2.2.1 u, hQ.2]

include hc hQ in
theorem anchorBlocksAt_ones (L : List FineLetter) : AnchorBlocksAt c Q L (fun _ => (1 : ℂ)) := by
  intro y
  simp only [one_smul]
  exact cutBlockAt_rowSum hc hQ L y

include hc hQ in
theorem anchorBlocksAt_cup (b dualFirst : Bool) :
    AnchorBlocksAt c Q [(b, dualFirst), (b, !dualFirst)] (fun y => strCup d b dualFirst y ()) := by
  intro y
  obtain ⟨⟨x1, w⟩, rfl⟩ : ∃ p, (stringSplit d (b, dualFirst) [(b, !dualFirst)]).symm p = y :=
    ⟨stringSplit d _ _ y, by simp⟩
  obtain ⟨⟨x2, s⟩, rfl⟩ : ∃ p, (stringSplit d (b, !dualFirst) []).symm p = w := ⟨stringSplit d _ _ w, by simp⟩
  have hcb := hc b
  have hm : ∀ (y1 y2 : fineWire d b) (s1 : stringWire d []),
      strCup d b dualFirst ((stringSplit d (b, dualFirst) [(b, !dualFirst)]).symm
        (y1, (stringSplit d (b, !dualFirst) []).symm (y2, s1))) () = if y1 = y2 then 1 else 0 := fun _ _ _ => rfl
  rw [stringWire_sum_cons]
  conv_lhs => enter [2, y1]; rw [stringWire_sum_cons]
  simp only [cutBlockAt_two hc, Fintype.sum_unique, hm, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [← Matrix.mul_assoc, hcb.2.2.2.1, ite_mul, zero_mul]
  by_cases h : x1 = x2
  · subst h
    simp only [ite_true]
    rw [← Finset.sum_mul, hcb.2.2.2.2.1 x1, hQ.2]
  · simp [h]

omit hc hQ in
theorem anchorBlocksAt_map {L L' : List FineLetter} {x : stringWire d L → ℂ}
    {f : Matrix (stringWire d L') (stringWire d L) ℂ} (hx : AnchorBlocksAt c Q L x)
    (hf : NaturalAt c Q L L' f) : AnchorBlocksAt c Q L' (f *ᵥ x) := by
  rw [naturalAt_iff] at hf
  intro y
  calc ∑ b', (f *ᵥ x) b' • cutBlock d c Q L' y b'
      = ∑ b, x b • ∑ b', f b' b • cutBlock d c Q L' y b' := by
        simp only [Matrix.mulVec, dotProduct, Finset.sum_smul, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]
    _ = ∑ b, x b • ∑ a, f y a • cutBlock d c Q L a b :=
        Finset.sum_congr rfl fun b _ => by rw [hf y b]
    _ = ∑ a, f y a • ∑ b, x b • cutBlock d c Q L a b := by
        simp only [Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]
    _ = ∑ a, f y a • (x a • Q) := Finset.sum_congr rfl fun a _ => by rw [hx a]
    _ = (f *ᵥ x) y • Q := by
        simp only [smul_smul, ← Finset.sum_smul]
        rfl

include hc hQ in
theorem anchorBlocksAt_juxt {L₁ L₂ : List FineLetter} {x₁ : stringWire d L₁ → ℂ}
    {x₂ : stringWire d L₂ → ℂ} (h₁ : AnchorBlocksAt c Q L₁ x₁) (h₂ : AnchorBlocksAt c Q L₂ x₂) :
    AnchorBlocksAt c Q (L₁ ++ L₂)
      (fun z => x₁ (stringAppendEquiv d L₁ L₂ z).1 * x₂ (stringAppendEquiv d L₁ L₂ z).2) := by
  intro y
  set e := stringAppendEquiv d L₁ L₂
  calc ∑ b, (x₁ (e b).1 * x₂ (e b).2) • cutBlock d c Q (L₁ ++ L₂) y b
      = (∑ b₁, x₁ b₁ • cutBlock d c Q L₁ (e y).1 b₁) * (∑ b₂, x₂ b₂ • cutBlock d c Q L₂ (e y).2 b₂) := by
        rw [sum_smul_mul_sum]
        rw [← e.sum_comp (fun p => (x₁ p.1 * x₂ p.2) • (cutBlock d c Q L₁ (e y).1 p.1 * cutBlock d c Q L₂ (e y).2 p.2))]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [cutBlock_append c hc hQ L₁ L₂ y b]
    _ = (x₁ (e y).1 * x₂ (e y).2) • Q := by
        rw [h₁, h₂, Matrix.smul_mul, Matrix.mul_smul, hQ.2, smul_smul]

omit hc hQ in
/-- The compressed cut passage is the cut passage of the string, compressed: `(1 ⊗ ι^*) c_L (1 ⊗ Q) (ι ⊗ 1)`. -/
theorem cutComp_eq_cutPassAt {Xo : Type} [Fintype Xo] [DecidableEq Xo] (L : List FineLetter)
    (ι : Matrix (stringWire d L) Xo ℂ) :
    cutComp d L ι c Q = ((1 : Matrix Tw Tw ℂ) ⊗ₖ ιᴴ) * cutPassAt c Q L * (ι ⊗ₖ (1 : Matrix Tw Tw ℂ)) := by
  have e : (ι ⊗ₖ (1 : Matrix Tw Tw ℂ)) * ((1 : Matrix Xo Xo ℂ) ⊗ₖ Q) =
      ((1 : Matrix (stringWire d L) (stringWire d L) ℂ) ⊗ₖ Q) * (ι ⊗ₖ (1 : Matrix Tw Tw ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul,
      Matrix.mul_one]
  unfold cutComp cutPassAt
  rw [Matrix.mul_assoc _ (ι ⊗ₖ _), e]
  simp only [Matrix.mul_assoc]

omit hc hQ in
/-- **A compression of a natural map commutes with the compressed cut passages** (15.passingnat for `𝔉₀`): for `g`
natural between the strings, carrying the range of `ι` into that of `ι'`, with the cut passage of the first string
keeping the range of `ι`, the compression `f = ι'^* g ι` satisfies `c_{X'} (f ⊗ 1) = (1 ⊗ f) c_X`. -/
theorem cutComp_natural_of_naturalAt {Xo Xo' : Type} [Fintype Xo] [DecidableEq Xo] [Fintype Xo'] [DecidableEq Xo']
    {L L' : List FineLetter} {ι : Matrix (stringWire d L) Xo ℂ} {ι' : Matrix (stringWire d L') Xo' ℂ}
    (hι : ιᴴ * ι = 1) (hk : CutKeeps d L ι c Q) {g : Matrix (stringWire d L') (stringWire d L) ℂ}
    (hg : NaturalAt c Q L L' g) (hcomm : g * (ι * ιᴴ) = (ι' * ι'ᴴ) * g) :
    cutComp d L' ι' c Q * ((ι'ᴴ * g * ι) ⊗ₖ (1 : Matrix Tw Tw ℂ)) =
      ((1 : Matrix Tw Tw ℂ) ⊗ₖ (ι'ᴴ * g * ι)) * cutComp d L ι c Q := by
  rw [cutComp_eq_cutPassAt, cutComp_eq_cutPassAt]
  have eL : ι' ⊗ₖ (1 : Matrix Tw Tw ℂ) * ((ι'ᴴ * g * ι) ⊗ₖ (1 : Matrix Tw Tw ℂ)) =
      g ⊗ₖ (1 : Matrix Tw Tw ℂ) * (ι ⊗ₖ (1 : Matrix Tw Tw ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    congr 1
    calc ι' * (ι'ᴴ * g * ι) = (ι' * ι'ᴴ * g) * ι := by simp only [Matrix.mul_assoc]
      _ = g * ι * (ιᴴ * ι) := by rw [← hcomm]; simp only [Matrix.mul_assoc]
      _ = g * ι := by rw [hι, Matrix.mul_one]
  have eR : (1 : Matrix Tw Tw ℂ) ⊗ₖ (ι'ᴴ * g * ι) * ((1 : Matrix Tw Tw ℂ) ⊗ₖ ιᴴ) =
      (1 : Matrix Tw Tw ℂ) ⊗ₖ (ι'ᴴ * g) * ((1 : Matrix Tw Tw ℂ) ⊗ₖ (ι * ιᴴ)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    simp only [Matrix.mul_assoc]
  have eI : (ι * ιᴴ) ⊗ₖ (1 : Matrix Tw Tw ℂ) * (ι ⊗ₖ (1 : Matrix Tw Tw ℂ)) = ι ⊗ₖ (1 : Matrix Tw Tw ℂ) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_assoc, hι, Matrix.mul_one]
  have eG : (1 : Matrix Tw Tw ℂ) ⊗ₖ ι'ᴴ * ((1 : Matrix Tw Tw ℂ) ⊗ₖ g) = (1 : Matrix Tw Tw ℂ) ⊗ₖ (ι'ᴴ * g) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  have hg' := hg
  unfold NaturalAt at hg'
  have hk' : (1 : Matrix Tw Tw ℂ) ⊗ₖ (ι * ιᴴ) * cutPassAt c Q L = cutPassAt c Q L * ((ι * ιᴴ) ⊗ₖ (1 : Matrix Tw Tw ℂ)) :=
    hk
  calc (1 : Matrix Tw Tw ℂ) ⊗ₖ ι'ᴴ * cutPassAt c Q L' * (ι' ⊗ₖ (1 : Matrix Tw Tw ℂ)) *
        ((ι'ᴴ * g * ι) ⊗ₖ (1 : Matrix Tw Tw ℂ))
      = (1 : Matrix Tw Tw ℂ) ⊗ₖ ι'ᴴ * (cutPassAt c Q L' * (g ⊗ₖ (1 : Matrix Tw Tw ℂ))) *
          (ι ⊗ₖ (1 : Matrix Tw Tw ℂ)) := by
        rw [Matrix.mul_assoc _ (ι' ⊗ₖ _), eL]; simp only [Matrix.mul_assoc]
    _ = (1 : Matrix Tw Tw ℂ) ⊗ₖ (ι'ᴴ * g) * cutPassAt c Q L * (ι ⊗ₖ (1 : Matrix Tw Tw ℂ)) := by
        rw [hg', ← Matrix.mul_assoc, eG]
    _ = (1 : Matrix Tw Tw ℂ) ⊗ₖ (ι'ᴴ * g) * ((1 : Matrix Tw Tw ℂ) ⊗ₖ (ι * ιᴴ) * cutPassAt c Q L) *
          (ι ⊗ₖ (1 : Matrix Tw Tw ℂ)) := by
        rw [hk']; simp only [Matrix.mul_assoc, eI]
    _ = (1 : Matrix Tw Tw ℂ) ⊗ₖ (ι'ᴴ * g * ι) * ((1 : Matrix Tw Tw ℂ) ⊗ₖ ιᴴ * cutPassAt c Q L *
          (ι ⊗ₖ (1 : Matrix Tw Tw ℂ))) := by
        simp only [← Matrix.mul_assoc]
        rw [eR]

end Generic

section Keeps

open MarkedRectangularOperator

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {d : FineCodeData M.X charts.right charts.left}
  {N : ℕ} {sort : Fin N → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}

local notation "G" => CodeFamily.Tup (shoreFamily M) sort
local notation "LP" => FramedCyclicPresentation.localPalette D period

/-- **(PS3) at a string returning to the place**: a realisable orthogonal projection on a string that fixes a nonzero
vector which the string `T` passes unchanged commutes with the cut passage of the string through `T`. -/
theorem keeps_anchor_at (xfer : SymPlGH.Evaluation.Odd.Record.FineToLocal D period M.X hl hr)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
    {T : List Bool} (W : FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc T)
    (L : List FineLetter) {e : Matrix (stringWire d L) (stringWire d L) ℂ} (hr : StringRealisable M d L L e)
    (heh : eᴴ = e) (hei : e * e = e) {x₀ : stringWire d L → ℂ} (hx₀ : x₀ ≠ 0) (hfix : e *ᵥ x₀ = x₀)
    (hpu : PassesUnchanged (stringPass d (finePassOf W) L) (returning (shoreKindCharts M) sort pc T) x₀) :
    ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ e) *
        (stringPass d (finePassOf W) L * ((1 : Matrix (stringWire d L) (stringWire d L) ℂ) ⊗ₖ
          returning (shoreKindCharts M) sort pc T)) =
      (stringPass d (finePassOf W) L * ((1 : Matrix (stringWire d L) (stringWire d L) ℂ) ⊗ₖ
          returning (shoreKindCharts M) sort pc T)) *
        (e ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)) := by
  obtain ⟨Mi⟩ := SymPlGH.Evaluation.Odd.Typed.exists_localComplexMirror C
  let Ad : BankAdjointData LP := ⟨Mi.placement, Mi.edge, Mi.left, Mi.right, conj, keep⟩
  have hc : ∀ b, PassageOnRange (returning (shoreKindCharts M) sort pc T) (finePassOf W b) :=
    finePassOf_onRange W
  have hQ : (returning (shoreKindCharts M) sort pc T)ᴴ = returning (shoreKindCharts M) sort pc T ∧
      returning (shoreKindCharts M) sort pc T * returning (shoreKindCharts M) sort pc T =
        returning (shoreKindCharts M) sort pc T := by
    haveI : Nonempty (fineWire d false) := FineCodeData.nonempty d false
    exact (hc false).proj
  have hJ := SymPlGH.Decision.Spaces.Pair.isoMat_spec hQ.1 hQ.2
  set J := SymPlGH.Decision.Spaces.Pair.isoMat (returning (shoreKindCharts M) sort pc T) with hJdef
  refine keeps_cut_of_compressed d hJ (finePassOf W) hc L ?_
  set u : ∀ b : Bool, Matrix (_ × fineWire d b) (fineWire d b × _) ℂ := fun b => rangeCompressPass J (finePassOf W b)
    with hu
  have hh : ∀ (b : Bool) (a a' : fineWire d b), (passageBlock (u b) a a')ᴴ = passageBlock (u b) a a' :=
    fun b => compressPass_herm hJ (hc b)
  set Wc := listLegChart M sort T with hWc
  have isoH : (Wc.chart * J)ᴴ * (Wc.chart * J) = 1 := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Wc.chartᴴ, Wc.iso, Matrix.one_mul, hJ.1]
  have wire : (1 : Matrix _ _ ℂ) ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank Wc.side Wc.side Wc.current Wc.current
      (Wc.chart * J) (Wc.chart * J) :=
    (FramedCyclicPresentation.localPalette D period).currentCodeMapBank_rangeWire (by rw [hJ.2]; exact returning_mem_at Ad W)
  have hfine : ∀ b : Bool, (1 : Matrix (fineWire d b) (fineWire d b) ℂ) ∈
      (FramedCyclicPresentation.localPalette D period).currentCodeMapBank (fun _ : Fin 1 => d.F.shore b) (fun _ : Fin 1 => d.F.shore b) 0 0 (d.F.chart b) (d.F.chart b) :=
    fun b => SymPlGH.Evaluation.Odd.Record.fineToLocal_zero xfer (d.F.wire b)
  have hempty := SymPlGH.Evaluation.Odd.Record.fineToLocal_zero xfer (emptyWire_mem d)
  have hletter : ∀ b : Bool, u b ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank (Fin.append (fun _ : Fin 1 => d.F.shore b) Wc.side)
      (Fin.append Wc.side (fun _ : Fin 1 => d.F.shore b)) (Fin.append 0 Wc.current) (Fin.append Wc.current 0)
      (orderedProductChart (d.F.chart b) (Wc.chart * J)) (orderedProductChart (Wc.chart * J) (d.F.chart b)) := by
    intro b
    refine bank_of_table LP (finePassOf_mem Ad W b) ?_
    have core : (J ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ)) * u b *
        ((1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ Jᴴ) = finePassOf W b := by
      rw [hu]
      unfold rangeCompressPass
      have e1 : (J ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ)) * (Jᴴ ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ)) =
          returning (shoreKindCharts M) sort pc T ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ) := by
        rw [← Matrix.mul_kronecker_mul, hJ.2, Matrix.one_mul]
      have e2 : ((1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ J) * ((1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ Jᴴ) =
          (1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ returning (shoreKindCharts M) sort pc T := by
        rw [← Matrix.mul_kronecker_mul, hJ.2, Matrix.one_mul]
      calc (J ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ)) *
            ((Jᴴ ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ)) * finePassOf W b *
              ((1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ J)) *
            ((1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ Jᴴ)
          = (returning (shoreKindCharts M) sort pc T ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ)) *
              finePassOf W b *
              ((1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ returning (shoreKindCharts M) sort pc T) := by
            rw [← e1, ← e2]; simp only [Matrix.mul_assoc]
        _ = finePassOf W b := by
            refine compress_passage_ext fun a a' => ?_
            rw [passageBlock_mul_cut, passageBlock_cut_mul, ((hc b).2.2.1 a a').2, ((hc b).2.2.1 a a').1]
    rw [orderedProductChart_mul_right, orderedProductChart_mul_left, conjTranspose_mul, conjTranspose_kronecker,
      conjTranspose_one, ← core]
    simp only [Matrix.mul_assoc]
    rfl
  have hseed : ∀ b, Transparent (u b) (Jᴴ *ᵥ W.seed) := fun b =>
    compressPass_transparent hJ (hc b) W.seed_mem (finePassOf_seed W b)
  have ht0 : Jᴴ *ᵥ W.seed ≠ 0 := by
    intro h0
    apply W.seed_ne
    rw [← W.seed_mem, ← hJ.2, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
  have hanc : ∀ s, stringPass d u L *ᵥ tensorVec x₀ s = tensorVec s x₀ := by
    intro s
    have hcut := stringPass_cut_eq d hJ (finePassOf W) hc L
    have hQt : returning (shoreKindCharts M) sort pc T *ᵥ (J *ᵥ s) = J *ᵥ s := by
      calc returning (shoreKindCharts M) sort pc T *ᵥ (J *ᵥ s) = (J * Jᴴ) *ᵥ (J *ᵥ s) := by rw [hJ.2]
        _ = J *ᵥ s := by rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hJ.1, Matrix.mul_one]
    have e1 := congrArg (· *ᵥ tensorVec x₀ (J *ᵥ s)) hcut
    simp only at e1
    have hp : stringPass d (finePassOf W) L *ᵥ tensorVec x₀ (J *ᵥ s) = tensorVec (J *ᵥ s) x₀ := hpu _ hQt
    rw [← Matrix.mulVec_mulVec, kronecker_mulVec_tensorVec', Matrix.one_mulVec, hQt, hp,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, kronecker_mulVec_tensorVec', Matrix.one_mulVec,
      Matrix.mulVec_mulVec s Jᴴ J, hJ.1, Matrix.one_mulVec] at e1

    have hJJ : (Jᴴ ⊗ₖ (1 : Matrix (stringWire d L) (stringWire d L) ℂ)) * (J ⊗ₖ (1 : Matrix (stringWire d L) (stringWire d L) ℂ)) = 1 := by
      rw [← Matrix.mul_kronecker_mul, hJ.1, Matrix.one_mul, Matrix.one_kronecker_one]
    calc stringPass d u L *ᵥ tensorVec x₀ s
        = (Jᴴ ⊗ₖ (1 : Matrix (stringWire d L) (stringWire d L) ℂ)) *ᵥ ((J ⊗ₖ (1 : Matrix (stringWire d L) (stringWire d L) ℂ)) *ᵥ
            (stringPass d u L *ᵥ tensorVec x₀ s)) := by rw [Matrix.mulVec_mulVec, hJJ, Matrix.one_mulVec]
      _ = (Jᴴ ⊗ₖ (1 : Matrix (stringWire d L) (stringWire d L) ℂ)) *ᵥ tensorVec (J *ᵥ s) x₀ := by rw [e1]
      _ = tensorVec s x₀ := by
          rw [kronecker_mulVec_tensorVec', Matrix.one_mulVec, Matrix.mulVec_mulVec, hJ.1, Matrix.one_mulVec]
  exact keeps_of_anchor_bank d LP Wc.side Wc.current (Wc.chart * J) Ad isoH wire L
    (C.finite_markedRays_of_rawType finite _) (stringPass d u L)
    (stringPass_unitary_of d u hh (fun b => compressPass_unitary hJ (hc b)) L) hx₀ hanc ht0
    (stringPass_transparent_of d u hh hseed L)
    (stringPass_mem_bank d LP Wc.side Wc.current (Wc.chart * J) u hh isoH wire hfine hempty hletter L)
    heh hei hr hfix

end Keeps

section Place

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : SymPlGH.Evaluation.Odd.Record.ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period}
  {finite : C.HasFiniteRawType} [Nonempty pair.rightSupport] {M : pair.ShoreMatrices C finite S.charts}
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : SymPlGH.Evaluation.Odd.Record.FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) {d : FineCodeData M.X S.charts.right S.charts.left}
  {N : ℕ} {sort : Fin (N + 1) → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}

local notation "G" => CodeFamily.Tup (shoreFamily M) sort

theorem finePassOf_proj {T : List Bool} (W : FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc T) :
    (returning (shoreKindCharts M) sort pc T)ᴴ = returning (shoreKindCharts M) sort pc T ∧
      returning (shoreKindCharts M) sort pc T * returning (shoreKindCharts M) sort pc T =
        returning (shoreKindCharts M) sort pc T := by
  haveI : Nonempty (fineWire d false) := FineCodeData.nonempty d false
  exact (finePassOf_onRange W false).proj

include xfer roots conj keep positive in
/-- **The passages of the fine classes through a string returning to the place satisfy the Yang–Baxter relation with
the passage of Lemma 15.26** (Lemma 13.5, (Q1)), for every two sides. -/
theorem finePassOf_braid (hpc : IsPlace M sort pc) {T : List Bool}
    (W : FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc T) (i j : Bool) :
    ProbeHalfBraid (finePass d i j) (finePassOf W i) (finePassOf W j) := by
  have hQ := finePassOf_proj W
  refine finePasses_braid_sides M xfer conj keep d i j (listLegChart M sort T)
    (kindList_returning_realisable M xfer roots conj keep sort positive hpc T) hQ.1 hQ.2 (finePassOf W)
    (finePassOf_onRange W) ?_ W.seed W.seed_mem W.seed_ne ?_
  · intro b; cases b
    · exact W.realL
    · exact W.realR
  · intro b; cases b
    · exact W.seed_transparentL
    · exact W.seed_transparentR

variable {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)}

include xfer roots conj keep positive in
/-- **The maps of the kinds (PS1) to (PS3) commute with the cut passages through a string returning to the place.** -/
theorem QMap.naturalAt (hpc : IsPlace M sort pc) {T : List Bool}
    (W : FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc T) {L L' : List FineLetter}
    {f : Matrix (stringWire d L') (stringWire d L) ℂ} (hf : QMap M d sort pc FP L L' f) :
    NaturalAt (finePassOf W) (returning (shoreKindCharts M) sort pc T) L L' f := by
  have hc := finePassOf_onRange W
  have hQ := finePassOf_proj W
  induction hf with
  | pass i j => exact naturalAt_pass hc i j (finePassOf_braid xfer roots conj keep positive hpc W i j)
  | mul b => exact naturalAt_mul hc b
  | mulAdj b => exact naturalAt_adjoint hc hQ (naturalAt_mul hc b)
  | unit b => exact naturalAt_unit hc hQ b
  | unitAdj b => exact naturalAt_adjoint hc hQ (naturalAt_unit hc hQ b)
  | cup b df => exact naturalAt_cup hc hQ b df
  | cupAdj b df => exact naturalAt_adjoint hc hQ (naturalAt_cup hc hQ b df)
  | proj L e her heh hei hx =>
      obtain ⟨x₀, hx₀, hfix, hpu⟩ := hx
      exact (keeps_anchor_at xfer conj keep W L her heh hei hx₀ hfix (hpu.atList W)).symm
  | id L => exact naturalAt_id L
  | comp _ _ ih₁ ih₂ => exact naturalAt_comp ih₁ ih₂
  | juxt _ _ ih₁ ih₂ => exact naturalAt_juxt hc hQ ih₁ ih₂

include xfer roots conj keep positive in
/-- **Every vector of an anchor passes a string returning to the place unchanged**, on the entries of the cut
passages. -/
theorem AnchorVector.anchorBlocksAt (hpc : IsPlace M sort pc) {T : List Bool}
    (W : FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc T) {L : List FineLetter}
    {x : stringWire d L → ℂ} (hx : AnchorVector M d sort pc FP L x) :
    AnchorBlocksAt (finePassOf W) (returning (shoreKindCharts M) sort pc T) L x := by
  have hc := finePassOf_onRange W
  have hQ := finePassOf_proj W
  induction hx with
  | ones L => exact anchorBlocksAt_ones hc hQ L
  | cup b df => exact anchorBlocksAt_cup hc hQ b df
  | map _ hf ih => exact anchorBlocksAt_map ih (QMap.naturalAt xfer roots conj keep positive hpc W hf)
  | juxt _ _ ih₁ ih₂ => exact anchorBlocksAt_juxt hc hQ ih₁ ih₂

include xfer roots conj keep positive in
/-- **The anchored projections commute with the cut passages through a string returning to the place.** -/
theorem Anchored.naturalAt (hpc : IsPlace M sort pc) {T : List Bool}
    (W : FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc T) {L : List FineLetter}
    {e : Matrix (stringWire d L) (stringWire d L) ℂ} (he : Anchored M d sort pc FP L e) :
    NaturalAt (finePassOf W) (returning (shoreKindCharts M) sort pc T) L L e := by
  obtain ⟨her, heh, hei, x₀, hx₀, hfix, hav⟩ := he
  exact (keeps_anchor_at xfer conj keep W L her heh hei hx₀ hfix
    (passesUnchanged_of_anchorBlocksAt (AnchorVector.anchorBlocksAt xfer roots conj keep positive hpc W hav))).symm

include xfer roots conj keep positive in
/-- **Every map of `𝔉₁` commutes with the cut passages of the strings through a string returning to the place**
(15.passingnat, for every wire that the fine classes pass, here `T` with the passages `W`). -/
theorem FineMap.naturalAt (hpc : IsPlace M sort pc) {T : List Bool}
    (W : FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc T) {L L' : List FineLetter}
    {g : Matrix (stringWire d L') (stringWire d L) ℂ} (hg : FineMap M d sort pc FP L L' g) :
    NaturalAt (finePassOf W) (returning (shoreKindCharts M) sort pc T) L L' g := by
  have hc := finePassOf_onRange W
  have hQ := finePassOf_proj W
  induction hg with
  | mul b => exact naturalAt_mul hc b
  | unit b => exact naturalAt_unit hc hQ b
  | pass i j => exact naturalAt_pass hc i j (finePassOf_braid xfer roots conj keep positive hpc W i j)
  | cup b df => exact naturalAt_cup hc hQ b df
  | anchored L e he => exact Anchored.naturalAt xfer roots conj keep positive hpc W he
  | objProj L Pz e _ _ _ _ hk => exact naturalAt_of_keeps (hk.atList W)
  | id L => exact naturalAt_id L
  | comp _ _ ih₁ ih₂ => exact naturalAt_comp ih₁ ih₂
  | adjoint _ ih => exact naturalAt_adjoint hc hQ ih
  | juxt _ _ ih₁ ih₂ => exact naturalAt_juxt hc hQ ih₁ ih₂

include xfer roots conj keep positive in
/-- **Every map of `𝔉₀` commutes with the passages of the objects of grade zero through a string returning to the
place, cut at the place** (15.passingnat): `c_{X', T} (f ⊗ 1) = (1 ⊗ f) c_{X, T}` for the compressed cut passages, at
every string `T`, in particular at a single leg. -/
theorem F0Map.cutComp_natural (hpc : IsPlace M sort pc) {X X' : GradeZeroRange M d sort pc FP}
    {f : Matrix X'.Xo X.Xo ℂ} (hf : F0Map X X' f) {T : List Bool}
    (W : FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc T) :
    cutComp d X'.word X'.incl (finePassOf W) (returning (shoreKindCharts M) sort pc T) *
        (f ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)) =
      ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ f) *
        cutComp d X.word X.incl (finePassOf W) (returning (shoreKindCharts M) sort pc T) := by
  obtain ⟨g, hg, hcomm, rfl⟩ := hf
  exact cutComp_natural_of_naturalAt X.iso (X.cutKeepsAt xfer conj keep W)
    (FineMap.naturalAt xfer roots conj keep positive hpc W hg) hcomm

end Place

end SymPlGH.Paper.Section15Steps
