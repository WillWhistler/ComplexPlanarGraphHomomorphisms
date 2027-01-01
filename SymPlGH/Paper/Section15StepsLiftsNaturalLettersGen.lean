module

public import SymPlGH.Paper.Section15StepsLiftsNaturalLetters
public import SymPlGH.Paper.Section15StepsLiftsFinePasses39Gen
public import SymPlGH.Paper.Section15StepsLiftsHostSupplyGen
public import SymPlGH.Paper.Section15StepsLiftsLawsGen
public import SymPlGH.Paper.Section15StepsLiftsNaturalGen

/-!
# Section 15.11, Lemma 15.43 (Q2): the products, the units and the cups of the letters commute with the passages

For passages of the fine classes through the padded strings that are passages on the range of the cut (a wire that
the fine classes pass), the product and the unit of the fine classes of a side and the cups of a letter and its dual
commute with the passages of the strings: the blocks along a row and along a column are orthogonal projections
summing to the cut.

* `stringNatural_mul`, `stringNatural_unit`, `stringNatural_cup`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {K : KindCharts (FramedCyclicPresentation.localPalette D period) (shoreFamily M) q} {d : FineCodeData M.X charts.right charts.left}
  {N : ℕ} {sort : Fin N → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}
  {FP : ∀ T : List Bool, FinePasses K sort (shoreFineWires M d) pc (padded T)}

theorem cutBlock_oneGen (T : List Bool) (l : FineLetter) (u u' : fineWire d l.1) (s s' : stringWire d []) :
    cutBlock d (paddedFinePassGen M K d sort pc FP T) (returning K sort pc (padded T)) [l]
        ((stringSplit d l []).symm (u, s)) ((stringSplit d l []).symm (u', s')) =
      passageBlock (paddedFinePassGen M K d sort pc FP T l.1) u u' * returning K sort pc (padded T) := by
  rw [cutBlock_cons d _ _ (fun b => paddedFinePass_hermGen T b), cutBlock_nil]

theorem cutBlock_twoGen (T : List Bool) (l l' : FineLetter) (u u' : fineWire d l.1) (v v' : fineWire d l'.1)
    (s s' : stringWire d []) :
    cutBlock d (paddedFinePassGen M K d sort pc FP T) (returning K sort pc (padded T)) [l, l']
        ((stringSplit d l [l']).symm (u, (stringSplit d l' []).symm (v, s)))
        ((stringSplit d l [l']).symm (u', (stringSplit d l' []).symm (v', s'))) =
      passageBlock (paddedFinePassGen M K d sort pc FP T l.1) u u' *
        (passageBlock (paddedFinePassGen M K d sort pc FP T l'.1) v v' * returning K sort pc (padded T)) := by
  rw [cutBlock_cons d _ _ (fun b => paddedFinePass_hermGen T b), cutBlock_oneGen]

/-- **The product of the fine classes of a side commutes with the passages** of the strings through every padded
string. -/
theorem stringNatural_mulGen (b : Bool) : StringNaturalGen M K d sort pc FP [(b, false), (b, false)] [(b, false)] (strMul d b) := by
  rw [stringNatural_iffGen]
  intro T a' bb
  obtain ⟨⟨x, s⟩, rfl⟩ : ∃ p, (stringSplit d (b, false) []).symm p = a' := ⟨stringSplit d _ _ a', by simp⟩
  obtain ⟨⟨u1, w⟩, rfl⟩ : ∃ p, (stringSplit d (b, false) [(b, false)]).symm p = bb := ⟨stringSplit d _ _ bb, by simp⟩
  obtain ⟨⟨u2, t⟩, rfl⟩ : ∃ p, (stringSplit d (b, false) []).symm p = w := ⟨stringSplit d _ _ w, by simp⟩
  have hc := paddedFinePass_onRangeGen (K := K) (FP := FP) T b
  have hm : ∀ (y z1 z2 : fineWire d b) (s1 s2 : stringWire d []),
      strMul d b ((stringSplit d (b, false) []).symm (y, s1))
        ((stringSplit d (b, false) [(b, false)]).symm (z1, (stringSplit d (b, false) []).symm (z2, s2))) =
        if y = z1 ∧ y = z2 then 1 else 0 := fun _ _ _ _ _ => rfl
  rw [stringWire_sum_cons, stringWire_sum_cons]
  conv_rhs => enter [2, x1]; rw [stringWire_sum_cons]
  simp only [cutBlock_oneGen (FP := FP), cutBlock_twoGen (FP := FP)]
  simp only [Fintype.sum_unique, hm, ite_and, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [← Matrix.mul_assoc, PassageOnRange.rowProduct hc x u2 u1]
  by_cases h : u1 = u2
  · subst h; simp <;> rfl
  · simp [h, Ne.symm h] <;> exact (zero_mul _).symm

/-- **The unit of the fine classes of a side commutes with the passages** of the strings through every padded
string. -/
theorem stringNatural_unitGen (b : Bool) : StringNaturalGen M K d sort pc FP [] [(b, false)] (strUnit d b) := by
  rw [stringNatural_iffGen]
  intro T a' bb
  obtain ⟨⟨x, s⟩, rfl⟩ : ∃ p, (stringSplit d (b, false) []).symm p = a' := ⟨stringSplit d _ _ a', by simp⟩
  have hc := paddedFinePass_onRangeGen (K := K) (FP := FP) T b
  have hQ := (returning_proj_of_finePassesGen (K := K) FP T).2
  rw [stringWire_sum_cons]
  simp only [cutBlock_oneGen (FP := FP), cutBlock_nil]
  simp only [Fintype.sum_unique, strUnit, Matrix.of_apply, one_smul]
  rw [← Finset.sum_mul, hc.2.2.2.2.1 x, hQ]

/-- **The cups of a letter and its dual commute with the passages** of the strings through every padded string. -/
theorem stringNatural_cupGen (b dualFirst : Bool) :
    StringNaturalGen M K d sort pc FP [] [(b, dualFirst), (b, !dualFirst)] (strCup d b dualFirst) := by
  rw [stringNatural_iffGen]
  intro T a' bb
  obtain ⟨⟨x1, w⟩, rfl⟩ : ∃ p, (stringSplit d (b, dualFirst) [(b, !dualFirst)]).symm p = a' :=
    ⟨stringSplit d _ _ a', by simp⟩
  obtain ⟨⟨x2, s⟩, rfl⟩ : ∃ p, (stringSplit d (b, !dualFirst) []).symm p = w := ⟨stringSplit d _ _ w, by simp⟩
  have hc := paddedFinePass_onRangeGen (K := K) (FP := FP) T b
  have hQ := (returning_proj_of_finePassesGen (K := K) FP T).2
  have hm : ∀ (y1 y2 : fineWire d b) (s1 : stringWire d []) (s2 : stringWire d []),
      strCup d b dualFirst ((stringSplit d (b, dualFirst) [(b, !dualFirst)]).symm
        (y1, (stringSplit d (b, !dualFirst) []).symm (y2, s1))) s2 = if y1 = y2 then 1 else 0 := fun _ _ _ _ => rfl
  have hm' : strCup d b dualFirst ((stringSplit d (b, dualFirst) [(b, !dualFirst)]).symm
      (x1, (stringSplit d (b, !dualFirst) []).symm (x2, s))) bb = if x1 = x2 then 1 else 0 := hm _ _ _ _
  rw [stringWire_sum_cons]
  conv_lhs => enter [2, y1]; rw [stringWire_sum_cons]
  simp only [cutBlock_twoGen (FP := FP), cutBlock_nil, Fintype.sum_unique, hm, hm', ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [← Matrix.mul_assoc, hc.2.2.2.1, ite_mul, zero_mul]
  by_cases h : x1 = x2
  · subst h
    simp only [if_true]
    rw [← Finset.sum_mul, hc.2.2.2.2.1 x1, hQ]
  · simp [h]

/-- **The passage of Lemma 15.26 commutes with the passages** of the strings through every padded string ((Q1)),
when the passages of the two sides satisfy the Yang–Baxter relation with it. -/
theorem stringNatural_pass_of_braidGen (i j : Bool)
    (h : ∀ T : List Bool, ProbeHalfBraid (finePass d i j) (paddedFinePassGen M K d sort pc FP T i)
      (paddedFinePassGen M K d sort pc FP T j)) :
    StringNaturalGen M K d sort pc FP [(i, false), (j, false)] [(j, false), (i, false)] (strPass d i j) := by
  rw [stringNatural_iffGen]
  intro T a' bb
  obtain ⟨⟨y1, w⟩, rfl⟩ : ∃ p, (stringSplit d (j, false) [(i, false)]).symm p = a' := ⟨stringSplit d _ _ a', by simp⟩
  obtain ⟨⟨y2, s⟩, rfl⟩ : ∃ p, (stringSplit d (i, false) []).symm p = w := ⟨stringSplit d _ _ w, by simp⟩
  obtain ⟨⟨u1, w'⟩, rfl⟩ : ∃ p, (stringSplit d (i, false) [(j, false)]).symm p = bb := ⟨stringSplit d _ _ bb, by simp⟩
  obtain ⟨⟨u2, t⟩, rfl⟩ : ∃ p, (stringSplit d (j, false) []).symm p = w' := ⟨stringSplit d _ _ w', by simp⟩
  have hb := h T u1 y2 u2 y1
  have hm : ∀ (z1 : fineWire d j) (z2 : fineWire d i) (x1 : fineWire d i) (x2 : fineWire d j)
      (s1 s2 : stringWire d []),
      strPass d i j ((stringSplit d (j, false) [(i, false)]).symm (z1, (stringSplit d (i, false) []).symm (z2, s1)))
        ((stringSplit d (i, false) [(j, false)]).symm (x1, (stringSplit d (j, false) []).symm (x2, s2))) =
        finePass d i j (z1, z2) (x1, x2) := fun _ _ _ _ _ _ => rfl
  rw [stringWire_sum_cons, stringWire_sum_cons]
  conv_lhs => enter [2, z1]; rw [stringWire_sum_cons]
  conv_rhs => enter [2, x1]; rw [stringWire_sum_cons]
  simp only [cutBlock_twoGen (FP := FP), Fintype.sum_unique, hm]
  simp only [Fintype.sum_prod_type] at hb
  have e1 : ∀ (A : Matrix _ _ ℂ) (c : ℂ) (B : Matrix _ _ ℂ), c • (A * (B * returning K sort pc (padded T))) =
      (c • (A * B)) * returning K sort pc (padded T) := fun A c B => by
    rw [smul_mul_assoc, Matrix.mul_assoc]
  simp only [e1, ← Finset.sum_mul]
  rw [hb]

end SymPlGH.Paper.Section15Steps
