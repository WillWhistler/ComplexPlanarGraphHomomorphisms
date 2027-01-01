module

public import SymPlGH.Paper.Section15StepsShoreChartsKinds
public import SymPlGH.Paper.Section15DualLegCharts

/-!
# Lemma 15.17(a): the wires of Part D at the charts of the shore with the dual leg

At the charts `K′ = dualLegCharts M` the leg of the letter `b` is the leg of the letter `!b` of the shore, and the
list wire is that of the shore. The identities of the legs and of the strings of legs, the caps, the passages of the
coarse label wires through a string of legs, the regroupings of strings and the concatenations are realisable at
`K′` as at the shore: a string `b T` of `K′` is the leg `!b` of the shore beside the string `T` of `K′`, and each
fact on strings follows letter by letter.

* `legWord_wireK'`, `legString_wireK'`: the identities of a leg and of a string of legs;
* `legStringCap_realisableK'`, `capRealisableK'`: the caps of a leg and its dual;
* `strCarrier_pass_mem_sideK'`, `strCarrier_pass_memK'`: the passages of the coarse label wires through a string;
* `legString_split_realisableK'`, `legString_join_realisableK'`, `cons_split_realisableK'`,
  `cons_join_realisableK'`, `lastLetter_split_realisableK'`, `lastLetter_join_realisableK'`: the regroupings;
* `legCopyRight_realisableK'`, `legCopyLeft_realisableK'`, `thetaContract_realisableK'`: the products with `A`;
* `kindList_returning_realisableK'`, `kindList_strConcat_realisableK'`, `kindList_concat_one_realisableK'`,
  `kindList_concat_realisable_oneK'`: the projections onto returning strings and the concatenations;
* `returning_realisableK'`, `strTransferCarrier_pass_memK'`, `Corner.gluingK'`, `gluing_realisableK'`: the gluing
  map `Θ_{S,S'}` of (7f).

Paper: Lemma 15.17(a); Lemma 15.36; Lemma 15.38.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Structure SymPlGH.TwoSorted
  SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces Word
open WordChart
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))

local notation "LP" => FramedCyclicPresentation.localPalette D period

/-! ### The legs and the strings of legs -/

/-- The currents of a leg and of its dual are opposite, at `K′`. -/
theorem legCurrent_notK' (b : Bool) :
    (dualLegCharts M).legCurrent (!b) = -(dualLegCharts M).legCurrent b :=
  legCurrent_not (M := M) (!b)

/-- **The identity of a leg of `K′` is a member** at its pin chart. -/
theorem legWord_wireK' (Cy : FramedCyclicPresentation D period) (positive : 0 < q) (b : Bool) :
    ((dualLegCharts M).legWord b).Realisable ((dualLegCharts M).legWord b) 1 :=
  legWord_wire (M := M) Cy positive (!b)

/-- **The identity of a string of legs of `K′` is a member.** -/
theorem legString_wireK' (Cy : FramedCyclicPresentation D period) (positive : 0 < q) :
    ∀ T : List Bool, ((dualLegCharts M).legString T).Realisable ((dualLegCharts M).legString T) 1
  | [] => legString_wire (M := M) Cy positive []
  | b :: T => by
    have h := (legWord_wireK' M Cy positive b).tensor (legString_wireK' Cy positive T)
    rw [Matrix.one_kronecker_one] at h
    exact h

include conj keep in
/-- **The cap of a leg of `K′` and its dual is realisable**, on the strings of legs: the cap of the string
`[!b, b]` of the shore. -/
theorem legStringCap_realisableK' (Cy : FramedCyclicPresentation D period) (positive : 0 < q) (b : Bool) :
    ((dualLegCharts M).legString [b, !b]).Realisable ((dualLegCharts M).legString [])
      (legStringCap (q := q)) :=
  legStringCap_realisable (M := M) Cy positive conj keep (!b)

/-- **The caps of a leg of `K′` are realisable**: the cap of `Vᵛ V` of `K′` is the cap of `V Vᵛ` of the shore, and
the cap of `V Vᵛ` of `K′` that of `Vᵛ V` of the shore. -/
theorem capRealisableK' {N : ℕ} (sort : Fin N → Bool) :
    ∀ (hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder)
    (hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder),
    FineToLocal D period M.X hl hr → 0 < q → 0 < period →
    ∀ (conj : D.presentation.field.K →+* D.presentation.field.K),
      (∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a)) →
      (dualLegCharts M).Realisable sort [false, true] [] (cap M sort) ∧
        (dualLegCharts M).Realisable sort [true, false] [] (cap' M sort) := by
  intro hl hr xfer positive hper conj keep
  obtain ⟨h1, h2⟩ := capRealisable (M := M) sort hl hr xfer positive hper conj keep
  have e1 : cap M sort = cap' M sort := by
    ext ⟨g, u⟩ ⟨g', x, y, v⟩
    rfl
  exact ⟨e1 ▸ h2, e1.symm ▸ h1⟩

/-! ### The passages of the coarse label wires through a string of legs -/

include xfer in
/-- **The passage of the coarse label wire `s` through a string of legs of `K′` is a member**, letter by letter. -/
theorem strCarrier_pass_mem_sideK' (Cy : FramedCyclicPresentation D period) (positive : 0 < q) (s : Bool) :
    ∀ T : List Bool, ((dualLegCharts M).strCarrier T).pass s ∈
      (LP).currentCodeMapBank
        (Fin.append (shores (outerCodeWord D period s)) ((dualLegCharts M).legString T).side)
        (Fin.append ((dualLegCharts M).legString T).side (shores (outerCodeWord D period s)))
        (Fin.append (currents (outerCodeWord D period s)) ((dualLegCharts M).legString T).current)
        (Fin.append ((dualLegCharts M).legString T).current (currents (outerCodeWord D period s)))
        (orderedProductChart (outerCodeChart S.charts s) ((dualLegCharts M).legString T).chart)
        (orderedProductChart ((dualLegCharts M).legString T).chart (outerCodeChart S.charts s))
  | [] => strCarrier_pass_mem_side M xfer Cy positive s []
  | b :: T => by
    rw [KindCharts.strCarrier, CodeFamily.Carrier.tensor_pass]
    have hleg : ((dualLegCharts M).legCarrier b).pass s ∈
        (LP).currentCodeMapBank
          (Fin.append (shores (outerCodeWord D period s)) ((dualLegCharts M).legWord b).side)
          (Fin.append ((dualLegCharts M).legWord b).side (shores (outerCodeWord D period s)))
          (Fin.append (currents (outerCodeWord D period s)) ((dualLegCharts M).legWord b).current)
          (Fin.append ((dualLegCharts M).legWord b).current (currents (outerCodeWord D period s)))
          (orderedProductChart (outerCodeChart S.charts s) ((dualLegCharts M).legWord b).chart)
          (orderedProductChart ((dualLegCharts M).legWord b).chart (outerCodeChart S.charts s)) := by
      cases b
      · exact ChargedBase.pass_mem xfer ⟨false, 1, M.L1, leftL1_eq M⟩ s
      · exact ChargedBase.pass_mem xfer ⟨false, period - 1, M.Lv, leftLv_eq M⟩ s
    exact (LP).currentCodeMapBank_successiveCarrierPassage
      (outerCodeChart_iso S.charts s) ((dualLegCharts M).legWord b).iso ((dualLegCharts M).legString T).iso
      hleg (strCarrier_pass_mem_sideK' Cy positive s T) (legWord_wireK' M Cy positive b)
      (legString_wireK' M Cy positive T)

include xfer in
/-- **The passage of the coarse classes of columns through a string of legs of `K′` is a member.** -/
theorem strCarrier_pass_memK' (Cy : FramedCyclicPresentation D period) (positive : 0 < q) (T : List Bool) :
    ((dualLegCharts M).strCarrier T).pass true ∈
      (LP).currentCodeMapBank
        (Fin.append (shores (outerCodeWord D period true)) ((dualLegCharts M).legString T).side)
        (Fin.append ((dualLegCharts M).legString T).side (shores (outerCodeWord D period true)))
        (Fin.append (currents (outerCodeWord D period true)) ((dualLegCharts M).legString T).current)
        (Fin.append ((dualLegCharts M).legString T).current (currents (outerCodeWord D period true)))
        (orderedProductChart (outerCodeChart S.charts true) ((dualLegCharts M).legString T).chart)
        (orderedProductChart ((dualLegCharts M).legString T).chart (outerCodeChart S.charts true)) :=
  strCarrier_pass_mem_sideK' M xfer Cy positive true T

/-! ### The regroupings of strings of legs -/

/-- **The string `S T` of legs of `K′` is the string `S` beside the string `T`.** -/
theorem legString_split_realisableK' (positive : 0 < q) :
    ∀ S' T : List Bool, ((dualLegCharts M).legString (S' ++ T)).Realisable
      (((dualLegCharts M).legString S').tensor ((dualLegCharts M).legString T))
      (coordRelabel (strAppendEquiv (q := q) S' T).symm)
  | [], T => (legString_wireK' M C positive T).unitLeft
  | b :: S', T => by
    have h1 := (legWord_wireK' M C positive b).tensor (legString_split_realisableK' positive S' T)
    have h2 := Realisable.assocL (legWord_wireK' M C positive b) (legString_wireK' M C positive S')
      (legString_wireK' M C positive T)
    refine (h1.comp h2).of_eq ?_
    rw [one_kron_coordRelabel, coordRelabel_mul_coordRelabel]
    exact coordRelabel_congr fun _ => rfl

/-- **The string `S` beside the string `T` of legs of `K′` is the string `S T`.** -/
theorem legString_join_realisableK' (positive : 0 < q) :
    ∀ S' T : List Bool, (((dualLegCharts M).legString S').tensor ((dualLegCharts M).legString T)).Realisable
      ((dualLegCharts M).legString (S' ++ T)) (coordRelabel (strAppendEquiv (q := q) S' T))
  | [], T => (legString_wireK' M C positive T).unitLeft_symm
  | b :: S', T => by
    have h1 := Realisable.assocR (legWord_wireK' M C positive b) (legString_wireK' M C positive S')
      (legString_wireK' M C positive T)
    have h2 := (legWord_wireK' M C positive b).tensor (legString_join_realisableK' positive S' T)
    refine (h1.comp h2).of_eq ?_
    rw [one_kron_coordRelabel, coordRelabel_mul_coordRelabel]
    exact coordRelabel_congr fun _ => rfl

/-- **The string of one leg of `K′` is the leg.** -/
theorem singleString_leg_realisableK' (positive : 0 < q) (b : Bool) :
    ((dualLegCharts M).legString [b]).Realisable ((dualLegCharts M).legWord b)
      (coordRelabel (singleEquiv (q := q) b).symm) :=
  (legWord_wireK' M C positive b).unitRight_symm

/-- **A leg of `K′` is the string of that one leg.** -/
theorem leg_singleString_realisableK' (positive : 0 < q) (b : Bool) :
    ((dualLegCharts M).legWord b).Realisable ((dualLegCharts M).legString [b])
      (coordRelabel (singleEquiv (q := q) b)) :=
  leg_singleString_realisable M positive (!b)

/-- **The string `S b` of legs of `K′` is the string `S` beside the leg `b`.** -/
theorem lastLetter_split_realisableK' (positive : 0 < q) (S' : List Bool) (b : Bool) :
    ((dualLegCharts M).legString (S' ++ [b])).Realisable
      (((dualLegCharts M).legString S').tensor ((dualLegCharts M).legWord b))
      (coordRelabel (lastLetterEquiv (q := q) S' b)) := by
  have h := (legString_split_realisableK' M positive S' [b]).comp
    ((legString_wireK' M C positive S').tensor (singleString_leg_realisableK' M positive b))
  refine h.of_eq ?_
  rw [one_kron_coordRelabel (singleEquiv (q := q) b).symm, coordRelabel_mul_coordRelabel]
  rfl

/-- **The string `S` beside the leg `b` of `K′` is the string `S b`.** -/
theorem lastLetter_join_realisableK' (positive : 0 < q) (S' : List Bool) (b : Bool) :
    (((dualLegCharts M).legString S').tensor ((dualLegCharts M).legWord b)).Realisable
      ((dualLegCharts M).legString (S' ++ [b])) (coordRelabel (lastLetterEquiv (q := q) S' b).symm) := by
  have h := ((legString_wireK' M C positive S').tensor (leg_singleString_realisableK' M positive b)).comp
    (legString_join_realisableK' M positive S' [b])
  refine h.of_eq ?_
  rw [one_kron_coordRelabel (singleEquiv (q := q) b), coordRelabel_mul_coordRelabel]
  exact coordRelabel_congr fun _ => rfl

/-- **The product of a leg of `K′` with the leg `A` on its right is realisable.** -/
theorem legCopyRight_realisableK' (positive : 0 < q) (b : Bool) :
    (((dualLegCharts M).legWord b).tensor (legAWord D period)).Realisable ((dualLegCharts M).legWord b)
      (coordinateCopy (C := Fin q))ᴴ :=
  legCopyRight_realisable M positive (!b)

/-- **The product of a leg of `K′` with the leg `A` on its left is realisable.** -/
theorem legCopyLeft_realisableK' (positive : 0 < q) (b : Bool) :
    ((legAWord D period).tensor ((dualLegCharts M).legWord b)).Realisable ((dualLegCharts M).legWord b)
      (coordinateCopy (C := Fin q))ᴴ :=
  legCopyLeft_realisable M positive (!b)

/-- **The string `b T` of `K′` is the leg `b` beside the string `T`**, as a relabelling of coordinates. -/
theorem cons_split_realisableK' (positive : 0 < q) (b : Bool) (T : List Bool) :
    ((dualLegCharts M).legString (b :: T)).Realisable
      (((dualLegCharts M).legWord b).tensor ((dualLegCharts M).legString T))
      (coordRelabel (consEquiv (q := q) b T)) :=
  (LP).currentCodeMapBank_recastCuts
    (legString_wireK' M C positive (b :: T)) rfl rfl rfl rfl rfl rfl (Equiv.refl _) (consEquiv b T)
    (by ext; rfl) (by ext; rfl)

/-- **The leg `b` beside the string `T` of `K′` is the string `b T`**, as a relabelling of coordinates. -/
theorem cons_join_realisableK' (positive : 0 < q) (b : Bool) (T : List Bool) :
    (((dualLegCharts M).legWord b).tensor ((dualLegCharts M).legString T)).Realisable
      ((dualLegCharts M).legString (b :: T)) (coordRelabel (consEquiv (q := q) b T).symm) :=
  (LP).currentCodeMapBank_recastCuts
    (legString_wireK' M C positive (b :: T)) rfl rfl rfl rfl rfl rfl (consEquiv b T) (Equiv.refl _)
    (by ext; rfl) (by ext; rfl)

/-- **The multiplication of the last letter of `S` and of the first letter of `S'` by the two letters of the transfer
wire is realisable** at `K′`: from `(S ⊗ (A ⊗ A)) ⊗ S'` to the string `S S'`. -/
theorem thetaContract_realisableK' (positive : 0 < q) (S₀ : List Bool) (b b' : Bool) (S₁ : List Bool) :
    ((((dualLegCharts M).legString (S₀ ++ [b])).tensor ((legAWord D period).tensor (legAWord D period))).tensor
        ((dualLegCharts M).legString (b' :: S₁))).Realisable
      ((dualLegCharts M).legString ((S₀ ++ [b]) ++ (b' :: S₁))) (Corner.thetaContract (q := q) S₀ b b' S₁) := by
  have wS0 := legString_wireK' M C positive S₀
  have wS1 := legString_wireK' M C positive S₁
  have wb := legWord_wireK' M C positive b
  have wb' := legWord_wireK' M C positive b'
  have wA := legAWord_wire (D := D) C positive
  have wAA := wA.tensor_one wA
  have wT' := legString_wireK' M C positive (b' :: S₁)
  have wbA := wb.tensor_one wA
  have wSbA := wS0.tensor_one wbA
  have m1 := ((lastLetter_split_realisableK' M positive S₀ b).tensor wAA).tensor wT'
  have r1 := (Realisable.assocR wS0 wb wAA).tensor wT'
  have r2 := (wS0.tensor (Realisable.assocL wb wA wA)).tensor wT'
  have r3 := (Realisable.assocL wS0 wbA wA).tensor wT'
  have wb'S1 := wb'.tensor_one wS1
  have k1 := (wSbA.tensor_one wA).tensor (cons_split_realisableK' M positive b' S₁)
  have r4 := Realisable.assocR wSbA wA wb'S1
  have r5 := wSbA.tensor (Realisable.assocL wA wb' wS1)
  have c := (wS0.tensor (legCopyRight_realisableK' M positive b)).tensor
    ((legCopyLeft_realisableK' M positive b').tensor wS1)
  have k2 := (wS0.tensor_one wb).tensor (cons_join_realisableK' M positive b' S₁)
  have j1 := (lastLetter_join_realisableK' M positive S₀ b).tensor wT'
  have j2 := legString_join_realisableK' M positive (S₀ ++ [b]) (b' :: S₁)
  refine ((((((((((m1.comp r1).comp r2).comp r3).comp k1).comp r4).comp r5).comp c).comp k2).comp j1).comp
    j2).of_eq ?_
  simp only [one_kron_coordRelabel, coordRelabel_kron_one, coordRelabel_kron, Matrix.mul_assoc,
    coordRelabel_mul_coordRelabel, coordRelabel_mul_coordRelabel_assoc]
  rw [coordRelabel_mul, mul_coordRelabel]
  ext y x
  obtain ⟨⟨t, t₂⟩, rfl⟩ := (strAppendEquiv (q := q) (S₀ ++ [b]) (b' :: S₁)).symm.surjective y
  obtain ⟨⟨s₀, v⟩, rfl⟩ := (lastLetterEquiv (q := q) S₀ b).surjective t
  obtain ⟨⟨t', a₁, a₂⟩, x₂⟩ := x
  obtain ⟨⟨s₀', vb⟩, rfl⟩ := (lastLetterEquiv (q := q) S₀ b).surjective t'
  simp only [Matrix.submatrix_apply, Corner.thetaContract, Matrix.of_apply, Equiv.apply_symm_apply,
    Equiv.symm_apply_apply, Equiv.trans_apply, Equiv.symm_trans_apply, Equiv.prodCongr_apply, Equiv.prodCongr_symm,
    Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, Equiv.refl_apply, Equiv.refl_symm, Prod.map, id]
  simp [Prod.map, lastLetterEquiv, apply_ite star, Matrix.one_apply, Matrix.kroneckerMap_apply,
    coordinateCopy, Matrix.conjTranspose_apply, strType_cons_ext_iff]
  by_cases h0 : s₀ = s₀' <;> by_cases h1 : v = vb <;> by_cases h2 : t₂.1 = x₂.1 <;> by_cases h3 : t₂.2 = x₂.2 <;>
    by_cases h4 : a₁ = v <;> by_cases h5 : a₂ = t₂.1 <;> simp_all <;> (try intro) <;> simp_all [eq_comm]

/-! ### The lists of both kinds at `K′` -/

section Kinds

variable {N : ℕ} (sort : Fin (N + 1) → Bool)

include xfer in
/-- **The identity of the list wire of `K′` is realisable**: the list wire of `K′` is that of the shore. -/
theorem kindList_one_realisableK' :
    ((dualLegCharts M).listChart sort).Realisable ((dualLegCharts M).listChart sort) 1 :=
  kindList_one_realisable M xfer sort

include xfer roots in
/-- **The unit of the list algebra is realisable** as a state of the list wire of `K′`. -/
theorem kindList_unit_realisableK' :
    (emptyWord (R := LP)).Realisable ((dualLegCharts M).listChart sort)
      (Matrix.of fun z (_ : Unit) => (shoreFamily M).frameUnit sort z) :=
  kindList_unit_realisable M xfer roots sort

include xfer roots conj keep in
/-- **The two actions of a place are realisable** on a wire with the list of `K′` adjoined. -/
theorem kindList_place_actions_realisableK' {pc : (shoreFamily M).Tup sort → ℂ} (hpc : IsPlace M sort pc)
    {Y : Type} [Fintype Y] [DecidableEq Y] (Pc : (shoreFamily M).Carrier Y)
    (H : WordChart LP Y) (hH : H.Realisable H 1)
    (pass : ∀ s, Pc.pass s ∈ (LP).currentCodeMapBank (Fin.append (shores (outerCodeWord D period s)) H.side)
      (Fin.append H.side (shores (outerCodeWord D period s))) (Fin.append (currents (outerCodeWord D period s)) H.current)
      (Fin.append H.current (currents (outerCodeWord D period s))) (orderedProductChart (outerCodeChart S.charts s) H.chart)
      (orderedProductChart H.chart (outerCodeChart S.charts s))) :
    (((dualLegCharts M).listChart sort).tensor H).Realisable (((dualLegCharts M).listChart sort).tensor H)
        (adjLeft (shoreFamily M) sort pc) ∧
      (((dualLegCharts M).listChart sort).tensor H).Realisable (((dualLegCharts M).listChart sort).tensor H)
        (adjRight (shoreFamily M) sort Pc pc) :=
  kindList_place_actions_realisable M xfer roots sort conj keep hpc Pc H hH pass

include xfer roots conj keep in
/-- **The projection `l(p_c) r(p_c)` onto a string of legs of `K′` returning to a place is realisable.** -/
theorem kindList_returning_realisableK' (positive : 0 < q) {pc : (shoreFamily M).Tup sort → ℂ}
    (hpc : IsPlace M sort pc) (T : List Bool) :
    (dualLegCharts M).Realisable sort T T (returning (dualLegCharts M) sort pc T) := by
  obtain ⟨hL, hR⟩ := kindList_place_actions_realisable M xfer roots sort conj keep hpc
    ((dualLegCharts M).strCarrier T) ((dualLegCharts M).legString T) (legString_wireK' M C positive T)
    (fun s => strCarrier_pass_mem_sideK' M xfer C positive s T)
  exact hR.comp hL

include xfer roots conj keep in
/-- **The concatenation of two strings of legs of `K′` with lists adjoined is realisable.** -/
theorem kindList_strConcat_realisableK' (positive : 0 < q) (T T' : List Bool) :
    (((((dualLegCharts M).listChart sort).tensor ((dualLegCharts M).legString T)).tensor
        (((dualLegCharts M).listChart sort).tensor ((dualLegCharts M).legString T')))).Realisable
      (((dualLegCharts M).listChart sort).tensor ((dualLegCharts M).legString (T ++ T')))
      (strConcat (dualLegCharts M) sort T T') := by
  have h1 := kindList_concat_realisable M xfer roots conj keep sort ((dualLegCharts M).strCarrier T)
    ((dualLegCharts M).legString T) ((dualLegCharts M).legString T') (legString_wireK' M C positive T)
    (legString_wireK' M C positive T') (fun s => strCarrier_pass_mem_sideK' M xfer C positive s T)
  have h2 := (kindList_one_realisable M xfer sort).tensor (legString_join_realisableK' M positive T T')
  refine (h1.comp h2).of_eq ?_
  rw [strConcat_eq_concatGen]

include xfer roots conj keep in
/-- **A realisable map on the second string, inside the concatenation at `K′`**: `ε (1 ⊗ f) ε^*`. -/
theorem kindList_concat_one_realisableK' (positive : 0 < q) (T T' : List Bool)
    (f : Matrix ((shoreFamily M).Tup sort × strType q T') ((shoreFamily M).Tup sort × strType q T') ℂ)
    (hf : (dualLegCharts M).Realisable sort T' T' f) :
    (dualLegCharts M).Realisable sort (T ++ T') (T ++ T')
      (strConcat (dualLegCharts M) sort T T' *
        ((1 : Matrix ((shoreFamily M).Tup sort × strType q T) ((shoreFamily M).Tup sort × strType q T) ℂ) ⊗ₖ f) *
        (strConcat (dualLegCharts M) sort T T')ᴴ) := by
  have hε := kindList_strConcat_realisableK' M xfer roots conj keep sort positive T T'
  have hεa := hε.adjoint C conj keep
  have hm := (Realisable.tensor_one (kindList_one_realisable M xfer sort)
    (legString_wireK' M C positive T)).tensor hf
  exact ((hεa.comp hm).comp hε).of_eq (by simp only [Matrix.mul_assoc])

include xfer roots conj keep in
/-- **A realisable map on the first string, inside the concatenation at `K′`**: `ε (f ⊗ 1) ε^*`. -/
theorem kindList_concat_realisable_oneK' (positive : 0 < q) (T T' : List Bool)
    (f : Matrix ((shoreFamily M).Tup sort × strType q T) ((shoreFamily M).Tup sort × strType q T) ℂ)
    (hf : (dualLegCharts M).Realisable sort T T f) :
    (dualLegCharts M).Realisable sort (T ++ T') (T ++ T')
      (strConcat (dualLegCharts M) sort T T' *
        (f ⊗ₖ (1 : Matrix ((shoreFamily M).Tup sort × strType q T') ((shoreFamily M).Tup sort × strType q T') ℂ)) *
        (strConcat (dualLegCharts M) sort T T')ᴴ) := by
  have hε := kindList_strConcat_realisableK' M xfer roots conj keep sort positive T T'
  have hεa := hε.adjoint C conj keep
  have hm := hf.tensor (Realisable.tensor_one (kindList_one_realisable M xfer sort)
    (legString_wireK' M C positive T'))
  exact ((hεa.comp hm).comp hε).of_eq (by simp only [Matrix.mul_assoc])

end Kinds

/-! ### The gluing maps at `K′` -/

include xfer roots conj keep in
/-- **The projection onto a string of legs of `K′` returning to the place `p = γ_𝔯(e_{csup})` is realisable**, for
every string of legs (the empty one included). -/
theorem returning_realisableK' (Cy : FramedCyclicPresentation D period) (positive : 0 < q) (N : ℕ)
    (r : Fin (N + 1)) (T : List Bool) :
    (((dualLegCharts M).listChart (listR (N + 1))).tensor ((dualLegCharts M).legString T)).Realisable
      (((dualLegCharts M).listChart (listR (N + 1))).tensor ((dualLegCharts M).legString T))
      (returning (dualLegCharts M) (listR (N + 1))
        (placeOne (shoreFamily M) (listR (N + 1)) r S.charts.right.referenceClass) T) := by
  have hl := list_leftMul_mem M xfer roots N _ (list_point_mem M xfer roots N r)
  have hL := (LP).currentCodeMapBank_parallel hl (legString_wireK' M Cy positive T)
  have hR := list_adjRight_mem M xfer conj keep N _ (list_right_mem M xfer roots N r)
    ((dualLegCharts M).strCarrier T) ((dualLegCharts M).legString T).iso
    (legString_wireK' M Cy positive T) (strCarrier_pass_memK' M xfer Cy positive T)
  have h := (LP).currentCodeMapBank_series
    (by convert orderedProductChart_isometry _ _ (list_iso M N) ((dualLegCharts M).legString T).iso) hR hL
  rw [dualLegCharts_listChart, ← cableListChart_eq M (listR (N + 1))]
  exact h

include xfer in
/-- **The passage of the right outer code through `S ⊗ A ⊗ A` is a member**, for a string `S` of `K′`. -/
theorem strTransferCarrier_pass_memK' (positive : 0 < q) (T : List Bool) :
    (((dualLegCharts M).strCarrier T).tensor (M.AL.tensor M.AL)).pass true ∈
      (LP).currentCodeMapBank
        (Fin.append (shores (outerCodeWord D period true))
          (((dualLegCharts M).legString T).tensor ((legAWord D period).tensor (legAWord D period))).side)
        (Fin.append (((dualLegCharts M).legString T).tensor ((legAWord D period).tensor (legAWord D period))).side
          (shores (outerCodeWord D period true)))
        (Fin.append (currents (outerCodeWord D period true))
          (((dualLegCharts M).legString T).tensor ((legAWord D period).tensor (legAWord D period))).current)
        (Fin.append (((dualLegCharts M).legString T).tensor ((legAWord D period).tensor (legAWord D period))).current
          (currents (outerCodeWord D period true)))
        (orderedProductChart (outerCodeChart S.charts true)
          (((dualLegCharts M).legString T).tensor ((legAWord D period).tensor (legAWord D period))).chart)
        (orderedProductChart
          (((dualLegCharts M).legString T).tensor ((legAWord D period).tensor (legAWord D period))).chart
          (outerCodeChart S.charts true)) := by
  rw [CodeFamily.Carrier.tensor_pass]
  have pAA := (LP).currentCodeMapBank_successiveCarrierPassage
    (outerCodeChart_iso S.charts true) (leg_iso D period 0) (leg_iso D period 0) (legAL_pass_mem M xfer)
    (legAL_pass_mem M xfer) (leg_wire C positive 0) (leg_wire C positive 0)
  have wAA := (legAWord_wire (D := D) C positive).tensor_one (legAWord_wire (D := D) C positive)
  exact (LP).currentCodeMapBank_successiveCarrierPassage
    (outerCodeChart_iso S.charts true) ((dualLegCharts M).legString T).iso
    ((legAWord D period).tensor (legAWord D period)).iso
    (strCarrier_pass_memK' M xfer C positive T) pAA (legString_wireK' M C positive T) wAA

/-- **The gluing map at `K′`** `Θ_{S,S'} : S^p ⊗_𝒩 𝒥 ⊗_𝒩 S'^p → (S S')^p` (7f), for strings of legs of `K′`: it
multiplies the last letter of `S` by the first letter of the transfer wire `𝒥 = (A A)^p` and the first letter of
`S'` by the second, the lists being carried to the left and multiplied; cut by `p` on its source and target. -/
def Corner.gluingK' (k : ℕ) (r : Fin k) (S₀ : List Bool) (b b' : Bool) (S₁ : List Bool) :
    Matrix (Corner.ListTup M k × strType q ((S₀ ++ [b]) ++ (b' :: S₁)))
      (((Corner.ListTup M k × strType q (S₀ ++ [b])) × (Corner.ListTup M k × (Fin q × Fin q))) ×
        (Corner.ListTup M k × strType q (b' :: S₁))) ℂ :=
  let K := dualLegCharts M
  let p := placeOne (outerCodeFamily _ _ M.hL M.hR) (listR k) r S.charts.right.referenceClass
  returning K (listR k) p ((S₀ ++ [b]) ++ (b' :: S₁)) *
    ((1 : Matrix (Corner.ListTup M k) (Corner.ListTup M k) ℂ) ⊗ₖ Corner.thetaContract (q := q) S₀ b b' S₁) *
    Corner.listConcat M k ((K.strCarrier (S₀ ++ [b])).tensor (M.AL.tensor M.AL)) (Y := strType q (b' :: S₁)) *
    (Corner.listConcat M k (K.strCarrier (S₀ ++ [b])) (Y := Fin q × Fin q) ⊗ₖ
      (1 : Matrix (Corner.ListTup M k × strType q (b' :: S₁)) _ ℂ)) *
    ((returning K (listR k) p (S₀ ++ [b]) ⊗ₖ Corner.transferProj M k r) ⊗ₖ returning K (listR k) p (b' :: S₁))

include xfer roots conj keep in
/-- **The gluing map `Θ_{S,S'}` at `K′` is realisable** (7f). -/
theorem gluing_realisableK' (positive : 0 < q) (N : ℕ) (r : Fin (N + 1)) (S₀ : List Bool) (b b' : Bool)
    (S₁ : List Bool) :
    (((((dualLegCharts M).listChart (listR (N + 1))).tensor ((dualLegCharts M).legString (S₀ ++ [b]))).tensor
          (((dualLegCharts M).listChart (listR (N + 1))).tensor
            ((legAWord D period).tensor (legAWord D period)))).tensor
        (((dualLegCharts M).listChart (listR (N + 1))).tensor ((dualLegCharts M).legString (b' :: S₁)))).Realisable
      (((dualLegCharts M).listChart (listR (N + 1))).tensor
        ((dualLegCharts M).legString ((S₀ ++ [b]) ++ (b' :: S₁))))
      (Corner.gluingK' M (N + 1) r S₀ b b' S₁) := by
  have wL := listChart_wire (M := M) xfer positive (listR (N + 1))
  have wS := legString_wireK' M C positive (S₀ ++ [b])
  have wS' := legString_wireK' M C positive (b' :: S₁)
  have wA := legAWord_wire (D := D) C positive
  have wAA := wA.tensor_one wA
  have g1 := ((returning_realisableK' M xfer roots conj keep C positive N r (S₀ ++ [b])).tensor
    (transferProj_realisable M xfer roots conj keep positive N r)).tensor
    (returning_realisableK' M xfer roots conj keep C positive N r (b' :: S₁))
  have g2 := (listConcat_realisable M xfer roots conj keep positive N ((dualLegCharts M).strCarrier (S₀ ++ [b]))
    ((dualLegCharts M).legString (S₀ ++ [b])) ((legAWord D period).tensor (legAWord D period)) wS wAA
    (strCarrier_pass_memK' M xfer C positive (S₀ ++ [b]))).tensor (wL.tensor_one wS')
  have g3 := listConcat_realisable M xfer roots conj keep positive N
    (((dualLegCharts M).strCarrier (S₀ ++ [b])).tensor (M.AL.tensor M.AL))
    (((dualLegCharts M).legString (S₀ ++ [b])).tensor ((legAWord D period).tensor (legAWord D period)))
    ((dualLegCharts M).legString (b' :: S₁)) (wS.tensor_one wAA) wS'
    (strTransferCarrier_pass_memK' M xfer positive (S₀ ++ [b]))
  have g4 := wL.tensor (thetaContract_realisableK' M positive S₀ b b' S₁)
  have g5 := returning_realisableK' M xfer roots conj keep C positive N r ((S₀ ++ [b]) ++ (b' :: S₁))
  exact g1.comp (g2.comp (g3.comp (g4.comp g5)))

end SymPlGH.Paper.Section15Steps
