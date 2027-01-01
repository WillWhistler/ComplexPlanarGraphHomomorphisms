module

public import SymPlGH.Paper.Section15StepsShoreChartsGluing
public import SymPlGH.Paper.Section15StepsLiftsPassing
public import SymPlGH.Paper.Section15StepsLiftsPassingRealisable

/-!
# Section 15.11: the list maps of Steps 7a–7e at lists of both kinds

The list maps of (7a)–(7e) are realisable for the list algebra `𝒩 = F.Tup sort` of any sort of numbers, the numbers
of the coarse classes of rows and of columns mixed: the list wire is read on the cable of the outer code words of
the kinds of its numbers.

* `kindList_mul_realisable`: the product of the list algebra;
* `kindList_slotPoint_realisable`, `kindList_place_realisable`: the projection `γ_i(e_x)` at a number of either kind,
  at the distinguished class of its kind, and a place `p_c = γ_𝔩(e_a) γ_𝔯(e_b)`, as states of the list wire;
* `kindList_listLeft_realisable`, `kindList_listRight_realisable`: the left and right multiplications by a
  realisable state;
* `kindList_framePassage_realisable`, `kindList_adjRight_realisable`: the passage of the list wire through a wire
  whose passages of both outer codes are members, and the right action `r(η)` on `𝒩 ⊗ Y`;
* `kindList_returning_realisable`: the projection `l(p_c) r(p_c)` onto a string returning to a place;
* `kindList_concat_realisable`, `kindList_strConcat_realisable`: the concatenation of two strings with lists
  adjoined;
* `kindList_concat_one_realisable`, `kindList_concat_realisable_one`: `ε (1 ⊗ f) ε^*` and `ε (f ⊗ 1) ε^*`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Structure SymPlGH.TwoSorted
  SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces Word
open SymPlGH.Record.Direct (frameCableWord frameCableChart emptyChart frameCableChart_isometry
  frameCableChart_wire currentCodeMapBank_frameMul currentCodeMapBank_frameCable unitColumn)
open WordChart
open scoped Matrix Kronecker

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
  {N : ℕ} (sort : Fin (N + 1) → Bool)

local notation "LP" => FramedCyclicPresentation.localPalette D period

/-! ### The bank at the cable of the outer code words -/

include xfer roots in
/-- **The product of the list algebra is realisable**, from two copies of the list wire to one. -/
theorem kindList_mul_realisable :
    (((shoreKindCharts M).listChart sort).tensor ((shoreKindCharts M).listChart sort)).Realisable ((shoreKindCharts M).listChart sort) ((shoreFamily M).frameMul sort) := by
  rw [← cableListChart_eq M sort]
  exact currentCodeMapBank_frameMul (shoreFamily M) (outerCodeWord D period) (outerCodeChart S.charts)
    (outerCodeChart_iso S.charts) (outerCode_wire xfer S.charts) (outerCode_mul xfer S.charts roots)
    (outerCode_cross xfer S.charts M.hL M.hR) sort

include xfer roots in
/-- **The point of either outer code at the distinguished class of its kind is a member.** -/
theorem outerCode_point_kind (s : Bool) (x : (shoreFamily M).X s)
    (hx : (s = false ∧ HEq x S.charts.left.referenceClass) ∨ (s = true ∧ HEq x S.charts.right.referenceClass)) :
    (Matrix.of fun (d : (shoreFamily M).X s) (_ : Unit) => if d = x then (1 : ℂ) else 0) ∈
      (LP).currentCodeMapBank (shores (.empty : Word (Letter LP))) (shores (outerCodeWord D period s))
        (currents (.empty : Word (Letter LP))) (currents (outerCodeWord D period s)) (emptyChart q)
        (outerCodeChart S.charts s) := by
  rcases hx with ⟨rfl, h⟩ | ⟨rfl, h⟩
  · rw [eq_of_heq h]; exact outerCode_pointLeft xfer S.charts C finite roots
  · rw [eq_of_heq h]; exact outerCode_pointRight xfer S.charts C finite roots

/-- The distinguished class of the kind of a number. -/
def KindRef (s : Bool) (x : (shoreFamily M).X s) : Prop :=
  (s = false ∧ HEq x S.charts.left.referenceClass) ∨ (s = true ∧ HEq x S.charts.right.referenceClass)

include xfer roots in
/-- **The projection `γ_k(e_x)` at a number `k` is realisable as a state of the list wire**, at the distinguished
class `x` of the kind of `k`: the point of its outer code at `k` and the unit at the other numbers. -/
theorem kindList_slotPoint_realisable (k : Fin (N + 1)) (x : (shoreFamily M).X (sort k))
    (hx : KindRef M (sort k) x) :
    (emptyWord (R := LP)).Realisable ((shoreKindCharts M).listChart sort)
      (Matrix.of fun z (_ : Unit) => listGamma (shoreFamily M) sort k x z) := by
  let c : ∀ i : Fin (N + 1), Matrix ((shoreFamily M).X (sort i)) Unit ℂ := fun i =>
    if h : i = k then Matrix.of fun d _ =>
      if cast (congrArg (fun j => (shoreFamily M).X (sort j)) h) d = x then (1 : ℂ) else 0
    else unitColumn _
  have mem : ∀ i, c i ∈ (LP).currentCodeMapBank (shores (.empty : Word (Letter LP)))
      (shores (outerCodeWord D period (sort i))) (currents (.empty : Word (Letter LP)))
      (currents (outerCodeWord D period (sort i))) (emptyChart q) (outerCodeChart S.charts (sort i)) := by
    intro i
    by_cases h : i = k
    · subst h
      simp only [c, dite_true, cast_eq]
      exact outerCode_point_kind M xfer roots _ x hx
    · simp only [c, h, dite_false]
      exact outerCode_unit xfer S.charts roots _
  have hb := bank_frameState _ _ c mem
  rw [← cableListChart_eq M sort]
  have h2 := (LP).currentCodeMapBank_recastCuts hb rfl rfl
    (u' := (emptyWord (R := LP)).side) (p' := (emptyWord (R := LP)).current)
    (v' := (cableListChart M sort).side) (q' := (cableListChart M sort).current)
    (funext fun i => i.elim0) rfl (funext fun i => i.elim0) rfl (Equiv.refl _) (Equiv.refl _)
    (A' := (emptyWord (R := LP)).chart) (B' := (cableListChart M sort).chart) (by ext; rfl) (by ext; rfl)
  refine Set.mem_of_eq_of_mem ?_ h2
  ext z u
  simp only [Matrix.submatrix_apply, Equiv.coe_refl, id, Matrix.of_apply]
  rw [Finset.prod_eq_single k (fun i _ hi => by simp only [c, hi, dite_false]; rfl) (by simp)]
  simp only [c, dite_true, cast_eq, listGamma, SymPlGH.Evaluation.Odd.Codes.slotPoint]
  rfl

include xfer in
/-- **The identity of the list wire is realisable**, at lists of both kinds. -/
theorem kindList_one_realisable : ((shoreKindCharts M).listChart sort).Realisable ((shoreKindCharts M).listChart sort) 1 := by
  rw [← cableListChart_eq M sort]
  exact frameCableChart_wire _ _ fun _ => outerCode_wire xfer S.charts _

include xfer roots in
/-- **The left multiplication by a realisable state of the list wire is realisable.** -/
theorem kindList_listLeft_realisable (η : (shoreFamily M).Tup sort → ℂ)
    (hη : (emptyWord (R := LP)).Realisable ((shoreKindCharts M).listChart sort) (Matrix.of fun z (_ : Unit) => η z)) :
    ((shoreKindCharts M).listChart sort).Realisable ((shoreKindCharts M).listChart sort) (listLeft (shoreFamily M) sort η) := by
  have w := kindList_one_realisable M xfer sort
  refine ((w.unitLeft.comp (hη.tensor w)).comp (kindList_mul_realisable M xfer roots sort)).of_eq ?_
  ext z z'
  simp only [Matrix.mul_apply, coordRelabel_apply, Matrix.kroneckerMap_apply, Matrix.of_apply, Matrix.one_apply,
    Fintype.sum_prod_type, Equiv.punitProd_apply, leftMulM, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Fintype.univ_punit, Finset.sum_singleton,
    Finset.sum_const_zero]

include xfer roots conj keep in
/-- **The right multiplication by a realisable state of the list wire is realisable.** -/
theorem kindList_listRight_realisable (η : (shoreFamily M).Tup sort → ℂ)
    (hη : (emptyWord (R := LP)).Realisable ((shoreKindCharts M).listChart sort) (Matrix.of fun z (_ : Unit) => η z)) :
    ((shoreKindCharts M).listChart sort).Realisable ((shoreKindCharts M).listChart sort) (listRight (shoreFamily M) sort η) := by
  have w := kindList_one_realisable M xfer sort
  refine (((w.unitRight_symm.adjoint C conj keep).comp (w.tensor hη)).comp (kindList_mul_realisable M xfer roots sort)).of_eq ?_
  ext z z'
  simp only [Matrix.mul_apply, coordRelabel_apply, Matrix.kroneckerMap_apply, Matrix.of_apply, Matrix.one_apply,
    Fintype.sum_prod_type, Equiv.prodPUnit_apply, Equiv.prodPUnit_symm_apply, Matrix.conjTranspose_apply,
    apply_ite star, star_one, star_zero, rightMulM, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Fintype.univ_punit, Finset.sum_singleton,
    Finset.sum_const_zero]
  rw [Fintype.sum_eq_single z' (fun x hx => by apply Finset.sum_eq_zero; intro i _; exact ite_eq_right hx)]
  refine Finset.sum_congr rfl ?_; intro i _; exact ite_eq_left rfl

include xfer in
/-- **The passage of the list wire through a wire is realisable** when the passages of both outer codes through it
are members: the cable of the passages over the numbers of the list. -/
theorem kindList_framePassage_realisable {Y : Type} [Fintype Y] [DecidableEq Y] (Pc : (shoreFamily M).Carrier Y)
    (H : WordChart LP Y) (hH : H.Realisable H 1)
    (pass : ∀ s, Pc.pass s ∈ (LP).currentCodeMapBank (Fin.append (shores (outerCodeWord D period s)) H.side)
      (Fin.append H.side (shores (outerCodeWord D period s))) (Fin.append (currents (outerCodeWord D period s)) H.current)
      (Fin.append H.current (currents (outerCodeWord D period s))) (orderedProductChart (outerCodeChart S.charts s) H.chart)
      (orderedProductChart H.chart (outerCodeChart S.charts s))) :
    (((shoreKindCharts M).listChart sort).tensor H).Realisable (H.tensor ((shoreKindCharts M).listChart sort)) ((shoreFamily M).framePassage Pc sort) := by
  rw [← cableListChart_eq M sort]
  exact currentCodeMapBank_frameCable H.iso hH (fun i : Fin (N + 1) => outerCodeWord D period (sort i))
    (fun i => outerCodeChart S.charts (sort i)) (fun _ => outerCodeChart_iso S.charts _)
    (fun _ => outerCode_wire xfer S.charts _) (fun i => Pc.pass (sort i)) (fun i => pass (sort i))

include xfer conj keep in
/-- **The right action `r(η)` on `𝒩 ⊗ Y` is realisable** when the right multiplication by `η` is and the passages
of both outer codes through `Y` are members: the passage of the list wire through `Y`, the right multiplication
beside `Y`, and the inverse passage. -/
theorem kindList_adjRight_realisable (η : (shoreFamily M).Tup sort → ℂ)
    (hη : ((shoreKindCharts M).listChart sort).Realisable ((shoreKindCharts M).listChart sort) (listRight (shoreFamily M) sort η))
    {Y : Type} [Fintype Y] [DecidableEq Y] (Pc : (shoreFamily M).Carrier Y)
    (H : WordChart LP Y) (hH : H.Realisable H 1)
    (pass : ∀ s, Pc.pass s ∈ (LP).currentCodeMapBank (Fin.append (shores (outerCodeWord D period s)) H.side)
      (Fin.append H.side (shores (outerCodeWord D period s))) (Fin.append (currents (outerCodeWord D period s)) H.current)
      (Fin.append H.current (currents (outerCodeWord D period s))) (orderedProductChart (outerCodeChart S.charts s) H.chart)
      (orderedProductChart H.chart (outerCodeChart S.charts s))) :
    (((shoreKindCharts M).listChart sort).tensor H).Realisable (((shoreKindCharts M).listChart sort).tensor H) (adjRight (shoreFamily M) sort Pc η) := by
  have fp := kindList_framePassage_realisable M xfer sort Pc H hH pass
  refine ((fp.comp (hH.tensor hη)).comp (fp.adjoint C conj keep)).of_eq ?_
  rw [adjRight_eq_conj, Matrix.mul_assoc]

include xfer roots in
/-- **A place `p_c = γ_𝔩(e_a) γ_𝔯(e_b)` at the distinguished classes is realisable on both sides of `𝒩 ⊗ Y`**:
`l(p_c)` and `r(p_c)`, for a wire `Y` whose passages of both outer codes are members. -/
theorem kindList_place_actions_realisable (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
    {pc : (shoreFamily M).Tup sort → ℂ} (hpc : IsPlace M sort pc)
    {Y : Type} [Fintype Y] [DecidableEq Y] (Pc : (shoreFamily M).Carrier Y)
    (H : WordChart LP Y) (hH : H.Realisable H 1)
    (pass : ∀ s, Pc.pass s ∈ (LP).currentCodeMapBank (Fin.append (shores (outerCodeWord D period s)) H.side)
      (Fin.append H.side (shores (outerCodeWord D period s))) (Fin.append (currents (outerCodeWord D period s)) H.current)
      (Fin.append H.current (currents (outerCodeWord D period s))) (orderedProductChart (outerCodeChart S.charts s) H.chart)
      (orderedProductChart H.chart (outerCodeChart S.charts s))) :
    (((shoreKindCharts M).listChart sort).tensor H).Realisable (((shoreKindCharts M).listChart sort).tensor H) (adjLeft (shoreFamily M) sort pc) ∧
      (((shoreKindCharts M).listChart sort).tensor H).Realisable (((shoreKindCharts M).listChart sort).tensor H) (adjRight (shoreFamily M) sort Pc pc) := by
  obtain ⟨lnum, rnum, hl, hr, a, b, ha, hb, rfl⟩ := hpc
  have pa := kindList_slotPoint_realisable M xfer roots sort lnum a (Or.inl ⟨hl, ha⟩)
  have pb := kindList_slotPoint_realisable M xfer roots sort rnum b (Or.inr ⟨hr, hb⟩)
  have La := (kindList_listLeft_realisable M xfer roots sort _ pa).tensor hH
  have Lb := (kindList_listLeft_realisable M xfer roots sort _ pb).tensor hH
  have Ra := kindList_adjRight_realisable M xfer conj keep sort (listGamma (shoreFamily M) sort lnum a)
    (kindList_listRight_realisable M xfer roots conj keep sort _ pa) Pc H hH pass
  have Rb := kindList_adjRight_realisable M xfer conj keep sort (listGamma (shoreFamily M) sort rnum b)
    (kindList_listRight_realisable M xfer roots conj keep sort _ pb) Pc H hH pass
  refine ⟨(Lb.comp La).of_eq ?_, (Ra.comp Rb).of_eq ?_⟩
  · rw [place, adjLeft_mul, adjLeft, adjLeft, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  · rw [place, adjRight_mul]

include xfer roots conj keep in
/-- **The projection `l(p_c) r(p_c)` onto a string returning to a place is realisable**, for every string of legs. -/
theorem kindList_returning_realisable (positive : 0 < q) {pc : (shoreFamily M).Tup sort → ℂ}
    (hpc : IsPlace M sort pc) (T : List Bool) :
    (shoreKindCharts M).Realisable sort T T (returning (shoreKindCharts M) sort pc T) := by
  obtain ⟨hL, hR⟩ := kindList_place_actions_realisable M xfer roots sort conj keep hpc
    ((shoreKindCharts M).strCarrier T) ((shoreKindCharts M).legString T) (legString_wire (M := M) C positive T)
    (fun s => strCarrier_pass_mem_side M xfer C positive s T)
  exact hR.comp hL

include xfer roots conj keep in
/-- **The concatenation `(𝒩 ⊗ X) ⊗ (𝒩 ⊗ Y) → 𝒩 ⊗ (X ⊗ Y)` is realisable** over a carrier `Pc` of `X` whose passages
of both outer codes are members: the list of the second factor passes `X` to the left and the lists multiply. -/
theorem kindList_concat_realisable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] (Pc : (shoreFamily M).Carrier X) (H : WordChart LP X) (E : WordChart LP Y)
    (hH : H.Realisable H 1) (hE : E.Realisable E 1)
    (pass : ∀ s, Pc.pass s ∈ (LP).currentCodeMapBank (Fin.append (shores (outerCodeWord D period s)) H.side)
      (Fin.append H.side (shores (outerCodeWord D period s))) (Fin.append (currents (outerCodeWord D period s)) H.current)
      (Fin.append H.current (currents (outerCodeWord D period s))) (orderedProductChart (outerCodeChart S.charts s) H.chart)
      (orderedProductChart H.chart (outerCodeChart S.charts s))) :
    ((((shoreKindCharts M).listChart sort).tensor H).tensor (((shoreKindCharts M).listChart sort).tensor E)).Realisable (((shoreKindCharts M).listChart sort).tensor (H.tensor E)) (concatGen sort Pc (Y := Y)) := by
  have hP := kindList_framePassage_realisable M xfer sort Pc H hH pass
  have hPa := hP.adjoint C conj keep
  have hm := kindList_mul_realisable M xfer roots sort
  have wL := kindList_one_realisable M xfer sort
  have wHE := hH.tensor_one hE
  have s1 := Realisable.assocR wL hH (wL.tensor_one hE)
  have s2 := wL.tensor (Realisable.assocL hH wL hE)
  have s3 := wL.tensor (hPa.tensor hE)
  have s4 := wL.tensor (Realisable.assocR wL hH hE)
  have s5 := Realisable.assocL wL wL wHE
  have s6 := hm.tensor wHE
  refine (((((s1.comp s2).comp s3).comp s4).comp s5).comp s6).of_eq ?_
  ext ⟨z₁, z₂, z₃⟩ ⟨⟨w₁, w₂⟩, w₃, w₄⟩
  simp only [concatGen, Matrix.of_apply, Matrix.mul_apply, coordRelabel_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.prodAssoc_apply,
    Equiv.prodAssoc_symm_apply, Equiv.refl_apply, Prod.map_apply, Equiv.apply_symm_apply, Equiv.symm_apply_apply,
    ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Finset.sum_const_zero, Prod.mk.injEq]
  simp only [ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_ite, ite_mul, mul_one,
    mul_zero, Finset.sum_const_zero, Finset.sum_ite_irrel]

include xfer roots conj keep in
/-- **The concatenation of two strings with lists adjoined is realisable**, at lists of both kinds. -/
theorem kindList_strConcat_realisable (positive : 0 < q) (T T' : List Bool) :
    (((((shoreKindCharts M).listChart sort).tensor ((shoreKindCharts M).legString T)).tensor (((shoreKindCharts M).listChart sort).tensor ((shoreKindCharts M).legString T')))).Realisable
      (((shoreKindCharts M).listChart sort).tensor ((shoreKindCharts M).legString (T ++ T'))) (strConcat (shoreKindCharts M) sort T T') := by
  have h1 := kindList_concat_realisable M xfer roots conj keep sort ((shoreKindCharts M).strCarrier T)
    ((shoreKindCharts M).legString T) ((shoreKindCharts M).legString T') (legString_wire (M := M) C positive T)
    (legString_wire (M := M) C positive T') (fun s => strCarrier_pass_mem_side M xfer C positive s T)
  have h2 := (kindList_one_realisable M xfer sort).tensor (legString_join_realisable M positive T T')
  refine (h1.comp h2).of_eq ?_
  rw [strConcat_eq_concatGen]

include xfer roots conj keep in
/-- **A realisable map on the second string, inside the concatenation**: `ε (1 ⊗ f) ε^*` is realisable. -/
theorem kindList_concat_one_realisable (positive : 0 < q) (T T' : List Bool)
    (f : Matrix ((shoreFamily M).Tup sort × strType q T') ((shoreFamily M).Tup sort × strType q T') ℂ)
    (hf : (shoreKindCharts M).Realisable sort T' T' f) :
    (shoreKindCharts M).Realisable sort (T ++ T') (T ++ T')
      (strConcat (shoreKindCharts M) sort T T' *
        ((1 : Matrix ((shoreFamily M).Tup sort × strType q T) ((shoreFamily M).Tup sort × strType q T) ℂ) ⊗ₖ f) *
        (strConcat (shoreKindCharts M) sort T T')ᴴ) := by
  have hε := kindList_strConcat_realisable M xfer roots conj keep sort positive T T'
  have hεa := hε.adjoint C conj keep
  have hm := (Realisable.tensor_one (kindList_one_realisable M xfer sort)
    (legString_wire (M := M) C positive T)).tensor hf
  exact ((hεa.comp hm).comp hε).of_eq (by simp only [Matrix.mul_assoc])

include xfer roots conj keep in
/-- **A realisable map on the first string, inside the concatenation**: `ε (f ⊗ 1) ε^*` is realisable. -/
theorem kindList_concat_realisable_one (positive : 0 < q) (T T' : List Bool)
    (f : Matrix ((shoreFamily M).Tup sort × strType q T) ((shoreFamily M).Tup sort × strType q T) ℂ)
    (hf : (shoreKindCharts M).Realisable sort T T f) :
    (shoreKindCharts M).Realisable sort (T ++ T') (T ++ T')
      (strConcat (shoreKindCharts M) sort T T' *
        (f ⊗ₖ (1 : Matrix ((shoreFamily M).Tup sort × strType q T') ((shoreFamily M).Tup sort × strType q T') ℂ)) *
        (strConcat (shoreKindCharts M) sort T T')ᴴ) := by
  have hε := kindList_strConcat_realisable M xfer roots conj keep sort positive T T'
  have hεa := hε.adjoint C conj keep
  have hm := hf.tensor (Realisable.tensor_one (kindList_one_realisable M xfer sort)
    (legString_wire (M := M) C positive T'))
  exact ((hεa.comp hm).comp hε).of_eq (by simp only [Matrix.mul_assoc])

include xfer roots in
/-- **The unit of the list algebra is realisable** as a state of the list wire, at lists of both kinds: the unit of
the outer code of its kind at every number. -/
theorem kindList_unit_realisable :
    (emptyWord (R := LP)).Realisable ((shoreKindCharts M).listChart sort)
      (Matrix.of fun z (_ : Unit) => (shoreFamily M).frameUnit sort z) := by
  let c : ∀ i : Fin (N + 1), Matrix ((shoreFamily M).X (sort i)) Unit ℂ := fun _ => unitColumn _
  have mem : ∀ i, c i ∈ (LP).currentCodeMapBank (shores (.empty : Word (Letter LP)))
      (shores (outerCodeWord D period (sort i))) (currents (.empty : Word (Letter LP)))
      (currents (outerCodeWord D period (sort i))) (emptyChart q) (outerCodeChart S.charts (sort i)) :=
    fun i => outerCode_unit xfer S.charts roots _
  have hb := bank_frameState _ _ c mem
  rw [← cableListChart_eq M sort]
  have h2 := (LP).currentCodeMapBank_recastCuts hb rfl rfl
    (u' := (emptyWord (R := LP)).side) (p' := (emptyWord (R := LP)).current)
    (v' := (cableListChart M sort).side) (q' := (cableListChart M sort).current)
    (funext fun i => i.elim0) rfl (funext fun i => i.elim0) rfl (Equiv.refl _) (Equiv.refl _)
    (A' := (emptyWord (R := LP)).chart) (B' := (cableListChart M sort).chart) (by ext; rfl) (by ext; rfl)
  refine Set.mem_of_eq_of_mem ?_ h2
  ext z u
  simp only [Matrix.submatrix_apply, Equiv.coe_refl, id, Matrix.of_apply, c]
  first
    | rfl
    | (simp [CodeFamily.frameUnit]; done)
    | (simp [CodeFamily.frameUnit, unitColumn]; done)

end SymPlGH.Paper.Section15Steps
