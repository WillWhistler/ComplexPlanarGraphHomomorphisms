module

public import SymPlGH.Paper.Section15BundlesLabelsActString

/-!
# Lemma 15.68: the action of the bundles between strings of legs is realisable

The map `υ̂ (ψ_W (ρ_W^* ⊗ 1) ⊗ 1) ε^*` of `pairActString`, before its scale, is realisable from `𝒪 ⊗ T_J Vᵛ V` to
`𝒪 ⊗ Vᵛ V` (Lemmas 15.46, 15.61, 15.68):

* the padding `ψ_W (ρ_W^* ⊗ 1)` is realisable (Lemma 15.46);
* the action reads only the last leg at the place (`pairActLegs_cut`), and the cut `l(p_c)` is the projection onto the
  point `p_c` of the list wire, a realisable state: the list of the last leg is cut off, and the pairs act on the legs
  beside it alone (`hatPairCut`);
* there a coordinate `w₁ ⊗ w₂` of `𝖢 𝖢` acts by its four fine classes, each read on the legs by `ȷ` and capped.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces WordChart
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

/-- The point of the empty string. -/
def strNil (q : ℕ) : strType q [] := ()

theorem sum_strType_nil' {q : ℕ} (f : strType q [] → ℂ) : ∑ x, f x = f (strNil q) := by
  show ∑ x : Unit, f x = f ()
  exact Finset.sum_singleton f ()

theorem sum_strType_pair {q : ℕ} (S T : List Bool) (f : strType q S × strType q T → ℂ) :
    ∑ p, f p = ∑ a : strType q S, ∑ t : strType q T, f (a, t) :=
  Fintype.sum_prod_type f

theorem strType_pair_eq {q : ℕ} {b : Bool} {T : List Bool} (a a' : Fin q) (t t' : strType q T) :
    (@Eq (strType q (b :: T)) (a, t) (a', t')) = (a = a' ∧ t = t') :=
  propext ⟨fun h => Prod.mk.inj h, fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ rfl⟩

theorem sum_strType_single_fst {q : ℕ} (b : Bool) (f : Fin q → ℂ) : ∑ x : strType q [b], f x.1 = ∑ j, f j := by
  rw [sum_strType_cons]
  exact Finset.sum_congr rfl fun j _ => sum_strType_nil' (fun _ => f j)

theorem strType_unit_eq {q : ℕ} (t t' : strType q []) : (t = t') = True :=
  eq_true (Subsingleton.elim (α := Unit) t t')

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  {pc : (shoreFamily M).Tup bundleSort → ℂ}

local notation "G" => CodeFamily.Tup (shoreFamily M) bundleSort
local notation "LP" => FramedCyclicPresentation.localPalette D period
local notation "K" => shoreKindCharts M
local notation "LC" => KindCharts.listChart (shoreKindCharts M) bundleSort
local notation "Ls" => KindCharts.legString (shoreKindCharts M)

/-! ### A fine class acting on a leg -/

/-- **A fine class acts on the dual leg from the right**: `e_c ⊗ e_φ ↦ Σ_k (P_φ)_{c k} e_k` (or `Q_ψ`). -/
def dualLegAct (b : Bool) : Matrix (strType q [false]) (strType q [false] × fineWire d b) ℂ :=
  Matrix.of fun o i => classDiag M d b i.2 i.1.1 o.1

/-- **A fine class acts on the leg from the left**: `e_φ ⊗ e_m ↦ Σ_k (P_φ)_{k m} e_k`. -/
def legAct (b : Bool) : Matrix (strType q [true]) (fineWire d b × strType q [true]) ℂ :=
  Matrix.of fun o i => classDiag M d b i.1 o.1 i.2.1

include xfer roots conj keep positive in
/-- **The action of a fine class on the dual leg is realisable**: `ȷ` beside the dual leg, and the cap of the dual
leg with the first leg of `ȷ`. -/
theorem dualLegAct_realisable (b : Bool) :
    ((Ls [false]).tensor (fineWordAt M d b)).Realisable (Ls [false]) (dualLegAct M d b) := by
  have j := jmathLeg_realisable M xfer conj keep d roots positive b
  rw [fineWord_eq_fineWordAt] at j
  have s1 := (legString_wire (M := M) C positive [false]).tensor j
  have s2 := legString_join_realisable M positive [false] [true, false]
  have s3 := legString_split_realisable M positive [false, true] [false]
  have s4 : ((Ls [false, true]).tensor (Ls [false])).Realisable ((Ls []).tensor (Ls [false]))
      ((legStringCap (q := q) : Matrix (strType q []) (strType q [false, true]) ℂ) ⊗ₖ
        (1 : Matrix (strType q [false]) (strType q [false]) ℂ)) :=
    (legStringCap_realisable (M := M) C positive conj keep false).tensor (legString_wire (M := M) C positive [false])
  have s5 := (legString_wire (M := M) C positive [false]).unitLeft_symm
  refine ((((s1.comp s2).comp s3).comp s4).comp s5).of_eq ?_
  rw [coordRelabel_mul_coordRelabel_assoc, coordRelabel_mul, coordRelabel_mul]
  have he : ∀ a b c : Fin q, (strAppendEquiv (q := q) [false] [true, false])
      ((strAppendEquiv (q := q) [false, true] [false]).symm ((a, b, strNil q), c, strNil q)) =
        ((a, strNil q), b, c, strNil q) :=
    fun _ _ _ => rfl
  have h4 : ∀ (c' : Fin q) (u' : strType q []), (Equiv.punitProd (strType q [false])).symm (c', u') = ((), (c', u')) := fun _ _ => rfl
  ext ⟨c, u⟩ ⟨⟨c₁, u₁⟩, φ⟩
  simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, jmathLeg,
    legStringCap, dualLegAct, Matrix.of_apply, sum_strType_pair, sum_strType_cons, sum_strType_nil', id,
    Equiv.trans_apply, he, h4, strType_pair_eq, strType_unit_eq, and_true, true_and]
  show ∑ x : Fin q, ∑ x_1 : Fin q, ∑ x_2 : Fin q,
      ((if x = x_1 then (1 : ℂ) else 0) * if c = x_2 then 1 else 0) *
        (@ite ℂ (@Eq (strType q [false]) (x, strNil q) (c₁, u₁)) (strType.decEq q [false] _ _) 1 0 *
          classDiag M d b φ x_1 x_2) = _
  simp only [strType_pair_eq, strType_unit_eq, and_true, ite_mul, mul_ite, one_mul, zero_mul, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const_zero, Finset.sum_ite_irrel]

include xfer roots conj keep positive in
/-- **The action of a fine class on the leg is realisable**: `ȷ` beside the leg, and the cap of the second leg of
`ȷ` with the leg. -/
theorem legAct_realisable (b : Bool) :
    ((fineWordAt M d b).tensor (Ls [true])).Realisable (Ls [true]) (legAct M d b) := by
  have j := jmathLeg_realisable M xfer conj keep d roots positive b
  rw [fineWord_eq_fineWordAt] at j
  have s1 := j.tensor (legString_wire (M := M) C positive [true])
  have s2 := legString_join_realisable M positive [true, false] [true]
  have s3 := legString_split_realisable M positive [true] [false, true]
  have s4 : ((Ls [true]).tensor (Ls [false, true])).Realisable ((Ls [true]).tensor (Ls []))
      ((1 : Matrix (strType q [true]) (strType q [true]) ℂ) ⊗ₖ
        (legStringCap (q := q) : Matrix (strType q []) (strType q [false, true]) ℂ)) :=
    (legString_wire (M := M) C positive [true]).tensor (legStringCap_realisable (M := M) C positive conj keep false)
  have s5 := (legString_wire (M := M) C positive [true]).unitRight_symm
  refine ((((s1.comp s2).comp s3).comp s4).comp s5).of_eq ?_
  rw [coordRelabel_mul_coordRelabel_assoc, coordRelabel_mul, coordRelabel_mul]
  have he : ∀ a b c : Fin q, (strAppendEquiv (q := q) [true, false] [true])
      ((strAppendEquiv (q := q) [true] [false, true]).symm ((a, strNil q), b, c, strNil q)) =
        ((a, b, strNil q), c, strNil q) :=
    fun _ _ _ => rfl
  have h4 : ∀ (m' : strType q [true]), (Equiv.prodPUnit (strType q [true])).symm m' = (m', ()) := fun _ => rfl
  ext ⟨m, u⟩ ⟨φ, ⟨m₂, u₂⟩⟩
  simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, jmathLeg,
    legStringCap, legAct, Matrix.of_apply, sum_strType_pair, sum_strType_cons, sum_strType_nil', id,
    Equiv.trans_apply, he, h4, strType_pair_eq, strType_unit_eq, and_true, true_and]
  show ∑ x : Fin q, ∑ x_1 : Fin q, ∑ x_2 : Fin q,
      ((if m = x then (1 : ℂ) else 0) * if x_1 = x_2 then 1 else 0) *
        (classDiag M d b φ x x_1 *
          @ite ℂ (@Eq (strType q [true]) (x_2, strNil q) (m₂, u₂)) (strType.decEq q [true] _ _) 1 0) = _
  simp only [strType_pair_eq, strType_unit_eq, and_true, ite_mul, mul_ite, one_mul, zero_mul, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const_zero, Finset.sum_ite_irrel]

/-! ### A loop acting on a leg -/

/-- **A loop `e_x ⊗ e_y` of `𝖢` acts on the dual leg from the right**, beside a passive wire `Y`. -/
def loopDualAct (b : Bool) (Yt : Type) [Fintype Yt] [DecidableEq Yt] :
    Matrix (strType q [false] × Yt) (strType q [false] × (fineWire d b × (fineWire d (!b) × Yt))) ℂ :=
  Matrix.of fun o i => (if i.2.2.2 = o.2 then 1 else 0) *
    (classDiag M d b i.2.1 * classDiag M d (!b) i.2.2.1) i.1.1 o.1.1

include xfer roots conj keep positive in
/-- **A loop acting on the dual leg is realisable**: its two fine classes act in turn. -/
theorem loopDualAct_realisable (b : Bool) {Yt : Type} [Fintype Yt] [DecidableEq Yt] {Yc : WordChart LP Yt}
    (hY : Yc.Realisable Yc 1) :
    ((Ls [false]).tensor ((fineWordAt M d b).tensor ((fineWordAt M d (!b)).tensor Yc))).Realisable
      ((Ls [false]).tensor Yc) (loopDualAct M d b Yt) := by
  have h0 := legString_wire (M := M) C positive [false]
  have f1 := fineWordAt_wire M xfer (d := d) b
  have f2 := fineWordAt_wire M xfer (d := d) (!b)
  have a1 := Realisable.assocL h0 f1 (f2.tensor_one hY)
  have t1 := (dualLegAct_realisable M xfer roots conj keep positive d b).tensor (f2.tensor_one hY)
  have a2 := Realisable.assocL h0 f2 hY
  have t2 := (dualLegAct_realisable M xfer roots conj keep positive d (!b)).tensor hY
  refine (((a1.comp t1).comp a2).comp t2).of_eq ?_
  ext o i
  simp only [Matrix.mul_apply, coordRelabel_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, dualLegAct,
    loopDualAct, Matrix.of_apply, Fintype.sum_prod_type, Equiv.prodAssoc_apply, Prod.ext_iff, ite_and,
    ite_mul, mul_ite, one_mul, zero_mul, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Finset.sum_const_zero, Finset.sum_ite_irrel]
  rw [sum_strType_single_fst false (fun j => classDiag M d (!b) i.2.2.1 j o.1.1 * classDiag M d b i.2.1 i.1.1 j)]
  by_cases h : i.2.2.2 = o.2
  · rw [if_pos h.symm, if_pos h]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  · rw [if_neg (Ne.symm h), if_neg h]

/-- **A loop `e_x ⊗ e_y` of `𝖢` acts on the leg from the left.** -/
def loopLegAct (b : Bool) :
    Matrix (strType q [true]) ((fineWire d b × (fineWire d (!b) × Unit)) × strType q [true]) ℂ :=
  Matrix.of fun o i => (classDiag M d b i.1.1 * classDiag M d (!b) i.1.2.1) o.1 i.2.1

include xfer roots conj keep positive in
/-- **A loop acting on the leg is realisable**: its two fine classes act in turn. -/
theorem loopLegAct_realisable (b : Bool) :
    (((fineWordAt M d b).tensor ((fineWordAt M d (!b)).tensor (emptyWord (R := LP)))).tensor (Ls [true])).Realisable
      (Ls [true]) (loopLegAct M d b) := by
  have h1 := legString_wire (M := M) C positive [true]
  have f1 := fineWordAt_wire M xfer (d := d) b
  have f2 := fineWordAt_wire M xfer (d := d) (!b)
  have e : (emptyWord (R := LP)).Realisable (emptyWord (R := LP)) (1 : Matrix Unit Unit ℂ) :=
    legString_wire (M := M) C positive []
  have a1 := Realisable.assocR f1 (f2.tensor_one e) h1
  have a2 := f1.tensor (Realisable.assocR f2 e h1)
  have u := f1.tensor (f2.tensor h1.unitLeft_symm)
  have t4 := f1.tensor (legAct_realisable M xfer roots conj keep positive d (!b))
  have t3 := legAct_realisable M xfer roots conj keep positive d b
  refine ((((a1.comp a2).comp u).comp t4).comp t3).of_eq ?_
  ext o i
  simp only [Matrix.mul_apply, coordRelabel_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, legAct,
    loopLegAct, Matrix.of_apply, Fintype.sum_prod_type, Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply,
    Equiv.punitProd_symm_apply, Prod.ext_iff, ite_and,
    ite_mul, mul_ite, one_mul, zero_mul, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Finset.sum_const_zero, Finset.sum_ite_irrel, Fintype.univ_punit, Finset.sum_singleton,
    sum_strType_nil', Finset.sum_mul, Finset.mul_sum]
  exact sum_strType_single_fst true (fun j => classDiag M d b i.1.1 o.1 j * classDiag M d (!b) i.1.2.1 j i.2.1)

/-! ### The pairs acting on the legs -/

theorem fineCornerOf_eq (b : Bool) (x : fineWire d b) : fineCornerOf d b x = classDiag M d b x := by
  cases b
  · exact (classDiag_false_eq M d x).symm
  · exact (classDiag_true_eq M d x).symm

theorem loopHat_pairSplit_fst (b : Bool) (w : stringWire d (pairWord b)) :
    loopHat d b (pairSplit d b w).1 = classDiag M d b w.1 * classDiag M d (!b) w.2.1 := by
  rw [← fineCornerOf_eq M d, ← fineCornerOf_eq M d]
  rfl

theorem loopHat_pairSplit_snd (b : Bool) (w : stringWire d (pairWord b)) :
    loopHat d b (pairSplit d b w).2 = classDiag M d b w.2.2.1 * classDiag M d (!b) w.2.2.2.1 := by
  rw [← fineCornerOf_eq M d, ← fineCornerOf_eq M d]
  rfl

/-- **A coordinate `w₁ ⊗ w₂` of `𝖢 𝖢` acts on `Vᵛ V`**: `ŵ₁` on `Vᵛ` from the right, `ŵ₂` on `V` from the left. -/
def hatCore (b : Bool) :
    Matrix (strType q [false] × strType q [true]) ((strType q [false] × stringWire d (pairWord b)) × strType q [true]) ℂ :=
  Matrix.of fun o i => loopHat d b (pairSplit d b i.1.2).1 i.1.1.1 o.1.1 * loopHat d b (pairSplit d b i.1.2).2 o.2.1 i.2.1

theorem stringWC_pairWord (b : Bool) :
    stringWC M (d := d) (pairWord b) = (fineWordAt M d b).tensor ((fineWordAt M d (!b)).tensor
      ((fineWordAt M d b).tensor ((fineWordAt M d (!b)).tensor (emptyWord (R := LP))))) := by
  show stringWC M (d := d) ((b, false) :: (!b, false) :: (b, false) :: (!b, false) :: []) = _
  rw [stringWC_cons, stringWC_cons, stringWC_cons, stringWC_cons, stringWC_nil]

include xfer roots conj keep positive in
/-- **The action of the pairs on `Vᵛ V` is realisable**, from `Vᵛ ⊗ 𝖢 𝖢 ⊗ V`: the first loop on the dual leg, the
second on the leg. -/
theorem hatCore_realisable (b : Bool) :
    (((Ls [false]).tensor (stringWC M (d := d) (pairWord b))).tensor (Ls [true])).Realisable
      ((Ls [false]).tensor (Ls [true])) (hatCore M d b) := by
  have h0 := legString_wire (M := M) C positive [false]
  have h1 := legString_wire (M := M) C positive [true]
  have f1 := fineWordAt_wire M xfer (d := d) b
  have f2 := fineWordAt_wire M xfer (d := d) (!b)
  have e : (emptyWord (R := LP)).Realisable (emptyWord (R := LP)) (1 : Matrix Unit Unit ℂ) :=
    legString_wire (M := M) C positive []
  have hY := f1.tensor_one (f2.tensor_one e)
  rw [stringWC_pairWord]
  have a1 := Realisable.assocR h0 (f1.tensor_one (f2.tensor_one hY)) h1
  have a2 := h0.tensor (Realisable.assocR f1 (f2.tensor_one hY) h1)
  have a3 := h0.tensor (f1.tensor (Realisable.assocR f2 hY h1))
  have t1 := loopDualAct_realisable M xfer roots conj keep positive d b (hY.tensor_one h1)
  have t2 := h0.tensor (loopLegAct_realisable M xfer roots conj keep positive d b)
  have c1 := a1.comp a2
  have c2 := c1.comp a3
  have c3 := c2.comp t1
  have c4 := c3.comp t2
  refine c4.of_eq ?_
  rw [one_kron_coordRelabel, one_kron_coordRelabel, one_kron_coordRelabel, coordRelabel_mul_coordRelabel,
    coordRelabel_mul_coordRelabel, mul_coordRelabel]
  ext o i
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, loopDualAct, loopLegAct, hatCore,
    Matrix.of_apply, id, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Equiv.symm_trans_apply, Equiv.prodCongr_symm, Equiv.prodCongr_apply, Equiv.refl_symm, Equiv.refl_apply,
    Equiv.symm_symm, Equiv.prodAssoc_apply, Prod.map_fst, Prod.map_snd, loopHat_pairSplit_fst M d,
    loopHat_pairSplit_snd M d]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  ring

/-- **The pairs act on `(𝒪 ⊗ Vᵛ) ⊗ V`**, the list kept beside `Vᵛ`: the action `hatPair` with the list of the last leg
cut off. -/
def hatLegsCut (b : Bool) :
    Matrix ((G × strType q [false]) × strType q [true])
      (((G × strType q [false]) × stringWire d (pairWord b)) × strType q [true]) ℂ :=
  Matrix.of fun o i => (if o.1.1 = i.1.1.1 then 1 else 0) * hatCore M d b (o.1.2, o.2) ((i.1.1.2, i.1.2), i.2)

include xfer roots conj keep positive in
/-- **The pairs acting beside the list are realisable.** -/
theorem hatLegsCut_realisable (b : Bool) :
    ((((LC).tensor (Ls [false])).tensor (stringWC M (d := d) (pairWord b))).tensor (Ls [true])).Realisable
      (((LC).tensor (Ls [false])).tensor (Ls [true])) (hatLegsCut M d b) := by
  have hLC := listChart_wire (M := M) xfer positive bundleSort
  have h0 := legString_wire (M := M) C positive [false]
  have h1 := legString_wire (M := M) C positive [true]
  have hW := stringWC_wire M xfer d (pairWord b)
  have a1 := (Realisable.assocR hLC h0 hW).tensor h1
  have a2 := Realisable.assocR hLC (h0.tensor_one hW) h1
  have t := hLC.tensor (hatCore_realisable M xfer roots conj keep positive d b)
  have a3 := Realisable.assocL hLC h0 h1
  have c1 := a1.comp a2
  have c2 := c1.comp t
  have c3 := c2.comp a3
  refine c3.of_eq ?_
  rw [coordRelabel_kron_one, coordRelabel_mul_coordRelabel, mul_coordRelabel, coordRelabel_mul]
  ext o i
  simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, hatLegsCut, Matrix.of_apply, id,
    Equiv.symm_trans_apply, Equiv.prodCongr_symm, Equiv.prodCongr_apply, Equiv.refl_symm, Equiv.refl_apply,
    Equiv.symm_symm, Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, Prod.map_fst, Prod.map_snd]

/-! ### The point of the place on the list wire -/

include xfer roots in
/-- **The place `p_c` is a realisable state of the list wire.** -/
theorem placeState_realisable (hpc : IsPlace M bundleSort pc) :
    (emptyWord (R := LP)).Realisable (LC) (Matrix.of fun z (_ : Unit) => pc z) := by
  obtain ⟨lnum, rnum, hl, hr, a, b', ha, hb, rfl⟩ := hpc
  have pa := kindList_slotPoint_realisable M xfer roots bundleSort lnum a (Or.inl ⟨hl, ha⟩)
  have pb := kindList_slotPoint_realisable M xfer roots bundleSort rnum b' (Or.inr ⟨hr, hb⟩)
  have La := kindList_listLeft_realisable M xfer roots bundleSort _ pa
  refine (pb.comp La).of_eq ?_
  have hl0 : lnum = 0 := by
    fin_cases lnum
    · rfl
    · exact absurd hl (by decide)
  have hr1 : rnum = 1 := by
    fin_cases rnum
    · exact absurd hr (by decide)
    · rfl
  subst hl0 hr1
  ext z u
  rw [Matrix.mul_apply, Finset.sum_eq_single z (fun x _ hx => by
    rw [listLeft_bundle_apply M, if_neg hx, zero_mul]) (by simp)]
  rw [listLeft_bundle_apply M, if_pos rfl, Matrix.of_apply, Matrix.of_apply,
    place_apply (F := shoreFamily M) (sort := bundleSort) (by decide : (0 : Fin 2) < 1)]
  rfl

/-- **The insertion of the point of the place**: `V → 𝒪 ⊗ V`, `e_m ↦ p_c ⊗ e_m`. -/
def placeIns : Matrix (G × strType q [true]) (strType q [true]) ℂ :=
  Matrix.of fun o i => pc o.1 * (if o.2 = i then 1 else 0)

include xfer roots positive in
theorem placeIns_realisable (hpc : IsPlace M bundleSort pc) :
    (Ls [true]).Realisable ((LC).tensor (Ls [true])) (placeIns M (pc := pc)) := by
  have h1 := legString_wire (M := M) C positive [true]
  refine (h1.unitLeft.comp ((placeState_realisable M xfer roots hpc).tensor h1)).of_eq ?_
  rw [mul_coordRelabel]
  ext o i
  simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, placeIns, Matrix.of_apply, id,
    Equiv.punitProd_symm_apply]

/-- **The cut of the leg `M` at the place factors through the point of the place**: `l(p_c) = ι ι^*`. -/
theorem legMs_eq_placeIns_mul (hpc : IsPlace M bundleSort pc) :
    legMs (q := q) bundleSort pc = placeIns M (pc := pc) * (placeIns M (pc := pc))ᴴ := by
  obtain ⟨lnum, rnum, hl, hr, a, b', ha, hb, rfl⟩ := hpc
  have hl0 : lnum = 0 := by
    fin_cases lnum
    · rfl
    · exact absurd hl (by decide)
  have hr1 : rnum = 1 := by
    fin_cases rnum
    · exact absurd hr (by decide)
    · rfl
  subst hl0 hr1
  have hlt : (0 : Fin 2) < 1 := by decide
  set c₀ : G := bundleTupOf a b' with hc₀
  have hpcv : ∀ z : G, place (shoreFamily M) bundleSort 0 1 a b' z = if z = c₀ then 1 else 0 := by
    intro z
    rw [place_apply (F := shoreFamily M) (sort := bundleSort) hlt a b' z]
    by_cases h : z = c₀
    · subst h; simp [hc₀, bundleTupOf]
    · have : ¬ (z 0 = a ∧ z 1 = b') := fun ⟨h0, h1⟩ => h (bundleTup_ext z c₀ h0 h1)
      by_cases h0 : z 0 = a
      · simp [h, h0, show ¬ z 1 = b' from fun h1 => this ⟨h0, h1⟩]
      · simp [h, h0]
  ext o o'
  rw [Matrix.mul_apply, Finset.sum_eq_single o.2 (fun x _ hx => by
    simp only [placeIns, Matrix.of_apply, Matrix.conjTranspose_apply, if_neg (Ne.symm hx), mul_zero, zero_mul])
    (by simp)]
  simp only [legMs, adjLeft, Matrix.kroneckerMap_apply, listLeft_bundle_apply M, Matrix.one_apply, placeIns,
    Matrix.of_apply, Matrix.conjTranspose_apply, if_true, mul_one, hpcv]
  by_cases h1 : o.1 = c₀ <;> by_cases h2 : o'.1 = c₀ <;> by_cases h3 : o.2 = o'.2 <;>
    simp [h1, h2, h3, eq_comm]

/-- **The pairs read the list of the last leg only at the place**: `υ̂ (1 ⊗ ι) = (1 ⊗ ι) υ̂_c`. -/
theorem hatPair_placeIns_cut (b : Bool) :
    hatPair M d b * ((1 : Matrix ((G × strType q [false]) × stringWire d (pairWord b))
        ((G × strType q [false]) × stringWire d (pairWord b)) ℂ) ⊗ₖ placeIns M (pc := pc)) =
      ((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ placeIns M (pc := pc)) *
        hatLegsCut M d b := by
  ext o i
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, placeIns,
    hatPair, hatLegsCut, hatCore, Matrix.of_apply, Prod.ext_iff, ite_and, ite_mul, mul_ite, one_mul, zero_mul,
    mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const_zero,
    Finset.sum_ite_irrel]
  split_ifs <;> ring

/-! ### The action between strings of legs -/

include xfer roots conj keep positive in
/-- **The pairs after a padding are realisable** (Lemma 15.68): for a realisable map `Ψ : (𝒪 ⊗ T) ⊗ (𝒪 ⊗ Vᵛ) →
(𝒪 ⊗ Vᵛ) ⊗ 𝖢 𝖢` kept by the cut of `H`, `υ̂ (Ψ ⊗ 1)` is realisable: it reads the last leg only at the place, where the
list of the last leg is the point of the place, and the pairs act on the legs beside the list. -/
theorem pairActLegs_kron_realisable (hpc : IsPlace M bundleSort pc) (b : Bool) {T : List Bool}
    (Ψ : Matrix ((G × strType q [false]) × stringWire d (pairWord b)) ((G × strType q T) × (G × strType q [false])) ℂ)
    (hΨ : (legHs (shoreKindCharts M) bundleSort pc ⊗ₖ
      (1 : Matrix (stringWire d (pairWord b)) (stringWire d (pairWord b)) ℂ)) * Ψ = Ψ)
    (hr : (((LC).tensor (Ls T)).tensor ((LC).tensor (Ls [false]))).Realisable
      (((LC).tensor (Ls [false])).tensor (stringWC M (d := d) (pairWord b))) Ψ) :
    ((((LC).tensor (Ls T)).tensor ((LC).tensor (Ls [false]))).tensor ((LC).tensor (Ls [true]))).Realisable
      ((LC).tensor (Ls [false, true]))
      (pairActLegs M d b * (Ψ ⊗ₖ (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ))) := by
  have hLC := listChart_wire (M := M) xfer positive bundleSort
  have hT := hLC.tensor_one (legString_wire (M := M) C positive T)
  have hH := hLC.tensor_one (legString_wire (M := M) C positive [false])
  have h1 := legString_wire (M := M) C positive [true]
  have hI := placeIns_realisable M xfer roots positive hpc
  have r0 := (hT.tensor_one hH).tensor (hI.adjoint C conj keep)
  have r1 := hr.tensor h1
  have r2 := hatLegsCut_realisable M xfer roots conj keep positive d b
  have r3 := hH.tensor hI
  have r4 := concatsRealisable_kinds M xfer roots conj keep bundleSort positive [false] [true]
  have c1 := r0.comp r1
  have c2 := c1.comp r2
  have c3 := c2.comp r3
  have c4 := c3.comp r4
  refine c4.of_eq ?_
  rw [pairActLegs_cut M d hpc b Ψ hΨ, legMs_eq_placeIns_mul M hpc, oneKron_mul, pairActLegs]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (Ψ ⊗ₖ (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ))
    ((1 : Matrix ((G × strType q T) × (G × strType q [false])) ((G × strType q T) × (G × strType q [false])) ℂ) ⊗ₖ
      placeIns M (pc := pc)), kronOne_comm_oneKron Ψ (placeIns M (pc := pc))]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (hatPair M d b), hatPair_placeIns_cut]
  simp only [Matrix.mul_assoc]

include xfer roots conj keep positive in
/-- **The splitting of `𝒪 ⊗ T Vᵛ V` over `𝒪` is realisable.** -/
theorem splitConcat_realisable (T : List Bool) :
    ((LC).tensor (Ls (T ++ [false, true]))).Realisable
      ((((LC).tensor (Ls T)).tensor ((LC).tensor (Ls [false]))).tensor ((LC).tensor (Ls [true])))
      (splitConcat M T) := by
  have hc := concatsRealisable_kinds M xfer roots conj keep bundleSort positive
  have hLC := listChart_wire (M := M) xfer positive bundleSort
  have hM := hLC.tensor_one (legString_wire (M := M) C positive [true])
  have e1 := (strConcatTo_realisable M conj keep bundleSort hc (T ++ [false]) [true] (T ++ [false, true])
    (by simp)).adjoint C conj keep
  have e2 := ((hc T [false]).adjoint C conj keep).tensor hM
  exact (e1.comp e2).of_eq rfl

include xfer roots conj keep positive in
/-- **The padding `ψ_W (ρ_W^* ⊗ 1)` is realisable** (Lemma 15.46). -/
theorem pairPsiReal_realisable (hpc : IsPlace M bundleSort pc) (b : Bool) :
    (((LC).tensor (Ls (pairRealStr M xfer roots conj keep positive d hpc b))).tensor ((LC).tensor (Ls [false]))).Realisable
      (((LC).tensor (Ls [false])).tensor (stringWC M (d := d) (pairWord b)))
      (pairPsiReal M xfer roots conj keep positive d hpc b) :=
  paddingPsi_realisable M xfer conj keep bundleSort (unitRealisable_kinds M xfer roots bundleSort)
    (concatsRealisable_kinds M xfer roots conj keep bundleSort positive) positive (stringWC_wire M xfer d _)
    (pairStrLift M xfer roots conj keep positive d hpc b) _ _
    ((Corner.bothSides_realisations_realisable_sort M xfer roots conj keep positive d hpc).2.1 _)
    (legHs_realisable M xfer roots conj keep bundleSort positive hpc)
    (legMs_realisable M xfer roots conj keep bundleSort positive hpc) (place_leg_facts M bundleSort hpc).1
    (cutStringThrough_realisable M xfer roots conj keep d bundleSort positive hpc [] _)

/-- The padding `ψ_W (ρ_W^* ⊗ 1)` is kept by the cut of `H`. -/
theorem pairPsiReal_cut (hpc : IsPlace M bundleSort pc) (b : Bool) :
    (legHs (shoreKindCharts M) bundleSort pc ⊗ₖ
      (1 : Matrix (stringWire d (pairWord b)) (stringWire d (pairWord b)) ℂ)) *
        pairPsiReal M xfer roots conj keep positive d hpc b = pairPsiReal M xfer roots conj keep positive d hpc b := by
  obtain ⟨-, hQi, -⟩ := isPlace_legs hpc
  have hQh := ((isPlace_facts hpc).2.1 _ ((shoreKindCharts M).strCarrier [false])).2
  have hψ := (pairStrLift M xfer roots conj keep positive d hpc b).Λ.psi_cut_left hQh hQi
  unfold pairPsiReal
  rw [← Matrix.mul_assoc, hψ]

/-- **The padding of the object read in its string is that of the string, cut to the range of the object**:
`(1 ⊗ ι) ψ_J (ρ_J^* ⊗ 1) = ψ_W (ρ_W^* ⊗ 1) (ν⁻¹ ρ_J ρ_J^* ⊗ 1)`. -/
theorem pairPsiZ_eq (hpc : IsPlace M bundleSort pc) (b : Bool) :
    pairPsiZ M xfer roots conj keep positive d hpc b =
      pairPsiReal M xfer roots conj keep positive d hpc b *
        ((((placeScale pair (pairLoopsBundle M xfer roots conj keep positive d hpc b).X.word : ℝ) : ℂ)⁻¹ •
          (pairReal M xfer roots conj keep positive d hpc b * (pairReal M xfer roots conj keep positive d hpc b)ᴴ)) ⊗ₖ
          (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)) := by
  obtain ⟨il, hil⟩ := isLiftOf_incl_exists xfer conj keep hpc (pairLoopsBundle M xfer roots conj keep positive d hpc b).base
    (pairStrLift M xfer roots conj keep positive d hpc b)
  have hρ : pairReal M xfer roots conj keep positive d hpc b = pairStrReal M xfer roots conj keep positive d hpc b * il :=
    realOf_eq_realOfString_mul hpc _ _ _ il hil
  obtain ⟨hν, hg, -⟩ := pairStrReal_isRealisation M xfer roots conj keep positive d hpc b
  have hν' : ((placeScale pair (pairLoopsBundle M xfer roots conj keep positive d hpc b).X.word : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt hν)
  set ρ := pairStrReal M xfer roots conj keep positive d hpc b with hρdef
  set ν := ((placeScale pair (pairLoopsBundle M xfer roots conj keep positive d hpc b).X.word : ℝ) : ℂ) with hνdef
  have key : ρᴴ * (ν⁻¹ • (ρ * il * (ρ * il)ᴴ)) = il * (ρ * il)ᴴ := by
    rw [Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hg, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul,
      smul_smul, inv_mul_cancel₀ hν', one_smul]
  unfold pairPsiZ pairPsiZ0 pairPsiReal
  rw [hρ, Matrix.mul_assoc (pairStrLift M xfer roots conj keep positive d hpc b).Λ.ψ, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, key, mul_kron_one, ← Matrix.mul_assoc (pairStrLift M xfer roots conj keep positive d hpc b).Λ.ψ,
    hil.2.2, Matrix.mul_assoc]

include xfer roots conj keep positive in
/-- **The padding of the object read in its string is realisable.** -/
theorem pairPsiZ_realisable (hpc : IsPlace M bundleSort pc) (b : Bool) :
    (((LC).tensor (Ls (pairRealStr M xfer roots conj keep positive d hpc b))).tensor ((LC).tensor (Ls [false]))).Realisable
      (((LC).tensor (Ls [false])).tensor (stringWC M (d := d) (pairWord b)))
      (pairPsiZ M xfer roots conj keep positive d hpc b) := by
  have hR := (pairReal_isRealisation M xfer roots conj keep positive d hpc b).2.2.2
  have hH := (listChart_wire (M := M) xfer positive bundleSort).tensor_one (legString_wire (M := M) C positive [false])
  refine ((hR.tensor hH).comp (pairPsiReal_realisable M xfer roots conj keep positive d hpc b)).of_eq ?_
  rw [pairPsiZ_eq]

include xfer roots conj keep positive in
/-- **(R1) The pairs after the padding of the string are realisable.** -/
theorem pairActLegsPsi_realisable (hpc : IsPlace M bundleSort pc) (b : Bool) :
    ((((LC).tensor (Ls (pairRealStr M xfer roots conj keep positive d hpc b))).tensor ((LC).tensor (Ls [false]))).tensor
        ((LC).tensor (Ls [true]))).Realisable ((LC).tensor (Ls [false, true]))
      (pairActLegs M d b * (pairPsiReal M xfer roots conj keep positive d hpc b ⊗ₖ
        (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ))) :=
  pairActLegs_kron_realisable M xfer roots conj keep positive d hpc b _
    (pairPsiReal_cut M xfer roots conj keep positive d hpc b) (pairPsiReal_realisable M xfer roots conj keep positive d hpc b)

include xfer roots conj keep positive in
/-- **The pairs after the padding of the object are realisable.** -/
theorem pairActLegsPsiZ_realisable (hpc : IsPlace M bundleSort pc) (b : Bool) :
    ((((LC).tensor (Ls (pairRealStr M xfer roots conj keep positive d hpc b))).tensor ((LC).tensor (Ls [false]))).tensor
        ((LC).tensor (Ls [true]))).Realisable ((LC).tensor (Ls [false, true]))
      (pairActLegs M d b * (pairPsiZ M xfer roots conj keep positive d hpc b ⊗ₖ
        (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ))) :=
  pairActLegs_kron_realisable M xfer roots conj keep positive d hpc b _
    (pairPsiZ_cut M xfer roots conj keep positive d hpc b) (pairPsiZ_realisable M xfer roots conj keep positive d hpc b)

include xfer roots conj keep positive in
/-- **The action of the bundle between strings of legs, before its scale, is realisable** (Lemma 15.68), with the
padding of the string. -/
theorem pairActString_raw_realisable (hpc : IsPlace M bundleSort pc) (b : Bool) :
    (shoreKindCharts M).Realisable bundleSort (pairRealStr M xfer roots conj keep positive d hpc b ++ [false, true])
      [false, true]
      (pairActLegs M d b * (pairPsiReal M xfer roots conj keep positive d hpc b ⊗ₖ
        (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)) *
        splitConcat M (pairRealStr M xfer roots conj keep positive d hpc b)) :=
  (splitConcat_realisable M xfer roots conj keep positive _).comp
    (pairActLegsPsi_realisable M xfer roots conj keep positive d hpc b)

include xfer roots conj keep positive in
/-- **The action of the bundle between strings of legs, before its scale, is realisable** (Lemma 15.68), with the
padding of the object read in its string. -/
theorem pairActStringZ_realisable (hpc : IsPlace M bundleSort pc) (b : Bool) :
    (shoreKindCharts M).Realisable bundleSort (pairRealStr M xfer roots conj keep positive d hpc b ++ [false, true])
      [false, true]
      (pairActLegs M d b * (pairPsiZ M xfer roots conj keep positive d hpc b ⊗ₖ
        (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)) *
        splitConcat M (pairRealStr M xfer roots conj keep positive d hpc b)) :=
  (splitConcat_realisable M xfer roots conj keep positive _).comp
    (pairActLegsPsiZ_realisable M xfer roots conj keep positive d hpc b)

end SymPlGH.Paper.Section15Steps
