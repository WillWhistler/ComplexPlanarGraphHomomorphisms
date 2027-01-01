module

public import SymPlGH.Paper.Section15StepsLiftsHostSandwich
public import SymPlGH.Paper.Section15StepsListBanks

/-!
# Section 15.11, group D8: the host sandwich and the string sandwiches are realisable (Lemma 15.46)

The sandwiches `S = (Ω^* ⊗ 1)(1_H ⊗ D ⊗ 1_M)(1 ⊗ Ω)` of (60b) are planar composites of the vector `Ω` of
`H ⊗ M`, its adjoint, the passage `D` and regroupings of strings of wires, so they are realisable when `Ω` and
`D` are.

* `Realisable.unitRight`: a wire is the wire beside the empty wire, `A → A ∅`.
* `sandwichMap`, `sandwichMap_realisable`: the sandwich of a passage `D : X ⊗ M H → M H ⊗ X` by a vector `Ω`
  of `H ⊗ M`, on `H ⊗ X ⊗ M`.
* `stringSandwichMap`, `stringSandwichMap_realisable`: the sandwich of a passage `D : X ⊗ M U H → M U H ⊗ X`,
  a map `H ⊗ X ⊗ M ⊗ U → U ⊗ H ⊗ X ⊗ M`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxSize 512

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Generic

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  (Cy : FramedCyclicPresentation D period) (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  {Hh Xo Mm U : Type} [Fintype Hh] [DecidableEq Hh] [Fintype Xo] [DecidableEq Xo] [Fintype Mm] [DecidableEq Mm]
  [Fintype U] [DecidableEq U]

local notation "LP" => FramedCyclicPresentation.localPalette D period

namespace WordChart

include Cy conj keep in
/-- **A wire is the wire beside the empty wire**: `A → A ∅`. -/
theorem Realisable.unitRight {X : Type} [Fintype X] [DecidableEq X] {A : WordChart LP X}
    (hA : A.Realisable A 1) :
    A.Realisable (A.tensor (emptyWord (R := LP))) (coordRelabel (Equiv.prodPUnit X)) := by
  refine (hA.unitRight_symm.adjoint Cy conj keep).of_eq ?_
  ext ⟨x, u⟩ x'
  simp only [Matrix.conjTranspose_apply, coordRelabel_apply, apply_ite star, star_one, star_zero,
    Equiv.prodPUnit_apply, Equiv.prodPUnit_symm_apply]
  by_cases h : x = x' <;> simp [h, eq_comm]

/-- The identity of two wires side by side. -/
theorem Realisable.one_tensor_one {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {A : WordChart LP X} {B : WordChart LP Y} (hA : A.Realisable A 1) (hB : B.Realisable B 1) :
    (A.tensor B).Realisable (A.tensor B) 1 :=
  (hA.tensor hB).of_eq Matrix.one_kronecker_one

end WordChart

open WordChart

/-- **The sandwich of a passage `D : X ⊗ M H → M H ⊗ X` by a vector `Ω` of `H ⊗ M`**, on `H ⊗ X ⊗ M`:
`(Ω^* ⊗ 1)(1_H ⊗ D ⊗ 1_M)(1 ⊗ Ω)`. -/
def sandwichMap (Om : Hh × Mm → ℂ) (Dm : Matrix ((Mm × Hh) × Xo) (Xo × (Mm × Hh)) ℂ) :
    Matrix (Hh × (Xo × Mm)) (Hh × (Xo × Mm)) ℂ :=
  Matrix.of fun o i => ∑ h' : Hh, ∑ m'' : Mm,
    star (Om (i.1, m'')) * Om (h', o.2.2) * Dm ((m'', o.1), o.2.1) (i.2.1, (i.2.2, h'))

include Cy conj keep in
/-- **The sandwich is realisable** when the vector `Ω` and the passage `D` are. -/
theorem sandwichMap_realisable {Hc : WordChart LP Hh} {Xc : WordChart LP Xo} {Mc : WordChart LP Mm}
    (hH : Hc.Realisable Hc 1) (hX : Xc.Realisable Xc 1) (hM : Mc.Realisable Mc 1)
    (Om : Hh × Mm → ℂ) (Dm : Matrix ((Mm × Hh) × Xo) (Xo × (Mm × Hh)) ℂ)
    (hΩ : (emptyWord (R := LP)).Realisable (Hc.tensor Mc) (Matrix.of fun a (_ : Unit) => Om a))
    (hD : (Xc.tensor (Mc.tensor Hc)).Realisable ((Mc.tensor Hc).tensor Xc) Dm) :
    (Hc.tensor (Xc.tensor Mc)).Realisable (Hc.tensor (Xc.tensor Mc)) (sandwichMap Om Dm) := by
  have hXM : (Xc.tensor Mc).Realisable (Xc.tensor Mc) (1 : Matrix (Xo × Mm) (Xo × Mm) ℂ) := Realisable.one_tensor_one hX hM
  have hA : (Hc.tensor (Xc.tensor Mc)).Realisable (Hc.tensor (Xc.tensor Mc)) (1 : Matrix (Hh × (Xo × Mm)) (Hh × (Xo × Mm)) ℂ) := Realisable.one_tensor_one hH hXM
  have hHM : (Hc.tensor Mc).Realisable (Hc.tensor Mc) (1 : Matrix (Hh × Mm) (Hh × Mm) ℂ) := Realisable.one_tensor_one hH hM
  have hMH : (Mc.tensor Hc).Realisable (Mc.tensor Hc) (1 : Matrix (Mm × Hh) (Mm × Hh) ℂ) := Realisable.one_tensor_one hM hH
  have s1 := hA.unitRight Cy conj keep
  have s2 := hA.tensor hΩ
  have s3a := Realisable.assocR hH hXM hHM
  have s3b := hH.tensor (Realisable.assocR hX hM hHM)
  have s3c := hH.tensor (hX.tensor (Realisable.assocL hM hH hM))
  have s3d := hH.tensor (Realisable.assocL hX hMH hM)
  have s4 := hH.tensor (hD.tensor hM)
  have s5a := hH.tensor (Realisable.assocR hMH hX hM)
  have s5b := hH.tensor (Realisable.assocR hM hH hXM)
  have s5c := Realisable.assocL hH hM hA
  have s6 := (hΩ.adjoint Cy conj keep).tensor hA
  have s7 := hA.unitLeft_symm
  refine ((((((((((((s1.comp s2).comp s3a).comp s3b).comp s3c).comp s3d).comp s4).comp s5a).comp s5b).comp
    s5c).comp s6).comp s7)).of_eq ?_
  ext ⟨h, ξ, m⟩ ⟨h₀, ξ₀, m₀⟩
  simp only [sandwichMap, Matrix.of_apply, Matrix.mul_apply, coordRelabel_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, Equiv.prodAssoc_apply,
    Equiv.prodAssoc_symm_apply, Equiv.prodPUnit_apply, Equiv.punitProd_symm_apply, Equiv.punitProd_apply,
    Equiv.prodPUnit_symm_apply, Prod.mk.injEq, ite_and, mul_ite, ite_mul, one_mul, mul_one, zero_mul, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const_zero, Finset.sum_ite_irrel,
    Fintype.univ_punit, Finset.sum_singleton]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **The sandwich of a passage `D : X ⊗ M U H → M U H ⊗ X` by a vector `Ω` of `H ⊗ M`**, a map
`H ⊗ X ⊗ M ⊗ U → U ⊗ H ⊗ X ⊗ M`: `(Ω^* ⊗ 1)(1_H ⊗ D ⊗ 1_M)(1 ⊗ Ω)`. -/
def stringSandwichMap (Om : Hh × Mm → ℂ) (Dm : Matrix (((Mm × U) × Hh) × Xo) (Xo × ((Mm × U) × Hh)) ℂ) :
    Matrix (U × (Hh × (Xo × Mm))) ((Hh × (Xo × Mm)) × U) ℂ :=
  Matrix.of fun o i => ∑ h' : Hh, ∑ m'' : Mm,
    star (Om (i.1.1, m'')) * Om (h', o.2.2.2) * Dm (((m'', o.1), o.2.1), o.2.2.1) (i.1.2.1, ((i.1.2.2, i.2), h'))

include Cy conj keep in
/-- **The string sandwich is realisable** when the vector `Ω` and the passage `D` are. -/
theorem stringSandwichMap_realisable {Hc : WordChart LP Hh} {Xc : WordChart LP Xo} {Mc : WordChart LP Mm}
    {Uc : WordChart LP U}
    (hH : Hc.Realisable Hc 1) (hX : Xc.Realisable Xc 1) (hM : Mc.Realisable Mc 1) (hU : Uc.Realisable Uc 1)
    (Om : Hh × Mm → ℂ) (Dm : Matrix (((Mm × U) × Hh) × Xo) (Xo × ((Mm × U) × Hh)) ℂ)
    (hΩ : (emptyWord (R := LP)).Realisable (Hc.tensor Mc) (Matrix.of fun a (_ : Unit) => Om a))
    (hD : (Xc.tensor ((Mc.tensor Uc).tensor Hc)).Realisable (((Mc.tensor Uc).tensor Hc).tensor Xc) Dm) :
    ((Hc.tensor (Xc.tensor Mc)).tensor Uc).Realisable (Uc.tensor (Hc.tensor (Xc.tensor Mc)))
      (stringSandwichMap Om Dm) := by
  have hXM : (Xc.tensor Mc).Realisable (Xc.tensor Mc) (1 : Matrix (Xo × Mm) (Xo × Mm) ℂ) :=
    Realisable.one_tensor_one hX hM
  have hA : (Hc.tensor (Xc.tensor Mc)).Realisable (Hc.tensor (Xc.tensor Mc))
      (1 : Matrix (Hh × (Xo × Mm)) (Hh × (Xo × Mm)) ℂ) := Realisable.one_tensor_one hH hXM
  have hI : ((Hc.tensor (Xc.tensor Mc)).tensor Uc).Realisable ((Hc.tensor (Xc.tensor Mc)).tensor Uc)
      (1 : Matrix ((Hh × (Xo × Mm)) × U) ((Hh × (Xo × Mm)) × U) ℂ) := Realisable.one_tensor_one hA hU
  have hHM : (Hc.tensor Mc).Realisable (Hc.tensor Mc) (1 : Matrix (Hh × Mm) (Hh × Mm) ℂ) :=
    Realisable.one_tensor_one hH hM
  have hUHM : (Uc.tensor (Hc.tensor Mc)).Realisable (Uc.tensor (Hc.tensor Mc))
      (1 : Matrix (U × (Hh × Mm)) (U × (Hh × Mm)) ℂ) := Realisable.one_tensor_one hU hHM
  have hMU : (Mc.tensor Uc).Realisable (Mc.tensor Uc) (1 : Matrix (Mm × U) (Mm × U) ℂ) :=
    Realisable.one_tensor_one hM hU
  have hMUH : ((Mc.tensor Uc).tensor Hc).Realisable ((Mc.tensor Uc).tensor Hc)
      (1 : Matrix ((Mm × U) × Hh) ((Mm × U) × Hh) ℂ) := Realisable.one_tensor_one hMU hH
  have hUA : (Uc.tensor (Hc.tensor (Xc.tensor Mc))).Realisable (Uc.tensor (Hc.tensor (Xc.tensor Mc)))
      (1 : Matrix (U × (Hh × (Xo × Mm))) (U × (Hh × (Xo × Mm))) ℂ) := Realisable.one_tensor_one hU hA
  have s1 := hI.unitRight Cy conj keep
  have s2 := hI.tensor hΩ
  have s3a := Realisable.assocR hA hU hHM
  have s3b := Realisable.assocR hH hXM hUHM
  have s3c := hH.tensor (Realisable.assocR hX hM hUHM)
  have s3d := hH.tensor (hX.tensor (Realisable.assocL hM hU hHM))
  have s3e := hH.tensor (hX.tensor (Realisable.assocL hMU hH hM))
  have s3f := hH.tensor (Realisable.assocL hX hMUH hM)
  have s4 := hH.tensor (hD.tensor hM)
  have s5a := hH.tensor (Realisable.assocR hMUH hX hM)
  have s5b := hH.tensor (Realisable.assocR hMU hH hXM)
  have s5c := hH.tensor (Realisable.assocR hM hU hA)
  have s5d := Realisable.assocL hH hM hUA
  have s6 := (hΩ.adjoint Cy conj keep).tensor hUA
  have s7 := hUA.unitLeft_symm
  refine (((((((((((((((s1.comp s2).comp s3a).comp s3b).comp s3c).comp s3d).comp s3e).comp s3f).comp s4).comp
    s5a).comp s5b).comp s5c).comp s5d).comp s6).comp s7)).of_eq ?_
  ext ⟨u, h, ξ, m⟩ ⟨⟨h₀, ξ₀, m₀⟩, u₀⟩
  simp only [stringSandwichMap, Matrix.of_apply, Matrix.mul_apply, coordRelabel_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, Equiv.prodAssoc_apply,
    Equiv.prodAssoc_symm_apply, Equiv.prodPUnit_apply, Equiv.punitProd_symm_apply, Equiv.punitProd_apply,
    Equiv.prodPUnit_symm_apply, Prod.mk.injEq, ite_and, mul_ite, ite_mul, one_mul, mul_one, zero_mul, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const_zero, Finset.sum_ite_irrel,
    Fintype.univ_punit, Finset.sum_singleton]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end Generic

section Charged

open WordChart SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces Word
open SymPlGH.Record.Direct (emptyChart)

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
  (N : ℕ)

local notation "LP" => FramedCyclicPresentation.localPalette D period
local notation "G" => CodeFamily.Tup (shoreFamily M) (listR (N + 1))
local notation "K" => shoreKindCharts M
local notation "LC" => KindCharts.listChart (shoreKindCharts M) (listR (N + 1))

include xfer roots in
/-- **The unit of the list algebra is realisable as a state of the list wire**, from the empty wire. -/
theorem listUnit_realisable :
    (emptyWord (R := LP)).Realisable LC
      (Matrix.of fun z (_ : Unit) => (shoreFamily M).frameUnit (listR (N + 1)) z) := by
  have mem : ∀ i : Fin (N + 1), SymPlGH.Record.Direct.unitColumn (Fin (Fintype.card (Fin q) / pair.rightSupport.card)) ∈
      (LP).currentCodeMapBank (shores (.empty : Word (Letter LP)))
      (shores (outerCodeWord D period (listR (N + 1) i))) (currents (.empty : Word (Letter LP)))
      (currents (outerCodeWord D period (listR (N + 1) i))) (emptyChart q)
      (outerCodeChart S.charts (listR (N + 1) i)) := fun i => outerCode_unit xfer S.charts roots true
  have h0 := bank_frameState _ _ (fun _ => SymPlGH.Record.Direct.unitColumn (Fin (Fintype.card (Fin q) / pair.rightSupport.card))) mem
  have h : (Matrix.of fun z (_ : Unit) => (shoreFamily M).frameUnit (listR (N + 1)) z) ∈
      (LP).currentCodeMapBank (shores (.empty : Word (Letter LP))) (shores (listWord D period N))
        (currents (.empty : Word (Letter LP))) (currents (listWord D period N)) (emptyChart q) (listChart M N) := by
    refine Set.mem_of_eq_of_mem ?_ h0
    ext z u
    simp [SymPlGH.Record.Direct.unitColumn, CodeFamily.frameUnit, Matrix.of_apply]
    rfl
  rw [← cableListChart_eq M (listR (N + 1))]
  have h2 := (LP).currentCodeMapBank_recastCuts h rfl rfl
    (u' := (emptyWord (R := LP)).side) (p' := (emptyWord (R := LP)).current)
    (v' := (cableListChart M (listR (N + 1))).side) (q' := (cableListChart M (listR (N + 1))).current)
    (funext fun i => i.elim0) rfl (funext fun i => i.elim0) rfl (Equiv.refl _) (Equiv.refl _)
    (A' := (emptyWord (R := LP)).chart)
    (B' := (cableListChart M (listR (N + 1))).chart) (by ext; rfl) (by ext; rfl)
  exact h2

end Charged

section Sorts

open WordChart SymPlGH.Evaluation.Odd.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  {N : ℕ} (sort : Fin (N + 1) → Bool)

local notation "LP" => FramedCyclicPresentation.localPalette D period
local notation "G" => CodeFamily.Tup (shoreFamily M) sort
local notation "K" => shoreKindCharts M
local notation "LC" => KindCharts.listChart (shoreKindCharts M) sort
local notation "Ls" => KindCharts.legString (shoreKindCharts M)

variable {M sort} in
/-- **The concatenations of strings with lists adjoined are realisable**, at the charts of the shores. -/
def ConcatsRealisable : Prop :=
  ∀ T T' : List Bool, ((((K).listChart sort).tensor ((K).legString T)).tensor
    (((K).listChart sort).tensor ((K).legString T'))).Realisable
      (((K).listChart sort).tensor ((K).legString (T ++ T'))) (strConcat (K) sort T T')

variable {M sort} in
/-- **The unit of the list algebra is realisable** as a state of the list wire. -/
def UnitRealisable : Prop :=
  (emptyWord (R := LP)).Realisable ((K).listChart sort)
    (Matrix.of fun z (_ : Unit) => (shoreFamily M).frameUnit sort z)

include xfer conj keep in
/-- At the lists of the coarse classes of columns alone, the concatenations are realisable. -/
theorem concatsRealisable_listR (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n) (positive : 0 < q) :
    ConcatsRealisable (M := M) (sort := listR (N + 1)) :=
  fun T T' => strConcat_realisable M xfer roots conj keep N positive T T'

include xfer in
/-- At the lists of the coarse classes of columns alone, the unit is realisable. -/
theorem unitRealisable_listR (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n) :
    UnitRealisable (M := M) (sort := listR (N + 1)) :=
  listUnit_realisable M xfer roots N


/-- A vector as a column. -/
theorem vecCol_mulVec {A B : Type} [Fintype A] [Fintype B] (X : Matrix A B ℂ) (v : B → ℂ) :
    (Matrix.of fun a (_ : Unit) => (X *ᵥ v) a) = X * Matrix.of fun b (_ : Unit) => v b := by
  ext a u
  simp [Matrix.mulVec, dotProduct, Matrix.mul_apply]

/-- The adjoint of a cap onto `𝒩 ⊗ ∅`, after the unit read on `𝒩 ⊗ ∅`. -/
theorem capAdj_unit {Gt Z : Type} [Fintype Gt] [DecidableEq Gt] [Fintype Z] (c : Matrix Z Gt ℂ)
    (v : Matrix Gt Unit ℂ) :
    c.submatrix id (Equiv.prodPUnit Gt) * (coordRelabel (Equiv.prodPUnit Gt) * v) = c * v := by
  rw [coordRelabel_mul, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]

include xfer conj keep in
/-- **The vector `Ω = ev^*(𝟙)` of `H ⊗ M` is realisable**, when the cuts `r(p_c)` of `H` and `l(p_c)` of `M` are:
`Ω = (r(p_c) ⊗ l(p_c))^* ε_{Vᵛ,V}^* cup(𝟙)`. -/
theorem capVec_realisable (hunit : UnitRealisable (M := M) (sort := sort))
    (hconc : ConcatsRealisable (M := M) (sort := sort)) (positive : 0 < q) (pc : G → ℂ)
    (hHs : (K).Realisable sort [false] [false] (legHs (K) sort pc))
    (hMs : (K).Realisable sort [true] [true] (legMs (q := q) sort pc)) :
    (emptyWord (R := LP)).Realisable (((LC).tensor (Ls [false])).tensor ((LC).tensor (Ls [true])))
      (Matrix.of fun a (_ : Unit) => capVec M sort pc a) := by
  have hper : 0 < period := Nat.pos_of_ne_zero (NeZero.ne period)
  have hLC := listChart_wire (M := M) xfer positive sort
  have u := hunit
  have ur := hLC.unitRight C conj keep
  have capA := ((capRealisable (M := M) sort hl hr xfer positive hper conj keep).1).adjoint C conj keep
  have εA := (hconc [false] [true]).adjoint C conj keep
  have cut := (hHs.tensor hMs).adjoint C conj keep
  refine ((((u.comp ur).comp capA).comp εA).comp cut).of_eq ?_
  rw [show (Matrix.of fun a (_ : Unit) => capVec M sort pc a) =
      (legCap (K) sort pc)ᴴ * Matrix.of fun b (_ : Unit) => (shoreFamily M).frameUnit sort b from
    vecCol_mulVec _ _]
  simp only [legCap, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  congr 2
  unfold cap
  rw [Matrix.conjTranspose_submatrix, Matrix.conjTranspose_conjTranspose]
  exact capAdj_unit _ _

include xfer conj keep in
/-- **The passage of an object through the host, read on `M ⊗ H`, is realisable** when the passage `c_{X,E}`
through the host is: `D_host = (C^* ⊗ 1) c_{X,E} (1 ⊗ C)`. -/
theorem liftHostPass_realisable (hconc : ConcatsRealisable (M := M) (sort := sort)) (positive : 0 < q) {pc : G → ℂ} {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {Xc : WordChart LP Xo} (hX : Xc.Realisable Xc 1)
    {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ}
    (h0 : (Xc.tensor ((LC).tensor (Ls (padded [])))).Realisable (((LC).tensor (Ls (padded []))).tensor Xc) (cX [])) :
    (Xc.tensor (((LC).tensor (Ls [true])).tensor ((LC).tensor (Ls [false])))).Realisable
      ((((LC).tensor (Ls [true])).tensor ((LC).tensor (Ls [false]))).tensor Xc)
      (liftHostPass (M := M) (sort := sort) cX) := by
  have hC := hconc [true] [false]
  have s1 := hX.tensor hC
  have s3 := (hC.adjoint C conj keep).tensor hX
  exact ((s1.comp h0).comp s3).of_eq (by unfold liftHostPass; simp only [Matrix.mul_assoc]; try rfl)

include xfer conj keep in
/-- **The concatenation `V T Vᵛ` of the padding is realisable.** -/
theorem padConc_realisable_of_concats (hconc : ConcatsRealisable (M := M) (sort := sort)) (positive : 0 < q) (T : List Bool) :
    ((((LC).tensor (Ls [true])).tensor ((LC).tensor (Ls T))).tensor ((LC).tensor (Ls [false]))).Realisable
      ((LC).tensor (Ls (padded T))) (padConc (K) sort T) := by
  have hH := Realisable.one_tensor_one (listChart_wire (M := M) xfer positive sort)
    (legString_wire (M := M) C positive [false])
  have h1 := (hconc [true] T).tensor hH
  have h2 := hconc (true :: T) [false]
  exact (h1.comp h2).of_eq rfl

include xfer conj keep in
/-- **The passage of an object through a string, read on `M ⊗ U ⊗ H`, is realisable** when the passage
`c_{X,T⁺}` is: `D_T = (C_T^* ⊗ 1) c_{X,T⁺} (1 ⊗ C_T)`. -/
theorem liftStringPass_realisable (hconc : ConcatsRealisable (M := M) (sort := sort)) (positive : 0 < q) {pc : G → ℂ} {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {Xc : WordChart LP Xo} (hX : Xc.Realisable Xc 1)
    {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ}
    (T : List Bool)
    (hT : (Xc.tensor ((LC).tensor (Ls (padded T)))).Realisable (((LC).tensor (Ls (padded T))).tensor Xc) (cX T)) :
    (Xc.tensor ((((LC).tensor (Ls [true])).tensor ((LC).tensor (Ls T))).tensor ((LC).tensor (Ls [false])))).Realisable
      (((((LC).tensor (Ls [true])).tensor ((LC).tensor (Ls T))).tensor ((LC).tensor (Ls [false]))).tensor Xc)
      (liftStringPass (M := M) (sort := sort) cX T) := by
  have hC := padConc_realisable_of_concats M xfer conj keep sort hconc positive T
  have s1 := hX.tensor hC
  have s3 := (hC.adjoint C conj keep).tensor hX
  exact ((s1.comp hT).comp s3).of_eq (by unfold liftStringPass; simp only [Matrix.mul_assoc])

include xfer conj keep in
/-- **The host sandwich `S_host` is realisable** (60b): a planar composite of `Ω`, `C`, `c_{X,E}` and `Ω^*`. -/
theorem hostSandwich_realisable (hunit : UnitRealisable (M := M) (sort := sort))
    (hconc : ConcatsRealisable (M := M) (sort := sort)) (positive : 0 < q) {pc : G → ℂ} {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {Xc : WordChart LP Xo} (hX : Xc.Realisable Xc 1)
    {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ}
    (hHs : (K).Realisable sort [false] [false] (legHs (K) sort pc))
    (hMs : (K).Realisable sort [true] [true] (legMs (q := q) sort pc))
    (h0 : (Xc.tensor ((LC).tensor (Ls (padded [])))).Realisable (((LC).tensor (Ls (padded []))).tensor Xc) (cX [])) :
    (((LC).tensor (Ls [false])).tensor (Xc.tensor ((LC).tensor (Ls [true])))).Realisable
      (((LC).tensor (Ls [false])).tensor (Xc.tensor ((LC).tensor (Ls [true]))))
      (hostSandwich (M := M) (pc := pc) (liftHostPass (M := M) (sort := sort) cX)) := by
  have hLC := listChart_wire (M := M) xfer positive sort
  exact sandwichMap_realisable C conj keep (Realisable.one_tensor_one hLC (legString_wire (M := M) C positive [false]))
    hX (Realisable.one_tensor_one hLC (legString_wire (M := M) C positive [true])) _ _
    (capVec_realisable M xfer conj keep sort hunit hconc positive pc hHs hMs)
    (liftHostPass_realisable M xfer conj keep sort hconc positive (pc := pc) hX h0)

include xfer conj keep in
/-- **The string sandwich `S_T` is realisable** (60b): a planar composite of `Ω`, `C_T`, `c_{X,T⁺}` and `Ω^*`. -/
theorem stringSandwich_realisable (hunit : UnitRealisable (M := M) (sort := sort))
    (hconc : ConcatsRealisable (M := M) (sort := sort)) (positive : 0 < q) {pc : G → ℂ} {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {Xc : WordChart LP Xo} (hX : Xc.Realisable Xc 1)
    {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ}
    (hHs : (K).Realisable sort [false] [false] (legHs (K) sort pc))
    (hMs : (K).Realisable sort [true] [true] (legMs (q := q) sort pc)) (T : List Bool)
    (hT : (Xc.tensor ((LC).tensor (Ls (padded T)))).Realisable (((LC).tensor (Ls (padded T))).tensor Xc) (cX T)) :
    ((((LC).tensor (Ls [false])).tensor (Xc.tensor ((LC).tensor (Ls [true])))).tensor ((LC).tensor (Ls T))).Realisable
      (((LC).tensor (Ls T)).tensor (((LC).tensor (Ls [false])).tensor (Xc.tensor ((LC).tensor (Ls [true])))))
      (stringSandwich (M := M) (pc := pc) (liftStringPass (M := M) (sort := sort) cX T)) := by
  have hLC := listChart_wire (M := M) xfer positive sort
  exact stringSandwichMap_realisable C conj keep
    (Realisable.one_tensor_one hLC (legString_wire (M := M) C positive [false]))
    hX (Realisable.one_tensor_one hLC (legString_wire (M := M) C positive [true]))
    (Realisable.one_tensor_one hLC (legString_wire (M := M) C positive T)) _ _
    (capVec_realisable M xfer conj keep sort hunit hconc positive pc hHs hMs)
    (liftStringPass_realisable M xfer conj keep sort hconc positive (pc := pc) hX T hT)

end Sorts

end SymPlGH.Paper.Section15Steps
