module

public import SymPlGH.Paper.Section15PiecesT3_1572ProjVectorAct
public import SymPlGH.Paper.Section15PiecesT3_1572ProjVector
public import SymPlGH.Paper.Section15NumberingPartialTrace
public import SymPlGH.Paper.Section15PiecesT3_1572ProjVectorMain

/-!
# Lemma 15.76 (T3): the nested cup of a string of doubled wires and of its dual

For the string `(Vᵛ V)^n` of `n` doubled wires and its dual strand `Y′ = (Vᵛ V)^n`, read in the opposite order
(`strandDualWord`: the doubled wires appended on the right):

* `stringNestedCup n`: **the nested cup** `c_n : ∅ → (Vᵛ V)^n ⊗ Y′`, the cup of the first doubled wire with the last one of
  `Y′` around the nested cup of the rest, built from the cup `cupDW` of `Vᵛ V ⊗ Vᵛ V`;
* `stringNestedCup_eq_dual`, `stringNestedCup_rows`: it is the matrix of a bijection `Y′ ≃ (Vᵛ V)^n`, so its rows are
  orthonormal;
* `stringNestedCup_jointHom`: it is a map of carriers of the joint family;
* `stringNestedCup_realisable`: it is realisable;
* `stringNestedCup_passed`: it is passed by every bundle, the bundle passing `(Vᵛ V)^n` and then `Y′`.

Paper: Lemma 15.76 (T3), the proof; Lemma 15.75 (T2e), *two spaces*; (15.cuppass), (L1).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Even.Record
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

open SymPlGH.Paper.Section15Steps.StrandPass
open SymPlGH.Evaluation.Odd.Codes (FrobCodeFamily)

/-! ### The dual strand and the nested cup -/

section NestedCup

variable {q : ℕ}

/-- **The dual strand** `Y′` of `n` doubled wires: the doubled wires appended on the right, one after the other. -/
def strandDualWord : ℕ → List Bool
  | 0 => []
  | n + 1 => strandDualWord n ++ [false, true]

/-- The coordinates of the dual strand of `n + 1` doubled wires as `Y′ ⊗ Vᵛ V`. -/
def strandDualSnoc (n : ℕ) : strType q (strandDualWord (n + 1)) ≃ strType q (strandDualWord n) × strType q [false, true] :=
  strAppendEquiv (strandDualWord n) [false, true]

/-- **The cup of `Vᵛ V ⊗ Vᵛ V` with the empty string inserted between the two doubled wires.** -/
def cupDWUnit : Matrix (strType q [false, true] × (strType q [] × strType q [false, true])) (strType q []) ℂ :=
  (cupDW (q := q)).submatrix (Equiv.prodCongr (Equiv.refl _) (Equiv.punitProd _)) id

/-- The coordinates of `(Vᵛ V)^(n+1) ⊗ Y′_(n+1)` as `Vᵛ V ⊗ (((Vᵛ V)^n ⊗ Y′_n) ⊗ Vᵛ V)`: the outer doubled wires and
the inner strings. -/
def stringNestEquiv (n : ℕ) :
    strType q (doubledWord (n + 1)) × strType q (strandDualWord (n + 1)) ≃
      strType q [false, true] × ((strType q (doubledWord n) × strType q (strandDualWord n)) × strType q [false, true]) :=
  (Equiv.prodCongr (dwCons (q := q) n) (strandDualSnoc (q := q) n)).trans
    (regroupFour (strType q [false, true]) (strType q (doubledWord n)) (strType q (strandDualWord n))
      (strType q [false, true]))

/-- **The nested cup** `c_n : ∅ → (Vᵛ V)^n ⊗ Y′` (Lemma 15.76 (T3), the proof): `c_0 = 1`, and `c_(n+1)` is the cup of
the first doubled wire of `(Vᵛ V)^(n+1)` with the last one of `Y′_(n+1)`, around `c_n`. -/
def stringNestedCup : (n : ℕ) → Matrix (strType q (doubledWord n) × strType q (strandDualWord n)) (strType q []) ℂ
  | 0 => Matrix.of fun _ _ => 1
  | n + 1 => (((1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ) ⊗ₖ
      (stringNestedCup n ⊗ₖ (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ))) *
        cupDWUnit (q := q)).submatrix (stringNestEquiv (q := q) n) id

/-- **The bijection of the nested cup**: `(Vᵛ V)^n ≃ Y′`, the doubled wires in the opposite order, each read through
the pairing `dwSwap` of the cup. -/
def stringNestPerm : (n : ℕ) → strType q (doubledWord n) ≃ strType q (strandDualWord n)
  | 0 => Equiv.refl _
  | n + 1 => (dwCons (q := q) n).trans (((Equiv.prodCongr (dwSwap (q := q)) (stringNestPerm n)).trans
      (Equiv.prodComm _ _)).trans (strandDualSnoc (q := q) n).symm)

theorem dwSwap_dwSwap (w : strType q [false, true]) : dwSwap (dwSwap w) = w := by
  obtain ⟨a, b, ⟨⟩⟩ := w
  rfl

theorem cupDW_apply_swap (a b : strType q [false, true]) (u : strType q []) :
    cupDW (q := q) (a, b) u = if dwSwap a = b then 1 else 0 := by
  have h : (a = dwSwap b) ↔ (dwSwap a = b) :=
    ⟨fun h => by rw [h, dwSwap_dwSwap], fun h => by rw [← h, dwSwap_dwSwap]⟩
  simp only [cupDW, Matrix.of_apply]
  exact if_congr h rfl rfl

/-- **One step of the nested cup, on entries**: the outer cup times the nested cup of the rest. -/
theorem stringNestedCup_succ_apply (n : ℕ) (a : strType q [false, true]) (y : strType q (doubledWord n))
    (y' : strType q (strandDualWord n)) (b : strType q [false, true]) (u : strType q []) :
    stringNestedCup (n + 1) ((dwCons (q := q) n).symm (a, y), (strandDualSnoc (q := q) n).symm (y', b)) u =
      stringNestedCup n (y, y') () * cupDW (q := q) (a, b) u := by
  let _ : Unique (strType q []) := inferInstanceAs (Unique Unit)
  have hE : stringNestEquiv (q := q) n ((dwCons (q := q) n).symm (a, y), (strandDualSnoc (q := q) n).symm (y', b)) =
      (a, ((y, y'), b)) := by
    simp [stringNestEquiv, regroupFour]
  rw [stringNestedCup, Matrix.submatrix_apply, id]
  rw [hE, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Fintype.sum_unique]
  rfl

/-- One step of the bijection of the nested cup. -/
theorem stringNestPerm_succ_apply (n : ℕ) (a : strType q [false, true]) (y : strType q (doubledWord n)) :
    stringNestPerm (n + 1) ((dwCons (q := q) n).symm (a, y)) =
      (strandDualSnoc (q := q) n).symm (stringNestPerm n y, dwSwap a) := by
  simp [stringNestPerm]

/-- **The nested cup is the matrix of the bijection `stringNestPerm`.** -/
theorem stringNestedCup_apply : ∀ (n : ℕ) (y : strType q (doubledWord n)) (y' : strType q (strandDualWord n))
    (u : strType q []), stringNestedCup n (y, y') u = if stringNestPerm n y = y' then 1 else 0
  | 0, y, y', u => by simp [stringNestedCup, stringNestPerm]; rfl
  | n + 1, Y, Y', u => by
    obtain ⟨⟨a, y⟩, rfl⟩ := (dwCons (q := q) n).symm.surjective Y
    obtain ⟨⟨y', b⟩, rfl⟩ := (strandDualSnoc (q := q) n).symm.surjective Y'
    rw [stringNestedCup_succ_apply, stringNestPerm_succ_apply, stringNestedCup_apply n, cupDW_apply_swap]
    simp only [Equiv.apply_eq_iff_eq, Prod.mk.injEq]
    by_cases h1 : stringNestPerm n y = y' <;> by_cases h2 : dwSwap a = b <;> simp [h1, h2]

/-- **The nested cup is the matrix of a bijection of the dual strand with the string**: `c(y, t) = δ_{y, e t}` for
`e = stringNestPerm⁻¹ : Y′ ≃ (Vᵛ V)^n`. -/
theorem stringNestedCup_eq_dual (n : ℕ) (y : strType q (doubledWord n)) (t : strType q (strandDualWord n)) :
    stringNestedCup n (y, t) () = if y = (stringNestPerm (q := q) n).symm t then 1 else 0 := by
  rw [stringNestedCup_apply]
  exact if_congr (Equiv.eq_symm_apply _).symm rfl rfl

/-- **The rows of the nested cup are orthonormal**: `∑_u c(y, u) c(y′, u) = δ_{y y′}`. -/
theorem stringNestedCup_rows (n : ℕ) (y y' : strType q (doubledWord n)) :
    ∑ u, stringNestedCup n (y, u) () * stringNestedCup n (y', u) () = if y = y' then 1 else 0 := by
  simp only [stringNestedCup_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, (stringNestPerm (q := q) n).injective.eq_iff]
  first | done | (by_cases h : y = y' <;> simp [h, eq_comm])

/-- The rows of the nested cup are orthonormal, with the conjugate. -/
theorem stringNestedCup_rows_star (n : ℕ) (y y' : strType q (doubledWord n)) :
    ∑ u, stringNestedCup n (y, u) () * star (stringNestedCup n (y', u) ()) = if y = y' then 1 else 0 := by
  have e : ∀ u, star (stringNestedCup n (y', u) ()) = stringNestedCup n (y', u) () := fun u => by
    rw [stringNestedCup_apply]; split_ifs <;> simp
  simp only [e]
  exact stringNestedCup_rows n y y'

/-- The columns of the nested cup on the dual strand are orthonormal: `∑_y c(y, u) c(y, u′) = δ_{u u′}`. -/
theorem stringNestedCup_cols (n : ℕ) (u u' : strType q (strandDualWord n)) :
    ∑ y, stringNestedCup n (y, u) () * stringNestedCup n (y, u') () = if u = u' then 1 else 0 := by
  simp only [stringNestedCup_eq_dual, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, (stringNestPerm (q := q) n).symm.injective.eq_iff]
  first | done | (by_cases h : u = u' <;> simp [h, eq_comm])

end NestedCup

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
  (lxfer : LocalToFine D period M.X hl hr)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "JL" => jointLegCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Ls" => KindCharts.legString (shoreKindCharts M)

/-! ### The nested cup is a map of carriers -/

private theorem nestedCupHom_tensor {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ}
    {X Y X' Y' : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype X'] [DecidableEq X'] [Fintype Y'] [DecidableEq Y']
    {A : F.Carrier X} {B : F.Carrier Y} {A' : F.Carrier X'} {B' : F.Carrier Y'}
    {e : X ≃ X'} {f : Y ≃ Y'} (ha : SameBlocks A A' e) (hb : SameBlocks B B' f) :
    SameBlocks (A.tensor B) (A'.tensor B') (Equiv.prodCongr e f) := by
  intro s a b x y
  simp only [FrobCodeFamily.Carrier.tensor_pass, passageBlock_successiveCarrierPassage,
    Matrix.sum_apply, Matrix.kroneckerMap_apply, Equiv.prodCongr_apply, ha s, hb s]
  rfl

private theorem nestedCupHom_append (T T' : List Bool) :
    SameBlocks (JL (T ++ T')) ((JL T).tensor (JL T')) (strAppendEquiv T T') := by
  intro s a b y y'
  rw [jointLeg_append_block M xfer roots conj keep positive d lxfer hpc,
    FrobCodeFamily.Carrier.tensor_pass, passageBlock_successiveCarrierPassage, Matrix.sum_apply]
  rfl

private theorem nestedCupHom_nest (n : ℕ) :
    SameBlocks ((JL (doubledWord (n+1))).tensor (JL (strandDualWord (n+1))))
      ((JL [false, true]).tensor (((JL (doubledWord n)).tensor (JL (strandDualWord n))).tensor
        (JL [false, true]))) (stringNestEquiv (q := q) n) := by
  let V := JL [false, true]
  let A := JL (doubledWord n)
  let B := JL (strandDualWord n)
  have h := nestedCupHom_append M xfer roots conj keep positive d lxfer hpc
  exact (nestedCupHom_tensor (h [false, true] (doubledWord n)) (h (strandDualWord n) [false, true])).trans
    ((sameBlocks_assoc V A (B.tensor V)).trans
      (nestedCupHom_tensor (SameBlocks.refl V) (sameBlocks_assoc A B V).symm))

private theorem nestedCupHom_cup :
    FrobCodeFamily.Carrier.Hom (JL []) ((JL [false, true]).tensor ((JL []).tensor (JL [false, true])))
      (cupDWUnit (q := q)) := by
  have hn := jointLeg_nil_block M xfer roots conj keep positive d lxfer hpc
    (partCFamily M xfer roots conj keep positive d hpc)
  have hc : FrobCodeFamily.Carrier.Hom (JL []) ((JL [false, true]).tensor (JL [false, true]))
      (cupDW (q := q)) := by
    rw [← legsSplit_doubledCup]
    exact frobHom_comp (doubledCup_hom M xfer roots conj keep positive d lxfer hpc
      (partCFamily M xfer roots conj keep positive d hpc)) (legsSplit_hom M xfer roots conj keep positive d lxfer hpc)
  exact frobHom_submatrix (SameBlocks.refl (JL []))
    (nestedCupHom_tensor (SameBlocks.refl (JL [false, true])) (sameBlocks_unit_tensor hn (JL [false, true]))) hc

include lxfer in
/-- **The nested cup is a map of carriers of the joint family** (Lemma 15.76, the passage of the cups of the legs,
(15.cuppass) and (L1)): from the empty string to `(Vᵛ V)^n ⊗ Y′`. -/
theorem stringNestedCup_jointHom (n : ℕ) :
    FrobCodeFamily.Carrier.Hom (JL []) ((JL (doubledWord n)).tensor (JL (strandDualWord n))) (stringNestedCup (q := q) n) := by
  induction n with
  | zero =>
    have hn := jointLeg_nil_block M xfer roots conj keep positive d lxfer hpc
      (partCFamily M xfer roots conj keep positive d hpc)
    have h0 : stringNestedCup (q := q) 0 =
        (1 : Matrix Unit Unit ℂ).submatrix (Equiv.punitProd Unit) (Equiv.refl Unit) := by
      ext ⟨⟨⟩, ⟨⟩⟩ ⟨⟩
      rfl
    rw [h0]
    exact frobHom_submatrix (SameBlocks.refl (JL [])) (sameBlocks_unit_tensor hn (JL []))
      (frobHom_one (JL []))
  | succ n ih =>
    have hi := frobHom_one (JL [false, true])
    exact frobHom_submatrix (SameBlocks.refl (JL []))
      (nestedCupHom_nest M xfer roots conj keep positive d lxfer hpc n)
      (frobHom_comp (nestedCupHom_cup M xfer roots conj keep positive d lxfer hpc)
        (frobHom_tensor hi (frobHom_tensor ih hi)))

/-! ### The nested cup is realisable -/

include conj keep positive in
/-- The nested cup is realisable by placing the shorter cup inside the cup of the doubled wire. -/
theorem stringNestedCup_realisable (n : ℕ) :
    (Ls []).Realisable ((Ls (doubledWord n)).tensor (Ls (strandDualWord n))) (stringNestedCup (q := q) n) := by
  induction n with
  | zero =>
    refine (legString_wire (M := M) C positive []).unitLeft.of_eq ?_
    ext ⟨⟨⟩, ⟨⟩⟩ ⟨⟩
    simp [coordRelabel_apply, stringNestedCup]
  | succ n ih =>
    have hw := legString_wire (M := M) C positive [false, true]
    have hc : (Ls []).Realisable ((Ls [false, true]).tensor ((Ls []).tensor (Ls [false, true])))
        (cupDWUnit (q := q)) := by
      refine ((cupDW_realisable M conj keep positive).comp (hw.tensor hw.unitLeft)).of_eq ?_
      rw [one_kron_coordRelabel, coordRelabel_mul]
      rfl
    have hmid := hc.comp (hw.tensor (ih.tensor hw))
    have hreg := realisable_regroupFour hw (legString_wire (M := M) C positive (doubledWord n))
      (legString_wire (M := M) C positive (strandDualWord n)) hw
    have hjoin := (legString_join_realisable M positive [false, true] (doubledWord n)).tensor
      (legString_join_realisable M positive (strandDualWord n) [false, true])
    refine ((hmid.comp hreg).comp hjoin).of_eq ?_
    rw [coordRelabel_kron, coordRelabel_mul_coordRelabel_assoc, coordRelabel_mul]
    rfl

include conj keep positive in
/-- **The nested cup is realisable**, in the form of a nonzero multiple. -/
theorem stringNestedCup_realisable_smul (n : ℕ) : ∃ c : ℂ, c ≠ 0 ∧
    (Ls []).Realisable ((Ls (doubledWord n)).tensor (Ls (strandDualWord n))) (c • stringNestedCup (q := q) n) :=
  ⟨1, one_ne_zero, by
    rw [one_smul]
    exact stringNestedCup_realisable M conj keep positive n⟩

/-! ### The nested cup is passed by every bundle -/

/-- **The bundles pass the dual strand by unitaries** (Lemma 15.57). -/
theorem strandDualPass_unitary (Z : LiftObj M xfer roots conj keep positive d hpc) (n : ℕ) :
    (bundlePassB M xfer roots conj keep positive d Z (strandDualWord n))ᴴᴴ *
        (bundlePassB M xfer roots conj keep positive d Z (strandDualWord n))ᴴ = 1 ∧
      (bundlePassB M xfer roots conj keep positive d Z (strandDualWord n))ᴴ *
        (bundlePassB M xfer roots conj keep positive d Z (strandDualWord n))ᴴᴴ = 1 := by
  rw [Matrix.conjTranspose_conjTranspose]
  exact ⟨(bundlePassB_unitary M xfer roots conj keep positive d Z _).2,
    (bundlePassB_unitary M xfer roots conj keep positive d Z _).1⟩

private theorem nestedCupPass_reindex {Z A B A' B' : Type} [Fintype Z] [DecidableEq Z]
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype A'] [DecidableEq A'] [Fintype B'] [DecidableEq B']
    (e : A' ≃ A) (f : B' ≃ B) (p : Matrix (Z × A) (A × Z) ℂ) (r : Matrix (Z × B) (B × Z) ℂ) :
    reindexPass (Equiv.prodCongr e f) (prodPass p r) = prodPass (reindexPass e p) (reindexPass f r) := by
  ext ⟨z,a,b⟩ ⟨⟨a',b'⟩,z'⟩
  simp only [reindexPass_apply, Equiv.prodCongr_apply, Prod.map_apply, prodPass_apply]

private theorem nestedCupPass_unit {Z A : Type} [Fintype Z] [DecidableEq Z] [Fintype A] [DecidableEq A]
    (u : Matrix (Z × Unit) (Unit × Z) ℂ) (p : Matrix (Z × A) (A × Z) ℂ)
    (hu : ∀ z z', u (z, ()) ((), z') = if z = z' then 1 else 0) :
    reindexPass (Equiv.punitProd A) p = prodPass u p := by
  ext ⟨z,⟨⟩,a⟩ ⟨⟨⟨⟩,a'⟩,z'⟩
  rw [reindexPass_apply, prodPass_apply]
  simp only [hu, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rfl

private theorem nestedCupPass_delta (Z : LiftObj M xfer roots conj keep positive d hpc) (z z' : Z.L) :
    wordZCross M xfer roots conj keep positive d hpc [] Z (z, ()) ((), z') =
      if z = z' then (1 : ℂ) else 0 := by
  simp [wordZCross, reindexZ, singleWordEquiv, wordCross]

include lxfer in
private theorem nestedCupPass_nil (Z : LiftObj M xfer roots conj keep positive d hpc) :
    (bundlePassB M xfer roots conj keep positive d Z [])ᴴ =
      wordZCross M xfer roots conj keep positive d hpc [] Z := by
  obtain ⟨hL1, -⟩ := Corner.bothSides_rules M lxfer xfer roots conj keep positive d hpc Z.base Z.base
  have hnil : bundlePassB M xfer roots conj keep positive d Z [] = coordinateCodeExchange :=
    bundlePass_nil (shoreFamily_mixedLiteral (M := M)) Z.base hL1
  rw [hnil]
  ext ⟨z,⟨⟩⟩ ⟨⟨⟩,z'⟩
  rw [nestedCupPass_delta]
  simp [coordinateCodeExchange, Matrix.conjTranspose_apply, Matrix.one_apply, eq_comm]

private theorem nestedCupPass_snoc (Z : LiftObj M xfer roots conj keep positive d hpc) (n : ℕ) :
    (bundlePassB M xfer roots conj keep positive d Z (strandDualWord (n + 1)))ᴴ =
      reindexPass (strandDualSnoc (q := q) n)
        (prodPass (bundlePassB M xfer roots conj keep positive d Z (strandDualWord n))ᴴ
          (bundlePassB M xfer roots conj keep positive d Z [false, true])ᴴ) := by
  change (bundlePassB M xfer roots conj keep positive d Z (strandDualWord n ++ [false,true]))ᴴ = _
  rw [bundlePassB_append]
  ext ⟨z,a⟩ ⟨b,z'⟩
  rw [Matrix.conjTranspose_apply, bundleAppendPass_apply, reindexPass_apply]
  unfold strandDualSnoc
  generalize strAppendEquiv (strandDualWord n) [false, true] a = a₁
  generalize strAppendEquiv (strandDualWord n) [false, true] b = b₁
  obtain ⟨a₂, a₃⟩ := a₁
  obtain ⟨b₂, b₃⟩ := b₁
  simp only [prodPass_apply, Matrix.conjTranspose_apply, star_sum, star_mul']
  rfl

include lxfer in
private theorem nestedCupPass_cup (Z : LiftObj M xfer roots conj keep positive d hpc) :
    Passed (wordZCross M xfer roots conj keep positive d hpc [] Z)
      (prodPass (bundlePassB M xfer roots conj keep positive d Z [false, true])ᴴ
        (bundlePassB M xfer roots conj keep positive d Z [false, true])ᴴ) (cupDW (q := q)) := by
  have h := passed_conjTranspose_of_commutesPass
    (bundlePassB_unitary M xfer roots conj keep positive d Z (doubledWord 0))
    (bundlePassB_unitary M xfer roots conj keep positive d Z (doubledWord 2))
    (bundle_doubledCup_pass M xfer roots conj keep positive d lxfer hpc Z)
  have h' := h.reindex (Equiv.refl _) (dwCons (q := q) 1).symm
  rw [reindexPass_refl, bundlePassB_succ_conjTranspose M xfer roots conj keep positive d hpc Z 1,
    reindexPass_trans, Equiv.symm_trans_self, reindexPass_refl] at h'
  have he : (doubledCup (q := q)).submatrix (dwCons (q := q) 1).symm (Equiv.refl _) = cupDW (q := q) := by
    rw [← legsSplit_doubledCup]
    ext p v
    simp only [Matrix.mul_apply, legsSplit, Matrix.of_apply, ite_mul, one_mul, zero_mul,
      ← Equiv.eq_symm_apply, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rfl
  rw [he] at h'
  rw [← nestedCupPass_nil M xfer roots conj keep positive d lxfer hpc Z]
  exact h'

include lxfer in
/-- **The nested cup is passed by every bundle** (Lemma 15.76, the proof; (15.cuppass)): the bundle `Z̲` passes
the empty word before the cup as it passes `(Vᵛ V)^n`, then `Y′`, after it. -/
theorem stringNestedCup_passed (Z : LiftObj M xfer roots conj keep positive d hpc) (n : ℕ) :
    Passed (wordZCross M xfer roots conj keep positive d hpc [] Z)
      (prodPass (bundlePassB M xfer roots conj keep positive d Z (doubledWord n))ᴴ
        (bundlePassB M xfer roots conj keep positive d Z (strandDualWord n))ᴴ) (stringNestedCup (q := q) n) := by
  have hd := nestedCupPass_delta M xfer roots conj keep positive d hpc Z
  induction n with
  | zero =>
    change Passed (wordZCross M xfer roots conj keep positive d hpc [] Z)
      (prodPass (bundlePassB M xfer roots conj keep positive d Z [])ᴴ
        (bundlePassB M xfer roots conj keep positive d Z [])ᴴ) (Matrix.of fun _ _ => 1)
    rw [nestedCupPass_nil M xfer roots conj keep positive d lxfer hpc Z]
    let u : Matrix (Z.L × Unit) (Unit × Z.L) ℂ := wordZCross M xfer roots conj keep positive d hpc [] Z
    have h := (Passed.passed_one u).reindex (Equiv.refl Unit) (Equiv.punitProd Unit)
    rw [reindexPass_refl, nestedCupPass_unit u u hd] at h
    have he : (1 : Matrix Unit Unit ℂ).submatrix (Equiv.punitProd Unit) (Equiv.refl Unit) =
        Matrix.of fun _ _ => 1 := by
      ext ⟨⟨⟩, ⟨⟩⟩ ⟨⟩
      rfl
    rw [he] at h
    exact h
  | succ n ih =>
    let σ := (bundlePassB M xfer roots conj keep positive d Z [false, true])ᴴ
    have hc := (nestedCupPass_cup M xfer roots conj keep positive d lxfer hpc Z).reindex (Equiv.refl _)
      (Equiv.prodCongr (Equiv.refl _) (Equiv.punitProd _))
    rw [reindexPass_refl, ← prodPass_reindex_right, nestedCupPass_unit _ _ hd] at hc
    have h := (hc.mul_passed (Passed.one_kron_passed σ (ih.kron_one_passed σ))).reindex
      (Equiv.refl _) (stringNestEquiv (q := q) n)
    rw [reindexPass_refl, stringNestEquiv, ← reindexPass_trans, prodPass_regroupFour, nestedCupPass_reindex] at h
    rw [stringNestedCup, bundlePassB_succ_conjTranspose, nestedCupPass_snoc]
    exact h

include conj keep positive lxfer in
/-- **The nested cup of the string of `n` doubled wires as cup data** (Lemma 15.76 (T3), the proof): the dual strand
`Y′` with the carrier and the wire of its legs and the passages of the bundles through it, and the nested cup, the
indicator of the bijection `stringNestPerm⁻¹`. -/
def stringCupData (n : ℕ) : StringCupData M xfer roots conj keep positive d lxfer hpc n where
  Y' := strType q (strandDualWord n)
  U' := JL (strandDualWord n)
  W' := Ls (strandDualWord n)
  wire := legString_wire (M := M) C positive (strandDualWord n)
  τ Z := (bundlePassB M xfer roots conj keep positive d Z (strandDualWord n))ᴴ
  τ_unitary Z := strandDualPass_unitary M xfer roots conj keep positive d hpc Z n
  c := stringNestedCup (q := q) n
  e := (stringNestPerm (q := q) n).symm
  hc := stringNestedCup_eq_dual n
  hom := stringNestedCup_jointHom M xfer roots conj keep positive d lxfer hpc n
  real := stringNestedCup_realisable M conj keep positive n
  passed Z := stringNestedCup_passed M xfer roots conj keep positive d lxfer hpc Z n

end SymPlGH.Paper.Section15Steps
