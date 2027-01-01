module

public import SymPlGH.Paper.Section14StepsCarriedThrough
public import SymPlGH.Paper.Section14StepsFiveWirePassages
public import SymPlGH.Problem.CurrentCodeMapBankTrace
public import SymPlGH.Problem.NeutralCodeMapBankParallel
public import SymPlGH.Problem.NeutralCodeMapBankAssociator
public import SymPlGH.Problem.Marked.MarkedChannelObjects

@[expose] public section

attribute [local simp] Function.swap

/-!
# The carried passage is realisable (Lemma 14.24 (D), Step D)

* `neutral_traceLast`, `neutral_traceFirst`: the planar partial traces of a realisable map over a wire
  at the end, or at the beginning, of both of its strings;
* `realisable_successive`: the passage `F_AB = (f ⊗ 1)(1 ⊗ g)` of two label wires through a wire is
  realisable when `f` and `g` are;
* `carried_realisable`: the carried passage `S^X = |X|⁻¹ Tr_X(F_BA (S ⊗ 1) F_AB^*)` is realisable when
  `f`, `g` and `S` are.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsCarriedRealisable

open Matrix SymPlGH.CopyPartition SymPlGH.TwoSorted MarkedRectangularOperator SymPlGH.Paper.StepsFiveWire
open scoped Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {D : FramedProductData P R}

local notation "Colour" => Fin l ⊕ Fin r
local notation "read" => P.field.complexEmbedding

theorem carriedPC_append {n m : ℕ} {X Y : Type}
    (A : Matrix (Fin n → Colour) X ℂ) (B : Matrix (Fin m → Colour) Y ℂ)
    (x : Fin n → Colour) (y : Fin m → Colour) (i : X) (j : Y) :
    orderedProductChart A B (Fin.append x y) (i, j) = A x i * B y j := by
  change (A ⊗ₖ B) ((Fin.appendEquiv n m).symm ((Fin.appendEquiv n m) (x, y))) (i, j) = _
  rw [Equiv.symm_apply_apply, Matrix.kronecker_apply]

/-- The closed coordinates of an isometric chart contract to the identity. -/
theorem carriedChart_mul_star {n : ℕ} {K : Type} [Fintype K] [DecidableEq K]
    (C : Matrix (Fin n → Colour) K ℂ) (iso : Cᴴ * C = 1) (k k' : K) :
    ∑ z, C z k * star (C z k') = if k' = k then 1 else 0 := by
  have h := congrFun (congrFun iso k') k
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  rw [← h]
  exact Finset.sum_congr rfl fun z _ => by rw [Matrix.conjTranspose_apply, mul_comm]

/-- The trailing closure of a sandwich in product charts: summing the diagonal of the trailing
coordinates contracts the isometric chart and leaves the partial trace in the retained charts. -/
theorem carriedTrailing_sandwich {a b n : ℕ} {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    [DecidableEq K] (A : Matrix (Fin a → Colour) I ℂ) (B : Matrix (Fin b → Colour) J ℂ)
    (C : Matrix (Fin n → Colour) K ℂ) (iso : Cᴴ * C = 1) (M : Matrix (J × K) (I × K) ℂ)
    (y : Fin b → Colour) (x : Fin a → Colour) :
    ∑ z : Fin n → Colour,
        (orderedProductChart B C * M * (orderedProductChart A C)ᴴ) (Fin.append y z) (Fin.append x z) =
      (B * (Matrix.of fun y x => ∑ k, M (y, k) (x, k)) * Aᴴ) y x := by
  have slice : ∀ z : Fin n → Colour,
      (orderedProductChart B C * M * (orderedProductChart A C)ᴴ) (Fin.append y z) (Fin.append x z) =
        ∑ q : I × K, ∑ p : J × K, (B y p.1 * M p q * star (A x q.1)) * (C z p.2 * star (C z q.2)) := by
    intro z
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Matrix.mul_apply, Finset.sum_mul, Matrix.conjTranspose_apply]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [carriedPC_append, carriedPC_append, star_mul']
    ring
  simp only [slice]
  rw [Finset.sum_comm]
  have inner : ∀ q : I × K, ∑ z : Fin n → Colour, ∑ p : J × K,
      (B y p.1 * M p q * star (A x q.1)) * (C z p.2 * star (C z q.2)) =
        ∑ j, B y j * M (j, q.2) q * star (A x q.1) := by
    intro q
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, carriedChart_mul_star C iso]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single q.2]
    · simp
    · intro k _ hk
      simp [Ne.symm hk]
    · simp
  simp only [inner]
  rw [Fintype.sum_prod_type, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_apply, Finset.sum_mul, Matrix.conjTranspose_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]

theorem carriedRev_cast_comm {n m : ℕ} (h : n = m) (i : Fin n) :
    (Fin.cast h i).rev = Fin.cast h i.rev := by
  subst h
  rfl

theorem carriedAppend_rev_cast {S : Type} {n m : ℕ} (x : Fin n → S) (y : Fin m → S) :
    (Fin.append x y ∘ Fin.rev) ∘ Fin.cast (Nat.add_comm m n) = Fin.append (y ∘ Fin.rev) (x ∘ Fin.rev) := by
  rw [Fin.append_comp_rev]
  funext i
  simp only [Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self]

theorem carriedReverse_reverse {S : Type} {n : ℕ} (x : Fin n → S) : (x ∘ Fin.rev) ∘ Fin.rev = x := by
  funext i
  simp only [Function.comp_apply, Fin.rev_rev]

theorem carriedDualChart_dualChart {n : ℕ} {X : Type} (A : Matrix (Fin n → Colour) X ℂ) :
    reverseDualProbeChart (reverseDualProbeChart A) = A := by
  ext pins i
  change star (star (A ((pins ∘ Fin.rev) ∘ Fin.rev) i)) = A pins i
  rw [star_star, carriedReverse_reverse]

/-- The half turn of a product chart is the product of the half turns in the opposite order. -/
theorem carriedDualChart_product {n m : ℕ} {X Y : Type} (A : Matrix (Fin n → Colour) X ℂ)
    (B : Matrix (Fin m → Colour) Y ℂ) :
    (reverseDualProbeChart (orderedProductChart A B)).submatrix
        (fun pins => pins ∘ Fin.cast (Nat.add_comm m n).symm) (Equiv.prodComm Y X) =
      orderedProductChart (reverseDualProbeChart B) (reverseDualProbeChart A) := by
  ext pins ⟨j, i⟩
  obtain ⟨⟨y, x⟩, rfl⟩ := (Fin.appendEquiv m n).surjective pins
  change star (orderedProductChart A B ((Fin.append y x ∘ Fin.cast (Nat.add_comm m n).symm) ∘ Fin.rev) (i, j)) =
    orderedProductChart (reverseDualProbeChart B) (reverseDualProbeChart A) (Fin.append y x) (j, i)
  have order : (Fin.append y x ∘ Fin.cast (Nat.add_comm m n).symm) ∘ Fin.rev =
      Fin.append (x ∘ Fin.rev) (y ∘ Fin.rev) := by
    rw [← carriedAppend_rev_cast y x]
    funext k
    simp only [Function.comp_apply, carriedRev_cast_comm]
  rw [order, carriedPC_append, carriedPC_append, star_mul']
  change star (A (x ∘ Fin.rev) i) * star (B (y ∘ Fin.rev) j) =
    star (B (y ∘ Fin.rev) j) * star (A (x ∘ Fin.rev) i)
  exact mul_comm _ _


/-- **The trailing planar trace of a realisable map**: a realisable map from `u C` to `v C`, read in
product charts with the same isometric chart of `C` on both sides, closes over `C` into a realisable map
from `u` to `v`. -/
theorem neutral_traceLast {a b n : ℕ} {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    [DecidableEq K] {u : Fin a → Bool} {v : Fin b → Bool} {probe : Fin n → Bool}
    {A : Matrix (Fin a → Colour) I ℂ} {B : Matrix (Fin b → Colour) J ℂ}
    {C : Matrix (Fin n → Colour) K ℂ} (iso : Cᴴ * C = 1) {M : Matrix (J × K) (I × K) ℂ}
    (actual : M ∈ D.neutralCodeMapBank (Fin.append u probe) (Fin.append v probe)
      (orderedProductChart A C) (orderedProductChart B C)) :
    (Matrix.of fun y x => ∑ k, M (y, k) (x, k)) ∈ D.neutralCodeMapBank u v A B := by
  obtain ⟨G, s, live, table⟩ := actual
  obtain ⟨H, trace⟩ := G.exists_neutralTraceLastWord probe
  refine ⟨H, s, live, ?_⟩
  ext y x
  rw [Matrix.map_apply, trace, map_sum, Matrix.smul_apply, smul_eq_mul,
    ← carriedTrailing_sandwich A B C iso M y x, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  have e := congrFun (congrFun table (Fin.append y z)) (Fin.append x z)
  rwa [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at e

/-- **The leading planar trace of a realisable map**: a realisable map from `C u` to `C v`, read in
product charts with the same isometric chart of `C` on both sides, closes over `C` into a realisable map
from `u` to `v`, its partial trace over the first factor. -/
theorem neutral_traceFirst {a b n : ℕ} {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    [DecidableEq K] {u : Fin a → Bool} {v : Fin b → Bool} {probe : Fin n → Bool}
    {A : Matrix (Fin a → Colour) I ℂ} {B : Matrix (Fin b → Colour) J ℂ}
    {C : Matrix (Fin n → Colour) K ℂ} (iso : Cᴴ * C = 1) {M : Matrix (K × J) (K × I) ℂ}
    (actual : M ∈ D.neutralCodeMapBank (Fin.append probe u) (Fin.append probe v)
      (orderedProductChart C A) (orderedProductChart C B)) :
    traceFirstFactor M ∈ D.neutralCodeMapBank u v A B := by
  have turned := bank_dualTranspose actual
  have moved := bank_recast turned (Nat.add_comm b n) (Nat.add_comm a n) (carriedAppend_rev_cast probe v)
    (carriedAppend_rev_cast probe u) (Equiv.prodComm J K) (Equiv.prodComm I K) (carriedDualChart_product C B)
    (carriedDualChart_product C A)
  have closed := neutral_traceLast (reverseDualProbeChart_isometry C iso) moved
  have back := bank_dualTranspose closed
  rw [carriedReverse_reverse, carriedReverse_reverse, carriedDualChart_dualChart,
    carriedDualChart_dualChart] at back
  have same : (Matrix.of fun y x => ∑ k, ((Mᵀ).submatrix (Equiv.prodComm I K) (Equiv.prodComm J K)) (y, k) (x, k))ᵀ =
      traceFirstFactor M := by
    ext y x
    rfl
  rwa [same] at back

/-- Reassociate three adjacent input intervals to the left. -/
theorem bank_assocInputLeft {a b c n : ℕ} {I J K E : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype E]
    {u : Fin a → Bool} {v : Fin b → Bool} {w : Fin c → Bool} {word : Fin n → Bool}
    {A : Matrix (Fin a → Colour) I ℂ} {B : Matrix (Fin b → Colour) J ℂ} {C : Matrix (Fin c → Colour) K ℂ}
    {F : Matrix (Fin n → Colour) E ℂ} {T : Matrix E (I × (J × K)) ℂ}
    (h : T ∈ D.neutralCodeMapBank (Fin.append u (Fin.append v w)) word
      (orderedProductChart A (orderedProductChart B C)) F) :
    T.submatrix id (Equiv.prodAssoc I J K) ∈ D.neutralCodeMapBank (Fin.append (Fin.append u v) w) word
      (orderedProductChart (orderedProductChart A B) C) F :=
  bank_recast h (Nat.add_assoc a b c) rfl (by rw [Fin.append_assoc]) rfl (Equiv.prodAssoc I J K)
    (Equiv.refl E) (orderedProductChart_assocLeft A B C) (by ext; rfl)

variable {A B X : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype X] [DecidableEq X]

theorem successive_eq (f : Matrix (X × A) (A × X) ℂ) (g : Matrix (X × B) (B × X) ℂ) :
    successiveCablePassage f g =
      (((f ⊗ₖ (1 : Matrix B B ℂ)).submatrix id (Equiv.prodAssoc A X B).symm *
        ((1 : Matrix A A ℂ) ⊗ₖ g)).submatrix (Equiv.prodAssoc X A B).symm id).submatrix id
          (Equiv.prodAssoc A B X) := by
  ext ⟨y, a, b⟩ ⟨⟨a', b'⟩, y'⟩
  simp only [successiveCablePassage, passageBlock, Matrix.mul_apply, Matrix.submatrix_apply, id,
    Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, Equiv.prodAssoc_apply,
    Equiv.prodAssoc_symm_apply, Matrix.of_apply]
  simp only [mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **The successive passage of two realisable passages is realisable**: if `A` and `B` pass `X` by
realisable passages `f` and `g`, the passage `F_AB = (f ⊗ 1)(1 ⊗ g)` of `A ⊗ B` through `X` is realisable. -/
theorem realisable_successive {Va : FramedWire D A} {Vb : FramedWire D B} {Wx : FramedWire D X}
    {f : Matrix (X × A) (A × X) ℂ} {g : Matrix (X × B) (B × X) ℂ}
    (hf : RealisablePassage Va Wx f) (hg : RealisablePassage Vb Wx g) :
    successiveCablePassage f g ∈ D.neutralCodeMapBank (Fin.append (Fin.append Va.word Vb.word) Wx.word)
      (Fin.append Wx.word (Fin.append Va.word Vb.word))
      (orderedProductChart (orderedProductChart Va.chart Vb.chart) Wx.chart)
      (orderedProductChart Wx.chart (orderedProductChart Va.chart Vb.chart)) := by
  have G1 := D.neutralCodeMapBank_parallel Va.unit hg
  have F1 := D.neutralCodeMapBank_assocInputRight (D.neutralCodeMapBank_parallel hf Vb.unit)
  have S1 := D.neutralCodeMapBank_series
    (by convert orderedProductChart_isometry _ _ Va.iso (orderedProductChart_isometry _ _ Wx.iso Vb.iso)) G1 F1
  have S2 := bank_assocInputLeft (D.neutralCodeMapBank_assocOutputRight S1)
  rw [successive_eq]
  exact S2

/-- **Step D, the carried passage is realisable** (Lemma 14.24 (D)): if `A` and `B` pass `X` by
realisable passages `f` and `g`, and `S` is a realisable passage of `A` through `B`, then the carried
passage `S^X = |X|⁻¹ Tr_X(F_BA (S ⊗ 1) F_AB^*)` is a realisable passage of `A` through `B`. -/
theorem carried_realisable {Va : FramedWire D A} {Vb : FramedWire D B} {Wx : FramedWire D X}
    (mirror : MarkedMirrorPlacement D.residuePalette)
    (edges : ∀ x y, D.presentation.field.complexEmbedding (D.presentation.block x y ^ (mirror.period - 1)) =
      star (D.presentation.field.complexEmbedding (D.presentation.block x y)))
    (left : ∀ m x, D.presentation.field.complexEmbedding (D.presentation.leftFields.get (mirror.leftLabel m) x) =
      star (D.presentation.field.complexEmbedding (D.presentation.leftFields.get m x)))
    (right : ∀ m y, D.presentation.field.complexEmbedding (D.presentation.rightFields.get (mirror.rightLabel m) y) =
      star (D.presentation.field.complexEmbedding (D.presentation.rightFields.get m y)))
    [Nonempty X] {f : Matrix (X × A) (A × X) ℂ} {g : Matrix (X × B) (B × X) ℂ} {S : Matrix (B × A) (A × B) ℂ}
    (hf : RealisablePassage Va Wx f) (hg : RealisablePassage Vb Wx g) (hS : RealisablePassage Va Vb S) :
    RealisablePassage Va Vb (CarriedPassage.carriedPassage f g S) := by
  have Fab := D.neutralCodeMapBank_adjoint mirror edges left right (realisable_successive hf hg)
  have Fba := realisable_successive hg hf
  have SX := D.neutralCodeMapBank_parallel hS Wx.unit
  have T1 := D.neutralCodeMapBank_series
    (by convert orderedProductChart_isometry _ _ (orderedProductChart_isometry _ _ Va.iso Vb.iso) Wx.iso) Fab SX
  have T2 := D.neutralCodeMapBank_series
    (by convert orderedProductChart_isometry _ _ (orderedProductChart_isometry _ _ Vb.iso Va.iso) Wx.iso) T1 Fba
  have T3 := neutral_traceFirst Wx.iso T2
  have T4 := D.neutralCodeMapBank_smul T3 ((Fintype.card X : ℂ)⁻¹)
    (inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
  unfold RealisablePassage
  unfold CarriedPassage.carriedPassage
  simpa only [Matrix.mul_assoc] using T4

end SymPlGH.Paper.StepsCarriedRealisable
