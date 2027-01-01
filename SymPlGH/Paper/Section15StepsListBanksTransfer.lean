module

public import SymPlGH.Paper.Section15StepsListBanks
public import SymPlGH.Paper.Section15StepsStringsTransfer

/-!
# Section 15.11, Lemma 15.36 (7e): the embedding of the transfer wire is realisable

At the local palette, with lists of the coarse classes of columns adjoined, the string `Vᵛ V Vᵛ V` with lists is read
on the list wire and four left pins (`ambChart`), the transfer wire `𝒩 ⊗ A ⊗ A` on the list wire and two left pins of
grade zero (`transChart`).

* `orderedProductChart_append_entry`, `append_reassoc_tail`, `bank_reassoc_tail`: regrouping
  `((𝒩 ⊗ (a ⊗ (b ⊗ c))) ⊗ d)` as `𝒩 ⊗ (a ⊗ (b ⊗ (c ⊗ d)))`;
* `junction1_mem`, `junction3_mem`: the cuts `r₁(p)`, `r₃(p)` on the string `Vᵛ V Vᵛ V`;
* `deltaPair_mem`: `1 ⊗ δ ⊗ δ`;
* `transferIota_mem`: **`ι = r₁(p) r₃(p) (1 ⊗ δ ⊗ δ)` is realisable**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Structure SymPlGH.TwoSorted
  SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces Word
open SymPlGH.Record.Direct (emptyChart)
open scoped Matrix Kronecker

/-! ### Regrouping a tail -/

section Regroup

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}

theorem orderedProductChart_append_entry {n m : ℕ} {A B : Type} (U : Matrix (Fin n → Fin l ⊕ Fin r) A ℂ)
    (V : Matrix (Fin m → Fin l ⊕ Fin r) B ℂ) (x : Fin n → Fin l ⊕ Fin r) (y : Fin m → Fin l ⊕ Fin r) (i : A) (j : B) :
    orderedProductChart U V (Fin.append x y) (i, j) = U x i * V y j := by
  change (U ⊗ₖ V) ((Fin.appendEquiv n m).symm (Fin.appendEquiv n m (x, y))) (i, j) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem append_reassoc_tail {T : Type} {n₁ n₂ n₃ n₄ n₅ : ℕ} (x : Fin n₁ → T) (y : Fin n₂ → T) (z : Fin n₃ → T)
    (w : Fin n₄ → T) (v : Fin n₅ → T) (h : n₁ + (n₂ + (n₃ + n₄)) + n₅ = n₁ + (n₂ + (n₃ + (n₄ + n₅)))) :
    Fin.append (Fin.append x (Fin.append y (Fin.append z w))) v =
      Fin.append x (Fin.append y (Fin.append z (Fin.append w v))) ∘ Fin.cast h := by
  rw [Fin.append_assoc x, Fin.append_assoc y, Fin.append_assoc z]
  simp only [Fin.append_cast_right]
  ext t
  simp

variable {n₁ n₂ n₃ n₄ n₅ : ℕ} {L A B C E : Type} [Fintype L] [Fintype A] [Fintype B] [Fintype C] [Fintype E]
  {u₁ : Fin n₁ → Bool} {u₂ : Fin n₂ → Bool} {u₃ : Fin n₃ → Bool} {u₄ : Fin n₄ → Bool} {u₅ : Fin n₅ → Bool}
  {p₁ : Fin n₁ → R.PortCurrent} {p₂ : Fin n₂ → R.PortCurrent} {p₃ : Fin n₃ → R.PortCurrent}
  {p₄ : Fin n₄ → R.PortCurrent} {p₅ : Fin n₅ → R.PortCurrent}
  {C₁ : Matrix (Fin n₁ → Fin l ⊕ Fin r) L ℂ} {C₂ : Matrix (Fin n₂ → Fin l ⊕ Fin r) A ℂ}
  {C₃ : Matrix (Fin n₃ → Fin l ⊕ Fin r) B ℂ} {C₄ : Matrix (Fin n₄ → Fin l ⊕ Fin r) C ℂ}
  {C₅ : Matrix (Fin n₅ → Fin l ⊕ Fin r) E ℂ}

/-- The regrouping `𝒩 ⊗ (a ⊗ (b ⊗ (c ⊗ d))) ≃ (𝒩 ⊗ (a ⊗ (b ⊗ c))) ⊗ d`. -/
def reassocTail (L A B C E : Type) : (L × (A × (B × (C × E)))) ≃ ((L × (A × (B × C))) × E) where
  toFun x := ((x.1, (x.2.1, (x.2.2.1, x.2.2.2.1))), x.2.2.2.2)
  invFun x := (x.1.1, (x.1.2.1, (x.1.2.2.1, (x.1.2.2.2, x.2))))
  left_inv _ := rfl
  right_inv _ := rfl

theorem chart_reassoc_tail (h : n₁ + (n₂ + (n₃ + (n₄ + n₅))) = n₁ + (n₂ + (n₃ + n₄)) + n₅) :
    (orderedProductChart (orderedProductChart C₁ (orderedProductChart C₂ (orderedProductChart C₃ C₄))) C₅).submatrix
      (fun pins => pins ∘ Fin.cast h.symm) (reassocTail L A B C E) =
    orderedProductChart C₁ (orderedProductChart C₂ (orderedProductChart C₃ (orderedProductChart C₄ C₅))) := by
  ext u ⟨t, i, j, k, m⟩
  obtain ⟨⟨x, r₁⟩, rfl⟩ := (Fin.appendEquiv n₁ (n₂ + (n₃ + (n₄ + n₅)))).surjective u
  obtain ⟨⟨y, r₂⟩, rfl⟩ := (Fin.appendEquiv n₂ (n₃ + (n₄ + n₅))).surjective r₁
  obtain ⟨⟨z, r₃⟩, rfl⟩ := (Fin.appendEquiv n₃ (n₄ + n₅)).surjective r₂
  obtain ⟨⟨w, v⟩, rfl⟩ := (Fin.appendEquiv n₄ n₅).surjective r₃
  change orderedProductChart (orderedProductChart C₁ (orderedProductChart C₂ (orderedProductChart C₃ C₄))) C₅
      (Fin.append x (Fin.append y (Fin.append z (Fin.append w v))) ∘ Fin.cast h.symm) ((t, (i, (j, k))), m) =
    orderedProductChart C₁ (orderedProductChart C₂ (orderedProductChart C₃ (orderedProductChart C₄ C₅)))
      (Fin.append x (Fin.append y (Fin.append z (Fin.append w v)))) (t, (i, (j, (k, m))))
  have e : Fin.append x (Fin.append y (Fin.append z (Fin.append w v))) ∘ Fin.cast h.symm =
      Fin.append (Fin.append x (Fin.append y (Fin.append z w))) v :=
    (append_reassoc_tail x y z w v h.symm).symm
  rw [e]
  simp only [orderedProductChart_append_entry, mul_assoc]

/-- **Regrouping a tail keeps membership.** -/
theorem bank_reassoc_tail
    {T : Matrix ((L × (A × (B × C))) × E) ((L × (A × (B × C))) × E) ℂ}
    (hT : T ∈ R.currentCodeMapBank (Fin.append (Fin.append u₁ (Fin.append u₂ (Fin.append u₃ u₄))) u₅)
      (Fin.append (Fin.append u₁ (Fin.append u₂ (Fin.append u₃ u₄))) u₅)
      (Fin.append (Fin.append p₁ (Fin.append p₂ (Fin.append p₃ p₄))) p₅)
      (Fin.append (Fin.append p₁ (Fin.append p₂ (Fin.append p₃ p₄))) p₅)
      (orderedProductChart (orderedProductChart C₁ (orderedProductChart C₂ (orderedProductChart C₃ C₄))) C₅)
      (orderedProductChart (orderedProductChart C₁ (orderedProductChart C₂ (orderedProductChart C₃ C₄))) C₅)) :
    T.submatrix (reassocTail L A B C E) (reassocTail L A B C E) ∈ R.currentCodeMapBank
      (Fin.append u₁ (Fin.append u₂ (Fin.append u₃ (Fin.append u₄ u₅))))
      (Fin.append u₁ (Fin.append u₂ (Fin.append u₃ (Fin.append u₄ u₅))))
      (Fin.append p₁ (Fin.append p₂ (Fin.append p₃ (Fin.append p₄ p₅))))
      (Fin.append p₁ (Fin.append p₂ (Fin.append p₃ (Fin.append p₄ p₅))))
      (orderedProductChart C₁ (orderedProductChart C₂ (orderedProductChart C₃ (orderedProductChart C₄ C₅))))
      (orderedProductChart C₁ (orderedProductChart C₂ (orderedProductChart C₃ (orderedProductChart C₄ C₅)))) := by
  have h : n₁ + (n₂ + (n₃ + (n₄ + n₅))) = n₁ + (n₂ + (n₃ + n₄)) + n₅ := by omega
  have hu : Fin.append (Fin.append u₁ (Fin.append u₂ (Fin.append u₃ u₄))) u₅ ∘ Fin.cast h =
      Fin.append u₁ (Fin.append u₂ (Fin.append u₃ (Fin.append u₄ u₅))) := by
    rw [append_reassoc_tail u₁ u₂ u₃ u₄ u₅ h.symm]
    funext t
    simp
  have hp : Fin.append (Fin.append p₁ (Fin.append p₂ (Fin.append p₃ p₄))) p₅ ∘ Fin.cast h =
      Fin.append p₁ (Fin.append p₂ (Fin.append p₃ (Fin.append p₄ p₅))) := by
    rw [append_reassoc_tail p₁ p₂ p₃ p₄ p₅ h.symm]
    funext t
    simp
  exact R.currentCodeMapBank_recastCuts hT h h hu hu hp hp (reassocTail L A B C E) (reassocTail L A B C E)
    (chart_reassoc_tail h) (chart_reassoc_tail h)

end Regroup

/-! ### The string `Vᵛ V Vᵛ V` and the transfer wire with lists adjoined -/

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
local notation "OF" => outerCodeFamily _ _ M.hL M.hR
local notation "sL" n => shores (leftWord D period n)
local notation "cL" n => currents (leftWord D period n)

variable (D period) in
/-- The shores of the string `Vᵛ V Vᵛ V` with lists. -/
abbrev ambShores (N : ℕ) := Fin.append (shores (listWord D period N))
  (Fin.append (sL (period - 1)) (Fin.append (sL 1) (Fin.append (sL (period - 1)) (sL 1))))

variable (D period) in
/-- The currents of the string `Vᵛ V Vᵛ V` with lists. -/
abbrev ambCurrents (N : ℕ) := Fin.append (currents (listWord D period N))
  (Fin.append (cL (period - 1)) (Fin.append (cL 1) (Fin.append (cL (period - 1)) (cL 1))))

/-- **The chart of the string `Vᵛ V Vᵛ V` with lists**: the list wire and four left pins. -/
abbrev ambChart (N : ℕ) := orderedProductChart (listChart M N)
  (orderedProductChart (legChart D period (period - 1)) (orderedProductChart (legChart D period 1)
    (orderedProductChart (legChart D period (period - 1)) (legChart D period 1))))

variable (D period) in
/-- The shores of the transfer wire `𝒩 ⊗ A ⊗ A`. -/
abbrev transShores (N : ℕ) := Fin.append (shores (listWord D period N)) (Fin.append (sL 0) (sL 0))

variable (D period) in
/-- The currents of the transfer wire `𝒩 ⊗ A ⊗ A`. -/
abbrev transCurrents (N : ℕ) := Fin.append (currents (listWord D period N)) (Fin.append (cL 0) (cL 0))

/-- **The chart of `𝒩 ⊗ A ⊗ A`**: the list wire and two left pins of grade zero. -/
abbrev transChart (N : ℕ) :=
  orderedProductChart (listChart M N) (orderedProductChart (legChart D period 0) (legChart D period 0))

theorem amb_iso (N : ℕ) : (ambChart M N)ᴴ * ambChart M N = 1 :=
  orderedProductChart_isometry _ _ (list_iso M N) (orderedProductChart_isometry _ _ (leg_iso D period _)
    (orderedProductChart_isometry _ _ (leg_iso D period _)
      (orderedProductChart_isometry _ _ (leg_iso D period _) (leg_iso D period _))))

theorem trans_iso (N : ℕ) : (transChart M N)ᴴ * transChart M N = 1 :=
  orderedProductChart_isometry _ _ (list_iso M N)
    (orderedProductChart_isometry _ _ (leg_iso D period _) (leg_iso D period _))

include xfer roots conj keep in
/-- **The cut `r₁(p)` on the string `Vᵛ V Vᵛ V` is a member.** -/
theorem junction1_mem (positive : 0 < q) (N : ℕ) (r : Fin (N + 1)) :
    Corner.junction1 M (N + 1) (placeOne (OF) (listR (N + 1)) r S.charts.right.referenceClass) ∈
      (LP).currentCodeMapBank (ambShores D period N) (ambShores D period N) (ambCurrents D period N)
        (ambCurrents D period N) (ambChart M N) (ambChart M N) := by
  have w2 := (LP).currentCodeMapBank_parallel (leg_wire C positive (period - 1)) (leg_wire C positive 1)
  rw [Matrix.one_kronecker_one] at w2
  have w3 := (LP).currentCodeMapBank_parallel (leg_wire C positive 1) w2
  rw [Matrix.one_kronecker_one] at w3
  have T := (LP).currentCodeMapBank_parallel (listLv_adjRight_mem M xfer roots conj keep positive N r) w3
  have T' := (LP).currentCodeMapBank_assocOutputRight ((LP).currentCodeMapBank_assocInputRight T)
  refine Set.mem_of_eq_of_mem ?_ T'
  ext a b
  simp only [Corner.junction1, Matrix.of_apply, Matrix.submatrix_apply, id, Equiv.prodAssoc_symm_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply]

include xfer roots conj keep in
/-- **The cut `r₃(p)` on the string `Vᵛ V Vᵛ V` is a member.** -/
theorem junction3_mem (positive : 0 < q) (N : ℕ) (r : Fin (N + 1)) :
    Corner.junction3 M (N + 1) (placeOne (OF) (listR (N + 1)) r S.charts.right.referenceClass) ∈
      (LP).currentCodeMapBank (ambShores D period N) (ambShores D period N) (ambCurrents D period N)
        (ambCurrents D period N) (ambChart M N) (ambChart M N) := by
  have T := (LP).currentCodeMapBank_parallel (listString_adjRight_mem M xfer roots conj keep positive N r)
    (leg_wire C positive 1)
  have T' := bank_reassoc_tail T
  refine Set.mem_of_eq_of_mem ?_ T'
  ext a b
  simp only [Corner.junction3, reassocTail, Matrix.of_apply, Matrix.submatrix_apply, Equiv.coe_fn_mk,
    Matrix.kroneckerMap_apply, Matrix.one_apply]

include xfer conj keep in
/-- **`1 ⊗ δ ⊗ δ` is a member**, from `𝒩 ⊗ A ⊗ A` to the string `Vᵛ V Vᵛ V` with lists. -/
theorem deltaPair_mem (positive : 0 < q) (N : ℕ) :
    (Matrix.of fun (a : Corner.AmbCoord M (N + 1)) (j : (OF).Tup (listR (N + 1)) × (Fin q × Fin q)) =>
      (if a.1 = j.1 then (1 : ℂ) else 0) * Corner.deltaMat q (a.2.1, a.2.2.1) j.2.1 *
        Corner.deltaMat q (a.2.2.2.1, a.2.2.2.2) j.2.2) ∈
      (LP).currentCodeMapBank (transShores D period N) (ambShores D period N) (transCurrents D period N)
        (ambCurrents D period N) (transChart M N) (ambChart M N) := by
  have d := delta_mem conj keep C positive
  have dd := (LP).currentCodeMapBank_assocOutputRight ((LP).currentCodeMapBank_parallel d d)
  have T := (LP).currentCodeMapBank_parallel (list_wire M xfer N) dd
  refine Set.mem_of_eq_of_mem ?_ T
  ext a j
  simp only [Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.submatrix_apply, id, Equiv.prodAssoc_symm_apply,
    Matrix.one_apply, Corner.deltaMat, mul_assoc]

include xfer roots conj keep in
/-- **`ι = r₁(p) r₃(p) (1 ⊗ δ ⊗ δ)` is a member**, from `𝒩 ⊗ A ⊗ A` to the string `Vᵛ V Vᵛ V` with lists. -/
theorem transferIota_mem (positive : 0 < q) (N : ℕ) (r : Fin (N + 1)) :
    Corner.transferIota M (N + 1) r ∈
      (LP).currentCodeMapBank (transShores D period N) (ambShores D period N) (transCurrents D period N)
        (ambCurrents D period N) (transChart M N) (ambChart M N) := by
  have a := (LP).currentCodeMapBank_series (B := ambChart M N) (by convert amb_iso M N)
    (deltaPair_mem M xfer conj keep positive N) (junction3_mem M xfer roots conj keep positive N r)
  have b := (LP).currentCodeMapBank_series (B := ambChart M N) (by convert amb_iso M N) a
    (junction1_mem M xfer roots conj keep positive N r)
  refine Set.mem_of_eq_of_mem ?_ b
  unfold Corner.transferIota
  exact Matrix.mul_assoc _ _ _

include xfer in
/-- **The passage of the right outer code through `A = L_0` is a member** (06 Q172(d)). -/
theorem legAL_pass_mem :
    M.AL.pass true ∈ (LP).currentCodeMapBank (Fin.append (shores (outerCodeWord D period true)) (sL 0))
      (Fin.append (sL 0) (shores (outerCodeWord D period true)))
      (Fin.append (currents (outerCodeWord D period true)) (cL 0))
      (Fin.append (cL 0) (currents (outerCodeWord D period true)))
      (orderedProductChart (outerCodeChart S.charts true) (legChart D period 0))
      (orderedProductChart (legChart D period 0) (outerCodeChart S.charts true)) :=
  ChargedBase.pass_mem xfer ⟨false, 0, M.AL, leftAL_eq M⟩ true

include xfer roots in
/-- **The left multiplication by a state of the list wire is a member.** -/
theorem list_leftMul_mem (N : ℕ) (η : (OF).Tup (listR (N + 1)) → ℂ)
    (hη : (Matrix.of fun z (_ : Unit) => η z) ∈ (LP).currentCodeMapBank (shores (.empty : Word (Letter LP)))
      (shores (listWord D period N)) (currents (.empty : Word (Letter LP))) (currents (listWord D period N))
      (emptyChart q) (listChart M N)) :
    listLeft (OF) (listR (N + 1)) η ∈
      (LP).currentCodeMapBank (shores (listWord D period N)) (shores (listWord D period N))
        (currents (listWord D period N)) (currents (listWord D period N)) (listChart M N) (listChart M N) := by
  have side := (LP).currentCodeMapBank_parallel hη (list_wire M xfer N)
  have prod := (LP).currentCodeMapBank_series (B := orderedProductChart (listChart M N) (listChart M N))
    (by convert orderedProductChart_isometry _ _ (list_iso M N) (list_iso M N)) side (list_mul_mem M xfer roots N)
  have dropped := bank_emptyInputLeft_drop _ _ prod
  refine Set.mem_of_eq_of_mem ?_ dropped
  ext k' k
  rw [Matrix.submatrix_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [id, Equiv.punitProd_symm_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply,
    mul_ite, mul_one, mul_zero]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rfl

include xfer roots conj keep in
/-- **The projection `l(p) r(p)` of the transfer wire is a member** on `𝒩 ⊗ A ⊗ A`. -/
theorem transferProj_mem (positive : 0 < q) (N : ℕ) (r : Fin (N + 1)) :
    Corner.transferProj M (N + 1) r ∈
      (LP).currentCodeMapBank (transShores D period N) (transShores D period N) (transCurrents D period N)
        (transCurrents D period N) (transChart M N) (transChart M N) := by
  have w2 := (LP).currentCodeMapBank_parallel (leg_wire C positive 0) (leg_wire C positive 0)
  rw [Matrix.one_kronecker_one] at w2
  have pAA := (LP).currentCodeMapBank_successiveCarrierPassage (outerCodeChart_iso S.charts true)
    (leg_iso D period 0) (leg_iso D period 0) (legAL_pass_mem M xfer) (legAL_pass_mem M xfer)
    (leg_wire C positive 0) (leg_wire C positive 0)
  have right := list_adjRight_mem M xfer conj keep N _ (list_right_mem M xfer roots N r) (M.AL.tensor M.AL)
    (orderedProductChart_isometry _ _ (leg_iso D period 0) (leg_iso D period 0)) w2 pAA
  have left := (LP).currentCodeMapBank_parallel
    (list_leftMul_mem M xfer roots N _ (list_point_mem M xfer roots N r)) w2
  have both := (LP).currentCodeMapBank_series (B := transChart M N) (by convert trans_iso M N) right left
  exact both

include xfer roots conj keep in
/-- **`ι l(p) r(p)` is a member**: `ι` restricted to the transfer wire. -/
theorem transferIotaJ_mem (positive : 0 < q) (N : ℕ) (r : Fin (N + 1)) :
    Corner.transferIotaJ M (N + 1) r ∈
      (LP).currentCodeMapBank (transShores D period N) (ambShores D period N) (transCurrents D period N)
        (ambCurrents D period N) (transChart M N) (ambChart M N) :=
  (LP).currentCodeMapBank_series (B := transChart M N) (by convert trans_iso M N)
    (transferProj_mem M xfer roots conj keep positive N r) (transferIota_mem M xfer roots conj keep positive N r)

end SymPlGH.Paper.Section15Steps
