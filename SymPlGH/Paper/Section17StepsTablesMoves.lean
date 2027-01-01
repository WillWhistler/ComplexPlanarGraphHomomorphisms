module

public import SymPlGH.Paper.Section17StepsTablesLegs

@[expose] public section

attribute [local simp] Function.swap

/-!
# Lemma 17.14: moving, joining and closing label legs

For a structural map `f` from `k` legs to `m` legs and a map `idx : Fin k → Fin m` of positions, `f` *transports the
numbers along `idx`* (`Transports`) if it carries the legs numbered `t` to the legs numbered `t ∘ idx`; then the table
of `D (1 ⊗ f)` is the table of `D` read at `t ∘ idx` (`table_transport`). The transporting maps:

* the row of ones of all the legs (`onesM`), for the empty map of positions: `∑_v ι_j(v) = 1`;
* the copy of a leg appended at the end (`extM`): the copy product and passages of `L` through itself, which
  exchange numbered wires (Lemma 13.19(c), `exchange_iota`);
* for every map of positions, a composite of these (`relabelM`).

Closing the last leg by the vector of ones sums the table over the last position (`table_closeLast`), since
`∑_j ι_j(v) = 1_𝒩` (Lemma 13.19(b)).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section17Steps

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Paper.StepsNumbering
open scoped Matrix Kronecker ComplexOrder

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ) (s : σ) (n : ℕ)

local notation "H" => (Fin (n + 2) → F.X s)
local notation "O" => F.regularProjection s n
local notation "m" => F.regularMul s n

/-! ### Numbered wires -/

theorem iota_mul (i : Fin (n + 2)) (x y : F.X s) :
    prod F s n (iota F s n i x) (iota F s n i y) = if x = y then iota F s n i x else 0 :=
  numProd_iota F s n i x y

theorem sum_iota_numbers (full : Fintype.card (F.X s) = n + 2) (x : F.X s) :
    ∑ i, iota F s n i x = F.regularUnit s n := by
  funext k
  have h := congrFun (congrFun (F.sum_slotImage_point s n full x) k) ()
  simpa [iota, Finset.sum_apply, Matrix.sum_apply, CodeFamily.regularUnit] using h

theorem rightMulM_iota_herm (i : Fin (n + 2)) (x : F.X s) :
    (rightMulM m (iota F s n i x))ᴴ = rightMulM m (iota F s n i x) :=
  SymPlGH.Paper.NumberedWires.rightImage_hermitian F s n x i

/-- **Passing two numbered label wires through each other exchanges their numbers** (Lemma 13.19(c)):
`∑_w P(v, w) ι_j(w₂) ι_i(w₁) = ι_i(v₂) ι_j(v₁)` for the self-passage `P` of the code. -/
theorem exchange_iota (full : Fintype.card (F.X s) = n + 2) (i j : Fin (n + 2)) (v₁ v₂ : F.X s) :
    ∑ w₁, ∑ w₂, F.cross s s (v₁, v₂) (w₁, w₂) • prod F s n (iota F s n j w₂) (iota F s n i w₁) =
      prod F s n (iota F s n i v₂) (iota F s n j v₁) := by
  have h := SymPlGH.Paper.NumberedWires.numberedBeta₂_exchange F s n full i j
  have blk : ∀ (a b : Fin (n + 2)) (w : F.X s × F.X s),
      (Matrix.of fun k h => SymPlGH.Paper.NumberedWires.numberedBeta₂ F s n a b k (h, w)) =
        rightMulM m (prod F s n (iota F s n a w.1) (iota F s n b w.2)) := by
    intro a b w
    ext k h
    simp only [SymPlGH.Paper.NumberedWires.numberedBeta₂, SymPlGH.Paper.NumberedWires.slotMat, Matrix.of_apply,
      Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, rightMulM, prod, iota]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x₁ _ => ?_
    rw [Finset.sum_eq_single h]
    · simp only [ite_true, one_mul]
      congr 1
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    · intro b _ hb; simp [hb]
    · simp
  -- the identity of blocks, and its adjoint
  have hb : ∀ v : F.X s × F.X s, ∑ w : F.X s × F.X s, F.cross s s w v •
      rightMulM m (prod F s n (iota F s n i w.1) (iota F s n j w.2)) =
      rightMulM m (prod F s n (iota F s n j v.1) (iota F s n i v.2)) := by
    intro v
    have hb' : ∑ w : F.X s × F.X s, F.cross s s w v •
        (Matrix.of fun k h => SymPlGH.Paper.NumberedWires.numberedBeta₂ F s n i j k (h, w)) =
        Matrix.of fun k h => SymPlGH.Paper.NumberedWires.numberedBeta₂ F s n j i k (h, v) := ?_
    · simpa only [blk] using hb'
    ext k h'
    have e := congrFun (congrFun h k) (h', v)
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply] at e
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Fintype.sum_prod_type]
    rw [← e, Finset.sum_eq_single h' (fun c _ hc => by simp [hc]) (by simp)]
    simp only [ite_true, one_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have adj : ∀ (a b : Fin (n + 2)) (x y : F.X s),
      (rightMulM m (prod F s n (iota F s n a x) (iota F s n b y)))ᴴ =
        rightMulM m (prod F s n (iota F s n b y) (iota F s n a x)) := by
    intro a b x y
    rw [← rightMulM_mul_rightMulM, Matrix.conjTranspose_mul, rightMulM_iota_herm, rightMulM_iota_herm,
      rightMulM_mul_rightMulM]
  have e := congrArg Matrix.conjTranspose (hb (v₁, v₂))
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, adj] at e
  have opp : ∀ w : F.X s × F.X s, star (F.cross s s w (v₁, v₂)) = F.cross s s (v₁, v₂) w := by
    intro w
    have := congrFun (congrFun (F.opposite s s) (v₁, v₂)) w
    rw [this, Matrix.conjTranspose_apply]
  simp only [opp] at e
  simp only [← rightMulM_smul', ← rightMulM_sum'] at e
  have e' := eq_of_rightMulM_eq F s n (inN_sum F s n _ fun _ => inN_smul F s n _ (prod_inN F s n _ _))
    (prod_inN F s n _ _) e
  rw [← e', Fintype.sum_prod_type]

/-! ### Transporting the numbers -/

theorem sum_legsT : ∀ (k : ℕ) (t : Fin k → Fin (n + 2)), ∑ v, legsT F s n k t v = F.regularUnit s n
  | 0, _ => by simp [legsT]
  | k + 1, t => by
    simp only [legsT, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    simp only [← prod_sum_l, ← prod_sum_r, sum_legsT k, sum_iota]
    exact prod_unit F s n _ (inN_unit F s n)

/-- The row of ones of all the legs. -/
def onesM : (k : ℕ) → Matrix (Wire.unit F).Y (Lpow F s k).Y ℂ
  | 0 => 1
  | k + 1 => CodeFamily.Carrier.leftUnitorMat Unit * (onesM k ⊗ₖ CodeFamily.Carrier.onesRow (F.X s))

theorem onesM_apply : ∀ (k : ℕ) (u : Unit) (v : (Lpow F s k).Y), onesM F s k u v = 1
  | 0, u, v => by simp [onesM]
  | k + 1, u, v => by
    simp only [onesM, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, onesM_apply k,
      CodeFamily.Carrier.onesRow, CodeFamily.Carrier.leftUnitorMat, Matrix.of_apply]
    simp

theorem struct_onesM {G₀ : ∀ A B : Wire F, Matrix B.Y A.Y ℂ → Prop} :
    ∀ k : ℕ, Struct F s G₀ (Lpow F s k) (Wire.unit F) (onesM F s k)
  | 0 => Struct.id _
  | k + 1 => Struct.comp (Struct.kron (struct_onesM k) Struct.ones) (Struct.lunit _)

/-- **A structural map transports the numbers along a map of positions** `idx`: it carries the legs numbered `t` to
the legs numbered `t ∘ idx`. -/
def Transports {k l : ℕ} (f : Matrix (Lpow F s k).Y (Lpow F s l).Y ℂ) (idx : Fin k → Fin l) : Prop :=
  ∀ (t : Fin l → Fin (n + 2)) (v : (Lpow F s k).Y), ∑ w, f v w • legsT F s n l t w = legsT F s n k (t ∘ idx) v

theorem transports_onesM (k : ℕ) : Transports F s n (onesM F s k) (Fin.elim0 : Fin 0 → Fin k) := by
  intro t v
  simp only [onesM_apply, one_smul, sum_legsT]
  rfl

theorem transports_comp {k l p : ℕ} {f : Matrix (Lpow F s k).Y (Lpow F s l).Y ℂ}
    {g : Matrix (Lpow F s l).Y (Lpow F s p).Y ℂ} {idx : Fin k → Fin l} {idx' : Fin l → Fin p}
    (hf : Transports F s n f idx) (hg : Transports F s n g idx') : Transports F s n (f * g) (idx' ∘ idx) := by
  intro t v
  simp only [Matrix.mul_apply, Finset.sum_smul]
  rw [Finset.sum_comm]
  simp only [mul_smul, ← Finset.smul_sum, hg t, hf (t ∘ idx') v]
  rfl

/-- **The table of a diagram composed with a transporting map** is the table read at the transported positions. -/
theorem table_transport (e : H → ℂ) {k l : ℕ} (tD : (Wire.unit F).Y → (Lpow F s k).Y → H → ℂ)
    (hN : ∀ v, InN F s n (tD () v)) {f : Matrix (Lpow F s k).Y (Lpow F s l).Y ℂ} {idx : Fin k → Fin l}
    (hf : Transports F s n f idx) (t : Fin l → Fin (n + 2)) :
    table s n e (toMap s n tD * (O ⊗ₖ f)) t = table s n e (toMap s n tD) (t ∘ idx) := by
  rw [toMap_lift F s n f, toMap_comp, table_toMap, table_toMap]
  congr 1
  simp only [compT, liftT, Fintype.univ_unit, Finset.sum_singleton]
  have e1 : ∀ w, ∑ v, prod F s n (f v w • F.regularUnit s n) (tD () v) = ∑ v, f v w • tD () v := by
    intro w
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [prod_smul_l, prod_unit_l F s n (hN v)]
  simp only [e1, prod_sum_r, prod_smul_r]
  rw [Finset.sum_comm]
  simp only [← prod_smul_l, ← prod_sum_l, hf t]

/-! ### The constant table and the closing of the last leg -/

theorem rhoZ_one (e : H → ℂ) (he : InN F s n e) (hd : (leftMulM m e * O).trace ≠ 0) :
    rhoZ F s n e (F.regularUnit s n) = 1 := by
  rw [rhoZ, prod_unit F s n e he, div_self hd]

theorem rhoZ_sum (e : H → ℂ) {ι : Type} [Fintype ι] (x : ι → H → ℂ) :
    rhoZ F s n e (∑ i, x i) = ∑ i, rhoZ F s n e (x i) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have := rhoZ_smul F s n e 0 0
    simpa using this
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, rhoZ_add, ih]

/-- The vector of ones put at the last leg. -/
def closeM (k : ℕ) : Matrix (Lpow F s (k + 1)).Y (Lpow F s k).Y ℂ :=
  ((1 : Matrix (Lpow F s k).Y (Lpow F s k).Y ℂ) ⊗ₖ (CodeFamily.Carrier.onesRow (F.X s))ᴴ) *
    (CodeFamily.Carrier.rightUnitorMat (Lpow F s k).Y)ᴴ

theorem closeM_apply (k : ℕ) (v : (Lpow F s k).Y) (x : F.X s) (w : (Lpow F s k).Y) :
    closeM F s k (v, x) w = if v = w then 1 else 0 := by
  simp only [closeM, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
    Matrix.conjTranspose_apply, CodeFamily.Carrier.onesRow, CodeFamily.Carrier.rightUnitorMat, Matrix.of_apply]
  split_ifs with h <;> simp [h]

theorem struct_closeM {G₀ : ∀ A B : Wire F, Matrix B.Y A.Y ℂ → Prop} (k : ℕ) :
    Struct F s G₀ (Lpow F s k) (Lpow F s (k + 1)) (closeM F s k) :=
  Struct.comp (Struct.adj (Struct.runit _)) (Struct.kron (Struct.id _) (Struct.adj Struct.ones))

/-- **Closing the last leg by the vector of ones sums the table over the last position** (Lemma 13.19(b)). -/
theorem table_closeLast (full : Fintype.card (F.X s) = n + 2) (e : H → ℂ) {k : ℕ}
    (tD : (Wire.unit F).Y → (Lpow F s (k + 1)).Y → H → ℂ) (hN : ∀ v, InN F s n (tD () v))
    (t : Fin k → Fin (n + 2)) :
    table s n e (toMap s n tD * (O ⊗ₖ closeM F s k)) t = ∑ c, table s n e (toMap s n tD) (Fin.snoc t c) := by
  rw [toMap_lift F s n (closeM F s k), toMap_comp, table_toMap]
  simp only [table_toMap, ← rhoZ_sum]
  congr 1
  simp only [compT, liftT, Finset.sum_singleton, Fintype.sum_prod_type, legsT, Fin.init_snoc, Fin.snoc_last]
  calc ∑ w, prod F s n (legsT F s n k t w) (∑ v, ∑ x, prod F s n (closeM F s k (v, x) w • F.regularUnit s n)
        (tD () (v, x)))
      = ∑ w, ∑ x, prod F s n (legsT F s n k t w) (tD () (w, x)) := by
        refine Finset.sum_congr rfl fun w _ => ?_
        simp only [closeM_apply F s k]
        rw [Finset.sum_eq_single w]
        · simp only [ite_true, one_smul, prod_sum_r]
          exact Finset.sum_congr rfl fun x _ => by rw [prod_unit_l F s n (hN _)]
        · intro b _ hb
          simp [hb, prod_zero_l]
        · simp
    _ = ∑ w, ∑ x, ∑ c, prod F s n (prod F s n (iota F s n c x) (legsT F s n k t w)) (tD () (w, x)) := by
        refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun x _ => ?_
        rw [← prod_sum_l, ← prod_sum_l, sum_iota_numbers F s n full, prod_unit_l F s n (legsT_inN F s n _ _ _)]
    _ = _ := by
        rw [sum3_rev]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm


/-! ### The copy of a leg appended at the end -/

/-- The positions of the copy of the leg `p` appended at the end. -/
def extIdx {q : ℕ} (p : Fin q) : Fin (q + 1) → Fin q := Fin.snoc (α := fun _ => Fin q) id p

theorem legsT_ext {q : ℕ} (p : Fin q) (t : Fin q → Fin (n + 2)) (w : (Lpow F s q).Y) (x : F.X s) :
    legsT F s n (q + 1) (t ∘ extIdx p) (w, x) = prod F s n (iota F s n (t p) x) (legsT F s n q t w) := by
  have h1 : Fin.init (t ∘ extIdx p) = t := by
    funext i; simp [Fin.init, extIdx]
  have h2 : (t ∘ extIdx p) (Fin.last q) = t p := by simp [extIdx]
  simp only [legsT, h1, h2]

/-- The copy of the last leg: `(1 ⊗ Δ)` followed by the associator. -/
def extLast (q : ℕ) : Matrix (Lpow F s (q + 2)).Y (Lpow F s (q + 1)).Y ℂ :=
  CodeFamily.Carrier.assocMat (Lpow F s q).Y (F.X s) (F.X s) *
    ((1 : Matrix (Lpow F s q).Y (Lpow F s q).Y ℂ) ⊗ₖ (SymPlGH.Record.Direct.copyProduct (F.X s))ᴴ)

theorem extLast_apply (q : ℕ) (w' : (Lpow F s q).Y) (x₁ x₂ : F.X s) (w : (Lpow F s q).Y) (y : F.X s) :
    extLast F s q ((w', x₁), x₂) (w, y) = if w' = w ∧ x₁ = y ∧ x₂ = y then 1 else 0 := by
  rw [extLast, CodeFamily.Carrier.assocMat_mul_apply]
  simp only [kroneckerMap_apply, Matrix.one_apply, Matrix.conjTranspose_apply,
    SymPlGH.Record.Direct.copyProduct]
  by_cases h : w' = w <;> simp [h]

/-- The exchange of the last two legs by the self-passage of the code. -/
def swapM (q : ℕ) : Matrix (Lpow F s (q + 2)).Y (Lpow F s (q + 2)).Y ℂ :=
  CodeFamily.Carrier.assocMat (Lpow F s q).Y (F.X s) (F.X s) *
    ((1 : Matrix (Lpow F s q).Y (Lpow F s q).Y ℂ) ⊗ₖ F.cross s s) *
      (CodeFamily.Carrier.assocMat (Lpow F s q).Y (F.X s) (F.X s))ᴴ

theorem swapM_apply (q : ℕ) (w₃ : (Lpow F s q).Y) (y₁ y₂ : F.X s) (w₂ : (Lpow F s q).Y) (x₁ x₂ : F.X s) :
    swapM F s q ((w₃, y₁), y₂) ((w₂, x₁), x₂) = if w₃ = w₂ then F.cross s s (y₁, y₂) (x₁, x₂) else 0 := by
  rw [swapM, Matrix.mul_assoc, CodeFamily.Carrier.assocMat_mul_apply, Matrix.mul_apply, Finset.sum_eq_single (w₂, (x₁, x₂))]
  · simp only [kroneckerMap_apply, Matrix.one_apply, Matrix.conjTranspose_apply, CodeFamily.Carrier.assocMat,
      Matrix.of_apply]
    by_cases h : w₃ = w₂ <;> simp [h]
  · rintro ⟨w, ⟨a, b⟩⟩ _ hne
    simp only [Matrix.conjTranspose_apply, CodeFamily.Carrier.assocMat, Matrix.of_apply]
    split_ifs with hh
    · obtain ⟨h1, h2, h3⟩ := hh
      exact absurd (by subst h1; subst h2; subst h3; rfl) hne
    · simp
  · simp

/-- **The copy of the leg `p` appended at the end** of `q` legs. -/
def extM : (q : ℕ) → Fin q → Matrix (Lpow F s (q + 1)).Y (Lpow F s q).Y ℂ
  | 0, p => p.elim0
  | q + 1, p =>
    if h : p = Fin.last q then extLast F s q
    else swapM F s q * (extM q (p.castPred h) ⊗ₖ (1 : Matrix (F.X s) (F.X s) ℂ))

theorem struct_extM {G₀ : ∀ A B : Wire F, Matrix B.Y A.Y ℂ → Prop} :
    ∀ (q : ℕ) (p : Fin q), Struct F s G₀ (Lpow F s q) (Lpow F s (q + 1)) (extM F s q p)
  | 0, p => p.elim0
  | q + 1, p => by
    unfold extM
    split_ifs with h
    · exact Struct.comp (Struct.kron (Struct.id _) (Struct.adj Struct.merge)) (Struct.assoc _ _ _)
    · exact Struct.comp (Struct.kron (struct_extM q _) (Struct.id _))
        (Struct.comp (Struct.adj (Struct.assoc _ _ _)) (Struct.comp (Struct.kron (Struct.id _) Struct.cross)
          (Struct.assoc _ _ _)))

/-- **The copy of a leg transports the numbers** along `extIdx p`. -/
theorem transports_extM (full : Fintype.card (F.X s) = n + 2) :
    ∀ (q : ℕ) (p : Fin q), Transports F s n (extM F s q p) (extIdx p)
  | 0, p => p.elim0
  | q + 1, p => by
    intro t v
    obtain ⟨w', x⟩ := v
    rw [legsT_ext]
    unfold extM
    split_ifs with h
    · subst h
      obtain ⟨w'', x₁⟩ := w'
      simp only [Fintype.sum_prod_type, extLast_apply F s q, legsT]
      rw [Finset.sum_eq_single w'']
      · rw [Finset.sum_eq_single x₁]
        · simp only [true_and, ite_smul, one_smul, zero_smul]
          rw [← prod_assoc, iota_mul]
          by_cases hx : x = x₁
          · subst hx; simp
          · simp [hx, Ne.symm hx, prod_zero_l]
        · intro b _ hb; simp [Ne.symm hb]
        · simp
      · intro b _ hb
        refine Finset.sum_eq_zero fun y _ => ?_
        simp [Ne.symm hb]
      · simp
    · obtain ⟨w₃, y₁⟩ := w'
      have hp : Fin.castSucc (p.castPred h) = p := Fin.castSucc_castPred p h
      have ent : ∀ (w : (Lpow F s q).Y) (x₀ : F.X s),
          (swapM F s q * (extM F s q (p.castPred h) ⊗ₖ (1 : Matrix (F.X s) (F.X s) ℂ))) ((w₃, y₁), x) (w, x₀) =
            ∑ xc, F.cross s s (y₁, x) (xc, x₀) * extM F s q (p.castPred h) (w₃, xc) w := by
        intro w x₀
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_eq_single w₃]
        · refine Finset.sum_congr rfl fun xc _ => ?_
          rw [Finset.sum_eq_single x₀]
          · simp [swapM_apply F s q, kroneckerMap_apply]
          · intro b _ hb; simp [kroneckerMap_apply, Matrix.one_apply, hb]
          · simp
        · intro b _ hb
          refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => ?_
          simp [swapM_apply F s q, Ne.symm hb]
        · simp
      have ih := transports_extM full q (p.castPred h) (Fin.init t)
      simp only [Fintype.sum_prod_type, ent, legsT]
      calc ∑ w, ∑ x₀, (∑ xc, F.cross s s (y₁, x) (xc, x₀) * extM F s q (p.castPred h) (w₃, xc) w) •
            prod F s n (iota F s n (t (Fin.last q)) x₀) (legsT F s n q (Fin.init t) w)
          = ∑ xc, ∑ x₀, F.cross s s (y₁, x) (xc, x₀) • prod F s n (iota F s n (t (Fin.last q)) x₀)
              (∑ w, extM F s q (p.castPred h) (w₃, xc) w • legsT F s n q (Fin.init t) w) := by
            simp only [Finset.sum_smul, prod_sum_r, prod_smul_r, Finset.smul_sum, mul_smul]
            rw [sum3_rev]
        _ = ∑ xc, ∑ x₀, F.cross s s (y₁, x) (xc, x₀) • prod F s n (prod F s n (iota F s n (t (Fin.last q)) x₀)
              (iota F s n (t p) xc)) (legsT F s n q (Fin.init t) w₃) := by
            refine Finset.sum_congr rfl fun xc _ => Finset.sum_congr rfl fun x₀ _ => ?_
            rw [ih (w₃, xc), legsT_ext, prod_assoc]
            simp only [Fin.init, hp]
        _ = prod F s n (∑ xc, ∑ x₀, F.cross s s (y₁, x) (xc, x₀) • prod F s n (iota F s n (t (Fin.last q)) x₀)
              (iota F s n (t p) xc)) (legsT F s n q (Fin.init t) w₃) := by
            simp only [prod_sum_l, prod_smul_l]
        _ = _ := by
            rw [exchange_iota F s n full (t p) (t (Fin.last q)) y₁ x, prod_assoc]

/-! ### Every map of positions -/

/-- **The relabelling of the legs along a map of positions** `idx : Fin k → Fin q`: the legs of the diagram are
copies of the legs `idx j`, made by the copies and passages above; unused legs end in the vector of ones. -/
def relabelM (q : ℕ) : (k : ℕ) → (Fin k → Fin q) → Matrix (Lpow F s k).Y (Lpow F s q).Y ℂ
  | 0, _ => onesM F s q
  | k + 1, idx => (relabelM q k (Fin.init idx) ⊗ₖ (1 : Matrix (F.X s) (F.X s) ℂ)) * extM F s q (idx (Fin.last k))

theorem struct_relabelM {G₀ : ∀ A B : Wire F, Matrix B.Y A.Y ℂ → Prop} (q : ℕ) :
    ∀ (k : ℕ) (idx : Fin k → Fin q), Struct F s G₀ (Lpow F s q) (Lpow F s k) (relabelM F s q k idx)
  | 0, _ => struct_onesM F s q
  | k + 1, idx => Struct.comp (struct_extM F s q _) (Struct.kron (struct_relabelM q k _) (Struct.id _))

theorem transports_relabelM (full : Fintype.card (F.X s) = n + 2) (q : ℕ) :
    ∀ (k : ℕ) (idx : Fin k → Fin q), Transports F s n (relabelM F s q k idx) idx
  | 0, idx => by
    have : idx = Fin.elim0 := funext fun i => i.elim0
    subst this
    exact transports_onesM F s n q
  | k + 1, idx => by
    intro t v
    obtain ⟨v, x⟩ := v
    have hE := transports_extM F s n full q (idx (Fin.last k)) t
    have ih := transports_relabelM full q k (Fin.init idx) t v
    have ent : ∀ w, relabelM F s q (k + 1) idx (v, x) w =
        ∑ w', relabelM F s q k (Fin.init idx) v w' * extM F s q (idx (Fin.last k)) (w', x) w := by
      intro w
      simp only [relabelM, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
        mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    calc ∑ w, relabelM F s q (k + 1) idx (v, x) w • legsT F s n q t w
        = ∑ w', relabelM F s q k (Fin.init idx) v w' •
            ∑ w, extM F s q (idx (Fin.last k)) (w', x) w • legsT F s n q t w := by
          simp only [ent, Finset.sum_smul, Finset.smul_sum, mul_smul]
          exact Finset.sum_comm
      _ = ∑ w', relabelM F s q k (Fin.init idx) v w' •
            prod F s n (iota F s n (t (idx (Fin.last k))) x) (legsT F s n q t w') := by
          refine Finset.sum_congr rfl fun w' _ => ?_
          rw [hE (w', x), legsT_ext]
      _ = prod F s n (iota F s n (t (idx (Fin.last k))) x) (legsT F s n k (t ∘ Fin.init idx) v) := by
          rw [← ih]
          simp only [prod_sum_r, prod_smul_r]
      _ = _ := rfl

/-! ### Reassociation -/

/-- The reassociation of `b + a` legs as `b` legs tensor `a` legs. -/
def reassocM (b : ℕ) : (a : ℕ) → Matrix ((Lpow F s b).tensor (Lpow F s a)).Y (Lpow F s (b + a)).Y ℂ
  | 0 => (CodeFamily.Carrier.rightUnitorMat (Lpow F s b).Y)ᴴ
  | a + 1 => (CodeFamily.Carrier.assocMat (Lpow F s b).Y (Lpow F s a).Y (F.X s))ᴴ *
      (reassocM b a ⊗ₖ (1 : Matrix (F.X s) (F.X s) ℂ))

theorem struct_reassocM {G₀ : ∀ A B : Wire F, Matrix B.Y A.Y ℂ → Prop} (b : ℕ) :
    ∀ a : ℕ, Struct F s G₀ (Lpow F s (b + a)) ((Lpow F s b).tensor (Lpow F s a)) (reassocM F s b a)
  | 0 => Struct.adj (Struct.runit _)
  | a + 1 => Struct.comp (Struct.kron (struct_reassocM b a) (Struct.id _)) (Struct.adj (Struct.assoc _ _ _))

theorem reassocM_law (b : ℕ) : ∀ (a : ℕ) (u : Fin (b + a) → Fin (n + 2)) (v₁ : (Lpow F s b).Y)
    (v₂ : (Lpow F s a).Y),
    ∑ w, reassocM F s b a (v₁, v₂) w • legsT F s n (b + a) u w =
      prod F s n (legsT F s n a (u ∘ Fin.natAdd b) v₂) (legsT F s n b (u ∘ Fin.castAdd a) v₁)
  | 0, u, v₁, v₂ => by
    refine (Finset.sum_eq_single v₁ (fun w _ hw => ?_) (by simp)).trans ?_
    · simp [reassocM, Matrix.conjTranspose_apply, CodeFamily.Carrier.rightUnitorMat, Ne.symm hw]
    · simp only [reassocM, Matrix.conjTranspose_apply, CodeFamily.Carrier.rightUnitorMat, Matrix.of_apply,
        ite_true, star_one, one_smul, legsT]
      rw [prod_unit_l F s n (legsT_inN F s n _ _ _)]
      rfl
  | a + 1, u, v₁, v₂ => by
    obtain ⟨v₂, y⟩ := v₂
    have ih := reassocM_law b a (Fin.init u) v₁ v₂
    have e : ∀ (w : (Lpow F s (b + a)).Y) (x : F.X s),
        reassocM F s b (a + 1) (v₁, (v₂, y)) (w, x) = if x = y then reassocM F s b a (v₁, v₂) w else 0 := by
      intro w x
      simp only [reassocM, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply,
        CodeFamily.Carrier.assocMat, Matrix.of_apply, kroneckerMap_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single v₁, Finset.sum_eq_single v₂, Finset.sum_eq_single y]
      · by_cases hx : x = y
        · subst hx; simp
        · simp [hx, Ne.symm hx]
      all_goals first
        | (intro c _ hc; simp [hc, Ne.symm hc])
        | simp
    simp only [Fintype.sum_prod_type, e, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp only [legsT]
    have h1 : (u ∘ Fin.natAdd b) (Fin.last a) = u (Fin.last (b + a)) := by
      simp only [Function.comp_apply, Fin.natAdd_last]
    have h2 : Fin.init (u ∘ Fin.natAdd b) = Fin.init u ∘ Fin.natAdd b := by
      funext i; simp only [Fin.init, Function.comp_apply]; congr 1
    have h3 : u ∘ Fin.castAdd (a + 1) = Fin.init u ∘ Fin.castAdd a := by
      funext i; simp only [Fin.init, Function.comp_apply]; congr 1
    rw [h1, h2, h3, prod_assoc, ← ih]
    simp only [prod_sum_r, prod_smul_r]
    rfl

end SymPlGH.Paper.Section17Steps
