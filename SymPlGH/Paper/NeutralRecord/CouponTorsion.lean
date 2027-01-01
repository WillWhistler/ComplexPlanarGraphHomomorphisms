module

public import SymPlGH.Hardness.Ordinary.CouponTables
public import SymPlGH.Evaluation.Parity.SortedFRT
public import SymPlGH.Paper.NeutralRecord.RecordAlgebra
public import SymPlGH.Paper.NeutralRecord.CouponChain
public import SymPlGH.Paper.NeutralRecord.CouponTables

/-!
# Torsion of the tag tables along partial sums (Section 38)

On compiler data at neutral terminals (`NeutralCompilerData`, Lemma 38.3).

See Section 38. The partial sums of the tag
tables are `Tr(T_Σ^j · T-word(x))`, `T_Σ = Σ_t T_t` (`partialTable_neutral`). Their
cycles of coupons are approximable (`tableValue_mem_neutral`); their `F`-readings are
lifts of tensors on outer labels (`tableValueO_neutral`), members of the calculus on
outer wires, encoding the partial table on words of live tags.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary

open SymPlGH.Assembly SymPlGH.FiniteType PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open CompilerFactorization Residual
open scoped BigOperators ComplexConjugate Classical

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}
  {C : SeparatedChart P L X} {M : Matrix (Fin L.order) (Fin L.order) P.field.K} {r : ℝ}
  (D : NeutralCompilerData C M r) {t₀ : ℕ} (enc : D.F.Tag → Fin t₀ → Fin C.h)

/-- The sum of all tag matrices. -/
def tagSum_neutral : Matrix (Fin L.order) (Fin L.order) D.F.K' := ∑ t, couponTagMatrix_neutral D t

/-- The partial table `Tr(T_Σ^j · T-word(x))`. -/
def partialTable_neutral (j k : ℕ) (x : Fin k → D.F.Tag) : D.F.K' :=
  Matrix.trace (tagSum_neutral D ^ j * wordProd (couponTagMatrix_neutral D) k x)

/-- The word product of a concatenated word is the product of the word products. -/
theorem wordProd_append_neutral {j : ℕ} (s : Fin j → D.F.Tag) :
    ∀ (k : ℕ) (x : Fin k → D.F.Tag), wordProd (couponTagMatrix_neutral D) (j + k) (Fin.append s x) =
      wordProd (couponTagMatrix_neutral D) j s * wordProd (couponTagMatrix_neutral D) k x
  | 0, x => by
    have e : Fin.append s x = s := funext fun i => Fin.append_left s x i
    simp only [wordProd, mul_one]
    exact congrArg (wordProd (couponTagMatrix_neutral D) j) e
  | k + 1, x => by
    show wordProd (couponTagMatrix_neutral D) (j + k + 1) (Fin.append (m := j) (n := k + 1) s x) = _
    simp only [wordProd]
    rw [append_castSucc_neutral, append_last_neutral, wordProd_append_neutral s k, Matrix.mul_assoc]

/-- The word product of a word with first letter `a` is the tag matrix of `a` times the product of
    the rest. -/
theorem wordProd_cons_neutral : ∀ (k : ℕ) (a : D.F.Tag) (x : Fin k → D.F.Tag),
    wordProd (couponTagMatrix_neutral D) (k + 1) (Fin.cons a x) =
      couponTagMatrix_neutral D a * wordProd (couponTagMatrix_neutral D) k x
  | 0, a, x => by simp [wordProd]
  | k + 1, a, x => by
    have e : (fun t : Fin (k + 1) => (Fin.cons a x : Fin (k + 2) → D.F.Tag) (Fin.castSucc t)) =
        Fin.cons a (fun t => x (Fin.castSucc t)) := by
      funext t
      refine Fin.cases ?_ (fun i => ?_) t
      · rfl
      · simp [Fin.cons_succ]
    have hl : (Fin.cons a x : Fin (k + 2) → D.F.Tag) (Fin.last (k + 1)) = x (Fin.last k) := by
      rw [show (Fin.last (k + 1)) = (Fin.last k).succ from rfl, Fin.cons_succ]
    have h1 : wordProd (couponTagMatrix_neutral D) (k + 1 + 1) (Fin.cons a x) =
        wordProd (couponTagMatrix_neutral D) (k + 1) (fun t => (Fin.cons a x : Fin (k + 2) → D.F.Tag) t.castSucc) *
          couponTagMatrix_neutral D ((Fin.cons a x : Fin (k + 2) → D.F.Tag) (Fin.last (k + 1))) := rfl
    have h2 : wordProd (couponTagMatrix_neutral D) (k + 1) x =
        wordProd (couponTagMatrix_neutral D) k (fun t => x t.castSucc) * couponTagMatrix_neutral D (x (Fin.last k)) := rfl
    rw [h1, e, wordProd_cons_neutral k a, hl, h2, Matrix.mul_assoc]

/-- Summing the traces of the prefixed words gives the partial table. -/
theorem sum_trace_append_neutral (j k : ℕ) (x : Fin k → D.F.Tag) :
    ∑ s : Fin j → D.F.Tag, Matrix.trace (wordProd (couponTagMatrix_neutral D) (j + k) (Fin.append s x)) =
      partialTable_neutral D j k x := by
  simp only [wordProd_append_neutral, partialTable_neutral, tagSum_neutral, sum_pow_eq, Finset.sum_mul, Matrix.trace_sum]

/-- Summing the partial table over the first tag moves it into the prefix. -/
theorem partialTable_succ_neutral (j k : ℕ) (x : Fin k → D.F.Tag) :
    ∑ a, partialTable_neutral D j (k + 1) (Fin.cons a x) = partialTable_neutral D (j + 1) k x := by
  simp only [partialTable_neutral, wordProd_cons_neutral, ← Matrix.trace_sum, ← Finset.mul_sum, pow_succ, tagSum_neutral,
    Matrix.mul_assoc]
  rw [← Finset.sum_mul]

/-- The list of outer labels encoding a tag word, the newest block first. -/
def encList_neutral : (k : ℕ) → (Fin k → D.F.Tag) → List (Fin C.h)
  | 0, _ => []
  | k + 1, x => List.ofFn (enc (x (Fin.last k))) ++ encList_neutral k (fun i => x (Fin.castSucc i))

/-- The encoding list of a word of length `k` has length `k t₀`. -/
theorem length_encList_neutral : ∀ (k : ℕ) (x : Fin k → D.F.Tag), (encList_neutral D enc k x).length = k * t₀
  | 0, _ => by simp [encList_neutral]
  | k + 1, x => by simp [encList_neutral, length_encList_neutral k]; ring

/-- A list matches the blocks of a word exactly when its outer classes are the encoding list. -/
theorem matchBlocks_iff_encList_neutral : ∀ (k : ℕ) (x : Fin k → D.F.Tag) (Z : List (Fin L.order)),
    Z.length = k * t₀ → (MatchBlocks_neutral D enc k x Z ↔ Z.map (outerOf_neutral (C := C)) = encList_neutral D enc k x)
  | 0, x, Z, hZ => by
    simp only [MatchBlocks_neutral, encList_neutral, List.map_eq_nil_iff]
  | k + 1, x, Z, hZ => by
    have hk : t₀ ≤ Z.length := by rw [hZ]; nlinarith
    simp only [MatchBlocks_neutral, encList_neutral]
    rw [matchBlocks_iff_encList_neutral k _ _ (by simp [hZ]; ring_nf; omega)]
    conv_lhs => rw [show (List.take t₀ Z).map (outerOf_neutral (C := C)) = (Z.map (outerOf_neutral (C := C))).take t₀ by
      rw [List.map_take], show (List.drop t₀ Z).map (outerOf_neutral (C := C)) = (Z.map (outerOf_neutral (C := C))).drop t₀ by
      rw [List.map_drop]]
    constructor
    · rintro ⟨h1, h2⟩
      rw [← List.take_append_drop t₀ (Z.map (outerOf_neutral (C := C))), ← h1, ← h2]
    · intro h
      have hl : (List.ofFn (enc (x (Fin.last k)))).length = t₀ := List.length_ofFn
      rw [h, List.take_left' hl, List.drop_left' hl]
      exact ⟨rfl, rfl⟩

/-- The partial table on outer labels. -/
def tableValueO_neutral (j k : ℕ) (o : List (Fin C.h)) : ℂ :=
  ∑ x : Fin k → D.F.Tag, (if o = encList_neutral D enc k x then (1 : ℂ) else 0) *
    ((outerCount_neutral C : ℂ) ^ (j * t₀) * D.F.φ (partialTable_neutral D j k x))

/-- The table value on a list depends only on the outer classes of its entries. -/
theorem tableValue_eq_neutral (j k : ℕ) (Z : List (Fin L.order)) (hZ : Z.length = k * t₀) :
    tableValue_neutral D enc j k Z = tableValueO_neutral D enc j k (Z.map (outerOf_neutral (C := C))) := by
  unfold tableValue_neutral tableValueO_neutral
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [sum_trace_append_neutral]
  by_cases h : Z.map (outerOf_neutral (C := C)) = encList_neutral D enc k x
  · have h' := (matchBlocks_iff_encList_neutral D enc k x Z hZ).mpr h
    simp only [h, h', ↓reduceIte]
  · have h' : ¬ MatchBlocks_neutral D enc k x Z := fun h' => h ((matchBlocks_iff_encList_neutral D enc k x Z hZ).mp h')
    simp only [h, h', ↓reduceIte]

/-- Every table value lies in the range of the embedding. -/
theorem tableValue_range_neutral (j k : ℕ) (Z : List (Fin L.order)) :
    tableValue_neutral D enc j k Z ∈ Set.range D.F.φ := by
  have : tableValue_neutral D enc j k Z ∈ D.F.φ.range := by
    unfold tableValue_neutral
    refine D.F.φ.range.sum_mem fun x _ => D.F.φ.range.mul_mem ?_ (D.F.φ.range.mul_mem ?_ ⟨_, rfl⟩)
    · split_ifs
      · exact D.F.φ.range.one_mem
      · exact D.F.φ.range.zero_mem
    · exact D.F.φ.range.pow_mem (natCast_mem D.F.φ.range _) _
  obtain ⟨y, hy⟩ := this
  exact ⟨y, hy⟩

/-- **The `F`-reading of a partial table** is the lift of its table on outer
labels times `(h 2^e)` per slot. -/
theorem compressF_tableValue_neutral (j k : ℕ) (l : List (Fin C.h × Fin C.s)) (hl : l.length = k * t₀) :
    compressF C (fun u : Fin (k * t₀) → Fin L.order => tableValue_neutral D enc j k (List.ofFn u)) l =
      ((C.h * 2 ^ C.e : ℕ) : ℂ) ^ (k * t₀) * tableValueO_neutral D enc j k (l.map Prod.fst) := by
  unfold compressF
  rw [dite_eq_left hl]
  have key : ∀ u : Fin (k * t₀) → Fin L.order,
      (∏ i, if fClass C (u i) = l.get (Fin.cast hl.symm i) then (1 : ℂ) else 0) *
          tableValue_neutral D enc j k (List.ofFn u) =
        (∏ i, if fClass C (u i) = l.get (Fin.cast hl.symm i) then (1 : ℂ) else 0) *
          tableValueO_neutral D enc j k (l.map Prod.fst) := by
    intro u
    by_cases h : ∀ i, fClass C (u i) = l.get (Fin.cast hl.symm i)
    · rw [tableValue_eq_neutral D enc j k _ (by simp)]
      congr 2
      apply List.ext_get (by simp [hl])
      intro n h1 h2
      simp only [List.get_eq_getElem, List.getElem_map, List.getElem_ofFn]
      have := congrArg Prod.fst (h ⟨n, by simpa using h1⟩)
      simpa [fClass, outerOf_neutral] using this
    · obtain ⟨i, hi⟩ := not_forall.mp h
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp only [hi, ↓reduceIte]), zero_mul, zero_mul]
  simp only [key, ← Finset.sum_mul]
  rw [← Fintype.prod_sum (fun i c => if fClass C c = l.get (Fin.cast hl.symm i) then (1 : ℂ) else 0)]
  congr 1
  have hf : ∀ i : Fin (k * t₀), (∑ c : Fin L.order,
      if fClass C c = l.get (Fin.cast hl.symm i) then (1 : ℂ) else 0) = ((C.h * 2 ^ C.e : ℕ) : ℂ) := by
    intro i
    rw [Finset.sum_boole, card_fClass_fibre]
  simp only [hf, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-! ### Dead tags and the encoding of live words -/

/-- The tag matrix of a dead tag is zero. -/
theorem couponTagMatrix_dead_neutral {t : D.F.Tag} (h : D.F.G t = 0) : couponTagMatrix_neutral D t = 0 := by
  unfold couponTagMatrix_neutral
  rw [h]
  have : Matrix.kroneckerMap (· * ·) (D.F.R t) (0 : Matrix (Cube C.e) (Cube C.e) D.F.K') = 0 := by
    ext a b; simp [Matrix.kroneckerMap_apply]
  rw [this, Matrix.mul_zero, Matrix.zero_mul]

/-- A word containing a dead tag has zero word product. -/
theorem wordProd_dead_neutral : ∀ (k : ℕ) (x : Fin k → D.F.Tag), (∃ i, D.F.G (x i) = 0) →
    wordProd (couponTagMatrix_neutral D) k x = 0
  | 0, _, ⟨i, _⟩ => i.elim0
  | k + 1, x, ⟨i, hi⟩ => by
    show wordProd (couponTagMatrix_neutral D) k (fun t => x t.castSucc) * couponTagMatrix_neutral D (x (Fin.last k)) = 0
    by_cases hl : i = Fin.last k
    · rw [hl] at hi
      rw [couponTagMatrix_dead_neutral D hi, Matrix.mul_zero]
    · have hi' : i = (Fin.castPred i hl).castSucc := (Fin.castSucc_castPred i hl).symm
      rw [wordProd_dead_neutral k _ ⟨Fin.castPred i hl, by rw [← hi']; exact hi⟩, Matrix.zero_mul]

/-- A word containing a dead tag has zero partial table. -/
theorem partialTable_dead_neutral (j k : ℕ) (x : Fin k → D.F.Tag) (h : ∃ i, D.F.G (x i) = 0) :
    partialTable_neutral D j k x = 0 := by
  rw [partialTable_neutral, wordProd_dead_neutral D k x h, Matrix.mul_zero, Matrix.trace_zero]

/-- On live words, the encoding list is injective. -/
theorem encList_inj_neutral (enc_inj : ∀ t t', D.F.G t ≠ 0 → D.F.G t' ≠ 0 → enc t = enc t' → t = t') :
    ∀ (k : ℕ) (x y : Fin k → D.F.Tag), (∀ i, D.F.G (x i) ≠ 0) → (∀ i, D.F.G (y i) ≠ 0) →
      encList_neutral D enc k x = encList_neutral D enc k y → x = y
  | 0, x, y, _, _, _ => funext fun i => i.elim0
  | k + 1, x, y, hx, hy, h => by
    simp only [encList_neutral] at h
    obtain ⟨h1, h2⟩ := List.append_inj h (by simp)
    have hl : x (Fin.last k) = y (Fin.last k) :=
      enc_inj _ _ (hx _) (hy _) (List.ofFn_injective h1)
    have hr := encList_inj_neutral enc_inj k _ _ (fun i => hx _) (fun i => hy _) h2
    funext i
    by_cases hi : i = Fin.last k
    · rw [hi, hl]
    · rw [← Fin.castSucc_castPred i hi]
      exact congrFun hr _

/-! ### Torsion -/

/-- The live tag words. -/
abbrev LiveWord_neutral (k : ℕ) := {x : Fin k → D.F.Tag // ∀ i, D.F.G (x i) ≠ 0}

/-- The encoding of a live word as outer labels of the tag slots. -/
def encWord_neutral (k : ℕ) (x : LiveWord_neutral D k) : Fin (k * t₀) → Fin C.h :=
  fun i => (encList_neutral D enc k x.1).get (Fin.cast (length_encList_neutral D enc k x.1).symm i)

/-- The list of the encoded word is the encoding list. -/
theorem ofFn_encWord_neutral (k : ℕ) (x : LiveWord_neutral D k) : List.ofFn (encWord_neutral D enc k x) = encList_neutral D enc k x.1 := by
  apply List.ext_get (by simp [length_encList_neutral])
  intro n h1 h2
  simp [encWord_neutral]

/-- The word encoding is injective on live words. -/
theorem encWord_injective_neutral (enc_inj : ∀ t t', D.F.G t ≠ 0 → D.F.G t' ≠ 0 → enc t = enc t' → t = t')
    (k : ℕ) : Function.Injective (encWord_neutral D enc k) := by
  intro x y h
  have := congrArg List.ofFn h
  rw [ofFn_encWord_neutral, ofFn_encWord_neutral] at this
  exact Subtype.ext (encList_inj_neutral D enc enc_inj k _ _ x.2 y.2 this)

/-- The table value on outer labels is the placement of the partial table along the word encoding. -/
theorem tableValueO_place_neutral (enc_inj : ∀ t t', D.F.G t ≠ 0 → D.F.G t' ≠ 0 → enc t = enc t' → t = t')
    (j k : ℕ) (a : Fin (k * t₀) → Fin C.h) :
    tableValueO_neutral D enc j k (List.ofFn a) = (outerCount_neutral C : ℂ) ^ (j * t₀) *
      placeAlong (encWord_neutral D enc k) (fun x => D.F.φ (partialTable_neutral D j k x.1)) a := by
  unfold tableValueO_neutral
  simp only [placeAlong, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs with hex
  · obtain ⟨hx0⟩ := (⟨Classical.choose_spec hex⟩ : Nonempty (encWord_neutral D enc k (Classical.choose hex) = a))
    set x0 := Classical.choose hex
    rw [Finset.sum_eq_single x0.1]
    · rw [← hx0, ofFn_encWord_neutral]; simp
    · intro x _ hx
      by_cases hl : ∀ i, D.F.G (x i) ≠ 0
      · have : List.ofFn a ≠ encList_neutral D enc k x := by
          intro he
          apply hx
          have := encWord_injective_neutral D enc enc_inj k (a₁ := ⟨x, hl⟩) (a₂ := x0)
            (by rw [hx0]; apply List.ofFn_injective; rw [ofFn_encWord_neutral]; exact he.symm)
          exact congrArg Subtype.val this
        simp [this]
      · push Not at hl
        rw [partialTable_dead_neutral D j k x hl]; simp
    · simp
  · rw [mul_zero]
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hl : ∀ i, D.F.G (x i) ≠ 0
    · have : List.ofFn a ≠ encList_neutral D enc k x := by
        intro he
        exact hex ⟨⟨x, hl⟩, List.ofFn_injective (by rw [ofFn_encWord_neutral]; exact he.symm)⟩
      simp [this]
    · push Not at hl
      rw [partialTable_dead_neutral D j k x hl]; simp

variable {coupon : (Fin (2 + t₀) → Fin L.order) → ℂ}

/-- **Torsion of the tag tables along partial sums** (for Lemma 38.5): from a tagged coupon, the
outer projection and crossing in `Σ`, and the
residual finite type. -/
theorem chainTorsion_traceTable_neutral (approx : coupon ∈ ApproxEven P L (2 + t₀))
    (slice : ∀ u v (z : Fin t₀ → Fin L.order), coupon (Fin.append ![u, v] z) =
      ∑ t ∈ Finset.univ.filter (fun t => enc t = fun j => (C.label (z j)).1),
        D.F.φ (couponTagMatrix_neutral D t u v))
    (enc_inj : ∀ t t', D.F.G t ≠ 0 → D.F.G t' ≠ 0 → enc t = enc t' → t = t')
    {κP : ℂ} (hκP : κP ≠ 0) {proj : List (Fin C.h × Fin C.s) → ℂ}
    (hproj : proj ∈ (residualCalculus C D.F.φ).mem 2)
    (eproj : ∀ a b : Fin C.h × Fin C.s, proj [a, b] = κP * if a.1 = b.1 then 1 else 0)
    {κO : ℂ} (hκO : κO ≠ 0) {cross : List (Fin C.h × Fin C.s) → ℂ}
    (hcross : cross ∈ (residualCalculus C D.F.φ).mem 4)
    (ecross : ∀ a b c d : Fin C.h × Fin C.s,
      cross [a, b, c, d] = κO * if a.1 = c.1 ∧ b.1 = d.1 then 1 else 0)
    (noPump : ResidualNoPump C D.F.φ) (torsion : ResidualTorsion C D.F.φ) :
    ∀ k, ChainTorsion k (D.F.traceTable k) := by
  have : Nonempty (Fin C.s) := ⟨⟨0, C.s_pos⟩⟩
  have conjι : ∀ z : D.F.K', ∃ z', D.F.φ z' = conj (D.F.φ z) := fun z => ⟨D.σ z, D.σ_conj z⟩
  have hcrossB := crossB_mem (residualCalculus C D.F.φ) hκP hproj eproj hκO hcross ecross
  have finO := fun w => outerCalculus_rays (residualCalculus C D.F.φ) hκP hproj eproj w
    (residualCalculus_finiteRays C D.F.φ conjι noPump torsion w)
  have memO : ∀ j k, 0 < j + k →
      tableValueO_neutral D enc j k ∈ (outerCalculus (residualCalculus C D.F.φ) hκP hproj eproj).mem (k * t₀) := by
    intro j k hjk
    have hc : ((C.h * 2 ^ C.e : ℕ) : ℂ) ^ (k * t₀) ≠ 0 :=
      pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (by have := C.two_le_h; omega)
        (pow_ne_zero _ two_ne_zero)))
    refine ⟨_, hc, ?_⟩
    have hT := tableValue_mem_neutral D enc approx slice j k hjk
    have hgen : compressF C (fun u : Fin (k * t₀) → Fin L.order => tableValue_neutral D enc j k (List.ofFn u)) ∈
        (residualCalculus C D.F.φ).mem (k * t₀) :=
      PlaneGen.gen ⟨_, ⟨hT, fun u => tableValue_range_neutral D enc j k _⟩, rfl⟩
    exact (residualCalculus C D.F.φ).congr hgen fun l hl => by
      rw [compressF_tableValue_neutral D enc j k l hl]; rfl
  have hN : ∀ j, ((outerCount_neutral C : ℂ)) ^ (j * t₀) ≠ 0 := fun j =>
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (by
      unfold outerCount_neutral
      exact Nat.mul_ne_zero (Nat.mul_ne_zero C.s_pos.ne' (pow_ne_zero _ two_ne_zero))
        (by have := C.two_le_h; omega)))
  have torsPT : ∀ j k, HasTorsionRatios (partialTable_neutral D j k) := by
    intro j k
    rcases Nat.eq_zero_or_pos (j + k) with h0 | hjk
    · have hk : k = 0 := by omega
      subst hk
      intro x y hx _
      have : x = y := Subsingleton.elim _ _
      subst this
      rw [div_self hx]
      exact isOfFinOrder_iff_pow_eq_one.mpr ⟨1, one_pos, one_pow 1⟩
    · have hrays := schurRays_of_encoded _ hcrossB crossB_isCrossing (finO (k * t₀))
        (encWord_injective_neutral D enc enc_inj k) (fun x => D.F.φ (partialTable_neutral D j k x.1))
        (memO j k hjk) (hN j) (fun a => tableValueO_place_neutral D enc enc_inj j k a)
      have hv := hasTorsionRatios_of_schurRays _ hrays
      refine SymPlGH.Evaluation.Parity.hasTorsionRatios_of_map D.F.φ (fun x y hx hy => ?_)
      have lx : ∀ i, D.F.G (x i) ≠ 0 := fun i h => hx (by show D.F.φ _ = 0; rw [partialTable_dead_neutral D j k x ⟨i, h⟩, map_zero])
      have ly : ∀ i, D.F.G (y i) ≠ 0 := fun i h => hy (by show D.F.φ _ = 0; rw [partialTable_dead_neutral D j k y ⟨i, h⟩, map_zero])
      exact hv ⟨x, lx⟩ ⟨y, ly⟩ hx hy
  have chain : ∀ k j, ChainTorsion k (partialTable_neutral D j k) := by
    intro k
    induction k with
    | zero => intro j; exact torsPT j 0
    | succ k ih =>
      intro j
      refine ⟨torsPT j (k + 1), ?_⟩
      have e : partialSum (partialTable_neutral D j (k + 1)) = partialTable_neutral D (j + 1) k :=
        funext fun x => partialTable_succ_neutral D j k x
      rw [e]
      exact ih (j + 1)
  intro k
  have e : D.F.traceTable k = partialTable_neutral D 0 k := funext fun x => by
    simp only [partialTable_neutral, pow_zero, Matrix.one_mul, CompilerFactorization.traceTable]
    rfl
  rw [e]
  exact chain k 0

end SymPlGH.Hardness.Ordinary
