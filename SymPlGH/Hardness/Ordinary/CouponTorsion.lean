module

public import SymPlGH.Hardness.Ordinary.CouponTables
public import SymPlGH.Evaluation.Parity.SortedFRT

/-!
# Torsion of the tag tables along partial sums (Section 38)

See Section 38. The partial sums of the tag
tables are `Tr(T_Σ^j · T-word(x))`, `T_Σ = Σ_t T_t` (`partialTable`). Their
cycles of coupons are approximable (`tableValue_mem`); their `F`-readings are
lifts of tensors on outer labels (`tableValueO`), members of the calculus on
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
  (D : CompilerData C M r) {t₀ : ℕ} (enc : D.F.Tag → Fin t₀ → Fin C.h)

/-- The sum of all tag matrices. -/
def tagSum : Matrix (Fin L.order) (Fin L.order) D.F.K' := ∑ t, couponTagMatrix D t

/-- The partial table `Tr(T_Σ^j · T-word(x))`. -/
def partialTable (j k : ℕ) (x : Fin k → D.F.Tag) : D.F.K' :=
  Matrix.trace (tagSum D ^ j * wordProd (couponTagMatrix D) k x)

/-- The word product of a concatenated word is the product of the word products. -/
theorem wordProd_append {j : ℕ} (s : Fin j → D.F.Tag) :
    ∀ (k : ℕ) (x : Fin k → D.F.Tag), wordProd (couponTagMatrix D) (j + k) (Fin.append s x) =
      wordProd (couponTagMatrix D) j s * wordProd (couponTagMatrix D) k x
  | 0, x => by
    have e : Fin.append s x = s := funext fun i => Fin.append_left s x i
    simp only [wordProd, mul_one]
    exact congrArg (wordProd (couponTagMatrix D) j) e
  | k + 1, x => by
    show wordProd (couponTagMatrix D) (j + k + 1) (Fin.append (m := j) (n := k + 1) s x) = _
    simp only [wordProd]
    rw [append_castSucc, append_last, wordProd_append s k, Matrix.mul_assoc]

/-- The word product of a word with first letter `a` is the tag matrix of `a` times the product of
    the rest. -/
theorem wordProd_cons : ∀ (k : ℕ) (a : D.F.Tag) (x : Fin k → D.F.Tag),
    wordProd (couponTagMatrix D) (k + 1) (Fin.cons a x) =
      couponTagMatrix D a * wordProd (couponTagMatrix D) k x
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
    have h1 : wordProd (couponTagMatrix D) (k + 1 + 1) (Fin.cons a x) =
        wordProd (couponTagMatrix D) (k + 1) (fun t => (Fin.cons a x : Fin (k + 2) → D.F.Tag) t.castSucc) *
          couponTagMatrix D ((Fin.cons a x : Fin (k + 2) → D.F.Tag) (Fin.last (k + 1))) := rfl
    have h2 : wordProd (couponTagMatrix D) (k + 1) x =
        wordProd (couponTagMatrix D) k (fun t => x t.castSucc) * couponTagMatrix D (x (Fin.last k)) := rfl
    rw [h1, e, wordProd_cons k a, hl, h2, Matrix.mul_assoc]

/-- Summing the traces of the prefixed words gives the partial table. -/
theorem sum_trace_append (j k : ℕ) (x : Fin k → D.F.Tag) :
    ∑ s : Fin j → D.F.Tag, Matrix.trace (wordProd (couponTagMatrix D) (j + k) (Fin.append s x)) =
      partialTable D j k x := by
  simp only [wordProd_append, partialTable, tagSum, sum_pow_eq, Finset.sum_mul, Matrix.trace_sum]

/-- Summing the partial table over the first tag moves it into the prefix. -/
theorem partialTable_succ (j k : ℕ) (x : Fin k → D.F.Tag) :
    ∑ a, partialTable D j (k + 1) (Fin.cons a x) = partialTable D (j + 1) k x := by
  simp only [partialTable, wordProd_cons, ← Matrix.trace_sum, ← Finset.mul_sum, pow_succ, tagSum,
    Matrix.mul_assoc]
  rw [← Finset.sum_mul]

/-- The list of outer labels encoding a tag word, the newest block first. -/
def encList : (k : ℕ) → (Fin k → D.F.Tag) → List (Fin C.h)
  | 0, _ => []
  | k + 1, x => List.ofFn (enc (x (Fin.last k))) ++ encList k (fun i => x (Fin.castSucc i))

/-- The encoding list of a word of length `k` has length `k t₀`. -/
theorem length_encList : ∀ (k : ℕ) (x : Fin k → D.F.Tag), (encList D enc k x).length = k * t₀
  | 0, _ => by simp [encList]
  | k + 1, x => by simp [encList, length_encList k]; ring

/-- A list matches the blocks of a word exactly when its outer classes are the encoding list. -/
theorem matchBlocks_iff_encList : ∀ (k : ℕ) (x : Fin k → D.F.Tag) (Z : List (Fin L.order)),
    Z.length = k * t₀ → (MatchBlocks D enc k x Z ↔ Z.map (outerOf (C := C)) = encList D enc k x)
  | 0, x, Z, hZ => by
    simp only [MatchBlocks, encList, List.map_eq_nil_iff]
  | k + 1, x, Z, hZ => by
    have hk : t₀ ≤ Z.length := by rw [hZ]; nlinarith
    simp only [MatchBlocks, encList]
    rw [matchBlocks_iff_encList k _ _ (by simp [hZ]; ring_nf; omega)]
    conv_lhs => rw [show (List.take t₀ Z).map (outerOf (C := C)) = (Z.map (outerOf (C := C))).take t₀ by
      rw [List.map_take], show (List.drop t₀ Z).map (outerOf (C := C)) = (Z.map (outerOf (C := C))).drop t₀ by
      rw [List.map_drop]]
    constructor
    · rintro ⟨h1, h2⟩
      rw [← List.take_append_drop t₀ (Z.map (outerOf (C := C))), ← h1, ← h2]
    · intro h
      have hl : (List.ofFn (enc (x (Fin.last k)))).length = t₀ := List.length_ofFn
      rw [h, List.take_left' hl, List.drop_left' hl]
      exact ⟨rfl, rfl⟩

/-- The partial table on outer labels. -/
def tableValueO (j k : ℕ) (o : List (Fin C.h)) : ℂ :=
  ∑ x : Fin k → D.F.Tag, (if o = encList D enc k x then (1 : ℂ) else 0) *
    ((outerCount C : ℂ) ^ (j * t₀) * D.F.φ (partialTable D j k x))

/-- The table value on a list depends only on the outer classes of its entries. -/
theorem tableValue_eq (j k : ℕ) (Z : List (Fin L.order)) (hZ : Z.length = k * t₀) :
    tableValue D enc j k Z = tableValueO D enc j k (Z.map (outerOf (C := C))) := by
  unfold tableValue tableValueO
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [sum_trace_append]
  by_cases h : Z.map (outerOf (C := C)) = encList D enc k x
  · have h' := (matchBlocks_iff_encList D enc k x Z hZ).mpr h
    simp only [h, h', ↓reduceIte]
  · have h' : ¬ MatchBlocks D enc k x Z := fun h' => h ((matchBlocks_iff_encList D enc k x Z hZ).mp h')
    simp only [h, h', ↓reduceIte]

/-- Every table value lies in the range of the embedding. -/
theorem tableValue_range (j k : ℕ) (Z : List (Fin L.order)) :
    tableValue D enc j k Z ∈ Set.range D.F.φ := by
  have : tableValue D enc j k Z ∈ D.F.φ.range := by
    unfold tableValue
    refine D.F.φ.range.sum_mem fun x _ => D.F.φ.range.mul_mem ?_ (D.F.φ.range.mul_mem ?_ ⟨_, rfl⟩)
    · split_ifs
      · exact D.F.φ.range.one_mem
      · exact D.F.φ.range.zero_mem
    · exact D.F.φ.range.pow_mem (natCast_mem D.F.φ.range _) _
  obtain ⟨y, hy⟩ := this
  exact ⟨y, hy⟩

/-- **The `F`-reading of a partial table** is the lift of its table on outer
labels times `(h 2^e)` per slot. -/
theorem compressF_tableValue (j k : ℕ) (l : List (Fin C.h × Fin C.s)) (hl : l.length = k * t₀) :
    compressF C (fun u : Fin (k * t₀) → Fin L.order => tableValue D enc j k (List.ofFn u)) l =
      ((C.h * 2 ^ C.e : ℕ) : ℂ) ^ (k * t₀) * tableValueO D enc j k (l.map Prod.fst) := by
  unfold compressF
  rw [dite_eq_left hl]
  have key : ∀ u : Fin (k * t₀) → Fin L.order,
      (∏ i, if fClass C (u i) = l.get (Fin.cast hl.symm i) then (1 : ℂ) else 0) *
          tableValue D enc j k (List.ofFn u) =
        (∏ i, if fClass C (u i) = l.get (Fin.cast hl.symm i) then (1 : ℂ) else 0) *
          tableValueO D enc j k (l.map Prod.fst) := by
    intro u
    by_cases h : ∀ i, fClass C (u i) = l.get (Fin.cast hl.symm i)
    · rw [tableValue_eq D enc j k _ (by simp)]
      congr 2
      apply List.ext_get (by simp [hl])
      intro n h1 h2
      simp only [List.get_eq_getElem, List.getElem_map, List.getElem_ofFn]
      have := congrArg Prod.fst (h ⟨n, by simpa using h1⟩)
      simpa [fClass, outerOf] using this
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
theorem couponTagMatrix_dead {t : D.F.Tag} (h : D.F.G t = 0) : couponTagMatrix D t = 0 := by
  unfold couponTagMatrix
  rw [h]
  have : Matrix.kroneckerMap (· * ·) (D.F.R t) (0 : Matrix (Cube C.e) (Cube C.e) D.F.K') = 0 := by
    ext a b; simp [Matrix.kroneckerMap_apply]
  rw [this, Matrix.mul_zero, Matrix.zero_mul]

/-- A word containing a dead tag has zero word product. -/
theorem wordProd_dead : ∀ (k : ℕ) (x : Fin k → D.F.Tag), (∃ i, D.F.G (x i) = 0) →
    wordProd (couponTagMatrix D) k x = 0
  | 0, _, ⟨i, _⟩ => i.elim0
  | k + 1, x, ⟨i, hi⟩ => by
    show wordProd (couponTagMatrix D) k (fun t => x t.castSucc) * couponTagMatrix D (x (Fin.last k)) = 0
    by_cases hl : i = Fin.last k
    · rw [hl] at hi
      rw [couponTagMatrix_dead D hi, Matrix.mul_zero]
    · have hi' : i = (Fin.castPred i hl).castSucc := (Fin.castSucc_castPred i hl).symm
      rw [wordProd_dead k _ ⟨Fin.castPred i hl, by rw [← hi']; exact hi⟩, Matrix.zero_mul]

/-- A word containing a dead tag has zero partial table. -/
theorem partialTable_dead (j k : ℕ) (x : Fin k → D.F.Tag) (h : ∃ i, D.F.G (x i) = 0) :
    partialTable D j k x = 0 := by
  rw [partialTable, wordProd_dead D k x h, Matrix.mul_zero, Matrix.trace_zero]

/-- On live words, the encoding list is injective. -/
theorem encList_inj (enc_inj : ∀ t t', D.F.G t ≠ 0 → D.F.G t' ≠ 0 → enc t = enc t' → t = t') :
    ∀ (k : ℕ) (x y : Fin k → D.F.Tag), (∀ i, D.F.G (x i) ≠ 0) → (∀ i, D.F.G (y i) ≠ 0) →
      encList D enc k x = encList D enc k y → x = y
  | 0, x, y, _, _, _ => funext fun i => i.elim0
  | k + 1, x, y, hx, hy, h => by
    simp only [encList] at h
    obtain ⟨h1, h2⟩ := List.append_inj h (by simp)
    have hl : x (Fin.last k) = y (Fin.last k) :=
      enc_inj _ _ (hx _) (hy _) (List.ofFn_injective h1)
    have hr := encList_inj enc_inj k _ _ (fun i => hx _) (fun i => hy _) h2
    funext i
    by_cases hi : i = Fin.last k
    · rw [hi, hl]
    · rw [← Fin.castSucc_castPred i hi]
      exact congrFun hr _

/-! ### Torsion -/

/-- The live tag words. -/
abbrev LiveWord (k : ℕ) := {x : Fin k → D.F.Tag // ∀ i, D.F.G (x i) ≠ 0}

/-- The encoding of a live word as outer labels of the tag slots. -/
def encWord (k : ℕ) (x : LiveWord D k) : Fin (k * t₀) → Fin C.h :=
  fun i => (encList D enc k x.1).get (Fin.cast (length_encList D enc k x.1).symm i)

/-- The list of the encoded word is the encoding list. -/
theorem ofFn_encWord (k : ℕ) (x : LiveWord D k) : List.ofFn (encWord D enc k x) = encList D enc k x.1 := by
  apply List.ext_get (by simp [length_encList])
  intro n h1 h2
  simp [encWord]

/-- The word encoding is injective on live words. -/
theorem encWord_injective (enc_inj : ∀ t t', D.F.G t ≠ 0 → D.F.G t' ≠ 0 → enc t = enc t' → t = t')
    (k : ℕ) : Function.Injective (encWord D enc k) := by
  intro x y h
  have := congrArg List.ofFn h
  rw [ofFn_encWord, ofFn_encWord] at this
  exact Subtype.ext (encList_inj D enc enc_inj k _ _ x.2 y.2 this)

/-- The table value on outer labels is the placement of the partial table along the word encoding. -/
theorem tableValueO_place (enc_inj : ∀ t t', D.F.G t ≠ 0 → D.F.G t' ≠ 0 → enc t = enc t' → t = t')
    (j k : ℕ) (a : Fin (k * t₀) → Fin C.h) :
    tableValueO D enc j k (List.ofFn a) = (outerCount C : ℂ) ^ (j * t₀) *
      placeAlong (encWord D enc k) (fun x => D.F.φ (partialTable D j k x.1)) a := by
  unfold tableValueO
  simp only [placeAlong, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs with hex
  · obtain ⟨hx0⟩ := (⟨Classical.choose_spec hex⟩ : Nonempty (encWord D enc k (Classical.choose hex) = a))
    set x0 := Classical.choose hex
    rw [Finset.sum_eq_single x0.1]
    · rw [← hx0, ofFn_encWord]; simp
    · intro x _ hx
      by_cases hl : ∀ i, D.F.G (x i) ≠ 0
      · have : List.ofFn a ≠ encList D enc k x := by
          intro he
          apply hx
          have := encWord_injective D enc enc_inj k (a₁ := ⟨x, hl⟩) (a₂ := x0)
            (by rw [hx0]; apply List.ofFn_injective; rw [ofFn_encWord]; exact he.symm)
          exact congrArg Subtype.val this
        simp [this]
      · push Not at hl
        rw [partialTable_dead D j k x hl]; simp
    · simp
  · rw [mul_zero]
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hl : ∀ i, D.F.G (x i) ≠ 0
    · have : List.ofFn a ≠ encList D enc k x := by
        intro he
        exact hex ⟨⟨x, hl⟩, List.ofFn_injective (by rw [ofFn_encWord]; exact he.symm)⟩
      simp [this]
    · push Not at hl
      rw [partialTable_dead D j k x hl]; simp

variable {coupon : (Fin (2 + t₀) → Fin L.order) → ℂ}

/-- **Torsion of the tag tables along partial sums** (for Lemma 38.5): from a tagged coupon, the
outer projection and crossing in `Σ`, and the
residual finite type. -/
theorem chainTorsion_traceTable (approx : coupon ∈ ApproxEven P L (2 + t₀))
    (slice : ∀ u v (z : Fin t₀ → Fin L.order), coupon (Fin.append ![u, v] z) =
      ∑ t ∈ Finset.univ.filter (fun t => enc t = fun j => (C.label (z j)).1),
        D.F.φ (couponTagMatrix D t u v))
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
      tableValueO D enc j k ∈ (outerCalculus (residualCalculus C D.F.φ) hκP hproj eproj).mem (k * t₀) := by
    intro j k hjk
    have hc : ((C.h * 2 ^ C.e : ℕ) : ℂ) ^ (k * t₀) ≠ 0 :=
      pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (by have := C.two_le_h; omega)
        (pow_ne_zero _ two_ne_zero)))
    refine ⟨_, hc, ?_⟩
    have hT := tableValue_mem D enc approx slice j k hjk
    have hgen : compressF C (fun u : Fin (k * t₀) → Fin L.order => tableValue D enc j k (List.ofFn u)) ∈
        (residualCalculus C D.F.φ).mem (k * t₀) :=
      PlaneGen.gen ⟨_, ⟨hT, fun u => tableValue_range D enc j k _⟩, rfl⟩
    exact (residualCalculus C D.F.φ).congr hgen fun l hl => by
      rw [compressF_tableValue D enc j k l hl]; rfl
  have hN : ∀ j, ((outerCount C : ℂ)) ^ (j * t₀) ≠ 0 := fun j =>
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (by
      unfold outerCount
      exact Nat.mul_ne_zero (Nat.mul_ne_zero C.s_pos.ne' (pow_ne_zero _ two_ne_zero))
        (by have := C.two_le_h; omega)))
  have torsPT : ∀ j k, HasTorsionRatios (partialTable D j k) := by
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
        (encWord_injective D enc enc_inj k) (fun x => D.F.φ (partialTable D j k x.1))
        (memO j k hjk) (hN j) (fun a => tableValueO_place D enc enc_inj j k a)
      have hv := hasTorsionRatios_of_schurRays _ hrays
      refine SymPlGH.Evaluation.Parity.hasTorsionRatios_of_map D.F.φ (fun x y hx hy => ?_)
      have lx : ∀ i, D.F.G (x i) ≠ 0 := fun i h => hx (by show D.F.φ _ = 0; rw [partialTable_dead D j k x ⟨i, h⟩, map_zero])
      have ly : ∀ i, D.F.G (y i) ≠ 0 := fun i h => hy (by show D.F.φ _ = 0; rw [partialTable_dead D j k y ⟨i, h⟩, map_zero])
      exact hv ⟨x, lx⟩ ⟨y, ly⟩ hx hy
  have chain : ∀ k j, ChainTorsion k (partialTable D j k) := by
    intro k
    induction k with
    | zero => intro j; exact torsPT j 0
    | succ k ih =>
      intro j
      refine ⟨torsPT j (k + 1), ?_⟩
      have e : partialSum (partialTable D j (k + 1)) = partialTable D (j + 1) k :=
        funext fun x => partialTable_succ D j k x
      rw [e]
      exact ih (j + 1)
  intro k
  have e : D.F.traceTable k = partialTable D 0 k := funext fun x => by
    simp only [partialTable, pow_zero, Matrix.one_mul, CompilerFactorization.traceTable]
    rfl
  rw [e]
  exact chain k 0

end SymPlGH.Hardness.Ordinary
