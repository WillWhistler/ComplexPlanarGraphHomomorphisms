module

public import SymPlGH.Paper.Comparison.Systems

/-!
# Counting the systems with the entries of the matrix of order eight

A matrix `i^E` has the entries and the diagonal entries of the matrix `C` of order eight as
multisets exactly when the exponent table `E` takes each value of `ℤ/4` as often as the exponent
table of `C` does, on all `64` entries and on the `8` diagonal entries (`sameEntries_iff`).

For the exponents `k = r + 2h` with two bit vectors `r` and `h`, the diagonal exponent
`2k_x + c + T(x, x)` depends on `r` only. The number of exponent vectors `k` for which the table
`k x + k x' + c + T(x, x')` matches is therefore the sum over `r` with a matching diagonal of the
number of `h` with matching entries (`card_match_eq_sliceCount`); the counts are taken in `ℕ`,
through the weights `65^e` and `9^e`.
-/

@[expose] public section

namespace SymPlGH.Paper.Comparison

open SymPlGH.Paper.OrderEight

/-! ### Multisets of entries -/

/-- `D` has the entries and the diagonal entries of `M` as multisets. -/
def SameEntries {C : Type} [Fintype C] (D M : Matrix C C ℂ) : Prop :=
  Multiset.map (fun q : C × C => D q.1 q.2) Finset.univ.val =
      Multiset.map (fun q : C × C => M q.1 q.2) Finset.univ.val ∧
    Multiset.map (fun x => D x x) Finset.univ.val = Multiset.map (fun x => M x x) Finset.univ.val

/-- How often the exponent table takes the value `v`. -/
def expCount (E : Fin 8 → Fin 8 → ZMod 4) (v : ZMod 4) : ℕ :=
  (Finset.univ.filter fun q : Fin 8 × Fin 8 => E q.1 q.2 = v).card

/-- How often the diagonal of the exponent table takes the value `v`. -/
def diagCount (E : Fin 8 → Fin 8 → ZMod 4) (v : ZMod 4) : ℕ :=
  (Finset.univ.filter fun x : Fin 8 => E x x = v).card

theorem map_eq_map_iff_count {α : Type} [Fintype α] (f g : α → ZMod 4) :
    Multiset.map f Finset.univ.val = Multiset.map g Finset.univ.val ↔
      ∀ v, (Finset.univ.filter fun a => f a = v).card = (Finset.univ.filter fun a => g a = v).card := by
  rw [Multiset.ext]
  refine forall_congr' fun v => ?_
  rw [Multiset.count_map, Multiset.count_map]
  have h : ∀ φ : α → ZMod 4, (Multiset.filter (fun a => v = φ a) Finset.univ.val).card =
      (Finset.univ.filter fun a => φ a = v).card := by
    intro φ
    rw [Finset.card_def, Finset.filter_val]
    congr 1
    exact Multiset.filter_congr fun a _ => eq_comm
  rw [h, h]

/-- The multisets of entries of `i^E` and of the matrix of order eight agree exactly when the
exponents are equally distributed. -/
theorem sameEntries_iff (E : Fin 8 → Fin 8 → ZMod 4) :
    SameEntries (fun x x' => cpow (E x x')) orderEightComplex ↔
      (∀ v, expCount E v = expCount exponent v) ∧ ∀ v, diagCount E v = diagCount exponent v := by
  have hC : orderEightComplex = fun x x' => cpow (exponent x x') :=
    funext fun x => funext fun x' => orderEightComplex_eq_cpow x x'
  unfold SameEntries
  rw [hC]
  have hm : ∀ {α : Type} [Fintype α] (f g : α → ZMod 4),
      Multiset.map (fun a => cpow (f a)) Finset.univ.val =
          Multiset.map (fun a => cpow (g a)) Finset.univ.val ↔
        Multiset.map f Finset.univ.val = Multiset.map g Finset.univ.val := by
    intro α _ f g
    show Multiset.map (cpow ∘ f) _ = Multiset.map (cpow ∘ g) _ ↔ _
    rw [← Multiset.map_map cpow f, ← Multiset.map_map cpow g]
    exact (Multiset.map_injective cpow_injective).eq_iff
  rw [hm (fun q : Fin 8 × Fin 8 => E q.1 q.2) (fun q => exponent q.1 q.2),
    hm (fun x => E x x) (fun x => exponent x x), map_eq_map_iff_count, map_eq_map_iff_count]
  rfl

theorem expCount_exponent :
    expCount exponent 0 = 24 ∧ expCount exponent 1 = 8 ∧ expCount exponent 2 = 24 ∧
      expCount exponent 3 = 8 := by decide

theorem diagCount_exponent :
    diagCount exponent 0 = 4 ∧ diagCount exponent 1 = 4 ∧ diagCount exponent 2 = 0 ∧
      diagCount exponent 3 = 0 := by decide

theorem zmod4_cases (v : ZMod 4) : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by revert v; decide

theorem sum_zmod4 {M : Type} [AddCommMonoid M] (f : ZMod 4 → M) :
    ∑ v, f v = f 0 + f 1 + f 2 + f 3 :=
  Fin.sum_univ_four f

/-! ### Counts in `ℕ` -/

/-- The weight `65^e` of a table: `∑ 65^(E q)`. -/
def weight (E : Fin 8 → Fin 8 → ℕ) : ℕ := ∑ x, ∑ x', 65 ^ E x x'

/-- The diagonal weight `∑ 9^(E x x)`. -/
def diagWeight (E : Fin 8 → Fin 8 → ℕ) : ℕ := ∑ x, 9 ^ E x x

theorem weight_eq (E : Fin 8 → Fin 8 → ZMod 4) :
    weight (fun x x' => (E x x').val) =
      expCount E 0 + 65 * expCount E 1 + 65 ^ 2 * expCount E 2 + 65 ^ 3 * expCount E 3 := by
  have h : weight (fun x x' => (E x x').val) = ∑ q : Fin 8 × Fin 8, 65 ^ (E q.1 q.2).val := by
    rw [weight, ← Finset.sum_product']
    rfl
  rw [h, ← Finset.sum_fiberwise Finset.univ (fun q : Fin 8 × Fin 8 => E q.1 q.2)
    (fun q => 65 ^ (E q.1 q.2).val)]
  rw [sum_zmod4]
  simp only [expCount]
  have hc : ∀ v : ZMod 4, ∑ q ∈ Finset.univ.filter (fun q : Fin 8 × Fin 8 => E q.1 q.2 = v),
      65 ^ (E q.1 q.2).val = (Finset.univ.filter fun q : Fin 8 × Fin 8 => E q.1 q.2 = v).card *
        65 ^ v.val := by
    intro v
    rw [Finset.sum_congr rfl (fun q hq => by rw [(Finset.mem_filter.mp hq).2]), Finset.sum_const,
      smul_eq_mul]
  rw [hc, hc, hc, hc]
  rw [show (0 : ZMod 4).val = 0 from rfl, show (1 : ZMod 4).val = 1 from rfl,
    show (2 : ZMod 4).val = 2 from rfl, show (3 : ZMod 4).val = 3 from rfl]
  ring

theorem diagWeight_eq (E : Fin 8 → Fin 8 → ZMod 4) :
    diagWeight (fun x x' => (E x x').val) =
      diagCount E 0 + 9 * diagCount E 1 + 9 ^ 2 * diagCount E 2 + 9 ^ 3 * diagCount E 3 := by
  rw [diagWeight, ← Finset.sum_fiberwise Finset.univ (fun x : Fin 8 => E x x)
    (fun x => 9 ^ (E x x).val)]
  rw [sum_zmod4]
  simp only [diagCount]
  have hc : ∀ v : ZMod 4, ∑ x ∈ Finset.univ.filter (fun x : Fin 8 => E x x = v),
      9 ^ (E x x).val = (Finset.univ.filter fun x : Fin 8 => E x x = v).card * 9 ^ v.val := by
    intro v
    rw [Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.mp hx).2]), Finset.sum_const,
      smul_eq_mul]
  rw [hc, hc, hc, hc]
  rw [show (0 : ZMod 4).val = 0 from rfl, show (1 : ZMod 4).val = 1 from rfl,
    show (2 : ZMod 4).val = 2 from rfl, show (3 : ZMod 4).val = 3 from rfl]
  ring

theorem expCount_sum (E : Fin 8 → Fin 8 → ZMod 4) :
    expCount E 0 + expCount E 1 + expCount E 2 + expCount E 3 = 64 := by
  have h := Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := Finset.univ)
    (f := fun q : Fin 8 × Fin 8 => E q.1 q.2) (fun _ _ => Finset.mem_univ _)
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, sum_zmod4] at h
  simp only [expCount]
  omega

theorem diagCount_sum (E : Fin 8 → Fin 8 → ZMod 4) :
    diagCount E 0 + diagCount E 1 + diagCount E 2 + diagCount E 3 = 8 := by
  have h := Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := Finset.univ)
    (f := fun x : Fin 8 => E x x) (fun _ _ => Finset.mem_univ _)
  rw [Finset.card_univ, Fintype.card_fin, sum_zmod4] at h
  simp only [diagCount]
  omega

/-- The target weight `24 + 8·65 + 24·65² + 8·65³` of the entries of the matrix of order
eight. -/
def targetWeight : ℕ := 24 + 8 * 65 + 24 * 65 ^ 2 + 8 * 65 ^ 3

/-- The target diagonal weight `4 + 4·9`. -/
def targetDiagWeight : ℕ := 4 + 4 * 9

theorem forall_expCount_iff (E : Fin 8 → Fin 8 → ZMod 4) :
    (∀ v, expCount E v = expCount exponent v) ↔ weight (fun x x' => (E x x').val) = targetWeight := by
  rw [weight_eq, targetWeight]
  have hs := expCount_sum E
  obtain ⟨e0, e1, e2, e3⟩ := expCount_exponent
  constructor
  · intro h
    rw [h 0, h 1, h 2, h 3, e0, e1, e2, e3]
    norm_num
  · intro h v
    norm_num at h
    have h3 : expCount E 3 = 8 := by omega
    have h2 : expCount E 2 = 24 := by omega
    rcases zmod4_cases v with rfl | rfl | rfl | rfl <;> omega

theorem forall_diagCount_iff (E : Fin 8 → Fin 8 → ZMod 4) :
    (∀ v, diagCount E v = diagCount exponent v) ↔
      diagWeight (fun x x' => (E x x').val) = targetDiagWeight := by
  rw [diagWeight_eq, targetDiagWeight]
  have hs := diagCount_sum E
  obtain ⟨e0, e1, e2, e3⟩ := diagCount_exponent
  constructor
  · intro h
    rw [h 0, h 1, h 2, h 3, e0, e1, e2, e3]
    norm_num
  · intro h v
    norm_num at h
    have h3 : diagCount E 3 = 0 := by omega
    have h2 : diagCount E 2 = 0 := by omega
    rcases zmod4_cases v with rfl | rfl | rfl | rfl <;> omega

/-! ### Splitting the exponents into two bits -/

/-- A table matches the matrix of order eight: its entries and its diagonal entries are
distributed as those of the matrix of order eight. -/
def ExpMatch (E : Fin 8 → Fin 8 → ZMod 4) : Prop :=
  (∀ v, expCount E v = expCount exponent v) ∧ ∀ v, diagCount E v = diagCount exponent v

/-- The exponents `k = r + 2h` of two bit vectors. -/
def ofBits (r h : Fin 8 → Bool) (x : Fin 8) : ZMod 4 := (if r x then 1 else 0) + (if h x then 2 else 0)

theorem ofBits_bits (a b : Bool) :
    decide (((if a then 1 else 0) + (if b then 2 else 0) : ZMod 4) = 1 ∨
        ((if a then 1 else 0) + (if b then 2 else 0) : ZMod 4) = 3) = a ∧
      decide (((if a then 1 else 0) + (if b then 2 else 0) : ZMod 4) = 2 ∨
        ((if a then 1 else 0) + (if b then 2 else 0) : ZMod 4) = 3) = b := by
  revert a b; decide

theorem bits_ofBits (v : ZMod 4) :
    ((if decide (v = 1 ∨ v = 3) then 1 else 0) + (if decide (v = 2 ∨ v = 3) then 2 else 0) : ZMod 4) =
      v := by
  revert v; decide

/-- Exponent vectors as pairs of bit vectors. -/
def bitsEquiv : (Fin 8 → Bool) × (Fin 8 → Bool) ≃ (Fin 8 → ZMod 4) where
  toFun q := ofBits q.1 q.2
  invFun k := (fun x => decide (k x = 1 ∨ k x = 3), fun x => decide (k x = 2 ∨ k x = 3))
  left_inv q := by
    refine Prod.ext (funext fun x => ?_) (funext fun x => ?_)
    · exact (ofBits_bits (q.1 x) (q.2 x)).1
    · exact (ofBits_bits (q.1 x) (q.2 x)).2
  right_inv k := funext fun x => bits_ofBits (k x)

/-- The exponent table `k x + k x' + c + T(x, x')`. -/
def tableExp (T : Fin 8 → Fin 8 → ZMod 4) (c : ZMod 4) (k : Fin 8 → ZMod 4) (x x' : Fin 8) :
    ZMod 4 :=
  k x + k x' + c + T x x'

/-- The value in `ℕ` of `r + 2h` at a colour. -/
def kN (r h : Fin 8 → Bool) (x : Fin 8) : ℕ := (if r x then 1 else 0) + (if h x then 2 else 0)

/-- The exponent table in `ℕ`. -/
def entN (Tn : Fin 8 → Fin 8 → ℕ) (c : ℕ) (r h : Fin 8 → Bool) (x x' : Fin 8) : ℕ :=
  (kN r h x + kN r h x' + c + Tn x x') % 4

theorem val_ofBits (r h : Fin 8 → Bool) (x : Fin 8) : (ofBits r h x).val = kN r h x := by
  unfold ofBits kN
  cases r x <;> cases h x <;> rfl

theorem val_tableExp (T : Fin 8 → Fin 8 → ZMod 4) (c : ZMod 4) (r h : Fin 8 → Bool) (x x' : Fin 8) :
    (tableExp T c (ofBits r h) x x').val = entN (fun x x' => (T x x').val) c.val r h x x' := by
  unfold tableExp entN
  rw [ZMod.val_add, ZMod.val_add, ZMod.val_add, val_ofBits, val_ofBits]
  beta_reduce
  omega

theorem entN_diag (Tn : Fin 8 → Fin 8 → ℕ) (c : ℕ) (r h : Fin 8 → Bool) (x : Fin 8) :
    entN Tn c r h x x = entN Tn c r (fun _ => false) x x := by
  unfold entN kN
  cases r x <;> cases h x <;> simp <;> omega

/-- The diagonal of the table matches. -/
def DiagOK (Tn : Fin 8 → Fin 8 → ℕ) (c : ℕ) (r : Fin 8 → Bool) : Prop :=
  diagWeight (entN Tn c r fun _ => false) = targetDiagWeight

/-- The entries of the table match. -/
def EntryOK (Tn : Fin 8 → Fin 8 → ℕ) (c : ℕ) (r h : Fin 8 → Bool) : Prop :=
  weight (entN Tn c r h) = targetWeight

instance (Tn : Fin 8 → Fin 8 → ℕ) (c : ℕ) (r : Fin 8 → Bool) : Decidable (DiagOK Tn c r) := by
  unfold DiagOK; infer_instance

instance (Tn : Fin 8 → Fin 8 → ℕ) (c : ℕ) (r h : Fin 8 → Bool) : Decidable (EntryOK Tn c r h) := by
  unfold EntryOK; infer_instance

/-- The number of matching exponent vectors, through the bits: the sum over `r` with a matching
diagonal of the number of `h` with matching entries. -/
def sliceCount (Tn : Fin 8 → Fin 8 → ℕ) (c : ℕ) : ℕ :=
  ∑ r : Fin 8 → Bool, if DiagOK Tn c r then (Finset.univ.filter (EntryOK Tn c r)).card else 0

theorem expMatch_ofBits_iff (T : Fin 8 → Fin 8 → ZMod 4) (c : ZMod 4) (r h : Fin 8 → Bool) :
    ExpMatch (tableExp T c (ofBits r h)) ↔
      EntryOK (fun x x' => (T x x').val) c.val r h ∧ DiagOK (fun x x' => (T x x').val) c.val r := by
  unfold ExpMatch EntryOK DiagOK
  rw [forall_expCount_iff, forall_diagCount_iff]
  have hv : (fun x x' => (tableExp T c (ofBits r h) x x').val) =
      entN (fun x x' => (T x x').val) c.val r h :=
    funext fun x => funext fun x' => val_tableExp T c r h x x'
  have hd : diagWeight (fun x x' => (tableExp T c (ofBits r h) x x').val) =
      diagWeight (entN (fun x x' => (T x x').val) c.val r fun _ => false) := by
    rw [hv, diagWeight, diagWeight]
    exact Finset.sum_congr rfl fun x _ => by rw [entN_diag]
  rw [hv, ← hd, hv]

open Classical in
/-- **The count of matching exponent vectors** for a table `T` and a coset `c`. -/
theorem card_expMatch (T : Fin 8 → Fin 8 → ZMod 4) (c : ZMod 4) :
    (Finset.univ.filter fun k => ExpMatch (tableExp T c k)).card =
      sliceCount (fun x x' => (T x x').val) c.val := by
  rw [← Finset.card_map bitsEquiv.symm.toEmbedding]
  have hset : (Finset.univ.filter fun k => ExpMatch (tableExp T c k)).map bitsEquiv.symm.toEmbedding =
      Finset.univ.filter fun q : (Fin 8 → Bool) × (Fin 8 → Bool) =>
        EntryOK (fun x x' => (T x x').val) c.val q.1 q.2 ∧ DiagOK (fun x x' => (T x x').val) c.val q.1 := by
    ext q
    simp only [Finset.mem_map_equiv, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.symm_symm]
    exact expMatch_ofBits_iff T c q.1 q.2
  rw [hset, Finset.card_filter, Fintype.sum_prod_type, sliceCount]
  refine Finset.sum_congr rfl fun r _ => ?_
  split_ifs with hd
  · rw [Finset.card_filter]
    exact Finset.sum_congr rfl fun h _ => by simp [hd]
  · exact Finset.sum_eq_zero fun h _ => by simp [hd]

/-! ### The diagonal fixes the low bits -/

/-- The low bits forced by the diagonal: `r_x = 1` exactly when `c + T(x, x) ≡ 2, 3 (mod 4)`. -/
def rStar (Tn : Fin 8 → Fin 8 → ℕ) (c : ℕ) (x : Fin 8) : Bool := decide (2 ≤ (c + Tn x x) % 4)

theorem entN_diag_lt_two_iff (Tn : Fin 8 → Fin 8 → ℕ) (c : ℕ) (r : Fin 8 → Bool) (x : Fin 8) :
    entN Tn c r (fun _ => false) x x < 2 ↔ r x = rStar Tn c x := by
  unfold entN kN rStar
  cases r x <;> simp; omega

theorem entN_rStar_diag (Tn : Fin 8 → Fin 8 → ℕ) (c : ℕ) (x : Fin 8) :
    entN Tn c (rStar Tn c) (fun _ => false) x x = (c + Tn x x) % 2 := by
  unfold entN kN rStar
  by_cases hx : 2 ≤ (c + Tn x x) % 4 <;> simp [hx] <;> omega

theorem diagOK_iff (Tn : Fin 8 → Fin 8 → ℕ) (c : ℕ) (r : Fin 8 → Bool) :
    DiagOK Tn c r ↔
      r = rStar Tn c ∧ (Finset.univ.filter fun x : Fin 8 => (c + Tn x x) % 2 = 0).card = 4 := by
  have hcount : ∀ f : Fin 8 → ℕ, (∀ x, f x < 2) →
      ∑ y, 9 ^ f y = (Finset.univ.filter fun y => f y = 0).card +
        9 * (8 - (Finset.univ.filter fun y => f y = 0).card) := by
    intro f hf
    have hsum : ∑ y, 9 ^ f y = ∑ y, (if f y = 0 then 1 else 9) := by
      refine Finset.sum_congr rfl fun y _ => ?_
      have := hf y
      interval_cases (f y) <;> rfl
    rw [hsum, Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul,
      mul_one, Finset.filter_not, Finset.card_sdiff_of_subset (Finset.filter_subset _ _),
      Finset.card_univ, Fintype.card_fin]
    ring
  have hle8 : ∀ f : Fin 8 → ℕ, (Finset.univ.filter fun y => f y = 0).card ≤ 8 := fun f =>
    (Finset.card_filter_le _ _).trans (by simp)
  unfold DiagOK diagWeight targetDiagWeight
  constructor
  · intro h
    have hall : ∀ x, entN Tn c r (fun _ => false) x x < 2 := by
      intro x
      by_contra hx
      have h81 : 81 ≤ 9 ^ entN Tn c r (fun _ => false) x x := by
        calc 81 = 9 ^ 2 := by norm_num
          _ ≤ 9 ^ entN Tn c r (fun _ => false) x x := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hle : 9 ^ entN Tn c r (fun _ => false) x x ≤
          ∑ y, 9 ^ entN Tn c r (fun _ => false) y y :=
        Finset.single_le_sum (f := fun y => 9 ^ entN Tn c r (fun _ => false) y y)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)
      have h' : ∑ y, 9 ^ entN Tn c r (fun _ => false) y y = 4 + 4 * 9 := h
      omega
    have hr : r = rStar Tn c := funext fun x => (entN_diag_lt_two_iff Tn c r x).1 (hall x)
    refine ⟨hr, ?_⟩
    have h' : ∑ y, 9 ^ entN Tn c r (fun _ => false) y y = 4 + 4 * 9 := h
    rw [hcount (fun y => entN Tn c r (fun _ => false) y y) hall] at h'
    have h8 := hle8 (fun y => entN Tn c r (fun _ => false) y y)
    have h4 : (Finset.univ.filter fun y => entN Tn c r (fun _ => false) y y = 0).card = 4 := by
      omega
    rw [← h4, hr]
    congr 1
    exact Finset.filter_congr fun x _ => by rw [entN_rStar_diag]
  · rintro ⟨rfl, h4⟩
    have hall : ∀ x, entN Tn c (rStar Tn c) (fun _ => false) x x < 2 := fun x => by
      rw [entN_rStar_diag]; omega
    show ∑ y, 9 ^ entN Tn c (rStar Tn c) (fun _ => false) y y = 4 + 4 * 9
    rw [hcount _ hall]
    have : (Finset.univ.filter fun y => entN Tn c (rStar Tn c) (fun _ => false) y y = 0).card = 4 := by
      rw [← h4]
      congr 1
      exact Finset.filter_congr fun x _ => by rw [entN_rStar_diag]
    rw [this]

/-! ### Flipping all the high bits -/

theorem entN_flip (Tn : Fin 8 → Fin 8 → ℕ) (c : ℕ) (r h : Fin 8 → Bool) (x x' : Fin 8) :
    entN Tn c r (fun y => !h y) x x' = entN Tn c r h x x' := by
  have hk : ∀ y, kN r (fun z => !h z) y % 4 = (kN r h y + 2) % 4 := fun y => by
    unfold kN; beta_reduce; cases r y <;> cases h y <;> rfl
  have h1 := hk x
  have h2 := hk x'
  unfold entN
  omega

theorem entryOK_flip (Tn : Fin 8 → Fin 8 → ℕ) (c : ℕ) (r h : Fin 8 → Bool) :
    EntryOK Tn c r (fun y => !h y) ↔ EntryOK Tn c r h := by
  unfold EntryOK
  rw [show entN Tn c r (fun y => !h y) = entN Tn c r h from
    funext fun x => funext fun x' => entN_flip Tn c r h x x']

theorem card_entryOK (Tn : Fin 8 → Fin 8 → ℕ) (c : ℕ) (r : Fin 8 → Bool) :
    (Finset.univ.filter (EntryOK Tn c r)).card =
      2 * (Finset.univ.filter fun h => h 0 = false ∧ EntryOK Tn c r h).card := by
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter (EntryOK Tn c r)) (fun h : Fin 8 → Bool => h 0 = false)
  rw [Finset.filter_filter, Finset.filter_filter] at hsplit
  have hbij : (Finset.univ.filter fun h : Fin 8 → Bool => EntryOK Tn c r h ∧ ¬ h 0 = false).card =
      (Finset.univ.filter fun h : Fin 8 → Bool => EntryOK Tn c r h ∧ h 0 = false).card := by
    refine Finset.card_bij' (fun h _ y => !h y) (fun h _ y => !h y) ?_ ?_ ?_ ?_
    · intro h hh
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
      exact ⟨(entryOK_flip Tn c r h).2 hh.1, by simpa using hh.2⟩
    · intro h hh
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
      exact ⟨(entryOK_flip Tn c r h).2 hh.1, by simp [hh.2]⟩
    · intro h _; funext y; simp
    · intro h _; funext y; simp
  rw [hbij] at hsplit
  have e : (Finset.univ.filter fun h : Fin 8 → Bool => EntryOK Tn c r h ∧ h 0 = false) =
      Finset.univ.filter fun h => h 0 = false ∧ EntryOK Tn c r h :=
    Finset.filter_congr fun h _ => and_comm
  rw [e] at hsplit
  omega

/-- **The slice count, with the low bits fixed by the diagonal and the high bits counted up to
flipping all of them.** -/
theorem sliceCount_eq (Tn : Fin 8 → Fin 8 → ℕ) (c : ℕ) :
    sliceCount Tn c =
      if (Finset.univ.filter fun x : Fin 8 => (c + Tn x x) % 2 = 0).card = 4 then
        2 * (Finset.univ.filter fun h => h 0 = false ∧ EntryOK Tn c (rStar Tn c) h).card
      else 0 := by
  unfold sliceCount
  simp_rw [diagOK_iff]
  split_ifs with h4
  · rw [Finset.sum_eq_single (rStar Tn c)]
    · rw [ite_eq_left (show rStar Tn c = rStar Tn c ∧ _ from ⟨rfl, h4⟩), card_entryOK]
    · intro r _ hr
      exact ite_eq_right (fun h : r = rStar Tn c ∧ _ => hr h.1)
    · simp
  · exact Finset.sum_eq_zero fun r _ => ite_eq_right (fun h : r = rStar Tn c ∧ _ => h4 h.2)

/-! ### Symmetric tables: the entries above the diagonal -/

/-- The weight of the entries above the diagonal. -/
def upperWeight (E : Fin 8 → Fin 8 → ℕ) : ℕ :=
  ∑ q ∈ Finset.univ.filter (fun q : Fin 8 × Fin 8 => q.1 < q.2), 65 ^ E q.1 q.2

theorem weight_eq_diag_upper (E : Fin 8 → Fin 8 → ℕ) (hE : ∀ x x', E x x' = E x' x) :
    weight E = ∑ x, 65 ^ E x x + 2 * upperWeight E := by
  have h1 : weight E = ∑ q : Fin 8 × Fin 8, 65 ^ E q.1 q.2 := by
    rw [weight, ← Finset.sum_product']; rfl
  have hsplit : ∀ q : Fin 8 × Fin 8, q.1 < q.2 ∨ q.1 = q.2 ∨ q.2 < q.1 := fun q => by
    rcases lt_trichotomy q.1 q.2 with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  rw [h1, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun q : Fin 8 × Fin 8 => q.1 < q.2),
    ← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter fun q : Fin 8 × Fin 8 => ¬ q.1 < q.2)
      (fun q => q.1 = q.2)]
  simp only [Finset.filter_filter]
  have hdiag : ∑ q ∈ Finset.univ.filter (fun q : Fin 8 × Fin 8 => ¬ q.1 < q.2 ∧ q.1 = q.2),
      65 ^ E q.1 q.2 = ∑ x, 65 ^ E x x := by
    refine Finset.sum_nbij' (fun q => q.1) (fun x => (x, x)) ?_ ?_ ?_ ?_ ?_
    · intro q _; simp
    · intro x _; simp
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      exact Prod.ext rfl hq.2
    · intro x _; rfl
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      rw [hq.2]
  have hlow : ∑ q ∈ Finset.univ.filter (fun q : Fin 8 × Fin 8 => ¬ q.1 < q.2 ∧ ¬ q.1 = q.2),
      65 ^ E q.1 q.2 = upperWeight E := by
    refine Finset.sum_nbij' (fun q => (q.2, q.1)) (fun q => (q.2, q.1)) ?_ ?_ ?_ ?_ ?_
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      rcases hsplit q with h | h | h
      · exact absurd h hq.1
      · exact absurd h hq.2
      · exact h
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      exact ⟨not_lt.mpr hq.le, fun h => (ne_of_lt hq) h.symm⟩
    · intro q _; rfl
    · intro q _; rfl
    · intro q _; exact congrArg (65 ^ ·) (hE q.1 q.2)
  rw [hdiag, hlow, upperWeight]
  ring

theorem entN_symm (Tn : Fin 8 → Fin 8 → ℕ) (hT : ∀ x x', Tn x x' = Tn x' x) (c : ℕ)
    (r h : Fin 8 → Bool) (x x' : Fin 8) : entN Tn c r h x x' = entN Tn c r h x' x := by
  unfold entN
  rw [hT]
  congr 1
  ring

/-- With the low bits fixed by the diagonal, the entries match exactly when the weight above
the diagonal is `1149340`. -/
theorem entryOK_rStar_iff (Tn : Fin 8 → Fin 8 → ℕ) (hT : ∀ x x', Tn x x' = Tn x' x) (c : ℕ)
    (h4 : (Finset.univ.filter fun x : Fin 8 => (c + Tn x x) % 2 = 0).card = 4)
    (h : Fin 8 → Bool) :
    EntryOK Tn c (rStar Tn c) h ↔ upperWeight (entN Tn c (rStar Tn c) h) = 1149340 := by
  have hd : ∑ x, 65 ^ entN Tn c (rStar Tn c) h x x = 4 + 4 * 65 := by
    have hv : ∀ x, 65 ^ entN Tn c (rStar Tn c) h x x =
        if (c + Tn x x) % 2 = 0 then 1 else 65 := by
      intro x
      rw [entN_diag, entN_rStar_diag]
      rcases Nat.mod_two_eq_zero_or_one (c + Tn x x) with h0 | h0 <;> simp [h0]
    rw [Finset.sum_congr rfl fun x _ => hv x, Finset.sum_ite, Finset.sum_const, Finset.sum_const,
      smul_eq_mul, smul_eq_mul, mul_one, h4, Finset.filter_not,
      Finset.card_sdiff_of_subset (Finset.filter_subset _ _), Finset.card_univ, Fintype.card_fin, h4]
  have ht : targetWeight = 2298944 := by norm_num [targetWeight]
  unfold EntryOK
  rw [weight_eq_diag_upper _ (entN_symm Tn hT c _ h), hd, ht]
  omega

/-- **The slice count for a symmetric table.** -/
theorem sliceCount_eq_upper (Tn : Fin 8 → Fin 8 → ℕ) (hT : ∀ x x', Tn x x' = Tn x' x) (c : ℕ) :
    sliceCount Tn c =
      if (Finset.univ.filter fun x : Fin 8 => (c + Tn x x) % 2 = 0).card = 4 then
        2 * (Finset.univ.filter fun h => h 0 = false ∧
          upperWeight (entN Tn c (rStar Tn c) h) = 1149340).card
      else 0 := by
  rw [sliceCount_eq]
  split_ifs with h4
  · rw [Finset.filter_congr fun h _ => and_congr_right fun _ => entryOK_rStar_iff Tn hT c h4 h]
  · rfl

/-! ### The systems of a model -/


/-- The table `β_p(a_x, a_x')` of a parameter and fibre sizes, in `ℕ`. -/
def sysTable (X : Model) (p : Fin X.P → ZMod 4) (s : Fin X.N → ℕ) (x x' : Fin 8) : ℕ :=
  (form X p (blockMap X s x) (blockMap X s x')).val

theorem sysTable_symm {X : Model} (hX : X.Valid) (p : Fin X.P → ZMod 4) (s : Fin X.N → ℕ)
    (x x' : Fin 8) :
    sysTable X p s x x' = sysTable X p s x' x := by
  rw [sysTable, sysTable, form_symm hX]

open Classical in
/-- **The number of systems of a model whose matrix has the entries and the diagonal entries of
the matrix of order eight**, among the systems whose fibre sizes have the property `Q`. -/
theorem natCard_sameEntries (X : Model) (Q : Comp X → Prop) [DecidablePred Q] :
    Nat.card {σ : Sys X // Q σ.2.1 ∧ SameEntries (sysMatrix X σ) orderEightComplex} =
      ∑ p : {p // Good X p}, ∑ s : Comp X,
        if Q s then ∑ c : Bool, sliceCount (sysTable X p.1 s.1) (cosetExp c).val else 0 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have h : ∀ σ : Sys X, (Q σ.2.1 ∧ SameEntries (sysMatrix X σ) orderEightComplex) ↔
      (Q σ.2.1 ∧ ExpMatch (tableExp (fun x x' => form X σ.1.1 (blockMap X σ.2.1.1 x)
        (blockMap X σ.2.1.1 x')) (cosetExp σ.2.2.1) σ.2.2.2)) := fun σ =>
    and_congr_right fun _ => sameEntries_iff _
  rw [Finset.filter_congr (fun σ _ => h σ), Finset.card_filter]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun s _ => ?_
  split_ifs with hQ
  · refine Finset.sum_congr rfl fun c _ => ?_
    have := card_expMatch (fun x x' => form X p.1 (blockMap X s.1 x) (blockMap X s.1 x'))
      (cosetExp c)
    rw [Finset.card_filter] at this
    simp only [hQ, true_and]
    exact this
  · simp [hQ]

end SymPlGH.Paper.Comparison
