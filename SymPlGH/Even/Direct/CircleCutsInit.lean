module

public import SymPlGH.Even.Direct.CircleCutsComp
public import SymPlGH.Even.Direct.FuseConnPlaces

/-!
# The circles of an owner at the start of its fusion

Lemma 14.23 (the fusion starts from the owners of the disk in the owner form) and Lemma 14.34.

At the start of the fusion an owner `J₀ (f_B ⊗ f_A)` of the disk has its vacuum coupons replaced by the identities of
their words. A vacuum coupon of an empty source and no table source joins no letter and gives no letter a partner, and
neither does an identity; the two read the same letters at their targets and no cap. So the replacement keeps the joins,
the partners and the read cap letters of the recipe, hence its circle cuts (`Expr.circleCutsOf_eq_of_same`); after the
respelling of the occurrences, the identity reads the copy of the word that the coupon read
(`Expr.cutCount_factorSplit`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

namespace Expr

variable (ws : WordProgram) (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (rail : Letter → Bool)

/-- **Two recipes with the same joins, the same partners and the same read cap letters have the same circle cuts.** -/
theorem circleCutsOf_eq_of_same {r₁ r₂ : SymPlGH.Record.Direct.Expr}
    (hJ : ∀ x y φ, Joins ws listOne tsrc r₁ x y φ ↔ Joins ws listOne tsrc r₂ x y φ)
    (hP : ∀ e, joinPartner ws listOne tsrc r₁ e = joinPartner ws listOne tsrc r₂ e)
    (hC : capLetters ws rail r₁ = capLetters ws rail r₂) :
    circleCutsOf ws listOne tsrc rail r₁ = circleCutsOf ws listOne tsrc rail r₂ := by
  classical
  have hL : ∀ x y, Linked ws listOne tsrc r₁ x y ↔ Linked ws listOne tsrc r₂ x y := fun x y =>
    ⟨fun h => eqvGen_image id (fun a b ⟨φ, hab⟩ => Relation.EqvGen.rel _ _ ⟨φ, (hJ a b φ).mp hab⟩) h,
      fun h => eqvGen_image id (fun a b ⟨φ, hab⟩ => Relation.EqvGen.rel _ _ ⟨φ, (hJ a b φ).mpr hab⟩) h⟩
  unfold circleCutsOf InnerLetter
  rw [hC]
  refine List.filter_congr fun x _ => ?_
  simp only [hL, hP]

/-- A coupon of an empty source without a table source joins no letter. -/
theorem not_joins_vacCoupon {l x y : ℕ} (hx : ws.word x = []) (ht : ∀ j, tsrc l 0 (ws.word y).length j = none)
    {a b : ℕ × ℕ} {φ : Bool} : ¬ Joins ws listOne tsrc (.coupon l x y) a b φ := by
  rintro ⟨-, j, i, -, -, h, -⟩
  rw [hx, List.length_nil, ht j] at h
  cases h

/-- A coupon of an empty source without a table source gives no end a partner. -/
theorem joinPartner_vacCoupon {l x y : ℕ} (hx : ws.word x = []) (ht : ∀ j, tsrc l 0 (ws.word y).length j = none)
    (e : (ℕ × ℕ) × Bool) : joinPartner ws listOne tsrc (.coupon l x y) e = none := by
  simp only [joinPartner, hx, List.length_nil, ht, Nat.not_lt_zero, and_false, ↓reduceIte]
  split_ifs <;> rfl

/-- **A vacuum coupon in the first place of the factors keeps the circle cuts when read as the identity.** -/
theorem circleCutsOf_vacCoupon_left {l x y : ℕ} (hx : ws.word x = []) (ht : ∀ j, tsrc l 0 (ws.word y).length j = none)
    (B J : SymPlGH.Record.Direct.Expr) :
    circleCutsOf ws listOne tsrc rail (.comp (.tensor (.coupon l x y) B) J) =
      circleCutsOf ws listOne tsrc rail (.comp (.tensor (.identity y) B) J) := by
  refine circleCutsOf_eq_of_same ws listOne tsrc rail (fun a b φ => ?_) (fun e => ?_) ?_
  · simp only [Joins, tgtPos]
    constructor
    · rintro ((h | h) | h | h)
      · exact absurd h (not_joins_vacCoupon ws listOne tsrc hx ht)
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    · rintro ((h | h) | h | h)
      · exact h.elim
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
  · rw [joinPartner_comp, joinPartner_comp, joinPartner_tensor, joinPartner_tensor,
      joinPartner_vacCoupon ws listOne tsrc hx ht]
    rfl
  · simp [capLetters, capAddrs]

/-- **A vacuum coupon in the second place of the factors keeps the circle cuts when read as the identity.** -/
theorem circleCutsOf_vacCoupon_right {l x y : ℕ} (hx : ws.word x = []) (ht : ∀ j, tsrc l 0 (ws.word y).length j = none)
    (A J : SymPlGH.Record.Direct.Expr) :
    circleCutsOf ws listOne tsrc rail (.comp (.tensor A (.coupon l x y)) J) =
      circleCutsOf ws listOne tsrc rail (.comp (.tensor A (.identity y)) J) := by
  refine circleCutsOf_eq_of_same ws listOne tsrc rail (fun a b φ => ?_) (fun e => ?_) ?_
  · simp only [Joins, tgtPos]
    constructor
    · rintro ((h | h) | h | h)
      · exact Or.inl (Or.inl h)
      · exact absurd h (not_joins_vacCoupon ws listOne tsrc hx ht)
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    · rintro ((h | h) | h | h)
      · exact Or.inl (Or.inl h)
      · exact h.elim
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
  · rw [joinPartner_comp, joinPartner_comp, joinPartner_tensor, joinPartner_tensor,
      joinPartner_vacCoupon ws listOne tsrc hx ht]
    rfl
  · simp [capLetters, capAddrs]

/-- Renaming the words of a recipe depends only on the renaming at its addresses. -/
theorem renameWords_congr {g h : ℕ → ℕ} :
    ∀ r : SymPlGH.Record.Direct.Expr, (∀ a ∈ r.addresses, g a = h a) → r.renameWords g = r.renameWords h
  | .coupon l s t, e => by simp only [renameWords, e s (by simp [addresses]), e t (by simp [addresses])]
  | .identity w, e => by simp only [renameWords, e w (by simp [addresses])]
  | .cup w, e => by simp only [renameWords, e w (by simp [addresses])]
  | .cap w, e => by simp only [renameWords, e w (by simp [addresses])]
  | .comp f k, e => by
      simp only [renameWords, renameWords_congr f fun a ha => e a (List.mem_append_left _ ha),
        renameWords_congr k fun a ha => e a (List.mem_append_right _ ha)]
  | .tensor f k, e => by
      simp only [renameWords, renameWords_congr f fun a ha => e a (List.mem_append_left _ ha),
        renameWords_congr k fun a ha => e a (List.mem_append_right _ ha)]

/-- The addresses of the respelling of a recipe from the occurrence `k` read the copies `k + 1` and later. -/
theorem addresses_respellFrom_bounds {N k : ℕ} {r : SymPlGH.Record.Direct.Expr} (hw : r.Within N) {b : ℕ}
    (hb : b ∈ (respellFrom N k r).2.addresses) : (k + 1) * N ≤ b ∧ b < (k + r.addresses.length + 1) * N := by
  obtain ⟨i, hi, rfl⟩ := mem_addresses_respellFrom hb
  have ha : r.addresses[i] < N := addresses_lt r hw _ (List.getElem_mem hi)
  constructor
  · have : (k + 1) * N ≤ (k + i + 1) * N := Nat.mul_le_mul_right _ (by omega)
    omega
  · have : (k + i + 2) * N ≤ (k + r.addresses.length + 1) * N := Nat.mul_le_mul_right _ (by omega)
    have h₂ : (k + i + 1) * N + r.addresses[i] < (k + i + 2) * N := by nlinarith
    omega

/-- **A vacuum coupon among the first factors of an owner keeps the circle cuts when read as the identity of its
word.** -/
theorem cutCount_vacCoupon_left {l x y : ℕ} (hx : ws.word x = []) (ht : ∀ j, tsrc l 0 (ws.word y).length j = none)
    {B J : SymPlGH.Record.Direct.Expr} (hw : (Expr.comp (.tensor (.coupon l x y) B) J).Within ws.length) :
    cutCount ws listOne tsrc rail (.comp (.tensor (.coupon l x y) B) J) =
      cutCount ws listOne tsrc rail (.comp (.tensor (.identity y) B) J) := by
  set N := ws.length with hN
  set M := (Expr.comp (.tensor (.coupon l x y) B) J).addresses.length with hM
  have hw₂ : (Expr.comp (.tensor (.identity y) B) J).Within N := ⟨⟨hw.1.1.2, hw.1.2⟩, hw.2⟩
  have hlen : (Expr.comp (.tensor (.identity y) B) J).addresses.length + 1 = M := by
    simp [hM, addresses]
  rw [← length_circleCutsOf_respellFrom ws listOne tsrc rail hw₂ (k := 1) (M := M) (by omega)]
  unfold cutCount
  have e₁ : (respellFrom N 0 (Expr.comp (.tensor (.coupon l x y) B) J)).2 =
      .comp (.tensor (.coupon l (1 * N + x) (2 * N + y)) (respellFrom N 2 B).2)
        (respellFrom N (2 + B.addresses.length) J).2 := by
    simp only [respellFrom, respellFrom_fst]
  have e₂ : (respellFrom N 1 (Expr.comp (.tensor (.identity y) B) J)).2 =
      .comp (.tensor (.identity (2 * N + y)) (respellFrom N 2 B).2) (respellFrom N (2 + B.addresses.length) J).2 := by
    simp only [respellFrom, respellFrom_fst]
  rw [e₁, e₂]
  have hMpos : 1 < M := by simp [hM, addresses]
  have cx := (copyRel_respellWords ws M 0 (by omega) x hw.1.1.1).word
  have cy := (copyRel_respellWords ws M 1 (by omega) y hw.1.1.2).word
  simp only [Nat.zero_add, Nat.one_add] at cx cy
  rw [circleCutsOf_vacCoupon_left (respellWords ws M) listOne tsrc rail (by rw [cx]; exact hx)
    (by rw [show 2 * N + y = (1 + 1) * N + y by ring, cy]; exact ht)]

/-- **A vacuum coupon among the second factors of an owner keeps the circle cuts when read as the identity of its
word.** -/
theorem cutCount_vacCoupon_right {l x y : ℕ} (hx : ws.word x = []) (ht : ∀ j, tsrc l 0 (ws.word y).length j = none)
    {A J : SymPlGH.Record.Direct.Expr} (hw : (Expr.comp (.tensor A (.coupon l x y)) J).Within ws.length) :
    cutCount ws listOne tsrc rail (.comp (.tensor A (.coupon l x y)) J) =
      cutCount ws listOne tsrc rail (.comp (.tensor A (.identity y)) J) := by
  set N := ws.length with hN
  set a := A.addresses.length with ha
  set M₁ := (Expr.comp (.tensor A (.coupon l x y)) J).addresses.length with hM₁
  set M₂ := (Expr.comp (.tensor A (.identity y)) J).addresses.length with hM₂
  have hw₂ : (Expr.comp (.tensor A (.identity y)) J).Within N := ⟨⟨hw.1.1, hw.1.2.2⟩, hw.2⟩
  have hMM : M₂ + 1 = M₁ := by
    simp [hM₁, hM₂, addresses]
    omega
  have hNpos : 0 < N := lt_of_le_of_lt (Nat.zero_le _) hw.1.2.1
  unfold cutCount
  have e₁ : (respellFrom N 0 (Expr.comp (.tensor A (.coupon l x y)) J)).2 =
      .comp (.tensor (respellFrom N 0 A).2 (.coupon l ((a + 1) * N + x) ((a + 2) * N + y)))
        (respellFrom N (a + 2) J).2 := by
    simp only [respellFrom, respellFrom_fst, ha]
    ring_nf
  have e₂ : (respellFrom N 0 (Expr.comp (.tensor A (.identity y)) J)).2 =
      .comp (.tensor (respellFrom N 0 A).2 (.identity ((a + 1) * N + y))) (respellFrom N (a + 1) J).2 := by
    simp only [respellFrom, respellFrom_fst, ha]
    ring_nf
  rw [e₁, e₂]
  -- the renaming moving the copies after those of the first factors by one copy
  let σ : ℕ → ℕ := fun b => if b < (a + 1) * N then b else b + N
  have hA : ((respellFrom N 0 A).2).renameWords σ = (respellFrom N 0 A).2 := by
    refine (renameWords_congr _ fun b hb => ?_).trans (renameWords_id _)
    have := (addresses_respellFrom_bounds hw.1.1 hb).2
    simp only [σ, show b < (a + 1) * N by simpa [ha] using this, ↓reduceIte, id]
  have hJ : ((respellFrom N (a + 1) J).2).renameWords σ = (respellFrom N (a + 2) J).2 := by
    rw [show a + 2 = 1 + (a + 1) by omega, respellFrom_add N J 1 (a + 1)]
    refine renameWords_congr _ fun b hb => ?_
    have := (addresses_respellFrom_bounds hw.2 hb).1
    have h₂ : (a + 1) * N ≤ (a + 1 + 1) * N := Nat.mul_le_mul_right _ (by omega)
    simp only [σ, show ¬ b < (a + 1) * N by omega, ↓reduceIte, Nat.one_mul]
  have hy : σ ((a + 1) * N + y) = (a + 2) * N + y := by
    simp only [σ, show ¬ (a + 1) * N + y < (a + 1) * N by omega, ↓reduceIte]
    ring
  have hren : (Expr.comp (.tensor (respellFrom N 0 A).2 (.identity ((a + 1) * N + y)))
      (respellFrom N (a + 1) J).2).renameWords σ =
      .comp (.tensor (respellFrom N 0 A).2 (.identity ((a + 2) * N + y))) (respellFrom N (a + 2) J).2 := by
    simp only [renameWords, hA, hJ, hy]
  -- the renaming keeps the words and is injective
  have hkept : WordsKept (respellWords ws M₂) (respellWords ws M₁) σ
      (.comp (.tensor (respellFrom N 0 A).2 (.identity ((a + 1) * N + y))) (respellFrom N (a + 1) J).2) := by
    intro b hb
    have hb' : b ∈ (respellFrom N 0 (Expr.comp (.tensor A (.identity y)) J)).2.addresses := by rw [e₂]; exact hb
    obtain ⟨i, hi, rfl⟩ := mem_addresses_respellFrom hb'
    have hlt : (Expr.comp (.tensor A (.identity y)) J).addresses[i] < N := addresses_lt _ hw₂ _ (List.getElem_mem hi)
    have c₂ := (copyRel_respellWords ws M₂ (0 + i) (by omega) _ hlt).word
    by_cases hc : (0 + i + 1) * N + (Expr.comp (.tensor A (.identity y)) J).addresses[i] < (a + 1) * N
    · simp only [σ, hc, ↓reduceIte]
      rw [(copyRel_respellWords ws M₁ (0 + i) (by omega) _ hlt).word, c₂]
    · simp only [σ, hc, ↓reduceIte]
      rw [show (0 + i + 1) * N + (Expr.comp (.tensor A (.identity y)) J).addresses[i] + N =
          (0 + i + 1 + 1) * N + (Expr.comp (.tensor A (.identity y)) J).addresses[i] by ring,
        (copyRel_respellWords ws M₁ (0 + i + 1) (by omega) _ hlt).word, c₂]
  have hinj : AddrInj σ
      (.comp (.tensor (respellFrom N 0 A).2 (.identity ((a + 1) * N + y))) (respellFrom N (a + 1) J).2) := by
    intro b _ c _ e
    simp only [σ] at e
    split_ifs at e <;> omega
  have hlen := length_circleCutsOf_renameWords listOne tsrc rail hkept hinj
  rw [hren] at hlen
  rw [← hlen]
  have cx := (copyRel_respellWords ws M₁ a (by simp [hM₁, ha, addresses]) x hw.1.2.1).word
  have cy := (copyRel_respellWords ws M₁ (a + 1) (by simp [hM₁, ha, addresses]) y hw.1.2.2).word
  rw [circleCutsOf_vacCoupon_right (respellWords ws M₁) listOne tsrc rail (by rw [cx]; exact hx)
    (by rw [show (a + 2) * N + y = (a + 1 + 1) * N + y by ring, cy]; exact ht)]

open SymPlGH.Record.Direct.ReplayTable.FoldedExtraction in
/-- **An owner at the start of its fusion has the circle cuts of the owner** (Section 14): its vacuum coupons, of an
empty source and no table source, read as the identities of their words. -/
theorem cutCount_factorSplit {vb va J₀ : SymPlGH.Record.Direct.Expr}
    (hw : (Expr.comp (.tensor vb va) J₀).Within ws.length)
    (tb : ∀ l x y, vb = .coupon l x y → ws.word x = [] ∧ ∀ j, tsrc l 0 (ws.word y).length j = none)
    (ta : ∀ l x y, va = .coupon l x y → ws.word x = [] ∧ ∀ j, tsrc l 0 (ws.word y).length j = none) :
    cutCount ws listOne tsrc rail (.comp (.tensor (factorSplit vb).2 (factorSplit va).2) J₀) =
      cutCount ws listOne tsrc rail (.comp (.tensor vb va) J₀) := by
  have hb : cutCount ws listOne tsrc rail (.comp (.tensor (factorSplit vb).2 va) J₀) =
      cutCount ws listOne tsrc rail (.comp (.tensor vb va) J₀) := by
    cases vb with
    | coupon l x y =>
        obtain ⟨hx, ht⟩ := tb l x y rfl
        exact (cutCount_vacCoupon_left ws listOne tsrc rail hx ht hw).symm
    | identity w => rfl
    | cup w => rfl
    | cap w => rfl
    | comp f g => rfl
    | tensor f g => rfl
  have hw' : (Expr.comp (.tensor (factorSplit vb).2 va) J₀).Within ws.length := by
    refine ⟨⟨?_, hw.1.2⟩, hw.2⟩
    cases vb with
    | coupon l x y => exact hw.1.1.2
    | identity w => exact hw.1.1
    | cup w => exact hw.1.1
    | cap w => exact hw.1.1
    | comp f g => exact hw.1.1
    | tensor f g => exact hw.1.1
  rw [← hb]
  cases va with
  | coupon l x y =>
      obtain ⟨hx, ht⟩ := ta l x y rfl
      exact (cutCount_vacCoupon_right ws listOne tsrc rail hx ht hw').symm
  | identity w => rfl
  | cup w => rfl
  | cap w => rfl
  | comp f g => rfl
  | tensor f g => rfl

end Expr

end SymPlGH.Record.Direct
