module

public import SymPlGH.Even.Direct.EnclosedElim
public import SymPlGH.Even.Direct.CircleCutsInit

/-!
# The enclosed strands of an owner at the start of its fusion

Lemma 14.23 (the fusion starts from the owners of the disk in the owner form) and Lemma 14.23.

A strand enclosed by the second arm of a composite is enclosed by the composite, with the same start
(`Expr.enclosedStarts_comp_right_sub`, `Expr.enclosedCount_le_comp_right`). At the start of the fusion an owner
`J₀ (f_B ⊗ f_A)` of the disk has its vacuum coupons replaced by the identities of their words. A vacuum coupon of an
empty source and no table source joins no letter, and neither does an identity, and the two read the same letters; the
identity reads them at the source of the owner as well, so the replacement keeps the strands and encloses no new one
(`Expr.enclosedStarts_vacCoupon_left_sub`, `Expr.enclosedStarts_vacCoupon_right_sub`). After the respelling of the
occurrences, the owner at the start of its fusion encloses at most the strands of the owner
(`Expr.enclosedCount_factorSplit_le`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

namespace Expr

variable (ws : WordProgram) (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

/-- **A strand enclosed by the second arm of a composite is enclosed by the composite**, with the same start. -/
theorem enclosedStarts_comp_right_sub {f g : SymPlGH.Record.Direct.Expr} (hnd : (f.addresses ++ g.addresses).Nodup)
    {x : ℕ × ℕ} (hx : x ∈ enclosedStarts ws listOne tsrc g) : x ∈ enclosedStarts ws listOne tsrc (.comp f g) := by
  obtain ⟨hxg, hencl, hfirst⟩ := (mem_enclosedStarts ws listOne tsrc).mp hx
  have disj : ∀ {z : ℕ × ℕ}, z ∈ positions ws f → z ∉ positions ws g := fun hf hg =>
    disjoint_positions_append ws hnd hf hg
  have inG : ∀ {a}, Linked ws listOne tsrc g x a → a ∈ positions ws g := fun h => by
    rcases linked_mem ws listOne tsrc h with rfl | ⟨-, h'⟩
    · exact hxg
    · exact h'
  have noSrc : ∀ {y : ℕ × ℕ}, Linked ws listOne tsrc g x y → ∀ (k : ℕ) (z : ℕ × ℕ) (b : Bool),
      (srcPos ws g)[k]? = some (z, b) → z ≠ y := by
    intro y hxy k z b hz e
    subst e
    exact (hencl z hxy b).1 (List.mem_of_getElem? hz)
  have closed : ∀ a b, Linked ws listOne tsrc (.comp f g) a b →
      (Linked ws listOne tsrc g x a ↔ Linked ws listOne tsrc g x b) := by
    intro a b h
    induction h with
    | rel a b hab =>
        obtain ⟨φ, hJ⟩ := hab
        rcases hJ with hJ | hJ | ⟨k, c, d, hk, hk', -⟩
        · have ha : a ∈ positions ws f := (joins_mem ws listOne tsrc f hJ).1
          have hb : b ∈ positions ws f := (joins_mem ws listOne tsrc f hJ).2
          exact ⟨fun h => absurd (inG h) (disj ha), fun h => absurd (inG h) (disj hb)⟩
        · exact ⟨fun h => Relation.EqvGen.trans _ _ _ h (Relation.EqvGen.rel _ _ ⟨φ, hJ⟩),
            fun h => Relation.EqvGen.trans _ _ _ h (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨φ, hJ⟩))⟩
        · have ha : a ∈ positions ws f := mem_positions_of_tgtPos ws (xb := (a, c)) (List.mem_of_getElem? hk)
          exact ⟨fun h => absurd (inG h) (disj ha), fun h => absurd rfl (noSrc h k b d hk')⟩
    | refl => exact Iff.rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have back : ∀ {y : ℕ × ℕ}, Linked ws listOne tsrc (.comp f g) x y → Linked ws listOne tsrc g x y := fun hxy =>
    (closed _ _ hxy).mp (Relation.EqvGen.refl _)
  have hxf : x ∉ positions ws f := fun h => disj h hxg
  refine (mem_enclosedStarts ws listOne tsrc).mpr ⟨by rw [positions_comp_append]; exact List.mem_append_right _ hxg,
    fun y hxy b => ⟨fun hs => disj (mem_positions_of_srcEnds ws hs) (inG (back hxy)),
      fun ht => (hencl y (back hxy) b).2 ht⟩, fun z hz hxz => ?_⟩
  have hzg := back hxz
  have hzf : z ∉ positions ws f := fun h => disj h (inG hzg)
  rw [positions_comp_append, idxOf_append_right' hxf, idxOf_append_right' hzf]
  have := hfirst z (inG hzg) hzg
  omega

/-- A composite with distinct addresses encloses at least as many strands as its right factor. -/
theorem length_enclosedStarts_le_comp_right {f g : SymPlGH.Record.Direct.Expr}
    (hnd : (f.addresses ++ g.addresses).Nodup) :
    (enclosedStarts ws listOne tsrc g).length ≤ (enclosedStarts ws listOne tsrc (.comp f g)).length :=
  List.Subperm.length_le (List.Nodup.subperm (nodup_enclosedStarts ws listOne tsrc (List.nodup_append.mp hnd).2.1)
    fun _ hx => enclosedStarts_comp_right_sub ws listOne tsrc hnd hx)

/-- **The enclosed strands of the second arm of a composite are enclosed strands of the composite.** -/
theorem enclosedCount_le_comp_right {f g : SymPlGH.Record.Direct.Expr} (hw : (Expr.comp f g).Within ws.length) :
    enclosedCount ws listOne tsrc g ≤ enclosedCount ws listOne tsrc (.comp f g) := by
  have hM : f.addresses.length + g.addresses.length = (Expr.comp f g).addresses.length := by
    simp [addresses]
  have hnd := nodup_addresses_respellFrom (r := .comp f g) hw 0
  unfold enclosedCount
  have e : (respellFrom ws.length 0 (Expr.comp f g)).2 =
      .comp (respellFrom ws.length 0 f).2 (respellFrom ws.length (0 + f.addresses.length) g).2 := by
    simp only [respellFrom, respellFrom_fst]
  rw [e] at hnd ⊢
  have h := length_enclosedStarts_le_comp_right (respellWords ws (Expr.comp f g).addresses.length) listOne tsrc
    hnd (f := (respellFrom ws.length 0 f).2) (g := (respellFrom ws.length (0 + f.addresses.length) g).2)
  rw [length_enclosedStarts_respellFrom ws listOne tsrc hw.2 (by omega)] at h
  exact h

/-- **Two recipes with the same joins and the same letters, the second reading more letters at its source and target,
enclose at most the strands of the first.** -/
theorem enclosedStarts_sub_of_same {r₁ r₂ : SymPlGH.Record.Direct.Expr}
    (hJ : ∀ x y φ, Joins ws listOne tsrc r₁ x y φ ↔ Joins ws listOne tsrc r₂ x y φ)
    (hP : positions ws r₁ = positions ws r₂) (hS : ∀ e, e ∈ srcEnds ws r₁ → e ∈ srcEnds ws r₂)
    (hT : ∀ e, e ∈ tgtEnds ws r₁ → e ∈ tgtEnds ws r₂) {z : ℕ × ℕ} (hz : z ∈ enclosedStarts ws listOne tsrc r₂) :
    z ∈ enclosedStarts ws listOne tsrc r₁ := by
  have hL : ∀ x y, Linked ws listOne tsrc r₁ x y ↔ Linked ws listOne tsrc r₂ x y := fun x y =>
    ⟨fun h => eqvGen_image id (fun a b ⟨φ, hab⟩ => Relation.EqvGen.rel _ _ ⟨φ, (hJ a b φ).mp hab⟩) h,
      fun h => eqvGen_image id (fun a b ⟨φ, hab⟩ => Relation.EqvGen.rel _ _ ⟨φ, (hJ a b φ).mpr hab⟩) h⟩
  obtain ⟨hpos, hencl, hfirst⟩ := (mem_enclosedStarts ws listOne tsrc).mp hz
  refine (mem_enclosedStarts ws listOne tsrc).mpr ⟨hP ▸ hpos, fun w hw b =>
    ⟨fun hs => (hencl w ((hL z w).mp hw) b).1 (hS _ hs), fun ht => (hencl w ((hL z w).mp hw) b).2 (hT _ ht)⟩,
    fun w hw hzw => ?_⟩
  rw [hP] at hw ⊢
  exact hfirst w hw ((hL z w).mp hzw)

/-- **A vacuum coupon in the first place of the factors, read as the identity of its word, encloses no new
strand.** -/
theorem enclosedStarts_vacCoupon_left_sub {l x y : ℕ} (hx : ws.word x = [])
    (ht : ∀ j, tsrc l 0 (ws.word y).length j = none) (B J : SymPlGH.Record.Direct.Expr) {z : ℕ × ℕ}
    (hz : z ∈ enclosedStarts ws listOne tsrc (.comp (.tensor (.identity y) B) J)) :
    z ∈ enclosedStarts ws listOne tsrc (.comp (.tensor (.coupon l x y) B) J) := by
  refine enclosedStarts_sub_of_same ws listOne tsrc (r₁ := .comp (.tensor (.coupon l x y) B) J)
    (r₂ := .comp (.tensor (.identity y) B) J) (fun a b φ => ?_) ?_ (fun e he => ?_) (fun e he => he) hz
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
  · simp [positions, addresses, posWord, hx]
  · simp only [srcEnds, srcPos, posWord, hx, List.length_nil, List.range_zero, List.map_nil, List.nil_append]
      at he ⊢
    exact List.mem_append_right _ he

/-- **A vacuum coupon in the second place of the factors, read as the identity of its word, encloses no new
strand.** -/
theorem enclosedStarts_vacCoupon_right_sub {l x y : ℕ} (hx : ws.word x = [])
    (ht : ∀ j, tsrc l 0 (ws.word y).length j = none) (A J : SymPlGH.Record.Direct.Expr) {z : ℕ × ℕ}
    (hz : z ∈ enclosedStarts ws listOne tsrc (.comp (.tensor A (.identity y)) J)) :
    z ∈ enclosedStarts ws listOne tsrc (.comp (.tensor A (.coupon l x y)) J) := by
  refine enclosedStarts_sub_of_same ws listOne tsrc (r₁ := .comp (.tensor A (.coupon l x y)) J)
    (r₂ := .comp (.tensor A (.identity y)) J) (fun a b φ => ?_) ?_ (fun e he => ?_) (fun e he => he) hz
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
  · simp [positions, addresses, posWord, hx]
  · simp only [srcEnds, srcPos, posWord, hx, List.length_nil, List.range_zero, List.map_nil, List.append_nil]
      at he ⊢
    exact List.mem_append_left _ he

/-- Removing an empty left vacuum coupon does not increase the enclosed starts. -/
theorem length_enclosedStarts_vacCoupon_left_le {l x y : ℕ} (hx : ws.word x = [])
    (ht : ∀ j, tsrc l 0 (ws.word y).length j = none) (B J : SymPlGH.Record.Direct.Expr)
    (hnd : (Expr.comp (.tensor (.identity y) B) J).addresses.Nodup) :
    (enclosedStarts ws listOne tsrc (.comp (.tensor (.identity y) B) J)).length ≤
      (enclosedStarts ws listOne tsrc (.comp (.tensor (.coupon l x y) B) J)).length :=
  List.Subperm.length_le (List.Nodup.subperm (nodup_enclosedStarts ws listOne tsrc hnd)
    fun _ hz => enclosedStarts_vacCoupon_left_sub ws listOne tsrc hx ht B J hz)

/-- Removing an empty right vacuum coupon does not increase the enclosed starts. -/
theorem length_enclosedStarts_vacCoupon_right_le {l x y : ℕ} (hx : ws.word x = [])
    (ht : ∀ j, tsrc l 0 (ws.word y).length j = none) (A J : SymPlGH.Record.Direct.Expr)
    (hnd : (Expr.comp (.tensor A (.identity y)) J).addresses.Nodup) :
    (enclosedStarts ws listOne tsrc (.comp (.tensor A (.identity y)) J)).length ≤
      (enclosedStarts ws listOne tsrc (.comp (.tensor A (.coupon l x y)) J)).length :=
  List.Subperm.length_le (List.Nodup.subperm (nodup_enclosedStarts ws listOne tsrc hnd)
    fun _ hz => enclosedStarts_vacCoupon_right_sub ws listOne tsrc hx ht A J hz)

/-- **A vacuum coupon among the first factors of an owner, read as the identity of its word, encloses no new strand**
after the respelling of the occurrences. -/
theorem enclosedCount_vacCoupon_left_le {l x y : ℕ} (hx : ws.word x = [])
    (ht : ∀ j, tsrc l 0 (ws.word y).length j = none) {B J : SymPlGH.Record.Direct.Expr}
    (hw : (Expr.comp (.tensor (.coupon l x y) B) J).Within ws.length) :
    enclosedCount ws listOne tsrc (.comp (.tensor (.identity y) B) J) ≤
      enclosedCount ws listOne tsrc (.comp (.tensor (.coupon l x y) B) J) := by
  set N := ws.length with hN
  set M := (Expr.comp (.tensor (.coupon l x y) B) J).addresses.length with hM
  have hw₂ : (Expr.comp (.tensor (.identity y) B) J).Within N := ⟨⟨hw.1.1.2, hw.1.2⟩, hw.2⟩
  have hlen : (Expr.comp (.tensor (.identity y) B) J).addresses.length + 1 = M := by
    simp [hM, addresses]
  rw [← length_enclosedStarts_respellFrom ws listOne tsrc hw₂ (k := 1) (M := M) (by omega)]
  have hnd := nodup_addresses_respellFrom hw₂ 1
  unfold enclosedCount
  have e₁ : (respellFrom N 0 (Expr.comp (.tensor (.coupon l x y) B) J)).2 =
      .comp (.tensor (.coupon l (1 * N + x) (2 * N + y)) (respellFrom N 2 B).2)
        (respellFrom N (2 + B.addresses.length) J).2 := by
    simp only [respellFrom, respellFrom_fst]
  have e₂ : (respellFrom N 1 (Expr.comp (.tensor (.identity y) B) J)).2 =
      .comp (.tensor (.identity (2 * N + y)) (respellFrom N 2 B).2) (respellFrom N (2 + B.addresses.length) J).2 := by
    simp only [respellFrom, respellFrom_fst]
  rw [e₁, e₂]
  rw [e₂] at hnd
  have hMpos : 1 < M := by simp [hM, addresses]
  have cx := (copyRel_respellWords ws M 0 (by omega) x hw.1.1.1).word
  have cy := (copyRel_respellWords ws M 1 (by omega) y hw.1.1.2).word
  simp only [Nat.zero_add, Nat.one_add] at cx cy
  exact length_enclosedStarts_vacCoupon_left_le (respellWords ws M) listOne tsrc (by rw [cx]; exact hx)
    (by rw [show 2 * N + y = (1 + 1) * N + y by ring, cy]; exact ht) _ _ hnd

/-- **A vacuum coupon among the second factors of an owner, read as the identity of its word, encloses no new
strand** after the respelling of the occurrences. -/
theorem enclosedCount_vacCoupon_right_le {l x y : ℕ} (hx : ws.word x = [])
    (ht : ∀ j, tsrc l 0 (ws.word y).length j = none) {A J : SymPlGH.Record.Direct.Expr}
    (hw : (Expr.comp (.tensor A (.coupon l x y)) J).Within ws.length) :
    enclosedCount ws listOne tsrc (.comp (.tensor A (.identity y)) J) ≤
      enclosedCount ws listOne tsrc (.comp (.tensor A (.coupon l x y)) J) := by
  set N := ws.length with hN
  set a := A.addresses.length with ha
  set M₁ := (Expr.comp (.tensor A (.coupon l x y)) J).addresses.length with hM₁
  set M₂ := (Expr.comp (.tensor A (.identity y)) J).addresses.length with hM₂
  have hw₂ : (Expr.comp (.tensor A (.identity y)) J).Within N := ⟨⟨hw.1.1, hw.1.2.2⟩, hw.2⟩
  have hMM : M₂ + 1 = M₁ := by
    simp [hM₁, hM₂, addresses]
    omega
  have hNpos : 0 < N := lt_of_le_of_lt (Nat.zero_le _) hw.1.2.1
  unfold enclosedCount
  have e₁ : (respellFrom N 0 (Expr.comp (.tensor A (.coupon l x y)) J)).2 =
      .comp (.tensor (respellFrom N 0 A).2 (.coupon l ((a + 1) * N + x) ((a + 2) * N + y)))
        (respellFrom N (a + 2) J).2 := by
    simp only [respellFrom, respellFrom_fst, ha]
    ring_nf
  have e₂ : (respellFrom N 0 (Expr.comp (.tensor A (.identity y)) J)).2 =
      .comp (.tensor (respellFrom N 0 A).2 (.identity ((a + 1) * N + y))) (respellFrom N (a + 1) J).2 := by
    simp only [respellFrom, respellFrom_fst, ha]
    ring_nf
  have hnd₂ := nodup_addresses_respellFrom hw₂ 0
  rw [e₁, e₂]
  rw [e₂] at hnd₂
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
  have hlen := length_enclosedStarts_renameWords listOne tsrc hkept hinj
  rw [hren] at hlen
  rw [← hlen]
  have hnd₁ : (Expr.comp (.tensor (respellFrom N 0 A).2 (.identity ((a + 2) * N + y)))
      (respellFrom N (a + 2) J).2).addresses.Nodup := by
    rw [← hren, addresses_renameWords]
    exact hnd₂.map_on fun b hb c hc e => hinj b hb c hc e
  have cx := (copyRel_respellWords ws M₁ a (by simp [hM₁, ha, addresses]) x hw.1.2.1).word
  have cy := (copyRel_respellWords ws M₁ (a + 1) (by simp [hM₁, ha, addresses]) y hw.1.2.2).word
  exact length_enclosedStarts_vacCoupon_right_le (respellWords ws M₁) listOne tsrc (by rw [cx]; exact hx)
    (by rw [show (a + 2) * N + y = (a + 1 + 1) * N + y by ring, cy]; exact ht) _ _ hnd₁

open SymPlGH.Record.Direct.ReplayTable.FoldedExtraction in
/-- **An owner at the start of its fusion encloses at most the strands of the owner** (Section 14): its vacuum
coupons, of an empty source and no table source, read as the identities of their words. -/
theorem enclosedCount_factorSplit_le {vb va J₀ : SymPlGH.Record.Direct.Expr}
    (hw : (Expr.comp (.tensor vb va) J₀).Within ws.length)
    (tb : ∀ l x y, vb = .coupon l x y → ws.word x = [] ∧ ∀ j, tsrc l 0 (ws.word y).length j = none)
    (ta : ∀ l x y, va = .coupon l x y → ws.word x = [] ∧ ∀ j, tsrc l 0 (ws.word y).length j = none) :
    enclosedCount ws listOne tsrc (.comp (.tensor (factorSplit vb).2 (factorSplit va).2) J₀) ≤
      enclosedCount ws listOne tsrc (.comp (.tensor vb va) J₀) := by
  have hb : enclosedCount ws listOne tsrc (.comp (.tensor (factorSplit vb).2 va) J₀) ≤
      enclosedCount ws listOne tsrc (.comp (.tensor vb va) J₀) := by
    cases vb with
    | coupon l x y =>
        obtain ⟨hx, ht⟩ := tb l x y rfl
        exact enclosedCount_vacCoupon_left_le ws listOne tsrc hx ht hw
    | identity w => exact le_refl _
    | cup w => exact le_refl _
    | cap w => exact le_refl _
    | comp f g => exact le_refl _
    | tensor f g => exact le_refl _
  have hw' : (Expr.comp (.tensor (factorSplit vb).2 va) J₀).Within ws.length := by
    refine ⟨⟨?_, hw.1.2⟩, hw.2⟩
    cases vb with
    | coupon l x y => exact hw.1.1.2
    | identity w => exact hw.1.1
    | cup w => exact hw.1.1
    | cap w => exact hw.1.1
    | comp f g => exact hw.1.1
    | tensor f g => exact hw.1.1
  refine le_trans ?_ hb
  cases va with
  | coupon l x y =>
      obtain ⟨hx, ht⟩ := ta l x y rfl
      exact enclosedCount_vacCoupon_right_le ws listOne tsrc hx ht hw'
  | identity w => exact le_refl _
  | cup w => exact le_refl _
  | cap w => exact le_refl _
  | comp f g => exact le_refl _
  | tensor f g => exact le_refl _

end Expr

end SymPlGH.Record.Direct
