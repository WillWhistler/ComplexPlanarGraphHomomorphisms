module

public import SymPlGH.Even.Direct.TerminalEnds

/-!
# The strands of a recipe join the places of its boundary

Lemma 14.23 (a strand is a path through the nodes with one start; it ends at a
leg of a bounded coupon that is not a continuation).

Two places of the boundary of a recipe whose letters lie on one strand are equal or joined by a strand of the recipe
(`Expr.conn_of_linked`): in a table the letters of one strand are a continued output and its source, every letter
being continued at most once; the identities, cups and caps join no letters; a tensor product joins no letter of one arm
to a letter of the other; and in a composite the places of the arms on one strand meet through the middle word.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

local notation "Recipe" => SymPlGH.Record.Direct.Expr

namespace Expr

variable (ws : WordProgram) (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

/-- Two letters of a recipe on one strand are equal or both letters of the recipe. -/
theorem linked_mem {r : Recipe} {x y : ℕ × ℕ} (h : Linked ws listOne tsrc r x y) :
    x = y ∨ (x ∈ positions ws r ∧ y ∈ positions ws r) := by
  induction h with
  | rel a b hab =>
      obtain ⟨φ, hJ⟩ := hab
      exact Or.inr (joins_mem ws listOne tsrc r hJ)
  | refl a => exact Or.inl rfl
  | symm a b _ ih =>
      rcases ih with rfl | ⟨h1, h2⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨h2, h1⟩
  | trans a b c _ _ ih1 ih2 =>
      rcases ih1 with rfl | ⟨h1, h2⟩
      · exact ih2
      · rcases ih2 with rfl | ⟨-, h3⟩
        · exact Or.inr ⟨h1, h2⟩
        · exact Or.inr ⟨h1, h3⟩

/-- A recipe joining no letters has one letter on every strand. -/
theorem eq_of_linked_atom {r : Recipe} (hJ : ∀ x y φ, ¬ Joins ws listOne tsrc r x y φ) {x y : ℕ × ℕ}
    (h : Linked ws listOne tsrc r x y) : x = y := by
  induction h with
  | rel a b hab =>
      obtain ⟨φ, h⟩ := hab
      exact absurd h (hJ a b φ)
  | refl a => rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2

/-- The places of a coupon and their letters. -/
theorem placeLetter_coupon {l s t : ℕ} {a : Bool × ℕ} {x : ℕ × ℕ}
    (h : placeLetter ws (.coupon l s t) a = some x) :
    (a.1 = false ∧ a.2 < (ws.word s).length ∧ x = (s, a.2)) ∨
      (a.1 = true ∧ a.2 < (ws.word t).length ∧ x = (t, a.2)) := by
  obtain ⟨_ | _, i⟩ := a
  · left
    simp only [placeLetter, Bool.false_eq_true, ↓reduceIte, srcPos, List.getElem?_map,
      Option.map_eq_some_iff] at h
    obtain ⟨xb, hxb, rfl⟩ := h
    obtain ⟨y, hy, rfl⟩ := hxb
    have hi := (List.getElem?_eq_some_iff.mp hy).1
    rw [length_posWord] at hi
    rw [getElem?_posWord ws hi] at hy
    obtain rfl := Option.some.inj hy
    exact ⟨rfl, hi, rfl⟩
  · right
    simp only [placeLetter, ↓reduceIte, tgtPos, List.getElem?_map, Option.map_eq_some_iff] at h
    obtain ⟨xb, hxb, rfl⟩ := h
    obtain ⟨y, hy, rfl⟩ := hxb
    have hi := (List.getElem?_eq_some_iff.mp hy).1
    rw [length_posWord] at hi
    rw [getElem?_posWord ws hi] at hy
    obtain rfl := Option.some.inj hy
    exact ⟨rfl, hi, rfl⟩

/-- **The letters of one strand of a table** are equal, or a continued output and its source. -/
theorem linked_coupon {l s t : ℕ} (hst : s ≠ t)
    (hT : TablesOnce ws listOne tsrc (.coupon l s t)) {x y : ℕ × ℕ}
    (h : Linked ws listOne tsrc (.coupon l s t) x y) :
    x = y ∨ (∃ φ, Joins ws listOne tsrc (.coupon l s t) x y φ) ∨
      ∃ φ, Joins ws listOne tsrc (.coupon l s t) y x φ := by
  -- the source of a continued output is unique, and so is the output of a source; a bend joins both ways
  have F1 : ∀ {x y y' : ℕ × ℕ} {φ φ' : Bool}, Joins ws listOne tsrc (.coupon l s t) x y φ →
      Joins ws listOne tsrc (.coupon l s t) x y' φ' → y = y' := by
    intro x y y' φ φ' h1 h2
    obtain ⟨-, j, i, -, -, hi, rfl, hc⟩ := h1
    obtain ⟨-, j', i', -, -, hi', hx, hc'⟩ := h2
    obtain rfl : j = j' := (Prod.mk.inj hx).2
    rw [hi] at hi'
    obtain rfl := Option.some.inj hi'
    split_ifs at hc hc' <;> rw [hc.1, hc'.1]
  have F2 : ∀ {x x' y : ℕ × ℕ} {φ φ' : Bool}, Joins ws listOne tsrc (.coupon l s t) x y φ →
      Joins ws listOne tsrc (.coupon l s t) x' y φ' → x = x' := by
    intro x x' y φ φ' h1 h2
    obtain ⟨hl, j, i, hj, -, hi, rfl, hc⟩ := h1
    obtain ⟨-, j', i', hj', -, hi', rfl, hc'⟩ := h2
    have hO := hT hl
    have hii : i = i' := by
      split_ifs at hc hc' with h1 h2 h2
      · exact (Prod.mk.inj (hc.1.symm.trans hc'.1)).2
      · exact absurd (Prod.mk.inj (hc.1.symm.trans hc'.1)).1 hst
      · exact absurd (Prod.mk.inj (hc.1.symm.trans hc'.1)).1 (Ne.symm hst)
      · have := (Prod.mk.inj (hc.1.symm.trans hc'.1)).2
        omega
    subst hii
    rw [hO.1 j hj j' hj' i hi hi']
  have F3 : ∀ {x y : ℕ × ℕ} {φ : Bool}, Joins ws listOne tsrc (.coupon l s t) x y φ → y.1 = t →
      ∃ φ', Joins ws listOne tsrc (.coupon l s t) y x φ' := by
    intro x y φ h1 hy
    obtain ⟨hl, j, i, hj, hi, hsrc, rfl, hc⟩ := h1
    have hO := hT hl
    split_ifs at hc with hin
    · rw [hc.1] at hy
      exact absurd hy hst
    · obtain ⟨rfl, -⟩ := hc
      have hj' : i - (ws.word s).length < (ws.word t).length := by omega
      have hb := hO.2 (i - (ws.word s).length) hj' j hj (by rw [hsrc]; congr 1; omega)
      refine ⟨true, hl, i - (ws.word s).length, (ws.word s).length + j, hj', by omega, hb, rfl, ?_⟩
      simp
  have Jt : ∀ {x y : ℕ × ℕ} {φ : Bool}, Joins ws listOne tsrc (.coupon l s t) x y φ → x.1 = t := by
    intro x y φ h1
    obtain ⟨-, j, i, -, -, -, rfl, -⟩ := h1
    rfl
  let S : ℕ × ℕ → ℕ × ℕ → Prop := fun x y => x = y ∨ (∃ φ, Joins ws listOne tsrc (.coupon l s t) x y φ) ∨
    ∃ φ, Joins ws listOne tsrc (.coupon l s t) y x φ
  have hS : ∀ x y, Relation.EqvGen (fun x y => ∃ φ, Joins ws listOne tsrc (.coupon l s t) x y φ) x y → S x y := by
    intro x y hxy
    induction hxy with
    | rel a b hab => exact Or.inr (Or.inl hab)
    | refl a => exact Or.inl rfl
    | symm a b _ ih =>
        rcases ih with rfl | h | h
        · exact Or.inl rfl
        · exact Or.inr (Or.inr h)
        · exact Or.inr (Or.inl h)
    | trans a b c _ _ ih1 ih2 =>
        rcases ih1 with rfl | ⟨φ1, h1⟩ | ⟨φ1, h1⟩
        · exact ih2
        · rcases ih2 with rfl | ⟨φ2, h2⟩ | ⟨φ2, h2⟩
          · exact Or.inr (Or.inl ⟨φ1, h1⟩)
          · -- the middle letter continues a source: a bend
            obtain ⟨φ3, h3⟩ := F3 h1 (Jt h2)
            exact Or.inl (F1 h3 h2)
          · exact Or.inl (F2 h1 h2)
        · rcases ih2 with rfl | ⟨φ2, h2⟩ | ⟨φ2, h2⟩
          · exact Or.inr (Or.inr ⟨φ1, h1⟩)
          · exact Or.inl (F1 h1 h2)
          · obtain ⟨φ3, h3⟩ := F3 h2 (Jt h1)
            exact Or.inl (F1 h1 h3)
  exact hS x y h

/-- The letter at a place of the boundary of a recipe is a letter of the recipe. -/
theorem placeLetter_mem {r : Recipe} {a : Bool × ℕ} {x : ℕ × ℕ} (h : placeLetter ws r a = some x) :
    x ∈ positions ws r := by
  unfold placeLetter at h
  obtain ⟨xb, hxb, rfl⟩ := Option.map_eq_some_iff.mp h
  split_ifs at hxb
  · exact mem_positions_of_tgtPos ws (List.mem_of_getElem? hxb)
  · exact mem_positions_of_srcPos ws (List.mem_of_getElem? hxb)

/-- The letter at a place of a composite is read in its right or left factor by the side. -/
theorem placeLetter_comp {f g : Recipe} (a : Bool × ℕ) :
    placeLetter ws (.comp f g) a = if a.1 then placeLetter ws g a else placeLetter ws f a := by
  unfold placeLetter
  cases a.1 <;> rfl

/-- The places of a tensor product: those of the first arm and those of the second shifted. -/
theorem placeLetter_tensor {f g : Recipe} {a : Bool × ℕ} {x : ℕ × ℕ} (h : placeLetter ws (.tensor f g) a = some x) :
    placeLetter ws f a = some x ∨ ∃ c, placeLetter ws g c = some x ∧ a = shiftPlace (f.srcLen ws) (f.tgtLen ws) c := by
  obtain ⟨_ | _, i⟩ := a
  · unfold placeLetter at h
    simp only [Bool.false_eq_true, ↓reduceIte, srcPos] at h
    by_cases hi : i < (f.srcPos ws).length
    · left
      unfold placeLetter
      simp only [Bool.false_eq_true, ↓reduceIte]
      rwa [List.getElem?_append_left hi] at h
    · right
      refine ⟨(false, i - f.srcLen ws), ?_, ?_⟩
      · unfold placeLetter
        simp only [Bool.false_eq_true, ↓reduceIte]
        rwa [List.getElem?_append_right (by omega), length_srcPos] at h
      · simp only [shiftPlace, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, true_and]
        rw [length_srcPos] at hi
        omega
  · unfold placeLetter at h
    simp only [↓reduceIte, tgtPos] at h
    by_cases hi : i < (f.tgtPos ws).length
    · left
      unfold placeLetter
      simp only [↓reduceIte]
      rwa [List.getElem?_append_left hi] at h
    · right
      refine ⟨(true, i - f.tgtLen ws), ?_, ?_⟩
      · unfold placeLetter
        simp only [↓reduceIte]
        rwa [List.getElem?_append_right (by omega), length_tgtPos] at h
      · simp only [shiftPlace, ↓reduceIte, Prod.mk.injEq, true_and]
        rw [length_tgtPos] at hi
        omega

/-- **Two places of the boundary of a recipe with letters on one strand are equal or joined by a strand of the recipe**
(Section 14). -/
theorem conn_of_linked : ∀ (r : Recipe), r.Typed ws → r.TablesOnce ws listOne tsrc → r.addresses.Nodup →
    ∀ {a b : Bool × ℕ} {x y : ℕ × ℕ}, placeLetter ws r a = some x → placeLetter ws r b = some y →
      Linked ws listOne tsrc r x y → a = b ∨ Conn ws listOne tsrc r a b
  | .coupon l s t, _, hT, hnd, a, b, x, y, ha, hb, h => by
      have hst : s ≠ t := by simpa [addresses] using hnd
      have hpa := placeLetter_coupon ws ha
      have hpb := placeLetter_coupon ws hb
      rcases linked_coupon ws listOne tsrc hst hT h with rfl | ⟨φ, hJ⟩ | ⟨φ, hJ⟩
      · left
        obtain ⟨a1, a2⟩ := a
        obtain ⟨b1, b2⟩ := b
        rcases hpa with ⟨h1, -, h3⟩ | ⟨h1, -, h3⟩ <;> rcases hpb with ⟨h1', -, h3'⟩ | ⟨h1', -, h3'⟩ <;>
          simp only at h1 h1' <;> subst h1 h1' <;> rw [h3] at h3' <;> simp_all
      · right
        obtain ⟨hl, j, i, hj, hi, hsrc, rfl, hc⟩ := hJ
        refine ⟨hl, Or.inl ⟨?_, ?_, i, hi, ?_, ?_⟩⟩
        · rcases hpa with ⟨-, -, h3⟩ | ⟨h1, -, -⟩
          · exact absurd (Prod.mk.inj h3).1 (Ne.symm hst)
          · exact h1
        · rcases hpa with ⟨-, -, h3⟩ | ⟨-, h2, h3⟩
          · exact absurd (Prod.mk.inj h3).1 (Ne.symm hst)
          · rw [← (Prod.mk.inj h3).2]
            exact hj
        · rcases hpa with ⟨-, -, h3⟩ | ⟨-, -, h3⟩
          · exact absurd (Prod.mk.inj h3).1 (Ne.symm hst)
          · rw [← (Prod.mk.inj h3).2]
            exact hsrc
        · split_ifs at hc with hin
          · obtain ⟨rfl, -⟩ := hc
            rcases hpb with ⟨h1, -, h3⟩ | ⟨-, -, h3⟩
            · obtain ⟨b1, b2⟩ := b
              simp only at h1 h3
              rw [h1, (Prod.mk.inj h3).2.symm]
              simp [hin]
            · exact absurd (Prod.mk.inj h3).1 hst
          · obtain ⟨rfl, -⟩ := hc
            rcases hpb with ⟨-, -, h3⟩ | ⟨h1, -, h3⟩
            · exact absurd (Prod.mk.inj h3).1 (Ne.symm hst)
            · obtain ⟨b1, b2⟩ := b
              simp only at h1 h3
              rw [h1, (Prod.mk.inj h3).2.symm]
              simp [hin]
      · right
        obtain ⟨hl, j, i, hj, hi, hsrc, rfl, hc⟩ := hJ
        refine ⟨hl, Or.inr ⟨?_, ?_, i, hi, ?_, ?_⟩⟩
        · rcases hpb with ⟨-, -, h3⟩ | ⟨h1, -, -⟩
          · exact absurd (Prod.mk.inj h3).1 (Ne.symm hst)
          · exact h1
        · rcases hpb with ⟨-, -, h3⟩ | ⟨-, h2, h3⟩
          · exact absurd (Prod.mk.inj h3).1 (Ne.symm hst)
          · rw [← (Prod.mk.inj h3).2]
            exact hj
        · rcases hpb with ⟨-, -, h3⟩ | ⟨-, -, h3⟩
          · exact absurd (Prod.mk.inj h3).1 (Ne.symm hst)
          · rw [← (Prod.mk.inj h3).2]
            exact hsrc
        · split_ifs at hc with hin
          · obtain ⟨rfl, -⟩ := hc
            rcases hpa with ⟨h1, -, h3⟩ | ⟨-, -, h3⟩
            · obtain ⟨a1, a2⟩ := a
              simp only at h1 h3
              rw [h1, (Prod.mk.inj h3).2.symm]
              simp [hin]
            · exact absurd (Prod.mk.inj h3).1 hst
          · obtain ⟨rfl, -⟩ := hc
            rcases hpa with ⟨-, -, h3⟩ | ⟨h1, -, h3⟩
            · exact absurd (Prod.mk.inj h3).1 (Ne.symm hst)
            · obtain ⟨a1, a2⟩ := a
              simp only at h1 h3
              rw [h1, (Prod.mk.inj h3).2.symm]
              simp [hin]
  | .identity w, _, _, _, a, b, x, y, ha, hb, h => by
      right
      have hxy := eq_of_linked_atom ws listOne tsrc (r := .identity w) (fun _ _ _ h => h) h
      subst hxy
      have e : ∀ c : Bool × ℕ, placeLetter ws (.identity w) c = some x → c.2 < (ws.word w).length ∧ x = (w, c.2) := by
        intro c hc
        obtain ⟨_ | _, i⟩ := c <;>
        · simp only [placeLetter, srcPos, tgtPos, Bool.false_eq_true, ↓reduceIte, List.getElem?_map,
            Option.map_eq_some_iff] at hc
          obtain ⟨xb, hxb, rfl⟩ := hc
          obtain ⟨z, hz, rfl⟩ := hxb
          have hi := (List.getElem?_eq_some_iff.mp hz).1
          rw [length_posWord] at hi
          rw [getElem?_posWord ws hi] at hz
          obtain rfl := Option.some.inj hz
          exact ⟨hi, rfl⟩
      obtain ⟨h1, h2⟩ := e a ha
      obtain ⟨h1', h2'⟩ := e b hb
      exact ⟨(Prod.mk.inj (h2.symm.trans h2')).2, h1⟩
  | .cup w, _, _, _, a, b, x, y, ha, hb, h => by
      have hxy := eq_of_linked_atom ws listOne tsrc (r := .cup w) (fun _ _ _ h => h) h
      subst hxy
      have e : ∀ c : Bool × ℕ, placeLetter ws (.cup w) c = some x → c.1 = true ∧ c.2 < 2 * (ws.word w).length ∧
          x = (w, if c.2 < (ws.word w).length then c.2 else 2 * (ws.word w).length - 1 - c.2) := by
        intro c hc
        obtain ⟨_ | _, j⟩ := c
        · simp [placeLetter, srcPos] at hc
        · have hj : j < 2 * (ws.word w).length := by
            have hc' := hc
            simp only [placeLetter, ↓reduceIte, Option.map_eq_some_iff] at hc'
            obtain ⟨xb, hxb, -⟩ := hc'
            have := (List.getElem?_eq_some_iff.mp hxb).1
            simpa [tgtPos, length_posWord, two_mul] using this
          rw [placeLetter_cup ws hj] at hc
          exact ⟨rfl, hj, (Option.some.inj hc).symm⟩
      obtain ⟨h1, h2, h3⟩ := e a ha
      obtain ⟨h1', h2', h3'⟩ := e b hb
      obtain ⟨a1, a2⟩ := a
      obtain ⟨b1, b2⟩ := b
      simp only at h1 h1' h2 h2' h3 h3'
      subst h1 h1'
      have e2 := (Prod.mk.inj (h3.symm.trans h3')).2
      by_cases hab : a2 = b2
      · left
        rw [hab]
      · right
        refine ⟨rfl, rfl, ?_⟩
        split_ifs at e2 <;> omega
  | .cap w, _, _, _, a, b, x, y, ha, hb, h => by
      have hxy := eq_of_linked_atom ws listOne tsrc (r := .cap w) (fun _ _ _ h => h) h
      subst hxy
      have e : ∀ c : Bool × ℕ, placeLetter ws (.cap w) c = some x → c.1 = false ∧ c.2 < 2 * (ws.word w).length ∧
          x = (w, if c.2 < (ws.word w).length then (ws.word w).length - 1 - c.2 else c.2 - (ws.word w).length) := by
        intro c hc
        obtain ⟨_ | _, j⟩ := c
        · have hj : j < 2 * (ws.word w).length := by
            have hc' := hc
            simp only [placeLetter, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at hc'
            obtain ⟨xb, hxb, -⟩ := hc'
            have := (List.getElem?_eq_some_iff.mp hxb).1
            simpa [srcPos, length_posWord, two_mul] using this
          rw [placeLetter_cap ws hj] at hc
          exact ⟨rfl, hj, (Option.some.inj hc).symm⟩
        · simp [placeLetter, tgtPos] at hc
      obtain ⟨h1, h2, h3⟩ := e a ha
      obtain ⟨h1', h2', h3'⟩ := e b hb
      obtain ⟨a1, a2⟩ := a
      obtain ⟨b1, b2⟩ := b
      simp only at h1 h1' h2 h2' h3 h3'
      subst h1 h1'
      have e2 := (Prod.mk.inj (h3.symm.trans h3')).2
      by_cases hab : a2 = b2
      · left
        rw [hab]
      · right
        refine ⟨rfl, rfl, ?_⟩
        split_ifs at e2 <;> omega
  | .comp f g, hTy, hT, hnd, a, b, x, y, ha, hb, h => by
      right
      have hf := (List.nodup_append.mp hnd).1
      have hg := (List.nodup_append.mp hnd).2.1
      obtain ⟨hTyf, hTyg, -⟩ := hTy
      obtain ⟨hTf, hTg⟩ := hT
      have hdisj : ∀ z, z ∈ positions ws f → z ∈ positions ws g → False := fun z h1 h2 =>
        List.disjoint_of_nodup_append hnd (addr_of_mem_positions ws h1) (addr_of_mem_positions ws h2)
      -- the points of the composite attached to a letter by the strands of the arms
      let Φ : ℕ × ℕ → ℕ × ℕ → Prop := fun z p =>
        (∃ c y, placeLetter ws f c = some y ∧ Linked ws listOne tsrc f z y ∧ p = compFirst c) ∨
          (∃ c y, placeLetter ws g c = some y ∧ Linked ws listOne tsrc g z y ∧ p = compSecond c)
      have hself : ∀ z p p', Φ z p → Φ z p' → Relation.EqvGen (CompRel ws listOne tsrc f g) p p' := by
        intro z p p' hp hp'
        rcases hp with ⟨c, y, hy, hzy, rfl⟩ | ⟨c, y, hy, hzy, rfl⟩ <;>
          rcases hp' with ⟨c', y', hy', hzy', rfl⟩ | ⟨c', y', hy', hzy', rfl⟩
        · rcases conn_of_linked f hTyf hTf hf hy hy'
            (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hzy) hzy') with rfl | hc
          · exact Relation.EqvGen.refl _
          · exact Relation.EqvGen.rel _ _ (Or.inl ⟨c, c', hc, rfl, rfl⟩)
        · exfalso
          rcases linked_mem ws listOne tsrc hzy with rfl | ⟨h1, -⟩ <;>
            rcases linked_mem ws listOne tsrc hzy' with rfl | ⟨h2, -⟩
          · exact hdisj _ (placeLetter_mem ws hy) (placeLetter_mem ws hy')
          · exact hdisj _ (placeLetter_mem ws hy) h2
          · exact hdisj _ h1 (placeLetter_mem ws hy')
          · exact hdisj _ h1 h2
        · exfalso
          rcases linked_mem ws listOne tsrc hzy with rfl | ⟨h1, -⟩ <;>
            rcases linked_mem ws listOne tsrc hzy' with rfl | ⟨h2, -⟩
          · exact hdisj _ (placeLetter_mem ws hy') (placeLetter_mem ws hy)
          · exact hdisj _ h2 (placeLetter_mem ws hy)
          · exact hdisj _ (placeLetter_mem ws hy') h1
          · exact hdisj _ h2 h1
        · rcases conn_of_linked g hTyg hTg hg hy hy'
            (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hzy) hzy') with rfl | hc
          · exact Relation.EqvGen.refl _
          · exact Relation.EqvGen.rel _ _ (Or.inr ⟨c, c', hc, rfl, rfl⟩)
      -- a letter of one arm has no point of the other
      have hnog : ∀ z, z ∈ positions ws f → ∀ c y, placeLetter ws g c = some y → ¬ Linked ws listOne tsrc g z y := by
        intro z hz c y hy hzy
        rcases linked_mem ws listOne tsrc hzy with rfl | ⟨h1, -⟩
        · exact hdisj _ hz (placeLetter_mem ws hy)
        · exact hdisj _ hz h1
      have hnof : ∀ z, z ∈ positions ws g → ∀ c y, placeLetter ws f c = some y → ¬ Linked ws listOne tsrc f z y := by
        intro z hz c y hy hzy
        rcases linked_mem ws listOne tsrc hzy with rfl | ⟨h1, -⟩
        · exact hdisj _ (placeLetter_mem ws hy) hz
        · exact hdisj _ h1 hz
      have hinv : ∀ z z', Linked ws listOne tsrc (.comp f g) z z' → ((∃ p, Φ z p) ↔ (∃ p, Φ z' p)) ∧
          ∀ p p', Φ z p → Φ z' p' → Relation.EqvGen (CompRel ws listOne tsrc f g) p p' := by
        intro z z' hzz
        induction hzz with
        | rel u u' huu =>
            obtain ⟨φ, hJ⟩ := huu
            -- the points of the two letters agree, or meet at the middle word
            have hsame : (∀ p, Φ u p ↔ Φ u' p) ∨ ∃ p, Φ u p ∧ Φ u' p := by
              rcases hJ with hJ | hJ | ⟨k, α, β, hk, hk', -⟩
              · left
                have hl : Linked ws listOne tsrc f u u' := Relation.EqvGen.rel _ _ ⟨φ, hJ⟩
                obtain ⟨hu, hu'⟩ := joins_mem ws listOne tsrc f hJ
                intro p
                constructor
                · rintro (⟨c, y, hy, hzy, rfl⟩ | ⟨c, y, hy, hzy, rfl⟩)
                  · exact Or.inl ⟨c, y, hy, Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hl) hzy, rfl⟩
                  · exact absurd hzy (hnog u hu c y hy)
                · rintro (⟨c, y, hy, hzy, rfl⟩ | ⟨c, y, hy, hzy, rfl⟩)
                  · exact Or.inl ⟨c, y, hy, Relation.EqvGen.trans _ _ _ hl hzy, rfl⟩
                  · exact absurd hzy (hnog u' hu' c y hy)
              · left
                have hl : Linked ws listOne tsrc g u u' := Relation.EqvGen.rel _ _ ⟨φ, hJ⟩
                obtain ⟨hu, hu'⟩ := joins_mem ws listOne tsrc g hJ
                intro p
                constructor
                · rintro (⟨c, y, hy, hzy, rfl⟩ | ⟨c, y, hy, hzy, rfl⟩)
                  · exact absurd hzy (hnof u hu c y hy)
                  · exact Or.inr ⟨c, y, hy, Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hl) hzy, rfl⟩
                · rintro (⟨c, y, hy, hzy, rfl⟩ | ⟨c, y, hy, hzy, rfl⟩)
                  · exact absurd hzy (hnof u' hu' c y hy)
                  · exact Or.inr ⟨c, y, hy, Relation.EqvGen.trans _ _ _ hl hzy, rfl⟩
              · right
                refine ⟨compFirst (true, k), Or.inl ⟨(true, k), u, ?_, Relation.EqvGen.refl _, rfl⟩,
                  Or.inr ⟨(false, k), u', ?_, Relation.EqvGen.refl _, rfl⟩⟩
                · simp [placeLetter, hk]
                · simp [placeLetter, hk']
            rcases hsame with hsame | ⟨q, hq, hq'⟩
            · refine ⟨⟨fun ⟨p, hp⟩ => ⟨p, (hsame p).mp hp⟩, fun ⟨p, hp⟩ => ⟨p, (hsame p).mpr hp⟩⟩,
                fun p p' hp hp' => hself u p p' hp ((hsame p').mpr hp')⟩
            · exact ⟨⟨fun _ => ⟨q, hq'⟩, fun _ => ⟨q, hq⟩⟩, fun p p' hp hp' =>
                Relation.EqvGen.trans _ _ _ (hself u p q hp hq) (hself u' q p' hq' hp')⟩
        | refl u => exact ⟨Iff.rfl, hself u⟩
        | symm u u' _ ih => exact ⟨ih.1.symm, fun p p' hp hp' => Relation.EqvGen.symm _ _ (ih.2 p' p hp' hp)⟩
        | trans u m u' _ _ ih1 ih2 =>
            refine ⟨ih1.1.trans ih2.1, fun p p' hp hp' => ?_⟩
            obtain ⟨q, hq⟩ := ih1.1.mp ⟨p, hp⟩
            exact Relation.EqvGen.trans _ _ _ (ih1.2 p q hp hq) (ih2.2 q p' hq hp')
      -- the outer places of the composite are points of their letters
      have hpoint : ∀ (c : Bool × ℕ) (z : ℕ × ℕ), placeLetter ws (.comp f g) c = some z → Φ z (compOuter c) := by
        intro c z hc
        rw [placeLetter_comp] at hc
        obtain ⟨_ | _, i⟩ := c
        · exact Or.inl ⟨(false, i), z, hc, Relation.EqvGen.refl _, rfl⟩
        · exact Or.inr ⟨(true, i), z, hc, Relation.EqvGen.refl _, rfl⟩
      exact (hinv x y h).2 _ _ (hpoint a x ha) (hpoint b y hb)
  | .tensor f g, hTy, hT, hnd, a, b, x, y, ha, hb, h => by
      have hf := (List.nodup_append.mp hnd).1
      have hg := (List.nodup_append.mp hnd).2.1
      obtain ⟨hTyf, hTyg⟩ := hTy
      obtain ⟨hTf, hTg⟩ := hT
      have hdisj : ∀ z, z ∈ positions ws f → z ∈ positions ws g → False := fun z h1 h2 =>
        List.disjoint_of_nodup_append hnd (addr_of_mem_positions ws h1) (addr_of_mem_positions ws h2)
      -- the strands of a tensor product stay in one arm
      have hside : ∀ z z', Linked ws listOne tsrc (.tensor f g) z z' →
          z = z' ∨ Linked ws listOne tsrc f z z' ∨ Linked ws listOne tsrc g z z' := by
        intro z z' hzz
        induction hzz with
        | rel u u' huu =>
            obtain ⟨φ, hJ | hJ⟩ := huu
            · exact Or.inr (Or.inl (Relation.EqvGen.rel _ _ ⟨φ, hJ⟩))
            · exact Or.inr (Or.inr (Relation.EqvGen.rel _ _ ⟨φ, hJ⟩))
        | refl u => exact Or.inl rfl
        | symm u u' _ ih =>
            rcases ih with rfl | h | h
            · exact Or.inl rfl
            · exact Or.inr (Or.inl (Relation.EqvGen.symm _ _ h))
            · exact Or.inr (Or.inr (Relation.EqvGen.symm _ _ h))
        | trans u m u' _ _ ih1 ih2 =>
            rcases ih1 with rfl | h1 | h1
            · exact ih2
            · rcases ih2 with rfl | h2 | h2
              · exact Or.inr (Or.inl h1)
              · exact Or.inr (Or.inl (Relation.EqvGen.trans _ _ _ h1 h2))
              · rcases linked_mem ws listOne tsrc h1 with rfl | ⟨-, hm1⟩
                · exact Or.inr (Or.inr h2)
                · rcases linked_mem ws listOne tsrc h2 with rfl | ⟨hm2, -⟩
                  · exact Or.inr (Or.inl h1)
                  · exact absurd (hdisj m hm1 hm2) id
            · rcases ih2 with rfl | h2 | h2
              · exact Or.inr (Or.inr h1)
              · rcases linked_mem ws listOne tsrc h1 with rfl | ⟨-, hm1⟩
                · exact Or.inr (Or.inl h2)
                · rcases linked_mem ws listOne tsrc h2 with rfl | ⟨hm2, -⟩
                  · exact Or.inr (Or.inr h1)
                  · exact absurd (hdisj m hm2 hm1) id
              · exact Or.inr (Or.inr (Relation.EqvGen.trans _ _ _ h1 h2))
      -- a strand of one arm joins no letter of the other
      have hf_only : ∀ z z', z ∈ positions ws f → Linked ws listOne tsrc (.tensor f g) z z' →
          Linked ws listOne tsrc f z z' := by
        intro z z' hz hzz
        rcases hside z z' hzz with rfl | h1 | h1
        · exact Relation.EqvGen.refl _
        · exact h1
        · rcases linked_mem ws listOne tsrc h1 with rfl | ⟨h2, -⟩
          · exact Relation.EqvGen.refl _
          · exact absurd (hdisj z hz h2) id
      have hg_only : ∀ z z', z ∈ positions ws g → Linked ws listOne tsrc (.tensor f g) z z' →
          Linked ws listOne tsrc g z z' := by
        intro z z' hz hzz
        rcases hside z z' hzz with rfl | h1 | h1
        · exact Relation.EqvGen.refl _
        · rcases linked_mem ws listOne tsrc h1 with rfl | ⟨h2, -⟩
          · exact Relation.EqvGen.refl _
          · exact absurd (hdisj z h2 hz) id
        · exact h1
      rcases placeLetter_tensor ws ha with ha' | ⟨c, hc, rfl⟩ <;>
        rcases placeLetter_tensor ws hb with hb' | ⟨d, hd, rfl⟩
      · have hl := hf_only x y (placeLetter_mem ws ha') h
        rcases conn_of_linked f hTyf hTf hf ha' hb' hl with rfl | hc
        · exact Or.inl rfl
        · exact Or.inr (Or.inl hc)
      · exfalso
        have hl := hf_only x y (placeLetter_mem ws ha') h
        rcases linked_mem ws listOne tsrc hl with rfl | ⟨-, h2⟩
        · exact hdisj x (placeLetter_mem ws ha') (placeLetter_mem ws hd)
        · exact hdisj y h2 (placeLetter_mem ws hd)
      · exfalso
        have hl := hg_only x y (placeLetter_mem ws hc) h
        rcases linked_mem ws listOne tsrc hl with rfl | ⟨-, h2⟩
        · exact hdisj x (placeLetter_mem ws hb') (placeLetter_mem ws hc)
        · exact hdisj y (placeLetter_mem ws hb') h2
      · have hl := hg_only x y (placeLetter_mem ws hc) h
        rcases conn_of_linked g hTyg hTg hg hc hd hl with rfl | hcd
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨c, d, hcd, rfl, rfl⟩)

end Expr

end SymPlGH.Record.Direct
