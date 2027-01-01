module

public import SymPlGH.Even.Direct.Replay.ReplayCircleCuts

/-!
# The cuts of the circles of a recipe with renamed word addresses

Lemma 14.34 (the strands of a recipe are maximal paths of one letter through
its joins) and Lemmas 14.23 and 14.34 (a circle inside an owner is cut at its first read).

The strands of a recipe read its words only through their letters. So renaming its word addresses by a map that is
injective on them and keeps their words renames its letters (`Expr.positions_renameWords`), its joins
(`Expr.joins_renameWords`, `Expr.joins_of_renameWords`), the partners of its ends (`Expr.joinPartner_renameWords`), its
strands (`Expr.linked_renameWords`, `Expr.linked_of_renameWords`), its letters on circles
(`Expr.innerLetter_renameWords`), its read cap letters (`Expr.capLetters_renameWords`) and the cuts of its circles
(`Expr.circleCutsOf_renameWords`). In particular the cuts of a recipe read only the words at its addresses
(`Expr.circleCutsOf_congr`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-- **The position of an element in a list is kept by a map injective at it.** -/
theorem idxOf_map_of_inj {α β : Type} [DecidableEq α] [DecidableEq β] (F : α → β) :
    ∀ (l : List α) (a : α), (∀ b ∈ l, F b = F a → b = a) → (l.map F).idxOf (F a) = l.idxOf a
  | [], _, _ => rfl
  | b :: l, a, h => by
      by_cases hb : b = a
      · subst hb
        simp
      · have hF : F b ≠ F a := fun e => hb (h b List.mem_cons_self e)
        rw [List.map_cons, List.idxOf_cons_ne _ hF, List.idxOf_cons_ne _ hb,
          idxOf_map_of_inj F l a fun c hc => h c (List.mem_cons_of_mem _ hc)]

namespace Expr

/-- **A recipe with its word addresses renamed** by `g`. -/
def renameWords (g : ℕ → ℕ) : SymPlGH.Record.Direct.Expr → SymPlGH.Record.Direct.Expr
  | .coupon l s t => .coupon l (g s) (g t)
  | .identity w => .identity (g w)
  | .cup w => .cup (g w)
  | .cap w => .cap (g w)
  | .comp f h => .comp (renameWords g f) (renameWords g h)
  | .tensor f h => .tensor (renameWords g f) (renameWords g h)

/-- A letter with its word address renamed. -/
def renPos (g : ℕ → ℕ) (x : ℕ × ℕ) : ℕ × ℕ := (g x.1, x.2)

/-- An end with the word address of its letter renamed. -/
def renEnd (g : ℕ → ℕ) (e : (ℕ × ℕ) × Bool) : (ℕ × ℕ) × Bool := (renPos g e.1, e.2)

/-- The addresses of a renamed recipe are the renamed addresses. -/
theorem addresses_renameWords (g : ℕ → ℕ) : ∀ r : SymPlGH.Record.Direct.Expr,
    (r.renameWords g).addresses = r.addresses.map g
  | .coupon _ _ _ => rfl
  | .identity _ => rfl
  | .cup _ => rfl
  | .cap _ => rfl
  | .comp f h => by
      simp only [renameWords, addresses, addresses_renameWords g f, addresses_renameWords g h, List.map_append]
  | .tensor f h => by
      simp only [renameWords, addresses, addresses_renameWords g f, addresses_renameWords g h, List.map_append]

/-- The cap addresses of a renamed recipe are the renamed cap addresses. -/
theorem capAddrs_renameWords (g : ℕ → ℕ) : ∀ r : SymPlGH.Record.Direct.Expr,
    capAddrs (r.renameWords g) = (capAddrs r).map g
  | .coupon _ _ _ => rfl
  | .identity _ => rfl
  | .cup _ => rfl
  | .cap _ => rfl
  | .comp f h => by
      simp only [renameWords, capAddrs, capAddrs_renameWords g f, capAddrs_renameWords g h, List.map_append]
  | .tensor f h => by
      simp only [renameWords, capAddrs, capAddrs_renameWords g f, capAddrs_renameWords g h, List.map_append]

/-- Renaming by the identity is the identity. -/
theorem renameWords_id : ∀ r : SymPlGH.Record.Direct.Expr, r.renameWords id = r
  | .coupon _ _ _ => rfl
  | .identity _ => rfl
  | .cup _ => rfl
  | .cap _ => rfl
  | .comp f h => by simp only [renameWords, renameWords_id f, renameWords_id h]
  | .tensor f h => by simp only [renameWords, renameWords_id f, renameWords_id h]

section Rename

variable {ws ws' : WordProgram} (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) {g : ℕ → ℕ}

/-- **The words of a recipe renamed**: the renamed addresses read the words of the addresses. -/
def WordsKept (ws ws' : WordProgram) (g : ℕ → ℕ) (r : SymPlGH.Record.Direct.Expr) : Prop :=
  ∀ a ∈ r.addresses, ws'.word (g a) = ws.word a

/-- **The renaming is injective on the addresses of a recipe.** -/
def AddrInj (g : ℕ → ℕ) (r : SymPlGH.Record.Direct.Expr) : Prop :=
  ∀ a ∈ r.addresses, ∀ b ∈ r.addresses, g a = g b → a = b

/-- Words kept by a composite are kept by its left factor. -/
theorem WordsKept.left_comp {f h : SymPlGH.Record.Direct.Expr} (hw : WordsKept ws ws' g (.comp f h)) :
    WordsKept ws ws' g f := fun a ha => hw a (List.mem_append_left _ ha)

/-- Words kept by a composite are kept by its right factor. -/
theorem WordsKept.right_comp {f h : SymPlGH.Record.Direct.Expr} (hw : WordsKept ws ws' g (.comp f h)) :
    WordsKept ws ws' g h := fun a ha => hw a (List.mem_append_right _ ha)

/-- Words kept by a tensor are kept by its left factor. -/
theorem WordsKept.left_tensor {f h : SymPlGH.Record.Direct.Expr} (hw : WordsKept ws ws' g (.tensor f h)) :
    WordsKept ws ws' g f := fun a ha => hw a (List.mem_append_left _ ha)

/-- Words kept by a tensor are kept by its right factor. -/
theorem WordsKept.right_tensor {f h : SymPlGH.Record.Direct.Expr} (hw : WordsKept ws ws' g (.tensor f h)) :
    WordsKept ws ws' g h := fun a ha => hw a (List.mem_append_right _ ha)

/-- An address renaming injective on a composite is injective on its left factor. -/
theorem AddrInj.left_comp {f h : SymPlGH.Record.Direct.Expr} (hi : AddrInj g (.comp f h)) : AddrInj g f :=
  fun a ha b hb => hi a (List.mem_append_left _ ha) b (List.mem_append_left _ hb)

/-- An address renaming injective on a composite is injective on its right factor. -/
theorem AddrInj.right_comp {f h : SymPlGH.Record.Direct.Expr} (hi : AddrInj g (.comp f h)) : AddrInj g h :=
  fun a ha b hb => hi a (List.mem_append_right _ ha) b (List.mem_append_right _ hb)

/-- An address renaming injective on a tensor is injective on its left factor. -/
theorem AddrInj.left_tensor {f h : SymPlGH.Record.Direct.Expr} (hi : AddrInj g (.tensor f h)) : AddrInj g f :=
  fun a ha b hb => hi a (List.mem_append_left _ ha) b (List.mem_append_left _ hb)

/-- An address renaming injective on a tensor is injective on its right factor. -/
theorem AddrInj.right_tensor {f h : SymPlGH.Record.Direct.Expr} (hi : AddrInj g (.tensor f h)) : AddrInj g h :=
  fun a ha b hb => hi a (List.mem_append_right _ ha) b (List.mem_append_right _ hb)

/-- The positions of a kept word are the renamed positions. -/
theorem posWord_rename {a : ℕ} (h : ws'.word (g a) = ws.word a) :
    posWord ws' (g a) = (posWord ws a).map (renPos g) := by
  simp [posWord, h, renPos, List.map_map, Function.comp_def]

/-- **The letters read by the source of a renamed recipe** are the renamed letters. -/
theorem srcPos_renameWords : ∀ r : SymPlGH.Record.Direct.Expr, WordsKept ws ws' g r →
    srcPos ws' (r.renameWords g) = (srcPos ws r).map fun xb => (renPos g xb.1, xb.2)
  | .coupon _ s _, hw => by
      simp only [renameWords, srcPos, posWord_rename (hw s (by simp [addresses])), List.map_map]
      rfl
  | .identity w, hw => by
      simp only [renameWords, srcPos, posWord_rename (hw w (by simp [addresses])), List.map_map]
      rfl
  | .cup _, _ => rfl
  | .cap w, hw => by
      simp only [renameWords, srcPos, posWord_rename (hw w (by simp [addresses])), List.map_map, List.map_append,
        List.map_reverse]
      rfl
  | .comp f _, hw => srcPos_renameWords f hw.left_comp
  | .tensor f h, hw => by
      simp only [renameWords, srcPos, List.map_append, srcPos_renameWords f hw.left_tensor,
        srcPos_renameWords h hw.right_tensor]

/-- **The letters read by the target of a renamed recipe** are the renamed letters. -/
theorem tgtPos_renameWords : ∀ r : SymPlGH.Record.Direct.Expr, WordsKept ws ws' g r →
    tgtPos ws' (r.renameWords g) = (tgtPos ws r).map fun xb => (renPos g xb.1, xb.2)
  | .coupon _ _ t, hw => by
      simp only [renameWords, tgtPos, posWord_rename (hw t (by simp [addresses])), List.map_map]
      rfl
  | .identity w, hw => by
      simp only [renameWords, tgtPos, posWord_rename (hw w (by simp [addresses])), List.map_map]
      rfl
  | .cup w, hw => by
      simp only [renameWords, tgtPos, posWord_rename (hw w (by simp [addresses])), List.map_map, List.map_append,
        List.map_reverse]
      rfl
  | .cap _, _ => rfl
  | .comp _ h, hw => tgtPos_renameWords h hw.right_comp
  | .tensor f h, hw => by
      simp only [renameWords, tgtPos, List.map_append, tgtPos_renameWords f hw.left_tensor,
        tgtPos_renameWords h hw.right_tensor]

/-- The source ends of a renamed recipe are the renamed source ends. -/
theorem srcEnds_renameWords {r : SymPlGH.Record.Direct.Expr} (hw : WordsKept ws ws' g r) :
    srcEnds ws' (r.renameWords g) = (srcEnds ws r).map (renEnd g) := by
  simp only [srcEnds, srcPos_renameWords r hw]
  rfl

/-- The target ends of a renamed recipe are the renamed target ends. -/
theorem tgtEnds_renameWords {r : SymPlGH.Record.Direct.Expr} (hw : WordsKept ws ws' g r) :
    tgtEnds ws' (r.renameWords g) = (tgtEnds ws r).map (renEnd g) := by
  simp only [tgtEnds, tgtPos_renameWords r hw, List.map_map]
  rfl

/-- **The letters of a renamed recipe** are the renamed letters. -/
theorem positions_renameWords {r : SymPlGH.Record.Direct.Expr} (hw : WordsKept ws ws' g r) :
    positions ws' (r.renameWords g) = (positions ws r).map (renPos g) := by
  unfold positions
  rw [addresses_renameWords, List.flatMap_map, List.map_flatMap]
  exact List.flatMap_congr fun a ha => posWord_rename (hw a ha)

/-- A renaming injective on the addresses is injective on the letters. -/
theorem renPos_inj {r : SymPlGH.Record.Direct.Expr} (hi : AddrInj g r) {x y : ℕ × ℕ} (hx : x ∈ positions ws r)
    (hy : y ∈ positions ws r) (e : renPos g x = renPos g y) : x = y := by
  obtain ⟨a, ha, hxa⟩ := List.mem_flatMap.mp hx
  obtain ⟨b, hb, hyb⟩ := List.mem_flatMap.mp hy
  obtain ⟨rfl, -⟩ := (mem_posWord ws).mp hxa
  obtain ⟨rfl, -⟩ := (mem_posWord ws).mp hyb
  simp only [renPos, Prod.mk.injEq] at e
  exact Prod.ext (hi _ ha _ hb e.1) e.2

/-- **The letter of a renamed position** is the letter of the position. -/
theorem letterOf_renPos {r : SymPlGH.Record.Direct.Expr} (hw : WordsKept ws ws' g r) {x : ℕ × ℕ}
    (hx : x.1 ∈ r.addresses) : letterOf ws' (renPos g x) = letterOf ws x := by
  simp only [letterOf, renPos, hw x.1 hx]

/-! ## Joins and strands -/

/-- **A renamed recipe joins the renamed letters of its joins.** -/
theorem joins_renameWords : ∀ r : SymPlGH.Record.Direct.Expr, WordsKept ws ws' g r →
    ∀ {x y : ℕ × ℕ} {φ : Bool}, Joins ws listOne tsrc r x y φ →
      Joins ws' listOne tsrc (r.renameWords g) (renPos g x) (renPos g y) φ
  | .coupon l s t, hw, x, y, φ, hj => by
      obtain ⟨hl, j, i, hj', hi, hts, rfl, hcase⟩ := hj
      have es := hw s (by simp [addresses])
      have et := hw t (by simp [addresses])
      refine ⟨hl, j, i, by rw [et]; exact hj', by rw [es, et]; exact hi, by rw [es, et]; exact hts, rfl, ?_⟩
      rw [es]
      split_ifs at hcase ⊢ with hin
      · obtain ⟨rfl, rfl⟩ := hcase
        exact ⟨rfl, rfl⟩
      · obtain ⟨rfl, rfl⟩ := hcase
        exact ⟨rfl, rfl⟩
  | .identity _, _, _, _, _, hj => hj.elim
  | .cup _, _, _, _, _, hj => hj.elim
  | .cap _, _, _, _, _, hj => hj.elim
  | .comp f h, hw, x, y, φ, hj => by
      rcases hj with hj | hj | ⟨n, a, b, ha, hb, rfl⟩
      · exact Or.inl (joins_renameWords f hw.left_comp hj)
      · exact Or.inr (Or.inl (joins_renameWords h hw.right_comp hj))
      · refine Or.inr (Or.inr ⟨n, a, b, ?_, ?_, rfl⟩)
        · rw [tgtPos_renameWords f hw.left_comp, List.getElem?_map, ha]
          rfl
        · rw [srcPos_renameWords h hw.right_comp, List.getElem?_map, hb]
          rfl
  | .tensor f h, hw, x, y, φ, hj => by
      rcases hj with hj | hj
      · exact Or.inl (joins_renameWords f hw.left_tensor hj)
      · exact Or.inr (joins_renameWords h hw.right_tensor hj)

/-- **The joins of a renamed recipe are renamed joins.** -/
theorem joins_of_renameWords : ∀ r : SymPlGH.Record.Direct.Expr, WordsKept ws ws' g r →
    ∀ {x' y' : ℕ × ℕ} {φ : Bool}, Joins ws' listOne tsrc (r.renameWords g) x' y' φ →
      ∃ x y, x' = renPos g x ∧ y' = renPos g y ∧ Joins ws listOne tsrc r x y φ
  | .coupon l s t, hw, x', y', φ, hj => by
      obtain ⟨hl, j, i, hj', hi, hts, rfl, hcase⟩ := hj
      have es := hw s (by simp [addresses])
      have et := hw t (by simp [addresses])
      simp only [es, et] at hcase hts hi hj'
      by_cases hin : i < (ws.word s).length
      · simp only [hin, ↓reduceIte] at hcase
        obtain ⟨rfl, rfl⟩ := hcase
        exact ⟨(t, j), (s, i), rfl, rfl, hl, j, i, hj', hi, hts, rfl, by simp only [hin, ↓reduceIte, and_self]⟩
      · simp only [hin, ↓reduceIte] at hcase
        obtain ⟨rfl, rfl⟩ := hcase
        exact ⟨(t, j), (t, i - (ws.word s).length), rfl, rfl, hl, j, i, hj', hi, hts, rfl,
          by simp only [hin, ↓reduceIte, and_self]⟩
  | .identity _, _, _, _, _, hj => hj.elim
  | .cup _, _, _, _, _, hj => hj.elim
  | .cap _, _, _, _, _, hj => hj.elim
  | .comp f h, hw, x', y', φ, hj => by
      rcases hj with hj | hj | ⟨n, a, b, ha, hb, rfl⟩
      · obtain ⟨x, y, rfl, rfl, hj₀⟩ := joins_of_renameWords f hw.left_comp hj
        exact ⟨x, y, rfl, rfl, Or.inl hj₀⟩
      · obtain ⟨x, y, rfl, rfl, hj₀⟩ := joins_of_renameWords h hw.right_comp hj
        exact ⟨x, y, rfl, rfl, Or.inr (Or.inl hj₀)⟩
      · rw [tgtPos_renameWords f hw.left_comp, List.getElem?_map] at ha
        rw [srcPos_renameWords h hw.right_comp, List.getElem?_map] at hb
        obtain ⟨⟨x, a₀⟩, ha₀, e₁⟩ := Option.map_eq_some_iff.mp ha
        obtain ⟨⟨y, b₀⟩, hb₀, e₂⟩ := Option.map_eq_some_iff.mp hb
        simp only [Prod.mk.injEq] at e₁ e₂
        obtain ⟨rfl, rfl⟩ := e₁
        obtain ⟨rfl, rfl⟩ := e₂
        exact ⟨x, y, rfl, rfl, Or.inr (Or.inr ⟨n, a₀, b₀, ha₀, hb₀, rfl⟩)⟩
  | .tensor f h, hw, x', y', φ, hj => by
      rcases hj with hj | hj
      · obtain ⟨x, y, rfl, rfl, hj₀⟩ := joins_of_renameWords f hw.left_tensor hj
        exact ⟨x, y, rfl, rfl, Or.inl hj₀⟩
      · obtain ⟨x, y, rfl, rfl, hj₀⟩ := joins_of_renameWords h hw.right_tensor hj
        exact ⟨x, y, rfl, rfl, Or.inr hj₀⟩

/-- **A renamed recipe links the renamed letters of its strands.** -/
theorem linked_renameWords {r : SymPlGH.Record.Direct.Expr} (hw : WordsKept ws ws' g r) {x y : ℕ × ℕ}
    (h : Linked ws listOne tsrc r x y) : Linked ws' listOne tsrc (r.renameWords g) (renPos g x) (renPos g y) := by
  induction h with
  | rel a b hab =>
      obtain ⟨φ, hj⟩ := hab
      exact Relation.EqvGen.rel _ _ ⟨φ, joins_renameWords listOne tsrc r hw hj⟩
  | refl a => exact Relation.EqvGen.refl _
  | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans a b c _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

variable {listOne tsrc} in
/-- **Linked letters are both letters of the recipe or both not.** -/
theorem mem_positions_iff_of_linked {r : SymPlGH.Record.Direct.Expr} {x y : ℕ × ℕ}
    (h : Linked ws listOne tsrc r x y) : x ∈ positions ws r ↔ y ∈ positions ws r := by
  induction h with
  | rel a b hab =>
      obtain ⟨φ, hj⟩ := hab
      obtain ⟨ha, hb⟩ := joins_mem ws listOne tsrc r hj
      exact ⟨fun _ => hb, fun _ => ha⟩
  | refl a => exact Iff.rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- **The strands of a renamed recipe are renamed strands**, the renaming injective on its addresses. -/
theorem linked_of_renameWords {r : SymPlGH.Record.Direct.Expr} (hw : WordsKept ws ws' g r) (hi : AddrInj g r)
    {x' y' : ℕ × ℕ} (h : Linked ws' listOne tsrc (r.renameWords g) x' y') :
    (∀ x ∈ positions ws r, x' = renPos g x → ∃ y ∈ positions ws r, y' = renPos g y ∧ Linked ws listOne tsrc r x y) ∧
      ∀ y ∈ positions ws r, y' = renPos g y →
        ∃ x ∈ positions ws r, x' = renPos g x ∧ Linked ws listOne tsrc r x y := by
  induction h with
  | rel a b hab =>
      obtain ⟨φ, hj⟩ := hab
      obtain ⟨x₀, y₀, rfl, rfl, hj₀⟩ := joins_of_renameWords listOne tsrc r hw hj
      obtain ⟨hx₀, hy₀⟩ := joins_mem ws listOne tsrc r hj₀
      refine ⟨fun x hx e => ⟨y₀, hy₀, rfl, ?_⟩, fun y hy e => ⟨x₀, hx₀, rfl, ?_⟩⟩
      · rw [renPos_inj hi hx hx₀ e.symm]
        exact Relation.EqvGen.rel _ _ ⟨φ, hj₀⟩
      · rw [renPos_inj hi hy hy₀ e.symm]
        exact Relation.EqvGen.rel _ _ ⟨φ, hj₀⟩
  | refl a =>
      exact ⟨fun x hx e => ⟨x, hx, e, Relation.EqvGen.refl _⟩, fun y hy e => ⟨y, hy, e, Relation.EqvGen.refl _⟩⟩
  | symm a b _ ih =>
      refine ⟨fun x hx e => ?_, fun y hy e => ?_⟩
      · obtain ⟨y, hy, e', hl⟩ := ih.2 x hx e
        exact ⟨y, hy, e', Relation.EqvGen.symm _ _ hl⟩
      · obtain ⟨x, hx, e', hl⟩ := ih.1 y hy e
        exact ⟨x, hx, e', Relation.EqvGen.symm _ _ hl⟩
  | trans a b c _ _ ih₁ ih₂ =>
      refine ⟨fun x hx e => ?_, fun z hz e => ?_⟩
      · obtain ⟨y, hy, e', hl⟩ := ih₁.1 x hx e
        obtain ⟨z, hz, e'', hl'⟩ := ih₂.1 y hy e'
        exact ⟨z, hz, e'', Relation.EqvGen.trans _ _ _ hl hl'⟩
      · obtain ⟨y, hy, e', hl'⟩ := ih₂.2 z hz e
        obtain ⟨x, hx, e'', hl⟩ := ih₁.2 y hy e'
        exact ⟨x, hx, e'', Relation.EqvGen.trans _ _ _ hl hl'⟩

/-- **Two letters are linked exactly when their renamings are**, the renaming injective on the addresses. -/
theorem linked_renameWords_iff {r : SymPlGH.Record.Direct.Expr} (hw : WordsKept ws ws' g r) (hi : AddrInj g r)
    {x y : ℕ × ℕ} (hx : x ∈ positions ws r) (hy : y ∈ positions ws r) :
    Linked ws' listOne tsrc (r.renameWords g) (renPos g x) (renPos g y) ↔ Linked ws listOne tsrc r x y := by
  refine ⟨fun h => ?_, linked_renameWords listOne tsrc hw⟩
  obtain ⟨y', hy', e, hl⟩ := (linked_of_renameWords listOne tsrc hw hi h).1 x hx rfl
  rw [renPos_inj hi hy hy' e]
  exact hl

/-! ## The partners of the ends -/

/-- An end renamed is an end of the renamed recipe exactly when it is one of the recipe, the renaming injective on the
letters. -/
theorem mem_map_renEnd {r : SymPlGH.Record.Direct.Expr} (hi : AddrInj g r) {l : List ((ℕ × ℕ) × Bool)}
    (hl : ∀ e ∈ l, e.1 ∈ positions ws r) {e : (ℕ × ℕ) × Bool} (he : e.1 ∈ positions ws r) :
    renEnd g e ∈ l.map (renEnd g) ↔ e ∈ l := by
  constructor
  · intro h
    obtain ⟨e', he', hee⟩ := List.mem_map.mp h
    have h1 : e'.1 = e.1 := renPos_inj hi (hl e' he') he (by have := congrArg Prod.fst hee; exact this)
    have h2 : e'.2 = e.2 := by have := congrArg Prod.snd hee; exact this
    rw [← Prod.ext h1 h2]
    exact he'
  · exact List.mem_map_of_mem

/-- An injective renaming preserves the index of an end in a list of ends at positions of the
recipe. -/
theorem idxOf_map_renEnd {r : SymPlGH.Record.Direct.Expr} (hi : AddrInj g r) {l : List ((ℕ × ℕ) × Bool)}
    (hl : ∀ e ∈ l, e.1 ∈ positions ws r) {e : (ℕ × ℕ) × Bool} (he : e.1 ∈ positions ws r) :
    (l.map (renEnd g)).idxOf (renEnd g e) = l.idxOf e :=
  idxOf_map_of_inj (renEnd g) l e fun e' he' hee =>
    Prod.ext (renPos_inj hi (hl e' he') he (by have := congrArg Prod.fst hee; exact this))
      (by have := congrArg Prod.snd hee; exact this)

/-- Every source end is at a position of the recipe. -/
theorem srcEnds_positions (r : SymPlGH.Record.Direct.Expr) : ∀ e ∈ srcEnds ws r, e.1 ∈ positions ws r :=
  fun _ he => mem_positions_of_srcEnds ws he

/-- Every target end is at a position of the recipe. -/
theorem tgtEnds_positions (r : SymPlGH.Record.Direct.Expr) : ∀ e ∈ tgtEnds ws r, e.1 ∈ positions ws r :=
  fun _ he => mem_positions_of_tgtEnds ws he

/-- A position of `R` outside `r` is renamed to a position outside the renamed `r`. -/
theorem not_mem_positions_renameWords {r : SymPlGH.Record.Direct.Expr} (hw : WordsKept ws ws' g r)
    {R : SymPlGH.Record.Direct.Expr} (hR : AddrInj g R) (sub : ∀ x ∈ positions ws r, x ∈ positions ws R)
    {x : ℕ × ℕ} (hx : x ∈ positions ws R) (hn : x ∉ positions ws r) :
    renPos g x ∉ positions ws' (r.renameWords g) := by
  rw [positions_renameWords hw]
  intro h
  obtain ⟨y, hy, e⟩ := List.mem_map.mp h
  exact hn (renPos_inj hR (sub y hy) hx e ▸ hy)

/-- The positions of the left factor are positions of the composite. -/
theorem positions_comp_left' {f h : SymPlGH.Record.Direct.Expr} : ∀ x ∈ positions ws f, x ∈ positions ws (.comp f h) :=
  fun _ hx => positions_comp_left ws hx

/-- The positions of the right factor are positions of the composite. -/
theorem positions_comp_right' {f h : SymPlGH.Record.Direct.Expr} :
    ∀ x ∈ positions ws h, x ∈ positions ws (.comp f h) :=
  fun _ hx => positions_comp_right ws hx

/-- The positions of the left factor are positions of the tensor. -/
theorem positions_tensor_left' {f h : SymPlGH.Record.Direct.Expr} :
    ∀ x ∈ positions ws f, x ∈ positions ws (.tensor f h) :=
  fun _ hx => positions_tensor_left ws hx

/-- The positions of the right factor are positions of the tensor. -/
theorem positions_tensor_right' {f h : SymPlGH.Record.Direct.Expr} :
    ∀ x ∈ positions ws h, x ∈ positions ws (.tensor f h) :=
  fun _ hx => positions_tensor_right ws hx

/-- The partner through a join of an end at a letter of a part of the recipe and outside it. -/
theorem joinPartner_renameWords_of_not_mem {r : SymPlGH.Record.Direct.Expr} (hw : WordsKept ws ws' g r)
    {R : SymPlGH.Record.Direct.Expr} (hR : AddrInj g R) (sub : ∀ x ∈ positions ws r, x ∈ positions ws R)
    {e : (ℕ × ℕ) × Bool} (he : e.1 ∈ positions ws R) (hn : e.1 ∉ positions ws r) :
    joinPartner ws' listOne tsrc (r.renameWords g) (renEnd g e) = none :=
  joinPartner_eq_none_of_not_mem ws' listOne tsrc (not_mem_positions_renameWords hw hR sub he hn)

/-- **The partners of the renamed ends are the renamed partners**, the renaming injective on the addresses. -/
theorem joinPartner_renameWords : ∀ r : SymPlGH.Record.Direct.Expr, WordsKept ws ws' g r → AddrInj g r →
    ∀ {e : (ℕ × ℕ) × Bool}, e.1 ∈ positions ws r →
      joinPartner ws' listOne tsrc (r.renameWords g) (renEnd g e) = (joinPartner ws listOne tsrc r e).map (renEnd g)
  | .coupon l s t, hw, hi, e, he => by
      have es := hw s (by simp [addresses])
      have et := hw t (by simp [addresses])
      obtain ⟨a, ha, hxa⟩ := List.mem_flatMap.mp he
      obtain ⟨hea, -⟩ := (mem_posWord ws).mp hxa
      have hs : g e.1.1 = g s ↔ e.1.1 = s := ⟨fun h => hi _ (hea ▸ ha) _ (by simp [addresses]) h, fun h => by rw [h]⟩
      have ht : g e.1.1 = g t ↔ e.1.1 = t := ⟨fun h => hi _ (hea ▸ ha) _ (by simp [addresses]) h, fun h => by rw [h]⟩
      simp only [joinPartner, renameWords, renEnd, renPos, es, et, hs, ht]
      split_ifs with hl h₁ h₂
      · rcases htsrc : tsrc l (ws.word s).length (ws.word t).length e.1.2 with _ | i
        · rfl
        · simp only
          split_ifs <;> rfl
      · rw [Option.map_map]
        rfl
      · rfl
      · rfl
  | .identity _, _, _, _, _ => rfl
  | .cup _, _, _, _, _ => rfl
  | .cap _, _, _, _, _ => rfl
  | .comp f h, hw, hi, e, he => by
      have hf : ∀ {e : (ℕ × ℕ) × Bool}, e.1 ∈ positions ws (.comp f h) →
          joinPartner ws' listOne tsrc (f.renameWords g) (renEnd g e) =
            (joinPartner ws listOne tsrc f e).map (renEnd g) := by
        intro e he
        by_cases hm : e.1 ∈ positions ws f
        · exact joinPartner_renameWords f hw.left_comp hi.left_comp hm
        · rw [joinPartner_renameWords_of_not_mem listOne tsrc hw.left_comp hi positions_comp_left' he hm,
            joinPartner_eq_none_of_not_mem ws listOne tsrc hm]
          rfl
      have hh : ∀ {e : (ℕ × ℕ) × Bool}, e.1 ∈ positions ws (.comp f h) →
          joinPartner ws' listOne tsrc (h.renameWords g) (renEnd g e) =
            (joinPartner ws listOne tsrc h e).map (renEnd g) := by
        intro e he
        by_cases hm : e.1 ∈ positions ws h
        · exact joinPartner_renameWords h hw.right_comp hi.right_comp hm
        · rw [joinPartner_renameWords_of_not_mem listOne tsrc hw.right_comp hi positions_comp_right' he hm,
            joinPartner_eq_none_of_not_mem ws listOne tsrc hm]
          rfl
      have tgtF : ∀ e ∈ tgtEnds ws f, e.1 ∈ positions ws (.comp f h) :=
        fun e' he' => positions_comp_left' _ (tgtEnds_positions f e' he')
      have srcH : ∀ e ∈ srcEnds ws h, e.1 ∈ positions ws (.comp f h) :=
        fun e' he' => positions_comp_right' _ (srcEnds_positions h e' he')
      simp only [joinPartner, renameWords]
      rw [hf he, hh he, tgtEnds_renameWords hw.left_comp, srcEnds_renameWords hw.right_comp]
      simp only [mem_map_renEnd hi tgtF he, mem_map_renEnd hi srcH he, idxOf_map_renEnd hi tgtF he,
        idxOf_map_renEnd hi srcH he, List.getElem?_map]
      rcases joinPartner ws listOne tsrc f e with _ | e₁
      · rcases joinPartner ws listOne tsrc h e with _ | e₂
        · simp only [Option.map_none, Option.orElse_none]
          split_ifs <;> rfl
        · rfl
      · rfl
  | .tensor f h, hw, hi, e, he => by
      have hf : joinPartner ws' listOne tsrc (f.renameWords g) (renEnd g e) =
          (joinPartner ws listOne tsrc f e).map (renEnd g) := by
        by_cases hm : e.1 ∈ positions ws f
        · exact joinPartner_renameWords f hw.left_tensor hi.left_tensor hm
        · rw [joinPartner_renameWords_of_not_mem listOne tsrc hw.left_tensor hi positions_tensor_left' he hm,
            joinPartner_eq_none_of_not_mem ws listOne tsrc hm]
          rfl
      have hh : joinPartner ws' listOne tsrc (h.renameWords g) (renEnd g e) =
          (joinPartner ws listOne tsrc h e).map (renEnd g) := by
        by_cases hm : e.1 ∈ positions ws h
        · exact joinPartner_renameWords h hw.right_tensor hi.right_tensor hm
        · rw [joinPartner_renameWords_of_not_mem listOne tsrc hw.right_tensor hi positions_tensor_right' he hm,
            joinPartner_eq_none_of_not_mem ws listOne tsrc hm]
          rfl
      simp only [joinPartner, renameWords]
      rw [hf, hh]
      rcases joinPartner ws listOne tsrc f e with _ | e₁
      · rfl
      · rfl

/-! ## The circles and their cuts -/

/-- **A letter lies on a circle inside the recipe exactly when its renaming lies on one inside the renamed recipe.** -/
theorem innerLetter_renameWords {r : SymPlGH.Record.Direct.Expr} (hw : WordsKept ws ws' g r) (hi : AddrInj g r)
    {x : ℕ × ℕ} (hx : x ∈ positions ws r) :
    InnerLetter ws' listOne tsrc (r.renameWords g) (renPos g x) ↔ InnerLetter ws listOne tsrc r x := by
  constructor
  · intro h y hxy b
    have hy : y ∈ positions ws r := (mem_positions_iff_of_linked hxy).mp hx
    have h' := h (renPos g y) (linked_renameWords listOne tsrc hw hxy) b
    rw [show (renPos g y, b) = renEnd g (y, b) from rfl, joinPartner_renameWords listOne tsrc r hw hi hy] at h'
    intro hn
    exact h' (by rw [hn]; rfl)
  · intro h y' hxy b
    obtain ⟨y, hy, rfl, hl⟩ := (linked_of_renameWords listOne tsrc hw hi hxy).1 x hx rfl
    rw [show (renPos g y, b) = renEnd g (y, b) from rfl, joinPartner_renameWords listOne tsrc r hw hi hy]
    intro hn
    exact h y hl b (Option.map_eq_none_iff.mp hn)

/-- Every cap letter is a position of the recipe. -/
theorem capLetters_positions (rail : Letter → Bool) (r : SymPlGH.Record.Direct.Expr) :
    ∀ x ∈ capLetters ws rail r, x ∈ positions ws r := by
  intro x hx
  obtain ⟨ha, hlt, -⟩ := (mem_capLetters ws rail).mp hx
  exact List.mem_flatMap.mpr ⟨x.1, capAddrs_sub r _ ha, (mem_posWord ws).mpr ⟨rfl, hlt⟩⟩

/-- **The read cap letters of a renamed recipe are the renamed read cap letters.** -/
theorem capLetters_renameWords (rail : Letter → Bool) {r : SymPlGH.Record.Direct.Expr} (hw : WordsKept ws ws' g r) :
    capLetters ws' rail (r.renameWords g) = (capLetters ws rail r).map (renPos g) := by
  unfold capLetters
  rw [capAddrs_renameWords, List.flatMap_map,
    List.flatMap_congr (g := fun a => (posWord ws a).map (renPos g)) fun a ha =>
      posWord_rename (hw a (capAddrs_sub r a ha)),
    ← List.map_flatMap, List.filter_map]
  congr 1
  refine List.filter_congr fun x hx => ?_
  obtain ⟨a, ha, hxa⟩ := List.mem_flatMap.mp hx
  obtain ⟨rfl, -⟩ := (mem_posWord ws).mp hxa
  simp only [Function.comp_apply, letterOf_renPos hw (capAddrs_sub r _ ha)]

open Classical in
/-- **The cuts of the circles of a renamed recipe are the renamed cuts**, the renaming injective on its addresses and
keeping its words. -/
theorem circleCutsOf_renameWords (rail : Letter → Bool) {r : SymPlGH.Record.Direct.Expr} (hw : WordsKept ws ws' g r)
    (hi : AddrInj g r) :
    circleCutsOf ws' listOne tsrc rail (r.renameWords g) = (circleCutsOf ws listOne tsrc rail r).map (renPos g) := by
  have hcp := capLetters_positions (ws := ws) rail r
  unfold circleCutsOf
  rw [capLetters_renameWords rail hw, List.filter_map]
  congr 1
  refine List.filter_congr fun x hx => ?_
  have hxp := hcp x hx
  simp only [Function.comp_apply]
  refine decide_eq_decide.mpr (and_congr (innerLetter_renameWords listOne tsrc hw hi hxp) ?_)
  have hinj : ∀ y ∈ capLetters ws rail r, ∀ z ∈ capLetters ws rail r, renPos g y = renPos g z → y = z :=
    fun y hy z hz e => renPos_inj hi (hcp y hy) (hcp z hz) e
  constructor
  · intro h y hy hxy
    have := h (renPos g y) (List.mem_map_of_mem hy)
      ((linked_renameWords_iff listOne tsrc hw hi hxp (hcp y hy)).mpr hxy)
    rwa [idxOf_map_of_inj (renPos g) _ x (fun z hz e => hinj z hz x hx e),
      idxOf_map_of_inj (renPos g) _ y (fun z hz e => hinj z hz y hy e)] at this
  · intro h y' hy' hxy
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hy'
    rw [idxOf_map_of_inj (renPos g) _ x (fun z hz e => hinj z hz x hx e),
      idxOf_map_of_inj (renPos g) _ y (fun z hz e => hinj z hz y hy e)]
    exact h y hy ((linked_renameWords_iff listOne tsrc hw hi hxp (hcp y hy)).mp hxy)

/-- **A renamed recipe has as many circle cuts as the recipe.** -/
theorem length_circleCutsOf_renameWords (rail : Letter → Bool) {r : SymPlGH.Record.Direct.Expr}
    (hw : WordsKept ws ws' g r) (hi : AddrInj g r) :
    (circleCutsOf ws' listOne tsrc rail (r.renameWords g)).length = (circleCutsOf ws listOne tsrc rail r).length := by
  rw [circleCutsOf_renameWords listOne tsrc rail hw hi, List.length_map]

end Rename

end Expr

end SymPlGH.Record.Direct
