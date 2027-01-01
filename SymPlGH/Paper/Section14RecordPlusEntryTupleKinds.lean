module

public import SymPlGH.Paper.Section14RecordPlusEntryValuesTurns

/-!
# The kinds and start lifts of the variables of an expression of `D⁺` (Section 14.10; Lemma 14.37)

The variables of a compressed expression, in the order of the coordinates of `expandVars`, have their kinds
(`CExpr.varKinds`: an occurrence, or the reader of a letter) and, at a right lift, the lifts of their readers
(`varLifts`: the lift of a reader, and at a reader layer the lift of its letter in the typed word of the layer). The
start datum of a variable (`varStart`) is its lift and its letter, and the kind of a coordinate (`coordKind`) is the
reader of the typed letter of the start datum of its variable. A typed letter of the leaf of a reader variable is the
typed letter of its start datum (`leafEntry_varLifts`, `leafEntry_varStart`), and the kind of the coordinate of a
reader variable is the reader of its typed letter (`coordKind_getD`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (inProgram outP : CExpr R₀.signature → H) (X : CompressedExpansion R₀.signature)
  (ws : WordProgram)

/-- **The lifts of the readers of the variables** of an expression at a right lift, in the order of `CExpr.varKinds`:
none at an occurrence, the lift of a reader, and at a reader layer the lift of each letter in the typed word of the
layer. -/
def varLifts : H → CExpr R₀.signature → List (Option H)
  | _, .occ _ => [none]
  | ρ, .read a => [some (permLift (outP (.read a)) ρ)]
  | ρ, .select ls => (List.range ls.length).map fun j =>
      some (wordPerm T.σ (ls.take j) * permLift (outP (.select ls)) ρ)
  | ρ, .comp f g => varLifts ρ f ++ varLifts ρ g
  | ρ, .tensor f g => varLifts (permLift (outP g) ρ) f ++ varLifts ρ g
  | _, .table _ _ _ => []
  | _, .identity _ => []
  | _, .cup _ => []
  | _, .cap _ => []

theorem length_varLifts : ∀ (ρ : H) (c : CExpr R₀.signature), (varLifts T outP ρ c).length = (CExpr.varKinds c).length
  | _, .occ _ => rfl
  | _, .read _ => rfl
  | _, .select ls => by simp [varLifts, CExpr.varKinds]
  | ρ, .comp f g => by
      simp only [varLifts, CExpr.varKinds, List.length_append, length_varLifts ρ f, length_varLifts ρ g]
  | ρ, .tensor f g => by
      simp only [varLifts, CExpr.varKinds, List.length_append, length_varLifts _ f, length_varLifts ρ g]
  | _, .table _ _ _ => rfl
  | _, .identity _ => rfl
  | _, .cup _ => rfl
  | _, .cap _ => rfl

/-- The letters of the reader variables lie in the leaves and among the variables of an expression. -/
theorem varLetters_bounds : ∀ (c : CExpr R₀.signature) (vb o : ℕ) (x : ℕ × ℕ) (v : ℕ),
    (x, v) ∈ varLetters c vb o → o ≤ x.1 ∧ x.1 < o + leafCount c ∧ vb ≤ v ∧ v < vb + nVars c
  | .comp f g, vb, o, x, v, h => by
      simp only [varLetters, List.mem_append] at h
      have e : nVars (CExpr.comp f g) = nVars f + nVars g := by simp [nVars, CExpr.varKinds]
      have e' : leafCount (CExpr.comp f g) = leafCount f + leafCount g := rfl
      rw [e, e']
      rcases h with h | h
      · have := varLetters_bounds f vb o x v h; omega
      · have := varLetters_bounds g _ _ x v h; omega
  | .tensor f g, vb, o, x, v, h => by
      simp only [varLetters, List.mem_append] at h
      have e : nVars (CExpr.tensor f g) = nVars f + nVars g := by simp [nVars, CExpr.varKinds]
      have e' : leafCount (CExpr.tensor f g) = leafCount f + leafCount g := rfl
      rw [e, e']
      rcases h with h | h
      · have := varLetters_bounds f vb o x v h; omega
      · have := varLetters_bounds g _ _ x v h; omega
  | .read _, vb, o, x, v, h => by
      simp only [varLetters, List.mem_singleton, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [leafCount, nVars, CExpr.varKinds]
  | .select ls, vb, o, x, v, h => by
      simp only [varLetters, List.mem_map, List.mem_range, Prod.mk.injEq] at h
      obtain ⟨j, hj, rfl, rfl⟩ := h
      simp [leafCount, nVars, CExpr.varKinds]; omega
  | .occ _, _, _, _, _, h => by simp [varLetters] at h
  | .identity _, _, _, _, _, h => by simp [varLetters] at h
  | .cup _, _, _, _, _, h => by simp [varLetters] at h
  | .cap _, _, _, _, _, h => by simp [varLetters] at h
  | .table _ _ _, _, _, _, _, h => by simp [varLetters] at h

/-- The leaves of an expression with their lifts lie at its leaves. -/
theorem leafInfo_bounds : ∀ (ρ : H) (c : CExpr R₀.signature) (o : ℕ) (e : ℕ × CExpr R₀.signature × H),
    e ∈ leafInfo (outP := outP) ρ c o → o ≤ e.1 ∧ e.1 < o + leafCount c
  | ρ, .comp f g, o, e, h => by
      simp only [leafInfo, List.mem_append] at h
      have e' : leafCount (CExpr.comp f g) = leafCount f + leafCount g := rfl
      rw [e']
      rcases h with h | h
      · have := leafInfo_bounds ρ f o e h; omega
      · have := leafInfo_bounds ρ g _ e h; omega
  | ρ, .tensor f g, o, e, h => by
      simp only [leafInfo, List.mem_append] at h
      have e' : leafCount (CExpr.tensor f g) = leafCount f + leafCount g := rfl
      rw [e']
      rcases h with h | h
      · have := leafInfo_bounds _ f o e h; omega
      · have := leafInfo_bounds ρ g _ e h; omega
  | _, .occ _, _, e, h | _, .read _, _, e, h | _, .select _, _, e, h | _, .identity _, _, e, h
  | _, .cup _, _, e, h | _, .cap _, _, e, h | _, .table _ _ _, _, e, h => by
      simp only [leafInfo, List.mem_singleton] at h
      subst h
      simp [leafCount]

/-- The letters read by a leaf at the offset `o'` are at `o'`. -/
theorem leafRunSrc_fst (c : CExpr R₀.signature) (o' : ℕ) (hc : ∀ f g, c ≠ .comp f g ∧ c ≠ .tensor f g)
    (y : (ℕ × ℕ) × Bool) (hy : y ∈ runSrc ws c o') : y.1.1 = o' := by
  cases c with
  | comp f g => exact absurd rfl (hc f g).1
  | tensor f g => exact absurd rfl (hc f g).2
  | cap w =>
      simp only [runSrc, lettersAt, List.mem_append, List.mem_reverse, List.mem_map, List.mem_range] at hy
      rcases hy with ⟨i, -, rfl⟩ | ⟨i, -, rfl⟩ <;> rfl
  | cup _ => simp [runSrc] at hy
  | _ => simp only [runSrc, lettersAt, List.mem_map, List.mem_range] at hy; obtain ⟨i, -, rfl⟩ := hy; rfl

/-- The letters written by a leaf at the offset `o'` are at `o'`. -/
theorem leafRunTgt_fst (c : CExpr R₀.signature) (o' : ℕ) (hc : ∀ f g, c ≠ .comp f g ∧ c ≠ .tensor f g)
    (y : (ℕ × ℕ) × Bool) (hy : y ∈ runTgt ws c o') : y.1.1 = o' := by
  cases c with
  | comp f g => exact absurd rfl (hc f g).1
  | tensor f g => exact absurd rfl (hc f g).2
  | cup w =>
      simp only [runTgt, lettersAt, List.mem_append, List.mem_reverse, List.mem_map, List.mem_range] at hy
      rcases hy with ⟨i, -, rfl⟩ | ⟨i, -, rfl⟩ <;> rfl
  | cap _ => simp [runTgt] at hy
  | read _ => simp only [runTgt, List.mem_singleton] at hy; subst hy; rfl
  | identity _ => simp only [runTgt, lettersAt, List.mem_map, List.mem_range] at hy; obtain ⟨i, -, rfl⟩ := hy; rfl
  | _ => simp only [runTgt, List.mem_map, List.mem_range] at hy; obtain ⟨i, -, rfl⟩ := hy; rfl

/-- The leaves listed with their lifts are leaves. -/
theorem leafInfo_leaf : ∀ (ρ : H) (c : CExpr R₀.signature) (o : ℕ) (e : ℕ × CExpr R₀.signature × H),
    e ∈ leafInfo (outP := outP) ρ c o → ∀ f g, e.2.1 ≠ .comp f g ∧ e.2.1 ≠ .tensor f g
  | ρ, .comp f g, o, e, h => by
      simp only [leafInfo, List.mem_append] at h
      rcases h with h | h
      · exact leafInfo_leaf ρ f o e h
      · exact leafInfo_leaf ρ g _ e h
  | ρ, .tensor f g, o, e, h => by
      simp only [leafInfo, List.mem_append] at h
      rcases h with h | h
      · exact leafInfo_leaf _ f o e h
      · exact leafInfo_leaf ρ g _ e h
  | _, .occ _, _, e, h | _, .read _, _, e, h | _, .select _, _, e, h | _, .identity _, _, e, h
  | _, .cup _, _, e, h | _, .cap _, _, e, h | _, .table _ _ _, _, e, h => by
      simp only [leafInfo, List.mem_singleton] at h
      subst h
      intro f g
      exact ⟨(by intro h; cases h), (by intro h; cases h)⟩

/-- The offset of a letter of a leaf entry is the offset of its leaf. -/
theorem leafEntry_offset {ρ : H} {c : CExpr R₀.signature} {o : ℕ} {x : ℕ × ℕ} {a : Fin RT.letters}
    {e : ℕ × CExpr R₀.signature × H} (he : e ∈ leafInfo (outP := outP) ρ c o) {k : ℕ}
    (hk : ((runSrc ws e.2.1 e.1)[k]?).map Prod.fst = some x ∨ ((runTgt ws e.2.1 e.1)[k]?).map Prod.fst = some x) :
    x.1 = e.1 := by
  rcases hk with hk | hk
  · obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hk
    exact leafRunSrc_fst ws _ _ (leafInfo_leaf outP ρ c o e he) y (List.mem_of_getElem? hy)
  · obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hk
    exact leafRunTgt_fst ws _ _ (leafInfo_leaf outP ρ c o e he) y (List.mem_of_getElem? hy)

/-- **A typed letter of the leaf of a reader variable is the typed letter of the reader at its lift** (the letter of a
reader, or of a reader layer at its place). -/
theorem leafEntry_varLifts : ∀ (c : CExpr R₀.signature) (ρ : H) (vb o : ℕ) (x : ℕ × ℕ) (v : ℕ) (a : Fin RT.letters),
    (x, v) ∈ varLetters c vb o → LeafEntry T inProgram outP X ws ρ c o x a →
      ∃ (a' : Fin R₀.letters) (l : H), (CExpr.varKinds c)[v - vb]? = some (some a') ∧
        (varLifts T outP ρ c)[v - vb]? = some (some l) ∧ a = T.lo l a'
  | .comp f g, ρ, vb, o, x, v, a, h, ⟨e, he, k, hk⟩ => by
      simp only [varLetters, List.mem_append] at h
      simp only [leafInfo, List.mem_append] at he
      have hoff := leafEntry_offset outP ws (c := .comp f g) (ρ := ρ) (o := o) (a := a)
        (by simp only [leafInfo, List.mem_append]; exact he) (hk.imp (fun h => h.1) (fun h => h.1))
      have hlen := length_varLifts T outP ρ f
      rcases h with h | h
      · have hb := varLetters_bounds f vb o x v h
        rcases he with he | he
        · obtain ⟨a', l, h1, h2, h3⟩ := leafEntry_varLifts f ρ vb o x v a h ⟨e, he, k, hk⟩
          refine ⟨a', l, ?_, ?_, h3⟩
          · simp only [CExpr.varKinds]; rw [List.getElem?_append_left (by simp only [nVars] at hb; omega)]; exact h1
          · simp only [varLifts]; rw [List.getElem?_append_left (by rw [hlen]; simp only [nVars] at hb; omega)]; exact h2
        · have := leafInfo_bounds outP ρ g _ e he; omega
      · have hb := varLetters_bounds g _ _ x v h
        rcases he with he | he
        · have := leafInfo_bounds outP ρ f o e he; omega
        · obtain ⟨a', l, h1, h2, h3⟩ := leafEntry_varLifts g ρ _ _ x v a h ⟨e, he, k, hk⟩
          have hv : v - vb = nVars f + (v - (vb + nVars f)) := by omega
          refine ⟨a', l, ?_, ?_, h3⟩
          · simp only [CExpr.varKinds]; rw [hv, List.getElem?_append_right (by simp only [nVars]; omega)]
            simp only [nVars, Nat.add_sub_cancel_left]; exact h1
          · simp only [varLifts]; rw [hv, List.getElem?_append_right (by rw [hlen]; simp only [nVars]; omega)]
            simp only [hlen, nVars, Nat.add_sub_cancel_left]; exact h2
  | .tensor f g, ρ, vb, o, x, v, a, h, ⟨e, he, k, hk⟩ => by
      simp only [varLetters, List.mem_append] at h
      simp only [leafInfo, List.mem_append] at he
      have hoff := leafEntry_offset outP ws (c := .tensor f g) (ρ := ρ) (o := o) (a := a)
        (by simp only [leafInfo, List.mem_append]; exact he) (hk.imp (fun h => h.1) (fun h => h.1))
      have hlen := length_varLifts T outP (permLift (outP g) ρ) f
      rcases h with h | h
      · have hb := varLetters_bounds f vb o x v h
        rcases he with he | he
        · obtain ⟨a', l, h1, h2, h3⟩ := leafEntry_varLifts f _ vb o x v a h ⟨e, he, k, hk⟩
          refine ⟨a', l, ?_, ?_, h3⟩
          · simp only [CExpr.varKinds]; rw [List.getElem?_append_left (by simp only [nVars] at hb; omega)]; exact h1
          · simp only [varLifts]; rw [List.getElem?_append_left (by rw [hlen]; simp only [nVars] at hb; omega)]; exact h2
        · have := leafInfo_bounds outP ρ g _ e he; omega
      · have hb := varLetters_bounds g _ _ x v h
        rcases he with he | he
        · have := leafInfo_bounds outP _ f o e he; omega
        · obtain ⟨a', l, h1, h2, h3⟩ := leafEntry_varLifts g ρ _ _ x v a h ⟨e, he, k, hk⟩
          have hv : v - vb = nVars f + (v - (vb + nVars f)) := by omega
          refine ⟨a', l, ?_, ?_, h3⟩
          · simp only [CExpr.varKinds]; rw [hv, List.getElem?_append_right (by simp only [nVars]; omega)]
            simp only [nVars, Nat.add_sub_cancel_left]; exact h1
          · simp only [varLifts]; rw [hv, List.getElem?_append_right (by rw [hlen]; simp only [nVars]; omega)]
            simp only [hlen, nVars, Nat.add_sub_cancel_left]; exact h2
  | .read b, ρ, vb, o, x, v, a, h, ⟨e, he, k, hk⟩ => by
      simp only [varLetters, List.mem_singleton, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [leafInfo, List.mem_singleton] at he
      subst he
      rcases hk with ⟨hk, -⟩ | ⟨hk, hw⟩
      · exfalso
        simp only [runSrc, lettersAt] at hk
        rcases k with _ | k <;> simp at hk
      · rcases k with _ | k
        · have hw' := getElem?_word (T := T) (outLettersC X ws (CExpr.read b)) (permLift (outP (CExpr.read b)) ρ) 0
          rw [hw] at hw'
          refine ⟨b, permLift (outP (.read b)) ρ, by simp [CExpr.varKinds], by simp [varLifts], ?_⟩
          simp only [outLettersC, List.getElem?_cons_zero, List.take_zero, Option.map_some, Option.some.injEq]
            at hw'
          rw [hw']
          simp [wordPerm]
        · simp [runTgt] at hk
  | .select ls, ρ, vb, o, x, v, a, h, ⟨e, he, k, hk⟩ => by
      simp only [varLetters, List.mem_map, List.mem_range, Prod.mk.injEq] at h
      obtain ⟨j, hj, rfl, rfl⟩ := h
      simp only [leafInfo, List.mem_singleton] at he
      subst he
      rcases hk with ⟨hk, -⟩ | ⟨hk, hw⟩
      · exfalso
        simp only [runSrc, lettersAt] at hk
        obtain ⟨y, hy, hy'⟩ := Option.map_eq_some_iff.mp hk
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (List.mem_of_getElem? hy)
        simp only [Prod.mk.injEq] at hy'
        rw [List.mem_range] at hi
        omega
      · obtain ⟨y, hy, hy'⟩ := Option.map_eq_some_iff.mp hk
        simp only [runTgt, List.getElem?_map, List.getElem?_range] at hy
        by_cases hkl : k < ls.length
        · rw [List.getElem?_eq_getElem (by simpa using hkl), List.getElem_range, Option.map_some,
            Option.some.injEq] at hy
          subst hy
          simp only [Prod.mk.injEq] at hy'
          have hkj : k = j := by omega
          subst hkj
          have hw' := getElem?_word (T := T) (outLettersC X ws (CExpr.select ls))
            (permLift (outP (CExpr.select ls)) ρ) k
          rw [hw] at hw'
          simp only [outLettersC, List.getElem?_eq_getElem hkl, Option.map_some, Option.some.injEq] at hw'
          refine ⟨ls[k], wordPerm T.σ (ls.take k) * permLift (outP (.select ls)) ρ, ?_, ?_, hw'⟩
          · simp [CExpr.varKinds, hkl]
          · simp [varLifts, hkl]
        · rw [List.getElem?_eq_none (by simpa using hkl)] at hy
          simp at hy
  | .occ _, _, _, _, _, _, _, h, _ => by simp [varLetters] at h
  | .identity _, _, _, _, _, _, _, h, _ => by simp [varLetters] at h
  | .cup _, _, _, _, _, _, _, h, _ => by simp [varLetters] at h
  | .cap _, _, _, _, _, _, _, h, _ => by simp [varLetters] at h
  | .table _ _ _, _, _, _, _, _, _, h, _ => by simp [varLetters] at h

/-- **The start datum of a variable** of an expression: the lift (at the right lift `1`) and the letter of its reader;
`(1, a₀)` off the reader variables. -/
def varStart (a₀ : Fin R₀.letters) (c : CExpr R₀.signature) (lab : ℕ × ℕ) : H × Fin R₀.letters :=
  match (CExpr.varKinds c)[lab.1]?, (varLifts T outP 1 c)[lab.1]? with
  | some (some a), some (some l) => (l, a)
  | _, _ => (1, a₀)

/-- **A typed letter of the leaf of a reader variable is the typed letter of its start datum.** -/
theorem leafEntry_varStart (a₀ : Fin R₀.letters) (c : CExpr R₀.signature) (lab : ℕ × ℕ) (x : ℕ × ℕ)
    (a : Fin RT.letters) (h : (x, lab.1) ∈ varLetters c 0 0) (hE : LeafEntry T inProgram outP X ws 1 c 0 x a) :
    a = T.lo (varStart T outP a₀ c lab).1 (varStart T outP a₀ c lab).2 := by
  obtain ⟨a', l, h1, h2, h3⟩ := leafEntry_varLifts T inProgram outP X ws c 1 0 0 x lab.1 a h hE
  simp only [Nat.sub_zero] at h1 h2
  simp only [varStart, h1, h2]
  exact h3

/-- **The kind of a coordinate**: the reader of the typed letter of the start datum of its variable, among the
coordinates `ps` of the variables. -/
def coordKind (a₀ : Fin R₀.letters) (c : CExpr R₀.signature) (ps : List ℕ) (j : ℕ) : LabShape RT.letters :=
  if ps.idxOf j < ps.length then
    match (CExpr.varKinds c)[ps.idxOf j]? with
    | some (some _) => .reader (T.lo (varStart T outP a₀ c (ps.idxOf j, 0)).1 (varStart T outP a₀ c (ps.idxOf j, 0)).2)
    | _ => .perm
  else .perm

/-- **The kind of the coordinate of a reader variable is the reader of the typed letter of its start datum**, the
coordinates being increasing. -/
theorem coordKind_getD (a₀ : Fin R₀.letters) (c : CExpr R₀.signature) (ps : List ℕ) (hps : ps.Pairwise (· < ·))
    (lab : ℕ × ℕ) (hv : lab.1 < ps.length) {a : Fin R₀.letters} (hk : (CExpr.varKinds c)[lab.1]? = some (some a)) :
    coordKind T outP a₀ c ps (ps.getD lab.1 0) =
      .reader (T.lo (varStart T outP a₀ c lab).1 (varStart T outP a₀ c lab).2) := by
  have hnd : ps.Nodup := hps.imp (fun h => Nat.ne_of_lt h)
  have hg : ps.getD lab.1 0 = ps[lab.1] := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv]
  have hi : ps.idxOf (ps.getD lab.1 0) = lab.1 := by rw [hg]; exact List.get_idxOf hnd ⟨lab.1, hv⟩
  have hst : varStart T outP a₀ c (lab.1, 0) = varStart T outP a₀ c lab := rfl
  unfold coordKind
  rw [hi, if_pos hv, hk, hst]

end SymPlGH.Paper.Section14Record
