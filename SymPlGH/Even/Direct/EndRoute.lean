module

public import SymPlGH.Even.Direct.EndBands

/-!
# The pieces of the tables of the route

Lemma 14.37 with Lemmas 14.23 and 14.34: the letter sources of the tables of
the route (`letterSrcAt`) have boundedly many pieces at every table: a transport shifts its outputs by one onto its
inputs, an enlarged strip joins the letters of its far word and of its dual in reverse and continues its leg, a leaf
shifts by one, and the unit and the split of an enlarged COPY have fixed single joins (`letterSrcPieces`,
`letterSrcTablePieces`). With them the band systems of the recipes give identifiers of the orbits of the doubled ends at
the route (`routeOrbitIds`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Algorithm.Bands

section LetterSrc

variable (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind)

/-- **The pieces of the letter sources of a table of the route** with `n` input and `m` output letters. -/
def letterSrcPieces (l n m : ℕ) : List Piece :=
  if l = transportLabel then [(1, 0, m - 1, false)] else
    match coreOf l with
    | some (.sl _) => [(0, n + m - (m - n) / 2, (m - n) / 2, true), ((m - n) / 2, 0, n, false),
        ((m - n) / 2 + n, n, m - (m - n) / 2 - n, true)]
    | some (.cu _) => [(0, 0, 1, false), (2, 1, 1, false)]
    | some (.dp _) => [(0, 0, 1, false), (2, n + 3, 1, false), (3, n + 2, 1, false), (5, 2, 1, false)]
    | some (.dl _) => [(0, 1, m, false)]
    | _ => []

variable {transportLabel coreOf}

/-- The cup source map is defined only at `0 ↦ 0` and `2 ↦ 1`. -/
theorem cuSrc_eq_some {j i : ℕ} (h : cuSrc j = some i) : (j = 0 ∧ i = 0) ∨ (j = 2 ∧ i = 1) := by
  unfold cuSrc at h
  split at h <;> simp_all

/-- The decoder source map is defined only at its four listed positions. -/
theorem dpSrc_eq_some {n j i : ℕ} (h : dpSrc n j = some i) :
    (j = 0 ∧ i = 0) ∨ (j = 2 ∧ i = n + 3) ∨ (j = 3 ∧ i = n + 2) ∨ (j = 5 ∧ i = 2) := by
  unfold dpSrc at h
  split at h <;> simp_all

/-- The source map of the transport sends `j` to `j - 1` and `0` to nothing. -/
theorem letterSrcAt_transport (n m j : ℕ) :
    letterSrcAt transportLabel coreOf transportLabel n m j = if j = 0 then none else some (j - 1) := by
  simp [letterSrcAt, tableSrcAt]

/-- The source map of a core label is read off its core. -/
theorem letterSrcAt_core {l : ℕ} (hl : l ≠ transportLabel) (n m j : ℕ) :
    letterSrcAt transportLabel coreOf l n m j =
      match coreOf l with
      | some (.sl _) => slLetterSrc n m j
      | some (.cu _) => cuSrc j
      | some (.dp _) => dpSrc n j
      | some (.dl _) => some (j + 1)
      | _ => none := by
  unfold letterSrcAt tableSrcAt
  rw [ite_eq_right hl, ite_eq_right hl]
  rcases coreOf l with _ | ⟨_ | _ | _ | _ | _⟩ <;> rfl

/-- A piece of length one sends `a` to `b`. -/
theorem pieceAt_single {a b x y : ℕ} (h : pieceAt x (a, b, 1, false) = some y) : x = a ∧ y = b := by
  obtain ⟨hx, rfl⟩ := pieceAt_eq_some_iff.mp h
  simp only [InIv] at hx
  simp only [Bool.false_eq_true, ↓reduceIte]
  omega

/-- **The pieces of the letter sources of the route tables.** -/
def letterSrcTablePieces (listOne : ℕ → Bool) : TablePieces listOne (letterSrcAt transportLabel coreOf) where
  pieces := letterSrcPieces transportLabel coreOf
  agree l n m _ p hp j i hji hjm := by
    unfold letterSrcPieces at hp
    by_cases hl : l = transportLabel
    · subst hl
      rw [ite_eq_left rfl, List.mem_singleton] at hp
      subst hp
      obtain ⟨hj, rfl⟩ := pieceAt_eq_some_iff.mp hji
      simp only [InIv] at hj
      rw [letterSrcAt_transport, ite_eq_right (by omega)]
      simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
      omega
    · rw [ite_eq_right hl] at hp
      rw [letterSrcAt_core hl]
      rcases hk : coreOf l with _ | ⟨_ | s | s | s | s⟩ <;> rw [hk] at hp <;> simp only at hp ⊢
      · exact absurd hp List.not_mem_nil
      · exact absurd hp List.not_mem_nil
      · rcases List.mem_cons.mp hp with rfl | hp
        · obtain ⟨rfl, rfl⟩ := pieceAt_single hji
          rfl
        · rw [List.mem_singleton] at hp
          subst hp
          obtain ⟨rfl, rfl⟩ := pieceAt_single hji
          rfl
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl <;> obtain ⟨rfl, rfl⟩ := pieceAt_single hji <;> rfl
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        unfold slLetterSrc
        rcases hp with rfl | rfl | rfl <;> obtain ⟨hj, rfl⟩ := pieceAt_eq_some_iff.mp hji <;>
          simp only [InIv] at hj
        · rw [ite_eq_left (by omega)]
          simp only [↓reduceIte, Option.some.injEq]
          omega
        · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
          simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
          omega
        · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hjm]
          simp only [↓reduceIte, Option.some.injEq]
          omega
      · rw [List.mem_singleton] at hp
        subst hp
        obtain ⟨hj, rfl⟩ := pieceAt_eq_some_iff.mp hji
        simp only [InIv] at hj
        simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
        omega
  cover l n m _ j hj i hji _ := by
    unfold letterSrcPieces
    by_cases hl : l = transportLabel
    · subst hl
      rw [ite_eq_left rfl]
      rw [letterSrcAt_transport] at hji
      have hj0 : j ≠ 0 := fun h => by rw [ite_eq_left h] at hji; exact absurd hji (by simp)
      exact ⟨_, List.mem_singleton_self _, by simp only [InIv]; omega⟩
    · rw [ite_eq_right hl]
      rw [letterSrcAt_core hl] at hji
      rcases hk : coreOf l with _ | ⟨_ | s | s | s | s⟩ <;> rw [hk] at hji <;> simp only at hji ⊢
      · exact absurd hji (by simp)
      · exact absurd hji (by simp)
      · rcases cuSrc_eq_some hji with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨_, List.mem_cons_self, by simp only [InIv]; omega⟩
        · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by simp only [InIv]; omega⟩
      · rcases dpSrc_eq_some hji with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨_, List.mem_cons_self, by simp only [InIv]; omega⟩
        · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by simp only [InIv]; omega⟩
        · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), by simp only [InIv]; omega⟩
        · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)),
            by simp only [InIv]; omega⟩
      · by_cases h1 : j < (m - n) / 2
        · exact ⟨_, List.mem_cons_self, by simp only [InIv]; omega⟩
        · by_cases h2 : j < (m - n) / 2 + n
          · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by simp only [InIv]; omega⟩
          · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), by simp only [InIv]; omega⟩
      · exact ⟨_, List.mem_cons_self, by simp only [InIv]; omega⟩

end LetterSrc

/-- **Identifiers of the orbits of the doubled ends of the recipes of the route**, from the band systems with the
pieces of the letter sources. -/
noncomputable def routeOrbitIds (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (listOne : ℕ → Bool)
    (rail : Letter → Bool) : OrbitIds listOne (letterSrcAt transportLabel coreOf) rail :=
  bandOrbitIds rail (letterSrcTablePieces listOne)

end SymPlGH.Record.Direct
