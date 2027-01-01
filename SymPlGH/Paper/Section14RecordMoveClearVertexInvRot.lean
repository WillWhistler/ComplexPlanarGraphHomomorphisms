module

public import SymPlGH.Paper.Section14RecordMoveClearVertexInvAtoms
public import SymPlGH.Paper.Section14RecordMoveClearVertexSectors

/-!
# The sectors of a cleared tree and of a re-rooted tree (proof of Theorem 14.10, `Clearing`; Lemma 14.23)

The atoms of a contour are cut at its corners into sectors (`splitAC`, as `splitCorners` cuts the tokens). The
spelling of the contour of the cleared tree by its atoms, the cups at the gaps and the removal of the cups all go
sector by sector (`TA.sectors`, `Cupped.sectors`, `splitAC_cleanA`).

Re-rooting a tree at a corner leaf rotates its contour (`RTree.rerootIn_oatoms`): the contour after the leaf, the
contour of the tree attached at the old root, then the contour before the leaf, each item read with the same letters
(a crossing on the path changes its passage and its two sides change places). So the sectors rotate
(`rerootIn_sectors`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-! ## Sectors of atoms -/

/-- An atom that is a corner. -/
def CAtom.isCorner : CAtom → Bool
  | .corner _ => true
  | _ => false

/-- **The sectors of a list of atoms**: the atoms between consecutive corners. -/
def splitAC : List CAtom → List (List CAtom)
  | [] => [[]]
  | .corner _ :: rest => [] :: splitAC rest
  | a :: rest =>
    match splitAC rest with
    | s :: ss => (a :: s) :: ss
    | [] => [[a]]

theorem splitAC_ne_nil : ∀ A : List CAtom, splitAC A ≠ []
  | [] => by simp [splitAC]
  | .corner _ :: _ => by simp [splitAC]
  | .old _ _ :: rest => by
    simp only [splitAC]; split <;> simp
  | .cupA _ :: rest => by
    simp only [splitAC]; split <;> simp
  | .cupB _ :: rest => by
    simp only [splitAC]; split <;> simp
  | .gapM _ :: rest => by
    simp only [splitAC]; split <;> simp

theorem splitAC_eq_cons (A : List CAtom) : ∃ s ss, splitAC A = s :: ss := by
  cases h : splitAC A with
  | nil => exact absurd h (splitAC_ne_nil A)
  | cons s ss => exact ⟨s, ss, rfl⟩

theorem splitAC_cons {a : CAtom} (ha : a.isCorner = false) (A : List CAtom) :
    splitAC (a :: A) = (a :: (splitAC A).headD []) :: (splitAC A).tail := by
  obtain ⟨s, ss, hs⟩ := splitAC_eq_cons A
  cases a with
  | corner c => simp [CAtom.isCorner] at ha
  | old it inv => simp only [splitAC, hs]; rfl
  | cupA P => simp only [splitAC, hs]; rfl
  | cupB P => simp only [splitAC, hs]; rfl
  | gapM g => simp only [splitAC, hs]; rfl

theorem splitAC_append_free : ∀ (C A : List CAtom), (∀ a ∈ C, a.isCorner = false) →
    splitAC (C ++ A) = (C ++ (splitAC A).headD []) :: (splitAC A).tail
  | [], A, _ => by
    obtain ⟨s, ss, hs⟩ := splitAC_eq_cons A
    simp [hs]
  | a :: C, A, h => by
    rw [List.cons_append, splitAC_cons (h a List.mem_cons_self)]
    have ih := splitAC_append_free C A fun b hb => h b (List.mem_cons_of_mem _ hb)
    simp [ih]

theorem splitAC_append_corner : ∀ (A B : List CAtom) (k : ℕ),
    splitAC (A ++ .corner k :: B) = splitAC A ++ splitAC B
  | [], B, k => by simp [splitAC]
  | .corner c :: A, B, k => by
    simp only [List.cons_append, splitAC, splitAC_append_corner A B k, List.cons_append]
  | a :: A, B, k => by
    by_cases ha : a.isCorner = true
    · cases a <;> simp [CAtom.isCorner] at ha
      simp only [List.cons_append, splitAC, splitAC_append_corner A B k]
    · have ha' : a.isCorner = false := by simpa using ha
      rw [List.cons_append, splitAC_cons ha', splitAC_cons ha', splitAC_append_corner A B k]
      obtain ⟨s, ss, hs⟩ := splitAC_eq_cons A
      simp [hs]

theorem splitAC_length : ∀ A : List CAtom, (splitAC A).length = (A.filter CAtom.isCorner).length + 1
  | [] => rfl
  | .corner c :: A => by simp [splitAC, splitAC_length A, List.filter_cons, CAtom.isCorner]
  | a :: A => by
    by_cases ha : a.isCorner = true
    · cases a <;> simp [CAtom.isCorner] at ha
      simp [splitAC, splitAC_length A, List.filter_cons, CAtom.isCorner]
    · have ha' : a.isCorner = false := by simpa using ha
      rw [splitAC_cons ha', List.filter_cons]
      obtain ⟨s, ss, hs⟩ := splitAC_eq_cons A
      have := splitAC_length A
      simp only [hs, List.length_cons, List.tail_cons] at this ⊢
      simp [ha']; omega

/-! ## Sector by sector -/

theorem splitCorners_eq_cons (T : List CTok) : ∃ s ss, splitCorners T = s :: ss := by
  cases h : splitCorners T with
  | nil => exact absurd h (splitCorners_ne_nil_cv T)
  | cons s ss => exact ⟨s, ss, rfl⟩

theorem CTok.splitCorners_cons {t : CTok} (ht : ∀ c, t ≠ .corner c) (T : List CTok) :
    splitCorners (t :: T) = (t :: (splitCorners T).headD []) :: (splitCorners T).tail := by
  obtain ⟨s, ss, hs⟩ := splitCorners_eq_cons T
  cases t with
  | corner c => exact absurd rfl (ht c)
  | item it => simp only [splitCorners, hs]; rfl
  | gap g => simp only [splitCorners, hs]; rfl

theorem TA.letters_free {ch : List CAtom} (h : ∀ a ∈ ch, a.IsLetter) : ∀ a ∈ ch, a.isCorner = false := by
  intro a ha
  have := h a ha
  cases a <;> simp_all [CAtom.IsLetter, CAtom.isCorner]

/-- **A contour spells its atoms sector by sector.** -/
theorem TA.sectors {ws : WordProgram} : ∀ {T : List CTok} {A : List CAtom}, TA ws T A →
    List.Forall₂ (TA ws) (splitCorners T) (splitAC A)
  | _, _, .nil => .cons .nil .nil
  | _, _, .item it ch T A hw hl h => by
    have ih := h.sectors
    rw [CTok.splitCorners_cons (fun c => by simp) T, splitAC_append_free ch A (TA.letters_free hl)]
    obtain ⟨s, ss, hs⟩ := splitCorners_eq_cons T
    obtain ⟨s', ss', hs'⟩ := splitAC_eq_cons A
    rw [hs, hs'] at ih ⊢
    obtain ⟨h₁, h₂⟩ := List.forall₂_cons.mp ih
    exact .cons (.item it ch _ _ hw hl h₁) h₂
  | _, _, .corner c T A h => by
    simp only [splitCorners, splitAC]
    exact .cons .nil h.sectors
  | _, _, .gap g T A h => by
    have ih := h.sectors
    rw [CTok.splitCorners_cons (fun c => by simp) T, splitAC_cons (a := .gapM g) rfl A]
    obtain ⟨s, ss, hs⟩ := splitCorners_eq_cons T
    obtain ⟨s', ss', hs'⟩ := splitAC_eq_cons A
    rw [hs, hs'] at ih ⊢
    obtain ⟨h₁, h₂⟩ := List.forall₂_cons.mp ih
    exact .cons (.gap g _ _ h₁) h₂

theorem Cupped.sectors_aux {a : CAtom} (ha : a.isCorner = false) {A : List CAtom} (hA : ∀ s ∈ splitAC A, Cupped s)
    (hh : ∀ s, Cupped s → Cupped (a :: s)) : ∀ s ∈ splitAC (a :: A), Cupped s := by
  rw [splitAC_cons ha]
  obtain ⟨s₀, ss, hs⟩ := splitAC_eq_cons A
  rw [hs] at hA ⊢
  intro s h
  rcases List.mem_cons.mp h with rfl | h
  · exact hh _ (hA s₀ List.mem_cons_self)
  · exact hA s (List.mem_cons_of_mem _ h)

/-- **The cups stand at the gaps in every sector.** -/
theorem Cupped.sectors : ∀ {A : List CAtom}, Cupped A → ∀ s ∈ splitAC A, Cupped s
  | _, .nil => by intro s hs; simp [splitAC] at hs; subst hs; exact .nil
  | _, .old it inv A h => Cupped.sectors_aux rfl h.sectors fun s hs => .old it inv s hs
  | _, .corner c A h => by
    simp only [splitAC]
    intro s hs
    rcases List.mem_cons.mp hs with rfl | hs
    · exact .nil
    · exact h.sectors s hs
  | _, .gapNone A h => Cupped.sectors_aux rfl h.sectors fun s hs => .gapNone s hs
  | _, .cup P A h => by
    have e : CAtom.cupA P :: CAtom.gapM (some P) :: CAtom.cupB P :: A = [.cupA P, .gapM (some P), .cupB P] ++ A := rfl
    rw [e, splitAC_append_free [.cupA P, .gapM (some P), .cupB P] A (by simp [CAtom.isCorner])]
    have hA := h.sectors
    obtain ⟨s₀, ss, hs⟩ := splitAC_eq_cons A
    rw [hs] at hA ⊢
    intro s hs'
    rcases List.mem_cons.mp hs' with rfl | hs'
    · exact .cup P _ (hA s₀ List.mem_cons_self)
    · exact hA s (List.mem_cons_of_mem _ hs')

theorem splitAC_cleanA : ∀ A : List CAtom, splitAC (cleanA A) = (splitAC A).map cleanA
  | [] => rfl
  | .corner c :: A => by
    simp only [cleanA, List.filter_cons, CAtom.kept, ite_true, splitAC, List.map_cons]
    rw [← cleanA, splitAC_cleanA A]; rfl
  | a :: A => by
    by_cases ha : a.isCorner = true
    · cases a <;> simp [CAtom.isCorner] at ha
      simp only [cleanA, List.filter_cons, CAtom.kept, ite_true, splitAC, List.map_cons]
      rw [← cleanA, splitAC_cleanA A]; rfl
    · have ha' : a.isCorner = false := by simpa using ha
      rw [splitAC_cons ha']
      have ih := splitAC_cleanA A
      obtain ⟨s, ss, hs⟩ := splitAC_eq_cons A
      rw [hs, List.map_cons] at ih
      simp only [hs, List.headD_cons, List.tail_cons, List.map_cons]
      cases hk : a.kept
      · simp only [cleanA, List.filter_cons, hk, Bool.false_eq_true, ite_false]
        rw [← cleanA, ih]
        rfl
      · simp only [cleanA, List.filter_cons, hk, ite_true]
        rw [splitAC_cons ha', ← cleanA, ih]
        rfl

/-! ## Re-rooting rotates the contour -/

/-- The names of the corners among atoms. -/
def cornersOf (A : List CAtom) : List ℕ := A.filterMap fun | .corner c => some c | _ => none

theorem cornersOf_append (A B : List CAtom) : cornersOf (A ++ B) = cornersOf A ++ cornersOf B := by
  simp [cornersOf]

mutual
theorem RTree.cornersOf_oatoms : ∀ t : RTree, cornersOf t.oatoms = t.cornerNames
  | .equality cs => RForest.cornersOf_oatoms cs
  | .crossing _ _ _ c => by
    simp only [RTree.oatoms, RTree.cornerNames]
    rw [show ∀ (a : CAtom) (L : List CAtom), a :: L = [a] ++ L from fun _ _ => rfl, cornersOf_append,
      cornersOf_append, RTree.cornersOf_oatoms c]
    simp [cornersOf]
  | .readout _ _ _ _ => rfl
  | .corner _ => rfl

theorem RForest.cornersOf_oatoms : ∀ cs : RForest, cornersOf cs.oatoms = cs.cornerNames
  | .nil => rfl
  | .cons t rest => by
    simp only [RForest.oatoms, RForest.cornerNames]
    rw [cornersOf_append, RTree.cornersOf_oatoms t, RForest.cornersOf_oatoms rest]
end

theorem RForest.oatoms_ofTrees : ∀ L : List RTree, (RForest.ofTrees L).oatoms = L.flatMap RTree.oatoms
  | [] => rfl
  | t :: L => by simp [RForest.ofTrees, RForest.oatoms, RForest.oatoms_ofTrees L]

theorem RForest.oatoms_trees : ∀ cs : RForest, cs.trees.flatMap RTree.oatoms = cs.oatoms
  | .nil => rfl
  | .cons t rest => by simp [RForest.trees, RForest.oatoms, RForest.oatoms_trees rest]

/-- **Two atoms read alike**: two corners, or two old items with the same letters. -/
def AtomEq (ws : WordProgram) (a b : CAtom) : Prop :=
  (a.isCorner = true ∧ b.isCorner = true) ∨
    ∃ it inv it' inv', a = .old it inv ∧ b = .old it' inv' ∧ itemWordS ws it inv = itemWordS ws it' inv'

theorem AtomEq.refl_of (ws : WordProgram) {a : CAtom} (ha : a.kept = true) : AtomEq ws a a := by
  cases a with
  | old it inv => exact .inr ⟨it, inv, it, inv, rfl, rfl, rfl⟩
  | corner c => exact .inl ⟨rfl, rfl⟩
  | _ => simp [CAtom.kept] at ha

theorem forall₂_atomEq_refl (ws : WordProgram) : ∀ A : List CAtom, (∀ a ∈ A, a.kept = true) →
    List.Forall₂ (AtomEq ws) A A
  | [], _ => .nil
  | a :: A, h => .cons (AtomEq.refl_of ws (h a List.mem_cons_self))
      (forall₂_atomEq_refl ws A fun b hb => h b (List.mem_cons_of_mem _ hb))

mutual
theorem RTree.oatoms_kept : ∀ t : RTree, ∀ a ∈ t.oatoms, a.kept = true
  | .equality cs => RForest.oatoms_kept cs
  | .crossing _ _ _ c => by
    intro a ha
    simp only [RTree.oatoms, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | ha | rfl
    · rfl
    · exact RTree.oatoms_kept c a ha
    · rfl
  | .readout _ _ _ _ => by intro a ha; simp [RTree.oatoms] at ha; subst ha; rfl
  | .corner _ => by intro a ha; simp [RTree.oatoms] at ha; subst ha; rfl

theorem RForest.oatoms_kept : ∀ cs : RForest, ∀ a ∈ cs.oatoms, a.kept = true
  | .nil => by simp [RForest.oatoms]
  | .cons t rest => by
    intro a ha
    simp only [RForest.oatoms, List.mem_append] at ha
    rcases ha with ha | ha
    · exact RTree.oatoms_kept t a ha
    · exact RForest.oatoms_kept rest a ha
end

theorem flatMap_oatoms_kept (L : List RTree) : ∀ a ∈ L.flatMap RTree.oatoms, a.kept = true := by
  intro a ha
  obtain ⟨t, -, ht⟩ := List.mem_flatMap.mp ha
  exact RTree.oatoms_kept t a ht

theorem AtomEq.trans {ws : WordProgram} {a b c : CAtom} (h₁ : AtomEq ws a b) (h₂ : AtomEq ws b c) : AtomEq ws a c := by
  rcases h₁ with ⟨ha, hb⟩ | ⟨it, inv, it', inv', rfl, rfl, e⟩
  · rcases h₂ with ⟨-, hc⟩ | ⟨_, _, _, _, rfl, -, -⟩
    · exact .inl ⟨ha, hc⟩
    · simp [CAtom.isCorner] at hb
  · rcases h₂ with ⟨hb, -⟩ | ⟨it₂, inv₂, it₃, inv₃, h, rfl, e'⟩
    · simp [CAtom.isCorner] at hb
    · cases h
      exact .inr ⟨it, inv, it₃, inv₃, rfl, rfl, e.trans e'⟩

theorem forall₂_atomEq_trans {ws : WordProgram} : ∀ {X Y Z : List CAtom}, List.Forall₂ (AtomEq ws) X Y →
    List.Forall₂ (AtomEq ws) Y Z → List.Forall₂ (AtomEq ws) X Z
  | _, _, _, .nil, .nil => .nil
  | _, _, _, .cons h₁ t₁, .cons h₂ t₂ => .cons (h₁.trans h₂) (forall₂_atomEq_trans t₁ t₂)

mutual
/-- **Re-rooting a tree at the corner leaf `k` rotates its contour**: with the contour cut at the first leaf `k` into
`A` and `B`, the re-rooted tree reads `B`, the tree `H` attached at the old root, then `A`, item by item with the
same letters. -/
theorem RTree.rerootIn_oatoms (ws : WordProgram) (b k : ℕ) : ∀ (t H : RTree), k ∈ t.cornerNames →
    ∃ A B, t.oatoms = A ++ .corner k :: B ∧ k ∉ cornersOf A ∧
      List.Forall₂ (AtomEq ws) (t.rerootIn b k H).oatoms (B ++ H.oatoms ++ A)
  | .equality cs, H, hk => by
    obtain ⟨A, B, h₁, h₂, h₃⟩ := RForest.rerootIn_oatoms ws b k cs H [] hk
    exact ⟨A, B, h₁, h₂, by simpa [RTree.rerootIn] using h₃⟩
  | .crossing key p inv c, H, hk => by
    obtain ⟨A, B, h₁, h₂, h₃⟩ := RTree.rerootIn_oatoms ws b k c (.crossing (b + key) p (!inv) H) hk
    refine ⟨.old ⟨key, some false, p⟩ inv :: A, B ++ [.old ⟨key, some true, p⟩ inv], ?_, ?_, ?_⟩
    · simp [RTree.oatoms, h₁]
    · simpa [cornersOf] using h₂
    · simp only [RTree.rerootIn]
      refine forall₂_atomEq_trans h₃ ?_
      have hk₁ : ∀ a ∈ A ++ .corner k :: B, a.kept = true := h₁ ▸ RTree.oatoms_kept c
      have hA : ∀ a ∈ A, a.kept = true := fun a ha => hk₁ a (List.mem_append_left _ ha)
      have hB : ∀ a ∈ B, a.kept = true := fun a ha => hk₁ a (List.mem_append_right _ (List.mem_cons_of_mem _ ha))
      simp only [RTree.oatoms, List.append_assoc, List.cons_append, List.singleton_append, List.nil_append]
      refine List.rel_append (forall₂_atomEq_refl ws B hB) (.cons ?_ (List.rel_append
        (forall₂_atomEq_refl ws _ (RTree.oatoms_kept H)) (.cons ?_ (forall₂_atomEq_refl ws A hA))))
      · refine .inr ⟨_, _, _, _, rfl, rfl, ?_⟩
        simp [itemWordS, crossWord_not, dualWord_dualWord]
      · refine .inr ⟨_, _, _, _, rfl, rfl, ?_⟩
        simp [itemWordS, crossWord_not]
  | .readout _ _ _ _, _, hk => by simp [RTree.cornerNames] at hk
  | .corner c, H, hk => by
    simp only [RTree.cornerNames, List.mem_singleton] at hk
    subst hk
    refine ⟨[], [], rfl, by simp [cornersOf], ?_⟩
    simpa [RTree.rerootIn] using forall₂_atomEq_refl ws _ (RTree.oatoms_kept H)

theorem RForest.rerootIn_oatoms (ws : WordProgram) (b k : ℕ) : ∀ (cs : RForest) (H : RTree) (pre : List RTree),
    k ∈ cs.cornerNames →
    ∃ A B, cs.oatoms = A ++ .corner k :: B ∧ k ∉ cornersOf A ∧
      List.Forall₂ (AtomEq ws) (cs.rerootIn b k H pre).oatoms (B ++ H.oatoms ++ pre.reverse.flatMap RTree.oatoms ++ A)
  | .nil, _, _, hk => by simp [RForest.cornerNames] at hk
  | .cons t rest, H, pre, hk => by
    by_cases ht : k ∈ t.cornerNames
    · obtain ⟨A, B, h₁, h₂, h₃⟩ := RTree.rerootIn_oatoms ws b k t
        (.equality (RForest.ofTrees (rest.trees ++ H :: pre.reverse))) ht
      refine ⟨A, B ++ rest.oatoms, by simp [RForest.oatoms, h₁], h₂, ?_⟩
      simp only [RForest.rerootIn, ht, ite_true]
      have e : (RTree.equality (RForest.ofTrees (rest.trees ++ H :: pre.reverse))).oatoms =
          rest.oatoms ++ H.oatoms ++ pre.reverse.flatMap RTree.oatoms := by
        simp [RTree.oatoms, RForest.oatoms_ofTrees, RForest.oatoms_trees]
      rw [e] at h₃
      simpa [List.append_assoc] using h₃
    · have hr : k ∈ rest.cornerNames := by
        simp only [RForest.cornerNames, List.mem_append] at hk; tauto
      obtain ⟨A, B, h₁, h₂, h₃⟩ := RForest.rerootIn_oatoms ws b k rest H (t :: pre) hr
      refine ⟨t.oatoms ++ A, B, by simp [RForest.oatoms, h₁], ?_, ?_⟩
      · rw [cornersOf_append, RTree.cornersOf_oatoms]; simp [ht, h₂]
      · simp only [RForest.rerootIn, ht, ite_false]
        simpa [List.append_assoc] using h₃
end

end SymPlGH.Paper.Section14Record
