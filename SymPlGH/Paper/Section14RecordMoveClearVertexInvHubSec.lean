module

public import SymPlGH.Paper.Section14RecordMoveClearVertexInvInsert
public import SymPlGH.Paper.Section14RecordMoveClearVertexInvSpot

/-!
# The sectors of the vertex before and after the clearing (proof of Theorem 14.10, `Clearing`; Lemma 14.11)

The contour of a tree is its atoms read as tokens (`RTree.toks_oatoms`), so its sectors are the sectors of its atoms
(`splitCorners_atomToks`). Atoms that read alike have sectors that read alike (`forall₂_atomEq_sectors`). Seen from
the black corner `x = L⁻²ᵐ ρ` of a vertex with the root `ρ`, the white corner `j` is the white corner `j + m` (modulo
the `n` sectors) seen from `ρ` (`sectorOf_shift`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-! ## Tokens and atoms -/

/-- The token of an atom of an old contour. -/
def atomTok : CAtom → CTok
  | .old it _ => .item it
  | .corner c => .corner c
  | _ => .gap none

mutual
theorem RTree.toks_oatoms : ∀ t : RTree, t.toks = t.oatoms.map atomTok
  | .equality cs => RForest.toks_oatoms cs
  | .crossing _ _ _ c => by simp [RTree.toks, RTree.oatoms, RTree.toks_oatoms c, atomTok]
  | .readout _ _ _ _ => rfl
  | .corner _ => rfl

theorem RForest.toks_oatoms : ∀ cs : RForest, cs.toks = cs.oatoms.map atomTok
  | .nil => rfl
  | .cons t rest => by simp [RForest.toks, RForest.oatoms, RTree.toks_oatoms t, RForest.toks_oatoms rest]
end

theorem splitCorners_atomToks : ∀ A : List CAtom, (∀ a ∈ A, a.kept = true) →
    splitCorners (A.map atomTok) = (splitAC A).map (List.map atomTok)
  | [], _ => rfl
  | .corner c :: A, h => by
    simp only [List.map_cons, atomTok, splitCorners, splitAC]
    rw [splitCorners_atomToks A fun a ha => h a (List.mem_cons_of_mem _ ha)]; rfl
  | .old it inv :: A, h => by
    simp only [List.map_cons, atomTok]
    rw [CTok.splitCorners_cons (fun c => by simp) _, splitAC_cons (a := .old it inv) rfl,
      splitCorners_atomToks A fun a ha => h a (List.mem_cons_of_mem _ ha)]
    obtain ⟨s, ss, hs⟩ := splitAC_eq_cons A
    simp [hs, atomTok]
  | .cupA _ :: _, h => absurd (h _ List.mem_cons_self) (by simp [CAtom.kept])
  | .cupB _ :: _, h => absurd (h _ List.mem_cons_self) (by simp [CAtom.kept])
  | .gapM _ :: _, h => absurd (h _ List.mem_cons_self) (by simp [CAtom.kept])

/-- The items of old atoms. -/
def oldItem : CAtom → Option RItem
  | .old it _ => some it
  | _ => none

theorem secItems_atomToks (S : List CAtom) : secItems (S.map atomTok) = S.filterMap oldItem := by
  induction S with
  | nil => rfl
  | cons a S ih =>
    cases a <;> simp_all [secItems, atomTok, oldItem, List.filterMap_cons]

/-! ## Atoms that read alike -/

theorem AtomEq.isCorner_eq {ws : WordProgram} {a b : CAtom} (h : AtomEq ws a b) : a.isCorner = b.isCorner := by
  rcases h with ⟨ha, hb⟩ | ⟨_, _, _, _, rfl, rfl, _⟩
  · rw [ha, hb]
  · rfl

theorem forall₂_atomEq_sectors {ws : WordProgram} : ∀ {X Y : List CAtom}, List.Forall₂ (AtomEq ws) X Y →
    List.Forall₂ (List.Forall₂ (AtomEq ws)) (splitAC X) (splitAC Y)
  | _, _, .nil => .cons .nil .nil
  | a :: X, b :: Y, .cons h t => by
    have ih := forall₂_atomEq_sectors t
    by_cases ha : a.isCorner = true
    · have hb : b.isCorner = true := h.isCorner_eq ▸ ha
      cases a <;> simp [CAtom.isCorner] at ha
      cases b <;> simp [CAtom.isCorner] at hb
      simp only [splitAC]
      exact .cons .nil ih
    · have ha' : a.isCorner = false := by simpa using ha
      have hb' : b.isCorner = false := h.isCorner_eq ▸ ha'
      rw [splitAC_cons ha', splitAC_cons hb']
      obtain ⟨s, ss, hs⟩ := splitAC_eq_cons X
      obtain ⟨s', ss', hs'⟩ := splitAC_eq_cons Y
      rw [hs, hs'] at ih ⊢
      obtain ⟨h₁, h₂⟩ := List.forall₂_cons.mp ih
      exact .cons (.cons h h₁) h₂

theorem splitAC_free : ∀ A : List CAtom, ∀ s ∈ splitAC A, ∀ a ∈ s, a.isCorner = false
  | [] => by simp [splitAC]
  | .corner c :: A => by
    simp only [splitAC]
    intro s hs a ha
    rcases List.mem_cons.mp hs with rfl | hs
    · simp at ha
    · exact splitAC_free A s hs a ha
  | a :: A => by
    intro s hs b hb
    by_cases ha : a.isCorner = true
    · cases a <;> simp [CAtom.isCorner] at ha
      simp only [splitAC] at hs
      rcases List.mem_cons.mp hs with rfl | hs
      · simp at hb
      · exact splitAC_free A s hs b hb
    · have ha' : a.isCorner = false := by simpa using ha
      rw [splitAC_cons ha'] at hs
      obtain ⟨s₀, ss, h₀⟩ := splitAC_eq_cons A
      rw [h₀] at hs
      have hA := splitAC_free A
      rw [h₀] at hA
      rcases List.mem_cons.mp hs with rfl | hs
      · rcases List.mem_cons.mp hb with rfl | hb
        · exact ha'
        · exact hA s₀ List.mem_cons_self b hb
      · exact hA s (List.mem_cons_of_mem _ hs) b hb

/-! ## The white corners seen from two black corners -/

theorem cvFind?_range_unique {p : ℕ → Bool} {n j : ℕ} (hj : j < n) (hp : p j = true)
    (hu : ∀ k < n, p k = true → k = j) : (List.range n).find? p = some j := by
  rw [List.find?_eq_some_iff_getElem]
  refine ⟨hp, j, by simpa using hj, by simp, fun k hk => ?_⟩
  have hk' : k < n := by
    have := List.length_range (n := n); omega
  simp only [List.getElem_range]
  cases h : p k
  · rfl
  · have := hu k hk' h; omega

theorem sectorOf_some {c : DartCode} {x n i j : ℕ} (h : c.sectorOf x n i = some j) :
    j < n ∧ c.Linv^[2 * j + 1] x = i := by
  unfold DartCode.sectorOf at h
  have h₁ := List.find?_some h
  have h₂ := List.mem_of_find?_eq_some h
  simp only [beq_iff_eq] at h₁
  exact ⟨List.mem_range.mp h₂, h₁⟩

theorem iterate_period {f : ℕ → ℕ} {ρ N : ℕ} (h : ∀ k, f^[k + N] ρ = f^[k] ρ) : ∀ q k, f^[k + q * N] ρ = f^[k] ρ
  | 0, k => by simp
  | q + 1, k => by
    rw [show k + (q + 1) * N = (k + q * N) + N by ring, h, iterate_period h q k]

/-- **The white corner `j` seen from `x = L⁻²ᵐ ρ` is the white corner `j + m` seen from `ρ`**, for the `n` sectors of
a vertex round which `L⁻¹` runs through `2n` distinct darts. -/
theorem sectorOf_shift {c : DartCode} {ρ n m x i j : ℕ}
    (horb : ∀ k, c.Linv^[k + 2 * n] ρ = c.Linv^[k] ρ)
    (hinj : ∀ k₁ < 2 * n, ∀ k₂ < 2 * n, c.Linv^[k₁] ρ = c.Linv^[k₂] ρ → k₁ = k₂)
    (hx : x = c.Linv^[2 * m] ρ) (h : c.sectorOf x n i = some j) :
    c.sectorOf ρ n i = some ((j + m) % n) := by
  obtain ⟨hj, hi⟩ := sectorOf_some h
  have hn : 0 < n := by omega
  have e : c.Linv^[2 * ((j + m) % n) + 1] ρ = i := by
    rw [← hi, hx, ← Function.iterate_add_apply]
    have := iterate_period horb ((j + m) / n) (2 * ((j + m) % n) + 1)
    rw [← this]
    congr 1
    have := Nat.div_add_mod (j + m) n
    nlinarith [this]
  unfold DartCode.sectorOf
  refine cvFind?_range_unique (Nat.mod_lt _ hn) (by simp [e]) fun k hk hpk => ?_
  simp only [beq_iff_eq] at hpk
  have := hinj (2 * k + 1) (by omega) (2 * ((j + m) % n) + 1) (by have := Nat.mod_lt (j + m) hn; omega)
    (hpk.trans e.symm)
  omega

/-! ## The sectors rotate under the re-rooting at `x` -/

theorem filter_isCorner_length (A : List CAtom) : (A.filter CAtom.isCorner).length = (cornersOf A).length := by
  induction A with
  | nil => rfl
  | cons a A ih => cases a <;> simp_all [cornersOf, List.filter_cons, CAtom.isCorner]

theorem index_first {L A' B' : List ℕ} {k : ℕ} (hL : L.Nodup) (h : L = A' ++ k :: B') {i : ℕ} (hi : i < L.length)
    (hk : L[i] = k) : A'.length = i := by
  have h₁ : A'.length < L.length := by rw [h]; simp
  have h₂ : L[A'.length] = k := by simp [h]
  exact (List.Nodup.getElem_inj_iff hL).mp (h₂.trans hk.symm)

/-- **The sectors of the tree of the vertex re-rooted at `x = L⁻²ᵐ ρ` are its sectors rotated by `m`**, item by item
with the same letters. -/
theorem hub_sectors_rotate {r : Record} {x : ℕ} (hs : ClearSpot r x) (ws : WordProgram) (b : ℕ) {m : ℕ}
    (hm : m < (r.hubSecs x).length) (hx : x = r.graph.Linv^[2 * m] (r.hubRoot x)) :
    List.Forall₂ (List.Forall₂ (AtomEq ws))
      (splitAC (rerootAt r.graph b x (r.hubRoot x) (r.hubTree x)).oatoms)
      ((splitAC (r.hubTree x).oatoms).rotate m) := by
  set t := r.hubTree x
  set ρ := r.hubRoot x
  set n := (r.hubSecs x).length
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · have hxρ : x = ρ := by simpa using hx
    have e : rerootAt r.graph b x ρ t = t := by unfold rerootAt; rw [if_neg (by simp [hxρ])]
    rw [e, List.rotate_zero]
    refine List.forall₂_same.mpr fun s hs' => ?_
    refine forall₂_atomEq_refl ws s fun a ha => ?_
    have := splitAC_cleanA t.oatoms
    have hk : cleanA t.oatoms = t.oatoms := List.filter_eq_self.mpr (RTree.oatoms_kept t)
    rw [hk] at this
    rw [this] at hs'
    obtain ⟨s₀, -, rfl⟩ := List.mem_map.mp hs'
    exact (List.mem_filter.mp ha).2
  · have hne : ρ ≠ x := by
      intro e
      have := hs.orbit_inj 0 (by omega) (2 * m) (by omega) (by rw [Function.iterate_zero_apply]; exact e.trans hx)
      omega
    have hL := hs.corners
    have hidx : m - 1 < (List.range (n - 1)).length := by simp; omega
    have hkx : r.graph.cname x = t.cornerNames[m - 1]'(by rw [hL]; simpa using hidx) := by
      rw [List.getElem_of_eq hL]
      simp only [List.getElem_map, List.getElem_range]
      conv_lhs => rw [hx]
      congr 2; omega
    have hkmem : r.graph.cname x ∈ t.cornerNames := by rw [hkx]; exact List.getElem_mem _
    have e : rerootAt r.graph b x ρ t = t.rerootIn b (r.graph.cname x) (.corner (r.graph.cname ρ)) := by
      unfold rerootAt; rw [if_pos ⟨hne, hkmem⟩]
    rw [e]
    obtain ⟨A₀, B₀, h₁, h₂, h₃⟩ := RTree.rerootIn_oatoms ws b (r.graph.cname x) t (.corner (r.graph.cname ρ)) hkmem
    have hcn : t.cornerNames = cornersOf A₀ ++ r.graph.cname x :: cornersOf B₀ := by
      rw [← RTree.cornersOf_oatoms, h₁, cornersOf_append]; rfl
    have hlenA : (cornersOf A₀).length = m - 1 :=
      index_first hs.cornersNodup hcn _ hkx.symm
    have hsA : (splitAC A₀).length = m := by
      rw [splitAC_length, filter_isCorner_length, hlenA]; omega
    have e₁ : splitAC t.oatoms = splitAC A₀ ++ splitAC B₀ := by rw [h₁, splitAC_append_corner]
    have e₂ : splitAC (B₀ ++ (RTree.corner (r.graph.cname ρ)).oatoms ++ A₀) = splitAC B₀ ++ splitAC A₀ := by
      simp only [RTree.oatoms, List.append_assoc, List.singleton_append]
      exact splitAC_append_corner _ _ _
    have := forall₂_atomEq_sectors h₃
    rw [e₂] at this
    rw [e₁, ← hsA, List.rotate_append_length_eq]
    exact this

end SymPlGH.Paper.Section14Record
