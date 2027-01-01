module

public import SymPlGH.Paper.Section14RecordPlusRunsEntranceLegCount

/-!
# The letters of a program of leaves and duals, traced to their leaves with their orientation

In a program of leaves and duals every letter of the string of a node is the letter of a leaf below it, read as the
leaf reads it or as its dual: as its dual exactly when an odd number of duals lies between the node and the leaf
(`parN`, `traceLeaf_sign`). The same holds for the letters of the string of a list of nodes (`parList`,
`traceList_sign`), and a list of nodes carries each leaf letter with one orientation at most as often as it reads the
leaf with that orientation (`count_blockSLabels`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

variable {P : PlusData} {Cat : PlusCatalogue P}

/-- **The orientation of a node towards its leaf**: `true` when an odd number of duals lies between them. -/
def parN (ws : WordProgram) (n : ℕ) : Bool :=
  match ws.getD n .empty with
  | .dual a => if a < n then !parN ws a else false
  | _ => false
termination_by n
decreasing_by omega

theorem parN_dual {ws : WordProgram} {n a : ℕ} (h : ws.getD n .empty = .dual a) (ha : a < n) :
    parN ws n = !parN ws a := by
  rw [parN, h]; simp [ha]

theorem parN_letter {ws : WordProgram} {n : ℕ} {c : ℕ} {o : Bool} (h : ws.getD n .empty = .letter c o) :
    parN ws n = false := by
  rw [parN, h]

/-- The leaf of a node with its orientation. -/
def sgnN (ws : WordProgram) (n : ℕ) : ℕ × Bool := (rootN ws n, parN ws n)

/-- A letter, read as its dual when `b`. -/
def flipL (b : Bool) (a : Letter) : Letter := (a.1, a.2 ^^ b)

theorem flipL_flipL (b c : Bool) (a : Letter) : flipL b (flipL c a) = flipL (b ^^ c) a := by
  simp only [flipL, Bool.xor_assoc]
  rw [Bool.xor_comm c b]

theorem getElem?_dualWord (w : Word) {k : ℕ} (hk : k < w.length) :
    (WordNode.dualWord w)[k]? = (w[w.length - 1 - k]?).map (flipL true) := by
  unfold WordNode.dualWord
  rw [List.getElem?_map, List.getElem?_reverse hk]
  cases w[w.length - 1 - k]? <;> rfl

variable (Cat) in
/-- **The orientation of the letter `j` of the string of a list of nodes** towards its leaf. -/
def parList (ws : WordProgram) : List ℕ → ℕ → Bool
  | [], _ => false
  | n :: rest, k => if k < Cat.flatLen ws n then parN ws n else parList ws rest (k - Cat.flatLen ws n)

section Program

variable {ws : WordProgram} (hP : ProgramOfLeaves ws)
include hP

/-- **A letter of the string of a node is the letter of its leaf**, read with the orientation of the node. -/
theorem traceLeaf_sign : ∀ n, n < ws.length → ∀ k < Cat.flatLen ws n, ∃ p,
    Cat.traceLeaf ws (n + 1) n k = some (rootN ws n, p) ∧
      (Cat.flatW (ws.word n))[k]? = ((Cat.flatW (ws.word (rootN ws n)))[p]?).map (flipL (parN ws n)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn k hk
    rcases hP n hn with ⟨c, o, hc⟩ | ⟨a, ha, hd⟩
    · have hg : ws.getD n .empty = .letter c o := by rw [List.getD_eq_getElem _ _ hn, hc]
      refine ⟨k, ?_, ?_⟩
      · rw [PlusCatalogue.traceLeaf, hg, rootN_letter hg]
      · rw [rootN_letter hg, parN_letter hg]
        cases (Cat.flatW (ws.word n))[k]? with
        | none => rfl
        | some b => simp [flipL]
    · have hg : ws.getD n .empty = .dual a := by rw [List.getD_eq_getElem _ _ hn, hd]
      have hw : ws.word n = WordNode.dualWord (ws.word a) := efWord_dual ws n hn a ha hd
      have hla : Cat.flatLen ws n = Cat.flatLen ws a := by
        simp only [PlusCatalogue.flatLen]; rw [hw, length_flatW_dualWord]
      obtain ⟨p, hp, hlet⟩ := ih a ha (by omega) (Cat.flatLen ws a - 1 - k) (by omega)
      refine ⟨p, ?_, ?_⟩
      · rw [PlusCatalogue.traceLeaf, hg]
        simp only [if_pos ha]
        rw [traceLeaf_fuel Cat ws a n (by omega), hp, rootN_dual hg ha]
      · rw [rootN_dual hg ha, parN_dual hg ha, hw]
        have hfw : Cat.flatW (WordNode.dualWord (ws.word a)) = WordNode.dualWord (Cat.flatW (ws.word a)) := by
          unfold PlusCatalogue.flatW; exact Cat.flatMap_wl_dualWord _
        have hka : k < (Cat.flatW (ws.word a)).length := by
          have : Cat.flatLen ws a = (Cat.flatW (ws.word a)).length := rfl
          omega
        rw [hfw, getElem?_dualWord _ hka]
        have e : (Cat.flatW (ws.word a)).length - 1 - k = Cat.flatLen ws a - 1 - k := rfl
        rw [e, hlet, Option.map_map]
        congr 1
        funext b
        simp only [Function.comp_def, flipL_flipL, Bool.true_xor]

/-- **A letter of the string of a list of nodes is the letter of its leaf**, read with its orientation. -/
theorem traceList_sign : ∀ (g : List ℕ) (j : ℕ) {L : ℕ × ℕ}, Cat.traceList ws g j = some L →
    (Cat.flatW (legWord ws g))[j]? = ((Cat.flatW (ws.word L.1))[L.2]?).map (flipL (parList Cat ws g j))
  | [], _, _, h => by simp [PlusCatalogue.traceList] at h
  | n :: g, j, L, h => by
    have e : Cat.flatW (legWord ws (n :: g)) = Cat.flatW (ws.word n) ++ Cat.flatW (legWord ws g) := by
      simp [legWord, PlusCatalogue.flatW]
    rw [e]
    simp only [PlusCatalogue.traceList] at h
    simp only [parList]
    split_ifs at h ⊢ with hj
    · have hn : n < ws.length := by
        by_contra hc
        have : ws.word n = [] := by
          by_contra h'; exact hc (lt_of_word_ne h')
        simp [PlusCatalogue.flatLen, this, PlusCatalogue.flatW] at hj
      obtain ⟨p, hp, hlet⟩ := traceLeaf_sign hP n hn j hj
      rw [hp] at h
      cases h
      rw [List.getElem?_append_left (by exact hj), hlet]
    · rw [List.getElem?_append_right (by
        have : Cat.flatLen ws n = (Cat.flatW (ws.word n)).length := rfl
        omega)]
      exact traceList_sign g _ h

/-- **The leaf letters with their orientations carried by the legs of a box** on the nodes `g`. -/
theorem count_blockSLabels (L : ℕ × ℕ) (b : Bool) : ∀ g : List ℕ,
    ((List.range (Cat.flatW (legWord ws g)).length).map
      (fun j => (Cat.traceList ws g j, parList Cat ws g j))).count (some L, b) ≤
      (g.map (sgnN ws)).count (L.1, b)
  | [] => by simp [legWord, PlusCatalogue.flatW]
  | n :: g => by
    have e : (Cat.flatW (legWord ws (n :: g))).length = Cat.flatLen ws n + (Cat.flatW (legWord ws g)).length := by
      simp [legWord, PlusCatalogue.flatW, PlusCatalogue.flatLen]
    have hsplit : (List.range (Cat.flatW (legWord ws (n :: g))).length).map
        (fun j => (Cat.traceList ws (n :: g) j, parList Cat ws (n :: g) j)) =
        (List.range (Cat.flatLen ws n)).map (fun k => (Cat.traceLeaf ws (n + 1) n k, parN ws n)) ++
          (List.range (Cat.flatW (legWord ws g)).length).map
            (fun j => (Cat.traceList ws g j, parList Cat ws g j)) := by
      rw [e, List.range_add, List.map_append, List.map_map]
      congr 1
      · apply List.map_congr_left
        intro k hk
        simp [PlusCatalogue.traceList, parList, List.mem_range.mp hk]
      · apply List.map_congr_left
        intro k _
        simp [PlusCatalogue.traceList, parList]
    rw [hsplit, List.count_append, List.map_cons, List.count_cons]
    have h2 := count_blockSLabels L b g
    have h1 : ((List.range (Cat.flatLen ws n)).map (fun k => (Cat.traceLeaf ws (n + 1) n k, parN ws n))).count
        (some L, b) ≤ if sgnN ws n = (L.1, b) then 1 else 0 := by
      by_cases hn : n < ws.length
      · obtain ⟨σ, hσ, hinj⟩ := traceLeaf_root (Cat := Cat) hP n hn
        have e2 : (List.range (Cat.flatLen ws n)).map (fun k => (Cat.traceLeaf ws (n + 1) n k, parN ws n)) =
            (List.range (Cat.flatLen ws n)).map fun k => (some (rootN ws n, σ k), parN ws n) :=
          List.map_congr_left fun k hk => by rw [hσ k (List.mem_range.mp hk)]
        rw [e2]
        split_ifs with hb
        · apply List.nodup_iff_count_le_one.mp
          refine List.Nodup.map_on (fun k hk k' hk' h => ?_) List.nodup_range
          simp only [Prod.mk.injEq, Option.some.injEq, true_and, and_true] at h
          exact hinj k (List.mem_range.mp hk) k' (List.mem_range.mp hk') h
        · rw [Nat.le_zero, List.count_eq_zero]
          intro hm
          obtain ⟨k, -, hk⟩ := List.mem_map.mp hm
          simp only [Prod.mk.injEq, Option.some.injEq] at hk
          exact hb (by simp only [sgnN, Prod.mk.injEq]; exact ⟨by rw [← hk.1], hk.2⟩)
      · have hw : ws.word n = [] := by
          by_contra h; exact hn (lt_of_word_ne h)
        have h0 : Cat.flatLen ws n = 0 := by simp [PlusCatalogue.flatLen, hw, PlusCatalogue.flatW]
        rw [h0]; simp
    have e3 : (if (sgnN ws n == (L.1, b)) = true then 1 else 0) = (if sgnN ws n = (L.1, b) then 1 else 0) := by simp
    rw [e3]
    split_ifs at h1 ⊢ <;> omega

end Program

end SymPlGH.Paper.Section14Record
