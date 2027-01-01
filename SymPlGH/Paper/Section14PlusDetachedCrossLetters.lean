module

public import SymPlGH.Paper.Section14PlusDetachedCrossEntries
public import SymPlGH.Paper.Section14PlusDetachedEqDup

/-!
# The letters at a crossing of the branch of a detached tree (Lemma 14.47)

Every letter of a leaf of the crossing of the branch by the string of a port either lies on a strand of the crossing
(`crossing_letter_cases`), whose image is read off the block lengths of the wraps (`blockLens_sum`,
`crossBlockImg_some`, `detCrossImg_of_strand`), or carries the colour letter.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram ws

variable {s : Bool} {q : ℕ × Bool} {cj : CExpr P.R.signature}

local notation "𝐘d" => ((q.1, !q.2) : ℕ × Bool)
local notation "𝐂₁" => CExpr.tensor (S := P.R.signature) (.identity (Cat.colourPort ws s false)) (.cup q)
local notation "𝐂₂" => CExpr.tensor (S := P.R.signature) (Cat.crossRight ws s false [q]) (.identity 𝐘d)
local notation "𝐂₃" => CExpr.tensor (S := P.R.signature) (.identity q) (.tensor cj (.identity 𝐘d))
local notation "𝐧" => (portWordAt 𝐖 q).length

theorem crossing_letter_cases (hq : q.1 < Cat.n1 ws) (hcol : Cat.colourLetter s false ∈ Cat.letters) {o : ℕ}
    {x : ℕ × ℕ} {e : ℕ × CExpr P.R.signature} (he : e ∈ leavesFrom (.comp 𝐂₁ (.comp 𝐂₂ 𝐂₃)) o) (he1 : e.1 = x.1)
    (hxe : x ∈ (runSrc 𝐖 e.2 e.1).map Prod.fst ∨ x ∈ (runTgt 𝐖 e.2 e.1).map Prod.fst)
    (hr : x.1 < o + 16 ∨ x.1 = o + 16 + leafCount cj) :
    (∃ a u, detCrossStrand 𝐧 o (leafCount cj) x = some (a, u) ∧ u < 𝐧) ∨
      ((leafLetterF Cat ws e.2 x.2).map (colF Cat)) = some true := by
  have hc1 := colourPort_length (ws := ws) hcol
  have hYd : (portWordAt 𝐖 𝐘d).length = 𝐧 := dualPort_length
  simp [leavesFrom, PlusCatalogue.crossRight, PlusCatalogue.crossRight1, PlusCatalogue.crossPinv,
    PlusCatalogue.idPorts, PlusCatalogue.crossProgram, leafCount] at he
  obtain ⟨x1, x2⟩ := x
  simp only at he1 hr
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hcj | rfl
  all_goals (try (have := leavesFrom_bound cj _ e hcj; omega))
  all_goals (simp only at he1; subst he1)
  all_goals (simp [runSrc, runTgt, lettersAt, hc1, hYd] at hxe)
  all_goals first
    | (left; simp [detCrossStrand, crossRightStrand, hxe]; done)
    | (left; simp [detCrossStrand, crossRightStrand, hxe]; omega)
    | (right; subst hxe; simp [leafLetterF, PlusCatalogue.colourPort, portWordAt, Cat.word_leafAddr ws _ hcol,
        colF_colourLetter]; done)
    | (simp [portWordAt_emptyAddr] at hxe)
    | skip
  · have hS := catAddr_port_length (ws := ws) (Y := q) hq s false true
    have hT := catAddr_port_length (ws := ws) (Y := q) hq s false false
    rw [hS, hT] at hxe
    have hw1 := Cat.word_catAddr ws q.1 hq (!q.2) s false true
    have hw0 := Cat.word_catAddr ws q.1 hq (!q.2) s false false
    simp only [if_true, if_false, Bool.false_eq_true] at hw1 hw0
    have hpn : ((Cat.plusProgram ws).word (Cat.portNode ws q.1 (!q.2))).length = 𝐧 := by
      have e1 : portWordAt 𝐖 (Cat.catAddr ws q.1 (!q.2) s false true, false) =
          (Cat.plusProgram ws).word (Cat.catAddr ws q.1 (!q.2) s false true) := by simp [portWordAt]
      rw [e1, hw1, List.length_append, List.length_singleton] at hS
      omega
    have hx : x2 < 2 * 𝐧 + 2 := by omega
    by_cases h1 : x2 < 𝐧
    · left; refine ⟨false, 𝐧 - 1 - x2, ?_, by omega⟩
      simp only [detCrossStrand, crossRightStrand]
      split_ifs <;> first | rfl | omega | (exfalso; omega)
    · by_cases h2 : x2 = 𝐧
      · right; subst h2
        simp [leafLetterF, portWordAt, hw1, hpn, colF_colourLetter]
      · by_cases h3 : x2 = 𝐧 + 1
        · right; subst h3
          simp [leafLetterF, portWordAt, hw1, hw0, hpn, colF_colourLetter]
        · left; refine ⟨false, 2 * 𝐧 + 1 - x2, ?_, by omega⟩
          simp only [detCrossStrand, crossRightStrand]
          split_ifs <;> first | rfl | omega | (exfalso; omega) | (simp; omega)
  · left; refine ⟨false, x2, ?_, hxe⟩
    simp only [detCrossStrand, crossRightStrand]
    split_ifs <;> first | rfl | omega | (exfalso; omega)
  · left; refine ⟨false, x2, ?_, hxe⟩
    simp only [detCrossStrand, crossRightStrand]
    split_ifs <;> first | rfl | omega | (exfalso; omega)
  · left; refine ⟨false, 𝐧 - 1 - x2, ?_, by omega⟩
    simp only [detCrossStrand, crossRightStrand]
    split_ifs <;> first | rfl | omega | (exfalso; omega)

theorem leafLet_sub_pos {c tm : CExpr P.R.signature} {o i vb : ℕ} (hp : PosAt c tm o i vb) {x : ℕ × ℕ}
    (h : LeafLet 𝐖 c 0 x) (hx1 : o ≤ x.1) (hx2 : x.1 < o + leafCount tm) :
    ∃ e ∈ leavesFrom tm o, e.1 = x.1 ∧ e ∈ leavesFrom c 0 ∧
      (x ∈ (runSrc 𝐖 e.2 e.1).map Prod.fst ∨ x ∈ (runTgt 𝐖 e.2 e.1).map Prod.fst) := by
  obtain ⟨e, he, he1, hl⟩ := h
  have hm : x.1 ∈ (leavesFrom tm o).map Prod.fst := by
    rw [leavesFrom_map_fst]; simp; omega
  obtain ⟨e', he', he'1⟩ := List.mem_map.mp hm
  have hc := leavesFrom_posAt hp e' he'
  have heq : e' = e := List.inj_on_of_nodup_map (leavesFrom_nodup c 0) hc he (he'1.trans he1.symm)
  subst heq
  exact ⟨e', he', he1, hc, hl⟩

theorem blockLens_sum : ∀ rs : List (ℕ × Bool), (blockLens Cat ws rs).sum = (blocksW Cat ws rs).length
  | [] => by simp [blockLens, blocksW, PlusCatalogue.pws]
  | r :: rs => by rw [blockLens_cons, blocksW_cons, List.sum_cons, blockLens_sum rs, List.length_append]

theorem crossBlockImg_some (s : Bool) (rs : List (ℕ × Bool)) (pre : List Step) (after : Bool) {u : ℕ}
    (hu : u < (blocksW Cat ws rs).length) :
    (lensSplit (blockLens Cat ws rs) u).1 < rs.length ∧
    crossBlockImg Cat ws s rs pre after u =
      some (pre ++ p36WrapSteps (lensSplit (blockLens Cat ws rs) u).1 ++ [Step.compL, Step.tens_r],
        (if after then wrapLeftOff Cat ws s (rs.getD (lensSplit (blockLens Cat ws rs) u).1 (0, false)) +
          (lensSplit (blockLens Cat ws rs) u).2 else 2 * (lensSplit (blockLens Cat ws rs) u).2), 0) := by
  have h := (lensSplit_active (ls := blockLens Cat ws rs) (k := u) (by rw [blockLens_sum]; exact hu)).1
  have hl : (blockLens Cat ws rs).length = rs.length := by simp [blockLens]
  rw [hl] at h
  exact ⟨h, by unfold crossBlockImg; rw [if_pos h]⟩

theorem detCrossImg_of_strand {Y : ℕ × Bool} {rs : List (ℕ × Bool)} {pre : List Step} {o nc : ℕ}
    {inner : ℕ × ℕ → Option DImg} {x : ℕ × ℕ} {a : Bool} {u : ℕ}
    (h : detCrossStrand (portWordAt 𝐖 Y).length o nc x = some (a, u)) :
    detCrossImg Cat ws s Y rs pre o nc inner x = crossBlockImg Cat ws s rs pre a u := by
  unfold detCrossStrand at h
  unfold detCrossImg
  dsimp only
  split_ifs at h ⊢ <;> first | omega | (cases h; rfl) | (obtain ⟨v, hv, hav⟩ := Option.map_eq_some_iff.mp h; cases hav; rw [hv]; rfl) | (simp at h)

end SymPlGH.Paper.Section14Record
