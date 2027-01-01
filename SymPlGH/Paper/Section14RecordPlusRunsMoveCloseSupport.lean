module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveCupChain
public import SymPlGH.Paper.Section14RecordPlusRunsMoveNormMergeOcc
public import SymPlGH.Paper.Section14RecordMoveM2Word
public import SymPlGH.Paper.Section14RecordPlusRunsFormComp

/-!
# Where the nodes of the string of the pieces occur (proof of Lemma 14.8)

Two expressions with the same chain of placed cups (`chainE`): a node that occurs after the cups on one of them but
not in that expression itself occurs in one of the cup steps, so it occurs after the same cups on the other
(`occurs_chainE_of`). The string of the pieces is written as the first piece followed by one concatenation per
further piece (`writePieces`): every occurrence of an old node in the string of the pieces lies in one of the nodes
of the pieces (`occurs_writePieces`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P}

/-! ## Two chains of placed cups -/

section Chains

variable (W ws : WordProgram) (Q : ℕ)

theorem occAt_comp_leftS {n : ℕ} {S : CouponSignature n} {f : CExpr S} (g : CExpr S) {B : OccBlock}
    (h : OccAt W f Q B) : OccAt W (.comp f g) Q B := by
  obtain ⟨e, he, h1, h2⟩ := h
  have := (leavesFrom_bound f 0 e he).2
  exact (occAt_comp0 W f g Q B).mpr (Or.inl ⟨by omega, e, he, h1, h2⟩)

/-- **A node occurring after a chain of placed cups but not before** occurs after the same cups on any expression. -/
theorem occurs_chainE_of (x z : CExpr P.R.signature) (hz : ¬ ∃ B, OccAt W z Q B) :
    ∀ ss : List PlusCatalogue.CupData, (∃ B, OccAt W (Cat.chainE ws z ss) Q B) → ∃ B, OccAt W (Cat.chainE ws x ss) Q B := by
  intro ss
  induction ss using List.reverseRecOn with
  | nil => intro h; exact absurd h hz
  | append_singleton ss s ih =>
    rintro ⟨B, hB⟩
    rw [PlusCatalogue.chainE_snoc] at hB ⊢
    rcases (occAt_comp0 W _ _ Q B).mp hB with ⟨-, h⟩ | ⟨-, h⟩
    · obtain ⟨B', hB'⟩ := ih ⟨B, h⟩
      exact ⟨B', occAt_comp_leftS W Q _ hB'⟩
    · refine ⟨{ B with leaf := B.leaf - leafCount (Cat.chainE ws z ss) + leafCount (Cat.chainE ws x ss) }, ?_⟩
      refine (occAt_comp0 W _ _ Q _).mpr (Or.inr ⟨by simp, ?_⟩)
      simpa using h

end Chains

/-! ## The string of the pieces -/

section Pieces

theorem foldl_writePiece_prefix : ∀ (ps : List (ℕ × Bool)) (s : WordProgram × ℕ),
    ∃ more, (ps.foldl writePiece s).1 = s.1 ++ more
  | [], s => ⟨[], by simp⟩
  | x :: ps, s => by
    obtain ⟨m, hm⟩ := foldl_writePiece_prefix ps (writePiece s x)
    refine ⟨?_, ?_⟩
    · exact (if x.2 then [.dual x.1, .cat s.2 s.1.length] else [.cat s.2 x.1]) ++ m
    · rw [List.foldl_cons, hm]
      unfold writePiece
      split <;> simp

variable (hF : Cat.FlatCat) {W : WordProgram} (hB : Backward W) {b q : ℕ} (hqb : q < b) (hbW : b ≤ W.length)
include hF hB hqb hbW

/-- **The occurrences of an old node in the string so far lie in the nodes of the pieces written so far**, kept
by the further concatenations. -/
theorem occurs_foldl_writePiece : ∀ (ps : List (ℕ × Bool)) (s : WordProgram × ℕ) (U : List ℕ),
    (∃ m, W = (ps.foldl writePiece s).1 ++ m) → b ≤ s.1.length → s.2 < s.1.length →
    (∀ kd, kd ∈ portOccs (Cat.plusProgram W) (Cat.flatAddr W q) (Cat.flatAddr W s.2, false) →
      ∃ u ∈ U, ∃ kd', kd' ∈ portOccs (Cat.plusProgram W) (Cat.flatAddr W q) (Cat.flatAddr W u, false)) →
    ∀ kd, kd ∈ portOccs (Cat.plusProgram W) (Cat.flatAddr W q) (Cat.flatAddr W (ps.foldl writePiece s).2, false) →
      ∃ u ∈ U ++ pieceNodesFrom s.1.length ps, ∃ kd',
        kd' ∈ portOccs (Cat.plusProgram W) (Cat.flatAddr W q) (Cat.flatAddr W u, false)
  | [], s, U, _, _, _, hU, kd, hkd => by
    obtain ⟨u, hu, h⟩ := hU kd hkd
    exact ⟨u, by simpa [pieceNodesFrom] using hu, h⟩
  | x :: ps, s, U, hW, hb, hs, hU, kd, hkd => by
    rw [List.foldl_cons] at hW hkd
    obtain ⟨more, hmore⟩ := foldl_writePiece_prefix ps (writePiece s x)
    have hW' : ∃ m, W = (writePiece s x).1 ++ m := by
      obtain ⟨m, hm⟩ := hW; exact ⟨more ++ m, by rw [hm, hmore, List.append_assoc]⟩
    obtain ⟨m', hm'⟩ := hW'
    -- the new concatenation and the node it appends
    set u := if x.2 then s.1.length else x.1 with hu
    set i := if x.2 then s.1.length + 1 else s.1.length with hi
    have hcat : W.getD i .empty = .cat s.2 u := by
      rw [hm']
      unfold writePiece
      by_cases hx : x.2
      · simp only [hx, if_true, i, u]
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp)]
        simp
      · simp only [hx, Bool.false_eq_true, if_false, i, u]
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp)]
        simp
    have hlen : (writePiece s x).1.length = (if x.2 then s.1.length + 2 else s.1.length + 1) := by
      unfold writePiece; split <;> simp
    have hiW : i < W.length := by
      rw [hm', List.length_append, hlen]; simp only [i]; split <;> omega
    have hj : (writePiece s x).2 = i := by unfold writePiece; simp only [i]; split <;> rfl
    have hU' : ∀ kd, kd ∈ portOccs (Cat.plusProgram W) (Cat.flatAddr W q) (Cat.flatAddr W (writePiece s x).2, false) →
        ∃ u' ∈ U ++ [u], ∃ kd', kd' ∈ portOccs (Cat.plusProgram W) (Cat.flatAddr W q) (Cat.flatAddr W u', false) := by
      intro kd hkd
      rw [hj] at hkd
      rcases (occ_cat_false hF hB hiW (by omega) (by simp only [i]; split <;> omega) hcat kd).mp hkd with h | ⟨-, h⟩
      · obtain ⟨u', hu', h'⟩ := hU kd h
        exact ⟨u', List.mem_append_left _ hu', h'⟩
      · exact ⟨u, by simp, _, h⟩
    obtain ⟨u', hu', h'⟩ := occurs_foldl_writePiece ps (writePiece s x) (U ++ [u]) hW
      (by rw [hlen]; split <;> omega) (by rw [hj, hlen]; simp only [i]; split <;> omega) hU' kd hkd
    refine ⟨u', ?_, h'⟩
    have e : U ++ [u] ++ pieceNodesFrom (writePiece s x).1.length ps = U ++ pieceNodesFrom s.1.length (x :: ps) := by
      have e2 : pieceNodesFrom s.1.length (x :: ps) =
          u :: pieceNodesFrom (if x.2 then s.1.length + 2 else s.1.length + 1) ps := by
        by_cases hx : x.2 <;> simp [pieceNodesFrom, hx, u]
      rw [hlen, e2]; simp
    rw [← e]; exact hu'

/-- **Every occurrence of an old node in the string of the pieces lies in a node of the pieces.** -/
theorem occurs_writePieces (ws : WordProgram) (hb : b = ws.length) (ps : List (ℕ × Bool)) (hps : ps ≠ [])
    (hlt : ∀ x ∈ ps, x.1 < ws.length) (hW : ∃ m, W = (writePieces ws ps).1 ++ m) {kd : ℕ × Bool}
    (hkd : kd ∈ portOccs (Cat.plusProgram W) (Cat.flatAddr W q) (Cat.flatAddr W (writePieces ws ps).2, false)) :
    ∃ u ∈ pieceNodes ws ps, ∃ kd',
      kd' ∈ portOccs (Cat.plusProgram W) (Cat.flatAddr W q) (Cat.flatAddr W u, false) := by
  obtain ⟨x, ps, rfl⟩ := List.exists_cons_of_ne_nil hps
  unfold writePieces at hW hkd
  unfold pieceNodes
  have hlen : ws.length ≤ (firstPiece ws x).1.length := by unfold firstPiece; split <;> simp
  have hfx : (firstPiece ws x).2 < (firstPiece ws x).1.length := by
    unfold firstPiece; split
    · simp
    · exact hlt x (by simp)
  obtain ⟨u, hu, h⟩ := occurs_foldl_writePiece hF hB hqb hbW ps (firstPiece ws x) [(firstPiece ws x).2] hW
    (by rw [hb]; exact hlen) hfx (fun kd hkd => ⟨_, List.mem_singleton_self _, kd, hkd⟩) kd hkd
  exact ⟨u, by simpa using hu, h⟩

end Pieces

end SymPlGH.Paper.Section14Record
