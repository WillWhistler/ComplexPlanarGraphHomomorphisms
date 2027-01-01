module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleBlocksNewNodes

/-!
# The occurrences of a regrouping or cup node at the target of a box (Lemma 14.40, (R3); Lemma 14.22)

**Any two occurrences standing at the target are chained** (`PairTgt`). Then, when every occurrence is chained to one
at the target, any two occurrences are chained (`chained_of_pairTgt`). The property passes through a placed cup when
the node occurs in the new cup or at the old target but not both, with one occurrence in the cup
(`PairTgt.cupStep`, `PairTgt.cupChainE`), and holds for the identity on ports at which the node occurs at one place
(`pairTgt_idPorts_comp`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}

variable (Cat ws) in
/-- **Any two occurrences standing at the target are chained.** -/
def PairTgt (e : CExpr P.R.signature) (W : List (ℕ × Bool)) (Q : ℕ) : Prop :=
  ∀ (TB TB' : OccBlock) (L : List (ℕ × Bool)) (w : ℕ × Bool) (R : List (ℕ × Bool)) (kd : ℕ × Bool)
    (L' : List (ℕ × Bool)) (w' : ℕ × Bool) (R' : List (ℕ × Bool)) (kd' : ℕ × Bool),
    TgtBlockAt (Cat := Cat) (ws := ws) e W Q TB L w R kd → TgtBlockAt (Cat := Cat) (ws := ws) e W Q TB' L' w' R' kd' →
    ChainX Cat ws e 0 Q TB TB'

theorem chained_of_pairTgt {e : CExpr P.R.signature} {W : List (ℕ × Bool)} {Q : ℕ} (hF : FreshRepX Cat ws e W Q)
    (hP : PairTgt Cat ws e W Q) {B B' : OccBlock} (hB : OccAtO Cat ws e 0 Q B) (hB' : OccAtO Cat ws e 0 Q B') :
    ChainX Cat ws e 0 Q B B' := by
  obtain ⟨L, w, R, kd, TB, ht, hc⟩ := hF B hB
  obtain ⟨L', w', R', kd', TB', ht', hc'⟩ := hF B' hB'
  exact hc.trans _ _ _ ((hP TB TB' L w R kd L' w' R' kd' ht ht').trans _ _ _ (Relation.EqvGen.symm _ _ hc'))

/-- Two occurrences standing at the same port of a target read by runs of leaves, at the same occurrence of the port,
are one. -/
theorem tgtBlock_eq {e : CExpr P.R.signature} {W : List (ℕ × Bool)} (hR : TgtRunsAt Cat ws e W) {Q : ℕ}
    (hQ : 0 < Cat.qLen ws Q) {TB TB' : OccBlock} {L : List (ℕ × Bool)} {w w' : ℕ × Bool} {R R' : List (ℕ × Bool)}
    {kd : ℕ × Bool} (ht : TgtBlockAt (Cat := Cat) (ws := ws) e W Q TB L w R kd)
    (ht' : TgtBlockAt (Cat := Cat) (ws := ws) e W Q TB' L w' R' kd) : TB = TB' :=
  tgt_block_unique hR hQ ht.2.2.1 ht'.2.2.1 (ht.2.2.2 0 hQ) (ht'.2.2.2 0 hQ)

variable {x : CExpr P.R.signature} {A B : List (ℕ × Bool)} {y : ℕ × Bool}

/-- **Through a placed cup** (see the head of the file). -/
theorem PairTgt.cupStep {Q : ℕ} (hQ : 0 < Cat.qLen ws Q) (hR : TgtRunsAt Cat ws x (A ++ B))
    (h : PairTgt Cat ws x (A ++ B) Q)
    (hy : (∀ w ∈ A ++ B, portOccs (Cat.plusProgram ws) Q w = []) ∨ portOccs (Cat.plusProgram ws) Q y = [])
    (hy1 : ∀ kd ∈ portOccs (Cat.plusProgram ws) Q y, ∀ kd' ∈ portOccs (Cat.plusProgram ws) Q y, kd = kd') :
    PairTgt Cat ws (.comp x (Cat.cupStepM ws A y B)) (A ++ y :: dualP y :: B) Q := by
  have hRn : TgtRunsAt Cat ws (.comp x (Cat.cupStepM ws A y B)) (A ++ y :: dualP y :: B) := tgtRunsAt_cupStep x A y B
  -- every new target block is a moved old one or the block of the cup
  have rep : ∀ TB L w R kd, TgtBlockAt (Cat := Cat) (ws := ws) (.comp x (Cat.cupStepM ws A y B))
      (A ++ y :: dualP y :: B) Q TB L w R kd →
      (∃ TBx L₀ R₀, TgtBlockAt (Cat := Cat) (ws := ws) x (A ++ B) Q TBx L₀ w R₀ kd ∧
        ChainX Cat ws (.comp x (Cat.cupStepM ws A y B)) 0 Q TBx TB) ∨
      ∃ kd₀ ∈ portOccs (Cat.plusProgram ws) Q y,
        TB = Cat.runBlock ws Q (leafCount x + leafCount (Cat.idPorts ws A), y, false) kd₀ := by
    intro TB L w R kd ht
    have hW := ht.1
    have hk := ht.2.1
    obtain ⟨Rs, htg, hp, hl⟩ := hR
    -- an old target block at a split of the old ports, moved to the new target
    have moved : ∀ L₀ R₀, A ++ B = L₀ ++ w :: R₀ → (∀ L₁ R₁ TB', TgtBlockAt (Cat := Cat) (ws := ws)
        (.comp x (Cat.cupStepM ws A y B)) (A ++ y :: dualP y :: B) Q TB' L₁ w R₁ kd →
        ((∃ a, A = L₀ ++ w :: a) ∧ L₁ = L₀ ∨ ∃ L₂, L₀ = A ++ L₂ ∧ L₁ = A ++ y :: dualP y :: L₂) → L₁ = L) →
        ∃ TBx L₀' R₀', TgtBlockAt (Cat := Cat) (ws := ws) x (A ++ B) Q TBx L₀' w R₀' kd ∧
          ChainX Cat ws (.comp x (Cat.cupStepM ws A y B)) 0 Q TBx TB := by
      intro L₀ R₀ hW₀ hL
      obtain ⟨Ri, hRi, hRw⟩ := run_at_port hp hW₀
      have hk' : kd ∈ portOccs (Cat.plusProgram ws) Q Ri.2.1 := by rw [hRw]; exact hk
      have htx := tgtBlock_runs htg hp hl hRi hk'
      have hpL : (A ++ B).take L₀.length = L₀ := by rw [hW₀]; simp
      have hpR : (A ++ B).drop (L₀.length + 1) = R₀ := by rw [hW₀]; simp
      rw [hpL, hpR, hRw] at htx
      obtain ⟨TB', L₁, R₁, ht', hc, hcase⟩ := tgtBlock_cupStep (y := y) htx
      have e1 := hL L₁ R₁ TB' ht' hcase
      subst e1
      have e := tgtBlock_eq ⟨_, tgtL_cupStepRuns, cupStepRuns_ports, fun _ h => runLeaf_cupStepRuns h⟩ hQ ht' ht
      subst e
      exact ⟨_, _, _, htx, ChainX.of_chainO hc⟩
    rcases three_split (A := A) (M := [y, dualP y]) (B := B) (by simpa using hW) with ⟨a, ha⟩ | ⟨L', R', hL', hM'⟩ |
      ⟨L'', hL'', hB'⟩
    · -- in the ports before the cup
      refine .inl (moved L (a ++ B) (by rw [ha]; simp) fun L₁ R₁ TB' _ hcase => ?_)
      rcases hcase with ⟨-, h⟩ | ⟨L₂, h1, -⟩
      · exact h
      · exfalso
        have h2 := congrArg List.length h1
        have h3 := congrArg List.length ha
        simp at h2 h3; omega
    · -- at the cup
      cases L' with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at hM'
        obtain ⟨rfl, -⟩ := hM'
        rw [List.append_nil] at hL'
        subst hL'
        exact .inr ⟨kd, hk, tgtBlock_eq hRn hQ ht (cupBlock_cupStep (x := x) (B := B) hk).1⟩
      | cons z L₀ =>
        cases L₀ with
        | nil =>
          simp only [List.singleton_append, List.cons.injEq] at hM'
          obtain ⟨rfl, rfl, -⟩ := hM'
          subst hL'
          have hk₀ := flipK_mem Cat ws hk
          rw [dualP_dualP] at hk₀
          have hc := (cupBlock_cupStep (x := x) (A := A) (B := B) hk₀).2
          have hff : Cat.flipK ws Q y (Cat.flipK ws Q (dualP y) kd) = kd := by
            have := flipK_flipK Cat ws hk; rwa [dualP_dualP] at this
          rw [hff] at hc
          exact .inr ⟨_, hk₀, tgtBlock_eq hRn hQ ht hc⟩
        | cons _ _ => simp at hM'
    · -- in the ports after the cup
      refine .inl (moved (A ++ L'') R (by rw [hB']; simp) fun L₁ R₁ TB' _ hcase => ?_)
      rcases hcase with ⟨⟨a, ha⟩, -⟩ | ⟨L₂, h1, h2⟩
      · exfalso
        have h3 := congrArg List.length ha
        simp at h3
      · have : L₂ = L'' := by simpa using h1.symm
        subst this
        rw [h2, hL'']; simp
  intro TB TB' L w R kd L' w' R' kd' ht ht'
  rcases rep TB L w R kd ht with ⟨TBx, L₀, R₀, htx, hc⟩ | ⟨kd₀, hk₀, rfl⟩ <;>
    rcases rep TB' L' w' R' kd' ht' with ⟨TBx', L₀', R₀', htx', hc'⟩ | ⟨kd₀', hk₀', rfl⟩
  · exact (Relation.EqvGen.symm _ _ hc).trans _ _ _ ((h _ _ _ _ _ _ _ _ _ _ htx htx').comp_left.trans _ _ _ hc')
  · exfalso
    rcases hy with hy | hy
    · have := htx.2.1; rw [hy w (by rw [htx.1]; simp)] at this; simp at this
    · rw [hy] at hk₀'; simp at hk₀'
  · exfalso
    rcases hy with hy | hy
    · have := htx'.2.1; rw [hy w' (by rw [htx'.1]; simp)] at this; simp at this
    · rw [hy] at hk₀; simp at hk₀
  · rw [hy1 kd₀ hk₀ kd₀' hk₀']
    exact Relation.EqvGen.refl _

/-- **The identity on ports after an expression**, at whose ports the node occurs at one place at most. -/
theorem pairTgt_idPorts_comp {x : CExpr P.R.signature} {W : List (ℕ × Bool)} {Q : ℕ} (hQ : 0 < Cat.qLen ws Q)
    (h1 : ∀ L w R kd L' w' R' kd', W = L ++ w :: R → kd ∈ portOccs (Cat.plusProgram ws) Q w →
      W = L' ++ w' :: R' → kd' ∈ portOccs (Cat.plusProgram ws) Q w' → L = L' ∧ kd = kd') :
    PairTgt Cat ws (.comp x (Cat.idPorts ws W)) W Q := by
  intro TB TB' L w R kd L' w' R' kd' ht ht'
  obtain ⟨rfl, rfl⟩ := h1 L w R kd L' w' R' kd' ht.1 ht.2.1 ht'.1 ht'.2.1
  rw [tgtBlock_eq (tgtRunsAt_idPorts_comp x W) hQ ht ht']
  exact Relation.EqvGen.refl _

/-- The occurrences of a node in a cup placed by the node `q`. -/
abbrev cupOccs (Q q : ℕ) : List (ℕ × Bool) := portOccs (Cat.plusProgram ws) Q (Cat.flatAddr ws q, false)

/-- **Through a chain of placed cups** (see the head of the file). -/
theorem PairTgt.cupChainE {Q : ℕ} (hQ : 0 < Cat.qLen ws Q) {l : List (ℕ × ℕ)}
    {a b : CExpr P.R.signature × List Item} (hc : CupChainE Cat ws l a b)
    (hR : TgtRunsAt Cat ws a.1 (Cat.ports ws a.2)) (h : PairTgt Cat ws a.1 (Cat.ports ws a.2) Q)
    (h1 : ∀ p ∈ l, ∀ kd ∈ cupOccs (Cat := Cat) (ws := ws) Q p.2, ∀ kd' ∈ cupOccs (Cat := Cat) (ws := ws) Q p.2, kd = kd')
    (hinv : (∀ p ∈ l, cupOccs (Cat := Cat) (ws := ws) Q p.2 = []) ∨
      ((∀ w ∈ Cat.ports ws a.2, portOccs (Cat.plusProgram ws) Q w = []) ∧
        (l.filter fun p => !(cupOccs (Cat := Cat) (ws := ws) Q p.2).isEmpty).length ≤ 1)) :
    PairTgt Cat ws b.1 (Cat.ports ws b.2) Q := by
  induction hc with
  | nil => exact h
  | @cons x t c₁ c₂ k q l b hs _ ih =>
    have ht : t = c₁ ++ c₂ := splitItems_append (ws := ws) k t c₁ c₂ hs
    have hports : Cat.ports ws t = Cat.ports ws c₁ ++ Cat.ports ws c₂ := by
      rw [ht]; simp [PlusCatalogue.ports]
    have e : Cat.ports ws (c₁ ++ [Item.node q false, Item.node q true] ++ c₂) =
        Cat.ports ws c₁ ++ (Cat.flatAddr ws q, false) :: dualP (Cat.flatAddr ws q, false) :: Cat.ports ws c₂ := by
      simp [PlusCatalogue.ports, PlusCatalogue.itemPorts, dualP]
    simp only at hR h
    rw [hports] at hR h
    have hy1 := h1 (k, q) List.mem_cons_self
    by_cases hq : cupOccs (Cat := Cat) (ws := ws) Q q = []
    · have hstep := PairTgt.cupStep (y := (Cat.flatAddr ws q, false)) hQ hR h (.inr hq) hy1
      refine ih (by rw [e]; exact tgtRunsAt_cupStep x _ _ _) (by rw [e]; exact hstep)
        (fun p hp => h1 p (List.mem_cons_of_mem _ hp)) ?_
      rcases hinv with hinv | ⟨hinv, hcount⟩
      · exact .inl fun p hp => hinv p (List.mem_cons_of_mem _ hp)
      · refine .inr ⟨fun w hw => ?_, ?_⟩
        · rw [e] at hw
          simp only [List.mem_append, List.mem_cons] at hw
          rcases hw with hw | rfl | rfl | hw
          · exact hinv w (by rw [hports]; exact List.mem_append_left _ hw)
          · exact hq
          · cases h' : portOccs (Cat.plusProgram ws) Q (dualP (Cat.flatAddr ws q, false)) with
            | nil => rfl
            | cons kd _ =>
              have hk : kd ∈ portOccs (Cat.plusProgram ws) Q (dualP (Cat.flatAddr ws q, false)) := by
                rw [h']; exact List.mem_cons_self
              have := flipK_mem Cat ws hk
              rw [dualP_dualP] at this
              have hq' : portOccs (Cat.plusProgram ws) Q (Cat.flatAddr ws q, false) = [] := hq
              rw [hq'] at this; simp at this
          · exact hinv w (by rw [hports]; exact List.mem_append_right _ hw)
        · simpa [hq] using hcount
    · rcases hinv with hinv | ⟨hinv, hcount⟩
      · exact absurd (hinv (k, q) List.mem_cons_self) hq
      · have hA : ∀ w ∈ Cat.ports ws c₁ ++ Cat.ports ws c₂, portOccs (Cat.plusProgram ws) Q w = [] := by
          rw [← hports]; exact hinv
        have hstep := PairTgt.cupStep (y := (Cat.flatAddr ws q, false)) hQ hR h (.inl hA) hy1
        refine ih (by rw [e]; exact tgtRunsAt_cupStep x _ _ _) (by rw [e]; exact hstep)
          (fun p hp => h1 p (List.mem_cons_of_mem _ hp)) (.inl fun p hp => ?_)
        have hne : (!(cupOccs (Cat := Cat) (ws := ws) Q q).isEmpty) = true := by
          cases h' : cupOccs (Cat := Cat) (ws := ws) Q q with
          | nil => exact absurd h' hq
          | cons _ _ => rfl
        rw [List.filter_cons, if_pos hne, List.length_cons] at hcount
        have h0 : (l.filter fun p => !(cupOccs (Cat := Cat) (ws := ws) Q p.2).isEmpty) = [] :=
          List.length_eq_zero_iff.mp (by omega)
        have := List.filter_eq_nil_iff.mp h0 p hp
        cases h' : cupOccs (Cat := Cat) (ws := ws) Q p.2 with
        | nil => rfl
        | cons _ _ => rw [h'] at this; simp at this

end SymPlGH.Paper.Section14Record
