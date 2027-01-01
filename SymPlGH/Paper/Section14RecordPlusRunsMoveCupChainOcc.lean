module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeFreshClose
public import SymPlGH.Paper.Section14RecordPlusRunsMoveCupChain

/-!
# Occurrences through a chain of placed cups (Lemma 14.40, the occurrences of a content with cups)

A cup placed between the ports `A` and `B` of the target of `x` (`cupStepM`) ends the expression in runs: the
identities on `A`, the two halves of the cup of `y`, read as `y` and backwards as its dual, and the identities on `B`
(`cupStepRuns`). An occurrence at the target of `x` is joined by a band to the occurrence of the identity at its
place, which stands at the new target (`tgtBlock_cupStep`); every occurrence of the new expression is chained to an
inherited one or stands at the new target (`FreshRep.cupStep`); and the occurrence at the cup stands at the new target
in both halves (`cupBlock_cupStep`).

Along a chain of cups placed on the pieces `Ys` between the old ports `P1` and `P2` (`cupSeq`), with the target of
the `k` first cups on the ports `P1 ++ Ys.take k ++ dualPorts (Ys.take k) ++ P2`, the same holds step by step
(`FreshRep.cupSeq`, `tgtBlock_cupSeq`), and the occurrences at the two halves of each cup are chained at the final
target (`mirror_cupSeq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}

variable (Cat ws) in
/-- **The runs of the target of a placed cup**: the identities on `A`, the cup of `y` read forwards and backwards, the
identities on `B`. -/
def cupStepRuns (x : CExpr P.R.signature) (A : List (ℕ × Bool)) (y : ℕ × Bool) (B : List (ℕ × Bool)) : List PRun :=
  idRuns A (leafCount x) ++ (leafCount x + leafCount (Cat.idPorts ws A), y, false) ::
    (leafCount x + leafCount (Cat.idPorts ws A), dualP y, true) ::
      idRuns B (leafCount x + leafCount (Cat.idPorts ws A) + 1)

section Step

variable {x : CExpr P.R.signature} {A B : List (ℕ × Bool)} {y : ℕ × Bool}

theorem cupStepRuns_ports : (cupStepRuns Cat ws x A y B).map (·.2.1) = A ++ y :: dualP y :: B := by
  simp [cupStepRuns, List.map_append, idRuns_ports]

theorem tgtL_cupStepRuns :
    tgtL (Cat.plusProgram ws) (.comp x (Cat.cupStepM ws A y B)) 0 = Cat.runsLetters ws (cupStepRuns Cat ws x A y B) := by
  show tgtL (Cat.plusProgram ws) (Cat.cupStepM ws A y B) (0 + leafCount x) = _
  rw [Nat.zero_add]
  simp only [tgtL, PlusCatalogue.runTgt_cupStepM, List.map_append, List.map_reverse, lettersAt_fst_lts]
  rw [← tgtL, ← tgtL, tgtL_idPorts_runs, tgtL_idPorts_runs]
  simp only [cupStepRuns, PlusCatalogue.runsLetters, List.flatMap_append, List.flatMap_cons,
    PlusCatalogue.runLetters, Bool.false_eq_true, ↓reduceIte, plen_dualP, List.append_assoc]
  rfl

theorem srcLs_cupStep_runs :
    srcLs (Cat.plusProgram ws) (Cat.cupStepM ws A y B) (leafCount x) =
      Cat.runsLetters ws (idRuns A (leafCount x) ++ idRuns B (leafCount x + leafCount (Cat.idPorts ws A) + 1)) := by
  simp only [srcLs, PlusCatalogue.runSrc_cupStepM, List.map_append]
  rw [← tgtL, ← tgtL, tgtL_idPorts_runs, tgtL_idPorts_runs]
  simp only [PlusCatalogue.runsLetters, List.flatMap_append]

theorem runLeaf_cupStepRuns {R : PRun} (hR : R ∈ cupStepRuns Cat ws x A y B) :
    RunLeaf Cat ws (.comp x (Cat.cupStepM ws A y B)) 0 R := by
  simp only [cupStepRuns, List.mem_append, List.mem_cons] at hR
  rcases hR with hR | rfl | rfl | hR
  · exact RunLeaf.comp_right (RunLeaf.tensor_left (by rw [Nat.zero_add]; exact runLeaf_idRuns Cat ws _ _ hR))
  · exact RunLeaf.comp_right (RunLeaf.tensor_right (RunLeaf.tensor_left
      ⟨CExpr.cup y, by simp [leavesFrom], rfl⟩))
  · exact RunLeaf.comp_right (RunLeaf.tensor_right (RunLeaf.tensor_left
      ⟨CExpr.cup y, by simp [leavesFrom], by simp [leafPorts_cup, dualP_dualP]⟩))
  · refine RunLeaf.comp_right (RunLeaf.tensor_right (RunLeaf.tensor_right ?_))
    rw [Nat.zero_add]
    simpa [leafCount, Nat.add_assoc] using runLeaf_idRuns Cat ws _ _ hR

theorem compPair_cupStep :
    (tgtL (Cat.plusProgram ws) x 0, srcLs (Cat.plusProgram ws) (Cat.cupStepM ws A y B) (leafCount x)) ∈
      compPairs (Cat.plusProgram ws) (.comp x (Cat.cupStepM ws A y B)) 0 := by
  simp only [compPairs, Nat.zero_add, List.mem_cons]; exact .inl rfl

/-- The target block at a run of the target of a placed cup. -/
theorem tgtBlock_cupStepRuns {Q i : ℕ} {R : PRun} (hR : (cupStepRuns Cat ws x A y B)[i]? = some R) {kd : ℕ × Bool}
    (hk : kd ∈ portOccs (Cat.plusProgram ws) Q R.2.1) :
    TgtBlockAt (Cat := Cat) (ws := ws) (.comp x (Cat.cupStepM ws A y B)) (A ++ y :: dualP y :: B) Q
      (Cat.runBlock ws Q R kd) ((A ++ y :: dualP y :: B).take i) R.2.1 ((A ++ y :: dualP y :: B).drop (i + 1)) kd :=
  tgtBlock_runs tgtL_cupStepRuns cupStepRuns_ports (fun _ h => runLeaf_cupStepRuns h) hR hk

/-- **An occurrence at the target of `x` is joined by a band to the occurrence of the identity at its place**, at the
target of the placed cup. -/
theorem tgtBlock_cupStep {Q : ℕ} {TB : OccBlock} {L : List (ℕ × Bool)} {w : ℕ × Bool} {R : List (ℕ × Bool)}
    {kd : ℕ × Bool} (ht : TgtBlockAt (Cat := Cat) (ws := ws) x (A ++ B) Q TB L w R kd) :
    ∃ TB' L' R', TgtBlockAt (Cat := Cat) (ws := ws) (.comp x (Cat.cupStepM ws A y B)) (A ++ y :: dualP y :: B) Q
        TB' L' w R' kd ∧ ChainO Cat ws (.comp x (Cat.cupStepM ws A y B)) 0 Q TB TB' ∧
      (((∃ a, A = L ++ w :: a) ∧ L' = L) ∨ ∃ L₂, L = A ++ L₂ ∧ L' = A ++ y :: dualP y :: L₂) := by
  obtain ⟨hW, hk, hTB, hlet⟩ := ht
  set RsS := idRuns A (leafCount x) ++ idRuns B (leafCount x + leafCount (Cat.idPorts ws A) + 1) with hRsS
  have hpS : RsS.map (·.2.1) = A ++ B := by rw [hRsS, List.map_append, idRuns_ports, idRuns_ports]
  have hAl : (idRuns A (leafCount x)).length = A.length := length_idRuns _ _
  -- the identity at the index `j` of the runs of the source, at the index `i` of the target
  have main : ∀ (j i : ℕ) (Rj : PRun), RsS[j]? = some Rj → (cupStepRuns Cat ws x A y B)[i]? = some Rj →
      (A ++ B).take j = L → Rj.2.1 = w →
      ∃ TB', TgtBlockAt (Cat := Cat) (ws := ws) (.comp x (Cat.cupStepM ws A y B)) (A ++ y :: dualP y :: B) Q TB'
        ((A ++ y :: dualP y :: B).take i) w ((A ++ y :: dualP y :: B).drop (i + 1)) kd ∧
        ChainO Cat ws (.comp x (Cat.cupStepM ws A y B)) 0 Q TB TB' := by
    intro j i Rj hj hi htk hw
    have hkR : kd ∈ portOccs (Cat.plusProgram ws) Q Rj.2.1 := by rw [hw]; exact hk
    have htb := tgtBlock_cupStepRuns hi hkR
    rw [hw] at htb
    refine ⟨_, htb, Relation.EqvGen.rel _ _ ⟨hTB.comp_left, htb.2.2.1, ?_⟩⟩
    refine ⟨_, _, compPair_cupStep, fun p hp => ⟨Cat.pLen ws L + Cat.occPos ws Q kd p, hlet p hp, ?_⟩⟩
    have h1 := runsLetters_at hj hkR hp
    rw [hpS, htk, ← srcLs_cupStep_runs] at h1
    exact h1
  rcases List.append_eq_append_iff.mp hW with ⟨a', hL, hB⟩ | ⟨c', hA, hR⟩
  · -- a port of `B`
    have hj : RsS[A.length + a'.length]? = (idRuns B (leafCount x + leafCount (Cat.idPorts ws A) + 1))[a'.length]? := by
      rw [hRsS, List.getElem?_append_right (by omega), hAl, Nat.add_sub_cancel_left]
    have hjl : a'.length < (idRuns B (leafCount x + leafCount (Cat.idPorts ws A) + 1)).length := by rw [length_idRuns, hB]; simp
    obtain ⟨Rj, hRj⟩ : ∃ Rj, (idRuns B (leafCount x + leafCount (Cat.idPorts ws A) + 1))[a'.length]? = some Rj := ⟨_, List.getElem?_eq_getElem hjl⟩
    have hw : Rj.2.1 = w := by
      have := runs_port (idRuns_ports B (leafCount x + leafCount (Cat.idPorts ws A) + 1)) hRj
      rw [hB] at this; simpa using this.symm
    have hi : (cupStepRuns Cat ws x A y B)[A.length + 2 + a'.length]? = some Rj := by
      simp only [cupStepRuns]
      rw [List.getElem?_append_right (by omega), hAl, show A.length + 2 + a'.length - A.length = a'.length + 2 by omega]
      simpa using hRj
    obtain ⟨TB', ht', hch⟩ := main _ _ Rj (by rw [hj]; exact hRj) hi (by rw [hB, hL, ← List.append_assoc, List.take_left' (by simp)]) hw
    refine ⟨TB', _, _, ht', hch, .inr ⟨a', hL, ?_⟩⟩
    rw [show A.length + 2 + a'.length = (A ++ y :: dualP y :: a').length by simp only [List.length_append, List.length_cons]; omega, hB,
      show A ++ y :: dualP y :: (a' ++ w :: R) = (A ++ y :: dualP y :: a') ++ w :: R by simp, List.take_left' rfl]
  · -- a port of `A`, or the first port of `B`
    cases c' with
    | nil =>
      simp only [List.append_nil, List.nil_append] at hA hR
      obtain rfl : L = A := hA.symm
      have hjl : 0 < (idRuns B (leafCount x + leafCount (Cat.idPorts ws L) + 1)).length := by rw [length_idRuns, ← hR]; simp
      obtain ⟨Rj, hRj⟩ : ∃ Rj, (idRuns B (leafCount x + leafCount (Cat.idPorts ws L) + 1))[0]? = some Rj := ⟨_, List.getElem?_eq_getElem hjl⟩
      have hw : Rj.2.1 = w := by
        have := runs_port (idRuns_ports B (leafCount x + leafCount (Cat.idPorts ws L) + 1)) hRj
        rw [← hR] at this; simpa using this.symm
      have hj : RsS[L.length + 0]? = some Rj := by
        rw [hRsS, List.getElem?_append_right (by omega), hAl, Nat.add_sub_cancel_left]; exact hRj
      have hi : (cupStepRuns Cat ws x L y B)[L.length + 2 + 0]? = some Rj := by
        simp only [cupStepRuns]
        rw [List.getElem?_append_right (by omega), hAl, show L.length + 2 + 0 - L.length = 0 + 2 by omega]
        simpa using hRj
      obtain ⟨TB', ht', hch⟩ := main _ _ Rj hj hi (by simp) hw
      refine ⟨TB', _, _, ht', hch, .inr ⟨[], by simp, ?_⟩⟩
      rw [show L.length + 2 + 0 = (L ++ y :: dualP y :: []).length by simp, ← hR,
        show L ++ y :: dualP y :: w :: R = (L ++ y :: dualP y :: []) ++ w :: R by simp, List.take_left' rfl]
    | cons c c'' =>
      simp only [List.cons_append, List.cons.injEq] at hR
      obtain ⟨rfl, -⟩ := hR
      have hjl : L.length < (idRuns A (leafCount x)).length := by rw [hAl, hA]; simp
      obtain ⟨Rj, hRj⟩ : ∃ Rj, (idRuns A (leafCount x))[L.length]? = some Rj := ⟨_, List.getElem?_eq_getElem hjl⟩
      have hw : Rj.2.1 = w := by
        have := runs_port (idRuns_ports A (leafCount x)) hRj
        rw [hA] at this; simpa using this.symm
      have hj : RsS[L.length]? = some Rj := by rw [hRsS, List.getElem?_append_left hjl]; exact hRj
      have hi : (cupStepRuns Cat ws x A y B)[L.length]? = some Rj := by
        simp only [cupStepRuns]; rw [List.getElem?_append_left hjl]; exact hRj
      obtain ⟨TB', ht', hch⟩ := main _ _ Rj hj hi (by rw [hA]; simp) hw
      refine ⟨TB', _, _, ht', hch, .inl ⟨⟨c'', hA⟩, ?_⟩⟩
      rw [hA]; simp

/-- **The occurrence at the cup stands at the target in both halves**: forwards in `y`, backwards in its dual. -/
theorem cupBlock_cupStep {Q : ℕ} {kd : ℕ × Bool} (hk : kd ∈ portOccs (Cat.plusProgram ws) Q y) :
    TgtBlockAt (Cat := Cat) (ws := ws) (.comp x (Cat.cupStepM ws A y B)) (A ++ y :: dualP y :: B) Q
        (Cat.runBlock ws Q (leafCount x + leafCount (Cat.idPorts ws A), y, false) kd) A y (dualP y :: B) kd ∧
      TgtBlockAt (Cat := Cat) (ws := ws) (.comp x (Cat.cupStepM ws A y B)) (A ++ y :: dualP y :: B) Q
        (Cat.runBlock ws Q (leafCount x + leafCount (Cat.idPorts ws A), y, false) kd) (A ++ [y]) (dualP y) B
        (Cat.flipK ws Q y kd) := by
  have hAl : (idRuns A (leafCount x)).length = A.length := length_idRuns _ _
  constructor
  · have hi : (cupStepRuns Cat ws x A y B)[A.length]? = some (leafCount x + leafCount (Cat.idPorts ws A), y, false) := by
      simp only [cupStepRuns]; rw [List.getElem?_append_right (by omega), hAl, Nat.sub_self]; rfl
    have h := tgtBlock_cupStepRuns hi hk
    simpa using h
  · have hi : (cupStepRuns Cat ws x A y B)[A.length + 1]? =
        some (leafCount x + leafCount (Cat.idPorts ws A), dualP y, true) := by
      simp only [cupStepRuns]
      rw [List.getElem?_append_right (by omega), hAl, show A.length + 1 - A.length = 1 by omega]; rfl
    have h := tgtBlock_cupStepRuns (Q := Q) hi (kd := Cat.flipK ws Q y kd) (flipK_mem Cat ws hk)
    rw [runBlock_bwd Cat ws Q _ y hk] at h
    have e1 : (A ++ y :: dualP y :: B).take (A.length + 1) = A ++ [y] := by
      rw [show A ++ y :: dualP y :: B = (A ++ [y]) ++ dualP y :: B by simp, List.take_left' (by simp)]
    have e2 : (A ++ y :: dualP y :: B).drop (A.length + 1 + 1) = B := by
      rw [show A ++ y :: dualP y :: B = (A ++ [y, dualP y]) ++ B by simp, List.drop_left' (by simp)]
    rw [e1, e2] at h
    exact h

/-- **Every occurrence of an expression with a placed cup is chained to an inherited one or stands at its target.** -/
theorem FreshRep.cupStep {Q : ℕ} {Inh : OccBlock → Prop} (hQ : 0 < Cat.qLen ws Q)
    (h : FreshRep (Cat := Cat) (ws := ws) x Inh (A ++ B) Q) :
    FreshRep (Cat := Cat) (ws := ws) (.comp x (Cat.cupStepM ws A y B)) Inh (A ++ y :: dualP y :: B) Q := by
  have hAl : (idRuns A (leafCount x)).length = A.length := length_idRuns _ _
  intro B' hB'
  rcases hB'.of_comp with h0 | h0
  · rcases h B' h0 with ⟨B'', hI, hch⟩ | ⟨L, w, R, kd, TB, ht, hch⟩
    · exact .inl ⟨B'', hI, hch.comp_left⟩
    obtain ⟨TB', L', R', ht', hch', -⟩ := tgtBlock_cupStep (y := y) ht
    exact .inr ⟨L', w, R', kd, TB', ht', hch.comp_left.trans _ _ _ hch'⟩
  · rcases h0.of_tensor with h0 | h0
    · rw [Nat.zero_add] at h0
      obtain ⟨i, R, hR, hk, hBe⟩ := idPorts_blocks hQ _ _ B' h0
      have hR' : (cupStepRuns Cat ws x A y B)[i]? = some R := by
        simp only [cupStepRuns]; rw [List.getElem?_append_left ((List.getElem?_eq_some_iff.mp hR).1)]; exact hR
      refine .inr ⟨_, _, _, _, _, tgtBlock_cupStepRuns hR' hk, ?_⟩
      rw [← hBe]; exact Relation.EqvGen.refl _
    rcases h0.of_tensor with h0 | h0
    · rw [Nat.zero_add] at h0
      obtain ⟨hk, hBe⟩ := OccAtO.of_leaf (d := CExpr.cup y) rfl rfl h0
      refine .inr ⟨_, _, _, _, _, (cupBlock_cupStep (x := x) (A := A) (B := B) hk).1, ?_⟩
      rw [← hBe]; exact Relation.EqvGen.refl _
    · rw [Nat.zero_add] at h0
      obtain ⟨i, R, hR, hk, hBe⟩ := idPorts_blocks hQ _ _ B' h0
      have hR' : (cupStepRuns Cat ws x A y B)[A.length + 2 + i]? = some R := by
        simp only [cupStepRuns]
        rw [List.getElem?_append_right (by omega), hAl, show A.length + 2 + i - A.length = i + 2 by omega]
        simpa [leafCount, Nat.add_assoc] using hR
      refine .inr ⟨_, _, _, _, _, tgtBlock_cupStepRuns hR' hk, ?_⟩
      rw [← hBe]; exact Relation.EqvGen.refl _

end Step

/-! ## A chain of cups on pieces -/

/-- **The first `k` cups of a chain on the pieces `Ys`** between the old ports `P1` and `P2`: the cup `i` is placed after
`P1` and the first `i` pieces, before their duals and `P2`. -/
def cupSeq (P1 Ys P2 : List (ℕ × Bool)) (k : ℕ) : List PlusCatalogue.CupData :=
  (List.range k).map fun i => (P1 ++ Ys.take i, Ys.getD i (0, false), dualPorts (Ys.take i) ++ P2)

/-- The ports of the target after the first `k` cups. -/
def seqPorts (P1 Ys P2 : List (ℕ × Bool)) (k : ℕ) : List (ℕ × Bool) :=
  P1 ++ Ys.take k ++ dualPorts (Ys.take k) ++ P2

section Seq

variable {x : CExpr P.R.signature} {P1 Ys P2 : List (ℕ × Bool)}

theorem cupSeq_succ (k : ℕ) : cupSeq P1 Ys P2 (k + 1) =
    cupSeq P1 Ys P2 k ++ [(P1 ++ Ys.take k, Ys.getD k (0, false), dualPorts (Ys.take k) ++ P2)] := by
  simp [cupSeq, List.range_succ]

theorem chainE_cupSeq_succ (k : ℕ) : Cat.chainE ws x (cupSeq P1 Ys P2 (k + 1)) =
    .comp (Cat.chainE ws x (cupSeq P1 Ys P2 k))
      (Cat.cupStepM ws (P1 ++ Ys.take k) (Ys.getD k (0, false)) (dualPorts (Ys.take k) ++ P2)) := by
  rw [cupSeq_succ, PlusCatalogue.chainE_snoc]

theorem take_succ_getD' {α : Type} (l : List α) (k : ℕ) (d : α) (hk : k < l.length) :
    l.take (k + 1) = l.take k ++ [l.getD k d] := by
  rw [List.take_succ, List.getElem?_eq_getElem hk, List.getD_eq_getElem _ _ hk]; rfl

theorem dualPorts_snoc (l : List (ℕ × Bool)) (a : ℕ × Bool) : dualPorts (l ++ [a]) = dualP a :: dualPorts l := by
  simp [dualPorts, dualP]

theorem seqPorts_zero : seqPorts P1 Ys P2 0 = P1 ++ P2 := by simp [seqPorts, dualPorts]

theorem seqPorts_eq (k : ℕ) : seqPorts P1 Ys P2 k = (P1 ++ Ys.take k) ++ (dualPorts (Ys.take k) ++ P2) := by
  simp [seqPorts, List.append_assoc]

theorem seqPorts_succ {k : ℕ} (hk : k < Ys.length) : seqPorts P1 Ys P2 (k + 1) =
    (P1 ++ Ys.take k) ++ Ys.getD k (0, false) :: dualP (Ys.getD k (0, false)) :: (dualPorts (Ys.take k) ++ P2) := by
  rw [seqPorts, take_succ_getD' Ys k (0, false) hk, dualPorts_snoc]; simp

theorem chainO_cupSeq_mono {Q : ℕ} {k m : ℕ} (hkm : k ≤ m) {B B' : OccBlock}
    (h : ChainO Cat ws (Cat.chainE ws x (cupSeq P1 Ys P2 k)) 0 Q B B') :
    ChainO Cat ws (Cat.chainE ws x (cupSeq P1 Ys P2 m)) 0 Q B B' := by
  induction m, hkm using Nat.le_induction with
  | base => exact h
  | succ m _ ih => rw [chainE_cupSeq_succ]; exact ih.comp_left

/-- **Every occurrence of the chain of cups is chained to an inherited one or stands at its target.** -/
theorem FreshRep.cupSeq {Q : ℕ} {Inh : OccBlock → Prop} (hQ : 0 < Cat.qLen ws Q)
    (h : FreshRep (Cat := Cat) (ws := ws) x Inh (P1 ++ P2) Q) :
    ∀ k ≤ Ys.length, FreshRep (Cat := Cat) (ws := ws) (Cat.chainE ws x (cupSeq P1 Ys P2 k)) Inh
      (seqPorts P1 Ys P2 k) Q := by
  intro k
  induction k with
  | zero => intro _; rw [seqPorts_zero]; exact h
  | succ k ih =>
    intro hk
    have h₀ := ih (by omega)
    rw [seqPorts_eq] at h₀
    rw [chainE_cupSeq_succ, seqPorts_succ (by omega)]
    exact FreshRep.cupStep hQ h₀

/-- **An occurrence at the target after `k` cups is chained to one at the target after `m` cups**, at the same port:
before the cup `k` at the same place, after it moved by the cups `k` to `m` and their duals. -/
theorem tgtBlock_cupSeq {Q : ℕ} {k : ℕ} {TB : OccBlock} {L : List (ℕ × Bool)} {w : ℕ × Bool} {R : List (ℕ × Bool)}
    {kd : ℕ × Bool}
    (ht : TgtBlockAt (Cat := Cat) (ws := ws) (Cat.chainE ws x (cupSeq P1 Ys P2 k)) (seqPorts P1 Ys P2 k) Q TB L w R kd) :
    ∀ m, k ≤ m → m ≤ Ys.length → ∃ TB' L' R',
      TgtBlockAt (Cat := Cat) (ws := ws) (Cat.chainE ws x (cupSeq P1 Ys P2 m)) (seqPorts P1 Ys P2 m) Q TB' L' w R' kd ∧
      ChainO Cat ws (Cat.chainE ws x (cupSeq P1 Ys P2 m)) 0 Q TB TB' ∧
      (∀ a, P1 ++ Ys.take k = L ++ w :: a → L' = L) ∧
      (∀ L₂, L = P1 ++ Ys.take k ++ L₂ → L' = P1 ++ Ys.take m ++ dualPorts ((Ys.take m).drop k) ++ L₂) := by
  intro m hkm
  induction m, hkm using Nat.le_induction with
  | base =>
    intro _
    exact ⟨TB, L, R, ht, Relation.EqvGen.refl _, fun _ _ => rfl, fun L₂ hL => by simp [hL, dualPorts]⟩
  | succ m hkm ih =>
    intro hm
    obtain ⟨TB', L', R', ht', hch, hA, hB⟩ := ih (by omega)
    have ht₀ := ht'
    rw [seqPorts_eq] at ht₀
    obtain ⟨TB'', L'', R'', ht'', hch', hcase'⟩ := tgtBlock_cupStep (y := Ys.getD m (0, false)) ht₀
    rw [← seqPorts_succ (by omega), ← chainE_cupSeq_succ] at ht''
    rw [← chainE_cupSeq_succ] at hch'
    refine ⟨TB'', L'', R'', ht'', ?_, ?_, ?_⟩
    · rw [chainE_cupSeq_succ] at hch' ⊢
      exact hch.comp_left.trans _ _ _ hch'
    · intro a ha
      have e := hA a ha
      subst e
      rcases hcase' with ⟨-, rfl⟩ | ⟨L₃, hL₃, -⟩
      · rfl
      · exfalso
        have h1 := congrArg List.length ha
        have h2 := congrArg List.length hL₃
        simp at h1 h2; omega
    · intro L₂ hL
      have e := hB L₂ hL
      have htk : Ys.take (m + 1) = Ys.take m ++ [Ys.getD m (0, false)] := take_succ_getD' Ys m _ (by omega)
      rcases hcase' with ⟨⟨a, ha⟩, -⟩ | ⟨L₃, hL₃, rfl⟩
      · exfalso
        rw [e] at ha
        have h1 := congrArg List.length ha
        simp at h1 <;> omega
      · rw [e] at hL₃
        have hL₃' : L₃ = dualPorts ((Ys.take m).drop k) ++ L₂ := by
          have := hL₃; simp only [List.append_assoc] at this
          exact (List.append_cancel_left (List.append_cancel_left this)).symm
        subst hL₃'
        rw [htk, List.drop_append_of_le_length (by simp; omega), dualPorts_snoc]
        simp

/-- **The occurrences at the two halves of each cup stand at the final target and are chained.** -/
theorem mirror_cupSeq {Q i : ℕ} (hi : i < Ys.length) {kd : ℕ × Bool}
    (hk : kd ∈ portOccs (Cat.plusProgram ws) Q (Ys.getD i (0, false))) :
    ∃ TB₁ TB₂ R₁ R₂,
      TgtBlockAt (Cat := Cat) (ws := ws) (Cat.chainE ws x (cupSeq P1 Ys P2 Ys.length)) (seqPorts P1 Ys P2 Ys.length) Q
        TB₁ (P1 ++ Ys.take i) (Ys.getD i (0, false)) R₁ kd ∧
      TgtBlockAt (Cat := Cat) (ws := ws) (Cat.chainE ws x (cupSeq P1 Ys P2 Ys.length)) (seqPorts P1 Ys P2 Ys.length) Q
        TB₂ (P1 ++ Ys ++ dualPorts (Ys.drop (i + 1))) (dualP (Ys.getD i (0, false))) R₂
        (Cat.flipK ws Q (Ys.getD i (0, false)) kd) ∧
      ChainO Cat ws (Cat.chainE ws x (cupSeq P1 Ys P2 Ys.length)) 0 Q TB₁ TB₂ := by
  obtain ⟨h1, h2⟩ := cupBlock_cupStep (x := Cat.chainE ws x (cupSeq P1 Ys P2 i)) (A := P1 ++ Ys.take i)
    (B := dualPorts (Ys.take i) ++ P2) hk
  rw [← seqPorts_succ hi, ← chainE_cupSeq_succ] at h1 h2
  have htk : Ys.take (i + 1) = Ys.take i ++ [Ys.getD i (0, false)] := take_succ_getD' Ys i _ hi
  obtain ⟨TB₁, L₁, R₁, t₁, c₁, e₁, -⟩ := tgtBlock_cupSeq h1 Ys.length (by omega) le_rfl
  obtain ⟨TB₂, L₂', R₂, t₂, c₂, -, e₂⟩ := tgtBlock_cupSeq h2 Ys.length (by omega) le_rfl
  have hL₁ := e₁ [] (by rw [htk]; simp)
  have hL₂ := e₂ [] (by rw [htk]; simp)
  rw [List.take_length, List.append_nil] at hL₂
  subst hL₁ hL₂
  exact ⟨TB₁, TB₂, R₁, R₂, t₁, t₂, (Relation.EqvGen.symm _ _ c₁).trans _ _ _ c₂⟩

end Seq

end SymPlGH.Paper.Section14Record
