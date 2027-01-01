module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleBlocksNewTargets

/-!
# Occurrences at paired places of a target, through placed cups (Lemma 14.40, (R3); Lemma 14.22)

**Two occurrences standing at places of the target paired by `part`, from their first letters, are chained**
(`PairOnT`). The property passes to a placed cup, with the pairing of its places (`cupPart`): an occurrence at the new
target is an old one moved, at its place moved past the cup, or an occurrence of the cup (`tgtBlock_rep_cupStep`), and
two occurrences of the cup at its paired places are one (`PairOnT.cupStep`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}

variable (Cat ws) in
/-- **Two occurrences standing at paired places of the target are chained** (see the head of the file). -/
def PairOnT (e : CExpr P.R.signature) (W : List (ℕ × Bool)) (Q : ℕ) (part : ℕ → Option ℕ) : Prop :=
  ∀ (TB TB' : OccBlock) (L : List (ℕ × Bool)) (w : ℕ × Bool) (R : List (ℕ × Bool)) (kd : ℕ × Bool)
    (L' : List (ℕ × Bool)) (w' : ℕ × Bool) (R' : List (ℕ × Bool)) (kd' : ℕ × Bool),
    TgtBlockAt (Cat := Cat) (ws := ws) e W Q TB L w R kd → TgtBlockAt (Cat := Cat) (ws := ws) e W Q TB' L' w' R' kd' →
    part (Cat.pLen ws L + Cat.occPos ws Q kd 0) = some (Cat.pLen ws L' + Cat.occPos ws Q kd' 0) →
    ChainX Cat ws e 0 Q TB TB'

theorem PairOnT.congr {e : CExpr P.R.signature} {W : List (ℕ × Bool)} {Q : ℕ} {part part' : ℕ → Option ℕ}
    (h : PairOnT Cat ws e W Q part) (hQ : 0 < Cat.qLen ws Q) (hp : ∀ k, k < Cat.pLen ws W → part k = part' k) :
    PairOnT Cat ws e W Q part' := fun TB TB' L w R kd L' w' R' kd' ht ht' hpart => by
  have hr := first_place_range (L := L) (R := R) ht.2.1 hQ
  rw [← ht.1] at hr
  exact h TB TB' L w R kd L' w' R' kd' ht ht' (by rw [hp _ hr.2]; exact hpart)

variable {x : CExpr P.R.signature} {A B : List (ℕ × Bool)} {y : ℕ × Bool}

theorem occPos0_flipK {Q : ℕ} {w : ℕ × Bool} {kd : ℕ × Bool} (h : kd ∈ portOccs (Cat.plusProgram ws) Q w)
    (hQ : 0 < Cat.qLen ws Q) : Cat.occPos ws Q (Cat.flipK ws Q w kd) 0 = Cat.plen ws w - 1 - Cat.occPos ws Q kd 0 := by
  have := occ_le Cat ws h
  obtain ⟨k, b⟩ := kd
  unfold PlusCatalogue.flipK PlusCatalogue.occPos
  cases b <;> simp at this ⊢ <;> omega

/-- **A target block after a placed cup** is an old one moved, at its place moved past the cup, or a block of the cup
at one of its two halves. -/
theorem tgtBlock_rep_cupStep {Q : ℕ} (hQ : 0 < Cat.qLen ws Q) (hR : TgtRunsAt Cat ws x (A ++ B)) :
    ∀ TB L w R kd, TgtBlockAt (Cat := Cat) (ws := ws) (.comp x (Cat.cupStepM ws A y B))
      (A ++ y :: dualP y :: B) Q TB L w R kd →
      (∃ TBx L₀ R₀, TgtBlockAt (Cat := Cat) (ws := ws) x (A ++ B) Q TBx L₀ w R₀ kd ∧
        ChainX Cat ws (.comp x (Cat.cupStepM ws A y B)) 0 Q TBx TB ∧
        Cat.pLen ws L + Cat.occPos ws Q kd 0 =
          cupShift (Cat.pLen ws A) (Cat.plen ws y) (Cat.pLen ws L₀ + Cat.occPos ws Q kd 0)) ∨
      ∃ kd₀ ∈ portOccs (Cat.plusProgram ws) Q y,
        TB = Cat.runBlock ws Q (leafCount x + leafCount (Cat.idPorts ws A), y, false) kd₀ ∧
        (Cat.pLen ws L + Cat.occPos ws Q kd 0 = Cat.pLen ws A + Cat.occPos ws Q kd₀ 0 ∨
          Cat.pLen ws L + Cat.occPos ws Q kd 0 =
            Cat.pLen ws A + 2 * Cat.plen ws y - 1 - Cat.occPos ws Q kd₀ 0) := by
  have hRn : TgtRunsAt Cat ws (.comp x (Cat.cupStepM ws A y B)) (A ++ y :: dualP y :: B) := tgtRunsAt_cupStep x A y B
  intro TB L w R kd ht
  have hW := ht.1
  have hk := ht.2.1
  obtain ⟨Rs, htg, hp, hl⟩ := hR
  -- an old target block at a split of the old ports, moved to the new target
  have moved : ∀ L₀ R₀, A ++ B = L₀ ++ w :: R₀ → (∀ L₁ R₁ TB', TgtBlockAt (Cat := Cat) (ws := ws)
      (.comp x (Cat.cupStepM ws A y B)) (A ++ y :: dualP y :: B) Q TB' L₁ w R₁ kd →
      ((∃ a, A = L₀ ++ w :: a) ∧ L₁ = L₀ ∨ ∃ L₂, L₀ = A ++ L₂ ∧ L₁ = A ++ y :: dualP y :: L₂) → L₁ = L) →
      ∃ TBx R₀', TgtBlockAt (Cat := Cat) (ws := ws) x (A ++ B) Q TBx L₀ w R₀' kd ∧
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
    exact ⟨_, _, htx, ChainX.of_chainO hc⟩
  rcases three_split (A := A) (M := [y, dualP y]) (B := B) (by simpa using hW) with ⟨a, ha⟩ | ⟨L', R', hL', hM'⟩ |
    ⟨L'', hL'', hB'⟩
  · -- in the ports before the cup
    obtain ⟨TBx, R₀', htx, hc⟩ := moved L (a ++ B) (by rw [ha]; simp) fun L₁ R₁ TB' _ hcase => by
      rcases hcase with ⟨-, h⟩ | ⟨L₂, h1, -⟩
      · exact h
      · exfalso
        have h2 := congrArg List.length h1
        have h3 := congrArg List.length ha
        simp at h2 h3; omega
    refine .inl ⟨TBx, L, R₀', htx, hc, ?_⟩
    have hlt := runOccPos_lt Cat ws Q hk hQ
    have e : Cat.pLen ws A = Cat.pLen ws L + Cat.plen ws w + Cat.pLen ws a := by
      rw [ha, pLen_append, pLen_cons]; omega
    unfold cupShift; rw [if_pos (by omega)]
  · -- at the cup
    cases L' with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hM'
      obtain ⟨rfl, -⟩ := hM'
      rw [List.append_nil] at hL'
      subst hL'
      exact .inr ⟨kd, hk, tgtBlock_eq hRn hQ ht (cupBlock_cupStep (x := x) (B := B) hk).1, .inl rfl⟩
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
        refine .inr ⟨_, hk₀, tgtBlock_eq hRn hQ ht hc, .inr ?_⟩
        have e1 := occPos0_flipK hk₀ hQ
        rw [hff] at e1
        have hlt := runOccPos_lt Cat ws Q hk₀ hQ
        rw [pLen_append, pLen_cons]
        simp only [PlusCatalogue.pLen, List.map_nil, List.sum_nil] at e1 ⊢
        omega
      | cons _ _ => simp at hM'
  · -- in the ports after the cup
    obtain ⟨TBx, R₀', htx, hc⟩ := moved (A ++ L'') R (by rw [hB']; simp) fun L₁ R₁ TB' _ hcase => by
      rcases hcase with ⟨⟨a, ha⟩, -⟩ | ⟨L₂, h1, h2⟩
      · exfalso
        have h3 := congrArg List.length ha
        simp at h3
      · have : L₂ = L'' := by simpa using h1.symm
        subst this
        rw [h2, hL'']; simp
    refine .inl ⟨TBx, A ++ L'', R₀', htx, hc, ?_⟩
    have e : Cat.pLen ws L = Cat.pLen ws A + 2 * Cat.plen ws y + Cat.pLen ws L'' := by
      rw [hL'', pLen_append, pLen_append, pLen_cons, pLen_cons, plen_dualP]
      simp [PlusCatalogue.pLen]; omega
    unfold cupShift
    rw [if_neg (by rw [pLen_append]; omega), e, pLen_append]
    omega

/-- **Through a placed cup** (see the head of the file). -/
theorem PairOnT.cupStep {Q : ℕ} (hQ : 0 < Cat.qLen ws Q) (hR : TgtRunsAt Cat ws x (A ++ B)) {part : ℕ → Option ℕ}
    (h : PairOnT Cat ws x (A ++ B) Q part) :
    PairOnT Cat ws (.comp x (Cat.cupStepM ws A y B)) (A ++ y :: dualP y :: B) Q
      (cupPart (Cat.pLen ws A) (Cat.plen ws y) part) := by
  intro TB TB' L w R kd L' w' R' kd' ht ht' hpart
  have hshift : ∀ k, cupPart (Cat.pLen ws A) (Cat.plen ws y) part (cupShift (Cat.pLen ws A) (Cat.plen ws y) k) =
      (part k).map (cupShift (Cat.pLen ws A) (Cat.plen ws y)) := fun k => by
    unfold cupPart cupShift
    by_cases hk : k < (Cat.pLen ws A)
    · simp [hk]
    · rw [if_neg hk, if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel]
  have hcup_r : ∀ k, cupShift (Cat.pLen ws A) (Cat.plen ws y) k < (Cat.pLen ws A) ∨
      (Cat.pLen ws A) + 2 * (Cat.plen ws y) ≤ cupShift (Cat.pLen ws A) (Cat.plen ws y) k := fun k => by
    unfold cupShift; split <;> omega
  have hinj : ∀ k k', cupShift (Cat.pLen ws A) (Cat.plen ws y) k = cupShift (Cat.pLen ws A) (Cat.plen ws y) k' → k = k' := fun k k' h' => by
    unfold cupShift at h'; split at h' <;> split at h' <;> omega
  rcases tgtBlock_rep_cupStep hQ hR TB L w R kd ht with ⟨TBx, L₀, R₀, htx, hc, hJ⟩ | ⟨kd₀, hk₀, rfl, hJ⟩ <;>
    rcases tgtBlock_rep_cupStep hQ hR TB' L' w' R' kd' ht' with ⟨TBx', L₀', R₀', htx', hc', hJ'⟩ |
      ⟨kd₀', hk₀', rfl, hJ'⟩
  · rw [hJ, hJ', hshift] at hpart
    obtain ⟨k'', hk'', he⟩ := Option.map_eq_some_iff.mp hpart
    rw [hinj _ _ he] at hk''
    exact (Relation.EqvGen.symm _ _ hc).trans _ _ _
      ((ChainX.comp_left (h _ _ _ _ _ _ _ _ _ _ htx htx' hk'')).trans _ _ _ hc')
  · exfalso
    rw [hJ, hshift] at hpart
    obtain ⟨k'', -, he⟩ := Option.map_eq_some_iff.mp hpart
    have hl0 := runOccPos_lt Cat ws Q hk₀' hQ
    have := hcup_r k''
    rcases hJ' with e | e <;> omega
  · exfalso
    have hl0 := runOccPos_lt Cat ws Q hk₀ hQ
    have hmid : cupPart (Cat.pLen ws A) (Cat.plen ws y) part (Cat.pLen ws L + Cat.occPos ws Q kd 0) =
        some (2 * (Cat.pLen ws A) + 2 * (Cat.plen ws y) - 1 - (Cat.pLen ws L + Cat.occPos ws Q kd 0)) := by
      unfold cupPart
      rcases hJ with e | e <;> rw [if_neg (by omega), if_pos (by omega)]
    rw [hmid, hJ'] at hpart
    have := hcup_r (Cat.pLen ws L₀' + Cat.occPos ws Q kd' 0)
    simp only [Option.some.injEq] at hpart
    rcases hJ with e | e <;> omega
  · have hl0 := runOccPos_lt Cat ws Q hk₀ hQ
    have hl0' := runOccPos_lt Cat ws Q hk₀' hQ
    have hmid : cupPart (Cat.pLen ws A) (Cat.plen ws y) part (Cat.pLen ws L + Cat.occPos ws Q kd 0) =
        some (2 * (Cat.pLen ws A) + 2 * (Cat.plen ws y) - 1 - (Cat.pLen ws L + Cat.occPos ws Q kd 0)) := by
      unfold cupPart
      rcases hJ with e | e <;> rw [if_neg (by omega), if_pos (by omega)]
    rw [hmid] at hpart
    simp only [Option.some.injEq] at hpart
    have hpos : Cat.occPos ws Q kd₀ 0 = Cat.occPos ws Q kd₀' 0 := by
      rcases hJ with e | e <;> rcases hJ' with e' | e' <;> omega
    have := portOccs_eq_of_occPos (ws := Cat.plusProgram ws) hQ hk₀ hk₀' (by
      simpa [PlusCatalogue.occPos, PlusCatalogue.qLen, occPos] using hpos)
    rw [this]
    exact Relation.EqvGen.refl _

/-- **Cups placed along a script**: the pairing of the target places follows the script (`CupBuild`). -/
theorem PairOnT.cupChain {Q : ℕ} (hQ : 0 < Cat.qLen ws Q) {w w' : Word} {p p' : ℕ → Option ℕ}
    {s : List (ℕ × ℕ × Bool)} (hB : CupBuild Cat ws w p s w' p') :
    ∀ {l : List (ℕ × ℕ)} {x y : CExpr P.R.signature} {t t' : List Item},
      CupChainE Cat ws l (x, t) (y, t') →
      List.Forall₂ (fun (a : ℕ × ℕ) (b : ℕ × ℕ × Bool) =>
        a.1 = b.1 ∧ a.2 < ws.length ∧ ws.word a.2 = WordNode.dualWord (crossWord ws b.2.1 b.2.2)) l s →
      itemsWord ws t = w → (∀ it ∈ t, it.InProgram ws) → TgtRunsAt Cat ws x (Cat.ports ws t) →
      PairOnT Cat ws x (Cat.ports ws t) Q p → PairOnT Cat ws y (Cat.ports ws t') Q p' := by
  induction hB with
  | @nil w p p' h =>
    intro l x y t t' hc hf hw hin _ hx
    cases hf
    cases hc
    refine hx.congr hQ fun k hk => h k ?_
    have e := portsLenT_items (Cat := Cat) (ws := ws) t hin
    rw [hw] at e
    rw [← e]; exact hk
  | @cons w w' p p' k q inv s hk _ ih =>
    intro l x y t t' hc hf hw hin hR hx
    cases hf with
    | @cons a b l' s' hab hf' =>
      obtain ⟨k', q'⟩ := a
      obtain ⟨h1, hq, hwq⟩ := hab
      simp only at h1 hq hwq
      subst h1
      cases hc with
      | @cons _ _ c₁ c₂ _ _ _ _ hsplit hr =>
        have ht := splitItems_append (ws := ws) k' t c₁ c₂ hsplit
        have hl1 := length_itemsWord_split (ws := ws) k' t c₁ c₂ hsplit
        have hw12 : itemsWord ws c₁ ++ itemsWord ws c₂ = w := by
          rw [← hw, ht]; simp [itemsWord, List.flatMap_append]
        have htake : w.take k' = itemsWord ws c₁ := by rw [← hw12, ← hl1, List.take_left]
        have hdrop : w.drop k' = itemsWord ws c₂ := by rw [← hw12, ← hl1, List.drop_left]
        have hin1 : ∀ it ∈ c₁, it.InProgram ws := fun it h => hin it (by rw [ht]; exact List.mem_append_left _ h)
        have hin2 : ∀ it ∈ c₂, it.InProgram ws := fun it h => hin it (by rw [ht]; exact List.mem_append_right _ h)
        have hin' : ∀ it ∈ c₁ ++ [Item.node q' false, Item.node q' true] ++ c₂, it.InProgram ws := by
          intro it h
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with (h | rfl | rfl) | h
          · exact hin1 it h
          · exact hq
          · exact hq
          · exact hin2 it h
        have hlam : lamW Cat (WordNode.dualWord (crossWord ws q inv)) =
            (portWordAt (Cat.plusProgram ws) (Cat.flatAddr ws q', false)).length := by
          show _ = Cat.bLam ws q'
          rw [bLam_eq_flat Cat hq, hwq]; rfl
        have hports : Cat.ports ws t = Cat.ports ws c₁ ++ Cat.ports ws c₂ := by
          rw [ht]; simp [PlusCatalogue.ports]
        have e' : Cat.ports ws (c₁ ++ [Item.node q' false, Item.node q' true] ++ c₂) =
            Cat.ports ws c₁ ++ (Cat.flatAddr ws q', false) :: dualP (Cat.flatAddr ws q', false) :: Cat.ports ws c₂ := by
          simp [PlusCatalogue.ports, PlusCatalogue.itemPorts, dualP]
        rw [hports] at hR hx
        have hnew := PairOnT.cupStep (y := (Cat.flatAddr ws q', false)) hQ hR hx
        have ep1 : Cat.pLen ws (Cat.ports ws c₁) = lamW Cat (w.take k') := by
          rw [htake, ← portsLenT_items c₁ hin1]; rfl
        have ep2 : Cat.plen ws (Cat.flatAddr ws q', false) = lamW Cat (WordNode.dualWord (crossWord ws q inv)) := by
          rw [hlam]; rfl
        rw [ep1, ep2] at hnew
        refine ih hr hf' ?_ hin' (by rw [e']; exact tgtRunsAt_cupStep x _ _ _) (by rw [e']; exact hnew)
        simp only [itemsWord, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          Item.word, hwq, slCupWord, dualWord_dualWord] at htake hdrop ⊢
        rw [htake, hdrop]

end SymPlGH.Paper.Section14Record
