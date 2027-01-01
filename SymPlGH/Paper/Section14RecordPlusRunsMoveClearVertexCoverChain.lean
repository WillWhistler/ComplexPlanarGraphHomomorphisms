module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveCupChainOcc
public import SymPlGH.Paper.Section14RecordPlusRunsMoveCupTrace
public import SymPlGH.Paper.Section14RecordPlusRunsMoveCupChainLengths

/-!
# The ports of a target along a chain of placed cups (Theorem 14.10, Lemma 14.40, the cover of the faces)

Cups placed one after the other on an expression `x` whose target has the ports `P₀`, each between two parts `A`,
`B` of the ports of the target before it, insert the ports `y` and its dual there. Along the chain
(`CupCover`): the target has as many letters as its ports; every port of the target is an old port, whose letters
trace (`PlusCatalogue.traceR`) to the letters of that port in the target of `x`, and an occurrence standing at the
target of `x` in that port stands at the new target in it; or every occurrence in it stands at the new target (a port
of a cup, `cupBlock_cupStep`). A placed cup keeps this (`CupCover.cons`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}

/-- The four places of a port among the ports with a cup inserted. -/
theorem cv_split_cup {α : Type} {A B L R : List α} {y z w : α} (h : A ++ y :: z :: B = L ++ w :: R) :
    (∃ a, A = L ++ w :: a ∧ R = a ++ y :: z :: B) ∨ (L = A ∧ w = y ∧ R = z :: B) ∨
      (L = A ++ [y] ∧ w = z ∧ R = B) ∨ ∃ L₂, L = A ++ y :: z :: L₂ ∧ B = L₂ ++ w :: R := by
  rcases List.append_eq_append_iff.mp h with ⟨a', hL, hB⟩ | ⟨c', hA, hR⟩
  · rcases a' with _ | ⟨a₁, _ | ⟨a₂, as⟩⟩
    · simp only [List.nil_append, List.cons.injEq] at hB
      obtain ⟨h1, h2⟩ := hB
      exact Or.inr (Or.inl ⟨by simpa using hL, h1.symm, h2.symm⟩)
    · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hB
      obtain ⟨h1, h2, h3⟩ := hB
      exact Or.inr (Or.inr (Or.inl ⟨by rw [hL, h1], h2.symm, h3.symm⟩))
    · simp only [List.cons_append, List.cons.injEq] at hB
      obtain ⟨h1, h2, h3⟩ := hB
      exact Or.inr (Or.inr (Or.inr ⟨as, by rw [hL, h1, h2], h3⟩))
  · rcases c' with _ | ⟨c₀, cs⟩
    · simp only [List.nil_append, List.cons.injEq] at hR
      obtain ⟨h1, h2⟩ := hR
      exact Or.inr (Or.inl ⟨by simpa using hA.symm, h1, h2⟩)
    · simp only [List.cons_append, List.cons.injEq] at hR
      obtain ⟨h1, h2⟩ := hR
      exact Or.inl ⟨cs, by rw [hA, h1], h2⟩

variable (Cat ws) in
/-- **The target of an expression with placed cups, traced** to the letters of the original expression or of the
cups. -/
def cvTT (x : CExpr P.R.signature) (ss : List PlusCatalogue.CupData) : List ((ℕ × ℕ) ⊕ (ℕ × ℕ)) :=
  (runTgt (Cat.plusProgram ws) (Cat.cupChainR ws x ss) 0).map fun vb => Cat.traceR ws (Cat.plusProgram ws) x ss vb.1

variable (Cat ws) in
/-- **The ports of the target along a chain of placed cups** (see the head of the file): `x` with the target on the
ports `P₀`, the cups `ss` (the last placed first), the ports `Ps` after them; the letter `j₀` of the target of `x`
has its place `θ j₀` in the new target, where the new letter traces to it, and every other place of the new target
traces to a letter of a cup. -/
structure CupCoverAt (x : CExpr P.R.signature) (P₀ : List (ℕ × Bool)) (ss : List PlusCatalogue.CupData)
    (Ps : List (ℕ × Bool)) (θ : ℕ → ℕ) : Prop where
  len : (runTgt (Cat.plusProgram ws) (Cat.cupChainR ws x ss) 0).length = Cat.pLen ws Ps
  mono : StrictMono θ
  inl : ∀ j₀ < (runTgt (Cat.plusProgram ws) x 0).length, ∃ vb₀, (runTgt (Cat.plusProgram ws) x 0)[j₀]? = some vb₀ ∧
    (cvTT Cat ws x ss)[θ j₀]? = some (.inl vb₀.1)
  inr : ∀ j < (cvTT Cat ws x ss).length, (∀ j₀ < (runTgt (Cat.plusProgram ws) x 0).length, θ j₀ ≠ j) →
    ∃ u, (cvTT Cat ws x ss)[j]? = some (.inr u)
  port : ∀ L w R, Ps = L ++ w :: R →
    (∃ L₀ R₀, P₀ = L₀ ++ w :: R₀ ∧ (∀ i < Cat.plen ws w, θ (Cat.pLen ws L₀ + i) = Cat.pLen ws L + i) ∧
      ∀ Q TB kd, TgtBlockAt (Cat := Cat) (ws := ws) x P₀ Q TB L₀ w R₀ kd →
        ∃ TB', TgtBlockAt (Cat := Cat) (ws := ws) (Cat.cupChainR ws x ss) Ps Q TB' L w R kd) ∨
    ∀ Q kd, kd ∈ portOccs (Cat.plusProgram ws) Q w →
      ∃ TB, TgtBlockAt (Cat := Cat) (ws := ws) (Cat.cupChainR ws x ss) Ps Q TB L w R kd

variable (Cat ws) in
/-- The ports of the target along a chain of placed cups, for some places of the old letters. -/
def CupCover (x : CExpr P.R.signature) (P₀ : List (ℕ × Bool)) (ss : List PlusCatalogue.CupData)
    (Ps : List (ℕ × Bool)) : Prop :=
  ∃ θ, CupCoverAt Cat ws x P₀ ss Ps θ

theorem cvTT_length (x : CExpr P.R.signature) (ss : List PlusCatalogue.CupData) :
    (cvTT Cat ws x ss).length = (runTgt (Cat.plusProgram ws) (Cat.cupChainR ws x ss) 0).length := by
  unfold cvTT; rw [List.length_map]

/-- **No cup placed**: the ports of the target of `x`. -/
theorem CupCover.nil {x : CExpr P.R.signature} {P₀ : List (ℕ × Bool)}
    (hlen : (runTgt (Cat.plusProgram ws) x 0).length = Cat.pLen ws P₀) : CupCover Cat ws x P₀ [] P₀ := by
  refine ⟨id, hlen, strictMono_id, fun j₀ hj => ?_, fun j hj hn => ?_,
    fun L w R h => Or.inl ⟨L, R, h, fun i _ => ?_, fun Q TB kd ht => ⟨TB, ht⟩⟩⟩
  · have hvb := List.getElem?_eq_getElem hj
    refine ⟨_, hvb, ?_⟩
    unfold cvTT
    rw [List.getElem?_map]
    show Option.map _ (runTgt _ x 0)[j₀]? = _
    rw [hvb]; rfl
  · rw [cvTT_length] at hj
    exact absurd rfl (hn j hj)
  · rfl

/-- An occurrence at the target before a placed cup stands at the target after it, at the place of its port. -/
theorem cv_tgtBlock_step {x : CExpr P.R.signature} {A B : List (ℕ × Bool)} {y : ℕ × Bool} {Q : ℕ} {TB : OccBlock}
    {L₁ R₁ : List (ℕ × Bool)} {w : ℕ × Bool} {kd : ℕ × Bool}
    (ht : TgtBlockAt (Cat := Cat) (ws := ws) x (A ++ B) Q TB L₁ w R₁ kd) {L R : List (ℕ × Bool)}
    (hP : A ++ y :: dualP y :: B = L ++ w :: R)
    (hL : (∃ a, A = L₁ ++ w :: a ∧ L = L₁) ∨ ∃ L₂, L₁ = A ++ L₂ ∧ L = A ++ y :: dualP y :: L₂) :
    ∃ TB', TgtBlockAt (Cat := Cat) (ws := ws) (.comp x (Cat.cupStepM ws A y B)) (A ++ y :: dualP y :: B) Q TB'
      L w R kd := by
  obtain ⟨TB', L', R', ht', -, hc⟩ := tgtBlock_cupStep (y := y) ht
  have hL' : L' = L := by
    rcases hc with ⟨⟨a, ha⟩, rfl⟩ | ⟨L₂, h₁, rfl⟩ <;> rcases hL with ⟨a', ha', rfl⟩ | ⟨L₂', h₁', rfl⟩
    · rfl
    · exfalso; rw [h₁'] at ha; have := congrArg List.length ha; simp at this
    · exfalso; rw [h₁] at ha'; have := congrArg List.length ha'; simp at this
    · rw [h₁] at h₁'; rw [List.append_cancel_left h₁']
  subst hL'
  have hR : R' = R := by
    have h := ht'.1
    rw [hP] at h
    exact (List.cons.inj (List.append_cancel_left h)).2.symm
  subst hR
  exact ⟨TB', ht'⟩

theorem cv_dualP_dualP (y : ℕ × Bool) : dualP (dualP y) = y := by
  obtain ⟨a, b⟩ := y; simp [dualP]

/-- The place of an old letter after a cup inserted at the letter `a`, of `m` letters. -/
def cvShift (a m v : ℕ) : ℕ := if v < a then v else v + m

theorem cvShift_strictMono (a m : ℕ) : StrictMono (cvShift a m) := by
  intro u v h
  unfold cvShift
  split_ifs <;> omega

/-- **A placed cup keeps the ports of the target along the chain.** -/
theorem CupCover.cons {x : CExpr P.R.signature} {P₀ : List (ℕ × Bool)} {ss : List PlusCatalogue.CupData}
    {A B : List (ℕ × Bool)} (y : ℕ × Bool) (h : CupCover Cat ws x P₀ ss (A ++ B)) :
    CupCover Cat ws x P₀ ((A, y, B) :: ss) (A ++ y :: dualP y :: B) := by
  obtain ⟨θ, h⟩ := h
  set W := Cat.plusProgram ws with hW
  set X := Cat.cupChainR ws x ss with hX
  have hIA : (runTgt W (Cat.idPorts ws A) (leafCount X)).length = Cat.pLen ws A :=
    PlusCatalogue.length_runTgt_idPorts A _
  have hIB : (runTgt W (Cat.idPorts ws B) (leafCount X + leafCount (Cat.idPorts ws A) + 1)).length =
      Cat.pLen ws B := PlusCatalogue.length_runTgt_idPorts B _
  have hcl : (Cat.cupLetters ws W X (A, y, B)).length = Cat.plen ws y + Cat.plen ws y := by
    simp [PlusCatalogue.cupLetters, lettersAt, PlusCatalogue.plen, hW]
  have hTl : (runTgt W X 0).length = Cat.pLen ws A + Cat.pLen ws B := by
    rw [h.len, pLen_append]
  have hlen : (runTgt W (Cat.idPorts ws (A, y, B).1) (leafCount (Cat.cupChainR ws x ss))).length +
      (runTgt W (Cat.idPorts ws (A, y, B).2.2)
        (leafCount (Cat.cupChainR ws x ss) + leafCount (Cat.idPorts ws (A, y, B).1) + 1)).length =
      (runTgt W (Cat.cupChainR ws x ss) 0).length := by
    show (runTgt W (Cat.idPorts ws A) (leafCount X)).length +
      (runTgt W (Cat.idPorts ws B) (leafCount X + leafCount (Cat.idPorts ws A) + 1)).length = (runTgt W X 0).length
    rw [hIA, hIB, hTl]
  set cups := (Cat.cupLetters ws W X (A, y, B)).map
    (fun vb : (ℕ × ℕ) × Bool => (Sum.inr vb.1 : (ℕ × ℕ) ⊕ (ℕ × ℕ))) with hcups
  have hTT : cvTT Cat ws x ((A, y, B) :: ss) =
      ((cvTT Cat ws x ss).take (Cat.pLen ws A) ++ cups) ++ (cvTT Cat ws x ss).drop (Cat.pLen ws A) := by
    unfold cvTT
    rw [PlusCatalogue.traceR_runTgt_cons W x ss (A, y, B) hlen, ← List.map_take, ← List.map_drop]
    show _ = ((List.map _ (List.take (Cat.pLen ws A) (runTgt W X 0))) ++ _) ++ _
    rw [← hIA]
  have hTTl : (cvTT Cat ws x ss).length = Cat.pLen ws A + Cat.pLen ws B := by
    rw [cvTT_length]; exact hTl
  have hcupl : cups.length = Cat.plen ws y + Cat.plen ws y := by rw [hcups, List.length_map, hcl]
  have hl12 : ((cvTT Cat ws x ss).take (Cat.pLen ws A) ++ cups).length =
      Cat.pLen ws A + (Cat.plen ws y + Cat.plen ws y) := by
    simp only [List.length_append, List.length_take, hTTl, hcupl]; omega
  have hTT'l : (cvTT Cat ws x ((A, y, B) :: ss)).length =
      Cat.pLen ws A + Cat.pLen ws B + (Cat.plen ws y + Cat.plen ws y) := by
    rw [hTT, List.length_append, hl12, List.length_drop, hTTl]; omega
  have hpl : ∀ L₂ : List (ℕ × Bool), Cat.pLen ws (A ++ y :: dualP y :: L₂) =
      Cat.pLen ws A + (Cat.plen ws y + Cat.plen ws y) + Cat.pLen ws L₂ := by
    intro L₂; rw [pLen_append, pLen_cons, pLen_cons, plen_dualP]; omega
  set m := Cat.plen ws y + Cat.plen ws y with hm
  -- the old letters at their shifted places
  have hshift : ∀ v < (cvTT Cat ws x ss).length,
      (cvTT Cat ws x ((A, y, B) :: ss))[cvShift (Cat.pLen ws A) m v]? = (cvTT Cat ws x ss)[v]? := by
    intro v hv
    unfold cvShift
    rw [hTT]
    split
    · next hva =>
      rw [List.append_assoc, List.getElem?_append_left (by simp [List.length_take, hTTl]; omega),
        List.getElem?_take_of_lt hva]
    · next hva =>
      rw [List.getElem?_append_right (by omega), hl12, List.getElem?_drop]
      congr 1; omega
  refine ⟨fun v => cvShift (Cat.pLen ws A) m (θ v), ?_, (cvShift_strictMono _ _).comp h.mono,
    fun j₀ hj₀ => ?_, fun j hj hn => ?_, fun L w R hP => ?_⟩
  · rw [PlusCatalogue.runTgt_cupChainR_cons W x ss (A, y, B)]
    simp only [List.length_append]
    show (runTgt W (Cat.idPorts ws A) (leafCount X)).length + (Cat.cupLetters ws W X (A, y, B)).length +
      (runTgt W (Cat.idPorts ws B) (leafCount X + leafCount (Cat.idPorts ws A) + 1)).length = _
    rw [hIA, hcl, hIB, hpl B]
  · obtain ⟨vb₀, h1, h2⟩ := h.inl j₀ hj₀
    refine ⟨vb₀, h1, ?_⟩
    have hlt : θ j₀ < (cvTT Cat ws x ss).length := by
      by_contra hc; rw [List.getElem?_eq_none (by omega)] at h2; cases h2
    show (cvTT Cat ws x ((A, y, B) :: ss))[cvShift (Cat.pLen ws A) m (θ j₀)]? = _
    rw [hshift _ hlt, h2]
  · rw [hTT'l] at hj
    by_cases hc : Cat.pLen ws A ≤ j ∧ j < Cat.pLen ws A + m
    · refine ⟨((Cat.cupLetters ws W X (A, y, B))[j - Cat.pLen ws A]'(by rw [hcl]; omega)).1, ?_⟩
      rw [hTT, List.append_assoc, List.getElem?_append_right (by simp [List.length_take, hTTl]; omega)]
      simp only [List.length_take, hTTl, Nat.min_eq_left (Nat.le_add_right _ _)]
      rw [List.getElem?_append_left (by rw [hcupl]; omega), hcups, List.getElem?_map,
        List.getElem?_eq_getElem (by rw [hcl]; omega)]
      rfl
    · -- an old place
      have hv : ∃ v, v < (cvTT Cat ws x ss).length ∧ cvShift (Cat.pLen ws A) m v = j := by
        by_cases hja : j < Cat.pLen ws A
        · exact ⟨j, by rw [hTTl]; omega, by unfold cvShift; simp [hja]⟩
        · exact ⟨j - m, by rw [hTTl]; omega, by unfold cvShift; simp only [show ¬ j - m < Cat.pLen ws A by omega, ite_false]; omega⟩
      obtain ⟨v, hvl, rfl⟩ := hv
      rw [hshift v hvl]
      exact h.inr v hvl fun j₀ hj₀ e => hn j₀ hj₀ (by show cvShift _ _ (θ j₀) = _; rw [e])
  · have hsA : ∀ v, v < Cat.pLen ws A → cvShift (Cat.pLen ws A) m v = v := fun v hv => by
      unfold cvShift; simp [hv]
    have hsB : ∀ v, Cat.pLen ws A ≤ v → cvShift (Cat.pLen ws A) m v = v + m := fun v hv => by
      unfold cvShift; simp [show ¬ v < Cat.pLen ws A by omega]
    rcases cv_split_cup hP with ⟨a, hA, hR⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨L₂, hL, hB⟩
    · -- a port before the cup
      have hP' : A ++ B = L ++ w :: (a ++ B) := by rw [hA]; simp
      rcases h.port L w (a ++ B) hP' with ⟨L₀, R₀, hP₀, hpos, hblk⟩ | hcup
      · refine Or.inl ⟨L₀, R₀, hP₀, fun i hi => ?_, fun Q TB kd ht => ?_⟩
        · have hj : Cat.pLen ws L + i < Cat.pLen ws A := by
            rw [hA, pLen_append, pLen_cons]; omega
          show cvShift _ _ (θ _) = _
          rw [hpos i hi, hsA _ hj]
        · obtain ⟨TB', ht'⟩ := hblk Q TB kd ht
          exact cv_tgtBlock_step ht' hP (Or.inl ⟨a, hA, rfl⟩)
      · refine Or.inr fun Q kd hk => ?_
        obtain ⟨TB, ht⟩ := hcup Q kd hk
        exact cv_tgtBlock_step ht hP (Or.inl ⟨a, hA, rfl⟩)
    · -- the first half of the cup
      subst L; subst w; subst R
      exact Or.inr fun Q kd hk => ⟨_, (cupBlock_cupStep (x := X) (A := A) (B := B) hk).1⟩
    · -- the second half of the cup
      subst L; subst w; subst R
      refine Or.inr fun Q kd hk => ?_
      have hk₀ := flipK_mem Cat ws hk
      rw [cv_dualP_dualP] at hk₀
      have e := flipK_flipK Cat ws hk
      rw [cv_dualP_dualP] at e
      have h2 := (cupBlock_cupStep (x := X) (A := A) (B := B) hk₀).2
      rw [e] at h2
      exact ⟨_, h2⟩
    · -- a port after the cup
      have hP' : A ++ B = (A ++ L₂) ++ w :: R := by rw [hB, List.append_assoc]
      rcases h.port (A ++ L₂) w R hP' with ⟨L₀, R₀, hP₀, hpos, hblk⟩ | hcup
      · refine Or.inl ⟨L₀, R₀, hP₀, fun i hi => ?_, fun Q TB kd ht => ?_⟩
        · show cvShift _ _ (θ _) = _
          rw [hpos i hi, hsB _ (by rw [pLen_append]; omega), hL, hpl, pLen_append]; omega
        · obtain ⟨TB', ht'⟩ := hblk Q TB kd ht
          exact cv_tgtBlock_step ht' hP (Or.inr ⟨L₂, rfl, hL⟩)
      · refine Or.inr fun Q kd hk => ?_
        obtain ⟨TB, ht⟩ := hcup Q kd hk
        exact cv_tgtBlock_step ht hP (Or.inr ⟨L₂, rfl, hL⟩)

end SymPlGH.Paper.Section14Record
