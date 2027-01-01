module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenStripPassP
public import SymPlGH.Evaluation.Odd.Record.Even.EvenIslandWeight
public import SymPlGH.Evaluation.Odd.Record.Even.EvenStripMemoL

/-!
# The stored values at the lifts by one pass over the decorated program

Lemma 14.37 (for every node of the decorated word the effect on a normalised incoming direction is stored,
memoised by node, true block, finite data at its ends, orientation and accumulated member of `G`; at the lifts of the
letters the block map, cup or strip update is cached by decorated address, orientation, right lift, endpoint data and
accumulated slot permutation).

The stored values at the lifts along a node (`stripMemoL`) are computed for all nodes by one pass in the order of the
program, as the stored values over the datum (`stripTabs`). The tables of a node hold its inner ports with the
permutations of its far word and of its reversed dual word (the inner ports at the ports `π × H × H` with the steps
`stripLiftStep`, read by the port tables of the pass over the datum, `portStep`), and its stored values at every key of
orientation, accumulated members, port, left lift of the output of the child, right lift, label, twist and column
(`nodeTabL`). A concatenation reads, at the tables of the nodes it refers to, the inner port of its outer part and the
permutations of the far word of its inner part and of the dual word of its outer part (`valStepL`). When the list of
ports is closed under the next ports, the tables of the pass give the inner ports, the lifts and the stored values at
every node (`stripPassL_correct`). The stored values at the lifts weigh at most the bound of one letter plus the node
(`storedW_stripMemoL_le_index`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (DecoProgram DecoNode DecoLetter DecoWord Letter)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}

namespace EvenProg

/-! ## The weight of the stored values at the lifts -/

section WeightL

variable {P : ProbeTables M hsize Λ val} {LB : LedgerOps Λ} {PD : DecoProgram} {D : DecoReading R} {α π : Type}
  {nextPort : α → π → π} {wl : Letter → α} {R₀ : RecordDatum L} {far dualL : α → π → Fin R₀.letters}
  {portW : π → List (Fin R₀.letters)} {H : Type} [Group H] {readers : Fin R₀.letters → ℕ}
  {lift : Fin R₀.letters → H}
  {sF sD : (Σ a : Fin R.letters, Fin (R.readerCount a)) → (Σ b : Fin R₀.letters, Fin (readers b))}
  {gateEL : α → π → H → R.Perms → H → P.LEntry}
  {idEL : (Σ b : Fin R₀.letters, Fin (readers b)) → R.Perms → H → H → Fin M.blocks → P.Entry} {tC : R.Perms}

/-- **The stored value of one letter at the lifts weighs at most `letterW`**, when the gates weigh at most `WG` and the
identities of one letter at most `WI`. -/
theorem storedW_letterValL {WG WI : ℕ} (hG : ∀ a Q ρ h s, P.plw LB.wt (gateEL a Q ρ h s) ≤ WG)
    (hI : ∀ x t lam ρ c, P.pew LB.wt (idEL x t lam ρ c) ≤ WI) (a : α) (Q : π)
    (f d : Σ b : Fin R₀.letters, Fin (readers b)) (lam ρ : H) (h : R.Perms) (s : H) (c : Fin M.blocks) :
    storedW P LB (letterValL dualL nextPort portW lift P gateEL idEL tC a Q f d lam ρ h s c) ≤
      letterW P LB WG WI := by
  set μ := lam⁻¹ * leftLift lift (portW (nextPort a Q) ++ [dualL a Q]) ρ
  have hg := hG a Q ρ h s
  have hf : P.pcw LB (fun c₂ => idEL f tC μ lam c₂) ≤ WI := ProbeTables.pcw_le fun c₂ => hI f tC μ lam c₂
  have hk : ∀ e : P.Entry, P.pew LB.wt e ≤ max WI (LB.wt 1) →
      P.pew LB.wt (P.compE (gateEL a Q ρ h s) (P.tensE (fun c₂ => idEL f tC μ lam c₂) e)) ≤ letterW P LB WG WI := by
    intro e he
    have h1 := ProbeTables.pew_tensE (LB := LB) (fun c₂ => idEL f tC μ lam c₂) e
    have h2 := ProbeTables.pew_compE (LB := LB) (gateEL a Q ρ h s) (P.tensE (fun c₂ => idEL f tC μ lam c₂) e)
    unfold letterW
    omega
  have hk2 : ∀ e : P.Entry, P.pew LB.wt e ≤ LB.wt 1 → ∀ (g₂ : Λ) (r' : Fin P.n), LB.wt g₂ ≤ WI →
      P.pew LB.wt (P.compE (gateEL a Q ρ h s) (P.tensE (fun c₂ => idEL f tC μ lam c₂)
        (P.tensE (fun _ => e) (some (some (g₂, r')))))) ≤ letterW P LB WG WI := by
    intro e he g₂ r' hg₂
    have h0 := ProbeTables.pew_tensE (LB := LB) (fun _ => e) (some (some (g₂, r')))
    have h0' := ProbeTables.pcw_const (LB := LB) e
    have h0'' : P.pew LB.wt (some (some (g₂, r'))) = LB.wt g₂ := rfl
    have h1 := ProbeTables.pew_tensE (LB := LB) (fun c₂ => idEL f tC μ lam c₂)
      (P.tensE (fun _ => e) (some (some (g₂, r'))))
    have h2 := ProbeTables.pew_compE (LB := LB) (gateEL a Q ρ h s)
      (P.tensE (fun c₂ => idEL f tC μ lam c₂) (P.tensE (fun _ => e) (some (some (g₂, r')))))
    unfold letterW
    omega
  unfold letterValL
  rcases hd : idEL d 1 1 ρ c with _ | _ | ⟨g₂, r'⟩
  · dsimp only
    have h0 : P.pew LB.wt (none : P.Entry) ≤ max WI (LB.wt 1) := Nat.zero_le _
    exact storedW_le (hk _ h0) (hk _ h0) fun _ => hk _ h0
  · dsimp only
    have h0 : P.pew LB.wt (some none : P.Entry) ≤ max WI (LB.wt 1) := Nat.zero_le _
    exact storedW_le (hk _ h0) (hk _ h0) fun _ => hk _ h0
  · dsimp only
    have hg₂ : LB.wt g₂ ≤ WI := by
      have := hI d 1 1 ρ c
      rw [hd] at this
      exact this
    exact storedW_le (hk2 none (Nat.zero_le _) g₂ r' hg₂) (hk2 (some none) (Nat.zero_le _) g₂ r' hg₂)
      fun r => hk2 (some (some (1, r))) le_rfl g₂ r' hg₂

/-- **The stored value at the lifts of a node weighs at most the letter bound plus the node**: a concatenation adds one
to the weights of its parts, which are earlier nodes. -/
theorem storedW_stripMemoL_le_index {WG WI : ℕ} (hG : ∀ a Q ρ h s, P.plw LB.wt (gateEL a Q ρ h s) ≤ WG)
    (hI : ∀ x t lam ρ c, P.pew LB.wt (idEL x t lam ρ c) ≤ WI) :
    ∀ (j : ℕ) (b : Bool) (g g' : R.Perms) (Q : π) (lam ρ : H) (h : R.Perms) (s : H) (c : Fin M.blocks),
      storedW P LB (stripMemoL P PD D nextPort wl far dualL portW lift sF sD gateEL idEL tC j b g g' Q lam ρ h s c) ≤
        letterW P LB WG WI + j := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro b g g' Q lam ρ h s c
  have hid : storedW P LB (idVal P c) ≤ letterW P LB WG WI + j :=
    le_trans (storedW_idVal c) (le_trans (wt_one_le_letterW WG WI) (Nat.le_add_right _ _))
  rw [stripMemoL]
  rcases hn : PD.node j with _ | p | ⟨l, r⟩ | i | ⟨hd, i⟩
  · dsimp only
    split
    · exact le_trans (storedW_letterValL hG hI _ _ _ _ _ _ _ _ _) (Nat.le_add_right _ _)
    · exact hid
  · dsimp only
    split
    · exact le_trans (storedW_letterValL hG hI _ _ _ _ _ _ _ _ _) (Nat.le_add_right _ _)
    · exact hid
  · dsimp only
    by_cases hl : l < j
    · by_cases hr : r < j
      · simp only [hl, hr, ↓reduceDIte]
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte]
          split
          · exact le_trans (ih l hl _ _ _ _ _ _ _ _ _) (by omega)
          · refine le_trans (storedW_compVal _ _) ?_
            have h1 := ih r hr false g g' Q (permLift (stripLiftsMemo PD nextPort wl far dualL lift l false
              (portMemo PD nextPort wl r false Q)).2.1 lam) ρ h s c
            have h2 := ih l hl false g g' (portMemo PD nextPort wl r false Q) lam
              (permLift (stripLiftsMemo PD nextPort wl far dualL lift r false Q).2.2 ρ) 1 1
              (stripMemoL P PD D nextPort wl far dualL portW lift sF sD gateEL idEL tC r false g g' Q
                (permLift (stripLiftsMemo PD nextPort wl far dualL lift l false
                  (portMemo PD nextPort wl r false Q)).2.1 lam) ρ h s c).1
            omega
        · simp only [↓reduceIte]
          split
          · exact le_trans (ih r hr _ _ _ _ _ _ _ _ _) (by omega)
          · refine le_trans (storedW_compVal _ _) ?_
            have h1 := ih l hl true g g' Q (permLift (stripLiftsMemo PD nextPort wl far dualL lift r true
              (portMemo PD nextPort wl l true Q)).2.1 lam) ρ h s c
            have h2 := ih r hr true g g' (portMemo PD nextPort wl l true Q) lam
              (permLift (stripLiftsMemo PD nextPort wl far dualL lift l true Q).2.2 ρ) 1 1
              (stripMemoL P PD D nextPort wl far dualL portW lift sF sD gateEL idEL tC l true g g' Q
                (permLift (stripLiftsMemo PD nextPort wl far dualL lift r true
                  (portMemo PD nextPort wl l true Q)).2.1 lam) ρ h s c).1
            omega
      · simp only [hl, hr, ↓reduceDIte]
        exact le_trans (ih l hl _ _ _ _ _ _ _ _ _) (by omega)
    · by_cases hr : r < j
      · simp only [hl, hr, ↓reduceDIte]
        exact le_trans (ih r hr _ _ _ _ _ _ _ _ _) (by omega)
      · simp only [hl, hr, ↓reduceDIte]
        exact hid
  · dsimp only
    by_cases hi : i < j
    · simp only [hi, ↓reduceDIte]
      exact le_trans (ih i hi _ _ _ _ _ _ _ _ _) (by omega)
    · simp only [hi, ↓reduceDIte]
      exact hid
  · dsimp only
    by_cases hi : i < j
    · simp only [hi, ↓reduceDIte]
      exact le_trans (ih i hi _ _ _ _ _ _ _ _ _) (by omega)
    · simp only [hi, ↓reduceDIte]
      exact hid

end WeightL


/-! ## The keys at the lifts -/

section KeysL

variable (R M H) in
/-- A key of a stored value at the lifts: an orientation, the accumulated members of the far and dual selections, a
port, the left lift of the output of the child, a right lift, a label, a twist and a column. -/
abbrev SKeyL (π : Type) := Bool × R.Perms × R.Perms × π × H × H × R.Perms × H × Fin M.blocks

variable {H : Type} [Fintype H] {π : Type} (ports : List π)

variable (R M) in
/-- **The keys of the stored values at the lifts** at the ports of the list. -/
def sKeysL : List (SKeyL R M H π) :=
  [false, true].flatMap fun b => (Finset.univ : Finset R.Perms).toList.flatMap fun g =>
    (Finset.univ : Finset R.Perms).toList.flatMap fun g' => ports.flatMap fun Q =>
      (Finset.univ : Finset H).toList.flatMap fun lam => (Finset.univ : Finset H).toList.flatMap fun ρ =>
        (Finset.univ : Finset R.Perms).toList.flatMap fun h => (Finset.univ : Finset H).toList.flatMap fun s =>
          (Finset.univ : Finset (Fin M.blocks)).toList.map fun c => (b, g, g', Q, lam, ρ, h, s, c)

/-- **The ports with the permutations of a far and of a dual word**, at the ports of the list. -/
def portsL : List (π × H × H) :=
  ports.flatMap fun Q => (Finset.univ : Finset H).toList.flatMap fun p =>
    (Finset.univ : Finset H).toList.map fun q => (Q, p, q)

variable {ports}

/-- Every combination of a side, two labels, a port in `ports`, two lifts, a label, a lift and a column is a key of
the stored values at the lifts. -/
theorem mem_sKeysL {Q : π} (hQ : Q ∈ ports) (b : Bool) (g g' : R.Perms) (lam ρ : H) (h : R.Perms) (s : H)
    (c : Fin M.blocks) : (b, g, g', Q, lam, ρ, h, s, c) ∈ sKeysL R M ports := by
  simp only [sKeysL, List.mem_flatMap, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and]
  exact ⟨b, by cases b <;> simp, g, g', Q, hQ, lam, ρ, h, s, c, rfl⟩

/-- A port of `ports` with any two lifts is a lifted port. -/
theorem mem_portsL {Q : π} (hQ : Q ∈ ports) (p q : H) : (Q, p, q) ∈ portsL ports := by
  simp only [portsL, List.mem_flatMap, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and]
  exact ⟨Q, hQ, p, q, rfl⟩

/-- The port of a lifted port lies in `ports`. -/
theorem fst_mem_of_mem_portsL {x : π × H × H} (hx : x ∈ portsL ports) : x.1 ∈ ports := by
  simp only [portsL, List.mem_flatMap, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and] at hx
  obtain ⟨Q, hQ, _, _, rfl⟩ := hx
  exact hQ

end KeysL

/-! ## The tables of the nodes at the lifts -/

section PassL

variable (PT : ProbeTables M hsize Λ val) (PD : DecoProgram) (D : DecoReading R) {α π : Type} [DecidableEq π]
  (nextPort : α → π → π) (wl : Letter → α) {R₀ : RecordDatum L} (far dualL : α → π → Fin R₀.letters)
  (portW : π → List (Fin R₀.letters)) {H : Type} [Group H] [Fintype H] [DecidableEq H]
  {readers : Fin R₀.letters → ℕ} (lift : Fin R₀.letters → H)
  (sF sD : (Σ a : Fin R.letters, Fin (R.readerCount a)) → (Σ b : Fin R₀.letters, Fin (readers b)))
  (gateEL : α → π → H → R.Perms → H → PT.LEntry)
  (idEL : (Σ b : Fin R₀.letters, Fin (readers b)) → R.Perms → H → H → Fin M.blocks → PT.Entry) (tC : R.Perms)
  (ports : List π)

/-- The stored value at the lifts of a node at a key, read off the tables. -/
def svLookL (tabs : List (NTab PT (π × H × H))) (i : ℕ) (k : SKeyL R M H π) : StripVal PT :=
  ((tabs.getD i ([], [])).2).getD ((sKeysL R M ports).idxOf k) (idVal PT k.2.2.2.2.2.2.2.2)

/-- The inner port after a node with the permutations of its far word and of its reversed dual word, read off the
tables. -/
def liftLook (tabs : List (NTab PT (π × H × H))) (i : ℕ) (b : Bool) (Q : π) : π × H × H :=
  ptLook PT (portsL ports) tabs i b (Q, 1, 1)

/-- **The stored value at the lifts of node `j` at a key** from the tables of the nodes before it (`stripMemoL`). -/
def valStepL (tabs : List (NTab PT (π × H × H))) (j : ℕ) (k : SKeyL R M H π) : StripVal PT :=
  match k with
  | (b, g, g', Q, lam, ρ, h, s, c) =>
    match PD.node j with
    | .cat l r =>
        if l < j then
          if r < j then
            (if b then
              (if PD.len l = 0 then svLookL PT ports tabs r (b, g, g', Q, lam, ρ, h, s, c)
              else compVal PT
                (svLookL PT ports tabs l (b, g, g', Q,
                  permLift (liftLook PT ports tabs r b (liftLook PT ports tabs l b Q).1).2.1 lam, ρ, h, s, c))
                (svLookL PT ports tabs r (b, g, g', (liftLook PT ports tabs l b Q).1, lam,
                  permLift (liftLook PT ports tabs l b Q).2.2 ρ, 1, 1,
                  (svLookL PT ports tabs l (b, g, g', Q,
                    permLift (liftLook PT ports tabs r b (liftLook PT ports tabs l b Q).1).2.1 lam, ρ, h, s,
                    c)).1)))
            else
              (if PD.len r = 0 then svLookL PT ports tabs l (b, g, g', Q, lam, ρ, h, s, c)
              else compVal PT
                (svLookL PT ports tabs r (b, g, g', Q,
                  permLift (liftLook PT ports tabs l b (liftLook PT ports tabs r b Q).1).2.1 lam, ρ, h, s, c))
                (svLookL PT ports tabs l (b, g, g', (liftLook PT ports tabs r b Q).1, lam,
                  permLift (liftLook PT ports tabs r b Q).2.2 ρ, 1, 1,
                  (svLookL PT ports tabs r (b, g, g', Q,
                    permLift (liftLook PT ports tabs l b (liftLook PT ports tabs r b Q).1).2.1 lam, ρ, h, s,
                    c)).1))))
          else svLookL PT ports tabs l (b, g, g', Q, lam, ρ, h, s, c)
        else if r < j then svLookL PT ports tabs r (b, g, g', Q, lam, ρ, h, s, c) else idVal PT c
    | .dual i => if i < j then svLookL PT ports tabs i (!b, g, g', Q, lam, ρ, h, s, c) else idVal PT c
    | .deco hd i =>
        if i < j then svLookL PT ports tabs i (b, g * D.decoVal hd, g' * D.decoVal hd, Q, lam, ρ, h, s, c)
        else idVal PT c
    | _ =>
        match decoWordAt PD j b with
        | [t] => letterValL dualL nextPort portW lift PT gateEL idEL tC (wl t.1) Q (sF (D.selOf g t))
            (sD (D.selOf g' (DecoLetter.dual t))) lam ρ h s c
        | _ => idVal PT c

/-- **The tables of node `j` at the lifts**: its inner ports with the lifts at the port keys, and its stored values at
the lifts at the keys. -/
def nodeTabL (tabs : List (NTab PT (π × H × H))) (j : ℕ) : NTab PT (π × H × H) :=
  ((pKeys (portsL ports)).map fun q =>
      portStep PT PD (stripLiftStep nextPort far dualL lift) wl (portsL ports) tabs j q.1 q.2,
    (sKeysL R M ports).map fun k => valStepL PT PD D nextPort wl dualL portW lift sF sD gateEL idEL tC ports tabs j k)

/-- **The tables at the lifts of the first `n` nodes**, one pass in the order of the program. -/
def stripTabsL : ℕ → List (NTab PT (π × H × H))
  | 0 => []
  | n + 1 => stripTabsL n ++ [nodeTabL PT PD D nextPort wl far dualL portW lift sF sD gateEL idEL tC ports
      (stripTabsL n) n]

/-- The pass at the lifts over `n` nodes gives `n` tables. -/
theorem length_stripTabsL : ∀ n,
    (stripTabsL PT PD D nextPort wl far dualL portW lift sF sD gateEL idEL tC ports n).length = n
  | 0 => rfl
  | n + 1 => by simp [stripTabsL, length_stripTabsL n]

/-- At the lifts, the table of node `i` does not change once the pass has passed node `i`. -/
theorem stripTabsL_getD_of_lt : ∀ {n i : ℕ}, i < n → ∀ m, n ≤ m →
    (stripTabsL PT PD D nextPort wl far dualL portW lift sF sD gateEL idEL tC ports m).getD i ([], []) =
      (stripTabsL PT PD D nextPort wl far dualL portW lift sF sD gateEL idEL tC ports n).getD i ([], []) := by
  intro n i hi m hm
  induction m with
  | zero => omega
  | succ m ih =>
      rcases Nat.lt_or_ge m n with h | h
      · have : n = m + 1 := by omega
        subst this
        rfl
      · rw [stripTabsL, List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [length_stripTabsL]; omega),
          ← List.getD_eq_getElem?_getD, ih h]

/-- At the lifts, the table of node `n` in the pass over `n + 1` nodes is the node table computed from the tables of
the earlier nodes. -/
theorem stripTabsL_getD_self (n : ℕ) :
    (stripTabsL PT PD D nextPort wl far dualL portW lift sF sD gateEL idEL tC ports (n + 1)).getD n ([], []) =
      nodeTabL PT PD D nextPort wl far dualL portW lift sF sD gateEL idEL tC ports
        (stripTabsL PT PD D nextPort wl far dualL portW lift sF sD gateEL idEL tC ports n) n := by
  rw [stripTabsL, List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [length_stripTabsL]),
    length_stripTabsL]
  simp

end PassL

/-! ## The pass computes the stored values at the lifts -/

section CorrectL

variable {PT : ProbeTables M hsize Λ val} {PD : DecoProgram} {D : DecoReading R} {α π : Type} [DecidableEq π]
  {nextPort : α → π → π} {wl : Letter → α} {R₀ : RecordDatum L} {far dualL : α → π → Fin R₀.letters}
  {portW : π → List (Fin R₀.letters)} {H : Type} [Group H] [Fintype H] [DecidableEq H]
  {readers : Fin R₀.letters → ℕ} {lift : Fin R₀.letters → H}
  {sF sD : (Σ a : Fin R.letters, Fin (R.readerCount a)) → (Σ b : Fin R₀.letters, Fin (readers b))}
  {gateEL : α → π → H → R.Perms → H → PT.LEntry}
  {idEL : (Σ b : Fin R₀.letters, Fin (readers b)) → R.Perms → H → H → Fin M.blocks → PT.Entry} {tC : R.Perms}
  {ports : List π}

omit [DecidableEq π] [Fintype H] [DecidableEq H] in
/-- The inner port with the lifts has the inner port as its port. -/
theorem portMemo_stripLiftStep_fst (j : ℕ) (b : Bool) (x : π × H × H) :
    (portMemo PD (stripLiftStep nextPort far dualL lift) wl j b x).1 = portMemo PD nextPort wl j b x.1 := by
  obtain ⟨Q, p, q⟩ := x
  rw [portMemo_spec, portMemo_spec, innerPort_stripLiftStep]

omit [DecidableEq π] [DecidableEq H] in
/-- The ports with the lifts at the ports of a list closed under the next ports are closed under the steps with the
lifts. -/
theorem portsL_closed (hport : ∀ a Q, Q ∈ ports → nextPort a Q ∈ ports) :
    ∀ a x, x ∈ portsL (H := H) ports → stripLiftStep nextPort far dualL lift a x ∈ portsL ports := by
  intro a x hx
  exact mem_portsL (hport a x.1 (fst_mem_of_mem_portsL hx)) _ _

variable (hport : ∀ a Q, Q ∈ ports → nextPort a Q ∈ ports)

include hport in
/-- **The pass at the lifts gives the inner ports with the lifts and the stored values at the lifts at every node
before `n`**, at the ports of a list closed under the next ports. -/
theorem stripPassL_correct : ∀ n, ∀ i < n,
    (∀ b x, x ∈ portsL (H := H) ports →
      ptLook PT (portsL ports) (stripTabsL PT PD D nextPort wl far dualL portW lift sF sD gateEL idEL tC ports n) i b
        x = portMemo PD (stripLiftStep nextPort far dualL lift) wl i b x) ∧
    (∀ b g g' Q lam ρ h s c, Q ∈ ports →
      svLookL PT ports (stripTabsL PT PD D nextPort wl far dualL portW lift sF sD gateEL idEL tC ports n) i
          (b, g, g', Q, lam, ρ, h, s, c) =
        stripMemoL PT PD D nextPort wl far dualL portW lift sF sD gateEL idEL tC i b g g' Q lam ρ h s c) := by
  have hportL := portsL_closed (H := H) (far := far) (dualL := dualL) (lift := lift) hport
  intro n
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
      intro i hi
      rcases Nat.lt_or_ge i n with hin | hin
      · obtain ⟨h1, h2⟩ := ih i hin
        refine ⟨fun b x hx => ?_, fun b g g' Q lam ρ h s c hQ => ?_⟩
        · unfold ptLook
          rw [stripTabsL_getD_of_lt PT PD D nextPort wl far dualL portW lift sF sD gateEL idEL tC ports hin (n + 1)
            (by omega)]
          exact h1 b x hx
        · unfold svLookL
          rw [stripTabsL_getD_of_lt PT PD D nextPort wl far dualL portW lift sF sD gateEL idEL tC ports hin (n + 1)
            (by omega)]
          exact h2 b g g' Q lam ρ h s c hQ
      · have hn : i = n := by omega
        subst hn
        set tabs := stripTabsL PT PD D nextPort wl far dualL portW lift sF sD gateEL idEL tC ports i with htabs
        have hpl : ∀ j, j < i → ∀ b x, x ∈ portsL (H := H) ports →
            ptLook PT (portsL ports) tabs j b x = portMemo PD (stripLiftStep nextPort far dualL lift) wl j b x :=
          fun j hj => (ih j hj).1
        have hsl : ∀ j, j < i → ∀ b g g' Q lam ρ h s c, Q ∈ ports →
            svLookL PT ports tabs j (b, g, g', Q, lam, ρ, h, s, c) =
              stripMemoL PT PD D nextPort wl far dualL portW lift sF sD gateEL idEL tC j b g g' Q lam ρ h s c :=
          fun j hj => (ih j hj).2
        have hpm : ∀ j b x, x ∈ portsL (H := H) ports →
            portMemo PD (stripLiftStep nextPort far dualL lift) wl j b x ∈ portsL ports := fun j b x hx => by
          rw [portMemo_spec]
          exact innerPort_mem hportL _ x hx
        have hpm₀ : ∀ j b Q, Q ∈ ports → portMemo PD nextPort wl j b Q ∈ ports := fun j b Q hQ => by
          rw [portMemo_spec]
          exact innerPort_mem hport _ Q hQ
        -- the lifts of the nodes before `i`
        have hlk : ∀ j, j < i → ∀ b Q, Q ∈ ports →
            liftLook PT ports tabs j b Q = stripLiftsMemo PD nextPort wl far dualL lift j b Q :=
          fun j hj b Q hQ => hpl j hj b (Q, 1, 1) (mem_portsL hQ 1 1)
        have hlk₁ : ∀ j, j < i → ∀ b Q, Q ∈ ports → (liftLook PT ports tabs j b Q).1 = portMemo PD nextPort wl j b Q :=
          fun j hj b Q hQ => by
            rw [hlk j hj b Q hQ, stripLiftsMemo, portMemo_stripLiftStep_fst]
        refine ⟨fun b x hx => ?_, fun b g g' Q lam ρ h s c hQ => ?_⟩
        · unfold ptLook
          rw [stripTabsL_getD_self]
          unfold nodeTabL
          dsimp only
          rw [getD_map_idxOf _ (fun q => portStep PT PD (stripLiftStep nextPort far dualL lift) wl (portsL ports) _ i
            q.1 q.2) (mem_pKeys hx b)]
          dsimp only
          rw [portMemo]
          unfold portStep
          rcases hnode : PD.node i with _ | p | ⟨l, r⟩ | j | ⟨hd, j⟩
          · rfl
          · rfl
          · dsimp only
            by_cases hl : l < i
            · by_cases hr : r < i
              · simp only [hl, hr, ↓reduceIte, ↓reduceDIte]
                cases b
                · simp only [Bool.false_eq_true, ↓reduceIte]
                  rw [hpl r hr false x hx, hpl l hl false _ (hpm r false x hx)]
                · simp only [↓reduceIte]
                  rw [hpl l hl true x hx, hpl r hr true _ (hpm l true x hx)]
              · simp only [hl, hr, ↓reduceIte, ↓reduceDIte]
                exact hpl l hl b x hx
            · by_cases hr : r < i
              · simp only [hl, hr, ↓reduceIte, ↓reduceDIte]
                exact hpl r hr b x hx
              · simp only [hl, hr, ↓reduceIte, ↓reduceDIte]
          · dsimp only
            by_cases hj : j < i
            · simp only [hj, ↓reduceIte, ↓reduceDIte]
              exact hpl j hj (!b) x hx
            · simp only [hj, ↓reduceIte, ↓reduceDIte]
          · dsimp only
            by_cases hj : j < i
            · simp only [hj, ↓reduceIte, ↓reduceDIte]
              exact hpl j hj b x hx
            · simp only [hj, ↓reduceIte, ↓reduceDIte]
        · unfold svLookL
          rw [stripTabsL_getD_self]
          unfold nodeTabL
          dsimp only
          rw [getD_map_idxOf _ (fun k => valStepL PT PD D nextPort wl dualL portW lift sF sD gateEL idEL tC ports _ i k)
            (mem_sKeysL hQ b g g' lam ρ h s c)]
          rw [stripMemoL]
          unfold valStepL
          dsimp only
          rcases hnode : PD.node i with _ | p | ⟨l, r⟩ | j | ⟨hd, j⟩
          · rfl
          · rfl
          · dsimp only
            by_cases hl : l < i
            · by_cases hr : r < i
              · simp only [hl, hr, ↓reduceIte, ↓reduceDIte]
                cases b
                · simp only [Bool.false_eq_true, ↓reduceIte]
                  split
                  · exact hsl l hl false g g' Q lam ρ h s c hQ
                  · rw [hlk₁ r hr false Q hQ, hlk l hl false _ (hpm₀ r false Q hQ), hlk r hr false Q hQ,
                      hsl r hr false g g' Q _ ρ h s c hQ, hsl l hl false g g' _ lam _ 1 1 _ (hpm₀ r false Q hQ)]
                · simp only [↓reduceIte]
                  split
                  · exact hsl r hr true g g' Q lam ρ h s c hQ
                  · rw [hlk₁ l hl true Q hQ, hlk r hr true _ (hpm₀ l true Q hQ), hlk l hl true Q hQ,
                      hsl l hl true g g' Q _ ρ h s c hQ, hsl r hr true g g' _ lam _ 1 1 _ (hpm₀ l true Q hQ)]
              · simp only [hl, hr, ↓reduceIte, ↓reduceDIte]
                exact hsl l hl b g g' Q lam ρ h s c hQ
            · by_cases hr : r < i
              · simp only [hl, hr, ↓reduceIte, ↓reduceDIte]
                exact hsl r hr b g g' Q lam ρ h s c hQ
              · simp only [hl, hr, ↓reduceIte, ↓reduceDIte]
          · dsimp only
            by_cases hj : j < i
            · simp only [hj, ↓reduceIte, ↓reduceDIte]
              exact hsl j hj (!b) g g' Q lam ρ h s c hQ
            · simp only [hj, ↓reduceIte, ↓reduceDIte]
          · dsimp only
            by_cases hj : j < i
            · simp only [hj, ↓reduceIte, ↓reduceDIte]
              exact hsl j hj b _ _ Q lam ρ h s c hQ
            · simp only [hj, ↓reduceIte, ↓reduceDIte]

end CorrectL

end EvenProg

end SymPlGH.Evaluation.Odd.Record
