module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenStripMemo
public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkTabs

/-!
# The stored values of the word subdivisions by one pass over the decorated program

See Section 14.

The stored value of a subdivision along a node (`stripMemo`) and the inner port after the node (`portMemo`) are
computed for all nodes by one pass in the order of the program, over any letters `α` and ports `π` with a finite list
of ports: the table of a node lists its inner ports at every orientation and port of the list, and its stored values at
every key of orientation, accumulated members, port, twist and column (`nodeTab`). A node reads the tables of the nodes
it refers to, which come before it. When the list of ports is closed under the next port of every letter, the tables of
the pass give the inner ports and the stored values at every node (`stripPass_correct`). The ports of at most `KQ`
letters of the datum form such a list when the next ports keep the bound `KQ` (`stripPass_correct_qWords`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (DecoProgram DecoNode DecoLetter DecoWord Letter)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}

/-! ## The keys -/

section Keys

variable (R M) in
/-- A key of a stored value: an orientation, the accumulated members of the far and dual selections, a port, a twist
and a column. -/
abbrev SKey (π : Type) := Bool × R.Perms × R.Perms × π × R.Perms × Fin M.blocks

variable {π : Type} (ports : List π)

variable (R M) in
/-- **The keys of the stored values** at the ports of the list. -/
def sKeys : List (SKey R M π) :=
  [false, true].flatMap fun b => (Finset.univ : Finset R.Perms).toList.flatMap fun g =>
    (Finset.univ : Finset R.Perms).toList.flatMap fun g' => ports.flatMap fun Q =>
      (Finset.univ : Finset R.Perms).toList.flatMap fun h =>
        (Finset.univ : Finset (Fin M.blocks)).toList.map fun c => (b, g, g', Q, h, c)

/-- **The keys of the inner ports**: an orientation and a port of the list. -/
def pKeys : List (Bool × π) :=
  [false, true].flatMap fun b => ports.map fun Q => (b, Q)

variable {ports}

/-- Every combination of a side, two labels, a port in `ports`, a label and a column is a key of the stored values. -/
theorem mem_sKeys {Q : π} (hQ : Q ∈ ports) (b : Bool) (g g' h : R.Perms) (c : Fin M.blocks) :
    (b, g, g', Q, h, c) ∈ sKeys R M ports := by
  simp only [sKeys, List.mem_flatMap, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and]
  exact ⟨b, by cases b <;> simp, g, g', Q, hQ, h, c, rfl⟩

/-- Every side with a port in `ports` is a key of the stored ports. -/
theorem mem_pKeys {Q : π} (hQ : Q ∈ ports) (b : Bool) : (b, Q) ∈ pKeys ports := by
  simp only [pKeys, List.mem_flatMap, List.mem_map]
  exact ⟨b, by cases b <;> simp, Q, hQ, rfl⟩

/-- The lists of length at most `n` have length at most `n`. -/
theorem length_le_of_mem_listsUpTo {β : Type} (xs : List β) : ∀ (n : ℕ) {l : List β}, l ∈ listsUpTo xs n →
    l.length ≤ n
  | 0, l, h => by
      simp only [listsUpTo, List.mem_singleton] at h
      subst h
      simp
  | n + 1, l, h => by
      simp only [listsUpTo, List.mem_cons, List.mem_flatMap, List.mem_map] at h
      rcases h with rfl | ⟨a, -, l', hl', rfl⟩
      · simp
      · have := length_le_of_mem_listsUpTo xs n hl'
        simp only [List.length_cons]
        omega

variable (R) in
/-- The ports of at most `KQ` letters of the datum. -/
def qWords (KQ : ℕ) : List (List (Fin R.letters)) := listsUpTo (List.finRange R.letters) KQ

/-- Every word of length at most `KQ` is in the list of port words. -/
theorem mem_qWords {KQ : ℕ} {Q : List (Fin R.letters)} (hQ : Q.length ≤ KQ) : Q ∈ qWords R KQ :=
  mem_listsUpTo _ KQ Q hQ fun a _ => List.mem_finRange a

/-- Every port word in the list has length at most `KQ`. -/
theorem length_le_of_mem_qWords {KQ : ℕ} {Q : List (Fin R.letters)} (hQ : Q ∈ qWords R KQ) : Q.length ≤ KQ :=
  length_le_of_mem_listsUpTo _ KQ hQ

end Keys

/-! ## The tables of the nodes -/

section Pass

variable (PT : ProbeTables M hsize Λ val) (PD : DecoProgram) (D : DecoReading R) {α π : Type} [DecidableEq π]
  (nextPort : α → π → π) (wl : Letter → α)
  (sF sD : (Σ a : Fin R.letters, Fin (R.readerCount a)) → (Σ a : Fin R.letters, Fin (R.readerCount a)))
  (gateE : α → π → R.Perms → PT.LEntry)
  (idE : (Σ a : Fin R.letters, Fin (R.readerCount a)) → R.Perms → Fin M.blocks → PT.Entry) (tC : R.Perms)
  (ports : List π)

variable (π) in
/-- **The tables of a node**: its inner ports at the port keys and its stored values at the keys. -/
abbrev NTab := List π × List (StripVal PT)

/-- The inner port after a node, read off the tables. -/
def ptLook (tabs : List (NTab PT π)) (i : ℕ) (b : Bool) (Q : π) : π :=
  ((tabs.getD i ([], [])).1).getD ((pKeys ports).idxOf (b, Q)) Q

/-- The stored value of a node at a key, read off the tables. -/
def svLook (tabs : List (NTab PT π)) (i : ℕ) (k : SKey R M π) : StripVal PT :=
  ((tabs.getD i ([], [])).2).getD ((sKeys R M ports).idxOf k) (idVal PT k.2.2.2.2.2)

/-- **The inner port after node `j`** from the tables of the nodes before it. -/
def portStep (tabs : List (NTab PT π)) (j : ℕ) (b : Bool) (Q : π) : π :=
  match PD.node j with
  | .cat l r =>
      if l < j then
        if r < j then
          (if b then ptLook PT ports tabs r b (ptLook PT ports tabs l b Q)
          else ptLook PT ports tabs l b (ptLook PT ports tabs r b Q))
        else ptLook PT ports tabs l b Q
      else if r < j then ptLook PT ports tabs r b Q else Q
  | .dual i => if i < j then ptLook PT ports tabs i (!b) Q else Q
  | .deco _ i => if i < j then ptLook PT ports tabs i b Q else Q
  | _ => innerPort nextPort (stripWord PD wl j b) Q

/-- **The stored value of node `j` at a key** from the tables of the nodes before it. -/
def valStep (tabs : List (NTab PT π)) (j : ℕ) (k : SKey R M π) : StripVal PT :=
  match k with
  | (b, g, g', Q, h, c) =>
    match PD.node j with
    | .cat l r =>
        if l < j then
          if r < j then
            (if b then
              (if PD.len l = 0 then svLook PT ports tabs r (b, g, g', Q, h, c)
              else compVal PT (svLook PT ports tabs l (b, g, g', Q, h, c))
                (svLook PT ports tabs r (b, g, g', ptLook PT ports tabs l b Q, 1,
                  (svLook PT ports tabs l (b, g, g', Q, h, c)).1)))
            else
              (if PD.len r = 0 then svLook PT ports tabs l (b, g, g', Q, h, c)
              else compVal PT (svLook PT ports tabs r (b, g, g', Q, h, c))
                (svLook PT ports tabs l (b, g, g', ptLook PT ports tabs r b Q, 1,
                  (svLook PT ports tabs r (b, g, g', Q, h, c)).1))))
          else svLook PT ports tabs l (b, g, g', Q, h, c)
        else if r < j then svLook PT ports tabs r (b, g, g', Q, h, c) else idVal PT c
    | .dual i => if i < j then svLook PT ports tabs i (!b, g, g', Q, h, c) else idVal PT c
    | .deco hd i =>
        if i < j then svLook PT ports tabs i (b, g * D.decoVal hd, g' * D.decoVal hd, Q, h, c) else idVal PT c
    | _ =>
        match decoWordAt PD j b with
        | [t] => letterVal PT gateE idE tC (wl t.1) Q (sF (D.selOf g t)) (sD (D.selOf g' (DecoLetter.dual t))) h c
        | _ => idVal PT c

/-- **The tables of node `j`.** -/
def nodeTab (tabs : List (NTab PT π)) (j : ℕ) : NTab PT π :=
  ((pKeys ports).map fun q => portStep PT PD nextPort wl ports tabs j q.1 q.2,
    (sKeys R M ports).map fun k => valStep PT PD D wl sF sD gateE idE tC ports tabs j k)

/-- **The tables of the first `n` nodes**, one pass in the order of the program. -/
def stripTabs : ℕ → List (NTab PT π)
  | 0 => []
  | n + 1 => stripTabs n ++ [nodeTab PT PD D nextPort wl sF sD gateE idE tC ports (stripTabs n) n]

/-- The pass over `n` nodes gives `n` tables. -/
theorem length_stripTabs : ∀ n, (stripTabs PT PD D nextPort wl sF sD gateE idE tC ports n).length = n
  | 0 => rfl
  | n + 1 => by simp [stripTabs, length_stripTabs n]

/-- The table of node `i` does not change once the pass has passed node `i`. -/
theorem stripTabs_getD_of_lt : ∀ {n i : ℕ}, i < n → ∀ m, n ≤ m →
    (stripTabs PT PD D nextPort wl sF sD gateE idE tC ports m).getD i ([], []) =
      (stripTabs PT PD D nextPort wl sF sD gateE idE tC ports n).getD i ([], []) := by
  intro n i hi m hm
  induction m with
  | zero => omega
  | succ m ih =>
      rcases Nat.lt_or_ge m n with h | h
      · have : n = m + 1 := by omega
        subst this
        rfl
      · rw [stripTabs, List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [length_stripTabs]; omega),
          ← List.getD_eq_getElem?_getD, ih h]

/-- The table of node `n` in the pass over `n + 1` nodes is the node table computed from the tables of the earlier
nodes. -/
theorem stripTabs_getD_self (n : ℕ) :
    (stripTabs PT PD D nextPort wl sF sD gateE idE tC ports (n + 1)).getD n ([], []) =
      nodeTab PT PD D nextPort wl sF sD gateE idE tC ports (stripTabs PT PD D nextPort wl sF sD gateE idE tC ports n)
        n := by
  rw [stripTabs, List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [length_stripTabs]),
    length_stripTabs]
  simp

end Pass

/-! ## The pass computes the memo -/

section Correct

variable {PT : ProbeTables M hsize Λ val} {PD : DecoProgram} {D : DecoReading R} {α π : Type} [DecidableEq π]
  {nextPort : α → π → π} {wl : Letter → α}
  {sF sD : (Σ a : Fin R.letters, Fin (R.readerCount a)) → (Σ a : Fin R.letters, Fin (R.readerCount a))}
  {gateE : α → π → R.Perms → PT.LEntry}
  {idE : (Σ a : Fin R.letters, Fin (R.readerCount a)) → R.Perms → Fin M.blocks → PT.Entry} {tC : R.Perms}
  {ports : List π}

omit [DecidableEq π] in
/-- The inner port of a word stays in a list of ports closed under the next ports. -/
theorem innerPort_mem (hport : ∀ a Q, Q ∈ ports → nextPort a Q ∈ ports) :
    ∀ (W : List α) (Q : π), Q ∈ ports → innerPort nextPort W Q ∈ ports
  | [], _, hQ => hQ
  | a :: W, Q, hQ => innerPort_mem hport W (nextPort a Q) (hport a Q hQ)

/-- Looking up a mapped list at the index of a key in the keys gives the image of the key. -/
theorem getD_map_idxOf {β γ : Type} [BEq β] [LawfulBEq β] (keys : List β) (f : β → γ) {k : β} (hk : k ∈ keys)
    (d : γ) : (keys.map f).getD (keys.idxOf k) d = f k := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_idxOf hk]
  rfl

variable (hport : ∀ a Q, Q ∈ ports → nextPort a Q ∈ ports)

include hport in
/-- **The pass gives the inner ports and the stored values at every node before `n`**, at the ports of a list closed
under the next ports. -/
theorem stripPass_correct : ∀ n, ∀ i < n,
    (∀ b Q, Q ∈ ports →
      ptLook PT ports (stripTabs PT PD D nextPort wl sF sD gateE idE tC ports n) i b Q =
        portMemo PD nextPort wl i b Q) ∧
    (∀ b g g' Q h c, Q ∈ ports →
      svLook PT ports (stripTabs PT PD D nextPort wl sF sD gateE idE tC ports n) i (b, g, g', Q, h, c) =
        stripMemo PT PD D nextPort wl sF sD gateE idE tC i b g g' Q h c) := by
  intro n
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
      intro i hi
      rcases Nat.lt_or_ge i n with hin | hin
      · obtain ⟨h1, h2⟩ := ih i hin
        refine ⟨fun b Q hQ => ?_, fun b g g' Q h c hQ => ?_⟩
        · unfold ptLook
          rw [stripTabs_getD_of_lt PT PD D nextPort wl sF sD gateE idE tC ports hin (n + 1) (by omega)]
          exact h1 b Q hQ
        · unfold svLook
          rw [stripTabs_getD_of_lt PT PD D nextPort wl sF sD gateE idE tC ports hin (n + 1) (by omega)]
          exact h2 b g g' Q h c hQ
      · have hn : i = n := by omega
        subst hn
        -- the tables of the nodes before `i`
        have hpl : ∀ j, j < i → ∀ b Q, Q ∈ ports →
            ptLook PT ports (stripTabs PT PD D nextPort wl sF sD gateE idE tC ports i) j b Q =
              portMemo PD nextPort wl j b Q :=
          fun j hj => (ih j hj).1
        have hsl : ∀ j, j < i → ∀ b g g' Q h c, Q ∈ ports →
            svLook PT ports (stripTabs PT PD D nextPort wl sF sD gateE idE tC ports i) j (b, g, g', Q, h, c) =
              stripMemo PT PD D nextPort wl sF sD gateE idE tC j b g g' Q h c := fun j hj => (ih j hj).2
        have hpm : ∀ j b Q, Q ∈ ports → portMemo PD nextPort wl j b Q ∈ ports := fun j b Q hQ => by
          rw [portMemo_spec]
          exact innerPort_mem hport _ Q hQ
        refine ⟨fun b Q hQ => ?_, fun b g g' Q h c hQ => ?_⟩
        · unfold ptLook
          rw [stripTabs_getD_self]
          unfold nodeTab
          dsimp only
          rw [getD_map_idxOf _ (fun q => portStep PT PD nextPort wl ports _ i q.1 q.2) (mem_pKeys hQ b)]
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
                  rw [hpl r hr false Q hQ, hpl l hl false _ (hpm r false Q hQ)]
                · simp only [↓reduceIte]
                  rw [hpl l hl true Q hQ, hpl r hr true _ (hpm l true Q hQ)]
              · simp only [hl, hr, ↓reduceIte, ↓reduceDIte]
                exact hpl l hl b Q hQ
            · by_cases hr : r < i
              · simp only [hl, hr, ↓reduceIte, ↓reduceDIte]
                exact hpl r hr b Q hQ
              · simp only [hl, hr, ↓reduceIte, ↓reduceDIte]
          · dsimp only
            by_cases hj : j < i
            · simp only [hj, ↓reduceIte, ↓reduceDIte]
              exact hpl j hj (!b) Q hQ
            · simp only [hj, ↓reduceIte, ↓reduceDIte]
          · dsimp only
            by_cases hj : j < i
            · simp only [hj, ↓reduceIte, ↓reduceDIte]
              exact hpl j hj b Q hQ
            · simp only [hj, ↓reduceIte, ↓reduceDIte]
        · unfold svLook
          rw [stripTabs_getD_self]
          unfold nodeTab
          dsimp only
          rw [getD_map_idxOf _ (fun k => valStep PT PD D wl sF sD gateE idE tC ports _ i k) (mem_sKeys hQ b g g' h c)]
          rw [stripMemo]
          unfold valStep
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
                  · exact hsl l hl false g g' Q h c hQ
                  · rw [hsl r hr false g g' Q h c hQ, hpl r hr false Q hQ,
                      hsl l hl false g g' _ 1 _ (hpm r false Q hQ)]
                · simp only [↓reduceIte]
                  split
                  · exact hsl r hr true g g' Q h c hQ
                  · rw [hsl l hl true g g' Q h c hQ, hpl l hl true Q hQ,
                      hsl r hr true g g' _ 1 _ (hpm l true Q hQ)]
              · simp only [hl, hr, ↓reduceIte, ↓reduceDIte]
                exact hsl l hl b g g' Q h c hQ
            · by_cases hr : r < i
              · simp only [hl, hr, ↓reduceIte, ↓reduceDIte]
                exact hsl r hr b g g' Q h c hQ
              · simp only [hl, hr, ↓reduceIte, ↓reduceDIte]
          · dsimp only
            by_cases hj : j < i
            · simp only [hj, ↓reduceIte, ↓reduceDIte]
              exact hsl j hj (!b) g g' Q h c hQ
            · simp only [hj, ↓reduceIte, ↓reduceDIte]
          · dsimp only
            by_cases hj : j < i
            · simp only [hj, ↓reduceIte, ↓reduceDIte]
              exact hsl j hj b _ _ Q h c hQ
            · simp only [hj, ↓reduceIte, ↓reduceDIte]

end Correct

end SymPlGH.Evaluation.Odd.Record.EvenProg
