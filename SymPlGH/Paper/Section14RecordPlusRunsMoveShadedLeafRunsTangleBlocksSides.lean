module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleBlocksPairs
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleBlocksDown
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleBlocksCross

/-!
# Lists of letters read by ports, tied to the occurrences (Lemma 14.40, (R3); Lemma 14.22)

A list of letters of an expression **is read by the ports `W`, tied to the occurrences** (`SideTied`) when every
occurrence with a letter in the list stands, letter by letter, at the places of one of its occurrences in one port of
`W`, and every occurrence of a port of `W` has an occurrence standing there. Runs of leaves with one port, tied
segments and letters with no occurrence are read so (`sideTied_runs`, `sideTied_segTie`, `sideTied_dead`), and the
property passes to concatenations (`SideTied.append`).

At a composite whose two sides at an interface are read so, the joins carry the occurrences down where the ports carry
them down (`PortMap`), and up where every occurrence of a port of the second side either is one of a port of the first,
at the same letters, or stands at letters of the first side outside `S` (`ifaceS_tied`); with ports carrying the
occurrences both ways, the joins carry them everywhere (`ifaceOn_tied`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}

variable (Cat ws) in
/-- **A list of letters read by ports, tied to the occurrences** (see the head of the file). -/
def SideTied (c : CExpr P.R.signature) (o Q : ℕ) (T : List (ℕ × ℕ)) (W : List (ℕ × Bool)) : Prop :=
  (∀ (B : OccBlock) (p k : ℕ), OccAtO Cat ws c o Q B → p < Cat.qLen ws Q →
    T[k]? = some (blockLetter (Cat.plusProgram ws) Q B p) →
    ∃ L w R kd, W = L ++ w :: R ∧ kd ∈ portOccs (Cat.plusProgram ws) Q w ∧ k = Cat.pLen ws L + Cat.occPos ws Q kd p ∧
      ∀ p' < Cat.qLen ws Q, T[Cat.pLen ws L + Cat.occPos ws Q kd p']? = some (blockLetter (Cat.plusProgram ws) Q B p')) ∧
  (∀ L w R kd, W = L ++ w :: R → kd ∈ portOccs (Cat.plusProgram ws) Q w →
    ∃ B, OccAtO Cat ws c o Q B ∧
      ∀ p < Cat.qLen ws Q, T[Cat.pLen ws L + Cat.occPos ws Q kd p]? = some (blockLetter (Cat.plusProgram ws) Q B p))

theorem sideTied_segTie {c : CExpr P.R.signature} {o Q : ℕ} {T : List (ℕ × ℕ)} {w : ℕ × Bool}
    {blk : ℕ × Bool → OccBlock} (h : SegTie Cat ws c o Q T w blk) : SideTied Cat ws c o Q T [w] := by
  have hp0 : Cat.pLen ws ([] : List (ℕ × Bool)) = 0 := rfl
  refine ⟨fun B p k hB hp hk => ?_, fun L w' R kd hW hk => ?_⟩
  · obtain ⟨kd, hkd, rfl, rfl⟩ := h.2.2 B p k _ hB hp rfl hk
    exact ⟨[], w, [], kd, rfl, hkd, by rw [hp0, Nat.zero_add],
      fun p' hp' => by rw [hp0, Nat.zero_add]; exact (h.2.1 kd hkd).2 p' hp'⟩
  · cases L with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hW
      obtain ⟨rfl, -⟩ := hW
      exact ⟨blk kd, (h.2.1 kd hk).1, fun p hp => by rw [hp0, Nat.zero_add]; exact (h.2.1 kd hk).2 p hp⟩
    | cons a L => simp at hW

theorem sideTied_dead {c : CExpr P.R.signature} {o Q : ℕ} {T : List (ℕ × ℕ)} {W : List (ℕ × Bool)}
    (hW : ∀ w ∈ W, portOccs (Cat.plusProgram ws) Q w = []) (hT : ∀ x ∈ T, Blockless Cat ws c o Q x) :
    SideTied Cat ws c o Q T W := by
  refine ⟨fun B p k hB hp hk => absurd rfl (hT _ (List.mem_of_getElem? hk) B p hB hp),
    fun L w R kd h hk => ?_⟩
  rw [hW w (by rw [h]; simp)] at hk
  simp at hk

theorem SideTied.append {c : CExpr P.R.signature} {o Q : ℕ} {T₁ T₂ : List (ℕ × ℕ)} {W₁ W₂ : List (ℕ × Bool)}
    (h₁ : SideTied Cat ws c o Q T₁ W₁) (h₂ : SideTied Cat ws c o Q T₂ W₂) (hl : T₁.length = Cat.pLen ws W₁) :
    SideTied Cat ws c o Q (T₁ ++ T₂) (W₁ ++ W₂) := by
  refine ⟨fun B p k hB hp hk => ?_, fun L w R kd hW hk => ?_⟩
  · by_cases hkl : k < T₁.length
    · rw [List.getElem?_append_left hkl] at hk
      obtain ⟨L, w, R, kd, hW, hkd, hpos, hlet⟩ := h₁.1 B p k hB hp hk
      refine ⟨L, w, R ++ W₂, kd, by rw [hW]; simp, hkd, hpos, fun p' hp' => ?_⟩
      have := hlet p' hp'
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp this).1]; exact this
    · rw [List.getElem?_append_right (by omega)] at hk
      obtain ⟨L, w, R, kd, hW, hkd, hpos, hlet⟩ := h₂.1 B p _ hB hp hk
      refine ⟨W₁ ++ L, w, R, kd, by rw [hW]; simp, hkd, by rw [pLen_append]; omega, fun p' hp' => ?_⟩
      rw [pLen_append, Nat.add_assoc, List.getElem?_append_right (by omega), hl, Nat.add_sub_cancel_left]
      exact hlet p' hp'
  · rcases List.append_eq_append_iff.mp hW with ⟨a', hL, hW₂⟩ | ⟨c', hW₁, hR⟩
    · obtain ⟨B, hB, hx⟩ := h₂.2 a' w R kd hW₂ hk
      refine ⟨B, hB, fun p hp => ?_⟩
      rw [hL, pLen_append, Nat.add_assoc, List.getElem?_append_right (by omega), hl, Nat.add_sub_cancel_left]
      exact hx p hp
    · cases c' with
      | nil =>
        simp only [List.append_nil, List.nil_append] at hW₁ hR
        obtain ⟨B, hB, hx⟩ := h₂.2 [] w R kd hR.symm hk
        refine ⟨B, hB, fun p hp => ?_⟩
        have hx' := hx p hp
        simp only [PlusCatalogue.pLen, List.map_nil, List.sum_nil, Nat.zero_add] at hx'
        rw [← hW₁, List.getElem?_append_right (by omega), hl, Nat.add_sub_cancel_left]
        exact hx'
      | cons x c'' =>
        simp only [List.cons_append, List.cons.injEq] at hR
        obtain ⟨rfl, -⟩ := hR
        obtain ⟨B, hB, hx⟩ := h₁.2 L _ c'' kd hW₁ hk
        refine ⟨B, hB, fun p hp => ?_⟩
        have hx' := hx p hp
        rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hx').1]
        exact hx'

theorem sideTied_nil {c : CExpr P.R.signature} {o Q : ℕ} : SideTied Cat ws c o Q [] [] :=
  sideTied_dead (by simp) (by simp)

theorem sideTied_runs {c : CExpr P.R.signature} {o Q : ℕ} :
    ∀ (Rs : List PRun), (∀ R ∈ Rs, RunTie Cat ws c o Q R) →
      SideTied Cat ws c o Q (Cat.runsLetters ws Rs) (Rs.map (·.2.1))
  | [], _ => sideTied_nil
  | R :: Rs, h => by
    have e : Cat.runsLetters ws (R :: Rs) = Cat.runLetters ws R ++ Cat.runsLetters ws Rs := rfl
    rw [e, List.map_cons, ← List.singleton_append]
    exact (sideTied_segTie (segTie_of_runTie (h R List.mem_cons_self))).append
      (sideTied_runs Rs (fun R' h' => h R' (List.mem_cons_of_mem _ h')))
      (by rw [length_runLetters]; simp [PlusCatalogue.pLen])

theorem sideTied_runLeafs {c : CExpr P.R.signature} {o Q : ℕ} (Rs : List PRun) (h : ∀ R ∈ Rs, RunLeaf Cat ws c o R) :
    SideTied Cat ws c o Q (Cat.runsLetters ws Rs) (Rs.map (·.2.1)) :=
  sideTied_runs Rs (fun R hR => runTie_of_runLeaf (h R hR))

/-! ## The joins at an interface -/

/-- **The band between two occurrences at the same places of an interface.** -/
theorem stepO_tied {c : CExpr P.R.signature} {o Q : ℕ} {T₁ T₂ S₁ S₂ TA SB : List (ℕ × ℕ)}
    (hc : (T₁ ++ TA ++ T₂, S₁ ++ SB ++ S₂) ∈ compPairs (Cat.plusProgram ws) c o) (hl : T₁.length = S₁.length)
    {B B' : OccBlock} {L L' : List (ℕ × Bool)} {kd kd' : ℕ × Bool}
    (hA : ∀ p < Cat.qLen ws Q, TA[Cat.pLen ws L + Cat.occPos ws Q kd p]? = some (blockLetter (Cat.plusProgram ws) Q B p))
    (hB : ∀ p < Cat.qLen ws Q,
      SB[Cat.pLen ws L' + Cat.occPos ws Q kd' p]? = some (blockLetter (Cat.plusProgram ws) Q B' p))
    (hpos : ∀ p < Cat.qLen ws Q, Cat.pLen ws L' + Cat.occPos ws Q kd' p = Cat.pLen ws L + Cat.occPos ws Q kd p) :
    StepO Cat ws c o Q B B' := by
  refine ⟨_, _, hc, fun p hp => ⟨T₁.length + (Cat.pLen ws L + Cat.occPos ws Q kd p), ?_, ?_⟩⟩
  · have e := hA p hp
    rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_append_left (List.getElem?_eq_some_iff.mp e).1]
    exact e
  · have e := hB p hp
    rw [hpos p hp] at e
    rw [List.append_assoc, hl, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_append_left (List.getElem?_eq_some_iff.mp e).1]
    exact e

/-- **The joins at an interface read by ports on both sides** (see the head of the file). -/
theorem ifaceS_tied {c : CExpr P.R.signature} {o Q : ℕ} {S : ℕ × ℕ → Prop} {T₁ T₂ S₁ S₂ TA SB : List (ℕ × ℕ)}
    {WA WB : List (ℕ × Bool)}
    (hc : (T₁ ++ TA ++ T₂, S₁ ++ SB ++ S₂) ∈ compPairs (Cat.plusProgram ws) c o) (hl : T₁.length = S₁.length)
    (hSA : SideTied Cat ws c o Q TA WA) (hSB : SideTied Cat ws c o Q SB WB) (hM : PortMap Cat ws Q WA WB)
    (hU : ∀ L' w' R' kd', WB = L' ++ w' :: R' → kd' ∈ portOccs (Cat.plusProgram ws) Q w' →
      (∃ L w R kd, WA = L ++ w :: R ∧ kd ∈ portOccs (Cat.plusProgram ws) Q w ∧
        ∀ p < Cat.qLen ws Q, Cat.pLen ws L + Cat.occPos ws Q kd p = Cat.pLen ws L' + Cat.occPos ws Q kd' p) ∨
      ∀ p < Cat.qLen ws Q, ∀ x, TA[Cat.pLen ws L' + Cat.occPos ws Q kd' p]? = some x → ¬ S x) :
    IfaceS Cat ws c o Q S TA SB := by
  intro k x y hx hy hS
  refine ⟨fun B p hB hp hBx => ?_, fun B' p hB' hp hBy => ?_⟩
  · subst hBx
    obtain ⟨L, w, R, kd, hW, hkd, rfl, hlet⟩ := hSA.1 B p k hB hp hx
    obtain ⟨L', w', R', kd', hW', hkd', hpos⟩ := hM L w R kd hW hkd
    obtain ⟨B', hB', hlet'⟩ := hSB.2 L' w' R' kd' hW' hkd'
    refine ⟨B', hB', ?_, Relation.EqvGen.rel _ _ ⟨hB, hB', .inl (stepO_tied hc hl hlet hlet' hpos)⟩⟩
    have := hlet' p hp
    rw [hpos p hp, hy] at this
    exact (Option.some.inj this).symm
  · subst hBy
    obtain ⟨L', w', R', kd', hW', hkd', rfl, hlet'⟩ := hSB.1 B' p k hB' hp hy
    rcases hU L' w' R' kd' hW' hkd' with ⟨L, w, R, kd, hW, hkd, hpos⟩ | hno
    · obtain ⟨B, hB, hlet⟩ := hSA.2 L w R kd hW hkd
      refine ⟨B, hB, ?_, Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _
        ⟨hB, hB', .inl (stepO_tied hc hl hlet hlet' fun p hp => (hpos p hp).symm)⟩)⟩
      have := hlet p hp
      rw [hpos p hp, hx] at this
      exact (Option.some.inj this).symm
    · exact absurd hS (hno p hp x hx)

/-- **The joins at an interface read by ports on both sides, the ports carrying the occurrences both ways.** -/
theorem ifaceOn_tied {c : CExpr P.R.signature} {o Q : ℕ} {T₁ T₂ S₁ S₂ TA SB : List (ℕ × ℕ)} {WA WB : List (ℕ × Bool)}
    (hc : (T₁ ++ TA ++ T₂, S₁ ++ SB ++ S₂) ∈ compPairs (Cat.plusProgram ws) c o) (hl : T₁.length = S₁.length)
    (hA : SideTied Cat ws c o Q TA WA) (hB : SideTied Cat ws c o Q SB WB) (hM : PortMap Cat ws Q WA WB)
    (hM' : PortMap Cat ws Q WB WA) : IfaceOn Cat ws c o Q TA SB := by
  have h := ifaceS_tied (S := fun _ => True) hc hl hA hB hM fun L' w' R' kd' hW hk => by
    obtain ⟨L, w, R, kd, h1, h2, h3⟩ := hM' L' w' R' kd' hW hk
    exact .inl ⟨L, w, R, kd, h1, h2, fun p hp => h3 p hp⟩
  exact fun k x y hx hy => h k x y hx hy trivial

end SymPlGH.Paper.Section14Record
