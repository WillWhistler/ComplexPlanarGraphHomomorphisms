module

public import SymPlGH.Paper.Section14RecordPlusRunsChainTopsPlus
public import SymPlGH.Paper.Section14RecordPlusRunsChainPublicStarts

/-!
# The ports of the bends of `D⁺` on literal letters (Section 14.10, Lemma 14.47)

The node at the address of a node of the flattened program is the last node of its block: the empty node, a
concatenation, or a dual, never a literal letter (`flatD_flatAddrD_not_letter`). The ports of `D⁺` stand at base
addresses, at concatenations with a colour letter, or at transports; so a bend of `D⁺` on a port whose node is a
literal letter is on a port of the catalogue, from `n₀` on (`Record.bendPort_n0_le`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

/-! ## The nodes at the addresses of the flattened program -/

section Flat

variable (wl : ℕ → Word)

/-- **A decorated node that is no literal letter.** -/
def NotLetD : DecoNode → Prop
  | .letter _ => False
  | _ => True

theorem notLetD_spellD_last (L : ℕ → ℕ × ℕ) (b : ℕ) :
    ∀ w : Word, NotLetD ((spellD L b w).getD (3 * w.length) .empty)
  | [] => by simp [spellD, NotLetD]
  | x :: w => by
      have hl := length_spellD L b w
      simp only [spellD, List.length_cons]
      rw [List.getD_append_right _ _ _ _ (by omega), hl]
      have : 3 * (w.length + 1) - (3 * w.length + 1) = 2 := by omega
      rw [this]
      simp [NotLetD]

theorem notLetD_blockD_last (lab : ℕ → ℕ → ℕ × ℕ) (A : List ℕ) (b i : ℕ) (n : WordNode ℕ ℕ) :
    NotLetD ((blockD wl lab A b i n).getD (blockLen wl n - 1) .empty) := by
  cases n with
  | empty => simp [blockD, blockLen, NotLetD]
  | letter c o =>
      simp only [blockD, blockLen, Nat.add_sub_cancel]
      exact notLetD_spellD_last _ _ _
  | cat l r => simp [blockD, blockLen, NotLetD]
  | dual j => simp [blockD, blockLen, NotLetD]

theorem notLetD_blocksFrom (lab : ℕ → ℕ → ℕ × ℕ) (A : List ℕ) :
    ∀ (rest : WordProgram) (pre : DecoProgram) (i : ℕ), ∀ a ∈ addrsFrom wl pre.length rest,
      NotLetD ((pre ++ blocksFrom wl lab A pre.length i rest).getD a .empty)
  | [], _, _, a, h => absurd h List.not_mem_nil
  | n :: rest, pre, i, a, h => by
      have hp := blockLen_pos wl n
      have hbl := length_blockD wl lab A pre.length i n
      simp only [blocksFrom, ← List.append_assoc]
      rcases List.mem_cons.mp h with rfl | h
      · rw [List.getD_append _ _ _ _ (by simp [hbl]; omega), List.getD_append_right _ _ _ _ (by omega)]
        have : pre.length + blockLen wl n - 1 - pre.length = blockLen wl n - 1 := by omega
        rw [this]
        exact notLetD_blockD_last wl lab A pre.length i n
      · have hlen : (pre ++ blockD wl lab A pre.length i n).length = pre.length + blockLen wl n := by
          simp [hbl]
        have := notLetD_blocksFrom lab A rest (pre ++ blockD wl lab A pre.length i n) (i + 1) a (by rw [hlen]; exact h)
        rwa [hlen] at this

/-- **The node at the address of a node of the flattened program is no literal letter.** -/
theorem flatD_flatAddrD_not_letter (ws : WordProgram) (l : ℕ) {c : ℕ} {o : Bool} :
    (flatD wl ws).getD (flatAddrD wl ws l) .empty ≠ .letter c o := by
  intro h
  have hd : NotLetD ((decoFlat wl (fun _ _ => (0, 0)) ws).getD (flatAddrD wl ws l) .empty) := by
    rcases Nat.lt_or_ge l ws.length with hl | hl
    · have hm : flatAddrD wl ws l ∈ addrsFrom wl ([DecoNode.empty] : DecoProgram).length ws := by
        unfold flatAddrD
        rw [List.getD_eq_getElem _ _ (by rw [length_addrsFrom]; exact hl)]
        exact List.getElem_mem _
      exact notLetD_blocksFrom wl _ _ ws [.empty] 0 _ hm
    · have h0 : flatAddrD wl ws l = 0 := by
        unfold flatAddrD
        rw [List.getD_eq_default _ _ (by rw [length_addrsFrom]; exact hl)]
      rw [h0]
      simp [decoFlat, NotLetD]
  unfold flatD eraseDecorated at h
  rcases Nat.lt_or_ge (flatAddrD wl ws l) (decoFlat wl (fun _ _ => (0, 0)) ws).length with hlt | hge
  · rw [List.getD_eq_getElem _ _ (by simpa using hlt), List.getElem_mapIdx] at h
    rw [List.getD_eq_getElem _ _ hlt] at hd
    revert hd h
    cases (decoFlat wl (fun _ _ => (0, 0)) ws)[flatAddrD wl ws l] <;> simp [NotLetD, DecoNode.eraseAt]
  · rw [List.getD_eq_default _ _ (by simpa using hge)] at h
    cases h

end Flat

/-! ## The ports of the bends -/

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record} {wl : ℕ → Word}

/-- **A bend of `D⁺` on a port whose node is a literal letter is on a port of the catalogue**, from `n₀` on. -/
theorem Record.bendPort_n0_le (htr : Cat.TransColour) (hcov : r.Covered Cat K)
    (hf : Cat.flat r.program = flatD wl r.program) (ha : ∀ i, Cat.flatAddr r.program i = flatAddrD wl r.program i)
    {o : ℕ} {q : ℕ × Bool}
    (hd : (o, CExpr.cup q) ∈ leavesFrom (Record.plusD Cat K r) 0 ∨ (o, CExpr.cap q) ∈ leavesFrom (Record.plusD Cat K r) 0)
    (hlit : isLitNode (Cat.plusProgram r.program) q.1 = true) : Cat.n0 r.program ≤ q.1 := by
  have hT : ∃ d, (o, d) ∈ leavesFrom (Record.plusTagged Cat K r).2 0 ∧ (d = .cup q ∨ d = .cap q) := by
    rcases hd with hd | hd
    · obtain ⟨c, hc, h | ⟨⟨i, j, o', a, -, -, hdd⟩, -⟩⟩ := leaf_tagged_of_plusD htr hcov hd
      · exact ⟨c, hc, Or.inl h.1⟩
      · rcases legD_shape (Cat := Cat) (K := K) (r := r) (i := i) (j := j) (o := o') (a := a) with h | h | h <;>
          rw [h] at hdd <;> cases hdd
    · obtain ⟨c, hc, h | ⟨⟨i, j, o', a, -, -, hdd⟩, -⟩⟩ := leaf_tagged_of_plusD htr hcov hd
      · exact ⟨c, hc, Or.inr h.1⟩
      · rcases legD_shape (Cat := Cat) (K := K) (r := r) (i := i) (j := j) (o := o') (a := a) with h | h | h <;>
          rw [h] at hdd <;> cases hdd
  obtain ⟨d, hc, hdq⟩ := hT
  have hA : Cat.PortAddr r.program q.1 :=
    portsIn_leafPorts (Record.tws Cat K r) (Cat.PortAddr r.program) _ 0 (Record.portsIn_plusTagged hcov) _ hc (0, q)
      (by rcases hdq with rfl | rfl <;> simp [leafPorts])
  rcases hA with (⟨i, hi⟩ | ⟨h0, -⟩) | ⟨q', b, s, c, af, hq, -⟩ | ⟨q', b, a, af, hq, -⟩
  · by_contra hlt
    rw [Nat.not_le] at hlt
    unfold isLitNode at hlit
    have hg := tws_getD_flat (Cat := Cat) (K := K) (r := r) hlt
    change (Cat.plusProgram r.program).getD q.1 .empty = _ at hg
    rw [hg, hf, hi, ha] at hlit
    split at hlit
    · rename_i c e he
      exact flatD_flatAddrD_not_letter wl r.program i he
    · cases hlit
  · exact h0
  · rw [hq]; unfold PlusCatalogue.catAddr PlusCatalogue.n1; omega
  · rw [hq]; unfold PlusCatalogue.transAddr PlusCatalogue.n1; omega

end SymPlGH.Paper.Section14Record
