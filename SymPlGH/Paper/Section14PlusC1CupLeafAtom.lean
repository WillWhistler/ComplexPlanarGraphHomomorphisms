module

public import SymPlGH.Paper.Section14PlusDiscFamilyLocalTurn
public import SymPlGH.Paper.Section14RecordPlusRunsOffset

/-!
# A cup leaf of a local tensor in its port comes from a cup (Lemma 14.36)

In a local tensor in its port whose parts have their shapes, a cup leaf on a listed letter off the colour wires is a
letter of one of its cups: the cups of the local tensors of the discs are on colour wires (`localPiece_turnColour`),
and its other parts are cups (`cupAtom_of_leaf`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {r : Record}

theorem cupPorts_leaf_cases {ws : WordProgram} :
    ∀ (ps : List (ℕ × Bool)) (o : ℕ) (e : ℕ × CExpr P.R.signature), e ∈ leavesFrom (Cat.cupPorts ws ps) o →
      (∃ q, e.2 = .identity q) ∨ ∃ j q, ps[j]? = some q ∧ e = (o + 2 * j, .cup q)
  | [], o, e, h => by
    simp only [PlusCatalogue.cupPorts, leavesFrom, List.mem_singleton] at h
    exact .inl ⟨_, by rw [h]⟩
  | [p], o, e, h => by
    simp only [PlusCatalogue.cupPorts, leavesFrom, List.mem_singleton] at h
    exact .inr ⟨0, p, rfl, h⟩
  | p :: q :: ps, o, e, h => by
    simp only [PlusCatalogue.cupPorts, leavesFrom, List.mem_append, leafCount, List.mem_singleton] at h
    rcases h with h | h | h | h
    · exact .inr ⟨0, p, rfl, h⟩
    · exact .inl ⟨_, by rw [h]⟩
    · rcases cupPorts_leaf_cases (q :: ps) (o + 1 + 1) e h with h | ⟨j, v, hj, he⟩
      · exact .inl h
      · exact .inr ⟨j + 1, v, hj, by rw [he, show o + 2 * (j+1) = o + 1 + 1 + 2*j by omega]⟩
    · exact .inl ⟨_, by rw [h]⟩

theorem inPort_part_cup {ws : WordProgram} {t : Term Letter (Piece P)} (ht : InPort (plusKinds Cat ws) t)
    {a : Piece P} (ha : a ∈ t.parts) (hk : a.kind ≠ .local) :
    ∃ X, a = (plusKinds Cat ws).cup X := by
  induction ht with
  | ident w => simp [Term.parts] at ha
  | cup X => exact ⟨X, List.mem_singleton.mp ha⟩
  | atom b h => exact absurd ((List.mem_singleton.mp ha : a = b).symm ▸ h) hk
  | tensor _ _ ih₁ ih₂ => exact (List.mem_append.mp ha).elim ih₁ ih₂

set_option maxHeartbeats 1000000 in
/-- **A cup leaf on a listed letter off the colour wires, in a local tensor in its port, is a letter of one of its
cups.** -/
theorem cupAtom_of_leaf (hinj : Cat.LettersApart) {t : Term Letter (Piece P)} (ht : InPort (plusKinds Cat r.program) t)
    (hs : AtomShapes Cat r.program t) {jloc : ℕ} {a : Letter}
    (hl : (jloc, CExpr.cup (Cat.leafAddr r.program a, false)) ∈ leavesFrom (flatten Cat r.program t) 0)
    (ha : a ∈ Cat.letters) (hc : Cat.isColour a = false) :
    ∃ X o' j, ((plusKinds Cat r.program).cup X, o') ∈ atomsAt Cat r.program t 0 ∧ X[j]? = some a ∧
      jloc = o' + 2 * j := by
  rcases leavesFrom_flatten (Cat := Cat) (wsr := r.program) t 0 _ hl with ⟨⟨b, o'⟩, hb, hleaf⟩ | ⟨q, hq⟩
  · have hm := (mem_atomsAt_iff Cat r.program t 0 b).mp ⟨o', hb⟩
    have hsh := ((atomShapes_iff Cat r.program t).mp hs).1 b hm
    by_cases hk : b.kind = .local
    · exfalso
      obtain ⟨hsb, -, -, hloc⟩ := hsh.1 hk
      rw [leavesFrom_offset] at hleaf
      obtain ⟨⟨e1, e2⟩, he, hee⟩ := List.mem_map.mp hleaf
      simp only [Prod.mk.injEq] at hee
      obtain ⟨rfl, rfl⟩ := hee
      have hX : ColTables Cat r.program b.expr := startBlocks_colTablesAt Cat r.program hsb 0
      have hturn := localPiece_turnColour hinj hX hloc (subAt_self _) _ he (e1, 0)
        (.inl ⟨_, rfl, by simp [runTgt, lettersAt, portWordAt, Cat.word_leafAddr r.program a ha]⟩)
      unfold ColourTurnC at hturn
      have hcol := colAt_of_mem (Cat := Cat) (ws := r.program) (leavesFrom_nodup b.expr 0) he 0
      simp only at hcol
      rw [hcol] at hturn
      simp [leafLetterF, portWordAt, Cat.word_leafAddr r.program a ha, colF, colourW_letter hinj ha, hc] at hturn
    obtain ⟨X, rfl⟩ := inPort_part_cup ht hm hk
    rcases cupPorts_leaf_cases (Cat := Cat) (ws := r.program) (leafPorts Cat r.program X) o' _ hleaf with
      ⟨q, hq⟩ | ⟨j, q, hj, hjq⟩
    · cases hq
    · rw [leafPorts, List.getElem?_map] at hj
      obtain ⟨a', hja, rfl⟩ := Option.map_eq_some_iff.mp hj
      simp only [Prod.mk.injEq, CExpr.cup.injEq] at hjq
      obtain ⟨hjl, hq⟩ := hjq
      have hal : a' ∈ Cat.letters := hsh.2.2.2 a' (List.mem_append_left _ (List.mem_of_getElem? hja))
      have e1 := Cat.word_leafAddr r.program a ha
      have e2 := Cat.word_leafAddr r.program a' hal
      have haa : a' = a := by
        have := hq.1
        rw [this, e2] at e1
        exact List.singleton_inj.mp e1
      subst haa
      exact ⟨X, o', j, hb, hja, hjl⟩
  · cases hq
