module

public import SymPlGH.Paper.Section14PlusDetachedSimCrossLeft

/-!
# The crossing of a colour letter from the right keeps the letters of the string (Section 14.10, Lemma 14.47)

In `PlusCatalogue.crossLeftRev` of a list of ports, the letter `k + 1` of the target carries the letter `k` of the
string, the letter `0` the colour letter (`crossLeftIdx_tgt`); the crossings at its tables pass a letter of the string
from the source to the target on the same letter of the string (`crossLeftIdx_table`), and it has no reader
(`crossLeft_leaf_strand`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Paper.Section14Composite

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram ws

theorem crossLeftRev_leafCount_cons (s c0 : Bool) (q : ℕ × Bool) (rest : List (ℕ × Bool)) :
    leafCount (PlusCatalogue.crossLeftRev Cat ws s c0 (q :: rest)) =
      leafCount (Cat.idPorts ws rest.reverse) + 1 + leafCount (PlusCatalogue.crossLeftRev Cat ws s c0 rest) + 1 := by
  simp [PlusCatalogue.crossLeftRev, PlusCatalogue.crossLeft1, PlusCatalogue.crossProgram, leafCount]; omega

theorem clIdPorts_leaf : ∀ (ps : List (ℕ × Bool)) (o : ℕ), ∀ e ∈ leavesFrom (Cat.idPorts ws ps) o,
    ∃ w, e.2 = .identity w
  | [], o, e, he => by simp [PlusCatalogue.idPorts, leavesFrom] at he; exact ⟨_, by rw [he]⟩
  | [p], o, e, he => by simp [PlusCatalogue.idPorts, leavesFrom] at he; exact ⟨_, by rw [he]⟩
  | p :: q :: ps, o, e, he => by
      simp only [PlusCatalogue.idPorts, leavesFrom, List.mem_append, List.mem_singleton] at he
      rcases he with he | he
      · exact ⟨_, by rw [he]⟩
      · exact clIdPorts_leaf (q :: ps) _ e he

/-- **The letters of the target of the crossing from the right**: the letter `0` is the colour letter, the letter
`k + 1` carries the letter `k` of the string. -/
theorem crossLeftIdx_tgt {s c0 : Bool} (hcol : Cat.colourLetter s c0 ∈ Cat.letters) :
    ∀ (ps : List (ℕ × Bool)) (o k : ℕ) (x : (ℕ × ℕ) × Bool),
      (runTgt 𝐖 (PlusCatalogue.crossLeftRev Cat ws s c0 ps) o)[k]? = some x →
      o ≤ x.1.1 ∧ x.1.1 < o + leafCount (PlusCatalogue.crossLeftRev Cat ws s c0 ps) ∧
      crossLeftIdx Cat ws s c0 ps o x.1 = if k = 0 then none else some (k - 1)
  | [], o, k, x, hx => by
      simp only [PlusCatalogue.crossLeftRev, runTgt, lettersAt, colourPort_length hcol, List.range_one,
        List.map_cons, List.map_nil] at hx
      rcases k with _ | k
      · simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
        subst hx
        simp [crossLeftIdx, leafCount, PlusCatalogue.crossLeftRev]
      · simp at hx
  | q :: rest, o, k, x, hx => by
      change (runTgt 𝐖 (.comp (.tensor (Cat.idPorts ws rest.reverse) (Cat.crossProgram ws s c0 q))
        (.tensor (PlusCatalogue.crossLeftRev Cat ws s c0 rest) (.identity q))) o)[k]? = some x at hx
      simp only [runTgt, PlusCatalogue.crossProgram, leafCount] at hx
      have hT := crossLeftRev_tgt_length (ws := ws) hcol rest
        (o + (leafCount (Cat.idPorts ws rest.reverse) + 1))
      rw [crossLeftRev_leafCount_cons]
      by_cases hk : k < 1 + (portLens 𝐖 rest.reverse).sum
      · rw [List.getElem?_append_left (by rw [hT]; exact hk)] at hx
        obtain ⟨hlo, hhi, hid⟩ := crossLeftIdx_tgt hcol rest _ k x hx
        refine ⟨by omega, by omega, ?_⟩
        rw [crossLeftIdx_rec q rest o x.1 (by omega) (by omega)]
        simpa only [Nat.add_assoc] using hid
      · rw [List.getElem?_append_right (by rw [hT]; omega), hT] at hx
        simp only [lettersAt, List.getElem?_map, Option.map_eq_some_iff] at hx
        obtain ⟨t, ht, rfl⟩ := hx
        obtain ⟨htl, htv⟩ := List.getElem?_eq_some_iff.mp ht
        simp only [List.length_range] at htl
        simp only [List.getElem_range] at htv
        subst htv
        refine ⟨by simp only; omega, by simp only; omega, ?_⟩
        have hpc := portLens_sum_reverse_cons (Cat := Cat) (ws := ws) q rest
        rw [crossLeftIdx]
        dsimp only
        split_ifs <;> first | rfl | (exfalso; omega) | (congr 1; omega)

/-- **The leaves of the crossing from the right**: at a table, a crossing that passes keeps the letter of the string;
there is no reader and no selection. -/
theorem crossLeftIdx_table {s c0 : Bool} :
    ∀ (ps : List (ℕ × Bool)), (∀ q ∈ ps, q.1 < Cat.n1 ws) → ∀ (o o' : ℕ) (e : CExpr P.R.signature),
      (o', e) ∈ leavesFrom (PlusCatalogue.crossLeftRev Cat ws s c0 ps) o →
      (∀ l sp tp j, e = .table l sp tp → j < (portWordAt 𝐖 tp).length → plusPasses 𝐖 l sp tp j →
        crossLeftIdx Cat ws s c0 ps o (o', tableCont 𝐖 sp (portWordAt 𝐖 sp).length j) =
          crossLeftIdx Cat ws s c0 ps o (o', (portWordAt 𝐖 sp).length + j)) ∧
      (∀ a, e ≠ .read a) ∧ (∀ a, e ≠ .select [a])
  | [], _, o, o', e, he => by
      simp only [PlusCatalogue.crossLeftRev, leavesFrom, List.mem_singleton, Prod.mk.injEq] at he
      obtain ⟨-, rfl⟩ := he
      refine ⟨(fun _ _ _ _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h)⟩
  | q :: rest, hps, o, o', e, he => by
      have hq : q.1 < Cat.n1 ws := hps q (by simp)
      have hrest : ∀ q' ∈ rest, q'.1 < Cat.n1 ws := fun q' h => hps q' (List.mem_cons_of_mem _ h)
      have hsl := catAddr_port_length'' (Cat := Cat) (ws := ws) hq s c0 true
      have htl := catAddr_port_length'' (Cat := Cat) (ws := ws) hq s c0 false
      change (o', e) ∈ leavesFrom (.comp (.tensor (Cat.idPorts ws rest.reverse) (Cat.crossProgram ws s c0 q))
        (.tensor (PlusCatalogue.crossLeftRev Cat ws s c0 rest) (.identity q))) o at he
      simp only [leavesFrom, List.mem_append, PlusCatalogue.crossProgram, leafCount, List.mem_singleton,
        Prod.mk.injEq] at he
      rcases he with (he | ⟨rfl, rfl⟩) | (he | ⟨rfl, rfl⟩)
      · obtain ⟨p, hp⟩ := clIdPorts_leaf (Cat := Cat) (ws := ws) rest.reverse o (o', e) he
        simp only at hp
        subst hp
        exact ⟨(fun _ _ _ _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h)⟩
      · refine ⟨?_, (fun _ h => by cases h), (fun _ h => by cases h)⟩
        intro l sp tp j h hj hpass
        simp only [CExpr.table.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        obtain ⟨hj0, hcont⟩ := hpass
        rw [hcont]
        rw [htl] at hj
        rw [crossLeftIdx, crossLeftIdx]
        dsimp only
        rw [hsl]
        split_ifs <;> first | rfl | (exfalso; omega) | (congr 1; omega)
      · obtain ⟨h1, h2, h3⟩ := crossLeftIdx_table rest hrest _ o' e he
        refine ⟨?_, h2, h3⟩
        intro l sp tp j h hj hpass
        have hb := leavesFrom_bound (PlusCatalogue.crossLeftRev Cat ws s c0 rest) _ (o', e) he
        simp only at hb
        rw [crossLeftIdx_rec q rest o _ (by simp; omega) (by simp; omega),
          crossLeftIdx_rec q rest o _ (by simp; omega) (by simp; omega)]
        exact h1 l sp tp j h hj hpass
      · exact ⟨(fun _ _ _ _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h)⟩

/-- **The steps at the leaves of the crossing from the right keep the letter of the string.** -/
theorem crossLeft_leaf_strand {s c0 : Bool} {ps : List (ℕ × Bool)} (hps : ∀ q ∈ ps, q.1 < Cat.n1 ws)
    {cT : CExpr P.R.signature} {o i vb : ℕ} (ht : PosAt cT (PlusCatalogue.crossLeftRev Cat ws s c0 ps) o i vb)
    {st : FlowStep} {x z : ℕ × ℕ}
    (hs : StepJoins 𝐖 (plusPasses 𝐖) cT st x z) (hn : ∀ j k, st ≠ .band j k)
    (hlo : o ≤ x.1) (hhi : x.1 < o + leafCount (PlusCatalogue.crossLeftRev Cat ws s c0 ps)) :
    crossLeftIdx Cat ws s c0 ps o x = crossLeftIdx Cat ws s c0 ps o z ∧
      o ≤ z.1 ∧ z.1 < o + leafCount (PlusCatalogue.crossLeftRev Cat ws s c0 ps) := by
  cases st with
  | band j k => exact (hn j k rfl).elim
  | cross o' j =>
      obtain ⟨l, sp, tp, he, hj, hpass, rfl, rfl⟩ := hs
      have he' := ht.leaf_of_range he hlo hhi
      exact ⟨(crossLeftIdx_table ps hps o o' _ he').1 l sp tp j rfl hj hpass, hlo, hhi⟩
  | read o' =>
      obtain ⟨⟨a, ha | ha⟩, rfl, rfl⟩ := hs
      · have he' := ht.leaf_of_range ha hlo hhi
        exact ((crossLeftIdx_table ps hps o o' _ he').2.1 a rfl).elim
      · have he' := ht.leaf_of_range (freeSelects_sub _ _ _ ha) hlo hhi
        exact ((crossLeftIdx_table ps hps o o' _ he').2.2 a rfl).elim

end SymPlGH.Paper.Section14Record
