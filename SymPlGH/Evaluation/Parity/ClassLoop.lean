module

public import SymPlGH.Evaluation.Parity.ClassNet
public import SymPlGH.FiniteType.Powers

/-!
# Loops in class networks

See Section 17. A loop is drawn as an edge
between two adjacent marks followed by the identification of those
marks (the ordered copy gathering). At a core with diagonal
one a loop has class factor one and raises the degree by two.
-/

@[expose] public section

set_option linter.unusedSimpArgs false

noncomputable section

namespace SymPlGH.Evaluation.Parity

open PlanarHom SymPlGH SymPlGH.FiniteType SymPlGH.Assembly
open scoped BigOperators

variable {C K : Type} [Fintype C] [Field K]

/-- Identifying the last two marks keeps the degrees of the others and
adds the two last degrees. -/
theorem degTensors_gather2 {M : Matrix C C K} {a : ℕ} {d : Fin (a + (1 + 1)) → ℕ}
    {f : (Fin (a + (1 + 1)) → C) → K} (hf : f ∈ degTensors M (a + (1 + 1)) d) :
    (fun pins : Fin (a + 1) → C => f (copyGatherPins (b := 1) pins)) ∈
      degTensors M (a + 1) (Fin.lastCases (d (Fin.natAdd a 0) + d (Fin.natAdd a 1))
        (fun i => d (Fin.castAdd (1 + 1) i))) := by
  obtain ⟨V, E, _, _, G, ⟨D⟩, hdeg, rfl⟩ := hf
  refine ⟨V, E, inferInstance, inferInstance, copyGatherGraph G, ⟨D.gatherCopyTail⟩,
    fun i => ?_, ?_⟩
  · refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.lastCases_last]
      rw [ copyGather_degree_root, Fin.sum_univ_two, hdeg, hdeg]
    · simp only [Fin.lastCases_castSucc]
      have := copyGather_degree_kept G j
      rw [show (Fin.castSucc j : Fin (a + 1)) = Fin.castAdd 1 j from rfl, this, hdeg]
  · funext pins
    have colour (g : V → C) (v : Fin (a + (1 + 1)) ⊕ V) :
        Sum.elim pins g (copyGatherVertex v) = Sum.elim (copyGatherPins (b := 1) pins) g v := by
      rcases v with i | v
      · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
        · simp only [copyGatherVertex_kept, Sum.elim_inl, copyGatherPins, Fin.append_left,
            Function.comp_apply]
        · simp only [copyGatherVertex_merged, Sum.elim_inl, copyGatherPins, Fin.append_right]
      · rfl
    simp only [boundaryGraphValue, copyGatherGraph, Function.comp_apply, colour]

variable {q : ℕ} {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : OrdinaryLift fun x y => ι (M x y)}

/-- The entries of a list with two appended names. -/
theorem get_append_pair (rest : List ℕ) (x1 x2 : ℕ) (i : Fin (rest ++ [x1, x2]).length) :
    (rest ++ [x1, x2]).get i =
      if h : i.val < rest.length then rest[i.val] else if i.val = rest.length then x1 else x2 := by
  simp only [List.get_eq_getElem]
  split_ifs with h1 h2
  · rw [List.getElem_append_left h1]
  · rw [List.getElem_append_right (by omega)]
    simp [h2]
  · have hi := i.isLt
    simp only [List.length_append, List.length_cons, List.length_nil] at hi
    rw [List.getElem_append_right (by omega)]
    have : i.val - rest.length = 1 := by omega
    simp [this]

/-- The entries of a list with one appended name. -/
theorem get_append_single (rest : List ℕ) (x2 : ℕ) (j : Fin (rest ++ [x2]).length) :
    (rest ++ [x2]).get j = if h : j.val < rest.length then rest[j.val] else x2 := by
  simp only [List.get_eq_getElem]
  split_ifs with h1
  · rw [List.getElem_append_left h1]
  · have hj := j.isLt
    simp only [List.length_append, List.length_cons, List.length_nil] at hj
    rw [List.getElem_append_right (by omega)]
    have : j.val - rest.length = 0 := by omega
    simp [this]

/-- The positions of the gathered copy pins. -/
theorem copyGatherPins_val {α : Type} {a : ℕ} (P : Fin (a + 1) → α) (j : Fin (a + (1 + 1))) :
    copyGatherPins (b := 1) P j = P ⟨if j.val < a then j.val else a, by split_ifs <;> omega⟩ := by
  refine Fin.addCases (fun k => ?_) (fun k => ?_) j
  · simp only [copyGatherPins, Fin.append_left, Function.comp_apply, Fin.val_castAdd, k.isLt,
      ite_true]
    rfl
  · simp only [copyGatherPins, Fin.append_right, Fin.val_natAdd]
    congr 1
    ext
    simp

/-- The position of an old mark after identifying the last two. -/
def gatherPos (rest : List ℕ) (x1 x2 : ℕ) (i : Fin (rest ++ [x1, x2]).length) :
    Fin (rest ++ [x2]).length :=
  ⟨if i.val < rest.length then i.val else rest.length, by
    simp only [List.length_append, List.length_cons, List.length_nil]; split_ifs <;> omega⟩

/-- The entries at the gathered positions. -/
theorem get_gatherPos (rest : List ℕ) (x1 x2 : ℕ) (i : Fin (rest ++ [x1, x2]).length) :
    (rest ++ [x2]).get (gatherPos rest x1 x2 i) =
      if i.val < rest.length then (rest ++ [x1, x2]).get i else x2 := by
  rw [get_append_single, get_append_pair]
  simp only [gatherPos]
  split_ifs <;> first | rfl | omega

/-- **Identifying the last two marks** into the last one. -/
theorem ClassNet.gatherLast {rest : List ℕ} {x1 x2 : ℕ} {d : ℕ → ℕ}
    {g : (ℕ → Fin L.order) → ℂ} (h : ClassNet ι L (rest ++ [x1, x2]) d g) :
    ClassNet ι L (rest ++ [x2]) (fun nm => if nm = x2 then d x1 + d x2 else d nm)
      (fun v => g (Function.update v x1 (v x2))) := by
  obtain ⟨hw, hl, f, hf, κ, hκ, hval⟩ := h
  have hsub : (rest ++ [x2]).Sublist (rest ++ [x1, x2]) :=
    List.Sublist.append_left (by simp) rest
  have hw' : (rest ++ [x2]).Nodup := hw.sublist hsub
  have hnd := hw
  rw [List.nodup_append] at hnd
  obtain ⟨-, h12, hdisj⟩ := hnd
  have hx12 : x1 ≠ x2 := by simpa using h12
  have hx1 : x1 ∉ rest := fun hm => hdisj x1 hm x1 (by simp) rfl
  have hx2 : x2 ∉ rest := fun hm => hdisj x2 hm x2 (by simp) rfl
  refine ⟨hw', fun v v' hv => hl _ _ fun nm hnm => ?_, ?_⟩
  · have e2 : v x2 = v' x2 := hv x2 (by simp)
    by_cases h1 : nm = x1
    · subst h1; simp [e2]
    · rw [Function.update_of_ne h1, Function.update_of_ne h1]
      apply hv
      simp only [List.mem_append, List.mem_cons, List.mem_singleton, List.not_mem_nil,
        or_false] at hnm ⊢
      tauto
  have hlen1 : (rest ++ [x1, x2]).length = rest.length + (1 + 1) := by simp
  have hlen2 : rest.length + 1 = (rest ++ [x2]).length := by simp
  have h1 := degTensors_cast hf hlen1
  have h2 := degTensors_gather2 h1
  have h3 := degTensors_cast h2 hlen2
  have hfun : (fun y : Fin (rest ++ [x2]).length → Fin q =>
      f ((copyGatherPins (b := 1) (y ∘ Fin.cast hlen2)) ∘ Fin.cast hlen1)) =
      fun y => f (y ∘ gatherPos rest x1 x2) := by
    funext y
    congr 1
    funext i
    simp only [Function.comp_apply, copyGatherPins_val, Fin.val_cast]
    rfl
  have hgP : ∀ i : Fin (rest ++ [x1, x2]).length, (rest ++ [x1, x2]).get i ≠ x1 → (rest ++ [x2]).get (gatherPos rest x1 x2 i) = (rest ++ [x1, x2]).get i := by
    intro i hi
    rw [get_gatherPos]
    split_ifs with hlt
    · rfl
    · rw [get_append_pair] at hi ⊢
      simp only [hlt, ↓reduceDIte] at hi ⊢
      split_ifs at hi ⊢ with heq
      · exact absurd rfl hi
      · rfl
  have hlenw : (rest ++ [x1, x2]).length = rest.length + 2 := by simp
  have hlenw' : (rest ++ [x2]).length = rest.length + 1 := by simp
  refine ⟨fun y => f (y ∘ gatherPos rest x1 x2), degTensors_congr h3 ?_ hfun, κ, hκ, fun y => ?_⟩
  · funext j
    simp only [Function.comp_apply]
    by_cases hj : j.val < rest.length
    · have e : Fin.cast hlen2.symm j = Fin.castSucc ⟨j.val, hj⟩ := Fin.ext rfl
      rw [e, Fin.lastCases_castSucc]
      have g1 : (rest ++ [x1, x2]).get (Fin.cast hlen1.symm (Fin.castAdd (1 + 1) ⟨j.val, hj⟩)) = rest[j.val] := by
        rw [get_append_pair]; simp [hj]
      have g2 : (rest ++ [x2]).get j = rest[j.val] := by rw [get_append_single]; simp [hj]
      have hne : rest[j.val] ≠ x2 := fun e => hx2 (e ▸ List.getElem_mem hj)
      rw [g1, g2, ite_f hne]
    · have e : Fin.cast hlen2.symm j = Fin.last rest.length := by
        ext; simp; have := j.isLt; omega
      rw [e, Fin.lastCases_last]
      have g1 : (rest ++ [x1, x2]).get (Fin.cast hlen1.symm (Fin.natAdd rest.length 0)) = x1 := by
        rw [get_append_pair]; simp
      have g1' : (rest ++ [x1, x2]).get (Fin.cast hlen1.symm (Fin.natAdd rest.length 1)) = x2 := by
        rw [get_append_pair]; simp
      have g2 : (rest ++ [x2]).get j = x2 := by rw [get_append_single]; simp [hj]
      rw [g1, g1', g2, ite_t rfl]
  · rw [hval]
    congr 1
    · congr 1
      rw [← Finset.prod_fiberwise Finset.univ (gatherPos rest x1 x2)]
      refine Finset.prod_congr rfl fun j _ => ?_
      have hfib : ∀ i ∈ Finset.univ.filter (fun i => gatherPos rest x1 x2 i = j),
          L.rowPhase ((y ∘ gatherPos rest x1 x2) i) ^ d ((rest ++ [x1, x2]).get i) =
            L.rowPhase (y j) ^ d ((rest ++ [x1, x2]).get i) := by
        intro i hi
        show L.rowPhase (y (gatherPos rest x1 x2 i)) ^ _ = _
        rw [(Finset.mem_filter.mp hi).2]
      rw [Finset.prod_congr rfl hfib, Finset.prod_pow_eq_pow_sum]
      congr 1
      by_cases hj : j.val < rest.length
      · have hset : Finset.univ.filter (fun i => gatherPos rest x1 x2 i = j) =
            {(⟨j.val, by simp; omega⟩ : Fin (rest ++ [x1, x2]).length)} := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            gatherPos, Fin.ext_iff]
          constructor
          · intro e; split_ifs at e with h <;> omega
          · intro e; rw [e]; simp [hj]
        rw [hset, Finset.sum_singleton, get_append_pair, get_append_single]
        simp only [hj, ↓reduceDIte]
        have hne : rest[j.val] ≠ x2 := fun e => hx2 (e ▸ List.getElem_mem hj)
        rw [ite_f hne]
      · have hjv : j.val = rest.length := by have := j.isLt; simp at this; omega
        have hset : Finset.univ.filter (fun i => gatherPos rest x1 x2 i = j) =
            {(⟨rest.length, by simp⟩ : Fin (rest ++ [x1, x2]).length),
              ⟨rest.length + 1, by simp⟩} := by
          ext i
          have := i.isLt
          simp only [List.length_append, List.length_cons, List.length_nil] at this
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, gatherPos, Fin.ext_iff, hjv]
          constructor
          · intro e; split_ifs at e with h <;> omega
          · rintro (e | e) <;> rw [e] <;> simp
        rw [hset, Finset.sum_pair (by simp [Fin.ext_iff]), get_append_pair, get_append_pair,
          get_append_single]
        simp [hj, hjv]
    · apply hl
      intro nm hnm
      obtain ⟨i, rfl⟩ := List.get_of_mem hnm
      rw [assign_get L hw]
      by_cases hi : (rest ++ [x1, x2]).get i = x1
      · rw [hi, Function.update_self]
        have hge : ¬ i.val < rest.length := by
          intro hlt
          rw [get_append_pair] at hi
          simp only [hlt, ↓reduceDIte] at hi
          exact hx1 (hi ▸ List.getElem_mem hlt)
        have e2 : (rest ++ [x2]).get (gatherPos rest x1 x2 i) = x2 := by
          rw [get_gatherPos]; simp [hge]
        have := assign_get L hw' y (gatherPos rest x1 x2 i)
        rw [e2] at this
        exact this.symm
      · rw [Function.update_of_ne hi, ← hgP i hi, assign_get L hw']
        rfl

/-- **Moving a block of marks to the end.** -/
theorem ClassNet.rotateAppend {d : ℕ → ℕ} {g : (ℕ → Fin L.order) → ℂ} :
    ∀ (w1 w2 : List ℕ), ClassNet ι L (w1 ++ w2) d g → ClassNet ι L (w2 ++ w1) d g
  | [], w2, h => by simpa using h
  | x :: t, w2, h => by
    have h1 : ClassNet ι L ((t ++ w2) ++ [x]) d g := ClassNet.rotate (n0 := x) (rest := t ++ w2) h
    rw [List.append_assoc] at h1
    have h2 := ClassNet.rotateAppend t (w2 ++ [x]) h1
    simpa using h2

/-- **A loop at the first mark**: at a core with diagonal one it raises
the degree by two and keeps the class value. -/
theorem ClassNet.loop (hdiag : ∀ a, L.core a a = 1) {x y : ℕ} {rest : List ℕ} {d : ℕ → ℕ}
    {g : (ℕ → Fin L.order) → ℂ} (h : ClassNet ι L (x :: rest) d g) (hy : y ∉ x :: rest)
    (hdy : d y = 0) :
    ClassNet ι L (x :: rest) (fun nm => if nm = x then d x + 2 else d nm) g := by
  have hyx : y ≠ x := fun e => hy (e ▸ List.mem_cons_self)
  have s1 := h.prepend hy hdy
  have s2 := s1.edge 1
  have s3 := ClassNet.rotateAppend [y, x] rest s2
  have s4 := ClassNet.gatherLast (rest := rest) (x1 := y) (x2 := x) s3
  have s5 := ClassNet.rotateAppend rest [x] s4
  refine (s5.congr fun v => ?_).congr_deg fun nm hnm => ?_
  · simp only [Function.update_self, Function.update_of_ne (Ne.symm hyx), hdiag, one_pow, mul_one]
    apply h.local'
    intro nm hnm
    have : nm ≠ y := fun e => hy (e ▸ hnm)
    rw [Function.update_of_ne this]
  · simp only [List.singleton_append] at hnm
    by_cases e : nm = x
    · rw [e]; simp [addDeg, hyx, Ne.symm hyx]; omega
    · have hny : nm ≠ y := fun e' => hy (e' ▸ hnm)
      simp [addDeg, e, hny]

end SymPlGH.Evaluation.Parity
