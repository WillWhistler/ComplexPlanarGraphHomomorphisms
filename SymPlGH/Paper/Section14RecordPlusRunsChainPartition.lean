module

public import SymPlGH.Paper.Section14RecordPlusRunsChainProj

/-!
# The occurrences of a flattened node split into roots and slots (Lemma 14.40, (R3))

In the word of any node `P` of the program of the expansion, the occurrences of a flattened node `X` are, with their
multiplicities, the roots of `X` in `P` and the occurrences of the child slots of `X` inside the occurrences of the
flattened parents of `X` (`subOcc_perm`). With `subOcc_nodup`, an occurrence of positive length is a root or lies in
the occurrence of one slot, in exactly one way.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner

section Partition

variable (ws : WordProgram)

/-- The occurrences inside the word of `P` read through its two parts or its dual, from those `G` of its children,
for a node of `m` letters. -/
def armsW (m : ℕ) (G : ℕ → List (ℕ × Bool)) (P : ℕ) : List (ℕ × Bool) :=
  match ws.getD P .empty with
  | .cat a b => (if a < P then G a else []) ++
      (if b < P then (G b).map fun kd => (kd.1 + (if a < P then (ws.word a).length else 0), kd.2) else [])
  | .dual a => if a < P then (G a).map fun kd => ((ws.word a).length - kd.1 - m, !kd.2) else []
  | _ => []

theorem perm_of_count' {l l' : List (ℕ × Bool)} (h : ∀ a, l.count a = l'.count a) : l.Perm l' :=
  List.perm_iff_count.mpr h

theorem subOcc_unfold (Q P : ℕ) : subOcc ws Q (P + 1) P =
    (if P = Q then [(0, false)] else []) ++ armsW ws (ws.word Q).length (fun a => subOcc ws Q (a + 1) a) P := by
  rw [subOcc.eq_2]
  congr 1
  unfold armsW
  cases ws.getD P .empty with
  | cat a b =>
      simp only []
      split_ifs <;> (try rw [subOcc_fuel ws Q a P (a + 1) (by omega) (by omega)]) <;>
        (try rw [subOcc_fuel ws Q b P (b + 1) (by omega) (by omega)]) <;> rfl
  | dual a =>
      simp only []
      split_ifs <;> (try rw [subOcc_fuel ws Q a P (a + 1) (by omega) (by omega)]) <;> rfl
  | empty => rfl
  | letter _ _ => rfl

theorem armsW_congr (m : ℕ) {G G' : ℕ → List (ℕ × Bool)} (P : ℕ) (h : ∀ a < P, (G a).Perm (G' a)) :
    (armsW ws m G P).Perm (armsW ws m G' P) := by
  unfold armsW
  split
  · rename_i a b _
    refine List.Perm.append ?_ ?_
    · split_ifs with ha
      · exact h a ha
      · exact List.Perm.refl _
    · by_cases hb : b < P
      · rw [if_pos hb, if_pos hb]; exact (h b hb).map _
      · rw [if_neg hb, if_neg hb]
  · rename_i a _
    by_cases ha : a < P
    · rw [if_pos ha, if_pos ha]; exact (h a ha).map _
    · rw [if_neg ha, if_neg ha]
  · exact List.Perm.refl _

theorem armsW_nil (m P : ℕ) : armsW ws m (fun _ => []) P = [] := by
  unfold armsW
  split <;> simp

theorem armsW_append (m : ℕ) (G G' : ℕ → List (ℕ × Bool)) (P : ℕ) :
    (armsW ws m (fun a => G a ++ G' a) P).Perm (armsW ws m G P ++ armsW ws m G' P) := by
  unfold armsW
  split
  · split_ifs <;> exact perm_of_count' fun x => by
      simp only [List.map_append, List.count_append, List.append_nil, List.nil_append, List.count_nil] <;> omega
  · split_ifs <;> simp
  · simp

theorem armsW_flatMap {α : Type} (m : ℕ) (L : List α) (G : α → ℕ → List (ℕ × Bool)) (P : ℕ) :
    (armsW ws m (fun a => L.flatMap fun x => G x a) P).Perm (L.flatMap fun x => armsW ws m (G x) P) := by
  induction L with
  | nil => simp only [List.flatMap_nil, armsW_nil]; exact List.Perm.refl _
  | cons y L ih =>
      simp only [List.flatMap_cons]
      exact (armsW_append ws m _ _ P).trans (List.Perm.append_left _ ih)

/-! ## Roots -/

/-- **The roots of `X` in the word of `P`**: its offsets and reversals. -/
def rootOccs (n0 X P : ℕ) : List (ℕ × Bool) :=
  ((flatRoots ws n0 (P + 1) P).filter fun x => x.1 = X).map fun x => (x.2.1, x.2.2)

/-- **The slot `c` of `i` when its child is `X`**: the offset and the reversal of `X` in the word of `i`. -/
def slotDB (i c X : ℕ) : Option (ℕ × Bool) :=
  if X < i then
    match ws.getD i .empty, c with
    | .cat a _, 0 => if a = X then some (0, false) else none
    | .cat a b, 1 => if b = X then some (if a < i then (ws.word a).length else 0, false) else none
    | .dual a, 0 => if a = X then some (0, true) else none
    | _, _ => none
  else none

/-- The child slots of `i` whose child is `X`. -/
def childSlotsOf (X i : ℕ) : List (ℕ × Bool) := [0, 1].filterMap fun c => slotDB ws i c X

theorem slotAt_of_slotDB {i c X : ℕ} {db : ℕ × Bool} (h : slotDB ws i c X = some db) : SlotAt ws i X db.1 db.2 := by
  unfold slotDB at h
  split_ifs at h with hX
  cases hg : ws.getD i .empty with
  | cat a a' =>
      rcases c with _ | _ | c
      · rw [hg] at h
        change (if a = X then some (0, false) else none) = some db at h
        split_ifs at h with ha
        cases h
        exact Or.inl ⟨a, a', hg, Or.inl ⟨ha.symm, by omega, rfl, rfl⟩⟩
      · rw [hg] at h
        change (if a' = X then some (if a < i then (ws.word a).length else 0, false) else none) = some db at h
        by_cases ha : a' = X
        · rw [if_pos ha] at h
          cases h
          exact Or.inl ⟨a, a', hg, Or.inr ⟨ha.symm, by omega, rfl, rfl⟩⟩
        · rw [if_neg ha] at h; cases h
      · rw [hg] at h; simp at h
  | dual a =>
      rcases c with _ | c
      · rw [hg] at h
        change (if a = X then some (0, true) else none) = some db at h
        split_ifs at h with ha
        cases h
        exact Or.inr ⟨by rw [hg, ha], hX, rfl, rfl⟩
      · rw [hg] at h; simp at h
  | empty => rw [hg] at h; simp at h
  | letter _ _ => rw [hg] at h; simp at h

theorem slotAt_of_mem_childSlotsOf {i X : ℕ} {db : ℕ × Bool} (h : db ∈ childSlotsOf ws X i) : SlotAt ws i X db.1 db.2 := by
  obtain ⟨c, -, hc⟩ := List.mem_filterMap.mp h
  exact slotAt_of_slotDB ws hc

/-- The slots of `X` in `P`, when `P` is a flattened node. -/
def headSlots (n0 X P : ℕ) : List (ℕ × Bool) := if P < n0 then childSlotsOf ws X P else []

theorem rootOccs_high {n0 X P : ℕ} (hP : n0 ≤ P) :
    rootOccs ws n0 X P = armsW ws (ws.word X).length (rootOccs ws n0 X) P := by
  unfold rootOccs armsW
  rw [flatRoots, if_neg (by omega)]
  cases ws.getD P .empty with
  | cat a b =>
      simp only []
      split_ifs with ha hb hb
      · rw [flatRoots_fuel ws n0 a P (a + 1) (by omega) (by omega),
          flatRoots_fuel ws n0 b P (b + 1) (by omega) (by omega)]
        simp only [List.filter_append, List.map_append, List.filter_map, List.map_map]
        rfl
      · rw [flatRoots_fuel ws n0 a P (a + 1) (by omega) (by omega)]
        simp
      · rw [flatRoots_fuel ws n0 b P (b + 1) (by omega) (by omega)]
        simp only [List.filter_map, List.map_map, List.nil_append]
        rfl
      · simp
  | dual a =>
      simp only []
      split_ifs with ha
      · rw [flatRoots_fuel ws n0 a P (a + 1) (by omega) (by omega)]
        simp only [List.filter_map, List.map_map]
        refine List.map_congr_left fun x hx => ?_
        have : x.1 = X := by simpa using (List.mem_filter.mp hx).2
        simp [this]
      · simp
  | empty => simp
  | letter _ _ => simp

theorem rootOccs_low {n0 X P : ℕ} (hP : P < n0) : rootOccs ws n0 X P = if P = X then [(0, false)] else [] := by
  unfold rootOccs
  rw [flatRoots, if_pos hP]
  by_cases h : P = X <;> simp [h]

theorem roots_step {n0 X : ℕ} (hX : X < n0) (P : ℕ) :
    (if P = X then [(0, false)] else []) ++ armsW ws (ws.word X).length (rootOccs ws n0 X) P =
      rootOccs ws n0 X P ++ headSlots ws n0 X P := by
  by_cases hP : P < n0
  · rw [rootOccs_low ws hP, headSlots, if_pos hP]
    congr 1
    unfold armsW childSlotsOf slotDB
    cases hg : ws.getD P .empty with
    | cat a b =>
        simp only [hg]
        by_cases ha : a < P <;> by_cases hb : b < P <;> simp only [ha, hb, if_true, if_false] <;>
          (try rw [rootOccs_low ws (by omega : a < n0)]) <;> (try rw [rootOccs_low ws (by omega : b < n0)]) <;>
          by_cases hXP : X < P <;> by_cases haX : a = X <;> by_cases hbX : b = X <;> simp_all <;> omega
    | dual a =>
        simp only [hg]
        by_cases ha : a < P <;> simp only [ha, if_true, if_false] <;>
          (try rw [rootOccs_low ws (by omega : a < n0)]) <;> by_cases hXP : X < P <;> by_cases haX : a = X <;> simp_all <;> omega
    | empty => simp
    | letter _ _ => simp
  · rw [if_neg (by omega), List.nil_append, ← rootOccs_high ws (by omega), headSlots, if_neg hP, List.append_nil]

/-! ## Slots -/

/-- **The occurrences of `X` in the word of `P` inside the occurrences of its flattened parents**, one block for each
child slot of `X`. -/
def slotOccs (n0 X P : ℕ) : List (ℕ × Bool) :=
  (List.range n0).flatMap fun i => (childSlotsOf ws X i).flatMap fun db =>
    (subOcc ws i (P + 1) P).map (compOcc (ws.word i).length db.1 (ws.word X).length db.2)

theorem armsW_compOcc {i X d : ℕ} {b : Bool} (hs : d + (ws.word X).length ≤ (ws.word i).length) (P : ℕ) :
    (armsW ws (ws.word i).length (fun a => subOcc ws i (a + 1) a) P).map
        (compOcc (ws.word i).length d (ws.word X).length b) =
      armsW ws (ws.word X).length
        (fun a => (subOcc ws i (a + 1) a).map (compOcc (ws.word i).length d (ws.word X).length b)) P := by
  unfold armsW
  split
  · rename_i a a' _
    simp only [List.map_append]
    congr 1
    · by_cases ha : a < P
      · rw [if_pos ha, if_pos ha]
      · rw [if_neg ha, if_neg ha]; rfl
    · by_cases hb : a' < P
      · rw [if_pos hb, if_pos hb]
        generalize (if a < P then (ws.word a).length else 0) = A
        simp only [List.map_map]
        refine List.map_congr_left fun k _ => ?_
        obtain ⟨k1, k2⟩ := k
        simp only [Function.comp, compOcc, Prod.mk.injEq, and_true]
        cases k2 <;> simp <;> omega
      · rw [if_neg hb, if_neg hb]; rfl
  · rename_i a _
    split_ifs with ha
    · simp only [List.map_map]
      refine List.map_congr_left fun k hk => ?_
      have hin := subOcc_inside i (a + 1) a k hk
      obtain ⟨k1, k2⟩ := k
      simp only at hin
      simp only [Function.comp, compOcc, Prod.mk.injEq]
      cases k2 <;> cases b <;> simp <;> omega
    · rfl
  · rfl

theorem flatMap_range_single {β : Type} (P : ℕ) (f : ℕ → List β) : ∀ n,
    ((List.range n).flatMap fun i => if P = i then f i else []) = if P < n then f P else []
  | 0 => by simp
  | n + 1 => by
      rw [List.range_succ, List.flatMap_append, flatMap_range_single P f n]
      by_cases h : P < n
      · rw [if_pos h, if_pos (by omega)]; simp [show P ≠ n by omega]
      · by_cases h' : P = n
        · subst h'; simp
        · rw [if_neg h, if_neg (by omega)]; simp [h']

theorem slotOccs_step {n0 X : ℕ} (P : ℕ) :
    (slotOccs ws n0 X P).Perm (headSlots ws n0 X P ++ armsW ws (ws.word X).length (slotOccs ws n0 X) P) := by
  unfold slotOccs
  simp only [subOcc_unfold ws _ P, List.map_append]
  refine (List.Perm.flatMap_left _ fun i _ => (List.Perm.flatMap_left _ fun db _ => List.Perm.refl _)).trans ?_
  have split : ∀ (L : List ℕ) (M : ℕ → List (ℕ × Bool)) (A B : ℕ → ℕ × Bool → List (ℕ × Bool)),
      (L.flatMap fun i => (M i).flatMap fun db => A i db ++ B i db).Perm
        ((L.flatMap fun i => (M i).flatMap fun db => A i db) ++ (L.flatMap fun i => (M i).flatMap fun db => B i db)) := by
    intro L M A B
    exact perm_of_count' fun x => by
      induction L with
      | nil => simp
      | cons i L ih =>
          simp only [List.flatMap_cons, List.count_append] at ih ⊢
          have : ∀ l : List (ℕ × Bool), (l.flatMap fun db => A i db ++ B i db).count x =
              (l.flatMap fun db => A i db).count x + (l.flatMap fun db => B i db).count x := by
            intro l
            induction l with
            | nil => simp
            | cons d l ih' => simp only [List.flatMap_cons, List.count_append] at ih' ⊢; omega
          rw [this]; omega
  refine (split _ _ _ _).trans (List.Perm.append ?_ ?_)
  · rw [headSlots, ← flatMap_range_single P (fun i => childSlotsOf ws X i) n0]
    refine List.Perm.of_eq (List.flatMap_congr fun i _ => ?_)
    by_cases h : P = i
    · subst h
      simp only [if_true, List.map_cons, List.map_nil]
      clear split
      induction childSlotsOf ws X P with
      | nil => rfl
      | cons db l ih => simp [ih, compOcc]
    · simp [h]
  · refine (List.Perm.of_eq (List.flatMap_congr fun i _ => List.flatMap_congr fun db hdb =>
      armsW_compOcc ws (slotAt_len ws (slotAt_of_mem_childSlotsOf ws hdb)).2 P)).trans ?_
    refine (List.Perm.flatMap_left _ fun i _ => (armsW_flatMap ws _ _ _ P).symm).trans ?_
    exact (armsW_flatMap ws _ _ _ P).symm

/-- **The occurrences of `X` in the word of `P` are its roots and its occurrences in slots**, with multiplicities. -/
theorem subOcc_perm {n0 X : ℕ} (hX : X < n0) : ∀ P,
    (subOcc ws X (P + 1) P).Perm (rootOccs ws n0 X P ++ slotOccs ws n0 X P) := by
  intro P
  induction P using Nat.strong_induction_on with
  | _ P ih =>
  rw [subOcc_unfold]
  refine (List.Perm.append_left _ ((armsW_congr ws _ P ih).trans (armsW_append ws _ _ _ P))).trans ?_
  rw [← List.append_assoc, roots_step ws hX P, List.append_assoc]
  exact List.Perm.append_left _ (slotOccs_step ws P).symm

end Partition

end SymPlGH.Paper.Section14Record
