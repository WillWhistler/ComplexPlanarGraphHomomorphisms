module

public import SymPlGH.Paper.Section14PlusRotKeys
public import SymPlGH.Paper.Section14RecordStepInterface

/-!
# The keys of the expansion of a record name each variable once (Lemma 14.36)

Every key made at a node carries the address of the node (`PlusVarKey.node`); the keys made at one node are distinct
(the local tensors with their legs by the counter and the leg, the readers after the transports by the side and the
port); and a node that lies once below the root contributes its keys once. So when no node lies twice below the root
of a record whose nodes refer to earlier nodes only, the keys of its expansion (`Record.textKeys`, the maps of rotated
forms keyed by `rotTextKeys`) have no repetition.

* `PlusVarKey.node`: the node of a key;
* `legKeysAt_nodup`, `occKeys_nodup`, `treeKeys_nodup`, `transFKeys_nodup`: the keys made at one node are distinct;
* `textKeysFrom_getD`: the keys of a node of the expansion are those of its node given the keys of the earlier nodes;
* `textKeys_at_nodup`: the keys at a node below which no node lies twice are distinct, and their nodes lie below it;
* `Record.textKeys_nodup`, `Record.textKeys_nodup_of_belowSep`: **the keys of the expansion have no repetition**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite

attribute [local instance] Classical.propDecidable

/-- **The node of a key.** -/
def PlusVarKey.node : PlusVarKey → ℕ
  | .occ i _ => i
  | .leg i _ _ _ => i
  | .trans i _ _ => i
  | .transport i => i
  | .rot i _ _ => i

/-- **A key of the local tensor `j` of the node `i`**: the local tensor or a variable of a piece on one of its legs. -/
def PlusVarKey.OccAt (i j : ℕ) (k : PlusVarKey) : Prop :=
  k = .occ i j ∨ ∃ o t, k = .leg i j o t

theorem PlusVarKey.OccAt.node {i j : ℕ} {k : PlusVarKey} (h : k.OccAt i j) : k.node = i := by
  rcases h with rfl | ⟨o, t, rfl⟩ <;> rfl

theorem PlusVarKey.OccAt.ctr_eq {i j j' : ℕ} {k : PlusVarKey} (h : k.OccAt i j) (h' : k.OccAt i j') : j = j' := by
  rcases h with rfl | ⟨o, t, rfl⟩ <;> rcases h' with h' | ⟨o', t', h'⟩ <;> cases h' <;> rfl

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (K : RecordKit)

/-! ## The keys made at one node -/

theorem mem_legKeysAt (i j : ℕ) : ∀ (off : ℕ) (w : Word) {k : PlusVarKey}, k ∈ legKeysAt leg i j off w →
    ∃ o t, k = .leg i j o t ∧ off ≤ o ∧ o < off + w.length
  | _, [], _, h => by simp [legKeysAt] at h
  | off, a :: rest, k, h => by
      simp only [legKeysAt, List.mem_append, List.mem_map, List.mem_range] at h
      rcases h with ⟨t, -, rfl⟩ | h
      · exact ⟨off, t, rfl, le_refl _, by simp⟩
      · obtain ⟨o, t, rfl, h1, h2⟩ := mem_legKeysAt i j (off + 1) rest h
        exact ⟨o, t, rfl, by omega, by simp at h2 ⊢; omega⟩

theorem legKeysAt_nodup (i j : ℕ) : ∀ (off : ℕ) (w : Word), (legKeysAt leg i j off w).Nodup
  | _, [] => by simp [legKeysAt]
  | off, a :: rest => by
      simp only [legKeysAt]
      refine List.nodup_append.mpr ⟨?_, legKeysAt_nodup i j (off + 1) rest, ?_⟩
      · refine (List.nodup_range).map ?_
        intro x y h
        cases h
        rfl
      · intro k hk k' hk' hkk
        subst hkk
        obtain ⟨t, -, rfl⟩ := List.mem_map.mp hk
        obtain ⟨o, t', h, h1, -⟩ := mem_legKeysAt leg i j (off + 1) rest hk'
        cases h
        omega

theorem mem_occKeys (i j : ℕ) (u v : Word) {k : PlusVarKey} (h : k ∈ occKeys leg i j u v) : k.OccAt i j := by
  simp only [occKeys, List.mem_append, List.mem_singleton] at h
  rcases h with (h | rfl) | h
  · obtain ⟨o, t, rfl, -⟩ := mem_legKeysAt leg i j 0 u h
    exact Or.inr ⟨o, t, rfl⟩
  · exact Or.inl rfl
  · obtain ⟨o, t, rfl, -⟩ := mem_legKeysAt leg i j u.length v h
    exact Or.inr ⟨o, t, rfl⟩

theorem occKeys_nodup (i j : ℕ) (u v : Word) : (occKeys leg i j u v).Nodup := by
  unfold occKeys
  refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨legKeysAt_nodup leg i j 0 u, List.nodup_singleton _, ?_⟩,
    legKeysAt_nodup leg i j u.length v, ?_⟩
  · intro k hk k' hk' hkk
    subst hkk
    rw [List.mem_singleton] at hk'
    subst hk'
    obtain ⟨o, t, h, -⟩ := mem_legKeysAt leg i j 0 u hk
    cases h
  · intro k hk k' hk' hkk
    subst hkk
    obtain ⟨o', t', h', h1, -⟩ := mem_legKeysAt leg i j u.length v hk'
    subst h'
    rcases List.mem_append.mp hk with h | h
    · obtain ⟨o, t, h, -, h2⟩ := mem_legKeysAt leg i j 0 u h
      cases h
      omega
    · rw [List.mem_singleton] at h
      cases h

mutual
theorem treeKeys_snd_ge (i : ℕ) (s : Bool) : ∀ (t : RTree) (j : ℕ), j ≤ (treeKeys Cat leg i s t j).2
  | .equality cs, j => by rw [treeKeys]; exact forestKeys_snd_ge i s cs j
  | .crossing _ _ _ c, j => by rw [treeKeys]; exact treeKeys_snd_ge i s c j
  | .readout _ k _ d, j => by rw [treeKeys]; omega
  | .corner _, j => by rw [treeKeys]

theorem forestKeys_snd_ge (i : ℕ) (s : Bool) : ∀ (cs : RForest) (j : ℕ), j ≤ (forestKeys Cat leg i s cs j).2
  | .nil, j => by rw [forestKeys]
  | .cons t .nil, j => by rw [forestKeys]; exact treeKeys_snd_ge i s t j
  | .cons t (.cons t' rest), j => by
      rw [forestKeys]
      · have h1 := treeKeys_snd_ge i s t (j + 1)
        have h2 := forestKeys_snd_ge i s (.cons t' rest) (treeKeys Cat leg i s t (j + 1)).2
        simp only
        omega
      · intro hh; cases hh
end

mutual
/-- The keys of a subtree sit at local tensors with counters from `j` on, below the counter after the subtree, and are
distinct. -/
theorem treeKeys_ok (i : ℕ) (s : Bool) : ∀ (t : RTree) (j : ℕ),
    (treeKeys Cat leg i s t j).1.Nodup ∧ ∀ k ∈ (treeKeys Cat leg i s t j).1,
      ∃ j', j ≤ j' ∧ j' < (treeKeys Cat leg i s t j).2 ∧ k.OccAt i j'
  | .equality cs, j => by rw [treeKeys]; exact forestKeys_ok i s cs j
  | .crossing _ _ _ c, j => by rw [treeKeys]; exact treeKeys_ok i s c j
  | .readout _ k _ d, j => by
      rw [treeKeys]
      exact ⟨occKeys_nodup leg i j _ _, fun k' hk => ⟨j, le_refl _, by simp only; omega, mem_occKeys leg i j _ _ hk⟩⟩
  | .corner _, j => by rw [treeKeys]; exact ⟨List.nodup_nil, fun k hk => by simp at hk⟩

theorem forestKeys_ok (i : ℕ) (s : Bool) : ∀ (cs : RForest) (j : ℕ),
    (forestKeys Cat leg i s cs j).1.Nodup ∧ ∀ k ∈ (forestKeys Cat leg i s cs j).1,
      ∃ j', j ≤ j' ∧ j' < (forestKeys Cat leg i s cs j).2 ∧ k.OccAt i j'
  | .nil, j => by rw [forestKeys]; exact ⟨List.nodup_nil, fun k hk => by simp at hk⟩
  | .cons t .nil, j => by rw [forestKeys]; exact treeKeys_ok i s t j
  | .cons t (.cons t' rest), j => by
      rw [forestKeys]
      · simp only
        obtain ⟨nt, ht⟩ := treeKeys_ok i s t (j + 1)
        obtain ⟨nf, hf⟩ := forestKeys_ok i s (.cons t' rest) (treeKeys Cat leg i s t (j + 1)).2
        have g1 := treeKeys_snd_ge Cat leg i s t (j + 1)
        have g2 := forestKeys_snd_ge Cat leg i s (.cons t' rest) (treeKeys Cat leg i s t (j + 1)).2
        refine ⟨List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨occKeys_nodup leg i j _ _, nf, ?_⟩, nt, ?_⟩, ?_⟩
        · intro k hk k' hk' hkk
          subst hkk
          obtain ⟨j', h1, -, h3⟩ := hf k hk'
          have := (mem_occKeys leg i j _ _ hk).ctr_eq h3
          omega
        · intro k hk k' hk' hkk
          subst hkk
          obtain ⟨j', h1, h2, h3⟩ := ht k hk'
          rcases List.mem_append.mp hk with h | h
          · have := (mem_occKeys leg i j _ _ h).ctr_eq h3
            omega
          · obtain ⟨j'', h1', -, h3'⟩ := hf k h
            have := h3.ctr_eq h3'
            omega
        · intro k hk
          rcases List.mem_append.mp hk with h | h
          · rcases List.mem_append.mp h with h | h
            · exact ⟨j, le_refl _, by omega, mem_occKeys leg i j _ _ h⟩
            · obtain ⟨j', h1, h2, h3⟩ := hf k h
              exact ⟨j', by omega, h2, h3⟩
          · obtain ⟨j', h1, h2, h3⟩ := ht k h
            exact ⟨j', by omega, by omega, h3⟩
      · intro hh; cases hh
end

theorem mem_transFKeys' {i : ℕ} {s : Bool} : ∀ {n off : ℕ} {k : PlusVarKey}, k ∈ transFKeys i s off n →
    ∃ m, off ≤ m ∧ m < off + n ∧ k = .trans i s m
  | 0, _, _, h => by simp [transFKeys] at h
  | n + 1, off, k, h => by
      simp only [transFKeys, List.mem_append, List.mem_singleton] at h
      rcases h with h | rfl
      · obtain ⟨m, h1, h2, rfl⟩ := mem_transFKeys' h
        exact ⟨m, by omega, by omega, rfl⟩
      · exact ⟨off, le_refl _, by omega, rfl⟩

theorem transFKeys_nodup (i : ℕ) (s : Bool) : ∀ (off n : ℕ), (transFKeys i s off n).Nodup
  | _, 0 => by simp [transFKeys]
  | off, n + 1 => by
      simp only [transFKeys]
      refine List.nodup_append.mpr ⟨transFKeys_nodup i s (off + 1) n, List.nodup_singleton _, ?_⟩
      intro k hk k' hk' hkk
      subst hkk
      rw [List.mem_singleton] at hk'
      subst hk'
      obtain ⟨m, h1, -, h⟩ := mem_transFKeys' hk
      cases h
      omega

/-- A side of a map of a rotated form is keyed by the keys of the given expression or by readers after transports. -/
theorem sideKeys_eq_cases (i : ℕ) (s : Bool) (D : List (ℕ × Bool)) (ok : Bool) (wires tgtWires : List Item)
    (xk : List PlusVarKey) :
    sideKeys Cat ws i s D ok wires tgtWires xk = xk ∨ ∃ n, sideKeys Cat ws i s D ok wires tgtWires xk = transFKeys i s 0 n := by
  unfold sideKeys
  split
  · split
    · exact Or.inr ⟨0, rfl⟩
    · split
      · split
        · exact Or.inr ⟨_, rfl⟩
        · exact Or.inl rfl
      · split
        · exact Or.inr ⟨_, rfl⟩
        · exact Or.inl rfl
      · exact Or.inl rfl
    · exact Or.inl rfl
  · exact Or.inl rfl

/-! ## The keys of a node of the expansion -/

/-- **The keys of a node of the expansion** are those of its node given the keys of the earlier nodes. -/
theorem textKeysFrom_getD (rotT : ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → List PlusVarKey) → List PlusVarKey) :
    ∀ (es : List ENode) (i : ℕ) (acc : List (List PlusVarKey)), acc.length = i →
      (textKeysFrom Cat ws leg K rotT i acc es).length = i + es.length ∧
      acc <+: textKeysFrom Cat ws leg K rotT i acc es ∧
      ∀ m (hm : m < es.length), ∃ env : ℕ → List PlusVarKey,
        (∀ j < i + m, env j = (textKeysFrom Cat ws leg K rotT i acc es).getD j []) ∧
        (textKeysFrom Cat ws leg K rotT i acc es).getD (i + m) [] = nodeTextKeys Cat ws leg K rotT env (i + m) es[m]
  | [], i, acc, h => ⟨by simp [textKeysFrom, h], by simp [textKeysFrom], fun m hm => by simp at hm⟩
  | e :: rest, i, acc, h => by
      obtain ⟨hl, hp, hg⟩ := textKeysFrom_getD rotT rest (i + 1)
        (acc ++ [nodeTextKeys Cat ws leg K rotT (fun j => acc.getD j []) i e]) (by simp [h])
      have hpre : ∀ j < i + 1, (textKeysFrom Cat ws leg K rotT i acc (e :: rest)).getD j [] =
          (acc ++ [nodeTextKeys Cat ws leg K rotT (fun j => acc.getD j []) i e]).getD j [] := by
        intro j hj
        obtain ⟨t, ht⟩ := hp
        show (textKeysFrom Cat ws leg K rotT (i + 1) _ rest).getD j [] = _
        rw [← ht, List.getD_append _ _ _ _ (by simp [h]; omega)]
      refine ⟨by simp only [textKeysFrom]; rw [hl]; simp; omega, ?_, ?_⟩
      · exact (List.prefix_append acc _).trans hp
      · intro m hm
        cases m with
        | zero =>
            refine ⟨fun j => acc.getD j [], fun j hj => ?_, ?_⟩
            · rw [hpre j (by omega), List.getD_append _ _ _ _ (by omega)]
            · rw [Nat.add_zero, hpre i (by omega), List.getD_append_right _ _ _ _ (by omega)]
              simp [h]
        | succ m =>
            obtain ⟨env, he, hk⟩ := hg m (by simp at hm; omega)
            refine ⟨env, fun j hj => ?_, ?_⟩
            · exact he j (by omega)
            · show (textKeysFrom Cat ws leg K rotT (i + 1) _ rest).getD (i + (m + 1)) [] = _
              rw [show i + (m + 1) = i + 1 + m by omega, hk]
              rfl

/-! ## The keys of a detached tree -/

/-- **The keys of the expansion of a detached tree at the node `i` are distinct**, all at the node `i`. -/
theorem detKeys_ok (i : ℕ) (m : Letter) (t : RTree) :
    ((detTopKeys Cat leg i m (treeKeys Cat leg i (Cat.side m) t 2).2).1 ++
      (detTopKeys Cat leg i m (treeKeys Cat leg i (Cat.side m) t 2).2).2.1 ++
      (treeKeys Cat leg i (Cat.side m) t 2).1 ++
      (detTopKeys Cat leg i m (treeKeys Cat leg i (Cat.side m) t 2).2).2.2).Nodup ∧
    ∀ k ∈ (detTopKeys Cat leg i m (treeKeys Cat leg i (Cat.side m) t 2).2).1 ++
      (detTopKeys Cat leg i m (treeKeys Cat leg i (Cat.side m) t 2).2).2.1 ++
      (treeKeys Cat leg i (Cat.side m) t 2).1 ++
      (detTopKeys Cat leg i m (treeKeys Cat leg i (Cat.side m) t 2).2).2.2, k.node = i := by
  obtain ⟨nt, ht⟩ := treeKeys_ok Cat leg i (Cat.side m) t 2
  have hc := treeKeys_snd_ge Cat leg i (Cat.side m) t 2
  -- every key is a key of a local tensor at the node `i`, with a counter
  have hall : ∀ k ∈ (detTopKeys Cat leg i m (treeKeys Cat leg i (Cat.side m) t 2).2).1 ++
      (detTopKeys Cat leg i m (treeKeys Cat leg i (Cat.side m) t 2).2).2.1 ++
      (treeKeys Cat leg i (Cat.side m) t 2).1 ++
      (detTopKeys Cat leg i m (treeKeys Cat leg i (Cat.side m) t 2).2).2.2, ∃ j, k.OccAt i j := by
    intro k hk
    simp only [detTopKeys, List.mem_append] at hk
    rcases hk with ((h | h) | h) | h
    · exact ⟨_, mem_occKeys leg i _ _ _ h⟩
    · exact ⟨_, mem_occKeys leg i _ _ _ h⟩
    · obtain ⟨j', -, -, h3⟩ := ht k h
      exact ⟨j', h3⟩
    · exact ⟨_, mem_occKeys leg i _ _ _ h⟩
  refine ⟨?_, fun k hk => (hall k hk).choose_spec.node⟩
  simp only [detTopKeys]
  refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨occKeys_nodup leg i 0 _ _,
    occKeys_nodup leg i 1 _ _, ?_⟩, nt, ?_⟩, occKeys_nodup leg i _ _ _, ?_⟩
  · intro k hk k' hk' hkk
    subst hkk
    have := (mem_occKeys leg i 0 _ _ hk).ctr_eq (mem_occKeys leg i 1 _ _ hk')
    omega
  · intro k hk k' hk' hkk
    subst hkk
    obtain ⟨j', h1, -, h3⟩ := ht k hk'
    rcases List.mem_append.mp hk with h | h
    · have := (mem_occKeys leg i 0 _ _ h).ctr_eq h3
      omega
    · have := (mem_occKeys leg i 1 _ _ h).ctr_eq h3
      omega
  · intro k hk k' hk' hkk
    subst hkk
    have h3 := mem_occKeys leg i _ _ _ hk'
    rcases List.mem_append.mp hk with h | h
    · rcases List.mem_append.mp h with h | h
      · have := (mem_occKeys leg i 0 _ _ h).ctr_eq h3
        omega
      · have := (mem_occKeys leg i 1 _ _ h).ctr_eq h3
        omega
    · obtain ⟨j', -, h2, h4⟩ := ht k h
      have := h4.ctr_eq h3
      omega

/-! ## The keys at a node of the expansion -/

theorem not_mem_of_nodup_append {α : Type} {l₁ l₂ : List α} (h : (l₁ ++ l₂).Nodup) {x : α} (h₁ : x ∈ l₁)
    (h₂ : x ∈ l₂) : False :=
  (List.nodup_append.mp h).2.2 x h₁ x h₂ rfl

/-- The keys of a node with one earlier node. -/
theorem keys_one {u : ℕ} {B : List ℕ} {L : List PlusVarKey} (hN : (u :: (B ++ [])).Nodup)
    (h : L.Nodup ∧ ∀ k ∈ L, k.node ∈ B) : L.Nodup ∧ ∀ k ∈ L, k.node ∈ u :: (B ++ []) :=
  ⟨h.1, fun k hk => List.mem_cons_of_mem _ (List.mem_append_left _ (h.2 k hk))⟩

/-- The keys of a node with two earlier nodes, those of the first first. -/
theorem keys_two {u : ℕ} {Ba Bb : List ℕ} {La Lb : List PlusVarKey} (hN : (u :: (Ba ++ (Bb ++ []))).Nodup)
    (ha : La.Nodup ∧ ∀ k ∈ La, k.node ∈ Ba) (hb : Lb.Nodup ∧ ∀ k ∈ Lb, k.node ∈ Bb) :
    (La ++ Lb).Nodup ∧ ∀ k ∈ La ++ Lb, k.node ∈ u :: (Ba ++ (Bb ++ [])) := by
  have hN' := (List.nodup_cons.mp hN).2
  refine ⟨List.nodup_append.mpr ⟨ha.1, hb.1, ?_⟩, ?_⟩
  · intro k hk k' hk' hkk
    subst hkk
    exact not_mem_of_nodup_append hN' (ha.2 k hk) (List.mem_append_left _ (hb.2 k hk'))
  · intro k hk
    rcases List.mem_append.mp hk with h | h
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ (ha.2 k h))
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_left _ (hb.2 k h)))

/-- The keys of a node with two earlier nodes, those of the second first. -/
theorem keys_two' {u : ℕ} {Ba Bb : List ℕ} {La Lb : List PlusVarKey} (hN : (u :: (Ba ++ (Bb ++ []))).Nodup)
    (ha : La.Nodup ∧ ∀ k ∈ La, k.node ∈ Ba) (hb : Lb.Nodup ∧ ∀ k ∈ Lb, k.node ∈ Bb) :
    (Lb ++ La).Nodup ∧ ∀ k ∈ Lb ++ La, k.node ∈ u :: (Ba ++ (Bb ++ [])) := by
  obtain ⟨h1, h2⟩ := keys_two hN ha hb
  exact ⟨(List.perm_append_comm.nodup_iff).mp h1, fun k hk => h2 k (List.perm_append_comm.mem_iff.mp hk)⟩

/-- The keys of a node made at the node. -/
theorem keys_local {u : ℕ} {B : List ℕ} {L : List PlusVarKey} (h : L.Nodup ∧ ∀ k ∈ L, k.node = u) :
    L.Nodup ∧ ∀ k ∈ L, k.node ∈ u :: B :=
  ⟨h.1, fun k hk => by rw [h.2 k hk]; exact List.mem_cons_self⟩

/-- A side of a map of a rotated form at the node `u`, keyed by the keys of an earlier node or by readers after
transports of the side `s`. -/
theorem side_ok {u : ℕ} (s : Bool) {B : List ℕ} {L : List PlusVarKey}
    (hL : L.Nodup ∧ ∀ k ∈ L, k.node ∈ B) {D : List (ℕ × Bool)} {ok : Bool} {wires tgtWires : List Item} :
    (sideKeys Cat ws u s D ok wires tgtWires L).Nodup ∧
      ∀ k ∈ sideKeys Cat ws u s D ok wires tgtWires L, k.node ∈ B ∨ ∃ m, k = .trans u s m := by
  rcases sideKeys_eq_cases Cat ws u s D ok wires tgtWires L with h | ⟨n, h⟩ <;> rw [h]
  · exact ⟨hL.1, fun k hk => Or.inl (hL.2 k hk)⟩
  · exact ⟨transFKeys_nodup u s 0 n, fun k hk => by
      obtain ⟨m, -, -, rfl⟩ := mem_transFKeys' hk
      exact Or.inr ⟨m, rfl⟩⟩

/-- The keys of a map of a rotated form: the two sides and the map. -/
theorem keys_rot {u : ℕ} {BR BL BJ : List ℕ} {A B C : List PlusVarKey} (hN : (u :: (BR ++ (BL ++ (BJ ++ [])))).Nodup)
    (hA : A.Nodup ∧ ∀ k ∈ A, k.node ∈ BL ∨ ∃ m, k = .trans u false m)
    (hB : B.Nodup ∧ ∀ k ∈ B, k.node ∈ BR ∨ ∃ m, k = .trans u true m)
    (hC : C.Nodup ∧ ∀ k ∈ C, k.node ∈ BJ) :
    (A ++ B ++ C).Nodup ∧ ∀ k ∈ A ++ B ++ C, k.node ∈ u :: (BR ++ (BL ++ (BJ ++ []))) := by
  obtain ⟨hu, hN'⟩ := List.nodup_cons.mp hN
  have hLJ := (List.nodup_append.mp hN').2.1
  have hRL : ∀ x, x ∈ BR → x ∈ BL → False := fun x h1 h2 =>
    not_mem_of_nodup_append hN' h1 (List.mem_append_left _ h2)
  have hRJ : ∀ x, x ∈ BR → x ∈ BJ → False := fun x h1 h2 =>
    not_mem_of_nodup_append hN' h1 (List.mem_append_right _ (List.mem_append_left _ h2))
  have hLJ' : ∀ x, x ∈ BL → x ∈ BJ → False := fun x h1 h2 =>
    not_mem_of_nodup_append hLJ h1 (List.mem_append_left _ h2)
  have huR : u ∉ BR := fun h => hu (List.mem_append_left _ h)
  have huL : u ∉ BL := fun h => hu (List.mem_append_right _ (List.mem_append_left _ h))
  have huJ : u ∉ BJ := fun h => hu (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ h)))
  refine ⟨List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨hA.1, hB.1, ?_⟩, hC.1, ?_⟩, ?_⟩
  · intro k hk k' hk' hkk
    subst hkk
    rcases hA.2 k hk with h1 | ⟨m, h1⟩ <;> rcases hB.2 k hk' with h2 | ⟨m', h2⟩
    · exact hRL _ h2 h1
    · subst h2; exact huL h1
    · subst h1; exact huR h2
    · rw [h1] at h2; cases h2
  · intro k hk k' hk' hkk
    subst hkk
    have h3 := hC.2 k hk'
    rcases List.mem_append.mp hk with h | h
    · rcases hA.2 k h with h1 | ⟨m, rfl⟩
      · exact hLJ' _ h1 h3
      · exact huJ h3
    · rcases hB.2 k h with h1 | ⟨m, rfl⟩
      · exact hRJ _ h1 h3
      · exact huJ h3
  · intro k hk
    rcases List.mem_append.mp hk with h | h
    · rcases List.mem_append.mp h with h | h
      · rcases hA.2 k h with h1 | ⟨m, rfl⟩
        · exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_left _ h1))
        · exact List.mem_cons_self
      · rcases hB.2 k h with h1 | ⟨m, rfl⟩
        · exact List.mem_cons_of_mem _ (List.mem_append_left _ h1)
        · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_right _
        (List.mem_append_left _ (hC.2 k h))))

/-! ## The keys of the expansion -/

variable {r : Record}

set_option maxHeartbeats 1000000 in
/-- **The keys at a node below which no node lies twice are distinct, and their nodes lie below it**, at a record
whose nodes refer to earlier nodes only. -/
theorem textKeys_at_nodup (hB : r.ExprsBackward) : ∀ u f, u < f → (r.below f u).Nodup →
    ((textKeysFrom Cat r.program leg K (rotTextKeys Cat r.program (r.exprLegs K)) 0 [] r.exprs).getD u []).Nodup ∧
      ∀ k ∈ (textKeysFrom Cat r.program leg K (rotTextKeys Cat r.program (r.exprLegs K)) 0 [] r.exprs).getD u [],
        k.node ∈ r.below f u := by
  intro u
  induction u using Nat.strong_induction_on with
  | _ u ih =>
  intro f huf hN
  obtain ⟨hlen, -, hget⟩ := textKeysFrom_getD Cat r.program leg K (rotTextKeys Cat r.program (r.exprLegs K))
    r.exprs 0 [] rfl
  by_cases hu : u < r.exprs.length
  swap
  · rw [List.getD_eq_default _ _ (by rw [hlen]; omega)]
    exact ⟨List.nodup_nil, by simp⟩
  obtain ⟨env, henv, hk⟩ := hget u hu
  rw [Nat.zero_add] at hk
  obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
  have hbel : r.below (f' + 1) u = u :: (r.exprs[u]).refs.flatMap (r.below f') := by
    simp [Record.below, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu]
  have hch : ∀ c ∈ (r.exprs[u]).refs, (env c).Nodup ∧ ∀ k ∈ env c, k.node ∈ r.below f' c := by
    intro c hc
    have hcu := hB u hu c hc
    rw [henv c (by omega)]
    refine ih c hcu f' (by omega) ?_
    rw [hbel] at hN
    exact (List.nodup_flatMap.mp (List.nodup_cons.mp hN).2).1 c hc
  rw [hk, hbel]
  rw [hbel] at hN
  revert hN hch
  generalize r.exprs[u] = e
  intro hN hch
  cases e with
  | fixed t s g =>
      exact keys_local ⟨occKeys_nodup leg u 0 _ _, fun k hk => (mem_occKeys leg u 0 _ _ hk).node⟩
  | fixedMap t s g =>
      exact keys_local ⟨occKeys_nodup leg u 0 _ _, fun k hk => (mem_occKeys leg u 0 _ _ hk).node⟩
  | cup p => exact ⟨List.nodup_nil, by simp [nodeTextKeys]⟩
  | ident p => exact ⟨List.nodup_nil, by simp [nodeTextKeys]⟩
  | rotMap tR tL j k =>
      simp only [ENode.refs, List.flatMap_cons, List.flatMap_nil] at hN
      have hR := hch tR (by simp [ENode.refs])
      have hL' := hch tL (by simp [ENode.refs])
      have hJ := hch j (by simp [ENode.refs])
      show (rotTextKeys Cat r.program (r.exprLegs K) u tR tL j k env).Nodup ∧
        ∀ k' ∈ rotTextKeys Cat r.program (r.exprLegs K) u tR tL j k env,
          k'.node ∈ u :: (r.below f' tR ++ (r.below f' tL ++ (r.below f' j ++ [])))
      unfold rotTextKeys
      split
      · split
        · exact keys_rot hN (side_ok Cat r.program false hL') (side_ok Cat r.program true hR) hJ
        · exact ⟨List.nodup_nil, by simp⟩
      · exact ⟨List.nodup_nil, by simp⟩
  | juxt a b =>
      simp only [ENode.refs, List.flatMap_cons, List.flatMap_nil] at hN
      exact keys_two hN (hch a (by simp [ENode.refs])) (hch b (by simp [ENode.refs]))
  | mtensor a b =>
      simp only [ENode.refs, List.flatMap_cons, List.flatMap_nil] at hN
      exact keys_two hN (hch a (by simp [ENode.refs])) (hch b (by simp [ENode.refs]))
  | placeCup p a n =>
      simp only [ENode.refs, List.flatMap_cons, List.flatMap_nil] at hN
      exact keys_one hN (hch a (by simp [ENode.refs]))
  | rotate a n =>
      simp only [ENode.refs, List.flatMap_cons, List.flatMap_nil] at hN
      exact keys_one hN (hch a (by simp [ENode.refs]))
  | close a n p =>
      simp only [ENode.refs, List.flatMap_cons, List.flatMap_nil] at hN
      exact keys_one hN (hch a (by simp [ENode.refs]))
  | apply m a =>
      simp only [ENode.refs, List.flatMap_cons, List.flatMap_nil] at hN
      exact keys_two hN (hch a (by simp [ENode.refs])) (hch m (by simp [ENode.refs]))
  | mcomp a b =>
      simp only [ENode.refs, List.flatMap_cons, List.flatMap_nil] at hN
      exact keys_two hN (hch a (by simp [ENode.refs])) (hch b (by simp [ENode.refs]))
  | scalar c a =>
      simp only [ENode.refs, List.flatMap_cons, List.flatMap_nil] at hN
      exact keys_one hN (hch a (by simp [ENode.refs]))
  | bend a n =>
      simp only [ENode.refs, List.flatMap_cons, List.flatMap_nil] at hN
      exact keys_one hN (hch a (by simp [ENode.refs]))
  | transport p w inv =>
      exact keys_local ⟨List.nodup_singleton _, fun k hk => by
        simp only [nodeTextKeys, List.mem_singleton] at hk
        subst hk
        rfl⟩
  | detached t w =>
      show (nodeTextKeys Cat r.program leg K (rotTextKeys Cat r.program (r.exprLegs K)) env u (.detached t w)).Nodup ∧
        ∀ k' ∈ nodeTextKeys Cat r.program leg K (rotTextKeys Cat r.program (r.exprLegs K)) env u (.detached t w),
          k'.node ∈ u :: []
      simp only [nodeTextKeys]
      split
      · exact keys_local (detKeys_ok Cat leg u _ t)
      · exact ⟨List.nodup_nil, by simp⟩

/-- **The keys of the expansion of a record have no repetition** (the maps of rotated forms keyed by `rotTextKeys`),
when its nodes refer to earlier nodes only and no node lies twice below its root. -/
theorem Record.textKeys_nodup (hB : r.ExprsBackward) (hN : (r.below (r.exprs.length + 1) r.rootNode).Nodup) :
    (Record.textKeys Cat K (rotTextKeys Cat r.program (r.exprLegs K)) r).Nodup := by
  unfold Record.textKeys
  by_cases hu : r.rootNode < r.exprs.length
  · exact (textKeys_at_nodup Cat _ K hB r.rootNode _ (by omega) hN).1
  · obtain ⟨hlen, -, -⟩ := textKeysFrom_getD Cat r.program
      (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)) K
      (rotTextKeys Cat r.program (r.exprLegs K)) r.exprs 0 [] rfl
    rw [List.getD_eq_default _ _ (by rw [hlen]; omega)]
    exact List.nodup_nil

/-- **The keys of the expansion of a record have no repetition**, when its nodes refer to earlier nodes only and the
nodes below the contents of its faces are visited once each (`Record.BelowSep`), at a record with a face. -/
theorem Record.textKeys_nodup_of_belowSep (hB : r.ExprsBackward) (hS : r.BelowSep) (hf : r.faces ≠ []) :
    (Record.textKeys Cat K (rotTextKeys Cat r.program (r.exprLegs K)) r).Nodup := by
  refine Record.textKeys_nodup Cat K hB ?_
  obtain ⟨f, fs, hfs⟩ := List.exists_cons_of_ne_nil hf
  have h := hS.1
  rw [hfs] at h
  simp only [List.map_cons, List.flatMap_cons] at h
  have hr : r.rootNode = f.2.2 := by simp [Record.rootNode, hfs]
  rw [hr]
  exact (List.nodup_append.mp h).1

end SymPlGH.Paper.Section14Record
