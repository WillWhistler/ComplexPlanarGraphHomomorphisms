module

public import SymPlGH.Paper.Section14PlusTextKeysNodup
public import SymPlGH.Paper.Section14PlusTextDiscPrime

/-!
# The keys of the disc of the root repeat only at local tensors of maps of rotated forms (Lemma 14.36)

The keys of the disc of a node of the family of discs with the seams (`Record.discKeys'`, the maps of rotated forms
keyed by `rotDiscKeysS`) name each variable once, except the keys of the local tensors of the maps of rotated forms
(`.rot i j none`): the seams of a side carry the keys of the inclusion and of the adjoint of the inclusion of that side
(`seamKeys`). Every other key occurs at most once when no node lies twice below the node, at a record whose nodes
refer to earlier nodes only.

* `PlusVarKey.IsRotNone`, `CountOK`: the keys of the local tensors of the maps of rotated forms; a list of keys in which
  every other key occurs at most once;
* `rotDiscKeysS_local_ok`: the keys made at a map of a rotated form;
* `discKeysFrom_getD`: the keys of a node of the family are those of its node given the keys of the earlier nodes;
* `discKeys_at_ok`, `Record.discKeys'_countOK`: **every key other than that of a local tensor of a map of a rotated form
  occurs at most once** in the keys of the disc of the node `root`;
* `getElem?_eq_of_countOK`: two positions of such a list with the same such key are the same.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite

attribute [local instance] Classical.propDecidable

/-- **The key of a local tensor of a map of a rotated form.** -/
def PlusVarKey.IsRotNone (k : PlusVarKey) : Prop := ∃ i j, k = .rot i j none

/-- **A list of keys in which every key other than that of a local tensor of a map of a rotated form occurs at most
once.** -/
def CountOK (L : List PlusVarKey) : Prop := ∀ k, ¬ k.IsRotNone → L.count k ≤ 1

theorem countOK_of_nodup {L : List PlusVarKey} (h : L.Nodup) : CountOK L := fun k _ =>
  List.nodup_iff_count_le_one.mp h k

theorem countOK_nil : CountOK [] := fun k _ => by simp

theorem countOK_append {A B : List PlusVarKey} (hA : CountOK A) (hB : CountOK B)
    (hsep : ∀ k, ¬ k.IsRotNone → k ∈ A → k ∈ B → False) : CountOK (A ++ B) := by
  intro k hk
  rw [List.count_append]
  by_cases ha : k ∈ A
  · have hb : k ∉ B := fun hb => hsep k hk ha hb
    rw [List.count_eq_zero_of_not_mem hb]
    exact hA k hk
  · rw [List.count_eq_zero_of_not_mem ha, Nat.zero_add]
    exact hB k hk

/-- Two positions of a list where a key occurs at most once, holding that key, are the same. -/
theorem keys_getElem?_eq_of_count_le_one {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (l : List α) (a b : ℕ) {x : α}, l.count x ≤ 1 → l[a]? = some x → l[b]? = some x → a = b
  | [], _, _, _, _, h, _ => by simp at h
  | y :: l, 0, 0, _, _, _, _ => rfl
  | y :: l, 0, b + 1, x, hc, ha, hb => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at ha
      subst ha
      simp only [List.getElem?_cons_succ] at hb
      have : y ∈ l := List.mem_of_getElem? hb
      rw [List.count_cons_self] at hc
      have := List.count_pos_iff.mpr this
      omega
  | y :: l, a + 1, 0, x, hc, ha, hb => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hb
      subst hb
      simp only [List.getElem?_cons_succ] at ha
      have : y ∈ l := List.mem_of_getElem? ha
      rw [List.count_cons_self] at hc
      have := List.count_pos_iff.mpr this
      omega
  | y :: l, a + 1, b + 1, x, hc, ha, hb => by
      simp only [List.getElem?_cons_succ] at ha hb
      have hc' : l.count x ≤ 1 := le_trans List.count_le_count_cons hc
      rw [keys_getElem?_eq_of_count_le_one l a b hc' ha hb]

/-- **Two positions of a list of keys where every such key occurs at most once, holding the same key that is not that
of a local tensor of a map of a rotated form, are the same.** -/
theorem getElem?_eq_of_countOK {L : List PlusVarKey} (h : CountOK L) {a b : ℕ} {k : PlusVarKey} (hk : ¬ k.IsRotNone)
    (ha : L[a]? = some k) (hb : L[b]? = some k) : a = b :=
  keys_getElem?_eq_of_count_le_one L a b (h k hk) ha hb

/-- A list of keys at the node `u` where every key other than those of the local tensors of the maps of rotated forms
occurs at most once, or whose keys lie below the nodes `B`. -/
def GoodL (L : List PlusVarKey) (B : List ℕ) : Prop := CountOK L ∧ ∀ k ∈ L, k.node ∈ B

/-- The keys of the three parts of a node. -/
def GoodKP (kp : KeyParts) (B : List ℕ) : Prop := GoodL kp.disc B ∧ GoodL kp.body B ∧ GoodL kp.port B

theorem goodL_nil (B : List ℕ) : GoodL [] B := ⟨countOK_nil, fun k hk => by simp at hk⟩

theorem goodL_mono {L : List PlusVarKey} {B B' : List ℕ} (h : GoodL L B) (hs : ∀ x ∈ B, x ∈ B') : GoodL L B' :=
  ⟨h.1, fun k hk => hs _ (h.2 k hk)⟩

theorem goodL_append {A C : List PlusVarKey} {BA BC : List ℕ} (hA : GoodL A BA) (hC : GoodL C BC)
    (hd : ∀ x, x ∈ BA → x ∈ BC → False) : GoodL (A ++ C) (BA ++ BC) :=
  ⟨countOK_append hA.1 hC.1 fun k _ h1 h2 => hd _ (hA.2 k h1) (hC.2 k h2), fun k hk => by
    rcases List.mem_append.mp hk with h | h
    · exact List.mem_append_left _ (hA.2 k h)
    · exact List.mem_append_right _ (hC.2 k h)⟩

theorem goodL_local {L : List PlusVarKey} {u : ℕ} (B : List ℕ) (h : CountOK L) (hn : ∀ k ∈ L, k.node = u) :
    GoodL L (u :: B) :=
  ⟨h, fun k hk => by rw [hn k hk]; exact List.mem_cons_self⟩

theorem goodL_local_append {L A : List PlusVarKey} {u : ℕ} {B : List ℕ} (h : CountOK L) (hn : ∀ k ∈ L, k.node = u)
    (hA : GoodL A B) (hu : u ∉ B) : GoodL (L ++ A) (u :: B) :=
  ⟨countOK_append h hA.1 fun k _ h1 h2 => hu (by rw [← hn k h1]; exact hA.2 k h2), fun k hk => by
    rcases List.mem_append.mp hk with h' | h'
    · rw [hn k h']; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (hA.2 k h')⟩

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (K : RecordKit) (legs : ℕ → Option (List Item × List Item))

/-! ## The keys made at a map of a rotated form -/

theorem mem_rotLegKeysAt (i j : ℕ) : ∀ (off : ℕ) (w : Word) {k : PlusVarKey}, k ∈ rotLegKeysAt leg i j off w →
    ∃ o t, k = .rot i j (some (o, t)) ∧ off ≤ o ∧ o < off + w.length
  | _, [], _, h => by simp [rotLegKeysAt] at h
  | off, a :: rest, k, h => by
      simp only [rotLegKeysAt, List.mem_append, List.mem_map, List.mem_range] at h
      rcases h with ⟨t, -, rfl⟩ | h
      · exact ⟨off, t, rfl, le_refl _, by simp⟩
      · obtain ⟨o, t, rfl, h1, h2⟩ := mem_rotLegKeysAt i j (off + 1) rest h
        exact ⟨o, t, rfl, by omega, by simp at h2 ⊢; omega⟩

theorem rotLegKeysAt_nodup (i j : ℕ) : ∀ (off : ℕ) (w : Word), (rotLegKeysAt leg i j off w).Nodup
  | _, [] => by simp [rotLegKeysAt]
  | off, a :: rest => by
      simp only [rotLegKeysAt]
      refine List.nodup_append.mpr ⟨?_, rotLegKeysAt_nodup i j (off + 1) rest, ?_⟩
      · refine (List.nodup_range).map ?_
        intro x y h
        cases h
        rfl
      · intro k hk k' hk' hkk
        subst hkk
        obtain ⟨t, -, rfl⟩ := List.mem_map.mp hk
        obtain ⟨o, t', h, h1, -⟩ := mem_rotLegKeysAt leg i j (off + 1) rest hk'
        cases h
        omega

theorem mem_rotOccKeys (i j : ℕ) (u v : Word) {k : PlusVarKey} (h : k ∈ rotOccKeys leg i j u v) :
    k = .rot i j none ∨ ∃ o t, k = .rot i j (some (o, t)) := by
  simp only [rotOccKeys, List.mem_append, List.mem_singleton] at h
  rcases h with (h | rfl) | h
  · obtain ⟨o, t, rfl, -⟩ := mem_rotLegKeysAt leg i j 0 u h
    exact Or.inr ⟨o, t, rfl⟩
  · exact Or.inl rfl
  · obtain ⟨o, t, rfl, -⟩ := mem_rotLegKeysAt leg i j u.length v h
    exact Or.inr ⟨o, t, rfl⟩

theorem rotOccKeys_nodup (i j : ℕ) (u v : Word) : (rotOccKeys leg i j u v).Nodup := by
  unfold rotOccKeys
  refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨rotLegKeysAt_nodup leg i j 0 u, List.nodup_singleton _, ?_⟩,
    rotLegKeysAt_nodup leg i j u.length v, ?_⟩
  · intro k hk k' hk' hkk
    subst hkk
    rw [List.mem_singleton] at hk'
    subst hk'
    obtain ⟨o, t, h, -⟩ := mem_rotLegKeysAt leg i j 0 u hk
    cases h
  · intro k hk k' hk' hkk
    subst hkk
    obtain ⟨o', t', h', h1, -⟩ := mem_rotLegKeysAt leg i j u.length v hk'
    subst h'
    rcases List.mem_append.mp hk with h | h
    · obtain ⟨o, t, h, -, h2⟩ := mem_rotLegKeysAt leg i j 0 u h
      cases h
      omega
    · rw [List.mem_singleton] at h
      cases h

theorem rotInclKey_rot (i : ℕ) (s : Bool) (n i' j : ℕ) (o : Option (ℕ × ℕ)) :
    rotInclKey i s n (.rot i' j o) = if o = some (0, 0) ∧ 0 < n ∧ i' = i ∧ j < 2 then .trans i s 0 else .rot i' j o := by
  rcases o with _ | ⟨a, b⟩
  · simp [rotInclKey]
  · rcases a with _ | a <;> rcases b with _ | b <;> simp [rotInclKey]

/-- The keys of the inclusion of a side. -/
theorem rotSideInclKeys_ok (i j : ℕ) (s : Bool) (n : ℕ) (o : Option (RotSide P)) :
    (rotSideInclKeys leg i j s n o).Nodup ∧ ∀ k ∈ rotSideInclKeys leg i j s n o,
      k = .rot i j none ∨ (∃ o' t, k = .rot i j (some (o', t))) ∨ k = .trans i s 0 := by
  rcases o with _ | sp
  · exact ⟨List.nodup_nil, fun k hk => by simp [rotSideInclKeys] at hk⟩
  · have hmem : ∀ x ∈ rotOccKeys leg i j sp.incl.src sp.incl.tgt,
        rotInclKey i s n x = x ∨ rotInclKey i s n x = .trans i s 0 := by
      intro x hx
      rcases mem_rotOccKeys leg i j _ _ hx with rfl | ⟨o', t, rfl⟩ <;> rw [rotInclKey_rot] <;> split_ifs <;> simp
    refine ⟨(rotOccKeys_nodup leg i j _ _).map_on ?_, ?_⟩
    · intro x hx y hy hxy
      rcases mem_rotOccKeys leg i j _ _ hx with rfl | ⟨o1, t1, rfl⟩ <;>
        rcases mem_rotOccKeys leg i j _ _ hy with rfl | ⟨o2, t2, rfl⟩ <;>
        (simp only [rotInclKey_rot] at hxy) <;> (try split_ifs at hxy) <;> simp_all
    · intro k hk
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hk
      rcases mem_rotOccKeys leg i j _ _ hx with rfl | ⟨o', t, rfl⟩ <;> rw [rotInclKey_rot] <;> split_ifs <;> simp

/-- The keys of the adjoint of the inclusion of a side. -/
theorem rotSideAdjKeys_ok (i j : ℕ) (o : Option (RotSide P)) :
    (rotSideAdjKeys leg i j o).Nodup ∧ ∀ k ∈ rotSideAdjKeys leg i j o,
      k = .rot i j none ∨ ∃ o' t, k = .rot i j (some (o', t)) := by
  rcases o with _ | sp
  · exact ⟨List.nodup_nil, fun k hk => by simp [rotSideAdjKeys] at hk⟩
  · exact ⟨rotOccKeys_nodup leg i j _ _, fun k hk => mem_rotOccKeys leg i j _ _ hk⟩

theorem seamOrder_nodup (n : ℕ) (hasR hasL : Bool) : (seamOrder n hasR hasL).Nodup := by
  unfold seamOrder
  refine List.nodup_flatMap.mpr ⟨fun m _ => ?_, ?_⟩
  · cases hasL <;> cases hasR <;> simp
  · refine List.Pairwise.imp_of_mem ?_ (List.nodup_iff_pairwise_ne.mp ((List.nodup_range).filter _))
    intro a b _ _ hab x hxa hxb
    have h1 : x.2 = a := by cases hasL <;> cases hasR <;> simp at hxa <;> rcases hxa with rfl | rfl <;> rfl
    have h2 : x.2 = b := by cases hasL <;> cases hasR <;> simp at hxb <;> rcases hxb with rfl | rfl <;> rfl
    exact hab (h1.symm.trans h2)

theorem mem_seamOrder {n : ℕ} {hasR hasL : Bool} {sm : Bool × ℕ} (h : sm ∈ seamOrder n hasR hasL) : sm.2 ≠ 0 := by
  unfold seamOrder at h
  obtain ⟨m, hm, hsm⟩ := List.mem_flatMap.mp h
  have hm0 : m ≠ 0 := by simpa using (List.mem_filter.mp hm).2
  cases hasL <;> cases hasR <;> simp at hsm <;> rcases hsm with rfl | rfl <;> exact hm0

/-- The keys of the seams. -/
theorem seams_ok (i : ℕ) (jA jI : Bool → ℕ → ℕ) : ∀ (l : List (Bool × ℕ)), l.Nodup → (∀ sm ∈ l, sm.2 ≠ 0) →
    CountOK (l.flatMap fun sm => seamKeys i sm.1 sm.2 (jA sm.1 sm.2) (jI sm.1 sm.2)) ∧
      ∀ k ∈ l.flatMap (fun sm => seamKeys i sm.1 sm.2 (jA sm.1 sm.2) (jI sm.1 sm.2)),
        k.IsRotNone ∨ ∃ s m, m ≠ 0 ∧ (s, m) ∈ l ∧ k = .trans i s m
  | [], _, _ => ⟨countOK_nil, fun k hk => by simp at hk⟩
  | sm :: l, hn, h0 => by
      obtain ⟨hnot, hn'⟩ := List.nodup_cons.mp hn
      obtain ⟨hc, hm⟩ := seams_ok i jA jI l hn' (fun x hx => h0 x (List.mem_cons_of_mem _ hx))
      have hsm : ∀ k ∈ seamKeys i sm.1 sm.2 (jA sm.1 sm.2) (jI sm.1 sm.2),
          k.IsRotNone ∨ k = .trans i sm.1 sm.2 := by
        intro k hk
        simp only [seamKeys, List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl | rfl
        · exact Or.inl ⟨_, _, rfl⟩
        · exact Or.inr rfl
        · exact Or.inl ⟨_, _, rfl⟩
      simp only [List.flatMap_cons]
      refine ⟨countOK_append ?_ hc ?_, ?_⟩
      · intro k hk
        have ha : ¬ PlusVarKey.rot i (jA sm.1 sm.2) none = k := fun h => hk ⟨_, _, h.symm⟩
        have hb : ¬ PlusVarKey.rot i (jI sm.1 sm.2) none = k := fun h => hk ⟨_, _, h.symm⟩
        simp only [seamKeys, List.count_cons, List.count_nil, beq_iff_eq, ha, hb]
        split_ifs <;> simp_all
      · intro k hk h1 h2
        rcases hsm k h1 with h | rfl
        · exact hk h
        · rcases hm _ h2 with h | ⟨s, m, -, hsl, he⟩
          · exact hk h
          · simp only [PlusVarKey.trans.injEq] at he
            obtain ⟨-, rfl, rfl⟩ := he
            exact hnot hsl
      · intro k hk
        rcases List.mem_append.mp hk with h | h
        · rcases hsm k h with h' | rfl
          · exact Or.inl h'
          · exact Or.inr ⟨sm.1, sm.2, h0 sm List.mem_cons_self, List.mem_cons_self, rfl⟩
        · rcases hm k h with h' | ⟨s, m, hm0, hsl, he⟩
          · exact Or.inl h'
          · exact Or.inr ⟨s, m, hm0, List.mem_cons_of_mem _ hsl, he⟩

set_option maxHeartbeats 2000000 in
/-- **The keys made at a map of a rotated form**: the inclusions, the seams and the adjoints of the inclusions of its
sides, in which every key other than that of a local tensor occurs at most once, all at its node, before the keys of
the disc of its map. -/
theorem rotDiscKeysS_local_ok (jA jI : Bool → ℕ → ℕ) (i tR tL j k : ℕ) (dk : List PlusVarKey) :
    rotDiscKeysS Cat ws leg K legs jA jI i tR tL j k dk = [] ∨
      ∃ L, rotDiscKeysS Cat ws leg K legs jA jI i tR tL j k dk = L ++ dk ∧ CountOK L ∧ ∀ x ∈ L, x.node = i := by
  unfold rotDiscKeysS
  split
  · split
    · split
      · split
        · rename_i oR oL _ _
          right
          obtain ⟨nA, mA⟩ := rotSideInclKeys_ok leg i 0 true (Cat.ports ws _).length oR
          obtain ⟨nB, mB⟩ := rotSideInclKeys_ok leg i 1 false (Cat.ports ws _).length oL
          obtain ⟨cS, mS⟩ := seams_ok i jA jI _ (seamOrder_nodup _ oR.isSome oL.isSome)
            (fun sm h => mem_seamOrder h)
          obtain ⟨nC, mC⟩ := rotSideAdjKeys_ok leg i 2 oL
          obtain ⟨nE, mE⟩ := rotSideAdjKeys_ok leg i 3 oR
          refine ⟨_, rfl, ?_, ?_⟩
          · refine countOK_append (countOK_append (countOK_append (countOK_append (countOK_of_nodup nA)
              (countOK_of_nodup nB) ?_) cS ?_) (countOK_of_nodup nC) ?_) (countOK_of_nodup nE) ?_
            · intro x hx h1 h2
              rcases mA x h1 with rfl | ⟨o, t, rfl⟩ | rfl <;> rcases mB _ h2 with h | ⟨o', t', h⟩ | h <;>
                simp_all [PlusVarKey.IsRotNone]
            · intro x hx h1 h2
              rcases mS x h2 with h | ⟨s', m, hm, -, rfl⟩
              · exact hx h
              · rcases List.mem_append.mp h1 with h1 | h1
                · rcases mA _ h1 with h | ⟨o, t, h⟩ | h <;> simp_all
                · rcases mB _ h1 with h | ⟨o, t, h⟩ | h <;> simp_all
            · intro x hx h1 h2
              rcases mC x h2 with rfl | ⟨o, t, rfl⟩
              · exact hx ⟨_, _, rfl⟩
              · rcases List.mem_append.mp h1 with h1 | h1
                · rcases List.mem_append.mp h1 with h1 | h1
                  · rcases mA _ h1 with h | ⟨o', t', h⟩ | h <;> simp_all
                  · rcases mB _ h1 with h | ⟨o', t', h⟩ | h <;> simp_all
                · rcases mS _ h1 with h | ⟨s', m, -, -, h⟩
                  · exact hx h
                  · simp_all
            · intro x hx h1 h2
              rcases mE x h2 with rfl | ⟨o, t, rfl⟩
              · exact hx ⟨_, _, rfl⟩
              · rcases List.mem_append.mp h1 with h1 | h1
                · rcases List.mem_append.mp h1 with h1 | h1
                  · rcases List.mem_append.mp h1 with h1 | h1
                    · rcases mA _ h1 with h | ⟨o', t', h⟩ | h <;> simp_all
                    · rcases mB _ h1 with h | ⟨o', t', h⟩ | h <;> simp_all
                  · rcases mS _ h1 with h | ⟨s', m, -, -, h⟩
                    · exact hx h
                    · simp_all
                · rcases mC _ h1 with h | ⟨o', t', h⟩ <;> simp_all
          · intro x hx
            simp only [List.mem_append] at hx
            rcases hx with (((h | h) | h) | h) | h
            · rcases mA x h with rfl | ⟨o, t, rfl⟩ | rfl <;> rfl
            · rcases mB x h with rfl | ⟨o, t, rfl⟩ | rfl <;> rfl
            · rcases mS x h with ⟨i', j', rfl⟩ | ⟨s', m, -, -, rfl⟩
              · simp only [seamKeys, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at h
                obtain ⟨sm, -, h⟩ := h
                rcases h with h | h | h <;> simp only [PlusVarKey.rot.injEq, reduceCtorEq] at h <;>
                  (obtain ⟨rfl, -⟩ := h; rfl)
              · rfl
            · rcases mC x h with rfl | ⟨o, t, rfl⟩ <;> rfl
            · rcases mE x h with rfl | ⟨o, t, rfl⟩ <;> rfl
        · exact Or.inl rfl
      · exact Or.inl rfl
    · exact Or.inl rfl
  · exact Or.inl rfl

/-! ## The keys of a node of the family -/

/-- **The keys of a node of the family of discs** are those of its node given the keys of the earlier nodes. -/
theorem discKeysFrom_getD (rotD : ℕ → ℕ → ℕ → ℕ → ℕ → List PlusVarKey → List PlusVarKey) (penv : ℕ → NodeParts P) :
    ∀ (es : List ENode) (i : ℕ) (acc : List KeyParts), acc.length = i →
      (discKeysFrom Cat ws leg K legs rotD penv i acc es).length = i + es.length ∧
      acc <+: discKeysFrom Cat ws leg K legs rotD penv i acc es ∧
      ∀ m (hm : m < es.length), ∃ env : ℕ → KeyParts,
        (∀ j < i + m, env j = (discKeysFrom Cat ws leg K legs rotD penv i acc es).getD j ⟨[], [], []⟩) ∧
        (discKeysFrom Cat ws leg K legs rotD penv i acc es).getD (i + m) ⟨[], [], []⟩ =
          nodeDiscKeys Cat ws leg K legs rotD penv env (i + m) es[m]
  | [], i, acc, h => ⟨by simp [discKeysFrom, h], by simp [discKeysFrom], fun m hm => by simp at hm⟩
  | e :: rest, i, acc, h => by
      obtain ⟨hl, hp, hg⟩ := discKeysFrom_getD rotD penv rest (i + 1)
        (acc ++ [nodeDiscKeys Cat ws leg K legs rotD penv (fun j => acc.getD j ⟨[], [], []⟩) i e]) (by simp [h])
      have hpre : ∀ j < i + 1, (discKeysFrom Cat ws leg K legs rotD penv i acc (e :: rest)).getD j ⟨[], [], []⟩ =
          (acc ++ [nodeDiscKeys Cat ws leg K legs rotD penv (fun j => acc.getD j ⟨[], [], []⟩) i e]).getD j
            ⟨[], [], []⟩ := by
        intro j hj
        obtain ⟨t, ht⟩ := hp
        show (discKeysFrom Cat ws leg K legs rotD penv (i + 1) _ rest).getD j _ = _
        rw [← ht, List.getD_append _ _ _ _ (by simp [h]; omega)]
      refine ⟨by simp only [discKeysFrom]; rw [hl]; simp; omega, ?_, ?_⟩
      · exact (List.prefix_append acc _).trans hp
      · intro m hm
        cases m with
        | zero =>
            refine ⟨fun j => acc.getD j ⟨[], [], []⟩, fun j hj => ?_, ?_⟩
            · rw [hpre j (by omega), List.getD_append _ _ _ _ (by omega)]
            · rw [Nat.add_zero, hpre i (by omega), List.getD_append_right _ _ _ _ (by omega)]
              simp [h]
        | succ m =>
            obtain ⟨env, he, hk⟩ := hg m (by simp at hm; omega)
            refine ⟨env, fun j hj => ?_, ?_⟩
            · exact he j (by omega)
            · show (discKeysFrom Cat ws leg K legs rotD penv (i + 1) _ rest).getD (i + (m + 1)) _ = _
              rw [show i + (m + 1) = i + 1 + m by omega, hk]
              rfl

theorem goodKP_one {u : ℕ} {B : List ℕ} {kp : KeyParts} (h : GoodKP kp B) : GoodKP kp (u :: (B ++ [])) :=
  ⟨goodL_mono h.1 fun x hx => by simp [hx], goodL_mono h.2.1 fun x hx => by simp [hx],
    goodL_mono h.2.2 fun x hx => by simp [hx]⟩

theorem goodL_two {u : ℕ} {Ba Bb : List ℕ} {A C : List PlusVarKey} (hN : (u :: (Ba ++ (Bb ++ []))).Nodup)
    (hA : GoodL A Ba) (hC : GoodL C Bb) : GoodL (A ++ C) (u :: (Ba ++ (Bb ++ []))) := by
  have hN' := (List.nodup_cons.mp hN).2
  refine goodL_mono (goodL_append hA hC fun x h1 h2 => ?_) fun x hx => ?_
  · exact not_mem_of_nodup_append hN' h1 (List.mem_append_left _ h2)
  · rcases List.mem_append.mp hx with h | h
    · simp [h]
    · simp [h]

theorem goodL_local_nodup {L : List PlusVarKey} {u : ℕ} (B : List ℕ) (h : L.Nodup ∧ ∀ k ∈ L, k.node = u) :
    GoodL L (u :: B) :=
  goodL_local B (countOK_of_nodup h.1) h.2

variable {r : Record}

set_option maxHeartbeats 2000000 in
/-- **The keys at a node of the family below which no node lies twice**: in each of its three parts every key other
than that of a local tensor of a map of a rotated form occurs at most once, and the nodes of the keys lie below it. -/
theorem discKeys_at_ok (hB : r.ExprsBackward) (jA jI : Bool → ℕ → ℕ) (penv : ℕ → NodeParts P) :
    ∀ u f, u < f → (r.below f u).Nodup →
      GoodKP ((discKeysFrom Cat r.program leg K (r.exprLegs K)
        (rotDiscKeysS Cat r.program leg K (r.exprLegs K) jA jI) penv 0 [] r.exprs).getD u ⟨[], [], []⟩)
        (r.below f u) := by
  intro u
  induction u using Nat.strong_induction_on with
  | _ u ih =>
  intro f huf hN
  obtain ⟨hlen, -, hget⟩ := discKeysFrom_getD Cat r.program leg K (r.exprLegs K)
    (rotDiscKeysS Cat r.program leg K (r.exprLegs K) jA jI) penv r.exprs 0 [] rfl
  by_cases hu : u < r.exprs.length
  swap
  · rw [List.getD_eq_default _ _ (by rw [hlen]; omega)]
    exact ⟨goodL_nil _, goodL_nil _, goodL_nil _⟩
  obtain ⟨env, henv, hk⟩ := hget u hu
  rw [Nat.zero_add] at hk
  obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
  have hbel : r.below (f' + 1) u = u :: (r.exprs[u]).refs.flatMap (r.below f') := by
    simp [Record.below, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu]
  have hch : ∀ c ∈ (r.exprs[u]).refs, GoodKP (env c) (r.below f' c) := by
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
      exact ⟨goodL_local_nodup _ ⟨occKeys_nodup leg u 0 _ _, fun k hk => (mem_occKeys leg u 0 _ _ hk).node⟩,
        goodL_local_nodup _ ⟨occKeys_nodup leg u 0 _ _, fun k hk => (mem_occKeys leg u 0 _ _ hk).node⟩,
        goodL_local_nodup _ ⟨occKeys_nodup leg u 0 _ _, fun k hk => (mem_occKeys leg u 0 _ _ hk).node⟩⟩
  | fixedMap t s g =>
      exact ⟨goodL_local_nodup _ ⟨occKeys_nodup leg u 0 _ _, fun k hk => (mem_occKeys leg u 0 _ _ hk).node⟩,
        goodL_local_nodup _ ⟨occKeys_nodup leg u 0 _ _, fun k hk => (mem_occKeys leg u 0 _ _ hk).node⟩,
        goodL_local_nodup _ ⟨occKeys_nodup leg u 0 _ _, fun k hk => (mem_occKeys leg u 0 _ _ hk).node⟩⟩
  | cup p => exact ⟨goodL_nil _, goodL_nil _, goodL_nil _⟩
  | ident p => exact ⟨goodL_nil _, goodL_nil _, goodL_nil _⟩
  | transport p w inv => exact ⟨goodL_nil _, goodL_nil _, goodL_nil _⟩
  | juxt a b =>
      simp only [ENode.refs, List.flatMap_cons, List.flatMap_nil] at hN
      have ha := hch a (by simp [ENode.refs])
      have hb := hch b (by simp [ENode.refs])
      exact ⟨goodL_two hN ha.1 hb.1, goodL_two hN ha.2.1 hb.2.1, goodL_nil _⟩
  | mtensor a b =>
      simp only [ENode.refs, List.flatMap_cons, List.flatMap_nil] at hN
      have ha := hch a (by simp [ENode.refs])
      have hb := hch b (by simp [ENode.refs])
      exact ⟨goodL_two hN ha.1 hb.1, goodL_two hN ha.2.1 hb.2.1, goodL_two hN ha.2.2 hb.2.2⟩
  | placeCup p a n =>
      simp only [ENode.refs, List.flatMap_cons, List.flatMap_nil] at hN
      have ha := goodKP_one (u := u) (hch a (by simp [ENode.refs]))
      exact ⟨ha.1, ha.1, ha.2.2⟩
  | rotate a n =>
      have ha := goodKP_one (u := u) (hch a (by simp [ENode.refs]))
      exact ⟨ha.1, ha.1, goodL_nil _⟩
  | close a n p =>
      have ha := goodKP_one (u := u) (hch a (by simp [ENode.refs]))
      exact ⟨ha.1, ha.1, goodL_nil _⟩
  | bend a n =>
      have ha := goodKP_one (u := u) (hch a (by simp [ENode.refs]))
      exact ⟨ha.1, ha.1, goodL_nil _⟩
  | scalar c a =>
      exact goodKP_one (u := u) (hch a (by simp [ENode.refs]))
  | apply m a =>
      simp only [ENode.refs, List.flatMap_cons, List.flatMap_nil] at hN
      have ha := hch a (by simp [ENode.refs])
      have hm := hch m (by simp [ENode.refs])
      have h := goodL_two hN ha.2.2 hm.2.1
      exact ⟨h, h, goodL_nil _⟩
  | mcomp a b =>
      simp only [ENode.refs, List.flatMap_cons, List.flatMap_nil] at hN
      have ha := hch a (by simp [ENode.refs])
      have hb := hch b (by simp [ENode.refs])
      have h1 : GoodKP (KeyParts.ofDisc (env a).disc) (u :: (r.below f' a ++ (r.below f' b ++ []))) := by
        have h := goodL_mono ha.1 (fun x hx => by simp [hx] : ∀ x ∈ r.below f' a, x ∈ u :: (r.below f' a ++ (r.below f' b ++ [])))
        exact ⟨h, h, goodL_nil _⟩
      have h2 : GoodKP (KeyParts.comp (env a) (env b)) (u :: (r.below f' a ++ (r.below f' b ++ []))) := by
        have h := goodL_two hN ha.2.2 hb.2.1
        exact ⟨h, h, goodL_nil _⟩
      simp only [nodeDiscKeys]
      split
      · split_ifs
        · exact h1
        · exact h2
      · exact h2
  | detached t w =>
      simp only [nodeDiscKeys]
      split
      · rename_i m hm
        obtain ⟨hnd, hnode⟩ := detKeys_ok Cat leg u m t
        have hperm : ((detTopKeys Cat leg u m (treeKeys Cat leg u (Cat.side m) t 2).2).1 ++
            (detTopKeys Cat leg u m (treeKeys Cat leg u (Cat.side m) t 2).2).2.1 ++
            (detTopKeys Cat leg u m (treeKeys Cat leg u (Cat.side m) t 2).2).2.2 ++
            (treeKeys Cat leg u (Cat.side m) t 2).1).Perm
            ((detTopKeys Cat leg u m (treeKeys Cat leg u (Cat.side m) t 2).2).1 ++
            (detTopKeys Cat leg u m (treeKeys Cat leg u (Cat.side m) t 2).2).2.1 ++
            (treeKeys Cat leg u (Cat.side m) t 2).1 ++
            (detTopKeys Cat leg u m (treeKeys Cat leg u (Cat.side m) t 2).2).2.2) := by
          simp only [List.append_assoc]
          exact List.Perm.append_left _ (List.Perm.append_left _ List.perm_append_comm)
        have h := goodL_local_nodup (u := u) ((ENode.detached t w).refs.flatMap (r.below f'))
          ⟨hperm.nodup_iff.mpr hnd, fun k hk => hnode k (hperm.mem_iff.mp hk)⟩
        exact ⟨h, h, goodL_nil _⟩
      · exact ⟨goodL_nil _, goodL_nil _, goodL_nil _⟩
  | rotMap tR tL j k =>
      simp only [ENode.refs, List.flatMap_cons, List.flatMap_nil] at hN
      have hJ := hch j (by simp [ENode.refs])
      obtain ⟨hu', hN'⟩ := List.nodup_cons.mp hN
      have hJ' : GoodL (env j).disc (r.below f' tR ++ (r.below f' tL ++ (r.below f' j ++ []))) :=
        goodL_mono hJ.1 fun x hx => by simp [hx]
      have h : GoodL (rotDiscKeysS Cat r.program leg K (r.exprLegs K) jA jI u tR tL j k (env j).disc)
          (u :: (r.below f' tR ++ (r.below f' tL ++ (r.below f' j ++ [])))) := by
        rcases rotDiscKeysS_local_ok Cat r.program leg K (r.exprLegs K) jA jI u tR tL j k (env j).disc with
          h | ⟨L, hL, hc, hn⟩
        · rw [h]; exact goodL_nil _
        · rw [hL]; exact goodL_local_append hc hn hJ' hu'
      exact ⟨h, h, goodL_nil _⟩

/-- **The keys of the disc of the node `root` of the family with the seams** (the maps of rotated forms keyed by
`rotDiscKeysS`): every key other than that of a local tensor of a map of a rotated form occurs at most once, when the
nodes of the record refer to earlier nodes only and no node lies twice below `root`. -/
theorem Record.discKeys'_countOK (cands : Bool → List Letter) (hB : r.ExprsBackward) (jA jI : Bool → ℕ → ℕ)
    (root : ℕ) (hN : (r.below (r.exprs.length + 1) root).Nodup) :
    CountOK (Record.discKeys' Cat K cands r (rotDiscKeysS Cat r.program (Record.discLeg Cat K r) K (r.exprLegs K) jA jI)
      root) := by
  unfold Record.discKeys' Record.discKeysWith
  by_cases hu : root < r.exprs.length
  · exact (discKeys_at_ok Cat (Record.discLeg Cat K r) K hB jA jI _ root _ (by omega) hN).1.1
  · obtain ⟨hlen, -, -⟩ := discKeysFrom_getD Cat r.program (Record.discLeg Cat K r) K (r.exprLegs K)
      (rotDiscKeysS Cat r.program (Record.discLeg Cat K r) K (r.exprLegs K) jA jI)
      (Record.partsEnv' Cat K cands r) r.exprs 0 [] rfl
    rw [List.getD_eq_default _ _ (by rw [hlen]; omega)]
    exact countOK_nil

end SymPlGH.Paper.Section14Record
