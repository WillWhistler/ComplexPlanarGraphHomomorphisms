module

public import SymPlGH.Paper.Section14RecordPlusRunsChainOccList
public import SymPlGH.Paper.Section14RecordPlusRunsChainSpliceInv
public import SymPlGH.Paper.Section14RecordPlusRunsChainAdj
public import SymPlGH.Paper.Section14RecordPlusRunsChainPaths
public import SymPlGH.Paper.Section14RecordPlusRunsChainEndsFuel
public import SymPlGH.Paper.Section14RecordPlusWords

/-!
# The descending pass computes the ribbons (Lemma 14.40, (R3); Lemma 14.47)

From the later flattened nodes to the earlier ones: the pieces of `X` (its direct roots, and the paths of the
parents with a chain seen through the child slots of `X`) are paths whose inner occurrences have all their
neighbours on them, and they partition the occurrences of `X`; greedy splicing keeps this, and joins them into one
chain at a node of the program (by (R3)) or copies the single piece of an inner node of a block.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)

/-! ## The flattened prefix -/

theorem plusProgram_flat_split (ws : WordProgram) : ∃ M, Cat.plusProgram ws = Cat.flat ws ++ M :=
  ⟨_, by rw [PlusCatalogue.plusProgram_eq0, PlusCatalogue.plusProgram0_eq, List.append_assoc]⟩

theorem tws_word_flat {X : ℕ} (hX : X < Cat.n0 r.program) :
    (Record.tws Cat K r).word X = (Cat.flat r.program).word X := by
  obtain ⟨M, hM⟩ := plusProgram_flat_split Cat r.program
  show (Cat.plusProgram r.program).word X = _
  rw [hM, word_prefix _ _ _ hX]

theorem tws_getD_flat {i : ℕ} (hi : i < Cat.n0 r.program) :
    (Record.tws Cat K r).getD i .empty = (Cat.flat r.program).getD i .empty := by
  obtain ⟨M, hM⟩ := plusProgram_flat_split Cat r.program
  show (Cat.plusProgram r.program).getD i .empty = _
  rw [hM, List.getD_append _ _ _ _ hi]

/-! ## Slots -/

theorem slotDB_eq {X i : ℕ} (c : ℕ) (hX : X < i) :
    slotDB (Record.tws Cat K r) i c X =
      (Record.slotOf Cat K r i c).bind fun s => if s.1 = X then some s.2 else none := by
  unfold slotDB Record.slotOf
  rw [if_pos hX]
  cases (Record.tws Cat K r).getD i .empty with
  | cat a b =>
      rcases c with _ | _ | c
      · by_cases h : a = X <;> simp [h]
      · by_cases h : b = X <;> simp [h, Record.flen]
      · rfl
  | dual a =>
      rcases c with _ | c
      · by_cases h : a = X <;> simp [h]
      · rfl
  | empty => rfl
  | letter _ _ => rfl

theorem slotAt_of_slotOf {X i c d : ℕ} {b : Bool} (h : Record.slotOf Cat K r i c = some (X, d, b)) (hX : X < i) :
    SlotAt (Record.tws Cat K r) i X d b := by
  have := slotDB_eq Cat K r c hX
  rw [h] at this
  simp only [Option.bind_some, if_true] at this
  exact slotAt_of_slotDB _ this

theorem slotAt_of_mem_flatSlots {X : ℕ} {ic : ℕ × ℕ} (hic : ic ∈ Record.flatSlots Cat K r X) :
    ∃ d b, Record.slotOf Cat K r ic.1 ic.2 = some (X, d, b) ∧ SlotAt (Record.tws Cat K r) ic.1 X d b := by
  obtain ⟨h1, -, h3⟩ := mem_flatSlots Cat K r hic
  cases hs : Record.slotOf Cat K r ic.1 ic.2 with
  | none => rw [hs] at h3; cases h3
  | some s =>
      obtain ⟨X', d, b⟩ := s
      rw [hs] at h3
      cases h3
      exact ⟨d, b, rfl, slotAt_of_slotOf Cat K r hs h1⟩

theorem flatMap_filter_ite {α β : Type} (L : List α) (p : α → Bool) (f : α → List β) :
    (L.filter p).flatMap f = L.flatMap fun x => if p x then f x else [] := by
  induction L with
  | nil => rfl
  | cons x L ih => by_cases h : p x <;> simp [List.filter_cons, h, ih]

/-- The blocks of the child slots of `X` in the occurrences of its flattened parents, slot by slot. -/
theorem slots_reshape (X : ℕ) (G : ℕ → ℕ × Bool → List OccBlock) :
    ((List.range (Cat.n0 r.program)).flatMap fun i => (childSlotsOf (Record.tws Cat K r) X i).flatMap fun db => G i db) =
      (Record.flatSlots Cat K r X).flatMap fun ic => match Record.slotOf Cat K r ic.1 ic.2 with
        | some s => G ic.1 (s.2.1, s.2.2)
        | none => [] := by
  unfold Record.flatSlots
  rw [List.flatMap_assoc, flatMap_filter_ite]
  refine List.flatMap_congr fun i _ => ?_
  by_cases hX : X < i
  · rw [if_pos (by simpa using hX)]
    unfold childSlotsOf
    simp only [List.filterMap_cons, List.filterMap_nil, slotDB_eq Cat K r _ hX, List.filter_cons,
      List.filter_nil, List.flatMap_map]
    cases h0 : Record.slotOf Cat K r i 0 <;> cases h1 : Record.slotOf Cat K r i 1 <;>
      simp only [Option.bind_none, Option.bind_some, Option.map_none, Option.map_some] <;>
      (try split_ifs) <;> simp_all
  · rw [if_neg (by simpa using hX)]
    unfold childSlotsOf slotDB
    simp [hX]

/-! ## The paths do not depend on the fuel -/

theorem chainF_eq_chainOfF {X u : ℕ} (hu : Cat.n0 r.program ≤ X + u) (h0 : 0 < u) :
    Record.chainF Cat K r u X = Record.chainOfF Cat K r X :=
  chainF_fuel Cat K r _ X u (Cat.n0 r.program + 1) le_rfl hu (by omega) h0 (by omega)

theorem mem_slot_of_chain {X i c : ℕ} {C : Chain} (h : Record.chainOfF Cat K r X = some C) {p : Piece}
    (hp : p ∈ C.1) (hs : p.src = .slot i c) : (i, c) ∈ Record.flatSlots Cat K r X := by
  have hm : PieceSrc.slot i c ∈ C.1.map Piece.src := List.mem_map.mpr ⟨p, hp, hs⟩
  rcases List.mem_append.mp ((chainOfF_srcs Cat K r h).subset hm) with h1 | h1
  · obtain ⟨B, -, hB⟩ := List.mem_map.mp h1; cases hB
  · obtain ⟨ic, hic, he⟩ := List.mem_map.mp h1
    cases he
    exact (List.mem_filter.mp hic).1

theorem pathF_fuel : ∀ (k X u v : ℕ), Cat.n0 r.program - X ≤ k → Cat.n0 r.program ≤ X + u →
    Cat.n0 r.program ≤ X + v → 0 < u → 0 < v → Record.pathF Cat K r u X = Record.pathF Cat K r v X
  | k, X, u + 1, v + 1, hk, hu, hv, _, _ => by
      simp only [Record.pathF]
      rw [chainF_eq_chainOfF Cat K r hu (by omega), chainF_eq_chainOfF Cat K r hv (by omega)]
      cases hC : Record.chainOfF Cat K r X with
      | none => rfl
      | some C =>
          simp only [Option.map_some, Option.getD_some]
          refine List.flatMap_congr fun p hp => ?_
          cases hs : p.src with
          | root B => rfl
          | slot i c =>
              obtain ⟨h1, h2, -⟩ := mem_flatSlots Cat K r (mem_slot_of_chain Cat K r hC hp hs)
              cases k with
              | zero => omega
              | succ k =>
                  simp only []
                  rw [pathF_fuel k i u v (by omega) (by omega) (by omega) (by omega) (by omega)]

/-- **The path of a chain is the path of its pieces.** -/
theorem pathOf_eq {X : ℕ} {C : Chain} (h : Record.chainOfF Cat K r X = some C) :
    Record.pathOf Cat K r X = chainPath (Record.pieceBase Cat K r X) C := by
  unfold Record.pathOf
  simp only [Record.pathF]
  rw [show Record.chainF Cat K r (Cat.n0 r.program + 1) X = Record.chainOfF Cat K r X from rfl, h]
  simp only [Option.map_some, Option.getD_some, chainPath]
  refine List.flatMap_congr fun p hp => ?_
  unfold piecePath
  cases hs : p.src with
  | root B => simp [Record.pieceBase]
  | slot i c =>
      obtain ⟨h1, h2, -⟩ := mem_flatSlots Cat K r (mem_slot_of_chain Cat K r h hp hs)
      simp only [Record.pieceBase, Record.pathOf]
      rw [pathF_fuel Cat K r _ i (Cat.n0 r.program) (Cat.n0 r.program + 1) le_rfl (by omega) (by omega)
        (by omega) (by omega)]

theorem isChain_map_of_mem {R R' : OccBlock → OccBlock → Prop} (f : OccBlock → OccBlock) :
    ∀ {l : List OccBlock}, l.IsChain R → (∀ x ∈ l, ∀ y ∈ l, R x y → R' (f x) (f y)) → (l.map f).IsChain R'
  | [], _, _ => List.IsChain.nil
  | [_], _, _ => List.IsChain.singleton _
  | x :: y :: l, h, hf => by
      rw [List.isChain_cons_cons] at h
      simp only [List.map_cons]
      refine List.IsChain.cons_cons (hf x (by simp) y (by simp) h.1) ?_
      have := isChain_map_of_mem (R := R) (R' := R') f (l := y :: l) h.2
        (fun a ha b hb => hf a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))
      simpa using this

theorem directRoots_eq_rootList (X : ℕ) :
    Record.directRoots Cat K r X =
      occRootList (Record.tws Cat K r) (Record.plusTagged Cat K r).2 (Cat.n0 r.program) X := by
  unfold Record.directRoots occRootList rootOccs
  refine List.flatMap_congr fun e _ => List.flatMap_congr fun bp _ => ?_
  rw [List.map_map]
  rfl

/-! ## The pieces -/

section Pieces

variable {Cat K r}

/-- **The piece of a slot is a path whose inner occurrences have all their neighbours on it.** -/
theorem slotPiece_ok (htr : Cat.TransColour) (hcov : r.Covered Cat K) {X i c d : ℕ} {b : Bool} {Ci : Chain}
    (hL : 0 < Record.flen Cat K r X) (hsl : Record.slotOf Cat K r i c = some (X, d, b))
    (hs : SlotAt (Record.tws Cat K r) i X d b) (hCi : Record.chainOfF Cat K r i = some Ci)
    (hI : SpliceInv (Record.occAdj Cat K r i) (Record.pieceBase Cat K r i)
      (OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 i) [Ci]) :
    ChainOK (Record.occAdj Cat K r X) (Record.pieceBase Cat K r X)
        ([⟨.slot i c, false⟩], subBlock (Record.flen Cat K r i) d (Record.flen Cat K r X) b Ci.2.1,
          subBlock (Record.flen Cat K r i) d (Record.flen Cat K r X) b Ci.2.2) ∧
      ChainClosed (Record.occAdj Cat K r X) (Record.pieceBase Cat K r X)
        (OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X)
        ([⟨.slot i c, false⟩], subBlock (Record.flen Cat K r i) d (Record.flen Cat K r X) b Ci.2.1,
          subBlock (Record.flen Cat K r i) d (Record.flen Cat K r X) b Ci.2.2) := by
  obtain ⟨hXi, hlen⟩ := slotAt_len _ hs
  have hLi : 0 < Record.flen Cat K r i := by simp only [Record.flen] at hL ⊢; omega
  obtain ⟨hok, hnd, hcv⟩ := hI
  obtain ⟨⟨hh, hl, hch⟩, -⟩ := hok Ci (by simp)
  have hnd1 : (chainPath (Record.pieceBase Cat K r i) Ci).Nodup := by simpa using hnd
  have hcv1 : ∀ B, OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 i B ↔
      B ∈ chainPath (Record.pieceBase Cat K r i) Ci := by simpa using hcv
  have hpath : chainPath (Record.pieceBase Cat K r X)
      ([⟨.slot i c, false⟩], subBlock (Record.flen Cat K r i) d (Record.flen Cat K r X) b Ci.2.1,
          subBlock (Record.flen Cat K r i) d (Record.flen Cat K r X) b Ci.2.2) =
      (chainPath (Record.pieceBase Cat K r i) Ci).map (subBlock (Record.flen Cat K r i) d (Record.flen Cat K r X) b) := by
    simp only [chainPath, List.flatMap_cons, List.flatMap_nil, List.append_nil, piecePath, Record.pieceBase,
      hsl, Bool.false_eq_true, if_false]
    rw [pathOf_eq Cat K r hCi]; rfl
  have tr : ∀ u v, OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 i u →
      OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 i v → Record.occAdj Cat K r i u v = true →
      Record.occAdj Cat K r X (subBlock (Record.flen Cat K r i) d (Record.flen Cat K r X) b u)
        (subBlock (Record.flen Cat K r i) d (Record.flen Cat K r X) b v) = true := by
    intro u v hu hv huv
    refine (Record.occAdj_iff Cat K r hL (occAt_subBlock _ hs hu) (occAt_subBlock _ hs hv)).mpr ?_
    rcases (Record.occAdj_iff Cat K r hLi hu hv).mp huv with h | h
    · exact Or.inl (chainStep_subBlock _ d b hlen h)
    · exact Or.inr (chainStep_subBlock _ d b hlen h)
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [hpath, List.head?_map, hh]; rfl
  · rw [hpath, List.getLast?_map, hl]; rfl
  · rw [hpath]
    exact isChain_map_of_mem _ hch fun x hx y hy hxy => tr x y ((hcv1 x).mpr hx) ((hcv1 y).mpr hy) hxy
  · intro v hv hv1 hv2 w hw hvw
    rw [hpath] at hv ⊢
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    have hu1 : (chainPath (Record.pieceBase Cat K r i) Ci).head? ≠ some u := by
      rw [hh]; intro he; cases he; exact hv1 rfl
    have hu2 : (chainPath (Record.pieceBase Cat K r i) Ci).getLast? ≠ some u := by
      rw [hl]; intro he; cases he; exact hv2 rfl
    obtain ⟨u₁, hm₁, u₂, hm₂, hne, -, -, a₁, a₂⟩ := inner_nbrs hch hnd1 hu hu1 hu2
    have hU := fun x (hx : x ∈ chainPath (Record.pieceBase Cat K r i) Ci) => (hcv1 x).mpr hx
    have b₁ := tr u u₁ (hU u hu) (hU u₁ hm₁) (by rw [Record.occAdj_comm]; exact a₁)
    have b₂ := tr u u₂ (hU u hu) (hU u₂ hm₂) a₂
    rcases Record.occAdj_deg2 Cat K r htr hcov hL _ _ _ _ (occAt_subBlock _ hs (hU u hu))
      (occAt_subBlock _ hs (hU u₁ hm₁)) (occAt_subBlock _ hs (hU u₂ hm₂)) hw b₁ b₂ hvw with e | e | e
    · exact absurd (subBlock_inj _ _ _ _ e hlen) hne
    · exact List.mem_map.mpr ⟨u₁, hm₁, e⟩
    · exact List.mem_map.mpr ⟨u₂, hm₂, e⟩

theorem filterMap_flatMap_eq {α β γ : Type} (L : List α) (f : α → Option β) (g : β → List γ) :
    (L.filterMap f).flatMap g = L.flatMap fun x => match f x with
      | some y => g y
      | none => [] := by
  induction L with
  | nil => rfl
  | cons x L ih => cases h : f x <;> simp [List.filterMap_cons, h, ih]

/-- **The pieces of `X` partition its occurrences**, when the parents with occurrences have chains through all of
theirs. -/
theorem pieces_perm {X : ℕ} (hX : X < Cat.n0 r.program) (hL : 0 < Record.flen Cat K r X)
    (hIH : ∀ i, X < i → i < Cat.n0 r.program → 0 < Record.flen Cat K r i →
      (∀ C, Record.chainOfF Cat K r i = some C →
        (Record.pathOf Cat K r i).Perm (occList (Record.tws Cat K r) (Record.plusTagged Cat K r).2 i)) ∧
      ((∃ B, OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 i B) → (Record.chainOfF Cat K r i).isSome)) :
    ((Record.rootChains Cat K r X ++ Record.slotChains Cat K r (Cat.n0 r.program) X).flatMap
      (chainPath (Record.pieceBase Cat K r X))).Perm
        (occList (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X) := by
  refine List.Perm.trans ?_ (occList_perm _ _ hX).symm
  rw [List.flatMap_append, ← directRoots_eq_rootList]
  refine List.Perm.append (List.Perm.of_eq ?_) ?_
  · unfold Record.rootChains
    induction Record.directRoots Cat K r X with
    | nil => rfl
    | cons B l ih => simp [chainPath, piecePath, Record.pieceBase, ih]
  · rw [slots_reshape Cat K r X fun i db => (occList (Record.tws Cat K r) (Record.plusTagged Cat K r).2 i).map
      (subBlock ((Record.tws Cat K r).word i).length db.1 ((Record.tws Cat K r).word X).length db.2),
      slotChains_eq, filterMap_flatMap_eq]
    refine List.Perm.flatMap_left _ fun ic hic => ?_
    obtain ⟨d, b, hsl, hs⟩ := slotAt_of_mem_flatSlots Cat K r hic
    obtain ⟨hXi, hlen⟩ := slotAt_len _ hs
    obtain ⟨-, hi, -⟩ := mem_flatSlots Cat K r hic
    have hLi : 0 < Record.flen Cat K r ic.1 := by simp only [Record.flen] at hL ⊢; omega
    rw [hsl]
    cases hc : Record.chainOfF Cat K r ic.1 with
    | none =>
        simp only [Option.bind_none]
        cases ho : occList (Record.tws Cat K r) (Record.plusTagged Cat K r).2 ic.1 with
        | nil => exact List.Perm.refl _
        | cons B l =>
            have hB := (mem_occList _ _ _ B).mp (by rw [ho]; simp)
            have := (hIH ic.1 hXi hi hLi).2 ⟨B, hB⟩
            rw [hc] at this; cases this
    | some Ci =>
        simp only [Option.bind_some, Option.map_some]
        simp only [chainPath, List.flatMap_cons, List.flatMap_nil, List.append_nil, piecePath, Record.pieceBase,
          hsl, Bool.false_eq_true, if_false]
        exact ((hIH ic.1 hXi hi hLi).1 Ci hc).map _

end Pieces

/-! ## The descending induction -/

section Induction

variable {Cat K r}

/-- **The invariant of the descending pass at `X`**: a chain of `X` is one path through all its occurrences, and `X`
has a chain as soon as it has an occurrence. -/
def Record.ChainInv (X : ℕ) : Prop :=
  (∀ C, Record.chainOfF Cat K r X = some C → SpliceInv (Record.occAdj Cat K r X) (Record.pieceBase Cat K r X)
    (OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X) [C]) ∧
  ((∃ B, OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X B) → (Record.chainOfF Cat K r X).isSome)

theorem chainInv_perm {X : ℕ} (hL : 0 < Record.flen Cat K r X) (h : Record.ChainInv (Cat := Cat) (K := K) (r := r) X)
    {C : Chain} (hC : Record.chainOfF Cat K r X = some C) :
    (Record.pathOf Cat K r X).Perm (occList (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X) := by
  obtain ⟨-, hnd, hcv⟩ := h.1 C hC
  rw [pathOf_eq Cat K r hC]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hnd hcv
  refine (List.perm_ext_iff_of_nodup hnd (occList_nodup _ _ _ hL)).mpr fun B => ?_
  rw [mem_occList, hcv]

/-- **The descending induction**: given connectivity at the addresses of the nodes of the program, and at most one
piece at the other flattened nodes. -/
theorem chainInv_all (htr : Cat.TransColour) (hcov : r.Covered Cat K)
    (hconn : ∀ X < Cat.n0 r.program, 0 < Record.flen Cat K r X → (∃ q, Cat.flatAddr r.program q = X) →
      (∃ B, OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X B) →
      Conn (Record.occAdj Cat K r X) (OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X))
    (hone : ∀ X < Cat.n0 r.program, 0 < Record.flen Cat K r X → (∀ q, Cat.flatAddr r.program q ≠ X) →
      Record.directRoots Cat K r X = [] ∧ (Record.flatSlots Cat K r X).length ≤ 1) :
    ∀ k X, Cat.n0 r.program - X ≤ k → X < Cat.n0 r.program → 0 < Record.flen Cat K r X →
      Record.ChainInv (Cat := Cat) (K := K) (r := r) X := by
  intro k
  induction k with
  | zero => intro X hk hX; omega
  | succ k ih =>
  intro X hk hX hL
  have hIH : ∀ i, X < i → i < Cat.n0 r.program → 0 < Record.flen Cat K r i →
      (∀ C, Record.chainOfF Cat K r i = some C →
        (Record.pathOf Cat K r i).Perm (occList (Record.tws Cat K r) (Record.plusTagged Cat K r).2 i)) ∧
      ((∃ B, OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 i B) → (Record.chainOfF Cat K r i).isSome) :=
    fun i h1 h2 h3 => ⟨fun C hC => chainInv_perm h3 (ih i (by omega) h2 h3) hC, (ih i (by omega) h2 h3).2⟩
  have hperm := pieces_perm hX hL hIH
  have hInv : SpliceInv (Record.occAdj Cat K r X) (Record.pieceBase Cat K r X)
      (OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X)
      (Record.rootChains Cat K r X ++ Record.slotChains Cat K r (Cat.n0 r.program) X) := by
    refine ⟨?_, hperm.nodup_iff.mpr (occList_nodup _ _ _ hL),
      fun v => (mem_occList _ _ _ v).symm.trans hperm.mem_iff.symm⟩
    intro C hC
    rcases List.mem_append.mp hC with hC | hC
    · obtain ⟨B, -, rfl⟩ := List.mem_map.mp hC
      refine ⟨⟨rfl, rfl, List.isChain_singleton _⟩, ?_⟩
      intro v hv h1 _
      simp [chainPath, piecePath, Record.pieceBase] at hv
      exact absurd hv h1
    · rw [slotChains_eq] at hC
      obtain ⟨ic, hic, hCe⟩ := List.mem_filterMap.mp hC
      obtain ⟨d, b, hsl, hs⟩ := slotAt_of_mem_flatSlots Cat K r hic
      obtain ⟨hXi, hlen⟩ := slotAt_len _ hs
      obtain ⟨-, hi, -⟩ := mem_flatSlots Cat K r hic
      have hLi : 0 < Record.flen Cat K r ic.1 := by simp only [Record.flen] at hL ⊢; omega
      cases hc : Record.chainOfF Cat K r ic.1 with
      | none => rw [hc] at hCe; cases hCe
      | some Ci =>
          rw [hc, hsl] at hCe
          simp only [Option.bind_some, Option.map_some, Option.some.injEq] at hCe
          subst hCe
          exact slotPiece_ok htr hcov hL hsl hs hc ((ih ic.1 (by omega) hi hLi).1 Ci hc)
  have hne : (∃ B, OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X B) →
      Record.rootChains Cat K r X ++ Record.slotChains Cat K r (Cat.n0 r.program) X ≠ [] := by
    rintro ⟨B, hB⟩ he
    have := (hInv.2.2 B).mp hB
    rw [he] at this
    simp at this
  refine ⟨fun C hC => ?_, fun hB => ?_⟩
  · rw [chainOfF_eq] at hC
    split at hC
    · rename_i C' hC'
      cases hC
      have := spliceChains_inv (Record.occAdj_comm Cat K r X)
        (Record.rootChains Cat K r X ++ Record.slotChains Cat K r (Cat.n0 r.program) X).length
        (Record.occAdj_deg2 Cat K r htr hcov hL) _ hInv
      rwa [hC'] at this
    · cases hC
  · by_cases htop : ∃ q, Cat.flatAddr r.program q = X
    · obtain ⟨C, hC, -⟩ := spliceChains_spec (Record.occAdj_comm Cat K r X)
        (Record.occAdj_deg2 Cat K r htr hcov hL) (hconn X hX hL htop hB) _ _ (hne hB) le_rfl hInv
      rw [chainOfF_eq, hC]; rfl
    · obtain ⟨hr, hs⟩ := hone X hX hL (fun q hq => htop ⟨q, hq⟩)
      have hlen : (Record.rootChains Cat K r X ++ Record.slotChains Cat K r (Cat.n0 r.program) X).length ≤ 1 := by
        simp only [List.length_append, Record.rootChains, List.length_map, hr, List.length_nil, zero_add]
        exact (List.length_filterMap_le _ _).trans hs
      cases hcs : Record.rootChains Cat K r X ++ Record.slotChains Cat K r (Cat.n0 r.program) X with
      | nil => exact absurd hcs (hne hB)
      | cons C0 rest =>
          rw [hcs] at hlen
          have : rest = [] := by
            cases rest with
            | nil => rfl
            | cons _ _ => simp at hlen
          subst this
          rw [chainOfF_eq, hcs]; rfl

end Induction

end SymPlGH.Paper.Section14Record
