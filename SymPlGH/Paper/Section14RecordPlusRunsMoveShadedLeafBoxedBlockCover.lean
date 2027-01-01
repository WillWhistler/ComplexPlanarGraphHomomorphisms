module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedTracks

/-!
# A face covered through a renaming of the sides of its reading (proof of Lemma 14.23)

A face of a record with the content of a covered face of another record is covered when its reading slots are the
other reading slots renamed, and every occurrence of an old node at a side read by the other face is an occurrence at
the renamed side; the new nodes have no occurrences in the other record at all (`faceCoverAt_ofFaceMap'`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit}

/-- **A face of a record that is a face of another record with its reading renamed is covered**, the renaming
checked at the sides that the other face reads, for the old nodes; the new nodes occur nowhere in the other
record. -/
theorem faceCoverAt_ofFaceMap' {r r' : Record} (hp : r'.program = r.program) (τ : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ) {f ι : ℕ}
    (hf : f < r'.faces.length) (hlt : ι < r.faces.length)
    (hread : Record.readingSlots Cat r' f = (Record.readingSlots Cat r ι).map τ)
    (htag : Record.nodeTagged Cat K r' (Record.faceContent r' f) = Record.nodeTagged Cat K r (Record.faceContent r ι))
    (hlegs : r'.exprLegs K (Record.faceContent r' f) = r.exprLegs K (Record.faceContent r ι)) {n₀ : ℕ}
    (hnew : ∀ q, n₀ ≤ q → q < r.program.length → 0 < Record.itemLen Cat r q → ∀ B, ¬ Record.WBlockAt Cat K r q B)
    (hside : ∀ q κ c sd, q < n₀ → Record.SideOcc Cat r q κ c sd →
      (∃ it ∈ Record.faceReading (r.faces.getD ι ([], [], 0)), it.key = κ ∧ it.sideCode = c) → ∃ κ' c' sd',
        Record.SideOcc Cat r' q κ' c' sd' ∧ ∀ p < Record.itemLen Cat r q,
          τ (κ, c, occPos (Record.itemLen Cat r q) sd p) = (κ', c', occPos (Record.itemLen Cat r q) sd' p))
    (h : FaceCoverAt (Cat := Cat) (K := K) r ι) : FaceCoverAt (Cat := Cat) (K := K) r' f := by
  have eI : Record.itemLen Cat r' = Record.itemLen Cat r := by funext q; unfold Record.itemLen; rw [hp]
  intro t ht
  rw [hlegs] at ht
  obtain ⟨h1, h2, h3⟩ := h t ht
  rw [hread, htag, hp]
  refine ⟨by rw [List.length_map, hp]; exact h1,
    by rw [List.length_map, List.length_map]; rw [List.length_map] at h2; exact h2,
    fun q hq hpos L w R hW kd hkd => ?_⟩
  simp only [hp] at hq hkd ⊢
  rw [eI] at hpos ⊢
  by_cases hqn : q < n₀
  swap
  · exfalso
    rcases h3 q hq hpos L w R hW kd hkd with ⟨κ, c, sd, hs, -⟩ | ⟨g, X, hX, -⟩
    · obtain ⟨o, b⟩ := sd
      exact hnew q (by omega) hq hpos (.side κ c o b) hs
    · exact hnew q (by omega) hq hpos (.content g X) hX
  rcases h3 q hq hpos L w R hW kd hkd with ⟨κ, c, sd, hs, hS'⟩ | ⟨g, X, hX, hT⟩
  · have hread' : ∃ it ∈ Record.faceReading (r.faces.getD ι ([], [], 0)), it.key = κ ∧ it.sideCode = c := by
      have hm := List.mem_of_getElem? (hS' 0 hpos)
      unfold Record.readingSlots at hm
      obtain ⟨it, hit, hs₁⟩ := List.mem_flatMap.mp hm
      obtain ⟨k, -, e⟩ := List.mem_map.mp hs₁
      simp only [Prod.mk.injEq] at e
      exact ⟨it, hit, e.1, e.2.1⟩
    obtain ⟨κ', c', sd', hs', hτ⟩ := hside q κ c sd hqn hs hread'
    refine .inl ⟨κ', c', sd', hs', fun p hp' => ?_⟩
    rw [List.getElem?_map, hS' p hp', Option.map_some, hτ p hp']
  · have h0 := hT 0 hpos
    rw [List.getElem?_map] at h0
    obtain ⟨y, hy, hy'⟩ := Option.map_eq_some_iff.mp h0
    simp only [Record.wLetter, WPos.content.injEq] at hy'
    obtain ⟨rfl, -⟩ := hy'
    refine .inr ⟨f, X, ⟨hf, ?_⟩, fun p hp' => ?_⟩
    · rw [htag, hp]; exact hX.2
    · have hp1 := hT p hp'
      rw [List.getElem?_map] at hp1 ⊢
      obtain ⟨y, hy, hy'⟩ := Option.map_eq_some_iff.mp hp1
      simp only [Record.wLetter, WPos.content.injEq] at hy'
      rw [hy, Option.map_some]
      simp only [Record.wLetter, hp, hy'.2]

/-! ## Readings in blocks -/

/-- The slots of a list of items, with the letters of each item given by `L`. -/
def blockSlots (L : ℕ → ℕ) (X : List RItem) : List (ℕ × ℕ × ℕ) :=
  X.flatMap fun it => (List.range (L it.node)).map fun k => (it.key, it.sideCode, k)

theorem readingSlots_eq_blockSlots (r : Record) (f : ℕ) :
    Record.readingSlots Cat r f = blockSlots (Record.itemLen Cat r) (Record.faceReading (r.faces.getD f ([], [], 0))) :=
  rfl

theorem blockSlots_append (L : ℕ → ℕ) (X Y : List RItem) :
    blockSlots L (X ++ Y) = blockSlots L X ++ blockSlots L Y := by
  simp [blockSlots]

/-- The letters before the item `i` of a block. -/
def blockOff (L : ℕ → ℕ) (B : List RItem) (i : ℕ) : ℕ := ((B.take i).map fun it => L it.node).sum

theorem occPos_shift (n o : ℕ) (sd : ℕ × Bool) {p : ℕ} (hp : p < n) :
    o + occPos n sd p = occPos n (o + sd.1, sd.2) p := by
  unfold occPos; cases sd.2 <;> simp <;> omega

/-- **The slots of a block, renamed, are the slots of one item** with as many letters, when the renaming takes the
letter `k` of the item `i` to the letter `o + off i + k` of the item. -/
theorem block_map (L : ℕ → ℕ) (τ : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ) (a : RItem) :
    ∀ (B : List RItem) (o : ℕ), (∀ i (hi : i < B.length) k, τ ((B[i]).key, (B[i]).sideCode, k) =
      (a.key, a.sideCode, o + blockOff L B i + k)) →
      (blockSlots L B).map τ = (List.range (B.map fun it => L it.node).sum).map fun k => (a.key, a.sideCode, o + k)
  | [], _, _ => by simp [blockSlots]
  | it :: B, o, h => by
    have h0 : ∀ k, τ (it.key, it.sideCode, k) = (a.key, a.sideCode, o + k) := fun k => by
      have := h 0 (by simp) k
      simpa only [List.getElem_cons_zero, blockOff, List.take_zero, List.map_nil, List.sum_nil, Nat.add_zero]
        using this
    have ih := block_map L τ a B (o + L it.node) fun i hi k => by
      have := h (i + 1) (by simp; omega) k
      simp only [List.getElem_cons_succ, blockOff, List.take_succ_cons, List.map_cons, List.sum_cons] at this
      rw [this]; simp [blockOff]; omega
    simp only [blockSlots, List.flatMap_cons, List.map_append] at ih ⊢
    rw [ih, List.map_cons, List.sum_cons, List.range_add, List.map_append]
    congr 1
    · rw [List.map_map]; exact List.map_congr_left fun k _ => h0 k
    · rw [List.map_map]; exact List.map_congr_left fun k _ => by simp [Nat.add_assoc]

/-- **The slots of blocks, renamed, are the slots of the items that take them in**, one item for each block. -/
theorem blocks_map (L : ℕ → ℕ) (τ : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ) :
    ∀ (Bl : List (List RItem)) (A : List RItem), Bl.length = A.length →
      (∀ j (hj : j < Bl.length) (hj' : j < A.length), L (A[j]).node = ((Bl[j]).map fun it => L it.node).sum) →
      (∀ j (hj : j < Bl.length) (hj' : j < A.length) i (hi : i < (Bl[j]).length) k,
        τ (((Bl[j])[i]).key, ((Bl[j])[i]).sideCode, k) = ((A[j]).key, (A[j]).sideCode, blockOff L (Bl[j]) i + k)) →
      (blockSlots L Bl.flatten).map τ = blockSlots L A
  | [], [], _, _, _ => rfl
  | [], _ :: _, h, _, _ => by simp at h
  | _ :: _, [], h, _, _ => by simp at h
  | B :: Bl, a :: A, hl, hL, hτ => by
    have ih := blocks_map L τ Bl A (by simpa using hl)
      (fun j hj hj' => by
        have := hL (j + 1) (by simp; omega) (by simp; omega)
        simpa using this)
      (fun j hj hj' i hi k => by
        have := hτ (j + 1) (by simp; omega) (by simp; omega) i (by simpa using hi) k
        simpa using this)
    rw [List.flatten_cons, blockSlots_append, List.map_append, ih]
    have hB := block_map L τ a B 0 fun i hi k => by
      have := hτ 0 (by simp) (by simp) i (by simpa using hi) k
      simpa using this
    rw [hB]
    have hLa : L a.node = (B.map fun it => L it.node).sum := by
      have := hL 0 (by simp) (by simp)
      simpa only [List.getElem_cons_zero] using this
    rw [show a :: A = [a] ++ A from rfl, blockSlots_append]
    simp [blockSlots, hLa]

/-! ## The renaming of the blocks -/

/-- The entries of a block: each item with the item that takes it in and its letters before. -/
def blockTblB (L : ℕ → ℕ) (a : RItem) : ℕ → List RItem → List ((ℕ × ℕ) × (ℕ × ℕ × ℕ))
  | _, [] => []
  | o, it :: B => ((it.key, it.sideCode), (a.key, a.sideCode, o)) :: blockTblB L a (o + L it.node) B

/-- The entries of a list of blocks. -/
def blockTbl (L : ℕ → ℕ) : List (List RItem) → List RItem → List ((ℕ × ℕ) × (ℕ × ℕ × ℕ))
  | B :: Bl, a :: A => blockTblB L a 0 B ++ blockTbl L Bl A
  | _, _ => []

/-- **The renaming of the slots of the blocks**: a slot of an item of a block goes to the slot of the item that takes
the block in, moved by the letters before; other slots stay. -/
def blockRen (L : ℕ → ℕ) (Bl : List (List RItem)) (A : List RItem) (x : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  match (blockTbl L Bl A).lookup (x.1, x.2.1) with
  | some v => (v.1, v.2.1, v.2.2 + x.2.2)
  | none => x

theorem lookup_of_mem_nodup_sl {α β : Type} [DecidableEq α] :
    ∀ {l : List (α × β)} {x : α} {v : β}, (l.map Prod.fst).Nodup → (x, v) ∈ l → l.lookup x = some v
  | [], _, _, _, h => by cases h
  | (y, w) :: l, x, v, hnd, h => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp h with e | h
    · simp only [Prod.mk.injEq] at e; obtain ⟨rfl, rfl⟩ := e; simp
    · have hxy : x ≠ y := fun e => hnd.1 (e ▸ List.mem_map.mpr ⟨(x, v), h, rfl⟩)
      simp only [List.lookup_cons, beq_iff_eq, hxy, ↓reduceIte, if_false]
      rw [show (x == y) = false from by simpa using hxy]
      exact lookup_of_mem_nodup_sl hnd.2 h

theorem lookup_none_sl {α β : Type} [DecidableEq α] :
    ∀ {l : List (α × β)} {x : α}, x ∉ l.map Prod.fst → l.lookup x = none
  | [], _, _ => rfl
  | (y, w) :: l, x, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    rw [List.lookup_cons, show (x == y) = false from by simpa using h.1]
    exact lookup_none_sl h.2

theorem blockTblB_fst (L : ℕ → ℕ) (a : RItem) : ∀ (o : ℕ) (B : List RItem),
    (blockTblB L a o B).map Prod.fst = B.map fun it => (it.key, it.sideCode)
  | _, [] => rfl
  | o, it :: B => by simp [blockTblB, blockTblB_fst L a (o + L it.node) B]

theorem blockTbl_fst (L : ℕ → ℕ) : ∀ (Bl : List (List RItem)) (A : List RItem), Bl.length = A.length →
    (blockTbl L Bl A).map Prod.fst = Bl.flatten.map fun it => (it.key, it.sideCode)
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | B :: Bl, a :: A, h => by
    simp only [blockTbl, List.map_append, blockTblB_fst, List.flatten_cons]
    rw [blockTbl_fst L Bl A (by simpa using h)]

theorem blockTblB_mem (L : ℕ → ℕ) (a : RItem) : ∀ (B : List RItem) (o i : ℕ) (hi : i < B.length),
    (((B[i]).key, (B[i]).sideCode), (a.key, a.sideCode, o + blockOff L B i)) ∈ blockTblB L a o B
  | [], _, _, hi => by simp at hi
  | it :: B, o, 0, _ => by simp [blockTblB, blockOff]
  | it :: B, o, i + 1, hi => by
    have := blockTblB_mem L a B (o + L it.node) i (by simpa using hi)
    simp only [blockTblB, List.getElem_cons_succ, List.mem_cons]
    refine .inr ?_
    have e : o + blockOff L (it :: B) (i + 1) = o + L it.node + blockOff L B i := by
      simp [blockOff, Nat.add_assoc]
    rw [e]; exact this

theorem blockTbl_mem (L : ℕ → ℕ) : ∀ (Bl : List (List RItem)) (A : List RItem) (j : ℕ) (hj : j < Bl.length)
    (hj' : j < A.length) (i : ℕ) (hi : i < (Bl[j]).length),
    ((((Bl[j])[i]).key, ((Bl[j])[i]).sideCode), ((A[j]).key, (A[j]).sideCode, blockOff L (Bl[j]) i)) ∈
      blockTbl L Bl A
  | [], _, _, hj, _, _, _ => by simp at hj
  | _ :: _, [], _, _, hj', _, _ => by simp at hj'
  | B :: Bl, a :: A, 0, _, _, i, hi => by
    simp only [blockTbl, List.getElem_cons_zero, List.mem_append]
    have := blockTblB_mem L a B 0 i hi
    rw [Nat.zero_add] at this
    exact .inl this
  | B :: Bl, a :: A, j + 1, hj, hj', i, hi => by
    simp only [blockTbl, List.getElem_cons_succ, List.mem_append]
    exact .inr (blockTbl_mem L Bl A j (by simpa using hj) (by simpa using hj') i hi)

/-- **The renaming of the slots of the blocks** takes the reading in blocks then the rest to the reading of the items
that take the blocks in then the rest, when the items of the reading have distinct keys and sides. -/
theorem blockRen_slots (L : ℕ → ℕ) (Bl : List (List RItem)) (A C : List RItem) (hl : Bl.length = A.length)
    (hL : ∀ j (hj : j < Bl.length) (hj' : j < A.length), L (A[j]).node = ((Bl[j]).map fun it => L it.node).sum)
    (hnd : ((Bl.flatten ++ C).map fun it => (it.key, it.sideCode)).Nodup) :
    (blockSlots L (Bl.flatten ++ C)).map (blockRen L Bl A) = blockSlots L (A ++ C) := by
  have hfst := blockTbl_fst L Bl A hl
  have hnd₁ : ((blockTbl L Bl A).map Prod.fst).Nodup := by
    rw [hfst]; rw [List.map_append] at hnd; exact (List.nodup_append.mp hnd).1
  rw [blockSlots_append, blockSlots_append, List.map_append]
  congr 1
  · refine blocks_map L _ Bl A hl hL fun j hj hj' i hi k => ?_
    unfold blockRen
    simp only
    rw [lookup_of_mem_nodup_sl hnd₁ (blockTbl_mem L Bl A j hj hj' i hi)]
  · conv_rhs => rw [← List.map_id (blockSlots L C)]
    refine List.map_congr_left fun x hx => ?_
    unfold blockSlots at hx
    obtain ⟨it, hit, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp hx
    unfold blockRen
    simp only
    rw [lookup_none_sl]
    · rfl
    · rw [hfst]
      intro hm
      rw [List.map_append] at hnd
      exact (List.nodup_append.mp hnd).2.2 _ hm _ (List.mem_map.mpr ⟨it, hit, rfl⟩) rfl

theorem blockRen_item (L : ℕ → ℕ) (Bl : List (List RItem)) (A : List RItem) (hl : Bl.length = A.length)
    (hnd : (Bl.flatten.map fun it => (it.key, it.sideCode)).Nodup) (j : ℕ) (hj : j < Bl.length) (hj' : j < A.length)
    (i : ℕ) (hi : i < (Bl[j]).length) (k : ℕ) :
    blockRen L Bl A (((Bl[j])[i]).key, ((Bl[j])[i]).sideCode, k) =
      ((A[j]).key, (A[j]).sideCode, blockOff L (Bl[j]) i + k) := by
  have hnd₁ : ((blockTbl L Bl A).map Prod.fst).Nodup := by rw [blockTbl_fst L Bl A hl]; exact hnd
  unfold blockRen
  simp only
  rw [lookup_of_mem_nodup_sl hnd₁ (blockTbl_mem L Bl A j hj hj' i hi)]

theorem blockRen_rest (L : ℕ → ℕ) (Bl : List (List RItem)) (A : List RItem) (hl : Bl.length = A.length)
    {κ c : ℕ} (h : (κ, c) ∉ Bl.flatten.map fun it => (it.key, it.sideCode)) (k : ℕ) :
    blockRen L Bl A (κ, c, k) = (κ, c, k) := by
  unfold blockRen
  simp only
  rw [lookup_none_sl (by rw [blockTbl_fst L Bl A hl]; exact h)]

/-- **A face whose reading takes in, item by item, the blocks of the reading of a covered face with the same content
is covered**: the blocks read as many letters as the items that take them in, every occurrence of an old node at an
item of a block is one at the item that takes the block in, moved by the letters before it in the block, every
occurrence at the rest is one at the same side, and the new nodes occur nowhere in the other record. -/
theorem faceCoverAt_blocks {r r' : Record} (hp : r'.program = r.program) {f ι : ℕ}
    (hf : f < r'.faces.length) (hlt : ι < r.faces.length)
    (htag : Record.nodeTagged Cat K r' (Record.faceContent r' f) = Record.nodeTagged Cat K r (Record.faceContent r ι))
    (hlegs : r'.exprLegs K (Record.faceContent r' f) = r.exprLegs K (Record.faceContent r ι))
    {Bl : List (List RItem)} {A C : List RItem}
    (hrr : Record.faceReading (r.faces.getD ι ([], [], 0)) = Bl.flatten ++ C)
    (hrr' : Record.faceReading (r'.faces.getD f ([], [], 0)) = A ++ C) (hl : Bl.length = A.length)
    (hL : ∀ j (hj : j < Bl.length) (hj' : j < A.length),
      Record.itemLen Cat r (A[j]).node = ((Bl[j]).map fun it => Record.itemLen Cat r it.node).sum)
    (hnd : ((Bl.flatten ++ C).map fun it => (it.key, it.sideCode)).Nodup) {n₀ : ℕ}
    (hnew : ∀ q, n₀ ≤ q → q < r.program.length → 0 < Record.itemLen Cat r q → ∀ B, ¬ Record.WBlockAt Cat K r q B)
    (hsA : ∀ j (hj : j < Bl.length) (hj' : j < A.length) i (hi : i < (Bl[j]).length) q sd, q < n₀ →
      Record.SideOcc Cat r q ((Bl[j])[i]).key ((Bl[j])[i]).sideCode sd →
      Record.SideOcc Cat r' q (A[j]).key (A[j]).sideCode
        (blockOff (Record.itemLen Cat r) (Bl[j]) i + sd.1, sd.2))
    (hsC : ∀ it ∈ C, ∀ q sd, q < n₀ → Record.SideOcc Cat r q it.key it.sideCode sd →
      Record.SideOcc Cat r' q it.key it.sideCode sd)
    (h : FaceCoverAt (Cat := Cat) (K := K) r ι) : FaceCoverAt (Cat := Cat) (K := K) r' f := by
  have eI : Record.itemLen Cat r' = Record.itemLen Cat r := by funext q; unfold Record.itemLen; rw [hp]
  set L := Record.itemLen Cat r with hLd
  refine faceCoverAt_ofFaceMap' hp (blockRen L Bl A) hf hlt ?_ htag hlegs hnew ?_ h
  · rw [readingSlots_eq_blockSlots, readingSlots_eq_blockSlots, hrr, hrr', eI]
    exact (blockRen_slots L Bl A C hl hL hnd).symm
  · rintro q κ c sd hq hs ⟨it, hit, rfl, rfl⟩
    rw [hrr] at hit
    rcases List.mem_append.mp hit with hit | hit
    · obtain ⟨B, hB, hitB⟩ := List.mem_flatten.mp hit
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hB
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hitB
      have hj' : j < A.length := by omega
      refine ⟨(A[j]).key, (A[j]).sideCode, (blockOff L (Bl[j]) i + sd.1, sd.2), hsA j hj hj' i hi q sd hq hs,
        fun p hp' => ?_⟩
      have hnd' : (Bl.flatten.map fun it => (it.key, it.sideCode)).Nodup := by
        rw [List.map_append] at hnd; exact (List.nodup_append.mp hnd).1
      rw [blockRen_item L Bl A hl hnd' j hj hj' i hi, occPos_shift _ _ _ hp']
    · refine ⟨it.key, it.sideCode, sd, hsC it hit q sd hq hs, fun p _ => ?_⟩
      refine blockRen_rest L Bl A hl (fun hm => ?_) _
      rw [List.map_append] at hnd
      exact (List.nodup_append.mp hnd).2.2 _ hm _ (List.mem_map.mpr ⟨it, hit, rfl⟩) rfl

end SymPlGH.Paper.Section14Record
