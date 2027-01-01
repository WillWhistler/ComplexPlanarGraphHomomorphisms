module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveReroot
public import SymPlGH.Paper.Section14RecordMoveM2Op
public import SymPlGH.Paper.Section14RecordPlusRunsSharedLeaf

/-!
# Re-rooting renames the letters of the items (proof of Lemma 14.8, Lemma 14.39(d))

Re-rooting the trees of the vertices of a contraction puts every crossing on the path under the key `B + key`, its
near side the old far side and its far side the old near side; the items of the readings follow (`relabel B N`, for
the keys `N` of the re-rooted trees). The program, the expressions and the contents stay. On the letters of the
diagram this is the exchange `rerootW B N` of the letter `k` of the side `c` of the key `κ` with the letter `k` of the
other side of `B + κ`, for the keys `κ < B` with `B + κ ∈ N`; it is its own inverse and takes the letters, the joins,
the ends and the occurrences of each diagram to those of the other (`runIso_reroot`). So re-rooting keeps the runs of
the diagram (`plusRunInvW_reroot`) and the invariant of the expansion (`plusInv_reroot`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

/-! ## The renaming -/

/-- The other side of a crossing: the near and the far side exchanged, a readout leaf kept. -/
def swapCode (c : ℕ) : ℕ := if c = 0 then 1 else if c = 1 then 0 else c

theorem swapCode_swapCode (c : ℕ) : swapCode (swapCode c) = c := by
  rcases c with _ | _ | c <;> simp [swapCode]

theorem swapCode_lt_two {c : ℕ} : swapCode c < 2 ↔ c < 2 := by
  rcases c with _ | _ | c <;> simp [swapCode]

theorem swapCode_eq_two {c : ℕ} : swapCode c = 2 ↔ c = 2 := by
  rcases c with _ | _ | c <;> simp [swapCode]

/-- The key of an item after re-rooting. -/
def rerootKey (B : ℕ) (N : List ℕ) (κ : ℕ) : ℕ := if B + κ ∈ N then B + κ else κ

/-- The side code of an item after re-rooting. -/
def rerootCode (B : ℕ) (N : List ℕ) (κ c : ℕ) : ℕ := if B + κ ∈ N then swapCode c else c

theorem rerootCode_rerootCode (B : ℕ) (N : List ℕ) (κ c : ℕ) : rerootCode B N κ (rerootCode B N κ c) = c := by
  unfold rerootCode; split_ifs
  · exact swapCode_swapCode c
  · rfl

theorem rerootCode_lt_two {B : ℕ} {N : List ℕ} {κ c : ℕ} : rerootCode B N κ c < 2 ↔ c < 2 := by
  unfold rerootCode; split_ifs
  · exact swapCode_lt_two
  · exact Iff.rfl

theorem rerootCode_eq_two {B : ℕ} {N : List ℕ} {κ c : ℕ} : rerootCode B N κ c = 2 ↔ c = 2 := by
  unfold rerootCode; split_ifs
  · exact swapCode_eq_two
  · exact Iff.rfl

theorem rerootKey_inj {B : ℕ} {N : List ℕ} {κ κ' : ℕ} (h : κ < B) (h' : κ' < B)
    (e : rerootKey B N κ = rerootKey B N κ') : κ = κ' := by
  unfold rerootKey at e; split_ifs at e <;> omega

/-- **The letters of the diagram after re-rooting**: the letter `k` of the side `c` of a key `κ < B` with `B + κ ∈ N`
and the letter `k` of the other side of `B + κ` are exchanged; every other letter stays. -/
def rerootW (B : ℕ) (N : List ℕ) : WPos → WPos
  | .content f x => .content f x
  | .side κ c k => if κ < B ∧ B + κ ∈ N then .side (B + κ) (swapCode c) k
      else if B ≤ κ ∧ κ - B < B ∧ κ ∈ N then .side (κ - B) (swapCode c) k else .side κ c k

theorem rerootW_inv (B : ℕ) (N : List ℕ) (x : WPos) : rerootW B N (rerootW B N x) = x := by
  cases x with
  | content f x => rfl
  | side κ c k =>
    by_cases h₁ : κ < B ∧ B + κ ∈ N
    · have h₂ : ¬ (B + κ < B ∧ B + (B + κ) ∈ N) := fun h => by omega
      have h₃ : B ≤ B + κ ∧ B + κ - B < B ∧ B + κ ∈ N := ⟨by omega, by omega, h₁.2⟩
      simp only [rerootW, h₁, h₂, h₃, and_self, ite_true, ite_false, swapCode_swapCode,
        Nat.add_sub_cancel_left]
    · by_cases h₂ : B ≤ κ ∧ κ - B < B ∧ κ ∈ N
      · have h₃ : κ - B < B ∧ B + (κ - B) ∈ N := ⟨h₂.2.1, by rw [Nat.add_sub_cancel' h₂.1]; exact h₂.2.2⟩
        simp only [rerootW, h₁, h₂, h₃, and_self, ite_true, ite_false, swapCode_swapCode,
          Nat.add_sub_cancel' h₂.1]
      · simp only [rerootW, h₁, h₂, ite_false]

theorem rerootW_side {B : ℕ} {N : List ℕ} {κ : ℕ} (hκ : κ < B) (c k : ℕ) :
    rerootW B N (.side κ c k) = .side (rerootKey B N κ) (rerootCode B N κ c) k := by
  unfold rerootW rerootKey rerootCode
  by_cases h : B + κ ∈ N
  · simp [hκ, h]
  · have : ¬ (B ≤ κ ∧ κ - B < B ∧ κ ∈ N) := fun h' => by omega
    simp [h, this]

theorem rerootW_side' {B : ℕ} {N : List ℕ} {κ : ℕ} (hκ : κ < B) (c k : ℕ) :
    rerootW B N (.side (rerootKey B N κ) c k) = .side κ (rerootCode B N κ c) k := by
  have := rerootW_side (N := N) hκ (rerootCode B N κ c) k
  rw [rerootCode_rerootCode] at this
  rw [← this, rerootW_inv]

/-- **The occurrences of the nodes after re-rooting**: an occurrence at the side `c` of a key `κ < B` with
`B + κ ∈ N` and the same occurrence at the other side of `B + κ` are exchanged; every other occurrence stays. -/
def rerootB (B : ℕ) (N : List ℕ) : WBlock → WBlock
  | .content f X => .content f X
  | .side κ c off rev => if κ < B ∧ B + κ ∈ N then .side (B + κ) (swapCode c) off rev
      else if B ≤ κ ∧ κ - B < B ∧ κ ∈ N then .side (κ - B) (swapCode c) off rev else .side κ c off rev

theorem rerootB_inv (B : ℕ) (N : List ℕ) (X : WBlock) : rerootB B N (rerootB B N X) = X := by
  cases X with
  | content f X => rfl
  | side κ c off rev =>
    by_cases h₁ : κ < B ∧ B + κ ∈ N
    · have h₂ : ¬ (B + κ < B ∧ B + (B + κ) ∈ N) := fun h => by omega
      have h₃ : B ≤ B + κ ∧ B + κ - B < B ∧ B + κ ∈ N := ⟨by omega, by omega, h₁.2⟩
      simp only [rerootB, h₁, h₂, h₃, and_self, ite_true, ite_false, swapCode_swapCode,
        Nat.add_sub_cancel_left]
    · by_cases h₂ : B ≤ κ ∧ κ - B < B ∧ κ ∈ N
      · have h₃ : κ - B < B ∧ B + (κ - B) ∈ N := ⟨h₂.2.1, by rw [Nat.add_sub_cancel' h₂.1]; exact h₂.2.2⟩
        simp only [rerootB, h₁, h₂, h₃, and_self, ite_true, ite_false, swapCode_swapCode,
          Nat.add_sub_cancel' h₂.1]
      · simp only [rerootB, h₁, h₂, ite_false]

theorem rerootB_side {B : ℕ} {N : List ℕ} {κ : ℕ} (hκ : κ < B) (c off : ℕ) (rev : Bool) :
    rerootB B N (.side κ c off rev) = .side (rerootKey B N κ) (rerootCode B N κ c) off rev := by
  unfold rerootB rerootKey rerootCode
  by_cases h : B + κ ∈ N
  · simp [hκ, h]
  · have : ¬ (B ≤ κ ∧ κ - B < B ∧ κ ∈ N) := fun h' => by omega
    simp [h, this]

theorem rerootB_side' {B : ℕ} {N : List ℕ} {κ : ℕ} (hκ : κ < B) (c off : ℕ) (rev : Bool) :
    rerootB B N (.side (rerootKey B N κ) c off rev) = .side κ (rerootCode B N κ c) off rev := by
  have := rerootB_side (N := N) hκ (rerootCode B N κ c) off rev
  rw [rerootCode_rerootCode] at this
  rw [← this, rerootB_inv]

/-! ## The operation -/

/-- **Re-rooting on the items of a record**, from `r` to `r'`, below the bound `B`, with the keys `N` of the
re-rooted trees: the program and the expressions stay; every item of a reading is relabelled (`relabel B N`); the
crossings and the readout leaves of the trees are those of `r` under the new keys; the keys of `r` lie below `B`. -/
structure Record.RerootItems (B : ℕ) (N : List ℕ) (r r' : Record) : Prop where
  program : r'.program = r.program
  exprs : r'.exprs = r.exprs
  forms : r'.forms = r.forms
  faces : r'.faces = r.faces.map fun f => (f.1, f.2.1.map (List.map (relabel B N)), f.2.2)
  itemKeys : ∀ it ∈ r.allItems, it.key < B
  crossKeys : ∀ x ∈ Record.crossingItems r, x.1 < B
  readKeys : ∀ x ∈ Record.readoutItems r, x.1 < B
  crossings : ∀ x, x ∈ Record.crossingItems r' ↔ ∃ y ∈ Record.crossingItems r, x = (rerootKey B N y.1, y.2)
  readouts : ∀ x, x ∈ Record.readoutItems r' ↔ ∃ y ∈ Record.readoutItems r, x = (rerootKey B N y.1, y.2)
  invs : ∀ κ < B, (Record.crossingInvs r').lookup (rerootKey B N κ) =
    ((Record.crossingInvs r).lookup κ).map fun inv => if B + κ ∈ N then !inv else inv

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit)

section Reroot

variable {Cat K} {B : ℕ} {N : List ℕ} {r r' : Record} (h : Record.RerootItems B N r r')
include h

theorem Record.RerootItems.face_getD (f : ℕ) :
    r'.faces.getD f ([], [], 0) =
      ((r.faces.getD f ([], [], 0)).1, (r.faces.getD f ([], [], 0)).2.1.map (List.map (relabel B N)),
        (r.faces.getD f ([], [], 0)).2.2) := by
  rw [h.faces, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases r.faces[f]? <;> rfl

theorem Record.RerootItems.same : Record.SameContents r r' where
  program := h.program
  exprs := h.exprs
  faces := by rw [h.faces, List.length_map]
  content f := by unfold Record.faceContent; rw [h.face_getD]
  forms := h.forms

theorem Record.RerootItems.itemLen (q : ℕ) : Record.itemLen Cat r' q = Record.itemLen Cat r q := by
  unfold Record.itemLen; rw [h.program]

theorem Record.RerootItems.readoutPairs : Record.readoutPairs Cat r' = Record.readoutPairs Cat r := by
  funext p d
  induction d generalizing p with
  | zero => funext off; rfl
  | succ d ih =>
    funext off
    simp only [Record.readoutPairs, h.program, h.itemLen, ih]

omit h in
theorem sideCode_relabel (B : ℕ) (N : List ℕ) (it : RItem) :
    (relabel B N it).sideCode = rerootCode B N it.key it.sideCode := by
  unfold relabel rerootCode
  obtain ⟨κ, s, p⟩ := it
  by_cases hk : B + κ ∈ N
  · rcases s with _ | _ | _ <;> simp [hk, RItem.sideCode, swapCode, nearSide, farSide, readSide]
  · simp [hk]

theorem Record.RerootItems.readingSlots (f : ℕ) :
    Record.readingSlots Cat r' f =
      (Record.readingSlots Cat r f).map fun s => (rerootKey B N s.1, rerootCode B N s.1 s.2.1, s.2.2) := by
  unfold Record.readingSlots Record.faceReading
  rw [h.face_getD]
  have e : ((r.faces.getD f ([], [], 0)).2.1.map (List.map (relabel B N))).reverse.flatten =
      ((r.faces.getD f ([], [], 0)).2.1.reverse.flatten).map (relabel B N) := by
    simp [List.map_flatten, List.map_reverse]
  simp only []
  rw [e, List.flatMap_map, List.map_flatMap]
  congr 1
  funext it
  rw [h.itemLen, List.map_map]
  have hn : (relabel B N it).node = it.node := by unfold relabel; split_ifs <;> rfl
  have hk : (relabel B N it).key = rerootKey B N it.key := by unfold relabel rerootKey; split_ifs <;> rfl
  rw [hn]
  apply List.map_congr_left
  intro k _
  simp [hk, sideCode_relabel]

theorem Record.RerootItems.slot_key {f j : ℕ} {s : ℕ × ℕ × ℕ} (hs : (Record.readingSlots Cat r f)[j]? = some s) :
    s.1 < B := by
  have hm := List.mem_of_getElem? hs
  unfold Record.readingSlots at hm
  obtain ⟨it, hit, hs'⟩ := List.mem_flatMap.mp hm
  obtain ⟨k, -, rfl⟩ := List.mem_map.mp hs'
  apply h.itemKeys
  unfold Record.allItems
  rw [List.getD_eq_getElem?_getD] at hit
  cases hf : r.faces[f]? with
  | none => rw [hf] at hit; simp [Record.faceReading] at hit
  | some F =>
    rw [hf] at hit
    simp only [Option.getD_some, Record.faceReading, List.mem_flatten, List.mem_reverse] at hit
    obtain ⟨its, hits, hin⟩ := hit
    exact List.mem_flatMap.mpr ⟨F, List.mem_of_getElem? hf, List.mem_flatten.mpr ⟨its, hits, hin⟩⟩

theorem Record.RerootItems.cross_of' {x : ℕ × ℕ} (hx : x ∈ Record.crossingItems r') :
    ∃ y ∈ Record.crossingItems r, y.1 < B ∧ x = (rerootKey B N y.1, y.2) := by
  obtain ⟨y, hy, rfl⟩ := (h.crossings x).mp hx
  exact ⟨y, hy, h.crossKeys y hy, rfl⟩

theorem Record.RerootItems.read_of' {x : ℕ × ℕ × ℕ} (hx : x ∈ Record.readoutItems r') :
    ∃ y ∈ Record.readoutItems r, y.1 < B ∧ x = (rerootKey B N y.1, y.2) := by
  obtain ⟨y, hy, rfl⟩ := (h.readouts x).mp hx
  exact ⟨y, hy, h.readKeys y hy, rfl⟩

theorem Record.RerootItems.cross_of {κ p : ℕ} (hx : (κ, p) ∈ Record.crossingItems r) :
    (rerootKey B N κ, p) ∈ Record.crossingItems r' :=
  (h.crossings _).mpr ⟨(κ, p), hx, rfl⟩

theorem Record.RerootItems.read_of {κ p d : ℕ} (hx : (κ, p, d) ∈ Record.readoutItems r) :
    (rerootKey B N κ, p, d) ∈ Record.readoutItems r' :=
  (h.readouts _).mpr ⟨(κ, p, d), hx, rfl⟩

/-- The key of a crossing of `r'` under `rerootKey`, with its node. -/
theorem Record.RerootItems.cross_iff {κ p : ℕ} (hκ : κ < B) :
    (rerootKey B N κ, p) ∈ Record.crossingItems r' ↔ (κ, p) ∈ Record.crossingItems r := by
  refine ⟨fun hx => ?_, h.cross_of⟩
  obtain ⟨y, hy, hyB, e⟩ := h.cross_of' hx
  simp only [Prod.mk.injEq] at e
  have := rerootKey_inj hκ hyB e.1
  subst this; rw [e.2]; exact hy

theorem Record.RerootItems.read_iff {κ p d : ℕ} (hκ : κ < B) :
    (rerootKey B N κ, p, d) ∈ Record.readoutItems r' ↔ (κ, p, d) ∈ Record.readoutItems r := by
  refine ⟨fun hx => ?_, h.read_of⟩
  obtain ⟨⟨y₁, y₂, y₃⟩, hy, hyB, e⟩ := h.read_of' hx
  simp only [Prod.mk.injEq] at e
  obtain ⟨e₁, rfl, rfl⟩ := e
  have := rerootKey_inj hκ hyB e₁
  subst this; exact hy

/-- **The side of an item reads the same string after re-rooting**: the passage of a crossing on the path is
inverted and its sides are exchanged. -/
theorem Record.RerootItems.sideDual {κ : ℕ} (hκ : κ < B) (c : ℕ) :
    Record.sideDual r' (rerootKey B N κ) (rerootCode B N κ c) = Record.sideDual r κ c := by
  unfold Record.sideDual
  rw [h.invs κ hκ]
  cases (Record.crossingInvs r).lookup κ with
  | none =>
    simp only [Option.map_none]
    generalize rerootCode B N κ c = c'
    rcases c with _ | _ | c <;> rcases c' with _ | _ | c' <;> rfl
  | some inv =>
    simp only [Option.map_some, rerootCode]
    by_cases hN : B + κ ∈ N
    · rcases c with _ | _ | c <;> simp [hN, swapCode]
    · rcases c with _ | _ | c <;> simp [hN]

/-- The key of a letter of a side of `r` lies below the bound. -/
theorem Record.RerootItems.side_key {κ : ℕ}
    (hx : (∃ p, (κ, p) ∈ Record.crossingItems r) ∨ ∃ p d, (κ, p, d) ∈ Record.readoutItems r) : κ < B := by
  rcases hx with ⟨p, hp⟩ | ⟨p, d, hp⟩
  · exact h.crossKeys _ hp
  · exact h.readKeys _ hp

/-- The key of a letter of a side of `r'` is a key of `r` under `rerootKey`. -/
theorem Record.RerootItems.side_key' {κ : ℕ}
    (hx : (∃ p, (κ, p) ∈ Record.crossingItems r') ∨ ∃ p d, (κ, p, d) ∈ Record.readoutItems r') :
    ∃ κ₀ < B, κ = rerootKey B N κ₀ := by
  rcases hx with ⟨p, hp⟩ | ⟨p, d, hp⟩
  · obtain ⟨y, -, hyB, e⟩ := h.cross_of' hp
    exact ⟨y.1, hyB, (Prod.mk.inj e).1⟩
  · obtain ⟨y, -, hyB, e⟩ := h.read_of' hp
    exact ⟨y.1, hyB, (Prod.mk.inj e).1⟩

theorem Record.RerootItems.content_letter (f : ℕ) (x : ℕ × ℕ) :
    Record.WLetter Cat K r' (.content f x) ↔ Record.WLetter Cat K r (.content f x) := by
  simp only [Record.WLetter, h.same.faces, contentTagged_of_same h.same, h.program]

theorem Record.RerootItems.content_join (f f' : ℕ) (x y : ℕ × ℕ) :
    Record.WJoin Cat K r' (.content f x) (.content f' y) ↔ Record.WJoin Cat K r (.content f x) (.content f' y) := by
  simp only [Record.WJoin, h.same.faces, contentTagged_of_same h.same, h.program]

theorem Record.RerootItems.content_end (f : ℕ) (x : ℕ × ℕ) :
    Record.WEnd Cat K r' (.content f x) ↔ Record.WEnd Cat K r (.content f x) := by
  simp only [Record.WEnd, h.same.faces, contentTagged_of_same h.same]

theorem Record.RerootItems.content_occ (q p f : ℕ) (x : ℕ × ℕ) :
    Record.WOcc Cat K r' q p (.content f x) ↔ Record.WOcc Cat K r q p (.content f x) := by
  simp only [Record.WOcc, h.same.faces, contentTagged_of_same h.same, h.program]

theorem Record.RerootItems.sideAux {κ k : ℕ} (hκ : κ < B) :
    Record.WSideAux Cat r' (rerootKey B N κ) k ↔ Record.WSideAux Cat r κ k := by
  simp only [Record.WSideAux, h.read_iff hκ, h.itemLen, h.readoutPairs, h.program]

theorem Record.RerootItems.sideStart {κ k : ℕ} (hκ : κ < B) :
    Record.WSideStart Cat r' (rerootKey B N κ) k ↔ Record.WSideStart Cat r κ k := by
  simp only [Record.WSideStart, h.read_iff hκ, h.itemLen, h.readoutPairs, h.program]

/-- **The letters of the sides**, before and after. -/
theorem Record.RerootItems.side_letter {κ c k : ℕ} (hκ : κ < B) :
    Record.WLetter Cat K r' (.side (rerootKey B N κ) (rerootCode B N κ c) k) ↔
      Record.WLetter Cat K r (.side κ c k) := by
  simp only [Record.WLetter, h.cross_iff hκ, h.read_iff hκ, h.itemLen, rerootCode_lt_two, rerootCode_eq_two]

theorem Record.RerootItems.side_end {κ c k : ℕ} (hκ : κ < B) :
    Record.WEnd Cat K r' (.side (rerootKey B N κ) (rerootCode B N κ c) k) ↔
      Record.WEnd Cat K r (.side κ c k) := by
  simp only [Record.WEnd, h.read_iff hκ, h.itemLen, rerootCode_eq_two, h.readoutPairs]

theorem Record.RerootItems.side_occ {q p κ c k : ℕ} (hκ : κ < B) :
    Record.WOcc Cat K r' q p (.side (rerootKey B N κ) (rerootCode B N κ c) k) ↔
      Record.WOcc Cat K r q p (.side κ c k) := by
  simp only [Record.WOcc, h.cross_iff hκ, h.read_iff hκ, h.itemLen, rerootCode_lt_two, rerootCode_eq_two,
    h.program, h.sideDual hκ]

/-- **A join of two sides**, after re-rooting: the same join, read the other way round on a crossing whose sides
are exchanged. -/
theorem Record.RerootItems.side_join_dir {κ c k κ' c' k' : ℕ} (hκ : κ < B)
    (hj : Record.WJoin Cat K r (.side κ c k) (.side κ' c' k')) :
    (B + κ ∈ N ∧ c < 2 → Record.WJoin Cat K r' (.side (rerootKey B N κ') (rerootCode B N κ' c') k')
      (.side (rerootKey B N κ) (rerootCode B N κ c) k)) ∧
    (¬ (B + κ ∈ N ∧ c < 2) → Record.WJoin Cat K r' (.side (rerootKey B N κ) (rerootCode B N κ c) k)
      (.side (rerootKey B N κ') (rerootCode B N κ' c') k')) := by
  simp only [Record.WJoin] at hj
  obtain ⟨rfl, hj⟩ := hj
  rcases hj with ⟨p, hp, rfl, rfl, hk, rfl⟩ | ⟨p, d, hp, rfl, rfl, hkk⟩
  · by_cases hN : B + κ ∈ N
    · have e₀ : rerootCode B N κ 0 = 1 := by simp [rerootCode, hN, swapCode]
      have e₁ : rerootCode B N κ 1 = 0 := by simp [rerootCode, hN, swapCode]
      rw [e₀, e₁]
      refine ⟨fun _ => ?_, fun hn => absurd ⟨hN, by omega⟩ hn⟩
      unfold Record.WJoin
      exact ⟨rfl, .inl ⟨p, h.cross_of hp, rfl, rfl, by rw [h.itemLen]; omega, by rw [h.itemLen]; omega⟩⟩
    · have e₀ : rerootCode B N κ 0 = 0 := by simp [rerootCode, hN]
      have e₁ : rerootCode B N κ 1 = 1 := by simp [rerootCode, hN]
      rw [e₀, e₁]
      refine ⟨fun hc => absurd hc.1 hN, fun _ => ?_⟩
      unfold Record.WJoin
      exact ⟨rfl, .inl ⟨p, h.cross_of hp, rfl, rfl, by rw [h.itemLen]; omega, by rw [h.itemLen]⟩⟩
  · have e₂ : rerootCode B N κ 2 = 2 := rerootCode_eq_two.mpr rfl
    rw [e₂]
    refine ⟨fun hc => absurd hc.2 (by omega), fun _ => ?_⟩
    unfold Record.WJoin
    exact ⟨rfl, .inr ⟨p, d, h.read_of hp, rfl, rfl, by rw [h.readoutPairs]; exact hkk⟩⟩

theorem Record.RerootItems.side_join {κ c k κ' c' k' : ℕ} (hκ : κ < B)
    (hj : Record.WJoin Cat K r (.side κ c k) (.side κ' c' k')) :
    Record.WLinked Cat K r' (.side (rerootKey B N κ) (rerootCode B N κ c) k)
      (.side (rerootKey B N κ') (rerootCode B N κ' c') k') := by
  by_cases hc : B + κ ∈ N ∧ c < 2
  · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ((h.side_join_dir hκ hj).1 hc))
  · exact Relation.EqvGen.rel _ _ ((h.side_join_dir hκ hj).2 hc)

/-- **A join of a content and a side**, after re-rooting. -/
theorem Record.RerootItems.content_side_join {f κ c k : ℕ} {x : ℕ × ℕ}
    (hab : Record.WJoin Cat K r (.content f x) (.side κ c k)) :
    κ < B ∧ Record.WJoin Cat K r' (.content f x) (.side (rerootKey B N κ) (rerootCode B N κ c) k) := by
  simp only [Record.WJoin] at hab
  obtain ⟨hf, j, b, hj, hs⟩ := hab
  refine ⟨h.slot_key hs, ?_⟩
  simp only [Record.WJoin]
  refine ⟨by rw [h.same.faces]; exact hf, j, b, by rw [contentTagged_of_same h.same, h.program]; exact hj, ?_⟩
  rw [h.readingSlots, List.getElem?_map, hs]; rfl

theorem Record.RerootItems.side_join' {κ c k κ' c' k' : ℕ} (hκ : κ < B) (hκ' : κ' < B)
    (hj : Record.WJoin Cat K r' (.side (rerootKey B N κ) c k) (.side (rerootKey B N κ') c' k')) :
    Record.WLinked Cat K r (.side κ (rerootCode B N κ c) k) (.side κ' (rerootCode B N κ' c') k') := by
  simp only [Record.WJoin] at hj
  obtain ⟨e, hj⟩ := hj
  have := rerootKey_inj hκ hκ' e
  subst this
  rcases hj with ⟨p, hp, rfl, rfl, hk, rfl⟩ | ⟨p, d, hp, rfl, rfl, hkk⟩
  · rw [h.cross_iff hκ] at hp
    rw [h.itemLen] at hk ⊢
    by_cases hN : B + κ ∈ N
    · have e₀ : rerootCode B N κ 0 = 1 := by simp [rerootCode, hN, swapCode]
      have e₁ : rerootCode B N κ 1 = 0 := by simp [rerootCode, hN, swapCode]
      rw [e₀, e₁]
      refine Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ?_)
      unfold Record.WJoin
      exact ⟨rfl, .inl ⟨p, hp, rfl, rfl, by omega, by omega⟩⟩
    · have e₀ : rerootCode B N κ 0 = 0 := by simp [rerootCode, hN]
      have e₁ : rerootCode B N κ 1 = 1 := by simp [rerootCode, hN]
      rw [e₀, e₁]
      refine Relation.EqvGen.rel _ _ ?_
      unfold Record.WJoin
      exact ⟨rfl, .inl ⟨p, hp, rfl, rfl, hk, rfl⟩⟩
  · rw [h.read_iff hκ] at hp
    have e₂ : rerootCode B N κ 2 = 2 := rerootCode_eq_two.mpr rfl
    rw [e₂]
    refine Relation.EqvGen.rel _ _ ?_
    unfold Record.WJoin
    exact ⟨rfl, .inr ⟨p, d, hp, rfl, rfl, by rw [← h.readoutPairs]; exact hkk⟩⟩

theorem Record.RerootItems.content_block (q f : ℕ) (X : OccBlock) :
    Record.WBlockAt Cat K r' q (.content f X) ↔ Record.WBlockAt Cat K r q (.content f X) := by
  simp only [Record.WBlockAt, h.same.faces, contentTagged_of_same h.same, h.program]

theorem Record.RerootItems.side_block {q κ c off : ℕ} {rev : Bool} (hκ : κ < B) :
    Record.WBlockAt Cat K r' q (.side (rerootKey B N κ) (rerootCode B N κ c) off rev) ↔
      Record.WBlockAt Cat K r q (.side κ c off rev) := by
  simp only [Record.WBlockAt, h.cross_iff hκ, h.read_iff hκ, rerootCode_lt_two, rerootCode_eq_two, h.program,
    h.sideDual hκ]

theorem Record.RerootItems.block_key {q κ c off : ℕ} {rev : Bool}
    (hX : Record.WBlockAt Cat K r q (.side κ c off rev)) : κ < B := by
  obtain ⟨⟨p', hp, -⟩ | ⟨p', d, hp, -⟩, -⟩ := hX
  · exact h.crossKeys _ hp
  · exact h.readKeys _ hp

theorem Record.RerootItems.block_key' {q κ c off : ℕ} {rev : Bool}
    (hX : Record.WBlockAt Cat K r' q (.side κ c off rev)) : ∃ κ₀ < B, κ = rerootKey B N κ₀ := by
  obtain ⟨⟨p', hp, -⟩ | ⟨p', d, hp, -⟩, -⟩ := hX
  · exact h.side_key' (.inl ⟨p', hp⟩)
  · exact h.side_key' (.inr ⟨p', d, hp⟩)

theorem Record.RerootItems.block {q : ℕ} {X : WBlock} (hX : Record.WBlockAt Cat K r q X) :
    Record.WBlockAt Cat K r' q (rerootB B N X) := by
  cases X with
  | content f A => exact (h.content_block q f A).mpr hX
  | side κ c off rev =>
    have hκ := h.block_key hX
    rw [rerootB_side hκ, h.side_block hκ]; exact hX

theorem Record.RerootItems.block' {q : ℕ} {X : WBlock} (hX : Record.WBlockAt Cat K r' q X) :
    Record.WBlockAt Cat K r q (rerootB B N X) := by
  cases X with
  | content f A => exact (h.content_block q f A).mp hX
  | side κ c off rev =>
    obtain ⟨κ₀, hκ₀, rfl⟩ := h.block_key' hX
    rw [rerootB_side' hκ₀, ← h.side_block hκ₀, rerootCode_rerootCode]; exact hX

/-- **A step of a chain, after re-rooting**: a step of `r` is a step of `r'` between the renamed occurrences, read
the other way round across a crossing whose sides are exchanged. -/
theorem Record.RerootItems.step (q : ℕ) (X X' : WBlock) (hX : Record.WBlockAt Cat K r q X)
    (hX' : Record.WBlockAt Cat K r q X') (hs : Record.WStep Cat K r q X X') :
    Record.WChainLinked Cat K r' q (rerootB B N X) (rerootB B N X') := by
  have hb := h.block hX
  have hb' := h.block hX'
  cases X with
  | content f A =>
    cases X' with
    | content f' A' =>
      refine Relation.EqvGen.rel _ _ ⟨hb, hb', ?_⟩
      simp only [rerootB, Record.WStep] at hs ⊢
      rw [contentTagged_of_same h.same, h.program]; exact hs
    | side κ c off rev =>
      have hκ := h.block_key hX'
      rw [rerootB_side hκ] at hb' ⊢
      refine Relation.EqvGen.rel _ _ ⟨hb, hb', ?_⟩
      show Record.WStep Cat K r' q (.content f A) _
      simp only [Record.WStep, Record.wLetter] at hs ⊢
      intro p hp
      rw [h.itemLen] at hp ⊢
      rw [h.program]
      exact (h.content_side_join (hs p hp)).2
  | side κ c off rev =>
    cases X' with
    | content f' A' => simp only [Record.WStep] at hs
    | side κ' c' off' rev' =>
      have hκ := h.block_key hX
      have hκ' := h.block_key hX'
      rw [rerootB_side hκ] at hb
      rw [rerootB_side hκ'] at hb'
      rw [rerootB_side hκ, rerootB_side hκ']
      simp only [Record.WStep, Record.wLetter] at hs
      by_cases hc : B + κ ∈ N ∧ c < 2
      · refine Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨hb', hb, ?_⟩)
        simp only [Record.WStep, Record.wLetter]
        intro p hp
        rw [h.itemLen] at hp ⊢
        exact (h.side_join_dir hκ (hs p hp)).1 hc
      · refine Relation.EqvGen.rel _ _ ⟨hb, hb', ?_⟩
        simp only [Record.WStep, Record.wLetter]
        intro p hp
        rw [h.itemLen] at hp ⊢
        exact (h.side_join_dir hκ (hs p hp)).2 hc

/-- **Re-rooting renames the letters of the items.** -/
theorem runIso_reroot :
    Record.RunIso Cat K r r' (rerootW B N) (fun _ => rerootB B N) (fun _ => rerootB B N) (fun _ => True) where
  same := h.same
  inv := rerootW_inv B N
  content _ _ := rfl
  letter x hx := by
    cases x with
    | content f y => exact (h.content_letter f y).mp hx
    | side κ c k =>
      have hk : (∃ p, (κ, p) ∈ Record.crossingItems r') ∨ ∃ p d, (κ, p, d) ∈ Record.readoutItems r' := by
        rcases hx with ⟨p, hp, -⟩ | ⟨p, d, hp, -⟩
        · exact .inl ⟨p, hp⟩
        · exact .inr ⟨p, d, hp⟩
      obtain ⟨κ₀, hκ₀, rfl⟩ := h.side_key' hk
      rw [rerootW_side' hκ₀]
      rw [← h.side_letter hκ₀, rerootCode_rerootCode]
      exact hx
  join a b hab := by
    cases a with
    | content f x =>
      cases b with
      | content f' y => exact Relation.EqvGen.rel _ _ ((h.content_join f f' x y).mpr hab)
      | side κ c k =>
        obtain ⟨hκ, hj⟩ := h.content_side_join hab
        rw [rerootW_side hκ]
        exact Relation.EqvGen.rel _ _ hj
    | side κ c k =>
      cases b with
      | content f' y => simp [Record.WJoin] at hab
      | side κ' c' k' =>
        have hκ : κ < B := by
          simp only [Record.WJoin] at hab
          obtain ⟨-, ⟨p, hp, -⟩ | ⟨p, d, hp, -⟩⟩ := hab
          · exact h.crossKeys _ hp
          · exact h.readKeys _ hp
        have hκ' : κ' < B := by
          simp only [Record.WJoin] at hab
          obtain ⟨rfl, -⟩ := hab
          exact hκ
        rw [rerootW_side hκ, rerootW_side hκ']
        exact h.side_join hκ hab
  join' a b hab := by
    cases a with
    | content f x =>
      cases b with
      | content f' y => exact Relation.EqvGen.rel _ _ ((h.content_join f f' x y).mp hab)
      | side κ c k =>
        simp only [Record.WJoin] at hab
        obtain ⟨hf, j, b, hj, hs⟩ := hab
        rw [h.readingSlots, List.getElem?_map] at hs
        cases hs₀ : (Record.readingSlots Cat r f)[j]? with
        | none => rw [hs₀] at hs; cases hs
        | some s =>
          rw [hs₀] at hs
          have hκ := h.slot_key hs₀
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hs
          obtain ⟨rfl, rfl, rfl⟩ := hs
          refine Relation.EqvGen.rel _ _ ?_
          rw [rerootW_side' hκ, rerootCode_rerootCode]
          simp only [rerootW, Record.WJoin]
          exact ⟨by rw [← h.same.faces]; exact hf, j, b,
            by rw [← contentTagged_of_same h.same, ← h.program]; exact hj, hs₀⟩
    | side κ c k =>
      cases b with
      | content f' y => simp [Record.WJoin] at hab
      | side κ' c' k' =>
        have hk : ∃ κ₀ < B, κ = rerootKey B N κ₀ := by
          apply h.side_key'
          simp only [Record.WJoin] at hab
          obtain ⟨-, ⟨p, hp, -⟩ | ⟨p, d, hp, -⟩⟩ := hab
          · exact .inl ⟨p, hp⟩
          · exact .inr ⟨p, d, hp⟩
        obtain ⟨κ₀, hκ₀, rfl⟩ := hk
        have he : κ' = rerootKey B N κ₀ := by
          simp only [Record.WJoin] at hab
          exact hab.1.symm
        subst he
        rw [rerootW_side' hκ₀, rerootW_side' hκ₀]
        exact h.side_join' hκ₀ hκ₀ hab
  wend x hx := by
    cases x with
    | content f y => exact (h.content_end f y).mpr hx
    | side κ c k =>
      have hκ : κ < B := by
        obtain ⟨p, d, hp, -⟩ := hx
        exact h.readKeys _ hp
      rw [rerootW_side hκ, h.side_end hκ]; exact hx
  wend' x hx := by
    cases x with
    | content f y => exact (h.content_end f y).mp hx
    | side κ c k =>
      have hk : ∃ κ₀ < B, κ = rerootKey B N κ₀ := by
        obtain ⟨p, d, hp, -⟩ := hx
        exact h.side_key' (.inr ⟨p, d, hp⟩)
      obtain ⟨κ₀, hκ₀, rfl⟩ := hk
      rw [rerootW_side' hκ₀, ← h.side_end hκ₀, rerootCode_rerootCode]; exact hx
  occ q _ p x hx := by
    cases x with
    | content f y => exact (h.content_occ q p f y).mpr hx
    | side κ c k =>
      have hκ : κ < B := by
        obtain ⟨-, -, p', hp', -⟩ := hx
        rcases hp' with hp' | ⟨d, hp'⟩
        · exact h.crossKeys _ hp'
        · exact h.readKeys _ hp'
      rw [rerootW_side hκ, h.side_occ hκ]; exact hx
  occ' q _ p x hx := by
    cases x with
    | content f y => exact (h.content_occ q p f y).mp hx
    | side κ c k =>
      have hk : ∃ κ₀ < B, κ = rerootKey B N κ₀ := by
        obtain ⟨-, -, p', hp', -⟩ := hx
        rcases hp' with hp' | ⟨d, hp'⟩
        · exact h.side_key' (.inl ⟨p', hp'⟩)
        · exact h.side_key' (.inr ⟨p', d, hp'⟩)
      obtain ⟨κ₀, hκ₀, rfl⟩ := hk
      rw [rerootW_side' hκ₀, ← h.side_occ hκ₀, rerootCode_rerootCode]; exact hx
  shared q := by
    have hnodes : r'.allItems.map RItem.node = r.allItems.map RItem.node := by
      unfold Record.allItems
      rw [h.faces]
      simp only [List.flatMap_map, List.map_flatMap, List.map_flatten, List.map_map]
      congr 1; funext F; congr 1
      apply List.map_congr_left; intro its _
      rw [Function.comp_apply, List.map_map]
      apply List.map_congr_left; intro it _
      simp only [Function.comp]; unfold relabel; split_ifs <;> rfl
    refine sharedLeaf_congr h.program h.exprs (fun p => ?_) q
    rw [mem_itemNodes, mem_itemNodes, hnodes]
    refine or_congr Iff.rfl (or_congr ?_ ?_)
    · constructor
      · rintro ⟨κ, hκ⟩
        obtain ⟨y, hy, -, e⟩ := h.cross_of' hκ
        obtain ⟨-, rfl⟩ := Prod.mk.inj e
        exact ⟨y.1, hy⟩
      · rintro ⟨κ, hκ⟩; exact ⟨_, h.cross_of hκ⟩
    · constructor
      · rintro ⟨κ, d, hκ⟩
        obtain ⟨⟨y₁, y₂, y₃⟩, hy, -, e⟩ := h.read_of' hκ
        simp only [Prod.mk.injEq] at e
        obtain ⟨-, rfl, rfl⟩ := e
        exact ⟨y₁, _, hy⟩
      · rintro ⟨κ, d, hκ⟩; exact ⟨_, _, h.read_of hκ⟩
  sideAux κ k ha := by
    obtain ⟨p, d, hp, -⟩ := id ha
    obtain ⟨κ₀, hκ₀, rfl⟩ := h.side_key' (.inr ⟨p, d, hp⟩)
    refine ⟨κ₀, k, ?_, ?_⟩
    · rw [rerootW_side' hκ₀, rerootCode_eq_two.mpr rfl]
    · rw [← h.sideAux hκ₀]; exact ha
  sideStart κ k ha := by
    have hκ : κ < B := by obtain ⟨p, d, hp, -⟩ := ha; exact h.readKeys _ hp
    exact ⟨rerootKey B N κ, k, by rw [rerootW_side hκ, rerootCode_eq_two.mpr rfl], (h.sideStart hκ).mpr ha⟩
  sideStart' κ k ha := by
    obtain ⟨p, d, hp, -⟩ := id ha
    obtain ⟨κ₀, hκ₀, rfl⟩ := h.side_key' (.inr ⟨p, d, hp⟩)
    refine ⟨κ₀, k, ?_, (h.sideStart hκ₀).mp ha⟩
    rw [rerootW_side' hκ₀, rerootCode_eq_two.mpr rfl]
  block' _ _ _ hX := h.block' hX
  step q _ := h.step q
  backFwd _ _ X _ := by rw [rerootB_inv]; exact Relation.EqvGen.refl _
  newLeaf _ h' := absurd trivial h'
  newRibbons _ _ h' := absurd trivial h'
  newChains _ _ h' := absurd trivial h'

end Reroot

/-- **Re-rooting keeps the runs of the diagram.** -/
theorem plusRunInvW_reroot {B : ℕ} {N : List ℕ} {r r' : Record} (h : Record.RerootItems B N r r')
    (hr : PlusRunInvW Cat K r) : PlusRunInvW Cat K r' :=
  plusRunInvW_of_runIso (runIso_reroot h) hr

/-- **Re-rooting keeps the invariant of the expansion.** -/
theorem plusInv_reroot {B : ℕ} {N : List ℕ} {r r' : Record} (h : Record.RerootItems B N r r')
    (hr : PlusInv Cat K r) : PlusInv Cat K r' :=
  plusInv_of_runIso (runIso_reroot h) hr

end SymPlGH.Paper.Section14Record
