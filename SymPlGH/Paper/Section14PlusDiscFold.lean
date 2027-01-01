module

public import SymPlGH.Evaluation.Summation.FoldDenote
public import SymPlGH.Paper.Section14PlusDiscList

/-!
# The definitions of the fold of Lemma 14.36 along the list of discs

The list of the fold (Lemma 12.9) in the proof of Lemma 14.36 has, after the members on `Inv` (the fibres of the names,
of the bijections and of the local labels, and the sets `S` of the strings), one block for every entry `(Δ, ω)` of the
list of discs from the innermost outwards: the set `R_{Δ,ω}`, a union of intersections of earlier members by the rule
of `Δ`, followed by the direction classes of `Δ` at `ω`, the fibres of the direction on `R_{Δ,ω}`.

* `foldRel_union`: **a member that is a union of intersections** of the base sets and of earlier members;
* `rule1_support_classes`: **Rule 1 on the direction classes** (Lemma 14.50): when the operator of `Δ` is `Λ_𝐥` of the
  operators of the discs `Δⱼ` inside it, vanishing where one of them does, and two tuples of `R_{Δⱼ,ωⱼ}` of one
  direction have one operator (the direction classes of Lemma 14.55), `R_{Δ,ω}` is the union, over the local labels
  `𝐥` and the directions `k` attained with a nonzero `Λ_𝐥`, of the intersections of `{local labels = 𝐥}` with the
  direction classes of the `Δⱼ` of direction `kⱼ`;
* `plusDiscBlocks`, `plusDiscIdx`, `plusDirIdx`: **the part of the discs of the list**, placed at an index `base`,
  the block of the entry `t` at `plusDiscIdx t` (its `R`) and `plusDirIdx t k` (its direction class `k`);
* `plusDiscBlocks_denotesAt`: the part denotes a family at its index (`DenotesAt`) when the set `R` of every entry is
  the union of the pieces of its rule and every direction class the fibre of the direction on `R`;
* `plusDiscBlocks_union_idx`, `plusDiscBlocks_fibre_ref`: its unions are the sets `R`, its fibres are those of the
  direction labels on the sets `R` of their entries;
* `plusDiscBlocks_closed`, `plusDiscBlocks_cong`: its unions are preserved and its fibres are taken of label
  congruences, when the sets `R` are preserved and the direction labels are congruences on them;
* `unionPieces`, `unionPieces_iff`, `rule1Pieces`, `rule1Pieces_union`: **the pieces of a union over finitely many
  options**, and the pieces of Rule 1 with the identity `hunion` of the set `R` of a disc of Rule 1;
* `rule2Pieces`, `rule2Pieces_union`, `rule3Bend_union`, `rule3Scalar_union`, `rule3BendFrontPieces`,
  `rule3BendFront_union`: the pieces of Rules 2 and 3 with the identities `hunion` of their discs;
* `Rule1GoodV`, `rule1PiecesV`, `rule1PiecesV_union`: Rule 1 on the values (the rows `mrow` of the discs, with the
  directions `lineDir` of Lemma 14.56), the stations of the discs inside `Δ` depending on the local labels.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Evaluation.Summation

/-! ## A member that is a union of intersections -/

section Union

variable {n d r : ℕ} (dom : (Fin n → Fin d) → Prop) (base : ℕ → (Fin n → Fin d) → Prop)
  (lab : ℕ → (Fin n → Fin d) → Fin r)

/-- **A member of a fold that is a union of intersections** of the base sets and of earlier members: the union over
its pieces of the intersections of the domain, the base sets and the earlier members of the piece. -/
theorem foldRel_union (defs : FoldDefs r) {k : ℕ} (hk : k < defs.length) (hnone : defs[k].2 = none)
    (hlt : ∀ pc ∈ defs[k].1, ∀ j ∈ pc.2, j < k) :
    FoldRel dom base lab defs k = fun z => ∃ pc ∈ defs[k].1, dom z ∧ (∀ b ∈ pc.1, base b z) ∧
      ∀ j ∈ pc.2, FoldRel dom base lab defs j z := by
  rw [foldRel_eq dom base lab defs hk]
  generalize defs[k] = df at hnone hlt ⊢
  obtain ⟨pcs, oref⟩ := df
  simp only at hnone
  subst hnone
  rw [foldDefRel_none]
  funext z
  simp only [DefRel, FramePieceRel]
  apply propext
  refine exists_congr fun pc => and_congr_right fun hpc => and_congr_right fun _ => and_congr_right fun _ =>
    forall₂_congr fun j hj => ?_
  rw [getD_foldRels_take dom base lab defs (Nat.le_of_lt hk) (hlt pc hpc j hj)]

end Union

/-! ## Rule 1 on the direction classes -/

section Rule1Classes

variable {Z Lab J N : Type} [Zero N] {Mj : J → Type} [∀ j, Zero (Mj j)] {rd : J → ℕ}

/-- **The directions at which Rule 1 does not vanish**: the local labels `l` and the directions `k` of the discs
inside `Δ` attained at a tuple of `Inv` of local labels `l`, in the direction classes `k`, at which `Λ_l` of the
operators does not vanish. -/
def Rule1Good (Inv : Z → Prop) (F : Lab → (∀ j, Mj j) → N) (loc : Z → Lab) (P : ∀ j, Z → Mj j)
    (dl : ∀ j, Z → Fin (rd j)) (l : Lab) (k : ∀ j, Fin (rd j)) : Prop :=
  ∃ z', Inv z' ∧ loc z' = l ∧ (∀ j, (Inv z' ∧ P j z' ≠ 0) ∧ dl j z' = k j) ∧ F l (fun j => P j z') ≠ 0

/-- **Rule 1 on the direction classes** (Lemma 14.50, in the proof of Lemma 14.36): let the operator of `Δ` at a tuple
`z` of `Inv` be `F_{loc z}` of the operators `P j z` of the discs `Δⱼ` inside it, zero where one of them is zero, and let
two tuples of `R_{Δⱼ,ωⱼ}` with one direction `dl j` have one operator (`directionLabel_eq_iff`). Then `R_{Δ,ω}` is the
union, over the local labels `l` and the directions `k` of `Rule1Good`, of the intersections of `{loc = l}` with the
direction classes `(Inv ∧ P j ≠ 0) ∧ dl j = k j` of the `Δⱼ`. -/
theorem rule1_support_classes (Inv : Z → Prop) (F : Lab → (∀ j, Mj j) → N) (loc : Z → Lab) (P : ∀ j, Z → Mj j)
    (dl : ∀ j, Z → Fin (rd j)) (hF0 : ∀ l (x : ∀ j, Mj j) j, x j = 0 → F l x = 0)
    (hconst : ∀ j z z', Inv z → Inv z' → P j z ≠ 0 → P j z' ≠ 0 → dl j z = dl j z' → P j z = P j z') (z : Z) :
    (Inv z ∧ F (loc z) (fun j => P j z) ≠ 0) ↔
      ∃ (l : Lab) (k : ∀ j, Fin (rd j)), Rule1Good Inv F loc P dl l k ∧ Inv z ∧ loc z = l ∧
        ∀ j, (Inv z ∧ P j z ≠ 0) ∧ dl j z = k j := by
  constructor
  · rintro ⟨hz, h⟩
    have nz : ∀ j, P j z ≠ 0 := fun j h0 => h (hF0 _ _ j h0)
    exact ⟨loc z, fun j => dl j z, ⟨z, hz, rfl, fun j => ⟨⟨hz, nz j⟩, rfl⟩, h⟩, hz, rfl,
      fun j => ⟨⟨hz, nz j⟩, rfl⟩⟩
  · rintro ⟨l, k, ⟨z', hz', hl', hk', hF⟩, hz, hl, hk⟩
    refine ⟨hz, ?_⟩
    have e : (fun j => P j z) = fun j => P j z' := funext fun j =>
      hconst j z z' hz hz' (hk j).1.2 (hk' j).1.2 ((hk j).2.trans (hk' j).2.symm)
    rw [e, hl]
    exact hF

end Rule1Classes

/-! ## The definitions of the fold along the list of discs -/

section Defs

variable {r : ℕ} (base N : ℕ) (pieces : ℕ → List FramePiece) (dirLab : ℕ → ℕ)

/-- **The index of the set `R` of the entry `t`** of the list of discs, in the part of the discs placed at `base`:
blocks of `r + 1` members, the set `R` of the entry first. -/
def plusDiscIdx (t : ℕ) : ℕ := base + t * (r + 1)

/-- **The index of the direction class `k` of the entry `t`**: right after the set `R` of the entry. -/
def plusDirIdx (t : ℕ) (k : Fin r) : ℕ := plusDiscIdx (r := r) base t + 1 + k

/-- **The member `j` of the block of the entry `t`**: its set `R`, the union of the pieces of the rule of its disc,
and then the direction classes `k`, the fibres of the direction label `dirLab t` on `R`. -/
def plusBlockDef (t : ℕ) (j : Fin (r + 1)) : FoldDef r :=
  Fin.cases (pieces t, none) (fun k => ([], some (plusDiscIdx (r := r) base t, dirLab t, k))) j

/-- **The part of the discs of the list of the fold**, placed at `base`: the blocks of the `N` entries of the list of
discs, from the innermost outwards. -/
def plusDiscBlocks : FoldDefs r :=
  List.ofFn fun i : Fin (N * (r + 1)) =>
    plusBlockDef base pieces dirLab (i / (r + 1)) ⟨i % (r + 1), Nat.mod_lt _ (Nat.succ_pos r)⟩

theorem length_plusDiscBlocks : (plusDiscBlocks (r := r) base N pieces dirLab).length = N * (r + 1) := by
  simp [plusDiscBlocks]

/-- The member of the part at a position, read as the member of its block. -/
theorem getElem_plusDiscBlocks (i : ℕ) (h : i < (plusDiscBlocks (r := r) base N pieces dirLab).length) :
    (plusDiscBlocks (r := r) base N pieces dirLab)[i] =
      plusBlockDef base pieces dirLab (i / (r + 1)) ⟨i % (r + 1), Nat.mod_lt _ (Nat.succ_pos r)⟩ := by
  simp [plusDiscBlocks]

/-- A position of the part is the position `j` of the block `i / (r + 1)`. -/
theorem plusDiscIdx_div_mod (i : ℕ) : base + i = plusDiscIdx (r := r) base (i / (r + 1)) + i % (r + 1) := by
  unfold plusDiscIdx
  have := Nat.div_add_mod i (r + 1)
  rw [Nat.mul_comm] at this
  omega

/-- The member `m` of a block: the set `R` at `m = 0`, the direction class `k` at `m = k + 1`. -/
theorem plusBlockDef_cases (t m : ℕ) (hm : m < r + 1) :
    (m = 0 ∧ plusBlockDef base pieces dirLab t ⟨m, hm⟩ = (pieces t, none)) ∨
      ∃ k : Fin r, m = k + 1 ∧
        plusBlockDef base pieces dirLab t ⟨m, hm⟩ = ([], some (plusDiscIdx (r := r) base t, dirLab t, k)) := by
  cases m with
  | zero => exact Or.inl ⟨rfl, rfl⟩
  | succ m => exact Or.inr ⟨⟨m, by omega⟩, rfl, rfl⟩

theorem div_lt_plusDiscBlocks {i : ℕ} (h : i < (plusDiscBlocks (r := r) base N pieces dirLab).length) :
    i / (r + 1) < N := by
  rw [length_plusDiscBlocks] at h
  exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h)

variable {n d : ℕ} {dom : (Fin n → Fin d) → Prop} {lab : ℕ → (Fin n → Fin d) → Fin r}
  {rel : ℕ → (Fin n → Fin d) → Prop}

/-- **The part of the discs denotes a family at its index** (the field `denDisc`): when the pieces of the rule of
every entry name no base relation and only members before its set `R`, the set `R` of every entry is the union of its
pieces on the domain, and every direction class `k` is the fibre of the direction label on the set `R`. -/
theorem plusDiscBlocks_denotesAt
    (hrefs : ∀ t < N, ∀ pc ∈ pieces t, pc.1 = [] ∧ ∀ j ∈ pc.2, j < plusDiscIdx (r := r) base t)
    (hunion : ∀ t < N, ∀ z, rel (plusDiscIdx (r := r) base t) z ↔ dom z ∧ ∃ pc ∈ pieces t, ∀ j ∈ pc.2, rel j z)
    (hfib : ∀ t < N, ∀ (k : Fin r) z, rel (plusDirIdx base t k) z ↔
      rel (plusDiscIdx (r := r) base t) z ∧ lab (dirLab t) z = k) :
    DenotesAt dom lab base (plusDiscBlocks base N pieces dirLab) rel := by
  refine ⟨fun i h pc hpc => ?_, fun i h ref href => ?_, fun i h hn z => ?_, fun i h ref href z => ?_⟩ <;>
  · have ht := div_lt_plusDiscBlocks base N pieces dirLab h
    have hi := plusDiscIdx_div_mod (r := r) base i
    first
    | rw [getElem_plusDiscBlocks] at hpc
    | rw [getElem_plusDiscBlocks] at href
    | rw [getElem_plusDiscBlocks] at hn ⊢
    rcases plusBlockDef_cases base pieces dirLab (i / (r + 1)) (i % (r + 1)) (Nat.mod_lt _ (Nat.succ_pos r)) with
      ⟨h0, e⟩ | ⟨k, hk, e⟩
    · first
      | (rw [e] at hpc
         obtain ⟨h1, h2⟩ := hrefs _ ht pc hpc
         exact ⟨h1, fun j' hj' => by have := h2 j' hj'; omega⟩)
      | (rw [e] at href; simp at href)
      | (rw [e, hi, h0, Nat.add_zero]; exact hunion _ ht z)
    · first
      | (rw [e] at hpc; simp at hpc)
      | (rw [e] at href
         simp only [Option.mem_def, Option.some.injEq] at href
         subst href
         omega)
      | (rw [e] at hn; simp at hn)
      | (rw [e] at href
         simp only [Option.mem_def, Option.some.injEq] at href
         subst href
         have e' : base + i = plusDirIdx base (i / (r + 1)) k := by simp only [plusDirIdx]; omega
         rw [e']
         exact hfib _ ht k z)

/-- **The unions of the part of the discs are its sets `R`**: a member of the part with no fibre is the set `R` of
its entry (the field `closedDisc` is the preservation of the sets `R`). -/
theorem plusDiscBlocks_union_idx (i : ℕ) (h : i < (plusDiscBlocks (r := r) base N pieces dirLab).length)
    (hn : (plusDiscBlocks (r := r) base N pieces dirLab)[i].2 = none) :
    base + i = plusDiscIdx (r := r) base (i / (r + 1)) ∧ i / (r + 1) < N := by
  refine ⟨?_, div_lt_plusDiscBlocks base N pieces dirLab h⟩
  rw [getElem_plusDiscBlocks] at hn
  rcases plusBlockDef_cases base pieces dirLab (i / (r + 1)) (i % (r + 1)) (Nat.mod_lt _ (Nat.succ_pos r)) with
    ⟨h0, -⟩ | ⟨k, -, e⟩
  · rw [plusDiscIdx_div_mod (r := r) base i, h0, Nat.add_zero]
  · rw [e] at hn
    simp at hn

/-- **The fibres of the part of the discs are the direction labels on the sets `R`** (the field `congDisc` is the
congruence of the direction label of an entry on its own set `R`). -/
theorem plusDiscBlocks_fibre_ref (i : ℕ) (h : i < (plusDiscBlocks (r := r) base N pieces dirLab).length)
    (ref : FibreRef r) (href : ref ∈ (plusDiscBlocks (r := r) base N pieces dirLab)[i].2) :
    ∃ t < N, ref.1 = plusDiscIdx (r := r) base t ∧ ref.2.1 = dirLab t := by
  rw [getElem_plusDiscBlocks] at href
  rcases plusBlockDef_cases base pieces dirLab (i / (r + 1)) (i % (r + 1)) (Nat.mod_lt _ (Nat.succ_pos r)) with
    ⟨-, e⟩ | ⟨k, -, e⟩
  · rw [e] at href
    simp at href
  · rw [e] at href
    simp only [Option.mem_def, Option.some.injEq] at href
    subst href
    exact ⟨_, div_lt_plusDiscBlocks base N pieces dirLab h, rfl, rfl⟩

/-- **The unions of the part of the discs are preserved** (the field `closedDisc`) when the sets `R` of its entries
are (`discSupport_preserved`, Lemma 14.55). -/
theorem plusDiscBlocks_closed {d' : ℕ} {op : Fin d' → Fin d' → Fin d' → Fin d'} {rel' : ℕ → (Fin n → Fin d') → Prop}
    (hsupp : ∀ t < N, SymPlGH.PreservesRelation op (rel' (plusDiscIdx (r := r) base t))) :
    ∀ i (h : i < (plusDiscBlocks (r := r) base N pieces dirLab).length),
      (plusDiscBlocks (r := r) base N pieces dirLab)[i].2 = none → SymPlGH.PreservesRelation op (rel' (base + i)) := by
  intro i h hn
  obtain ⟨e, ht⟩ := plusDiscBlocks_union_idx base N pieces dirLab i h hn
  rw [e]
  exact hsupp _ ht

/-- **The fibres of the part of the discs are taken of label congruences** (the field `congDisc`) when the direction
label of every entry is a label congruence of its own set `R` (`directionLabel_congruence`, Lemma 12.7 (b)). -/
theorem plusDiscBlocks_cong {d' : ℕ} {op : Fin d' → Fin d' → Fin d' → Fin d'} {rel' : ℕ → (Fin n → Fin d') → Prop}
    {lab' : ℕ → (Fin n → Fin d') → Fin r}
    (hcong : ∀ t < N, SymPlGH.Core.LabelCongruence op (rel' (plusDiscIdx (r := r) base t)) (lab' (dirLab t))) :
    ∀ i (h : i < (plusDiscBlocks (r := r) base N pieces dirLab).length),
      ∀ ref ∈ (plusDiscBlocks (r := r) base N pieces dirLab)[i].2,
        SymPlGH.Core.LabelCongruence op (rel' ref.1) (lab' ref.2.1) := by
  intro i h ref href
  obtain ⟨t, ht, e1, e2⟩ := plusDiscBlocks_fibre_ref base N pieces dirLab i h ref href
  rw [e1, e2]
  exact hcong t ht

end Defs

/-! ## The pieces of the three rules -/

section Pieces

variable {n d : ℕ} {dom : (Fin n → Fin d) → Prop} {rel : ℕ → (Fin n → Fin d) → Prop}

/-- **A union over a finite set of options**: the pieces of the options that are good, each the intersection of the
members it names. -/
def unionPieces {α : Type} [Fintype α] (good : α → Prop) [DecidablePred good] (names : α → List ℕ) :
    List FramePiece :=
  ((Finset.univ : Finset α).toList.filter fun a => decide (good a)).map fun a => ([], names a)

theorem mem_unionPieces {α : Type} [Fintype α] {good : α → Prop} [DecidablePred good] {names : α → List ℕ}
    {pc : FramePiece} : pc ∈ unionPieces good names ↔ ∃ a, good a ∧ pc = ([], names a) := by
  unfold unionPieces
  simp only [List.mem_map, List.mem_filter, Finset.mem_toList, Finset.mem_univ, true_and, decide_eq_true_eq]
  exact ⟨fun ⟨a, ha, e⟩ => ⟨a, ha, e.symm⟩, fun ⟨a, ha, e⟩ => ⟨a, ha, e.symm⟩⟩

/-- **The union of the pieces of the good options** holds exactly when some good option has all its members. -/
theorem unionPieces_iff {α : Type} [Fintype α] (good : α → Prop) [DecidablePred good] (names : α → List ℕ)
    (z : Fin n → Fin d) :
    (∃ pc ∈ unionPieces good names, ∀ j ∈ pc.2, rel j z) ↔ ∃ a, good a ∧ ∀ j ∈ names a, rel j z := by
  constructor
  · rintro ⟨pc, hpc, h⟩
    obtain ⟨a, ha, rfl⟩ := mem_unionPieces.mp hpc
    exact ⟨a, ha, h⟩
  · rintro ⟨a, ha, h⟩
    exact ⟨_, mem_unionPieces.mpr ⟨a, ha, rfl⟩, h⟩

/-- The pieces of a union name no base relation. -/
theorem unionPieces_refs {α : Type} [Fintype α] {good : α → Prop} [DecidablePred good] {names : α → List ℕ}
    {bound : ℕ} (h : ∀ a, good a → ∀ j ∈ names a, j < bound) :
    ∀ pc ∈ unionPieces good names, pc.1 = [] ∧ ∀ j ∈ pc.2, j < bound := by
  intro pc hpc
  obtain ⟨a, ha, rfl⟩ := mem_unionPieces.mp hpc
  exact ⟨rfl, h a ha⟩

attribute [local instance] Classical.propDecidable

/-- **The pieces of Rule 1** (Lemma 14.50): for the local labels `l` and the directions `k` of the discs `Δⱼ` inside
`Δ` with `Rule1Good`, the member `{local labels = l}` and the direction classes of the `Δⱼ` of direction `kⱼ`. -/
def rule1Pieces {Lab J N : Type} [Fintype Lab] [Fintype J] [DecidableEq J] [Zero N] {Mj : J → Type}
    [∀ j, Zero (Mj j)] {r : ℕ} (F : Lab → (∀ j, Mj j) → N) (loc : (Fin n → Fin d) → Lab)
    (P : ∀ j, (Fin n → Fin d) → Mj j) (dl : J → (Fin n → Fin d) → Fin r) (locIdx : Lab → ℕ)
    (dirIdx : J → Fin r → ℕ) : List FramePiece :=
  unionPieces (fun a : Lab × (J → Fin r) => Rule1Good (rd := fun _ => r) dom F loc P dl a.1 a.2)
    fun a => locIdx a.1 :: (Finset.univ : Finset J).toList.map fun j => dirIdx j (a.2 j)

/-- **The set `R` of a disc of Rule 1 is the union of its pieces** (Lemma 14.50, in the proof of Lemma 14.36): when
the member `locIdx l` is `{local labels = l}` on `Inv`, the member `dirIdx j k` is the direction class of `Δⱼ` of
direction `k`, and the member of `Δ` is the set where `Λ_{loc}` of the operators of the `Δⱼ` does not vanish. -/
theorem rule1Pieces_union {Lab J N : Type} [Fintype Lab] [Fintype J] [DecidableEq J] [Zero N] {Mj : J → Type}
    [∀ j, Zero (Mj j)] {r : ℕ} (F : Lab → (∀ j, Mj j) → N) (loc : (Fin n → Fin d) → Lab)
    (P : ∀ j, (Fin n → Fin d) → Mj j) (dl : J → (Fin n → Fin d) → Fin r) (locIdx : Lab → ℕ)
    (dirIdx : J → Fin r → ℕ) (hF0 : ∀ l (x : ∀ j, Mj j) j, x j = 0 → F l x = 0)
    (hconst : ∀ j z z', dom z → dom z' → P j z ≠ 0 → P j z' ≠ 0 → dl j z = dl j z' → P j z = P j z')
    (hloc : ∀ l z, rel (locIdx l) z ↔ dom z ∧ loc z = l)
    (hdir : ∀ j k z, rel (dirIdx j k) z ↔ (dom z ∧ P j z ≠ 0) ∧ dl j z = k)
    {iR : ℕ} (hR : ∀ z, rel iR z ↔ dom z ∧ F (loc z) (fun j => P j z) ≠ 0) (z : Fin n → Fin d) :
    rel iR z ↔ dom z ∧ ∃ pc ∈ rule1Pieces (dom := dom) F loc P dl locIdx dirIdx, ∀ j ∈ pc.2, rel j z := by
  rw [hR, rule1Pieces, unionPieces_iff]
  rw [rule1_support_classes (rd := fun _ => r) dom F loc P dl hF0 hconst z]
  constructor
  · rintro ⟨l, k, hg, hz, hl, hk⟩
    refine ⟨hz, (l, k), hg, fun j hj => ?_⟩
    simp only [List.mem_cons, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and] at hj
    rcases hj with rfl | ⟨j', rfl⟩
    · exact (hloc l z).mpr ⟨hz, hl⟩
    · exact (hdir j' (k j') z).mpr (hk j')
  · rintro ⟨hz, ⟨l, k⟩, hg, h⟩
    have hl := ((hloc l z).mp (h _ List.mem_cons_self)).2
    refine ⟨l, k, hg, hz, hl, fun j => (hdir j (k j) z).mp (h _ (List.mem_cons_of_mem _ ?_))⟩
    simp

/-- **The pieces of Rule 2** (Lemma 14.51): for the values `a` of the bijection `a_o` and the visible classes `𝓗`, the
members `{a_o = a}`, `R_{Δ',ω'}` at the chosen summand `ω'` of `𝓗`, and the set `S` where the string carries the
station into `𝓗`. -/
def rule2Pieces {Bij Cls : Type} [Fintype Bij] [Fintype Cls] (aoIdx : Bij → ℕ) (rIdx : Cls → ℕ)
    (sIdx : Bij → Cls → ℕ) : List FramePiece :=
  unionPieces (fun _ : Bij × Cls => True) fun a => [aoIdx a.1, rIdx a.2, sIdx a.1 a.2]

/-- **The set `R` of a disc of Rule 2 is the union of its pieces** (Lemma 14.51, in the proof of Lemma 14.36): when the
value of `Δ` at `z` is `Ω_{a_o z}` of the value of `Δ'` at the image `λ_z ω` of the station, `Ω` injective, the
vanishing of `Δ'` depending on the visible class of the station only, the member `aoIdx a` is `{a_o = a}` on `Inv`,
the member `rIdx 𝓗` is `R_{Δ',rep 𝓗}`, and at `a_o z = a` the member `sIdx a 𝓗` is the set where `λ_z ω` lies in `𝓗`. -/
theorem rule2Pieces_union {K : Type} [Field K] {Ω Bij Cls : Type} [Fintype Bij] [Fintype Cls] {V : Ω → Type}
    [∀ ω, AddCommGroup (V ω)] [∀ ω, Module K (V ω)] {N : Type} [AddCommGroup N] [Module K N]
    (Om : Bij → ∀ ω, V ω →ₗ[K] N) (hinj : ∀ a ω, Function.Injective (Om a ω)) (ao : (Fin n → Fin d) → Bij)
    (lam : (Fin n → Fin d) → Ω → Ω) (val : (Fin n → Fin d) → ∀ ω, V ω) (cls : Ω → Cls) (rep : Cls → Ω)
    (hrep : ∀ H, cls (rep H) = H) (hvis : ∀ z ω₁ ω₂, cls ω₁ = cls ω₂ → (val z ω₁ ≠ 0 ↔ val z ω₂ ≠ 0)) (ω : Ω)
    (aoIdx : Bij → ℕ) (rIdx : Cls → ℕ) (sIdx : Bij → Cls → ℕ)
    (hao : ∀ a z, rel (aoIdx a) z ↔ dom z ∧ ao z = a) (hr : ∀ H z, rel (rIdx H) z ↔ dom z ∧ val z (rep H) ≠ 0)
    (hs : ∀ a H z, ao z = a → (rel (sIdx a H) z ↔ dom z ∧ cls (lam z ω) = H))
    {iR : ℕ} (hR : ∀ z, rel iR z ↔ dom z ∧ Om (ao z) (lam z ω) (val z (lam z ω)) ≠ 0) (z : Fin n → Fin d) :
    rel iR z ↔ dom z ∧ ∃ pc ∈ rule2Pieces aoIdx rIdx sIdx, ∀ j ∈ pc.2, rel j z := by
  rw [hR, rule2Pieces, unionPieces_iff,
    rule2_support Om hinj ao lam val cls rep hrep hvis z ω]
  constructor
  · rintro ⟨hz, a, H, ha, hv, hc⟩
    refine ⟨hz, (a, H), trivial, fun j hj => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl
    · exact (hao a z).mpr ⟨hz, ha⟩
    · exact (hr H z).mpr ⟨hz, hv⟩
    · exact (hs a H z ha).mpr ⟨hz, hc⟩
  · rintro ⟨hz, ⟨a, H⟩, -, h⟩
    have ha := ((hao a z).mp (h _ (by simp))).2
    exact ⟨hz, a, H, ha, ((hr H z).mp (h _ (by simp))).2, ((hs a H z ha).mp (h _ (by simp))).2⟩

/-- **The set `R` of the disc of a bend is `Inv`** (Lemma 14.52): the one piece naming no member. -/
theorem rule3Bend_union {K : Type} [Field K] (κ : (Fin n → Fin d) → K) (hκ : ∀ z, κ z ≠ 0) {iR : ℕ}
    (hR : ∀ z, rel iR z ↔ dom z ∧ κ z ≠ 0) (z : Fin n → Fin d) :
    rel iR z ↔ dom z ∧ ∃ pc ∈ ([([], [])] : List FramePiece), ∀ j ∈ pc.2, rel j z := by
  rw [hR]
  simp only [List.mem_singleton, exists_eq_left, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact and_iff_left (hκ z)

/-- **The set `R` of a pairing or a closing is `R_{Δ',ω}`** (Lemma 14.52): the one piece naming the member of `Δ'`. -/
theorem rule3Scalar_union {K : Type} [Field K] {N : Type} [AddCommGroup N] [Module K N] (κ : (Fin n → Fin d) → K)
    (hκ : ∀ z, κ z ≠ 0) (val : (Fin n → Fin d) → N) {iR iR' : ℕ} (hR' : ∀ z, rel iR' z ↔ dom z ∧ val z ≠ 0)
    (hR : ∀ z, rel iR z ↔ dom z ∧ κ z • val z ≠ 0) (z : Fin n → Fin d) :
    rel iR z ↔ dom z ∧ ∃ pc ∈ ([([], [iR'])] : List FramePiece), ∀ j ∈ pc.2, rel j z := by
  rw [hR, rule3_scalar_support κ hκ val z]
  simp only [List.mem_singleton, exists_eq_left, forall_eq]
  rw [hR' z]
  exact ⟨fun ⟨hz, h⟩ => ⟨hz, hz, h⟩, fun ⟨hz, _, h⟩ => ⟨hz, h⟩⟩

/-- **The pieces of a wire of the port bent into the front** (Lemma 14.52): for the names `x` of the bent letter, the
members `{name = x}` and `R_{Δ',ω''(x)}`. -/
def rule3BendFrontPieces {Nm : Type} [Fintype Nm] (nameIdx rIdx : Nm → ℕ) : List FramePiece :=
  unionPieces (fun _ : Nm => True) fun x => [nameIdx x, rIdx x]

/-- **The set `R` of a disc with a wire of the port bent into the front is the union of its pieces** (Lemma 14.52):
when the member `nameIdx x` is `{name = x}` on `Inv` and the member `rIdx x` is `R_{Δ',ω''(x)}`. -/
theorem rule3BendFront_union {K : Type} [Field K] {Ω Nm : Type} [Fintype Nm] {N : Type} [AddCommGroup N]
    [Module K N] (κ : (Fin n → Fin d) → K) (hκ : ∀ z, κ z ≠ 0) (name : (Fin n → Fin d) → Nm) (mat : Nm → Ω → Ω)
    (val : (Fin n → Fin d) → Ω → N) (ω : Ω) (nameIdx rIdx : Nm → ℕ)
    (hname : ∀ x z, rel (nameIdx x) z ↔ dom z ∧ name z = x) (hr : ∀ x z, rel (rIdx x) z ↔ dom z ∧ val z (mat x ω) ≠ 0)
    {iR : ℕ} (hR : ∀ z, rel iR z ↔ dom z ∧ κ z • val z (mat (name z) ω) ≠ 0) (z : Fin n → Fin d) :
    rel iR z ↔ dom z ∧ ∃ pc ∈ rule3BendFrontPieces nameIdx rIdx, ∀ j ∈ pc.2, rel j z := by
  rw [hR, rule3BendFrontPieces, unionPieces_iff, rule3_bendFront_support κ hκ name mat val z ω]
  constructor
  · rintro ⟨hz, x, hx, hv⟩
    refine ⟨hz, x, trivial, fun j hj => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl
    · exact (hname x z).mpr ⟨hz, hx⟩
    · exact (hr x z).mpr ⟨hz, hv⟩
  · rintro ⟨hz, x, -, h⟩
    exact ⟨hz, x, ((hname x z).mp (h _ (by simp))).2, ((hr x z).mp (h _ (by simp))).2⟩

/-- **The local labels and directions at which Rule 1 does not vanish, on the values**: at the local labels `l`, the
directions `k` of the values of the discs inside `Δ` at their stations for `l`, attained at a tuple of `Inv` of local
labels `l` with nonzero values of these directions, at which `Λ_l` of the values does not vanish. -/
def Rule1GoodV {K : Type} [Field K] {Lab J N : Type} [Fintype J] {Mj : J → Type} [∀ j, AddCommGroup (Mj j)]
    [∀ j, Module K (Mj j)] [AddCommGroup N] [Module K N] {r : ℕ}
    (F : Lab → MultilinearMap (RingHom.id K) Mj N) (loc : (Fin n → Fin d) → Lab)
    (v : Lab → (Fin n → Fin d) → ∀ j, Mj j) (dl : Lab → J → (Fin n → Fin d) → Fin r) (l : Lab) (k : J → Fin r) :
    Prop :=
  ∃ z', dom z' ∧ loc z' = l ∧ (∀ j, (dom z' ∧ v l z' j ≠ 0) ∧ dl l j z' = k j) ∧ F l (v l z') ≠ 0

/-- **The pieces of Rule 1 on the values** (Lemma 14.50): for the local labels `l` and the directions `k` of the values
of the discs `Δⱼ` at their stations for `l`, with `Rule1GoodV`, the member `{local labels = l}` and the direction
classes of the `Δⱼ` at these stations of direction `kⱼ`. -/
def rule1PiecesV {K : Type} [Field K] {Lab J N : Type} [Fintype Lab] [Fintype J] [DecidableEq J] {Mj : J → Type}
    [∀ j, AddCommGroup (Mj j)] [∀ j, Module K (Mj j)] [AddCommGroup N] [Module K N] {r : ℕ}
    (F : Lab → MultilinearMap (RingHom.id K) Mj N) (loc : (Fin n → Fin d) → Lab)
    (v : Lab → (Fin n → Fin d) → ∀ j, Mj j) (dl : Lab → J → (Fin n → Fin d) → Fin r) (locIdx : Lab → ℕ)
    (dirIdx : Lab → J → Fin r → ℕ) : List FramePiece :=
  unionPieces (fun a : Lab × (J → Fin r) => Rule1GoodV (dom := dom) F loc v dl a.1 a.2)
    fun a => locIdx a.1 :: (Finset.univ : Finset J).toList.map fun j => dirIdx a.1 j (a.2 j)

/-- **The set `R` of a disc of Rule 1 is the union of its pieces, on the values** (Lemma 14.50, in the proof of Lemma
14.36): let the value of `Δ` at `z` be `Λ_l` (multilinear) of the values `v l z j` of the discs `Δⱼ` at their stations
for the local labels `l = loc z`; let every nonzero value be a nonzero multiple of its direction `dir`, and two nonzero
values at one station with one direction label `dl` have one direction. When the member `locIdx l` is
`{local labels = l}` on `Inv` and the member `dirIdx l j k` is the direction class of `Δⱼ` at its station for `l` of
direction `k`, the set `R` of `Δ` is the union of the pieces `rule1PiecesV`. -/
theorem rule1PiecesV_union {K : Type} [Field K] {Lab J N : Type} [Fintype Lab] [Fintype J] [DecidableEq J]
    {Mj : J → Type} [∀ j, AddCommGroup (Mj j)] [∀ j, Module K (Mj j)] [AddCommGroup N] [Module K N] {r : ℕ}
    (F : Lab → MultilinearMap (RingHom.id K) Mj N) (loc : (Fin n → Fin d) → Lab)
    (v : Lab → (Fin n → Fin d) → ∀ j, Mj j) (dl : Lab → J → (Fin n → Fin d) → Fin r) (locIdx : Lab → ℕ)
    (dirIdx : Lab → J → Fin r → ℕ) (dir : ∀ j, Mj j → Mj j)
    (hdir : ∀ j (x : Mj j), x ≠ 0 → ∃ c : K, c ≠ 0 ∧ x = c • dir j x)
    (hsame : ∀ l j z z', dom z → dom z' → v l z j ≠ 0 → v l z' j ≠ 0 → dl l j z = dl l j z' →
      dir j (v l z j) = dir j (v l z' j))
    (hloc : ∀ l z, rel (locIdx l) z ↔ dom z ∧ loc z = l)
    (hdirI : ∀ l j k z, rel (dirIdx l j k) z ↔ (dom z ∧ v l z j ≠ 0) ∧ dl l j z = k)
    {iR : ℕ} (hR : ∀ z, rel iR z ↔ dom z ∧ F (loc z) (v (loc z) z) ≠ 0) (z : Fin n → Fin d) :
    rel iR z ↔ dom z ∧ ∃ pc ∈ rule1PiecesV (dom := dom) F loc v dl locIdx dirIdx, ∀ j ∈ pc.2, rel j z := by
  rw [hR, rule1PiecesV, unionPieces_iff]
  constructor
  · rintro ⟨hz, h⟩
    have nz : ∀ j, v (loc z) z j ≠ 0 := fun j h0 => h (MultilinearMap.map_coord_zero _ j h0)
    refine ⟨hz, (loc z, fun j => dl (loc z) j z), ⟨z, hz, rfl, fun j => ⟨⟨hz, nz j⟩, rfl⟩, h⟩, fun i hi => ?_⟩
    simp only [List.mem_cons, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and] at hi
    rcases hi with rfl | ⟨j, rfl⟩
    · exact (hloc _ z).mpr ⟨hz, rfl⟩
    · exact (hdirI _ j _ z).mpr ⟨⟨hz, nz j⟩, rfl⟩
  · rintro ⟨hz, ⟨l, k⟩, ⟨z', hz', hl', hk', hF⟩, h⟩
    have hl := ((hloc l z).mp (h _ List.mem_cons_self)).2
    have hk : ∀ j, (dom z ∧ v l z j ≠ 0) ∧ dl l j z = k j := fun j =>
      (hdirI l j (k j) z).mp (h _ (List.mem_cons_of_mem _ (by simp)))
    refine ⟨hz, ?_⟩
    rw [hl]
    choose c hc hcv using fun j => hdir j (v l z j) (hk j).1.2
    choose c' hc' hcv' using fun j => hdir j (v l z' j) (hk' j).1.2
    have e : ∀ j, dir j (v l z j) = dir j (v l z' j) := fun j =>
      hsame l j z z' hz hz' (hk j).1.2 (hk' j).1.2 ((hk j).2.trans (hk' j).2.symm)
    have h1 := (multilinear_smul_ne_zero_iff (F l) (v l z') (fun j => dir j (v l z' j)) c' hc' hcv').mp hF
    refine (multilinear_smul_ne_zero_iff (F l) (v l z) (fun j => dir j (v l z' j)) c hc fun j => ?_).mpr h1
    rw [← e j]
    exact hcv j

end Pieces

end SymPlGH.Paper.Section14Record
