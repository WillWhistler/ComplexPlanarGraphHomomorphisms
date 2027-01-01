module

public import SymPlGH.Decision.Compile.Bal.Queries
public import SymPlGH.Decision.Compile.Bal.Compile

/-!
# Shapes from listed matrices over a reference

A shape and its matrices assembled from lists of slots (Theorem 45.2 and Lemma 43.2): constant slots first (with their
literal entries), then the swaps, the passages through the
remainders, the maps `b`, the entries of the decompositions, the symmetric generators, the
generators of the whole category, and the left and right actions of the basis of the reference on
every letter code. Each slot carries its sizes and its flat matrix; the indices of the shape are the
positions of the slots in the concatenated list (`Skel.shape`, `Skel.mats`). The shape has no
queries; a query list is added by `Shape.withQueries`.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Decision.Compile.Bal

open SymPlGH.Decision.Run SymPlGH.Decision.Compile

/-- Number the entries of a list from `n`. -/
def numFrom {α : Type} : ℕ → List α → List (α × ℕ)
  | _, [] => []
  | n, a :: l => (a, n) :: numFrom (n + 1) l

/-- Numbering a list from `n` and forgetting the numbers gives the list back. -/
theorem map_fst_numFrom {α : Type} : ∀ (n : ℕ) (l : List α), (numFrom n l).map Prod.fst = l
  | _, [] => rfl
  | n, a :: l => by simp [numFrom, map_fst_numFrom (n + 1) l]

/-- Every numbered entry of `numFrom n l` has number at least `n` and is the entry of `l` at its
    number minus `n`. -/
theorem mem_numFrom {α : Type} : ∀ {n : ℕ} {l : List α} {x : α × ℕ}, x ∈ numFrom n l →
    n ≤ x.2 ∧ l[x.2 - n]? = some x.1
  | _, [], _, h => by simp [numFrom] at h
  | n, a :: l, x, h => by
    simp only [numFrom, List.mem_cons] at h
    rcases h with rfl | h
    · simp
    · obtain ⟨h₁, h₂⟩ := mem_numFrom h
      refine ⟨by omega, ?_⟩
      have e : x.2 - n = (x.2 - (n + 1)) + 1 := by omega
      rw [e, List.getElem?_cons_succ, h₂]

/-- Every member of a list occurs numbered in its numbering. -/
theorem exists_mem_numFrom {α : Type} : ∀ {n : ℕ} {l : List α} {a : α}, a ∈ l →
    ∃ k, (a, k) ∈ numFrom n l
  | _, [], _, h => by simp at h
  | n, b :: l, a, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨n, List.mem_cons_self⟩
    · obtain ⟨k, hk⟩ := exists_mem_numFrom (n := n + 1) h
      exact ⟨k, List.mem_cons_of_mem _ hk⟩

/-- Number the entries of a list of lists consecutively from `n`. -/
def numLL {α : Type} : ℕ → List (List α) → List (List (α × ℕ))
  | _, [] => []
  | n, l :: L => numFrom n l :: numLL (n + l.length) L

/-- Numbering a list of lists keeps its length. -/
theorem length_numLL {α : Type} : ∀ (n : ℕ) (L : List (List α)), (numLL n L).length = L.length
  | _, [] => rfl
  | n, l :: L => by simp [numLL, length_numLL _ L]

/-- Every numbered entry of `numLL n L` has number at least `n` and is the entry of the flattened
    `L` at its number minus `n`. -/
theorem mem_numLL {α : Type} : ∀ {n : ℕ} {L : List (List α)} {row : List (α × ℕ)} {x : α × ℕ},
    row ∈ numLL n L → x ∈ row → n ≤ x.2 ∧ L.flatten[x.2 - n]? = some x.1
  | _, [], _, _, h, _ => by simp [numLL] at h
  | n, l :: L, row, x, h, hx => by
    simp only [numLL, List.mem_cons] at h
    rcases h with rfl | h
    · obtain ⟨h₁, h₂⟩ := mem_numFrom hx
      refine ⟨h₁, ?_⟩
      rw [List.flatten_cons, List.getElem?_append_left (by
        have := (List.getElem?_eq_some_iff.1 h₂).1; exact this), h₂]
    · obtain ⟨h₁, h₂⟩ := mem_numLL h hx
      refine ⟨by omega, ?_⟩
      rw [List.flatten_cons, List.getElem?_append_right (by omega)]
      have e : x.2 - n - l.length = x.2 - (n + l.length) := by omega
      rw [e, h₂]

/-- The first components of row `i` of a numbered list of lists are row `i` of the list. -/
theorem getElem_numLL {α : Type} : ∀ (n : ℕ) (L : List (List α)) (i : ℕ) (hi : i < (numLL n L).length),
    ((numLL n L)[i]).map Prod.fst = L[i]'(by rw [length_numLL] at hi; exact hi)
  | _, [], _, hi => by simp [numLL] at hi
  | n, l :: L, 0, _ => by simp [numLL, map_fst_numFrom]
  | n, l :: L, i + 1, hi => by
    simp only [numLL, List.getElem_cons_succ]
    exact getElem_numLL _ L i _


/-- The number of entry `(a, b)` of `numLL n L` is at least `n`, and subtracting `n` from it gives
    the position of `L[a][b]` in the flattened list. -/
theorem numLL_entry {α : Type} {n : ℕ} {L : List (List α)} {a b : ℕ} (ha : a < L.length)
    (hb : b < (L[a]'ha).length) :
    n ≤ (((numLL n L).map (List.map Prod.snd)).getD a []).getD b 0 ∧
      L.flatten[(((numLL n L).map (List.map Prod.snd)).getD a []).getD b 0 - n]? = some ((L[a]'ha)[b]'hb) := by
  have hla : a < (numLL n L).length := by rw [length_numLL]; exact ha
  have hrow := getElem_numLL n L a hla
  have hb' : b < ((numLL n L)[a]'hla).length := by
    have := congrArg List.length hrow; rw [List.length_map] at this; omega
  have hx : ((numLL n L)[a]'hla)[b]'hb' ∈ (numLL n L)[a]'hla := List.getElem_mem _
  have hfst : (((numLL n L)[a]'hla)[b]'hb').1 = (L[a]'ha)[b]'hb := by
    have := congrArg (fun l => l[b]?) hrow
    simp only [List.getElem?_map, List.getElem?_eq_getElem hb', List.getElem?_eq_getElem hb,
      Option.map_some, Option.some.injEq] at this
    exact this
  have e : (((numLL n L).map (List.map Prod.snd)).getD a []).getD b 0 = (((numLL n L)[a]'hla)[b]'hb').2 := by
    have e₁ : ((numLL n L).map (List.map Prod.snd)).getD a [] = ((numLL n L)[a]'hla).map Prod.snd := by
      rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hla), List.getElem_map]
    rw [e₁, List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hb'), List.getElem_map]
  rw [e, ← hfst]
  exact mem_numLL (List.getElem_mem hla) hx

/-- Number the entries of a list of lists of lists consecutively from `n`. -/
def numLLL {α : Type} : ℕ → List (List (List α)) → List (List (List (α × ℕ)))
  | _, [] => []
  | n, R :: E => numLL n R :: numLLL (n + R.flatten.length) E

/-- Every numbered entry of `numLLL n E` has number at least `n` and is the corresponding entry of
    the flattened `E`. -/
theorem mem_numLLL {α : Type} : ∀ {n : ℕ} {E : List (List (List α))} {R : List (List (α × ℕ))}
    {row : List (α × ℕ)} {x : α × ℕ}, R ∈ numLLL n E → row ∈ R → x ∈ row →
    n ≤ x.2 ∧ (E.map List.flatten).flatten[x.2 - n]? = some x.1
  | _, [], _, _, _, h, _, _ => by simp [numLLL] at h
  | n, R₀ :: E, R, row, x, h, hr, hx => by
    simp only [numLLL, List.mem_cons] at h
    rcases h with rfl | h
    · obtain ⟨h₁, h₂⟩ := mem_numLL hr hx
      refine ⟨h₁, ?_⟩
      rw [List.map_cons, List.flatten_cons, List.getElem?_append_left (by
        have := (List.getElem?_eq_some_iff.1 h₂).1; exact this), h₂]
    · obtain ⟨h₁, h₂⟩ := mem_numLLL h hr hx
      refine ⟨by omega, ?_⟩
      rw [List.map_cons, List.flatten_cons, List.getElem?_append_right (by omega)]
      have e : x.2 - n - R₀.flatten.length = x.2 - (n + R₀.flatten.length) := by omega
      rw [e, h₂]


/-- Numbering a list of lists of lists keeps its length. -/
theorem length_numLLL {α : Type} : ∀ (n : ℕ) (E : List (List (List α))), (numLLL n E).length = E.length
  | _, [] => rfl
  | n, R :: E => by simp [numLLL, length_numLLL _ E]

/-- Every row of a numbered list of lists is a numbering of the corresponding row. -/
theorem exists_numLL_getElem {α : Type} : ∀ (n : ℕ) (L : List (List α)) (l : ℕ) (hl : l < L.length),
    ∃ m, (numLL n L)[l]'(by rw [length_numLL]; exact hl) = numFrom m (L[l]'hl)
  | _, [], _, hl => by simp at hl
  | n, _ :: L, 0, _ => ⟨n, rfl⟩
  | n, a :: L, l + 1, hl => by
    obtain ⟨m, hm⟩ := exists_numLL_getElem (n + a.length) L l (by simpa using hl)
    exact ⟨m, by simpa [numLL] using hm⟩

/-- Every entry of a doubly numbered list is a numbering of the corresponding entry. -/
theorem exists_numLLL_getElem {α : Type} : ∀ (n : ℕ) (E : List (List (List α))) (c : ℕ) (hc : c < E.length),
    ∃ m, (numLLL n E)[c]'(by rw [length_numLLL]; exact hc) = numLL m (E[c]'hc)
  | _, [], _, hc => by simp at hc
  | n, R :: E, 0, _ => ⟨n, rfl⟩
  | n, R :: E, c + 1, hc => by
    obtain ⟨m, hm⟩ := exists_numLLL_getElem (n + R.flatten.length) E c (by simpa using hc)
    exact ⟨m, by simpa [numLLL] using hm⟩

/-- The numbering of a list keeps each entry as first component. -/
theorem forall₂_numFrom {α : Type} : ∀ (n : ℕ) (L : List α), List.Forall₂ (fun a z => z.1 = a) L (numFrom n L)
  | _, [] => List.Forall₂.nil
  | n, _ :: L => List.Forall₂.cons rfl (forall₂_numFrom (n + 1) L)


/-- Entrywise related lists stay related after adding a property that holds on all members of the
    second list. -/
theorem forall₂_and_mem {α β : Type*} {R : α → β → Prop} {P : β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → (∀ b ∈ l₂, P b) →
      List.Forall₂ (fun a b => R a b ∧ P b) l₁ l₂
  | _, _, .nil, _ => List.Forall₂.nil
  | _, _, .cons hab hl, h => List.Forall₂.cons ⟨hab, h _ List.mem_cons_self⟩
      (forall₂_and_mem hl fun b hb => h b (List.mem_cons_of_mem _ hb))

/-- A slot: rows, columns, flat matrix. -/
abbrev Slot := ℕ × ℕ × FM

/-- **The listed data of a shape over a reference**, slot by slot. -/
structure Skel where
  /-- Dimensions of the general letters. -/
  dims : List ℕ
  /-- Number of symmetric letters. -/
  nsym : ℕ
  /-- Dimension of the reference. -/
  kdim : ℕ
  /-- Constant slots, with their literal entries. -/
  cst : List (ℕ × ℕ × Option (List (List NumC)) × FM)
  /-- `sw[a][b]`: the swap `D_a D_b → D_b D_a`. -/
  sw : List (List Slot)
  /-- `rp[a][l]`: the passage `D_a R_l → R_l D_a`. -/
  rp : List (List Slot)
  /-- The maps `b : R_i B → R_j`: codes, word tokens, slot. -/
  bm : List (ℕ × ℕ × List ℕ × Slot)
  /-- `eb[i][l]`: the blocks of `e_{il}`: code, word tokens, slot. -/
  eb : List (List (List (ℕ × List ℕ × Slot)))
  /-- The symmetric generators: word tokens, slot. -/
  sy : List (List ℕ × List ℕ × Slot)
  /-- The generators of the whole category: word tokens, slot. -/
  cg : List (List ℕ × List ℕ × Slot)
  /-- `al[c][i]`, `ar[c][i]`: the left and right actions of the basis element `i` on code `c`. -/
  al : List (List Slot)
  ar : List (List Slot)
  /-- Further identities. -/
  extra : List (List MTok × List MTok)

namespace Skel

variable (k : Skel)

/-- The slots without literal entries. -/
def unk (t : Slot) : ℕ × ℕ × Option (List (List NumC)) × FM := (t.1, t.2.1, none, t.2.2)

/-- Offsets of the groups of slots. -/
def o₁ : ℕ := k.cst.length
/-- The offset after the swap entries. -/
def o₂ : ℕ := k.o₁ + k.sw.flatten.length
/-- The offset after the remainder passages. -/
def o₃ : ℕ := k.o₂ + k.rp.flatten.length
/-- The offset after the bimodule maps. -/
def o₄ : ℕ := k.o₃ + k.bm.length
/-- The offset after the encoding blocks. -/
def o₅ : ℕ := k.o₄ + (k.eb.map List.flatten).flatten.length
/-- The offset after the symmetric generators. -/
def o₆ : ℕ := k.o₅ + k.sy.length
/-- The offset after the concatenation generators. -/
def o₇ : ℕ := k.o₆ + k.cg.length
/-- The offset after the action entries. -/
def o₈ : ℕ := k.o₇ + k.al.flatten.length

/-- All slots in order. -/
def slots : List (ℕ × ℕ × Option (List (List NumC)) × FM) :=
  k.cst ++ k.sw.flatten.map unk ++ k.rp.flatten.map unk ++ k.bm.map (fun b => unk b.2.2.2) ++
    (k.eb.map List.flatten).flatten.map (fun x => unk x.2.2) ++ k.sy.map (fun g => unk g.2.2) ++
    k.cg.map (fun g => unk g.2.2) ++ k.al.flatten.map unk ++ k.ar.flatten.map unk

/-- The matrices of the slots. -/
def mats (n : ℕ) : FM := (k.slots.getD n (0, 0, none, 0)).2.2.2

/-- **The shape of the slots**, without queries. -/
def shape : Shape :=
  (k.dims, k.nsym, k.slots.map (fun t => (t.1, t.2.1, t.2.2.1)),
    (numLL k.o₁ k.sw).map (List.map Prod.snd), (numLL k.o₂ k.rp).map (List.map Prod.snd),
    (numFrom k.o₃ k.bm).map (fun b => (b.1.1, b.1.2.1, b.1.2.2.1, b.2)),
    (numLLL k.o₄ k.eb).map (List.map (List.map fun x => (x.1.1, x.1.2.1, x.2))),
    (numFrom k.o₅ k.sy).map (fun g => (g.1.1, g.1.2.1, g.2)),
    (numFrom k.o₆ k.cg).map (fun g => (g.1.1, g.1.2.1, g.2)), [], k.extra, k.kdim,
    (numLL k.o₇ k.al).map (List.map Prod.snd), (numLL k.o₈ k.ar).map (List.map Prod.snd))

variable {k}

/-- The slot at a position fixes the sizes, the literal entries and the matrix. -/
theorem slot_at {n : ℕ} {t : ℕ × ℕ × Option (List (List NumC)) × FM} (h : k.slots[n]? = some t) :
    k.shape.rows n = t.1 ∧ k.shape.cols n = t.2.1 ∧ k.shape.litOf n = t.2.2.1 ∧ k.mats n = t.2.2.2 := by
  have hm : k.shape.mats.getD n (0, 0, none) = (t.1, t.2.1, t.2.2.1) := by
    simp only [shape, Shape.mats, List.getD_eq_getElem?_getD, List.getElem?_map, h, Option.map_some,
      Option.getD_some]
  refine ⟨by simp only [Shape.rows, hm], by simp only [Shape.cols, hm], ?_, ?_⟩
  · simp only [Shape.litOf, hm]
  · simp only [mats, List.getD_eq_getElem?_getD, h, Option.getD_some]

/-- If `l₂` has entry `t` at `i`, then `l₁ ++ (l₂ ++ l₃)` has entry `t` at `|l₁| + i`. -/
theorem getElem?_mid {α : Type} (l₁ l₂ l₃ : List α) {i : ℕ} {t : α} (h : l₂[i]? = some t) :
    (l₁ ++ (l₂ ++ l₃))[l₁.length + i]? = some t := by
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1, h]

/-- Reading a mapped list at an index gives the image of the entry. -/
theorem getElem?_map_of {α β : Type} (f : α → β) {l : List α} {i : ℕ} {t : α} (h : l[i]? = some t) :
    (l.map f)[i]? = some (f t) := by
  rw [List.getElem?_map, h]; rfl

/-- A group of slots at its offset. -/
theorem slots_group {α : Type} (f : α → ℕ × ℕ × Option (List (List NumC)) × FM) {L : List α}
    (P Q : List (ℕ × ℕ × Option (List (List NumC)) × FM)) (he : k.slots = P ++ (L.map f ++ Q))
    {o i : ℕ} (ho : o = P.length) {t : α} (h : L[i]? = some t) : k.slots[o + i]? = some (f t) := by
  rw [he, ho]; exact getElem?_mid _ _ _ (getElem?_map_of f h)

variable (k) in
/-- The first slots of a skeleton are its constants. -/
theorem slots_cst {n : ℕ} (h : n < k.cst.length) : k.slots[n]? = k.cst[n]? := by
  simp only [slots, List.append_assoc]
  exact List.getElem?_append_left h

/-- The swap slots are stored at offset `o₁`. -/
theorem slots_sw {i : ℕ} {t : Slot} (h : k.sw.flatten[i]? = some t) : k.slots[k.o₁ + i]? = some (unk t) :=
  slots_group unk k.cst _ (by unfold slots; simp only [List.append_assoc]; rfl) rfl h

/-- The passage slots are stored at offset `o₂`. -/
theorem slots_rp {i : ℕ} {t : Slot} (h : k.rp.flatten[i]? = some t) : k.slots[k.o₂ + i]? = some (unk t) :=
  slots_group unk (k.cst ++ k.sw.flatten.map unk) _ (by unfold slots; simp only [List.append_assoc]; rfl)
    (by simp only [o₂, o₁, List.length_append, List.length_map]) h

/-- The slot of the `i`-th map `b` sits at `o₃ + i`. -/
theorem slots_bm {i : ℕ} {b : ℕ × ℕ × List ℕ × Slot} (h : k.bm[i]? = some b) :
    k.slots[k.o₃ + i]? = some (unk b.2.2.2) :=
  slots_group (fun b => unk b.2.2.2) (k.cst ++ k.sw.flatten.map unk ++ k.rp.flatten.map unk) _
    (by unfold slots; simp only [List.append_assoc]; rfl)
    (by simp only [o₃, o₂, o₁, List.length_append, List.length_map]) h

/-- The slot of the `i`-th encoding block entry sits at `o₄ + i`. -/
theorem slots_eb {i : ℕ} {x : ℕ × List ℕ × Slot} (h : (k.eb.map List.flatten).flatten[i]? = some x) :
    k.slots[k.o₄ + i]? = some (unk x.2.2) :=
  slots_group (fun x => unk x.2.2) (k.cst ++ k.sw.flatten.map unk ++ k.rp.flatten.map unk ++
    k.bm.map (fun b => unk b.2.2.2)) _ (by unfold slots; simp only [List.append_assoc]; rfl)
    (by simp only [o₄, o₃, o₂, o₁, List.length_append, List.length_map]) h

/-- The slot of the `i`-th symmetric generator sits at `o₅ + i`. -/
theorem slots_sy {i : ℕ} {g : List ℕ × List ℕ × Slot} (h : k.sy[i]? = some g) :
    k.slots[k.o₅ + i]? = some (unk g.2.2) :=
  slots_group (fun g => unk g.2.2) (k.cst ++ k.sw.flatten.map unk ++ k.rp.flatten.map unk ++
    k.bm.map (fun b => unk b.2.2.2) ++ (k.eb.map List.flatten).flatten.map (fun x => unk x.2.2)) _
    (by unfold slots; simp only [List.append_assoc]; rfl)
    (by simp only [o₅, o₄, o₃, o₂, o₁, List.length_append, List.length_map]) h

/-- The slot of the `i`-th category generator sits at `o₆ + i`. -/
theorem slots_cg {i : ℕ} {g : List ℕ × List ℕ × Slot} (h : k.cg[i]? = some g) :
    k.slots[k.o₆ + i]? = some (unk g.2.2) :=
  slots_group (fun g => unk g.2.2) (k.cst ++ k.sw.flatten.map unk ++ k.rp.flatten.map unk ++
    k.bm.map (fun b => unk b.2.2.2) ++ (k.eb.map List.flatten).flatten.map (fun x => unk x.2.2) ++
    k.sy.map (fun g => unk g.2.2)) _ (by unfold slots; simp only [List.append_assoc]; rfl)
    (by simp only [o₆, o₅, o₄, o₃, o₂, o₁, List.length_append, List.length_map]) h

/-- The left action slots are stored at offset `o₇`. -/
theorem slots_al {i : ℕ} {t : Slot} (h : k.al.flatten[i]? = some t) : k.slots[k.o₇ + i]? = some (unk t) :=
  slots_group unk (k.cst ++ k.sw.flatten.map unk ++ k.rp.flatten.map unk ++
    k.bm.map (fun b => unk b.2.2.2) ++ (k.eb.map List.flatten).flatten.map (fun x => unk x.2.2) ++
    k.sy.map (fun g => unk g.2.2) ++ k.cg.map (fun g => unk g.2.2)) _
    (by unfold slots; simp only [List.append_assoc]; rfl)
    (by simp only [o₇, o₆, o₅, o₄, o₃, o₂, o₁, List.length_append, List.length_map]) h

/-- The right action slots are stored at offset `o₈`. -/
theorem slots_ar {i : ℕ} {t : Slot} (h : k.ar.flatten[i]? = some t) : k.slots[k.o₈ + i]? = some (unk t) :=
  slots_group unk (k.cst ++ k.sw.flatten.map unk ++ k.rp.flatten.map unk ++
    k.bm.map (fun b => unk b.2.2.2) ++ (k.eb.map List.flatten).flatten.map (fun x => unk x.2.2) ++
    k.sy.map (fun g => unk g.2.2) ++ k.cg.map (fun g => unk g.2.2) ++ k.al.flatten.map unk) []
    (by unfold slots; simp only [List.append_assoc, List.append_nil])
    (by simp only [o₈, o₇, o₆, o₅, o₄, o₃, o₂, o₁, List.length_append, List.length_map]) h

/-- Only the constant slots carry literal entries. -/
theorem litOf_of_le {n : ℕ} (hn : k.cst.length ≤ n) : k.shape.litOf n = none := by
  have hm : ∀ t ∈ k.slots.drop k.cst.length, t.2.2.1 = none := by
    intro t ht
    simp only [slots, List.append_assoc, List.drop_left, List.mem_append, List.mem_map] at ht
    rcases ht with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ |
      ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
  show (k.shape.mats.getD n (0, 0, none)).2.2 = none
  have e : k.shape.mats = k.slots.map (fun t => (t.1, t.2.1, t.2.2.1)) := rfl
  rw [e, List.getD_eq_getElem?_getD, List.getElem?_map]
  rcases h : k.slots[n]? with _ | t
  · rfl
  · have ht : t ∈ k.slots.drop k.cst.length := by
      rw [List.mem_iff_getElem?]
      exact ⟨n - k.cst.length, by rw [List.getElem?_drop, Nat.add_sub_cancel' hn, h]⟩
    simp [hm t ht]

/-- The swap slot of `(a, b)` holds the listed swap. -/
theorem slots_swapIdx {a b : ℕ} (ha : a < k.sw.length) (hb : b < (k.sw[a]'ha).length) :
    k.slots[k.shape.swapIdx a b]? = some (unk ((k.sw[a]'ha)[b]'hb)) := by
  obtain ⟨h₁, h₂⟩ := numLL_entry (n := k.o₁) ha hb
  have h := slots_sw h₂
  rwa [Nat.add_sub_cancel' h₁] at h

/-- The passage slot of `(a, l)` holds the listed passage. -/
theorem slots_passIdx {a l : ℕ} (ha : a < k.rp.length) (hl : l < (k.rp[a]'ha).length) :
    k.slots[k.shape.passIdx a l]? = some (unk ((k.rp[a]'ha)[l]'hl)) := by
  obtain ⟨h₁, h₂⟩ := numLL_entry (n := k.o₂) ha hl
  have h := slots_rp h₂
  rwa [Nat.add_sub_cancel' h₁] at h

/-- The left action slot of `(c, i)` holds the listed left action. -/
theorem slots_actLIdx {c i : ℕ} (hc : c < k.al.length) (hi : i < (k.al[c]'hc).length) :
    k.slots[k.shape.actLIdx c i]? = some (unk ((k.al[c]'hc)[i]'hi)) := by
  obtain ⟨h₁, h₂⟩ := numLL_entry (n := k.o₇) hc hi
  have h := slots_al h₂
  rwa [Nat.add_sub_cancel' h₁] at h

/-- The right action slot of `(c, i)` holds the listed right action. -/
theorem slots_actRIdx {c i : ℕ} (hc : c < k.ar.length) (hi : i < (k.ar[c]'hc).length) :
    k.slots[k.shape.actRIdx c i]? = some (unk ((k.ar[c]'hc)[i]'hi)) := by
  obtain ⟨h₁, h₂⟩ := numLL_entry (n := k.o₈) hc hi
  have h := slots_ar h₂
  rwa [Nat.add_sub_cancel' h₁] at h

/-- Every symmetric generator of the list is a symmetric generator of the shape, with its slot. -/
theorem exists_symGen {g : List ℕ × List ℕ × Slot} (hg : g ∈ k.sy) :
    ∃ c ∈ k.shape.symGens, c.1 = g.1 ∧ c.2.1 = g.2.1 ∧ k.slots[c.2.2]? = some (unk g.2.2) := by
  obtain ⟨j, hj⟩ := exists_mem_numFrom (n := k.o₅) hg
  obtain ⟨h₁, h₂⟩ := mem_numFrom hj
  refine ⟨(g.1, g.2.1, j), List.mem_map.2 ⟨_, hj, rfl⟩, rfl, rfl, ?_⟩
  have h := slots_sy h₂
  rwa [Nat.add_sub_cancel' h₁] at h

/-- Every symmetric generator of the shape comes from the list, with its slot. -/
theorem symGen_mem {c : List ℕ × List ℕ × ℕ} (hc : c ∈ k.shape.symGens) :
    ∃ g ∈ k.sy, c.1 = g.1 ∧ c.2.1 = g.2.1 ∧ k.slots[c.2.2]? = some (unk g.2.2) := by
  obtain ⟨⟨g, j⟩, hj, rfl⟩ := List.mem_map.1 hc
  obtain ⟨h₁, h₂⟩ := mem_numFrom hj
  refine ⟨g, List.mem_of_getElem? h₂, rfl, rfl, ?_⟩
  have h := slots_sy h₂
  rwa [Nat.add_sub_cancel' h₁] at h

/-- Every generator of the list is a generator of the whole category of the shape. -/
theorem exists_catGen {g : List ℕ × List ℕ × Slot} (hg : g ∈ k.cg) :
    ∃ c ∈ k.shape.catGens, c.1 = g.1 ∧ c.2.1 = g.2.1 ∧ k.slots[c.2.2]? = some (unk g.2.2) := by
  obtain ⟨j, hj⟩ := exists_mem_numFrom (n := k.o₆) hg
  obtain ⟨h₁, h₂⟩ := mem_numFrom hj
  refine ⟨(g.1, g.2.1, j), List.mem_map.2 ⟨_, hj, rfl⟩, rfl, rfl, ?_⟩
  have h := slots_cg h₂
  rwa [Nat.add_sub_cancel' h₁] at h

/-- Every generator of the whole category of the shape comes from the list. -/
theorem catGen_mem {c : List ℕ × List ℕ × ℕ} (hc : c ∈ k.shape.catGens) :
    ∃ g ∈ k.cg, c.1 = g.1 ∧ c.2.1 = g.2.1 ∧ k.slots[c.2.2]? = some (unk g.2.2) := by
  obtain ⟨⟨g, j⟩, hj, rfl⟩ := List.mem_map.1 hc
  obtain ⟨h₁, h₂⟩ := mem_numFrom hj
  refine ⟨g, List.mem_of_getElem? h₂, rfl, rfl, ?_⟩
  have h := slots_cg h₂
  rwa [Nat.add_sub_cancel' h₁] at h

/-- The maps `b` of the shape come from the list, with their slots. -/
theorem bmap_mem {c : ℕ × ℕ × List ℕ × ℕ} (hc : c ∈ k.shape.bmaps) :
    ∃ b ∈ k.bm, c.1 = b.1 ∧ c.2.1 = b.2.1 ∧ c.2.2.1 = b.2.2.1 ∧ k.slots[c.2.2.2]? = some (unk b.2.2.2) := by
  obtain ⟨⟨b, j⟩, hj, rfl⟩ := List.mem_map.1 hc
  obtain ⟨h₁, h₂⟩ := mem_numFrom hj
  refine ⟨b, List.mem_of_getElem? h₂, rfl, rfl, rfl, ?_⟩
  have h := slots_bm h₂
  rwa [Nat.add_sub_cancel' h₁] at h

/-- Every map `b` of the list is a map `b` of the shape, with its slot. -/
theorem exists_bmapIdx {b : ℕ × ℕ × List ℕ × Slot} (hb : b ∈ k.bm) :
    ∃ c ∈ k.shape.bmaps, c.1 = b.1 ∧ c.2.1 = b.2.1 ∧ c.2.2.1 = b.2.2.1 ∧
      k.slots[c.2.2.2]? = some (unk b.2.2.2) := by
  obtain ⟨j, hj⟩ := exists_mem_numFrom (n := k.o₃) hb
  obtain ⟨h₁, h₂⟩ := mem_numFrom hj
  refine ⟨(b.1, b.2.1, b.2.2.1, j), List.mem_map.2 ⟨_, hj, rfl⟩, rfl, rfl, rfl, ?_⟩
  have h := slots_bm h₂
  rwa [Nat.add_sub_cancel' h₁] at h

/-- **The blocks of the shape are the listed blocks**, entry by entry, with their slots. -/
theorem forall₂_eblk {c l : ℕ} (hc : c < k.eb.length) (hl : l < (k.eb[c]'hc).length) :
    List.Forall₂ (fun y x => x.1 = y.1 ∧ x.2.1 = y.2.1 ∧ k.slots[x.2.2]? = some (unk y.2.2))
      ((k.eb[c]'hc)[l]'hl) (k.shape.eblk c l) := by
  have hc' : c < (numLLL k.o₄ k.eb).length := by rw [length_numLLL]; exact hc
  obtain ⟨m, hm⟩ := exists_numLLL_getElem k.o₄ k.eb c hc
  have hl' : l < ((numLLL k.o₄ k.eb)[c]'hc').length := by rw [hm, length_numLL]; exact hl
  obtain ⟨m', hm'⟩ := exists_numLL_getElem m (k.eb[c]'hc) l hl
  have hrow : ((numLLL k.o₄ k.eb)[c]'hc')[l]'hl' = numFrom m' ((k.eb[c]'hc)[l]'hl) := by
    simp only [hm, hm']
  have he : k.shape.eblk c l = (numFrom m' ((k.eb[c]'hc)[l]'hl)).map fun x => (x.1.1, x.1.2.1, x.2) := by
    show (((numLLL k.o₄ k.eb).map (List.map (List.map fun x => (x.1.1, x.1.2.1, x.2)))).getD c []).getD l [] = _
    have e₁ : ((numLLL k.o₄ k.eb).map (List.map (List.map fun x => (x.1.1, x.1.2.1, x.2)))).getD c [] =
        ((numLLL k.o₄ k.eb)[c]'hc').map (List.map fun x => (x.1.1, x.1.2.1, x.2)) := by
      rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hc'), List.getElem_map]
    rw [e₁, List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hl'), List.getElem_map, hrow]
  rw [he, List.forall₂_map_right_iff]
  refine (forall₂_and_mem (P := fun z => k.slots[z.2]? = some (unk z.1.2.2)) (forall₂_numFrom m' _)
    (fun z hz => ?_)).imp fun y z h => ⟨by rw [h.1], by rw [h.1], by rw [← h.1]; exact h.2⟩
  rw [← hrow] at hz
  obtain ⟨h₁, h₂⟩ := mem_numLLL (List.getElem_mem hc') (List.getElem_mem hl') hz
  have h := slots_eb h₂
  rwa [Nat.add_sub_cancel' h₁] at h

end Skel

end SymPlGH.Decision.Compile.Bal
