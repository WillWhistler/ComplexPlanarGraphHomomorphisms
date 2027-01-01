module

public import Mathlib

/-!
# The layout of the list of the fold over the discs (proof of Lemma 14.36)

The list of the fold of the support of the table of `D⁺` has its members at fixed indices, in the order of the proof
of Lemma 14.36:

* index `0`: the set `Inv`;
* the first part (`segLab`), from index `1`: for every label key `k` of the context, in the order of the list
  `labKeys x`, and every value `v < r`, the set of the tuples of `Inv` at which the map of `k` takes the value `v`, at
  `labIdx r x i v = 1 + i * r + v` for the key at position `i`;
* the second part (`segCls`), from `clsBase r x = 1 + (labKeys x).length * r`: for every key `(Y, a, ς, ω, ℋ)` in the
  order of `clsKeys x` (the nodes of the program bottom-up, so that the rules of a node name only keys of its arms), the
  set `S_{Y,a,ς,ω,ℋ}`, at `clsIdx r x i = clsBase r x + i`;
* the third part (`segDisc`), from `discBase r x = clsBase r x + (clsKeys x).length`: for every disc and station
  `(Δ, ω)` in the order of `discKeys x` (the discs from the innermost outwards), the set `R_{Δ,ω}` at
  `discIdx r x i = discBase r x + i * (nDir + 1)`, then its direction classes at `dirIdx r x i c = discIdx r x i + 1 + c`
  for the direction codes `c < nDir`;
* the root: the set of the root at the base point is `R` at the position `rootPos x` of `discKeys x`, at
  `rootIdx r x`.

The labels of the fold are the maps of the first part at the even indices (`labMap x ℓ` at `2 ℓ`, where the label key
`k` reads `labMap x (labCode k)`: the name `ν_Y` of a letter at an occurrence, the bijections `a_o`, `b₁`, `b₂`, `b`,
the local labels of a local tensor, the pattern of the port of a disc) and the directions at the odd indices
(`dirMap x i` at `2 i + 1`, the direction of `val_Δ(z, ω)` of the disc key at position `i`). `layoutRel` is the family
of the relations of the members at their indices, with `layoutRel_zero`, `layoutRel_lab`, `layoutRel_cls`,
`layoutRel_disc` and `layoutRel_dir` at each kind of index.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

/-- **The layout of the list of the fold over the discs** at the contexts: the keys of the three parts of every
context in their order, the label index of every label key, the number of direction codes and the position of the
root among the keys of the discs. -/
structure PlusFoldLayout (Context : Type) where
  LabKey : Type
  ClsKey : Type
  DiscKey : Type
  labKeys : Context → List LabKey
  clsKeys : Context → List ClsKey
  discKeys : Context → List DiscKey
  labCode : LabKey → ℕ
  nDir : ℕ
  rootPos : Context → ℕ

namespace PlusFoldLayout

variable {Context : Type} (Ly : PlusFoldLayout Context) (r : ℕ)

/-- The index of the set of the value `v` of the map of the label key at position `i`. -/
def labIdx (x : Context) (i v : ℕ) : ℕ := (Ly.labKeys x).length * 0 + 1 + i * r + v

/-- The index at which the second part starts. -/
def clsBase (x : Context) : ℕ := 1 + (Ly.labKeys x).length * r

/-- The index of the set of the key at position `i` of the second part. -/
def clsIdx (x : Context) (i : ℕ) : ℕ := Ly.clsBase r x + i

/-- The index at which the third part starts. -/
def discBase (x : Context) : ℕ := Ly.clsBase r x + (Ly.clsKeys x).length

/-- The index of the set `R_{Δ,ω}` of the disc key at position `i`. -/
def discIdx (x : Context) (i : ℕ) : ℕ := Ly.discBase r x + i * (Ly.nDir + 1)

/-- The index of the direction class `c` of the disc key at position `i`. -/
def dirIdx (x : Context) (i c : ℕ) : ℕ := Ly.discIdx r x i + 1 + c

/-- The index after the third part. -/
def discEnd (x : Context) : ℕ := Ly.discBase r x + (Ly.discKeys x).length * (Ly.nDir + 1)

/-- The index of the set of the root at the base point. -/
def rootIdx (x : Context) : ℕ := Ly.discIdx r x (Ly.rootPos x)

variable {arity : Context → ℕ} {d : ℕ}

/-- **The labels of the fold**: the maps of the first part at the even indices, the directions of the discs at the
odd indices. -/
def layoutLab (labMap : (x : Context) → ℕ → (Fin (arity x) → Fin d) → Fin r)
    (dirMap : (x : Context) → ℕ → (Fin (arity x) → Fin d) → Fin r) (x : Context) (ℓ : ℕ) :
    (Fin (arity x) → Fin d) → Fin r :=
  if ℓ % 2 = 0 then labMap x (ℓ / 2) else dirMap x (ℓ / 2)

/-- **The relations of the members of the list at their indices**, from `Inv`, the maps of the first part, the sets of
the second part, the sets `R` of the third part and the directions. -/
def layoutRel (dom : (x : Context) → (Fin (arity x) → Fin d) → Prop)
    (labMap : (x : Context) → ℕ → (Fin (arity x) → Fin d) → Fin r)
    (clsSet : (x : Context) → Ly.ClsKey → (Fin (arity x) → Fin d) → Prop)
    (discSet : (x : Context) → Ly.DiscKey → (Fin (arity x) → Fin d) → Prop)
    (dirMap : (x : Context) → ℕ → (Fin (arity x) → Fin d) → Fin r) (x : Context) (j : ℕ) :
    (Fin (arity x) → Fin d) → Prop := fun z =>
  if j = 0 then dom x z
  else if j < Ly.clsBase r x then
    ∃ k ∈ (Ly.labKeys x)[(j - 1) / r]?, dom x z ∧ (labMap x (Ly.labCode k) z : ℕ) = (j - 1) % r
  else if j < Ly.discBase r x then
    ∃ k ∈ (Ly.clsKeys x)[j - Ly.clsBase r x]?, clsSet x k z
  else if j < Ly.discEnd r x then
    ∃ k ∈ (Ly.discKeys x)[(j - Ly.discBase r x) / (Ly.nDir + 1)]?,
      discSet x k z ∧ ((j - Ly.discBase r x) % (Ly.nDir + 1) = 0 ∨
        (dirMap x ((j - Ly.discBase r x) / (Ly.nDir + 1)) z : ℕ) + 1 = (j - Ly.discBase r x) % (Ly.nDir + 1))
  else False

variable {dom : (x : Context) → (Fin (arity x) → Fin d) → Prop}
  {labMap : (x : Context) → ℕ → (Fin (arity x) → Fin d) → Fin r}
  {clsSet : (x : Context) → Ly.ClsKey → (Fin (arity x) → Fin d) → Prop}
  {discSet : (x : Context) → Ly.DiscKey → (Fin (arity x) → Fin d) → Prop}
  {dirMap : (x : Context) → ℕ → (Fin (arity x) → Fin d) → Fin r}

theorem layoutRel_zero (x : Context) : Ly.layoutRel r dom labMap clsSet discSet dirMap x 0 = dom x := by
  funext z
  simp [layoutRel]

theorem layoutRel_lab (hr : 0 < r) (x : Context) {i : ℕ} (hi : i < (Ly.labKeys x).length) {v : ℕ} (hv : v < r) :
    Ly.layoutRel r dom labMap clsSet discSet dirMap x (Ly.labIdx r x i v) =
      fun z => dom x z ∧ (labMap x (Ly.labCode (Ly.labKeys x)[i]) z : ℕ) = v := by
  funext z
  have h1 : Ly.labIdx r x i v ≠ 0 := by simp only [labIdx, Nat.mul_zero, Nat.zero_add]; omega
  have h2 : Ly.labIdx r x i v < Ly.clsBase r x := by
    simp only [labIdx, clsBase, Nat.mul_zero, Nat.zero_add]
    have : i * r + v < (Ly.labKeys x).length * r := by
      calc i * r + v < i * r + r := by omega
        _ = (i + 1) * r := by ring
        _ ≤ (Ly.labKeys x).length * r := Nat.mul_le_mul_right _ hi
    omega
  have e : Ly.labIdx r x i v - 1 = v + r * i := by simp only [labIdx, Nat.mul_zero, Nat.zero_add]; rw [Nat.mul_comm]; omega
  have h3 : (Ly.labIdx r x i v - 1) / r = i := by
    rw [e, Nat.add_mul_div_left _ _ hr, Nat.div_eq_of_lt hv]
    omega
  have h4 : (Ly.labIdx r x i v - 1) % r = v := by
    rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv]
  simp only [layoutRel, h1, h2, ↓reduceIte, h3, h4, List.getElem?_eq_getElem hi, Option.mem_def,
    Option.some.injEq, exists_eq_left']

theorem layoutRel_cls (x : Context) {i : ℕ} (hi : i < (Ly.clsKeys x).length) :
    Ly.layoutRel r dom labMap clsSet discSet dirMap x (Ly.clsIdx r x i) = clsSet x (Ly.clsKeys x)[i] := by
  funext z
  have h1 : Ly.clsIdx r x i ≠ 0 := by unfold clsIdx clsBase; omega
  have h2 : ¬ Ly.clsIdx r x i < Ly.clsBase r x := by unfold clsIdx; omega
  have h3 : Ly.clsIdx r x i < Ly.discBase r x := by unfold clsIdx discBase; omega
  have h4 : Ly.clsIdx r x i - Ly.clsBase r x = i := by unfold clsIdx; omega
  simp only [layoutRel, h1, h2, h3, ↓reduceIte, h4, List.getElem?_eq_getElem hi, Option.mem_def,
    Option.some.injEq, exists_eq_left']

theorem layoutRel_disc (x : Context) {i : ℕ} (hi : i < (Ly.discKeys x).length) :
    Ly.layoutRel r dom labMap clsSet discSet dirMap x (Ly.discIdx r x i) = discSet x (Ly.discKeys x)[i] := by
  funext z
  have hb : 1 ≤ Ly.clsBase r x := by unfold clsBase; omega
  have hb' : Ly.clsBase r x ≤ Ly.discBase r x := by unfold discBase; omega
  have h1 : Ly.discIdx r x i ≠ 0 := by unfold discIdx; omega
  have h2 : ¬ Ly.discIdx r x i < Ly.clsBase r x := by unfold discIdx; omega
  have h3 : ¬ Ly.discIdx r x i < Ly.discBase r x := by unfold discIdx; omega
  have h4 : Ly.discIdx r x i < Ly.discEnd r x := by
    unfold discIdx discEnd
    have : i * (Ly.nDir + 1) < (Ly.discKeys x).length * (Ly.nDir + 1) :=
      Nat.mul_lt_mul_of_pos_right hi (Nat.succ_pos _)
    omega
  have h5 : Ly.discIdx r x i - Ly.discBase r x = i * (Ly.nDir + 1) := by unfold discIdx; omega
  simp only [layoutRel, h1, h2, h3, h4, ↓reduceIte, h5, Nat.mul_div_cancel _ (Nat.succ_pos _),
    Nat.mul_mod_left, List.getElem?_eq_getElem hi, Option.mem_def, Option.some.injEq, exists_eq_left', true_or,
    and_true]

theorem layoutRel_dir (x : Context) {i : ℕ} (hi : i < (Ly.discKeys x).length) {c : ℕ} (hc : c < Ly.nDir) :
    Ly.layoutRel r dom labMap clsSet discSet dirMap x (Ly.dirIdx r x i c) =
      fun z => discSet x (Ly.discKeys x)[i] z ∧ (dirMap x i z : ℕ) = c := by
  funext z
  have hb : 1 ≤ Ly.clsBase r x := by unfold clsBase; omega
  have hb' : Ly.clsBase r x ≤ Ly.discBase r x := by unfold discBase; omega
  have h1 : Ly.dirIdx r x i c ≠ 0 := by unfold dirIdx; omega
  have h2 : ¬ Ly.dirIdx r x i c < Ly.clsBase r x := by unfold dirIdx discIdx; omega
  have h3 : ¬ Ly.dirIdx r x i c < Ly.discBase r x := by unfold dirIdx discIdx; omega
  have h4 : Ly.dirIdx r x i c < Ly.discEnd r x := by
    unfold dirIdx discIdx discEnd
    have : (i + 1) * (Ly.nDir + 1) ≤ (Ly.discKeys x).length * (Ly.nDir + 1) := Nat.mul_le_mul_right _ hi
    have e : (i + 1) * (Ly.nDir + 1) = i * (Ly.nDir + 1) + (Ly.nDir + 1) := by ring
    omega
  have h5 : Ly.dirIdx r x i c - Ly.discBase r x = (c + 1) + (Ly.nDir + 1) * i := by
    unfold dirIdx discIdx; rw [Nat.mul_comm]; omega
  have h6 : ((c + 1) + (Ly.nDir + 1) * i) / (Ly.nDir + 1) = i := by
    rw [Nat.add_mul_div_left _ _ (Nat.succ_pos _), Nat.div_eq_of_lt (by omega)]
    omega
  have h7 : ((c + 1) + (Ly.nDir + 1) * i) % (Ly.nDir + 1) = c + 1 := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  simp only [layoutRel, h1, h2, h3, h4, ↓reduceIte, h5, h6, h7, List.getElem?_eq_getElem hi, Option.mem_def,
    Option.some.injEq, exists_eq_left']
  apply propext
  constructor
  · rintro ⟨hd, h | h⟩
    · omega
    · exact ⟨hd, by omega⟩
  · rintro ⟨hd, h⟩
    exact ⟨hd, Or.inr (by omega)⟩

end PlusFoldLayout

end SymPlGH.Paper.Section14Record
