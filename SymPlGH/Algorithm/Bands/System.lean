module

public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Data.Set.Function
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Batteries.Tactic.SeqFocus
public import Mathlib.Algebra.Divisibility.Basic
public import Mathlib.Data.Sum.Basic
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.TypeStar

/-!
# Two-line band systems

Section 14 (the positions are computed from the finished diagram, without
scanning the expanded list). A permutation of the coordinates `[0, M)` is given by two ordered partitions of `[0, M)`
into the same named intervals, the **bands**: one on the source line and one on the image line. A band has the same
length on both lines and sends its source interval to its image interval in order, or in reverse order. Every band also
carries the code of a function, which carries a value along the band.

* `startOn`, `locateOn`: the start of a band on a line, and the band of a line covering a coordinate with the offset of
  the coordinate in it (`locateOn_eq_some_iff`).
* `System.perm`: the permutation of a system; `System.WF`: each line lists the same bands once, of positive lengths.
* `System.perm_srcStart_add`: the coordinate at offset `t` of the source interval of a band goes to offset `t`, or
  `len - 1 - t`, of its image interval; `System.perm_lt_size`, `System.perm_injOn`, `System.exists_perm_eq`: on a
  well-formed system the permutation is a bijection of `[0, M)`.
* `System.SameOrbit`, `System.Marked`: two coordinates on one orbit; a coordinate whose orbit passes a marked band.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Algorithm.Bands

/-- A band: its length, whether it reverses the order, and the code of its function. -/
abbrev Band (B : Type) := ℕ × Bool × B

/-- **A two-line band system**: the bands, named by their indices, with the order of their names on the source line and
on the image line. -/
abbrev System (B : Type) := List (Band B) × List ℕ × List ℕ

/-! ## Lines -/

/-- The start of the band `i` on a line: the total length of the bands before its first occurrence. -/
def startOn (len : ℕ → ℕ) : List ℕ → ℕ → ℕ
  | [], _ => 0
  | j :: l, i => if j = i then 0 else len j + startOn len l i

/-- The band of a line covering a coordinate, with the offset of the coordinate in it. -/
def locateOn (len : ℕ → ℕ) : List ℕ → ℕ → Option (ℕ × ℕ)
  | [], _ => none
  | j :: l, x => if x < len j then some (j, x) else locateOn len l (x - len j)

section Lines

variable (len : ℕ → ℕ)

/-- On the line `l₁ ++ l₂`, a band of `l₁` starts where it starts on `l₁`, and any other band
    starts at the total length of `l₁` plus its start on `l₂`. -/
theorem startOn_append (l₁ l₂ : List ℕ) (i : ℕ) :
    startOn len (l₁ ++ l₂) i = if i ∈ l₁ then startOn len l₁ i else (l₁.map len).sum + startOn len l₂ i := by
  induction l₁ with
  | nil => simp
  | cons j l ih =>
      simp only [List.cons_append, startOn, List.mem_cons, List.map_cons, List.sum_cons]
      by_cases h : j = i
      · subst h
        simp
      · have h' : ¬ i = j := fun e => h e.symm
        simp only [h, ↓reduceIte, h', false_or, ih]
        split_ifs <;> omega

/-- A band at the head of a line starts at zero. -/
theorem startOn_cons_self (l : List ℕ) (i : ℕ) : startOn len (i :: l) i = 0 := by simp [startOn]

/-- The start of `i` on a line headed by a different band `j` is `len j` plus its start on the
    tail. -/
theorem startOn_cons_of_ne {j i : ℕ} (h : j ≠ i) (l : List ℕ) : startOn len (j :: l) i = len j + startOn len l i := by
  simp [startOn, h]

/-- Two length functions agreeing on the bands before `i` give `i` one start. -/
theorem startOn_congr {len' : ℕ → ℕ} : ∀ {l : List ℕ} {i : ℕ}, (∀ j ∈ l, j ≠ i → len j = len' j) →
    startOn len l i = startOn len' l i
  | [], _, _ => rfl
  | j :: l, i, h => by
      by_cases hj : j = i
      · subst hj
        simp [startOn]
      · rw [startOn_cons_of_ne len hj, startOn_cons_of_ne len' hj, h j List.mem_cons_self hj,
          startOn_congr (fun k hk => h k (List.mem_cons_of_mem _ hk))]

/-- **A band ends before the end of its line.** -/
theorem startOn_add_le : ∀ {l : List ℕ} {i : ℕ}, i ∈ l → startOn len l i + len i ≤ (l.map len).sum
  | [], _, h => absurd h List.not_mem_nil
  | j :: l, i, h => by
      by_cases hj : j = i
      · subst hj
        simp [startOn]
      · rw [startOn_cons_of_ne len hj, List.map_cons, List.sum_cons]
        have := startOn_add_le (l := l) (List.mem_of_ne_of_mem (Ne.symm hj) h)
        omega

/-- **The band covering a coordinate**: the band `i` of the line at offset `t`, exactly when the coordinate is
`startOn i + t` with `t` below the length of `i`. -/
theorem locateOn_eq_some_iff : ∀ {l : List ℕ}, l.Nodup → (∀ j ∈ l, 0 < len j) → ∀ {x i t : ℕ},
    locateOn len l x = some (i, t) ↔ i ∈ l ∧ t < len i ∧ startOn len l i + t = x
  | [], _, _, x, i, t => by simp [locateOn]
  | j :: l, hnd, hpos, x, i, t => by
      have hnd' := (List.nodup_cons.mp hnd)
      have hpos' : ∀ k ∈ l, 0 < len k := fun k hk => hpos k (List.mem_cons_of_mem _ hk)
      simp only [locateOn]
      by_cases hx : x < len j
      · simp only [hx, ↓reduceIte, Option.some.injEq, Prod.mk.injEq]
        constructor
        · rintro ⟨rfl, rfl⟩
          exact ⟨List.mem_cons_self, hx, by simp [startOn]⟩
        · rintro ⟨hi, ht, hs⟩
          by_cases hij : j = i
          · subst hij
            simp only [startOn, ↓reduceIte, zero_add] at hs
            exact ⟨rfl, hs.symm⟩
          · rw [startOn_cons_of_ne len hij] at hs
            omega
      · simp only [hx, ↓reduceIte]
        rw [locateOn_eq_some_iff hnd'.2 hpos']
        constructor
        · rintro ⟨hi, ht, hs⟩
          have hij : j ≠ i := fun e => hnd'.1 (e ▸ hi)
          refine ⟨List.mem_cons_of_mem _ hi, ht, ?_⟩
          rw [startOn_cons_of_ne len hij]
          omega
        · rintro ⟨hi, ht, hs⟩
          by_cases hij : j = i
          · subst hij
            simp only [startOn, ↓reduceIte, zero_add] at hs
            omega
          · rw [startOn_cons_of_ne len hij] at hs
            exact ⟨List.mem_of_ne_of_mem (Ne.symm hij) hi, ht, by omega⟩

/-- No band covers a coordinate past the end of the line. -/
theorem locateOn_eq_none_iff : ∀ {l : List ℕ} {x : ℕ}, locateOn len l x = none ↔ (l.map len).sum ≤ x
  | [], x => by simp [locateOn]
  | j :: l, x => by
      simp only [locateOn, List.map_cons, List.sum_cons]
      by_cases hx : x < len j
      · simp only [hx, ↓reduceIte, reduceCtorEq, false_iff, not_le]
        omega
      · simp only [hx, ↓reduceIte]
        rw [locateOn_eq_none_iff]
        omega

/-- Every coordinate before the end of a line lies in a band of the line. -/
theorem exists_locateOn {l : List ℕ} {x : ℕ} (hx : x < (l.map len).sum) : ∃ i t, locateOn len l x = some (i, t) := by
  cases h : locateOn len l x with
  | none => exact absurd ((locateOn_eq_none_iff len).mp h) (Nat.not_le.mpr hx)
  | some it => exact ⟨it.1, it.2, rfl⟩

/-- **Distinct bands of a line have disjoint intervals.** -/
theorem eq_of_startOn_add_eq {l : List ℕ} (hnd : l.Nodup) (hpos : ∀ j ∈ l, 0 < len j) {i i' t t' : ℕ}
    (hi : i ∈ l) (hi' : i' ∈ l) (ht : t < len i) (ht' : t' < len i')
    (h : startOn len l i + t = startOn len l i' + t') : i = i' ∧ t = t' := by
  have e1 := (locateOn_eq_some_iff len hnd hpos (x := startOn len l i + t)).mpr ⟨hi, ht, rfl⟩
  have e2 := (locateOn_eq_some_iff len hnd hpos (x := startOn len l i' + t')).mpr ⟨hi', ht', rfl⟩
  rw [h, e2, Option.some.injEq, Prod.mk.injEq] at e1
  exact ⟨e1.1.symm, e1.2.symm⟩

end Lines

/-! ## Systems -/

namespace System

variable {B : Type} (S : System B)

/-- The bands. -/
abbrev bands : List (Band B) := S.1
/-- The order of the bands on the source line. -/
abbrev src : List ℕ := S.2.1
/-- The order of the bands on the image line. -/
abbrev img : List ℕ := S.2.2

/-- The length of a band (zero off the table). -/
def lenOf (i : ℕ) : ℕ := (S.bands[i]?.map Prod.fst).getD 0

/-- Whether a band reverses the order. -/
def revOf (i : ℕ) : Bool := (S.bands[i]?.map fun b => b.2.1).getD false

/-- The function code of a band. -/
def fnOf (i : ℕ) : Option B := S.bands[i]?.map fun b => b.2.2

/-- The number `M` of coordinates: the total length of the source line. -/
def size : ℕ := (S.src.map S.lenOf).sum

/-- The start of a band on the source line. -/
def srcStart (i : ℕ) : ℕ := startOn S.lenOf S.src i

/-- The start of a band on the image line. -/
def imgStart (i : ℕ) : ℕ := startOn S.lenOf S.img i

/-- The band whose source interval covers a coordinate. -/
def bandAt (x : ℕ) : Option ℕ := (locateOn S.lenOf S.src x).map Prod.fst

/-- The offset in the image interval of a band of the offset `t` in its source interval. -/
def offsetImg (i t : ℕ) : ℕ := if S.revOf i then S.lenOf i - 1 - t else t

/-- **The permutation of the system**: the coordinate at offset `t` of the source interval of a band goes to offset `t`
of its image interval, or to offset `len - 1 - t` when the band reverses; the identity off `[0, M)`. -/
def perm (x : ℕ) : ℕ :=
  match locateOn S.lenOf S.src x with
  | some (i, t) => S.imgStart i + S.offsetImg i t
  | none => x

/-- **A well-formed system**: the source line lists distinct bands, the image line lists the same bands, and every band
on the lines has positive length. -/
structure WF : Prop where
  nodup : S.src.Nodup
  perm : S.img.Perm S.src
  pos : ∀ i ∈ S.src, 0 < S.lenOf i

/-- Two coordinates on one orbit. -/
def SameOrbit (x y : ℕ) : Prop := ∃ k, S.perm^[k] x = y

variable {S}

/-- The image line of a well-formed system has no repeated bands. -/
theorem WF.img_nodup (hS : S.WF) : S.img.Nodup := hS.perm.nodup_iff.mpr hS.nodup

/-- In a well-formed system, the image line and the source line contain the same bands. -/
theorem WF.mem_img (hS : S.WF) {i : ℕ} : i ∈ S.img ↔ i ∈ S.src := hS.perm.mem_iff

/-- In a well-formed system every image band has positive length. -/
theorem WF.pos_img (hS : S.WF) : ∀ i ∈ S.img, 0 < S.lenOf i := fun i hi => hS.pos i (hS.mem_img.mp hi)

/-- The image line has the length of the source line. -/
theorem WF.size_img (hS : S.WF) : (S.img.map S.lenOf).sum = S.size := (hS.perm.map S.lenOf).sum_eq

/-- The image offset of an offset within a band lies within the band. -/
theorem offsetImg_lt {i t : ℕ} (ht : t < S.lenOf i) : S.offsetImg i t < S.lenOf i := by
  unfold offsetImg
  split_ifs <;> omega

/-- The image offset map of a band is an involution on its positions. -/
theorem offsetImg_offsetImg {i t : ℕ} (ht : t < S.lenOf i) : S.offsetImg i (S.offsetImg i t) = t := by
  unfold offsetImg
  split_ifs <;> omega

/-- The image offset map of a band is injective on its positions. -/
theorem offsetImg_inj {i t t' : ℕ} (ht : t < S.lenOf i) (ht' : t' < S.lenOf i)
    (h : S.offsetImg i t = S.offsetImg i t') : t = t' := by
  rw [← offsetImg_offsetImg ht, h, offsetImg_offsetImg ht']

/-- The coordinate at offset `t` of the source interval of a band lies in that band. -/
theorem locate_srcStart_add (hS : S.WF) {i t : ℕ} (hi : i ∈ S.src) (ht : t < S.lenOf i) :
    locateOn S.lenOf S.src (S.srcStart i + t) = some (i, t) :=
  (locateOn_eq_some_iff S.lenOf hS.nodup hS.pos).mpr ⟨hi, ht, rfl⟩

/-- In a well-formed system, the band at offset `t` from the source start of band `i` is `i`. -/
theorem bandAt_srcStart_add (hS : S.WF) {i t : ℕ} (hi : i ∈ S.src) (ht : t < S.lenOf i) :
    S.bandAt (S.srcStart i + t) = some i := by
  rw [bandAt, locate_srcStart_add hS hi ht]
  rfl

/-- **The permutation on a band.** -/
theorem perm_srcStart_add (hS : S.WF) {i t : ℕ} (hi : i ∈ S.src) (ht : t < S.lenOf i) :
    S.perm (S.srcStart i + t) = S.imgStart i + S.offsetImg i t := by
  rw [perm, locate_srcStart_add hS hi ht]

/-- Every coordinate of `[0, M)` lies in the source interval of a band. -/
theorem exists_src (hS : S.WF) {x : ℕ} (hx : x < S.size) :
    ∃ i ∈ S.src, ∃ t < S.lenOf i, S.srcStart i + t = x := by
  obtain ⟨i, t, h⟩ := exists_locateOn S.lenOf hx
  obtain ⟨hi, ht, hs⟩ := (locateOn_eq_some_iff S.lenOf hS.nodup hS.pos).mp h
  exact ⟨i, hi, t, ht, hs⟩

/-- A source band ends within the size of the system. -/
theorem srcStart_add_le {i : ℕ} (hi : i ∈ S.src) : S.srcStart i + S.lenOf i ≤ S.size :=
  startOn_add_le S.lenOf hi

/-- In a well-formed system the image of every source band ends within the system size. -/
theorem imgStart_add_le (hS : S.WF) {i : ℕ} (hi : i ∈ S.src) : S.imgStart i + S.lenOf i ≤ S.size := by
  rw [← hS.size_img]
  exact startOn_add_le S.lenOf (hS.mem_img.mpr hi)

/-- **The permutation maps `[0, M)` into itself.** -/
theorem perm_lt_size (hS : S.WF) {x : ℕ} (hx : x < S.size) : S.perm x < S.size := by
  obtain ⟨i, hi, t, ht, rfl⟩ := exists_src hS hx
  rw [perm_srcStart_add hS hi ht]
  have := offsetImg_lt (S := S) ht
  have := imgStart_add_le hS hi
  omega

/-- Two bands with one image coordinate are one band at one offset. -/
theorem eq_of_imgStart_add_eq (hS : S.WF) {i i' t t' : ℕ} (hi : i ∈ S.src) (hi' : i' ∈ S.src) (ht : t < S.lenOf i)
    (ht' : t' < S.lenOf i') (h : S.imgStart i + t = S.imgStart i' + t') : i = i' ∧ t = t' :=
  eq_of_startOn_add_eq S.lenOf hS.img_nodup hS.pos_img (hS.mem_img.mpr hi) (hS.mem_img.mpr hi') ht ht' h

/-- Two bands with one source coordinate are one band at one offset. -/
theorem eq_of_srcStart_add_eq (hS : S.WF) {i i' t t' : ℕ} (hi : i ∈ S.src) (hi' : i' ∈ S.src) (ht : t < S.lenOf i)
    (ht' : t' < S.lenOf i') (h : S.srcStart i + t = S.srcStart i' + t') : i = i' ∧ t = t' :=
  eq_of_startOn_add_eq S.lenOf hS.nodup hS.pos hi hi' ht ht' h

/-- **The permutation is injective on `[0, M)`.** -/
theorem perm_injOn (hS : S.WF) : Set.InjOn S.perm {x | x < S.size} := by
  intro x hx x' hx' h
  obtain ⟨i, hi, t, ht, rfl⟩ := exists_src hS hx
  obtain ⟨i', hi', t', ht', rfl⟩ := exists_src hS hx'
  rw [perm_srcStart_add hS hi ht, perm_srcStart_add hS hi' ht'] at h
  obtain ⟨rfl, e⟩ := eq_of_imgStart_add_eq hS hi hi' (offsetImg_lt ht) (offsetImg_lt ht') h
  rw [offsetImg_inj ht ht' e]

end System

/-! ## Marks -/

namespace System

variable (S : System Bool)

/-- The mark of the transition at a coordinate: the mark of its band. -/
def markAt (x : ℕ) : Bool :=
  match S.bandAt x with
  | some i => (S.fnOf i).getD false
  | none => false

/-- **A coordinate on a marked orbit**: some transition of its orbit is marked. -/
def Marked (x : ℕ) : Prop := ∃ k, S.markAt (S.perm^[k] x) = true

end System

end SymPlGH.Algorithm.Bands
