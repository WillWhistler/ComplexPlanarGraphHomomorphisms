module

public import SymPlGH.Paper.Standalone.MatchgateWalsh

/-!
# The Holant on a cube as a product of Boolean Holants

Lemma 27.15, the converse. Suppose that every left signature of a palette on the
cube `F_2^e` is, in the standard basis, `c_σ ∏_i φ_{i,σ}(x(i))`, a scalar times a product over
the bits `i` of Boolean tables read on the `i`-th bits of its colours, and that every right
signature is an equality. Then every variable sum factors over the bits: the value of a code is
the product of the scalars of its left vertices times the product over the bits of the Boolean
Holants of the palettes `bitPalette pal (φ i)` (`holant_map_eq_scalar_mul_prod_bits`).
The product of the scalars is itself a Boolean Holant (`scalarPalette`, pinned to zero).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Standalone

open PlanarHom.Boolean (Cube)
open SymPlGH.Statement

/-- The bit of a Boolean colour `0, 1`. -/
def finTwoBit (u : Fin 2) : Bool := decide (u = 1)

/-- The Boolean colour of a bit. -/
def bitFinTwo (b : Bool) : Fin 2 := if b then 1 else 0

@[simp] theorem finTwoBit_bitFinTwo (b : Bool) : finTwoBit (bitFinTwo b) = b := by
  cases b <;> rfl

@[simp] theorem bitFinTwo_finTwoBit (u : Fin 2) : bitFinTwo (finTwoBit u) = u := by
  fin_cases u <;> rfl

theorem bitFinTwo_injective : Function.Injective bitFinTwo := fun a b h => by
  simpa using congrArg finTwoBit h

/-- The Boolean palette of one bit: each left signature `σ` becomes the Boolean table
`φ σ`, read on the bits of its legs; each right signature becomes the Boolean equality of the
same arity. -/
def bitPalette {K F : Type} {d : ℕ} [One F] [Zero F] (pal : Palette K d)
    (φ : (σ : Signature K d) → (Fin σ.arity → Bool) → F) : Palette F 2 where
  left := pal.left.map fun σ => ⟨σ.arity, fun u => φ σ (fun j => finTwoBit (u j))⟩
  right := pal.right.map fun σ => ⟨σ.arity, fun u => if ∀ j k, u j = u k then 1 else 0⟩

/-- The Boolean palette whose Holant is the product of the scalars `c σ` of the left vertices:
every signature is pinned to the colour zero. -/
def scalarPalette {K F : Type} {d : ℕ} [One F] [Zero F] (pal : Palette K d)
    (c : Signature K d → F) : Palette F 2 where
  left := pal.left.map fun σ => ⟨σ.arity, fun u => if u = (fun _ => 0) then c σ else 0⟩
  right := pal.right.map fun σ => ⟨σ.arity, fun u => if u = (fun _ => 0) then 1 else 0⟩

section RowValues

theorem dite_true_of {p : Prop} {inst : Decidable p} (h : p) {α : Sort _} (t : p → α) (f : ¬p → α) :
    @dite α p inst t f = t h := by
  cases inst with
  | isTrue _ => rfl
  | isFalse h' => exact absurd h h'

theorem dite_false_of {p : Prop} {inst : Decidable p} (h : ¬p) {α : Sort _}
    (t : p → α) (f : ¬p → α) :
    @dite α p inst t f = f h := by
  cases inst with
  | isTrue h' => exact absurd h' h
  | isFalse _ => rfl

variable {K L : Type} {d d' e : ℕ}

theorem ite_true_of {p : Prop} {inst : Decidable p} (h : p) {α : Sort _} (t f : α) :
    @ite α p inst t f = t := by
  cases inst with
  | isTrue _ => rfl
  | isFalse h' => exact absurd h h'

theorem ite_false_of {p : Prop} {inst : Decidable p} (h : ¬p) {α : Sort _} (t f : α) :
    @ite α p inst t f = f := by
  cases inst with
  | isTrue h' => exact absurd h' h
  | isFalse _ => rfl

theorem rowValue_eq [Zero K] (side : List (Signature K d)) (a : Fin e → Fin d) (row : Row e) :
    rowValue side a row =
      if h : row.label < side.length then
        if hn : row.ports.length = side[row.label].arity then
          side[row.label].table (fun i => a (row.ports.get ⟨i.val, by rw [hn]; exact i.isLt⟩))
        else 0
      else 0 := rfl

theorem rowValue_map_mk [Zero L] (side : List (Signature K d))
    (T : (σ : Signature K d) → (Fin σ.arity → Fin d') → L) (a : Fin e → Fin d') (row : Row e) :
    rowValue (side.map fun σ => (⟨σ.arity, T σ⟩ : Signature L d')) a row =
      if h : row.label < side.length then
        if hn : row.ports.length = side[row.label].arity then
          T side[row.label] (fun i => a (row.ports.get ⟨i.val, by rw [hn]; exact i.isLt⟩))
        else 0
      else 0 := by
  rw [rowValue_eq]
  by_cases h : row.label < side.length
  · have h' : row.label < (side.map fun σ => (⟨σ.arity, T σ⟩ : Signature L d')).length := by
      simpa using h
    rw [dite_true_of h', dite_true_of h]
    have hg : (side.map fun σ => (⟨σ.arity, T σ⟩ : Signature L d'))[row.label]'h' =
        ⟨side[row.label].arity, T side[row.label]⟩ := List.getElem_map _
    have key : ∀ (M : Signature L d'), M = ⟨side[row.label].arity, T side[row.label]⟩ →
        (if hn : row.ports.length = M.arity then
          M.table (fun i => a (row.ports.get ⟨i.val, by rw [hn]; exact i.isLt⟩)) else 0) =
        (if hn : row.ports.length = side[row.label].arity then
          T side[row.label] (fun i => a (row.ports.get ⟨i.val, by rw [hn]; exact i.isLt⟩)) else 0) := by
      rintro _ rfl
      rfl
    exact key _ hg
  · have h' : ¬ row.label < (side.map fun σ => (⟨σ.arity, T σ⟩ : Signature L d')).length := by
      simpa using h
    rw [dite_false_of h', dite_false_of h]

theorem row_valid_iff (side : List (Signature K d)) (row : Row e) :
    row.Valid side ↔ ∃ h : row.label < side.length, row.ports.length = side[row.label].arity :=
  Iff.rfl

theorem row_valid_map_mk (side : List (Signature K d))
    (T : (σ : Signature K d) → (Fin σ.arity → Fin d') → L) (row : Row e) (h : row.Valid side) :
    row.Valid (side.map fun σ => (⟨σ.arity, T σ⟩ : Signature L d')) := by
  obtain ⟨hl, hn⟩ := h
  refine ⟨by simpa using hl, ?_⟩
  simpa [List.getElem_map] using hn

theorem wellFormed_map_mk {pal : Palette K d} {code : RawCode} (hw : code.WellFormed pal)
    (TL : (σ : Signature K d) → (Fin σ.arity → Fin d') → L)
    (TR : (σ : Signature K d) → (Fin σ.arity → Fin d') → L) :
    code.WellFormed (⟨pal.left.map fun σ => ⟨σ.arity, TL σ⟩,
      pal.right.map fun σ => ⟨σ.arity, TR σ⟩⟩ : Palette L d') :=
  ⟨fun row hr => row_valid_map_mk _ _ row (hw.1 row hr),
    fun row hr => row_valid_map_mk _ _ row (hw.2.1 row hr), hw.2.2.1, hw.2.2.2⟩

end RowValues

section Lists

variable {α M : Type} [CommMonoid M] {e : ℕ}

theorem list_prod_map_prod (l : List α) (h : Fin e → α → M) :
    (l.map fun r => ∏ i, h i r).prod = ∏ i, (l.map (h i)).prod := by
  induction l with
  | nil => simp
  | cons r l ih => simp [List.map_cons, List.prod_cons, ih, Finset.prod_mul_distrib]

theorem list_prod_map_mul_prod (l : List α) (g : α → M) (h : Fin e → α → M) :
    (l.map fun r => g r * ∏ i, h i r).prod = (l.map g).prod * ∏ i, (l.map (h i)).prod := by
  rw [List.prod_map_mul, list_prod_map_prod]

end Lists

/-- An assignment of cube colours to the edges, read bit by bit. -/
def bitsEquiv {d e E : ℕ} (cube : Fin d ≃ Cube e) : (Fin E → Fin d) ≃ (Fin e → Fin E → Fin 2) where
  toFun a i ε := bitFinTwo (cube (a ε) i)
  invFun B ε := cube.symm (fun i => finTwoBit (B i ε))
  left_inv a := by
    funext ε
    simp
  right_inv B := by
    funext i ε
    simp

section Factor

variable {K F : Type} [CommRing K] [CommRing F] {d e : ℕ}

omit [CommRing K] in
/-- The product of the scalars of the left vertices is the Holant of `scalarPalette`. -/
theorem holant_scalarPalette (pal : Palette K d) (c : Signature K d → F) (code : RawCode)
    (hw : code.WellFormed pal) :
    holant (scalarPalette pal c) code =
      (code.left.map fun row => rowValue (scalarPalette pal c).left (fun _ => 0) row).prod := by
  unfold holant
  rw [Finset.sum_eq_single (fun _ => (0 : Fin 2))]
  · have hright : (code.right.map fun row =>
        rowValue (scalarPalette pal c).right (fun _ => (0 : Fin 2)) row).prod = 1 := by
      apply List.prod_eq_one
      intro x hx
      obtain ⟨row, hr, rfl⟩ := List.mem_map.mp hx
      obtain ⟨hl, hn⟩ := (row_valid_iff _ _).mp (hw.2.1 row hr)
      simp only [scalarPalette]
      rw [rowValue_map_mk, dite_true_of hl, dite_true_of hn, ite_true_of rfl]
    rw [hright, mul_one]
  · intro b _ hb
    obtain ⟨ε, hε⟩ : ∃ ε, b ε ≠ 0 := by
      by_contra hne
      push Not at hne
      exact hb (funext hne)
    have hcount := hw.2.2.1 ε
    have hmem : ε ∈ sidePorts code.left := List.count_pos_iff.mp (by omega)
    obtain ⟨row, hr, hεr⟩ := List.mem_flatMap.mp hmem
    obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp hεr
    obtain ⟨hl, hn⟩ := (row_valid_iff _ _).mp (hw.1 row hr)
    have hzero : rowValue (scalarPalette pal c).left b row = 0 := by
      simp only [scalarPalette]
      rw [rowValue_map_mk, dite_true_of hl, dite_true_of hn]
      rw [ite_false_of]
      intro hfun
      have := congrFun hfun ⟨idx.val, by rw [← hn]; exact idx.isLt⟩
      apply hε
      rw [← hidx]
      exact this
    rw [List.prod_eq_zero (List.mem_map.mpr ⟨row, hr, hzero⟩), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **The bitwise factorization of the Holant** (Cycles, the converse): with left signatures
`ι σ(x) = c σ ∏_i φ_i σ (x(i))` and right equalities, the value of every well-formed code is the
Holant of `scalarPalette` times the product over the bits of the Boolean Holants. -/
theorem holant_map_eq_scalar_mul_prod_bits (ι : K →+* F) (pal : Palette K d)
    (cube : Fin d ≃ Cube e) (c : Signature K d → F)
    (φ : Fin e → (σ : Signature K d) → (Fin σ.arity → Bool) → F)
    (hleft : ∀ σ ∈ pal.left, ∀ x : Fin σ.arity → Fin d,
      ι (σ.table x) = c σ * ∏ i, φ i σ (fun j => cube (x j) i))
    (hright : ∀ σ ∈ pal.right, IsEqualitySignature σ) (code : RawCode)
    (hw : code.WellFormed pal) :
    ι (holant pal code) =
      holant (scalarPalette pal c) code * ∏ i, holant (bitPalette pal (φ i)) code := by
  let S0 := (code.left.map fun row => rowValue (scalarPalette pal c).left (fun _ => 0) row).prod
  let LB : Fin e → (Fin code.edgeCount → Fin 2) → F := fun i b =>
    (code.left.map (rowValue (bitPalette pal (φ i)).left b)).prod
  let RB : Fin e → (Fin code.edgeCount → Fin 2) → F := fun i b =>
    (code.right.map (rowValue (bitPalette pal (φ i)).right b)).prod
  have hrowL (a : Fin code.edgeCount → Fin d) (row : Row code.edgeCount) (hr : row ∈ code.left) :
      ι (rowValue pal.left a row) =
        rowValue (scalarPalette pal c).left (fun _ => 0) row *
          ∏ i, rowValue (bitPalette pal (φ i)).left (bitsEquiv cube a i) row := by
    obtain ⟨hl, hn⟩ := (row_valid_iff _ _).mp (hw.1 row hr)
    simp only [scalarPalette, bitPalette]
    simp only [rowValue_map_mk, rowValue_eq pal.left, dite_true_of hl, dite_true_of hn]
    rw [hleft _ (List.getElem_mem hl)]
    simp [bitsEquiv]
  have hrowR (a : Fin code.edgeCount → Fin d) (row : Row code.edgeCount) (hr : row ∈ code.right) :
      ι (rowValue pal.right a row) =
        ∏ i, rowValue (bitPalette pal (φ i)).right (bitsEquiv cube a i) row := by
    obtain ⟨hl, hn⟩ := (row_valid_iff _ _).mp (hw.2.1 row hr)
    simp only [bitPalette]
    simp only [rowValue_map_mk, rowValue_eq pal.right, dite_true_of hl, dite_true_of hn]
    rw [hright _ (List.getElem_mem hl), Finset.prod_boole]
    have hiff : (∀ j k : Fin pal.right[row.label].arity,
        a (row.ports.get ⟨j.val, by rw [hn]; exact j.isLt⟩) =
          a (row.ports.get ⟨k.val, by rw [hn]; exact k.isLt⟩)) ↔
        ∀ i ∈ Finset.univ, ∀ j k : Fin pal.right[row.label].arity,
          bitsEquiv cube a i (row.ports.get ⟨j.val, by rw [hn]; exact j.isLt⟩) =
            bitsEquiv cube a i (row.ports.get ⟨k.val, by rw [hn]; exact k.isLt⟩) := by
      simp only [bitsEquiv, Equiv.coe_fn_mk, Finset.mem_univ, true_implies]
      constructor
      · intro h i j k
        rw [h j k]
      · intro h j k
        apply cube.injective
        funext i
        exact bitFinTwo_injective (h i j k)
    by_cases hall : ∀ j k : Fin pal.right[row.label].arity,
        a (row.ports.get ⟨j.val, by rw [hn]; exact j.isLt⟩) =
          a (row.ports.get ⟨k.val, by rw [hn]; exact k.isLt⟩)
    · rw [ite_true_of hall, ite_true_of (hiff.mp hall), map_one]
    · rw [ite_false_of hall, ite_false_of (fun h => hall (hiff.mpr h)), map_zero]
  have hterm (a : Fin code.edgeCount → Fin d) :
      ι ((code.left.map (rowValue pal.left a)).prod * (code.right.map (rowValue pal.right a)).prod)
        = S0 * ∏ i, (LB i (bitsEquiv cube a i) * RB i (bitsEquiv cube a i)) := by
    rw [map_mul, map_list_prod, map_list_prod, List.map_map, List.map_map]
    rw [List.map_congr_left (f := ⇑ι ∘ rowValue pal.left a) (fun row hr => hrowL a row hr),
      List.map_congr_left (f := ⇑ι ∘ rowValue pal.right a) (fun row hr => hrowR a row hr)]
    rw [list_prod_map_mul_prod, list_prod_map_prod, Finset.prod_mul_distrib, mul_assoc]
  have hS : holant (scalarPalette pal c) code = S0 := holant_scalarPalette pal c code hw
  have hL : ι (holant pal code) =
      ∑ a, S0 * ∏ i, (LB i (bitsEquiv cube a i) * RB i (bitsEquiv cube a i)) := by
    unfold holant
    rw [map_sum]
    exact Finset.sum_congr rfl fun a _ => hterm a
  rw [hL, hS, ← Finset.mul_sum]
  congr 1
  unfold holant
  rw [Fintype.prod_sum (fun i b => LB i b * RB i b)]
  exact Fintype.sum_equiv (bitsEquiv cube) _ _ (fun _ => rfl)

end Factor

end SymPlGH.Paper.Standalone
