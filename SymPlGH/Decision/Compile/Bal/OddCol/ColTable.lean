module

public import SymPlGH.Decision.Compile.Bal.OddCol.FlatBend

/-!
# The column table of the odd branch at the realization

Section 43 with Section 44. At the inputs of the odd column supply
(`OddColumnInputs`) and a table of columns at the realization (`OddColumnInputs.RealTable`), with the carriers among
the letters of balanced data (`CarrierLetters`), the flat columns of the representatives, preceded by the zero column
of the empty word, form a column table of the odd branch in the flat reading of the balanced data (`flatTab`):

* the terms of a row are the flat readings of the realized maps from the representatives (`leafTerm`, `joinT`,
  `bendT`), and their values are the flat columns of the rows (`readMap_flat`);
* the empty row and the leaf rows sum the columns of the leaves of a group to the flat column of the encoded literal
  state of the group (`rowT_sum`; Theorem 43.9: their columns sum to `j(σ)`);
* the join and the bend rows are the flat columns of the joins and the bends of the representatives (`flat_join`,
  `flat_bend`);
* the images of the carrier cups intertwine the encodings with the literal cups (`cupF_intw`, `cupF_intw'`), and the
  decoding `|η|⁻² (J Π)^†` is a left inverse of the encoding of the tested word followed by the pull back
  (`gram_encL`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OddCol

open CategoryTheory MonoidalCategory Matrix
open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Diagram SymPlGH.Decision.Spaces
open SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat
open SymPlGH.Evaluation.Odd.Structure SymPlGH.Decision.Compile.Bal.OddPal SymPlGH.Decision.Branch
open SymPlGH.Decision.Run SymPlGH.Decision.Compile.Bal.Graded SymPlGH.Decision.Loops.Cut

universe u v

section Letters

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

/-- **Balanced data of letters over a reference**, with the sizes of the letters (the reducible form of `balData`,
whose reference is the given one up to reducible unfolding). -/
abbrev balDataOf (A : ℕ → BimCat F) (dims : List ℕ) (hc : ∀ g, Fintype.card (A g).bim.ι = dims.getD g 0) :
    BalData where
  K := K
  F := F
  A := A
  dim g := dims.getD g 0
  enum g := Fintype.equivFinOfCardEq (hc g)

end Letters

section Zero

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  {d : MonoidalDagger C} (r : FlatCat d)

/-- The star product with a zero left factor is zero. -/
theorem starOn_zero_left (l l' : List ℕ) (n n' : ℕ) (J' : FM) : starOn r l l' n n' 0 J' = 0 := by
  unfold starOn
  rw [fkron_zero_left, fmul_zero_right]

/-- The star product with a zero right factor is zero. -/
theorem starOn_zero_right (l l' : List ℕ) (n n' : ℕ) (J : FM) : starOn r l l' n n' J 0 = 0 := by
  unfold starOn
  rw [fkron_zero_right, fmul_zero_right]

/-- The join with the zero column on the left is zero. -/
theorem joinL_zero_left (b : List ℕ × FM) : joinL r ([], 0) b = 0 := by
  unfold joinL
  rw [ite_eq_left rfl, starOn_zero_left, fmul_zero_right]

/-- The join with the zero column on the right is zero. -/
theorem joinL_zero_right (a : List ℕ × FM) : joinL r a ([], 0) = 0 := by
  unfold joinL
  simp only [starOn_zero_right, fmul_zero_right, ite_self]

/-- The bend of the zero column is zero. -/
theorem bendL_zero (q : ℕ) (cy cy' : ℕ) (jy jy' t : FM) : bendL r q cy cy' jy jy' t ([], 0) = 0 := by
  unfold bendL
  rw [ite_eq_left rfl, starOn_zero_left, starOn_zero_right, fmul_zero_left, fmul_zero_right]

end Zero

section Table

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
  {x : OddInts} {c : SheetCode} {w : PrimCert} {Od : OddDetectorData d} {G : BimFunctor d F}
  {I : OddColumnInputs x c w Od G} (RT : I.RealTable)
  {A : ℕ → BimCat F} {dims : List ℕ} {hc : ∀ g, Fintype.card (A g).bim.ι = dims.getD g 0}
  (L : CarrierLetters (balDataOf A dims hc) I.D I.Gw)

namespace CarrierLetters

/-- **The columns of the table**: the zero column of the empty word, then the flat columns of the representatives. -/
def colsOf : List (List ℕ × FM) := ([], 0) :: RT.reps.map fun r => (L.codes r.2.wd, L.flat r.2.wd (I.col r.2))

/-- The column of index zero is the zero column. -/
theorem colsOf_zero : (L.colsOf RT).getD 0 ([], 0) = ([], 0) := rfl

/-- Column `a + 1` of the table is the code list and flat matrix of the `a`-th representative. -/
theorem colsOf_succ (a : Fin RT.reps.length) :
    (L.colsOf RT).getD (a.1 + 1) ([], 0) =
      (L.codes (RT.reps.get a).2.wd, L.flat (RT.reps.get a).2.wd (I.col (RT.reps.get a).2)) := by
  unfold colsOf
  rw [List.getD_cons_succ, List.getD_eq_getElem _ _ (by simp), List.getElem_map]
  rfl

/-- The table has one column for each representative, plus one. -/
theorem length_colsOf : (L.colsOf RT).length = RT.reps.length + 1 := by simp [colsOf]

/-- The term of a leaf: the flat reading of the map from its representative, or zero. -/
def leafTerm (i : Fin I.m) : FM × ℕ :=
  match RT.leafRep i with
  | none => (0, 0)
  | some t => (L.readMap t.2, t.1.1 + 1)

/-- **The terms of the row of a group of leaves**, at the positions of the leaves. -/
def rowT (ρ : Option (OddLeafRow I.cc)) (k : ℕ) : FM × ℕ :=
  if h : k < I.m then (if I.grp ⟨k, h⟩ = ρ then L.leafTerm RT ⟨k, h⟩ else (0, 0)) else (0, 0)

/-- The read matrix of a map applied to the flat column of a vector is the flat column of the image
    vector. -/
theorem readMap_flat' {T T' : List Bool} (f : I.D.wordObj T ⟶ I.D.wordObj T')
    (v : (I.Gw.obj (I.D.wordObj T)).bim.ι → ℂ) :
    fmul (szL (balDataOf A dims hc).flatCat.dim (olc (L.codes T')))
      (szL (balDataOf A dims hc).flatCat.dim (olc (L.codes T))) 1
      (L.readMap f) (L.flat T v) = L.flat T' (mat (I.Gw.map f) *ᵥ v) :=
  L.readMap_flat f v

/-- The term of the zero column is zero. -/
theorem term_zero (wd : List ℕ) :
    fmul (szL (balDataOf A dims hc).flatCat.dim (olc wd))
      (szL (balDataOf A dims hc).flatCat.dim (olc ((L.colsOf RT).getD ((0 : FM), 0).2 ([], 0)).1)) 1
      ((0 : FM), 0).1 ((L.colsOf RT).getD ((0 : FM), 0).2 ([], 0)).2 = 0 :=
  fmul_zero_left _ _ _ _

/-- **The value of the term of a leaf** is the flat column of the leaf. -/
theorem leafTerm_val (i : Fin I.m) (wd : List ℕ) (hw : wd = L.codes (leafWordD I.cc (I.grp i))) :
    fmul (szL (balDataOf A dims hc).flatCat.dim (olc wd))
      (szL (balDataOf A dims hc).flatCat.dim (olc ((L.colsOf RT).getD (L.leafTerm RT i).2 ([], 0)).1)) 1
      (L.leafTerm RT i).1 ((L.colsOf RT).getD (L.leafTerm RT i).2 ([], 0)).2 =
      L.flat (LineExpr.leaf (T := I.tab) i).wd (I.col (LineExpr.leaf (T := I.tab) i)) := by
  subst hw
  unfold leafTerm
  split
  · next h =>
    rw [RT.leafRep_none i h, L.flat_zero]
    exact fmul_zero_left _ _ _ _
  · next t h =>
    rw [L.colsOf_succ RT t.1]
    refine (L.readMap_flat' t.2 _).trans ?_
    exact (congrArg (L.flat _) (RT.leafRep_some i t h).2).symm

/-- The zero term is well typed at every word. -/
theorem zero_typed (wd : List ℕ) : ((0 : FM), (0 : ℕ)).2 < (L.colsOf RT).length ∧
    Boxed (szL (balDataOf A dims hc).flatCat.dim (olc wd))
      (szL (balDataOf A dims hc).flatCat.dim (olc ((L.colsOf RT).getD ((0 : FM), (0 : ℕ)).2 ([], 0)).1))
      ((0 : FM), (0 : ℕ)).1 :=
  ⟨by rw [L.length_colsOf]; omega, boxed_zero _ _⟩

/-- The term of a representative column under a map is well typed. -/
theorem rep_typed (a : Fin RT.reps.length) {T' : List Bool} (f : I.D.wordObj (RT.reps.get a).2.wd ⟶ I.D.wordObj T')
    (wd : List ℕ) (hw : wd = L.codes T') :
    (L.readMap f, a.1 + 1).2 < (L.colsOf RT).length ∧
    Boxed (szL (balDataOf A dims hc).flatCat.dim (olc wd))
      (szL (balDataOf A dims hc).flatCat.dim (olc ((L.colsOf RT).getD (L.readMap f, a.1 + 1).2 ([], 0)).1))
      (L.readMap f, a.1 + 1).1 := by
  refine ⟨by rw [L.length_colsOf]; exact Nat.succ_lt_succ a.2, ?_⟩
  subst hw
  rw [L.colsOf_succ RT a]
  exact L.boxed_readMap f

/-- The term of a representative column under a map is the flat column of the image of its vector. -/
theorem rep_val (a : Fin RT.reps.length) {T' : List Bool} (f : I.D.wordObj (RT.reps.get a).2.wd ⟶ I.D.wordObj T')
    (wd : List ℕ) (hw : wd = L.codes T') :
    fmul (szL (balDataOf A dims hc).flatCat.dim (olc wd))
      (szL (balDataOf A dims hc).flatCat.dim (olc ((L.colsOf RT).getD (L.readMap f, a.1 + 1).2 ([], 0)).1)) 1
      (L.readMap f, a.1 + 1).1 ((L.colsOf RT).getD (L.readMap f, a.1 + 1).2 ([], 0)).2 =
      L.flat T' (mat (I.Gw.map f) *ᵥ I.col (RT.reps.get a).2) := by
  subst hw
  rw [L.colsOf_succ RT a]
  exact L.readMap_flat' f _

/-- The terms of every leaf row are well typed. -/
theorem rowT_typed (ρ : Option (OddLeafRow I.cc)) (wd : List ℕ) (hw : wd = L.codes (leafWordD I.cc ρ)) :
    TermsTyped (balDataOf A dims hc).flatCat (L.colsOf RT) (I.m + 1) wd (L.rowT RT ρ) := by
  intro k _
  unfold rowT
  split_ifs with h hg
  · unfold leafTerm
    split
    · exact L.zero_typed RT wd
    · next t _ => exact L.rep_typed RT t.1 t.2 wd (by rw [hw, ← hg])
  · exact L.zero_typed RT wd
  · exact L.zero_typed RT wd

/-- **The terms of the row of a group of leaves sum to the flat column of the encoded literal state of the group**
(Theorem 43.9). -/
theorem rowT_sum (ρ : Option (OddLeafRow I.cc)) (wd : List ℕ) (hw : wd = L.codes (leafWordD I.cc ρ)) :
    termsL (balDataOf A dims hc).flatCat (L.colsOf RT) (I.m + 1) wd (L.rowT RT ρ) =
      L.flat (leafWordD I.cc ρ) (encVec I.Gw I.D I.enc (leafWordD I.cc ρ) (leafLit I.cc I.iota ρ)) := by
  have hlast : L.rowT RT ρ I.m = (0, 0) := by
    unfold rowT
    rw [dite_eq_right (lt_irrefl _)]
  have hterm : ∀ i : Fin I.m, fmul (szL (balDataOf A dims hc).flatCat.dim (olc wd))
      (szL (balDataOf A dims hc).flatCat.dim (olc ((L.colsOf RT).getD (L.rowT RT ρ i).2 ([], 0)).1)) 1
      (L.rowT RT ρ i).1 ((L.colsOf RT).getD (L.rowT RT ρ i).2 ([], 0)).2 =
      if I.grp i = ρ then L.flat (LineExpr.leaf (T := I.tab) i).wd (I.col (LineExpr.leaf (T := I.tab) i)) else 0 := by
    intro i
    have hr : L.rowT RT ρ i = if I.grp i = ρ then L.leafTerm RT i else (0, 0) := by
      unfold rowT
      rw [dite_eq_left i.isLt]
    rw [hr]
    split_ifs with hg
    · exact L.leafTerm_val RT i wd (by rw [hw, hg])
    · exact fmul_zero_left _ _ _ _
  unfold termsL
  rw [Finset.sum_range_succ, hlast]
  rw [show ((0 : FM), (0 : ℕ)).1 = 0 from rfl, fmul_zero_left, add_zero]
  rw [← Fin.sum_univ_eq_sum_range (fun k => fmul (szL (balDataOf A dims hc).flatCat.dim (olc wd))
      (szL (balDataOf A dims hc).flatCat.dim (olc ((L.colsOf RT).getD (L.rowT RT ρ k).2 ([], 0)).1)) 1
      (L.rowT RT ρ k).1 ((L.colsOf RT).getD (L.rowT RT ρ k).2 ([], 0)).2)]
  rw [Finset.sum_congr rfl fun i _ => hterm i, ← Finset.sum_filter,
    Finset.sum_subtype (Finset.univ.filter fun i => I.grp i = ρ) (p := fun i => I.grp i = ρ) (by simp)]
  rw [← I.leaf_sum ρ, L.flat_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mat_comp_mulVec]
  exact (L.flat_eqToHom (T₁ := (LineExpr.leaf (T := I.tab) i.1).wd) (T₂ := leafWordD I.cc ρ)
    (congrArg (leafWordD I.cc) i.2) (I.col (LineExpr.leaf (T := I.tab) i.1))).symm

/-! ### The join and the bend rows -/

/-- The term of the join of two representatives. -/
def joinTerm (a b : Fin RT.reps.length) : FM × ℕ :=
  match RT.joinRep a b with
  | none => (0, 0)
  | some t => (L.readMap t.2, t.1.1 + 1)

/-- The term of the bend of a representative. -/
def bendTerm (y : Bool) (a : Fin RT.reps.length) : FM × ℕ :=
  match RT.bendRep y a with
  | none => (0, 0)
  | some t => (L.readMap t.2, t.1.1 + 1)

/-- **The terms of the join row of two columns**: the flat reading of the map from the representative of the join, as
the first term. -/
def joinT : ℕ → ℕ → ℕ → FM × ℕ
  | a + 1, b + 1, 0 =>
    if h : a < RT.reps.length ∧ b < RT.reps.length then L.joinTerm RT ⟨a, h.1⟩ ⟨b, h.2⟩ else (0, 0)
  | _, _, _ => (0, 0)

/-- **The terms of the bend row of a column at a carrier.** -/
def bendT (y : Bool) : ℕ → ℕ → FM × ℕ
  | a + 1, 0 => if h : a < RT.reps.length then L.bendTerm RT y ⟨a, h⟩ else (0, 0)
  | _, _ => (0, 0)

/-- The join terms past index zero vanish. -/
theorem joinT_ne (a b k : ℕ) (hk : k ≠ 0) : L.joinT RT a b k = (0, 0) := by
  match a, b, k, hk with
  | 0, _, _, _ => rfl
  | _ + 1, 0, _, _ => rfl
  | _ + 1, _ + 1, 0, h => exact absurd rfl h
  | _ + 1, _ + 1, _ + 1, _ => rfl

/-- The join term with the zero column on the left vanishes. -/
theorem joinT_zero_left (b k : ℕ) : L.joinT RT 0 b k = (0, 0) := rfl

/-- The join term with the zero column on the right vanishes. -/
theorem joinT_zero_right (a k : ℕ) : L.joinT RT a 0 k = (0, 0) := by
  cases a <;> rfl

/-- The join term of two representative columns at index zero is their join term. -/
theorem joinT_succ (a b : ℕ) (ha : a < RT.reps.length) (hb : b < RT.reps.length) :
    L.joinT RT (a + 1) (b + 1) 0 = L.joinTerm RT ⟨a, ha⟩ ⟨b, hb⟩ := by
  simp only [joinT]
  rw [dite_eq_left (show a < RT.reps.length ∧ b < RT.reps.length from ⟨ha, hb⟩)]

/-- The bend terms past index zero vanish. -/
theorem bendT_ne (y : Bool) (a k : ℕ) (hk : k ≠ 0) : L.bendT RT y a k = (0, 0) := by
  match a, k, hk with
  | 0, _, _ => rfl
  | _ + 1, 0, h => exact absurd rfl h
  | _ + 1, _ + 1, _ => rfl

/-- The bend term of the zero column vanishes. -/
theorem bendT_zero (y : Bool) (k : ℕ) : L.bendT RT y 0 k = (0, 0) := rfl

/-- The bend term of a representative column at index zero is its bend term. -/
theorem bendT_succ (y : Bool) (a : ℕ) (ha : a < RT.reps.length) :
    L.bendT RT y (a + 1) 0 = L.bendTerm RT y ⟨a, ha⟩ := by
  simp only [bendT]
  rw [dite_eq_left ha]

/-- A term list of zero terms sums to zero. -/
theorem termsL_zero (wd : List ℕ) (t : ℕ → FM × ℕ) (ht : ∀ k, t k = (0, 0)) :
    termsL (balDataOf A dims hc).flatCat (L.colsOf RT) (I.m + 1) wd t = 0 := by
  unfold termsL
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [ht k]
  exact fmul_zero_left _ _ _ _

/-- A term list with only a term at index zero sums to that term. -/
theorem termsL_single (wd : List ℕ) (t : ℕ → FM × ℕ) (ht : ∀ k, k ≠ 0 → t k = (0, 0)) :
    termsL (balDataOf A dims hc).flatCat (L.colsOf RT) (I.m + 1) wd t =
      fmul (szL (balDataOf A dims hc).flatCat.dim (olc wd))
        (szL (balDataOf A dims hc).flatCat.dim (olc ((L.colsOf RT).getD (t 0).2 ([], 0)).1)) 1
        (t 0).1 ((L.colsOf RT).getD (t 0).2 ([], 0)).2 := by
  unfold termsL
  rw [Finset.sum_eq_single 0]
  · intro k _ hk
    rw [ht k hk]
    exact fmul_zero_left _ _ _ _
  · intro h
    exact absurd (Finset.mem_range.2 (Nat.succ_pos _)) h

/-- A term list with only a well-typed term at index zero is well typed. -/
theorem typed_single (wd : List ℕ) (t : ℕ → FM × ℕ) (ht : ∀ k, k ≠ 0 → t k = (0, 0))
    (h0 : (t 0).2 < (L.colsOf RT).length ∧ Boxed (szL (balDataOf A dims hc).flatCat.dim (olc wd))
      (szL (balDataOf A dims hc).flatCat.dim (olc ((L.colsOf RT).getD (t 0).2 ([], 0)).1)) (t 0).1) :
    TermsTyped (balDataOf A dims hc).flatCat (L.colsOf RT) (I.m + 1) wd t := by
  intro k _
  by_cases hk : k = 0
  · subst hk; exact h0
  · rw [ht k hk]; exact L.zero_typed RT wd

/-- Any two columns of the table satisfy the join relation. -/
theorem join_rel (a : ℕ) (ha : a < (L.colsOf RT).length) (b : ℕ) (hb : b < (L.colsOf RT).length) :
    joinL (balDataOf A dims hc).flatCat ((L.colsOf RT).getD a ([], 0)) ((L.colsOf RT).getD b ([], 0)) =
      termsL (balDataOf A dims hc).flatCat (L.colsOf RT) (I.m + 1)
        (((L.colsOf RT).getD a ([], 0)).1 ++ ((L.colsOf RT).getD b ([], 0)).1) (L.joinT RT a b) ∧
    TermsTyped (balDataOf A dims hc).flatCat (L.colsOf RT) (I.m + 1)
        (((L.colsOf RT).getD a ([], 0)).1 ++ ((L.colsOf RT).getD b ([], 0)).1) (L.joinT RT a b) := by
  rw [L.length_colsOf] at ha hb
  have hk : ∀ k, k ≠ 0 → L.joinT RT a b k = (0, 0) := fun k hk => L.joinT_ne RT a b k hk
  rcases a with _ | a'
  · refine ⟨?_, L.typed_single RT _ _ hk (by rw [L.joinT_zero_left]; exact L.zero_typed RT _)⟩
    rw [L.colsOf_zero, joinL_zero_left, L.termsL_zero RT _ _ fun k => L.joinT_zero_left RT b k]
  rcases b with _ | b'
  · refine ⟨?_, L.typed_single RT _ _ hk (by rw [L.joinT_zero_right]; exact L.zero_typed RT _)⟩
    rw [L.colsOf_zero, joinL_zero_right, L.termsL_zero RT _ _ fun k => L.joinT_zero_right RT _ k]
  have ha' : a' < RT.reps.length := by omega
  have hb' : b' < RT.reps.length := by omega
  rw [L.colsOf_succ RT ⟨a', ha'⟩, L.colsOf_succ RT ⟨b', hb'⟩]
  have hw : L.codes (RT.reps.get ⟨a', ha'⟩).2.wd ++ L.codes (RT.reps.get ⟨b', hb'⟩).2.wd =
      L.codes ((RT.reps.get ⟨a', ha'⟩).2.wd ++ (RT.reps.get ⟨b', hb'⟩).2.wd) := (L.codes_append _ _).symm
  rw [← L.flat_join, ← I.col_join]
  refine ⟨?_, L.typed_single RT _ _ hk ?_⟩
  · rw [L.termsL_single RT _ _ hk, L.joinT_succ RT a' b' ha' hb']
    unfold joinTerm
    split
    · next h =>
      rw [RT.joinRep_none _ _ h]
      exact (L.flat_zero _).trans (fmul_zero_left _ _ _ _).symm
    · next t h =>
      rw [L.rep_val RT t.1 t.2 _ hw]
      exact congrArg (L.flat _) (RT.joinRep_some _ _ t h).2
  · rw [L.joinT_succ RT a' b' ha' hb']
    unfold joinTerm
    split
    · exact L.zero_typed RT _
    · next t _ => exact L.rep_typed RT t.1 t.2 _ hw

/-- Every column of the table satisfies the bend relation at each literal. -/
theorem bend_rel (y : Bool) (a : ℕ) (ha : a < (L.colsOf RT).length) :
    bendL (balDataOf A dims hc).flatCat (litQ I.cc) (L.cL y) (L.cL (!y)) (L.encF I.enc y) (L.encF I.enc (!y))
        (cupLit I.cc y) ((L.colsOf RT).getD a ([], 0)) =
      termsL (balDataOf A dims hc).flatCat (L.colsOf RT) (I.m + 1)
        (L.cL y :: (((L.colsOf RT).getD a ([], 0)).1 ++ [L.cL (!y)])) (L.bendT RT y a) ∧
    TermsTyped (balDataOf A dims hc).flatCat (L.colsOf RT) (I.m + 1)
        (L.cL y :: (((L.colsOf RT).getD a ([], 0)).1 ++ [L.cL (!y)])) (L.bendT RT y a) := by
  rw [L.length_colsOf] at ha
  have hk : ∀ k, k ≠ 0 → L.bendT RT y a k = (0, 0) := fun k hk => L.bendT_ne RT y a k hk
  rcases a with _ | a'
  · refine ⟨?_, L.typed_single RT _ _ hk (by rw [L.bendT_zero]; exact L.zero_typed RT _)⟩
    rw [L.colsOf_zero, bendL_zero, L.termsL_zero RT _ _ fun k => L.bendT_zero RT y k]
  have ha' : a' < RT.reps.length := by omega
  rw [L.colsOf_succ RT ⟨a', ha'⟩]
  have hw : L.cL y :: (L.codes (RT.reps.get ⟨a', ha'⟩).2.wd ++ [L.cL (!y)]) =
      L.codes (y :: ((RT.reps.get ⟨a', ha'⟩).2.wd ++ [!y])) := by
    show L.cL y :: (L.codes (RT.reps.get ⟨a', ha'⟩).2.wd ++ [L.cL (!y)]) =
      L.cL y :: L.codes ((RT.reps.get ⟨a', ha'⟩).2.wd ++ [!y])
    rw [L.codes_append]
    rfl
  rw [← L.flat_bend I.enc y _ _ (cupLit I.cc y), ← I.col_bend]
  refine ⟨?_, L.typed_single RT _ _ hk ?_⟩
  · rw [L.termsL_single RT _ _ hk, L.bendT_succ RT y a' ha']
    unfold bendTerm
    split
    · next h =>
      rw [RT.bendRep_none _ _ h]
      exact (L.flat_zero _).trans (fmul_zero_left _ _ _ _).symm
    · next t h =>
      rw [L.rep_val RT t.1 t.2 _ hw]
      exact congrArg (L.flat _) (RT.bendRep_some _ _ t h).2
  · rw [L.bendT_succ RT y a' ha']
    unfold bendTerm
    split
    · exact L.zero_typed RT _
    · next t _ => exact L.rep_typed RT t.1 t.2 _ hw

/-! ### The decoding -/

/-- The tested carrier word `V^{2h}`. -/
abbrev testedW (cc : CycCode) : List Bool := List.replicate (2 * 2 ^ (cc.1 + 1)) false

/-- The sort `eS` has length `2^(t+1)`. -/
theorem sortK_eS (cc : CycCode) [NeZero cc.2.2.1] : sortK cc eS = 2 ^ (cc.1 + 1) := by
  have h : 0 < 2 ^ (cc.1 + 1) := by positivity
  simp [sortK, sortKi, sortIdx, eS, h]

/-- **The decoding of the tested word**: `|η|⁻² (J Π)^†`. -/
def decOf : FM :=
  (etaN F)⁻¹ • fadj (szL (balDataOf A dims hc).flatCat.dim (List.replicate (2 * 2 ^ (I.cc.1 + 1)) (L.cL false)))
    (litQ I.cc * litQ I.cc)
    (fmul (szL (balDataOf A dims hc).flatCat.dim (List.replicate (2 * 2 ^ (I.cc.1 + 1)) (L.cL false)))
      (litQ I.cc ^ (2 * 2 ^ (I.cc.1 + 1))) (litQ I.cc * litQ I.cc)
      (encL (balDataOf A dims hc).flatCat L.cL (L.encF I.enc) (litQ I.cc) (etaV (balDataOf A dims hc).F)
        (testedW I.cc))
      (testedPull I.cc I.iota))

/-- The opened code list of the tested word is `2 · 2^(t+1)` copies of the code of the letter
    `false`. -/
theorem codes_testedW : olc (L.codes (testedW I.cc)) = List.replicate (2 * 2 ^ (I.cc.1 + 1)) (L.cL false) := by
  have hne : L.codes (testedW I.cc) ≠ [] := by
    simp [codes, testedW]
  rw [olc, ite_eq_right hne, codes_eq, List.map_replicate]

/-- For a nonzero reference, the decoding of the tested word on the left is the flat product of the
    literal decoding with the projection of the tested word. -/
theorem dec_left (hk : 0 < F.k) :
    fmul (litQ I.cc * litQ I.cc)
      (szL (balDataOf A dims hc).flatCat.dim (List.replicate (2 * 2 ^ (I.cc.1 + 1)) (L.cL false)))
      (litQ I.cc * litQ I.cc) L.decOf
      (fmul (szL (balDataOf A dims hc).flatCat.dim (List.replicate (2 * 2 ^ (I.cc.1 + 1)) (L.cL false)))
        (litQ I.cc ^ (2 * 2 ^ (I.cc.1 + 1))) (litQ I.cc * litQ I.cc)
        (encL (balDataOf A dims hc).flatCat L.cL (L.encF I.enc) (litQ I.cc) (etaV (balDataOf A dims hc).F)
          (testedW I.cc))
        (testedPull I.cc I.iota)) = fid (litQ I.cc * litQ I.cc) := by
  have hpow : litQ I.cc ^ sortK I.cc eS * litQ I.cc ^ sortK I.cc eS = litQ I.cc ^ (2 * 2 ^ (I.cc.1 + 1)) := by
    rw [← pow_add, sortK_eS, two_mul]
  have hPi : Boxed (litQ I.cc ^ (2 * 2 ^ (I.cc.1 + 1))) (litQ I.cc * litQ I.cc) (testedPull I.cc I.iota) :=
    (boxed_fkron _ _ _ _ _ _).mono hpow rfl
  have hiso : fmul (litQ I.cc * litQ I.cc) (litQ I.cc ^ (2 * 2 ^ (I.cc.1 + 1))) (litQ I.cc * litQ I.cc)
      (fadj (litQ I.cc ^ (2 * 2 ^ (I.cc.1 + 1))) (litQ I.cc * litQ I.cc) (testedPull I.cc I.iota))
      (testedPull I.cc I.iota) = fid (litQ I.cc * litQ I.cc) := by
    rw [← hpow]
    unfold testedPull
    rw [fadj_fkron, fmul_fkron, I.iota_iso, fkron_fid]
  have hg := L.gram_encL I.enc I.enc_rorth (testedW I.cc)
  rw [L.codes_testedW, List.length_replicate] at hg
  exact dec_left_of_gram (etaN_ne_zero hk) hPi hg hiso

/-! ### The column table -/

/-- The vector `η` of the reference is the term of the empty row of the table. -/
theorem empty_rel : etaV (balDataOf A dims hc).F = termsL (balDataOf A dims hc).flatCat (L.colsOf RT) (I.m + 1) []
    (L.rowT RT none) := by
  rw [L.rowT_sum RT none [] rfl]
  show etaV F = L.flat [] (encVec I.Gw I.D I.enc [] (fid 1))
  rw [encVec_nil (Db := balDataOf A dims hc), show fid 1 0 0 = 1 by simp [fid], one_smul, L.flat_nil_unit]

/-- Every column of the table is the empty column or the code list and flat value of a
    representative. -/
theorem col_mem {a : List ℕ × FM} (ha : a ∈ L.colsOf RT) :
    a = ([], 0) ∨ ∃ r ∈ RT.reps, a = (L.codes r.2.wd, L.flat r.2.wd (I.col r.2)) := by
  unfold colsOf at ha
  rcases List.mem_cons.1 ha with rfl | ha
  · exact Or.inl rfl
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 ha
    exact Or.inr ⟨r, hr, rfl⟩

/-- **The column table of the odd branch at the realization** (Section 43 with Section 44) in the flat reading of
the balanced data of the letters. -/
def flatTab (hk : 0 < F.k) :
    FlatTab (balDataOf A dims hc).flatCat (etaV (balDataOf A dims hc).F) I.cc L.cL I.iota where
  M := I.m + 1
  M_pos := Nat.succ_pos _
  enc := L.encF I.enc
  cup b := L.cupF b (TwistLines.realCup I.D I.Gw b)
  cols := L.colsOf RT
  emptyT := L.rowT RT none
  joinT := L.joinT RT
  bendT := L.bendT RT
  leafT ρ := L.rowT RT (some ρ)
  dec := L.decOf
  enc_boxed b := L.boxed_encF I.enc b
  cup_boxed _ := L.boxed_cupF
  cup_intw b := L.cupF_intw I.enc (I.cup_val b)
  cup_intw' b := L.cupF_intw' I.enc I.enc_rorth (I.cup_val b)
  col_boxed a ha := by
    rcases L.col_mem RT ha with rfl | ⟨r, _, rfl⟩
    · exact boxed_zero _ _
    · exact L.boxed_flat _ _
  col_fix a ha := by
    rcases L.col_mem RT ha with rfl | ⟨r, _, rfl⟩
    · exact fmul_zero_right _ _ _ _
    · exact L.fProgram_flat _ _
  empty_typed := L.rowT_typed RT none [] rfl
  empty_rel := L.empty_rel RT
  join_typed a ha b hb := (L.join_rel RT a ha b hb).2
  join_rel a ha b hb := (L.join_rel RT a ha b hb).1
  bend_typed y a ha := (L.bend_rel RT y a ha).2
  bend_rel y a ha := (L.bend_rel RT y a ha).1
  leaf_typed ρ := L.rowT_typed RT (some ρ) _ rfl
  leaf_rel ρ := (L.flat_encVec I.enc _ _).symm.trans (L.rowT_sum RT (some ρ) _ rfl).symm
  dec_boxed := Boxed.smul _ (boxed_fadj _ _ _)
  dec_left := L.dec_left hk

end CarrierLetters

end Table

end SymPlGH.Decision.Compile.Bal.OddCol
