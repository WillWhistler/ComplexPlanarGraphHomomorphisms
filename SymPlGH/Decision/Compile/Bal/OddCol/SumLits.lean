module

public import SymPlGH.Decision.Compile.Bal.OddCol.SumValid

/-!
# The appended slots of the completion: literal entries and boxes (Section 44)

Sections 43 and 44 with Theorem 45.2: the slots appended to a skeleton of the odd
branch by its completion (`SumSlots`) hold matrices in their boxes, and their only literal entries are those of the
unit columns of the reference (`colTl_lit`, `boxed_colTl`, `decTl_slot`, `gtlOf_lit`); the declared slots of the branch
have their literal entries at every point where the chain pins `ζ` (`litsAt_oddDecl`: the entries of the palette are
products of powers of `ζ`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OddCol

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Pair
open SymPlGH.Decision.Spaces.Graded SymPlGH.Decision.Compile.Bal.Graded SymPlGH.Decision.Compile.Bal.OddPal
open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Branch SymPlGH.Decision.Run
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Decision.RealTest

universe u v

/-! ### The slots of the column part -/

section Col

variable {C : Type} [Category.{0} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  {d : MonoidalDagger C} {r : FlatCat d} {eta : FM} {cc : CycCode} [NeZero cc.2.2.1] {cL : Bool → ℕ}
  {iota : OddSort (2 ^ (cc.1 + 1)) → FM} (T : FlatTab r eta cc cL iota)

/-- The remaining slots of the column table carry no literal value. -/
theorem tlRest_lit (k : ℕ) (t : ℕ → ℂ) : ∀ x ∈ T.tlRest k t, x.2.2.1 = none := by
  intro x hx
  unfold FlatTab.tlRest at hx
  rcases List.mem_append.1 hx with hx | hx
  · rcases List.mem_append.1 hx with hx | hx
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
      rfl
  · obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx
    rfl

/-- **The only literal entries of the column part are the unit columns of the reference.** -/
theorem colTl_lit (k : ℕ) (t : ℕ → ℂ) : ∀ x ∈ T.colTl k t, x ∈ basisSlots k ∨ x.2.2.1 = none := by
  intro x hx
  rcases List.mem_append.1 hx with hx | hx
  · exact Or.inl hx
  · exact Or.inr (tlRest_lit T k t x hx)

/-- The columns of a listed join row are below the number of columns. -/
theorem rowDs_join {nc nL a b : ℕ} (h : (Sum.inr (Sum.inl (a, b)) : RowD) ∈ rowDs nc nL) : a < nc ∧ b < nc := by
  simp only [rowDs, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range, List.mem_singleton] at h
  rcases h with ((h | ⟨a', ha', b', hb', h⟩) | ⟨_, _, _, _, h⟩) | ⟨_, _, h⟩
  · cases h
  · cases h
    exact ⟨ha', hb'⟩
  · cases h
  · cases h

/-- The column of a listed bend row is below the number of columns. -/
theorem rowDs_bend {nc nL a : ℕ} {y : Bool} (h : (Sum.inr (Sum.inr (Sum.inl (y, a))) : RowD) ∈ rowDs nc nL) :
    a < nc := by
  simp only [rowDs, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range, List.mem_singleton] at h
  rcases h with ((h | ⟨_, _, _, _, h⟩) | ⟨_, _, a', ha', h⟩) | ⟨_, _, h⟩
  · cases h
  · cases h
  · cases h
    exact ha'
  · cases h

/-- The coefficient of every term of every row is boxed in the sizes of the codes of its row and column. -/
theorem boxed_coefSlot {dd : RowD} (hdd : dd ∈ T.rows) {j : ℕ} (hj : j < T.M) :
    Boxed (T.coefSlot dd j).1 (T.coefSlot dd j).2.1 (T.coefSlot dd j).2.2.2 := by
  rcases dd with _ | ⟨a, b⟩ | ⟨y, a⟩ | l
  · exact (T.empty_typed j hj).2
  · obtain ⟨ha, hb⟩ := rowDs_join hdd
    exact (T.join_typed a ha b hb j hj).2
  · exact (T.bend_typed y a (rowDs_bend hdd) j hj).2
  · exact (T.leaf_typed (leafRowOf cc l) j hj).2

/-- The remaining slots of the column table are boxed. -/
theorem boxed_tlRest (k : ℕ) (t : ℕ → ℂ) : ∀ x ∈ T.tlRest k t, Boxed x.1 x.2.1 x.2.2.2 := by
  intro x hx
  unfold FlatTab.tlRest at hx
  rcases List.mem_append.1 hx with hx | hx
  · rcases List.mem_append.1 hx with hx | hx
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact boxed_etaSlot k t
      · exact T.enc_boxed false
      · exact T.enc_boxed true
      · exact T.dec_boxed
      · exact T.cup_boxed false
      · exact T.cup_boxed true
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
      exact T.col_boxed a ha
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    rw [List.mem_range] at hp
    have hM := T.M_pos
    have hpr : p / T.M < T.rows.length := (Nat.div_lt_iff_lt_mul hM).2 hp
    refine boxed_coefSlot T ?_ (Nat.mod_lt _ hM)
    rw [List.getD_eq_getElem _ _ hpr]
    exact List.getElem_mem hpr

/-- **The slots of the column part hold matrices in their boxes.** -/
theorem boxed_colTl (k : ℕ) (t : ℕ → ℂ) : ∀ x ∈ T.colTl k t, Boxed x.1 x.2.1 x.2.2.2 := by
  intro x hx
  rcases List.mem_append.1 hx with hx | hx
  · exact boxed_basisSlots k x hx
  · exact boxed_tlRest T k t x hx

end Col

/-! ### The decoding slots and the slots of the graded table -/

section Grad

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {G : BimFunctor d F}
  {κ : Type} [Fintype κ] {R : κ → C} {D : Bool → C} {z : C} {O : List (BimCat F)}
  {Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y)}
  {prm : PairInts} {bnd : SkelInts → ℕ} {hs : List DSlot} {s₀ : Shape} {A₀ : ℕ → FM}

namespace GradTab

variable (T : GradTab G R D z O Gs) (hz : 𝟙 z = 0)

/-- **The decoding slots have no literal entries and hold matrices in their boxes.** -/
theorem decTl_slot (hci : T.CutIns) (hF : SkelFacts G R D hz prm bnd hs Gs s₀ A₀) (hk : 0 < F.k)
    {tl₀ : List DSlot} {ex₀ : List (List MTok × List MTok)} {bas : List ℕ}
    (hb₀ : RowsEnc.BasisOK (s := s₀.extend tl₀ ex₀) (A := s₀.extendA A₀ tl₀) bas) (rℓ : ℕ) (Mℓ : FM)
    (cv : ℕ → FM) (cols : List (ℕ × List ℕ)) (yw : List ℕ) :
    ∀ x ∈ T.decTl hz hci hF hk hb₀ rℓ Mℓ cv cols yw, x.2.2.1 = none ∧ Boxed x.1 x.2.1 x.2.2.2 := by
  intro x hx
  unfold decTl at hx
  simp only [List.mem_flatMap] at hx
  obtain ⟨y, -, ik, -, p, -, q, -, hx⟩ := hx
  unfold decTlAt at hx
  split_ifs at hx with hred
  · rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨v, -, hx⟩ := List.mem_flatMap.1 hx
      obtain ⟨qb, -, rfl⟩ := List.mem_map.1 hx
      exact ⟨rfl, boxed_fbox _ _ _⟩
    · obtain ⟨u, -, hx⟩ := List.mem_flatMap.1 hx
      obtain ⟨pb, -, rfl⟩ := List.mem_map.1 hx
      exact ⟨rfl, boxed_fbox _ _ _⟩
  · exact absurd hx List.not_mem_nil

/-- The slots of the items of a graded table carry no literal value. -/
theorem slotOf_lit (it : GItem T.gc.Φ.n) : (T.slotOf hz it).2.2.1 = none := by
  cases it <;> simp only [slotOf, mapSlot, scalarSlot, presSlot] <;> split_ifs <;> rfl

/-- **The only literal entries of the slots of the graded table are the unit columns of the reference.** -/
theorem gtlOf_lit (k : ℕ) (sc : List ℂ) : ∀ x ∈ T.gtlOf hz k sc, x ∈ basisSlots k ∨ x.2.2.1 = none := by
  intro x hx
  simp only [gtlOf, List.mem_append, List.mem_map] at hx
  rcases hx with ((hx | hx) | ⟨it, -, rfl⟩) | ⟨c, -, rfl⟩
  · exact Or.inl hx
  · right
    simp only [outerActSlots, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hx
    obtain ⟨_, _, _, _, rfl | rfl⟩ := hx <;> rfl
  · exact Or.inr (T.slotOf_lit hz it)
  · exact Or.inr rfl

end GradTab

end Grad

/-! ### The declared slots -/

section Decl

variable {cc : CycCode} [NeZero cc.2.2.1]

/-- The number code of an optional power of the root of unity is always defined. -/
theorem good_optNum (t : ℕ) (y : ℕ → ℝ) : ∀ o : Option ℕ, NumC.Good y (optNum t o)
  | none => NumC.good_ofInt y 0
  | some e => NumC.good_npow y (good_zetaN t y) e

/-- Every palette entry number code is defined. -/
theorem good_oentry (y : ℕ → ℝ) (dd : ℕ) (g : OGen) (idx : ℕ) : NumC.Good y (oentry cc dd g idx) := by
  unfold oentry
  generalize List.range dd = l
  induction l with
  | nil => exact NumC.good_ofInt y 1
  | cons p l ih => exact NumC.good_mul y (good_optNum _ y _) ih

/-- The literal entries of the palette state of a generator are its palette entry codes. -/
theorem lnum_oddPalState (g : OGen) {i : ℕ} (hi : i < (oddPalState cc g).1) :
    Shape.lnum (oddPalState cc g).2.2 i 0 = oentry cc (repDeg cc) g i := by
  have hi' : i < cc.2.2.1 ^ (repDeg cc * g.len) := hi
  simp [Shape.lnum, oddPalState, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi']

/-- The decoded palette state of a generator is the flat state of its colour function. -/
theorem palStateD_eq (k : ℕ) : palStateD cc k =
    SymPlGH.Decision.Diagram.flat (C := litC cc) ((oddGens cc).getD k .unit).len 0
      (fun ys _ => ogState cc (repDeg cc) ((oddGens cc).getD k .unit) ys) := rfl

/-- When the root of unity is pinned, every entry of a palette state is the value of its literal
    code. -/
theorem val_palSlot {L : List ℝ} (hz : NumC.val (envOf L) (zetaN cc.1) = zetaTwo cc.1) (k : ℕ) {i : ℕ}
    (hi : i < (oddPalState cc ((oddGens cc).getD k .unit)).1) :
    palStateD cc k i 0 = NumC.val (envOf L) (Shape.lnum (oddPalState cc ((oddGens cc).getD k .unit)).2.2 i 0) := by
  rw [palStateD_eq]
  exact (oddPalState_lit cc hz ((oddGens cc).getD k .unit) i 0 hi Nat.one_pos).symm

/-- When the root of unity is pinned, every literal entry of a palette slot is defined and has the
    value of the palette state. -/
theorem litsAt_palSlot {L : List ℝ} (hz : NumC.val (envOf L) (zetaN cc.1) = zetaTwo cc.1) (p : ℕ) :
    ∀ lit, some (oddPalState cc ((oddGens cc).getD p .unit)).2.2 = some lit →
      ∀ i < (oddPalState cc ((oddGens cc).getD p .unit)).1, ∀ j < (oddPalState cc ((oddGens cc).getD p .unit)).2.1,
        NumC.Good (envOf L) (Shape.lnum lit i j) ∧ palStateD cc p i j = NumC.val (envOf L) (Shape.lnum lit i j) := by
  intro lit hlit i hi j hj
  cases hlit
  have hj0 : j = 0 := by
    have : j < 1 := hj
    omega
  subst hj0
  exact ⟨(lnum_oddPalState _ hi).symm ▸ good_oentry _ _ _ _, val_palSlot hz p hi⟩

/-- **The declared slots of the odd branch have their literal entries** at every point where the chain pins `ζ`:
the palette entries are products of powers of `ζ` (good everywhere), with the values of the replicated primitive
states; the encodings of the sorts carry no literal entries. -/
theorem litsAt_oddDecl (iota : OddSort (2 ^ (cc.1 + 1)) → FM) {L : List ℝ}
    (hz : NumC.val (envOf L) (zetaN cc.1) = zetaTwo cc.1) : ∀ h ∈ oddDecl cc iota, h.LitsAt L := by
  intro h hh
  rcases List.mem_append.1 hh with hh | hh
  · obtain ⟨⟨st, p⟩, hp, heq⟩ := List.mem_map.1 hh
    rw [← heq]
    dsimp only
    obtain ⟨hpl, hst⟩ := List.mem_zipIdx' hp
    have hpl' : p < (oddGens cc).length := by simpa [oddPal] using hpl
    have hst' : st = oddPalState cc ((oddGens cc).getD p .unit) := by
      rw [hst, List.getD_eq_getElem _ _ hpl']
      simp only [oddPal, List.getElem_map]
    subst hst'
    exact litsAt_palSlot hz p
  · obtain ⟨i', -, rfl⟩ := List.mem_map.1 hh
    intro lit hlit
    exact absurd hlit (by simp)

end Decl

end SymPlGH.Decision.Compile.Bal.OddCol
