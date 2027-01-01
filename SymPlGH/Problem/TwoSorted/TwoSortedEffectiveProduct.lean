module

public import SymPlGH.Problem.TwoSorted.TwoSortedUnaryTorsion

/-!
# Actual effects at a site of prescribed external degree

An effect is one mark word and a rooted unmarked gadget identified
at the same site. The external degree residue is the mark grade
minus the incident degree from this gadget. Allowing a nonzero
scalar records the projective convention for the effective tables.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH.TwoSorted.UnmarkedUnary (Colour)
open SymPlGH.TwoSorted.ResidueBoundaryGadget
open scoped Classical

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {side : Bool}

/-- The mark labels on the given shore. -/
def ShoreMark (P : Presentation l r) : Bool → Type
  | false => Fin P.leftFields.length
  | true => Fin P.rightFields.length

/-- The order of the residue grading on a shore. -/
def ResiduePalette.shoreOrder (R : ResiduePalette P) : Bool → ℕ
  | false => R.leftOrder
  | true => R.rightOrder

/-- The shore order of a residue palette is positive. -/
theorem ResiduePalette.shoreOrder_pos (R : ResiduePalette P) (side : Bool) :
    0 < R.shoreOrder side := by
  cases side
  · exact R.leftPositive
  · exact R.rightPositive

/-- The grade of a shore mark. -/
def ResiduePalette.shoreGrade (R : ResiduePalette P) (side : Bool) : ShoreMark P side → ℕ :=
  match side with
  | false => R.left_grade
  | true => R.right_grade

/-- The table value of a shore mark at a colour of that shore. -/
def shoreMarkValue (P : Presentation l r) (side : Bool)
    (mark : ShoreMark P side) (x : Colour l r side) : P.field.K := by
  rcases x with ⟨x,typed⟩
  cases side with
  | false =>
    rcases x with a | b
    · exact P.leftFields.get mark a
    · cases typed
  | true =>
    rcases x with a | b
    · cases typed
    · exact P.rightFields.get mark b

/-- The value of a word of shore marks at a colour: the product of the mark values. -/
def shoreWordValue (P : Presentation l r) (side : Bool)
    (marks : List (ShoreMark P side)) (x : Colour l r side) : P.field.K :=
  (marks.map (fun mark => shoreMarkValue P side mark x)).prod

/-- The shore word value at a left colour is the graded product of the left fields. -/
theorem shoreWordValue_left (marks : List (Fin P.leftFields.length)) (x : Fin l) :
    shoreWordValue P false marks ⟨.inl x,rfl⟩ = gradedProductTable P.leftFields marks x :=
  (gradedProductTable_apply P.leftFields marks x).symm

/-- The shore word value at a right colour is the graded product of the right fields. -/
theorem shoreWordValue_right (marks : List (Fin P.rightFields.length)) (y : Fin r) :
    shoreWordValue P true marks ⟨.inr y,rfl⟩ = gradedProductTable P.rightFields marks y :=
  (gradedProductTable_apply P.rightFields marks y).symm

/-- A common root order for the nonzero entries of the base marks. -/
def ShoreMarkRoots (P : Presentation l r) (side : Bool) (order : ℕ) : Prop :=
  ∀ mark : ShoreMark P side, ∀ x : Colour l r side,
    shoreMarkValue P side mark x = 0 ∨ shoreMarkValue P side mark x ^ order = 1

/-- If the left fields are zero or roots of unity of `order`, every left mark is. -/
theorem shoreMarkRoots_left {order : ℕ}
    (roots : ∀ mark : Fin P.leftFields.length, ∀ x : Fin l,
      P.leftFields.get mark x = 0 ∨ P.leftFields.get mark x ^ order = 1) :
    ShoreMarkRoots P false order := by
  rintro mark ⟨x,typed⟩
  rcases x with x | x
  · exact roots mark x
  · cases typed

/-- If the right fields are zero or roots of unity of `order`, every right mark is. -/
theorem shoreMarkRoots_right {order : ℕ}
    (roots : ∀ mark : Fin P.rightFields.length, ∀ y : Fin r,
      P.rightFields.get mark y = 0 ∨ P.rightFields.get mark y ^ order = 1) :
    ShoreMarkRoots P true order := by
  rintro mark ⟨x,typed⟩
  rcases x with x | y
  · cases typed
  · exact roots mark y

/-- A nonzero shore word value is a root of unity of the order. -/
theorem shoreWordValue_pow_of_ne_zero {order : ℕ} (roots : ShoreMarkRoots P side order)
    (marks : List (ShoreMark P side)) (x : Colour l r side)
    (nonzero : shoreWordValue P side marks x ≠ 0) :
    shoreWordValue P side marks x ^ order = 1 := by
  induction marks with
  | nil => simp [shoreWordValue]
  | cons mark marks ih =>
    have split : shoreWordValue P side (mark :: marks) x =
        shoreMarkValue P side mark x * shoreWordValue P side marks x := rfl
    rw [split] at nonzero ⊢
    obtain ⟨markLive,wordLive⟩ := mul_ne_zero_iff.mp nonzero
    rw [mul_pow,(roots mark x).resolve_left markLive,ih wordLive,mul_one]

/-- A literal source of an effective table. -/
structure EffectiveProduct (R : ResiduePalette P) (side : Bool) where
  marks : List (ShoreMark P side)
  pendant : UnmarkedUnary R side

namespace EffectiveProduct

/-- The total grade of a word of shore marks. -/
def markGrade (R : ResiduePalette P) (side : Bool) (marks : List (ShoreMark P side)) : ℕ :=
  (marks.map (R.shoreGrade side)).sum

/-- The residue of an effective product: the grade of its marks minus the degree of its pendant. -/
def residue (W : EffectiveProduct R side) : ZMod (R.shoreOrder side) :=
  (markGrade R side W.marks : ZMod (R.shoreOrder side)) -
    (W.pendant.degree : ZMod (R.shoreOrder side))

/-- The value of an effective product: the word value times the pendant value. -/
def value (W : EffectiveProduct R side) : Colour l r side → P.field.K :=
  fun x => shoreWordValue P side W.marks x * W.pendant.value x

/-- The join of two effective products: the concatenated marks with the joined pendants. -/
def join (U V : EffectiveProduct R side) : EffectiveProduct R side :=
  ⟨U.marks ++ V.marks,U.pendant.join V.pendant⟩

/-- The residue of a join is the sum of the residues. -/
theorem residue_join (U V : EffectiveProduct R side) : (U.join V).residue = U.residue + V.residue := by
  simp only [residue,join,markGrade,List.map_append,List.sum_append,UnmarkedUnary.degree_join,Nat.cast_add]
  abel

/-- The value of a joined effective product is the product of the values. -/
theorem value_join (U V : EffectiveProduct R side) : (U.join V).value = U.value * V.value := by
  funext x
  simp only [join,value,shoreWordValue,List.map_append,List.prod_append,
    UnmarkedUnary.value_join,Pi.mul_apply]
  ac_rfl

end EffectiveProduct

/-- Tables realizable by a literal product up to one nonzero scalar. -/
def Effective (R : ResiduePalette P) (side : Bool)
    (grade : ZMod (R.shoreOrder side)) (table : Colour l r side → P.field.K) : Prop :=
  ∃ (W : EffectiveProduct R side) (c : P.field.K),
    c ≠ 0 ∧ W.residue = grade ∧ table = c • W.value

namespace Effective

/-- An effective product is effective for its residue and value. -/
theorem of_product (W : EffectiveProduct R side) : Effective R side W.residue W.value := by
  exact ⟨W,1,one_ne_zero,rfl,(one_smul _ _).symm⟩

/-- The constant one is effective of grade zero. -/
theorem one : Effective R side 0 (1 : Colour l r side → P.field.K) := by
  let W : EffectiveProduct R side := ⟨[],UnmarkedUnary.isolated⟩
  refine ⟨W,1,one_ne_zero,?_,?_⟩
  · simp [W,EffectiveProduct.residue,EffectiveProduct.markGrade]
  · funext x
    simp [W,EffectiveProduct.value,shoreWordValue]

/-- Products of effective functions are effective, with grades added. -/
theorem mul {a b : ZMod (R.shoreOrder side)} {f g : Colour l r side → P.field.K}
    (hf : Effective R side a f) (hg : Effective R side b g) : Effective R side (a+b) (f*g) := by
  obtain ⟨U,c,hc,hu,rfl⟩ := hf
  obtain ⟨V,d,hd,hv,rfl⟩ := hg
  refine ⟨U.join V,c*d,mul_ne_zero hc hd,?_,?_⟩
  · rw [EffectiveProduct.residue_join,hu,hv]
  · rw [EffectiveProduct.value_join]
    funext x
    simp only [Pi.mul_apply,Pi.smul_apply,smul_eq_mul]
    ac_rfl

/-- Powers of an effective function are effective, with grade multiplied. -/
theorem pow {a : ZMod (R.shoreOrder side)} {f : Colour l r side → P.field.K}
    (hf : Effective R side a f) (n : ℕ) : Effective R side (n • a) (f ^ n) := by
  induction n with
  | zero => simpa only [zero_nsmul,pow_zero] using (one (R := R) (side := side))
  | succ n ih =>
    rw [add_nsmul,one_nsmul,pow_succ]
    exact ih.mul hf

/-- Scalar multiples of effective functions are effective of the same grade. -/
theorem smul {a : ZMod (R.shoreOrder side)} {f : Colour l r side → P.field.K}
    (hf : Effective R side a f) (scalar : P.field.K) (unit : scalar ≠ 0) :
    Effective R side a (scalar • f) := by
  obtain ⟨U,c,nonzero,grade,rfl⟩ := hf
  exact ⟨U,scalar*c,mul_ne_zero unit nonzero,grade,smul_smul _ _ _⟩

/-- Both factors in a nowhere-zero effective product are nowhere
zero. The actual unary ray theorem and the base mark powers then
give one common positive scalar power. -/
theorem exists_scalar_power {a : ZMod (R.shoreOrder side)} {f : Colour l r side → P.field.K}
    (hf : Effective R side a f) (live : ∀ x, f x ≠ 0)
    (finite : (unmarkedRays R (fun _ : Fin 1 => side)).Finite)
    {rootOrder : ℕ} (positive : 0 < rootOrder) (roots : ShoreMarkRoots P side rootOrder) :
    ∃ order : ℕ, 0 < order ∧ ∃ scale : P.field.K, scale ≠ 0 ∧ ∀ x, f x ^ order = scale := by
  obtain ⟨U,c,hc,_,rfl⟩ := hf
  have both (x : Colour l r side) :
      shoreWordValue P side U.marks x ≠ 0 ∧ U.pendant.value x ≠ 0 := by
    have hx := live x
    change c * (shoreWordValue P side U.marks x * U.pendant.value x) ≠ 0 at hx
    exact mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hx).2
  obtain ⟨ordinal,ordPositive,scale,scaleLive,uniform⟩ :=
    U.pendant.exists_scalar_power_of_finite_unmarkedRays finite (fun x => (both x).2)
  refine ⟨ordinal * rootOrder,Nat.mul_pos ordPositive positive,
    c ^ (ordinal * rootOrder) * scale ^ rootOrder,
    mul_ne_zero (pow_ne_zero _ hc) (pow_ne_zero _ scaleLive),fun x => ?_⟩
  have markPower : shoreWordValue P side U.marks x ^ (ordinal * rootOrder) = 1 := by
    rw [Nat.mul_comm ordinal rootOrder,pow_mul,shoreWordValue_pow_of_ne_zero roots U.marks x (both x).1,one_pow]
  change (c * (shoreWordValue P side U.marks x * U.pendant.value x)) ^ (ordinal * rootOrder) = _
  rw [mul_pow,mul_pow,markPower,one_mul,pow_mul (U.pendant.value x),uniform x]

/-- If an effective value is nonzero everywhere and the unary rays are finite, its ratios to the
    base value are roots of unity of some positive order. -/
theorem exists_normalized_order {a : ZMod (R.shoreOrder side)} {f : Colour l r side → P.field.K}
    (hf : Effective R side a f) (live : ∀ x, f x ≠ 0)
    (finite : (unmarkedRays R (fun _ : Fin 1 => side)).Finite)
    {rootOrder : ℕ} (positive : 0 < rootOrder) (roots : ShoreMarkRoots P side rootOrder)
    (base : Colour l r side) :
    ∃ order : ℕ, 0 < order ∧ ∀ x, (f x / f base) ^ order = 1 := by
  obtain ⟨order,pos,scale,nonzero,power⟩ := hf.exists_scalar_power live finite positive roots
  refine ⟨order,pos,fun x => ?_⟩
  rw [div_pow,power x,power base,div_self nonzero]

end Effective

end SymPlGH.TwoSorted
