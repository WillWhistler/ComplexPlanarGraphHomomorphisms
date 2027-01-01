module

public import SymPlGH.Evaluation.Odd.Typed.ChargedPalette

/-!
# Palette maps on the typed words of lists of letters (Section 44)

Lemma 15.6 (the cyclic palette: the charge objects `V_(s,u)`, the coordinate products and
their adjoints, the source `U: V_(R,-1) → V_(L,1)`), Theorem 15.22.

A list of typed letters has the typed word `lstWord l`, right nested and closed by the empty word; its coordinates are
read as the list of the colours of its letters (`lstColours`). On these words:

* `lstAppend`, `isPaletteMap_lstAppend`, `isPaletteMap_lstAppend_symm`: the coordinates of a concatenation split as
  those of the two parts, and both identifications are palette maps (associators and unitors of the typed diagrams);
  `lstCast`, `isPaletteMap_lstCast`: the identification of the words of two equal lists;
* `lstCopy`, `isPaletteMap_lstCopy`: **the coordinate copy** `e_x ↦ e_x ⊗ ⋯ ⊗ e_x` of a letter into a list of letters
  of its shore whose currents sum to its current: coordinate coproducts closed by a counit;
* `lstPow`, `isPaletteMap_lstPow`, `lstPow_mul_lstCopy`: the tensor power of a map of one letter along a list of
  copies of that letter, and its composite with a copy, `e_x ↦ (f e_x)^{⊗k}`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Typed

open Matrix SymPlGH.TwoSorted SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}

/-! ### The typed word of a list -/

/-- **The typed word of a list of letters**, right nested and closed by the empty word. -/
@[reducible] def lstWord : List (Letter R) → Word (Letter R)
  | [] => .empty
  | a :: l => .tensor (.letter a) (lstWord l)

/-- The colours of a coordinate of the typed word of a list, in the order of its letters. -/
def lstColours : (l : List (Letter R)) → Index (fun _ : Letter R => q) (lstWord l) → List (Fin q)
  | [], _ => []
  | _ :: l, z => z.1 :: lstColours l z.2

/-- The colours of an index `(x, z)` of `a :: l` are `x` followed by the colours of `z`. -/
theorem lstColours_cons (a : Letter R) (l : List (Letter R)) (x : Fin q)
    (z : Index (fun _ : Letter R => q) (lstWord l)) : lstColours (a :: l) (x, z) = x :: lstColours l z := rfl

/-- The colours of an index have the length of the list. -/
theorem length_lstColours : ∀ (l : List (Letter R)) (z : Index (fun _ : Letter R => q) (lstWord l)),
    (lstColours l z).length = l.length
  | [], _ => rfl
  | _ :: l, z => by rw [lstColours, List.length_cons, length_lstColours l z.2, List.length_cons]

/-- The colour map of a list word is injective. -/
theorem lstColours_injective : ∀ (l : List (Letter R)), Function.Injective (lstColours (q := q) l)
  | [], z, z', _ => Subsingleton.elim z z'
  | _ :: l, z, z', h => by
    rw [lstColours, lstColours, List.cons.injEq] at h
    exact Prod.ext h.1 (lstColours_injective l h.2)

/-- A sum over the coordinates of the word of a nonempty list, split at its first letter. -/
theorem sum_lstWord_cons {M : Type*} [AddCommMonoid M] (a : Letter R) (l : List (Letter R))
    (F : Index (fun _ : Letter R => q) (lstWord (a :: l)) → M) :
    ∑ z, F z = ∑ y : Fin q, ∑ w : Index (fun _ : Letter R => q) (lstWord l), F (y, w) :=
  Fintype.sum_prod_type F

/-! ### Concatenation -/

/-- **The coordinates of the typed word of a concatenation**, split as those of the two parts. -/
def lstAppend : ∀ l l' : List (Letter R),
    Index (fun _ : Letter R => q) (lstWord (l ++ l')) ≃
      Index (fun _ : Letter R => q) (lstWord l) × Index (fun _ : Letter R => q) (lstWord l')
  | [], l' => (Equiv.punitProd (Index (fun _ : Letter R => q) (lstWord l'))).symm
  | _ :: l, l' => (Equiv.prodCongr (Equiv.refl (Fin q)) (lstAppend l l')).trans (Equiv.prodAssoc _ _ _).symm

/-- Splitting an index of a concatenation `a :: l ++ l'` peels off the head colour. -/
theorem lstAppend_cons (a : Letter R) (l l' : List (Letter R)) (x : Fin q)
    (z : Index (fun _ : Letter R => q) (lstWord (l ++ l'))) :
    lstAppend (q := q) (a :: l) l' (x, z) = ((x, (lstAppend l l' z).1), (lstAppend l l' z).2) :=
  rfl

/-- The colours of an index of a concatenation are the concatenated colours. -/
theorem lstColours_append : ∀ (l l' : List (Letter R)) (z : Index (fun _ : Letter R => q) (lstWord (l ++ l'))),
    lstColours (l ++ l') z = lstColours l (lstAppend l l' z).1 ++ lstColours l' (lstAppend l l' z).2
  | [], _, _ => rfl
  | a :: l, l', z => by
    obtain ⟨x, z⟩ := z
    rw [lstAppend_cons]
    exact congrArg (x :: ·) (lstColours_append l l' z)

variable (R) in
/-- The associator of a concatenation as a typed diagram. -/
def lstAppendDiag (emb : P.field.K →+* ℂ) : ∀ l l' : List (Letter R),
    Diagram (typedAlphabet R emb).Gen (lstWord (l ++ l')) (.tensor (lstWord l) (lstWord l'))
  | [], l' => .adjoint (.unitL (lstWord l'))
  | a :: l, l' => .comp (.tensor (.id (.letter a)) (lstAppendDiag emb l l'))
      (.adjoint (.assoc (.letter a) (lstWord l) (lstWord l')))

/-- **The associator of a concatenation is the permutation of the split of the coordinates.** -/
theorem read_lstAppendDiag (emb : P.field.K →+* ℂ) : ∀ l l' : List (Letter R),
    (typedAlphabet R emb).read' (lstAppendDiag R emb l l') = ofEquiv (lstAppend l l')
  | [], l' => by
    ext ⟨⟨⟩, y⟩ x
    change (ofEquiv (Equiv.uniqueProd _ Unit))ᴴ ((), y) x = _
    rw [ofEquiv_adj, ofEquiv_apply, ofEquiv_apply]
    rfl
  | a :: l, l' => by
    ext ⟨⟨i, y₁⟩, y₂⟩ ⟨j, x⟩
    rw [show (typedAlphabet R emb).read' (lstAppendDiag R emb (a :: l) l') =
      (ofEquiv (Equiv.prodAssoc (Fin q) (Index (fun _ : Letter R => q) (lstWord l))
        (Index (fun _ : Letter R => q) (lstWord l'))))ᴴ *
      ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ (typedAlphabet R emb).read' (lstAppendDiag R emb l l')) from rfl]
    rw [read_lstAppendDiag emb l l', ofEquiv_adj, ofEquiv_mul]
    show (1 : Matrix (Fin q) (Fin q) ℂ) i j * (if (y₁, y₂) = lstAppend l l' x then 1 else 0) =
      (if ((i, y₁), y₂) = ((j, (lstAppend l l' x).1), (lstAppend l l' x).2) then (1 : ℂ) else 0)
    by_cases hij : i = j
    · subst hij
      rw [Matrix.one_apply_eq, one_mul]
      congr 1
      apply propext
      constructor
      · intro h; rw [← h]
      · intro h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.1.2 h.2
    · rw [Matrix.one_apply_ne hij, zero_mul]
      refine (ite_eq_right_iff.mpr fun h => ?_).symm
      simp only [Prod.mk.injEq] at h; exact absurd h.1.1 hij

variable {emb : P.field.K →+* ℂ}

/-- The split of the coordinates of a concatenation is a palette map. -/
theorem isPaletteMap_lstAppend (l l' : List (Letter R)) :
    IsPaletteMap emb (X := lstWord (l ++ l')) (Y := .tensor (lstWord l) (lstWord l')) (ofEquiv (lstAppend l l')) :=
  (read_lstAppendDiag emb l l') ▸ isPaletteMap_read' emb (lstAppendDiag R emb l l')

/-- The join of the coordinates of the two parts of a concatenation is a palette map. -/
theorem isPaletteMap_lstAppend_symm (l l' : List (Letter R)) :
    IsPaletteMap emb (X := .tensor (lstWord l) (lstWord l')) (Y := lstWord (l ++ l'))
      (ofEquiv (lstAppend l l').symm) := by
  have h := (isPaletteMap_lstAppend (emb := emb) l l').adjoint
  rwa [ofEquiv_adj] at h

/-! ### Equal lists -/

/-- The identification of the coordinates of the typed words of two equal lists. -/
def lstCast {l l' : List (Letter R)} (h : l = l') :
    Index (fun _ : Letter R => q) (lstWord l) ≃ Index (fun _ : Letter R => q) (lstWord l') :=
  h ▸ Equiv.refl _

/-- Casting along an equality of lists keeps the colours. -/
theorem lstColours_lstCast_symm {l l' : List (Letter R)} (h : l = l')
    (z : Index (fun _ : Letter R => q) (lstWord l')) : lstColours l ((lstCast h).symm z) = lstColours l' z := by
  subst h
  rfl

/-- The identification of the words of two equal lists is a palette map. -/
theorem isPaletteMap_lstCast {l l' : List (Letter R)} (h : l = l') :
    IsPaletteMap emb (X := lstWord l) (Y := lstWord l') (ofEquiv (lstCast (q := q) h)) := by
  subst h
  rw [show lstCast (q := q) (rfl : l = l) = Equiv.refl _ from rfl, ofEquiv_refl]
  exact isPaletteMap_one _

/-! ### Copies and powers -/

/-- **The coordinate copy into a list of letters**: `e_x ↦ e_x ⊗ ⋯ ⊗ e_x`. -/
def lstCopy (l : List (Letter R)) : Matrix (Index (fun _ : Letter R => q) (lstWord l)) (Fin q) ℂ :=
  Matrix.of fun z x => if ∀ c ∈ lstColours l z, c = x then 1 else 0

/-- The copy tensor of the empty list word is identically one. -/
theorem lstCopy_nil (z : Index (fun _ : Letter R => q) (lstWord ([] : List (Letter R)))) (x : Fin q) :
    lstCopy [] z x = 1 := by
  simp [lstCopy, lstColours]

/-- The copy tensor of `a :: l` is a Kronecker delta on the head colour times the copy tensor of
    `l`. -/
theorem lstCopy_cons (a : Letter R) (l : List (Letter R)) (y : Fin q)
    (z : Index (fun _ : Letter R => q) (lstWord l)) (x : Fin q) :
    lstCopy (a :: l) (y, z) x = (if y = x then 1 else 0) * lstCopy l z x := by
  simp only [lstCopy, Matrix.of_apply, lstColours, List.mem_cons, forall_eq_or_imp]
  by_cases h : y = x
  · simp [h]
  · simp [h]

/-- The entries of a copy: one exactly when all the colours are the input colour. -/
theorem lstCopy_apply (l : List (Letter R)) (z : Index (fun _ : Letter R => q) (lstWord l)) (x : Fin q) :
    lstCopy l z x = if ∀ c ∈ lstColours l z, c = x then 1 else 0 := rfl

/-- The zero current is neutral. -/
theorem currentNeutral_zero (s : Bool) : R.CurrentNeutral s 0 := by
  cases s <;> rfl

/-- **The coordinate copy of a letter into a list of letters of its shore is a palette map** when the currents of the
list sum to the current of the letter: coordinate coproducts closed by a counit. -/
theorem isPaletteMap_lstCopy (T : ThetaData R emb) :
    ∀ (s : Bool) (l : List (Letter R)) (c : R.PortCurrent), (∀ b ∈ l, b.1 = s) → c = (l.map Prod.snd).sum →
      IsPaletteMap emb (X := .letter (s, c)) (Y := lstWord l) (lstCopy l)
  | s, [], c, _, hc => by
    have h0 : c = 0 := hc
    subst h0
    convert isPaletteMap_counit (emb := emb) s (currentNeutral_zero s) using 1
    ext z x
    rw [lstCopy_nil]
    rfl
  | s, b :: l, c, hb, hc => by
    obtain ⟨bs, bc⟩ := b
    have hbs : bs = s := hb _ List.mem_cons_self
    have ih := isPaletteMap_lstCopy T s l (l.map Prod.snd).sum (fun b h => hb b (List.mem_cons_of_mem _ h)) rfl
    have hc' : c = bc + (l.map Prod.snd).sum := hc
    subst hc' hbs
    have H := (isPaletteMap_coproduct T bs bc (l.map Prod.snd).sum).comp
      ((isPaletteMap_one (emb := emb) (.letter (bs, bc))).tensor ih)
    convert H using 1
    ext ⟨y, z⟩ x
    rw [lstCopy_cons, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single x, Finset.sum_eq_single x]
    · simp [Matrix.kroneckerMap_apply, Matrix.one_apply]
    · intro w _ hw
      simp [hw]
    · simp
    · intro y' _ hy'
      exact Finset.sum_eq_zero fun w _ => by simp [hy']
    · simp

/-- **The tensor power of a map of one letter** along `k` copies of the letter. -/
def lstPow (a b : Letter R) (f : Matrix (Fin q) (Fin q) ℂ) :
    (k : ℕ) → Matrix (Index (fun _ : Letter R => q) (lstWord (List.replicate k b)))
      (Index (fun _ : Letter R => q) (lstWord (List.replicate k a))) ℂ
  | 0 => (1 : Matrix Unit Unit ℂ)
  | k + 1 => f ⊗ₖ lstPow a b f k

/-- The tensor power of a palette map of one letter is a palette map. -/
theorem isPaletteMap_lstPow {a b : Letter R} {f : Matrix (Fin q) (Fin q) ℂ}
    (hf : IsPaletteMap emb (X := .letter a) (Y := .letter b) f) :
    ∀ k, IsPaletteMap emb (X := lstWord (List.replicate k a)) (Y := lstWord (List.replicate k b)) (lstPow a b f k)
  | 0 => isPaletteMap_one (emb := emb) (.empty : Word (Letter R))
  | k + 1 => hf.tensor (isPaletteMap_lstPow hf k)

/-- **A copy followed by a tensor power** is `e_x ↦ (f e_x)^{⊗k}`: the product of the entries of `f` at the colours of
the output and the input colour. -/
theorem lstPow_mul_lstCopy (a b : Letter R) (f : Matrix (Fin q) (Fin q) ℂ) :
    ∀ (k : ℕ) (z : Index (fun _ : Letter R => q) (lstWord (List.replicate k b))) (x : Fin q),
      (lstPow a b f k * lstCopy (List.replicate k a)) z x =
        ((lstColours (List.replicate k b) z).map fun c => f c x).prod
  | 0, z, x => by
    change ∑ j : Unit, (1 : Matrix Unit Unit ℂ) z j * lstCopy ([] : List (Letter R)) j x = 1
    rw [Fintype.sum_unique, lstCopy_nil, mul_one]
    show (1 : Matrix Unit Unit ℂ) () () = 1
    exact Matrix.one_apply_eq ()
  | k + 1, (y, z), x => by
    have ih := lstPow_mul_lstCopy a b f k z x
    have step : ∀ (y' : Fin q) (w : Index (fun _ : Letter R => q) (lstWord (List.replicate k a))),
        lstPow a b f (k + 1) (y, z) (y', w) * lstCopy (List.replicate (k + 1) a) (y', w) x =
          f y y' * lstPow a b f k z w * ((if y' = x then 1 else 0) * lstCopy (List.replicate k a) w x) :=
      fun y' w => congrArg (fun t => f y y' * lstPow a b f k z w * t) (lstCopy_cons a _ y' w x)
    have h1 : (lstPow a b f (k + 1) * lstCopy (List.replicate (k + 1) a)) (y, z) x =
        ∑ y' : Fin q, ∑ w : Index (fun _ : Letter R => q) (lstWord (List.replicate k a)),
          f y y' * lstPow a b f k z w * ((if y' = x then 1 else 0) * lstCopy (List.replicate k a) w x) :=
      (Matrix.mul_apply).trans ((sum_lstWord_cons a (List.replicate k a) (fun j =>
        lstPow a b f (k + 1) (y, z) j * lstCopy (List.replicate (k + 1) a) j x)).trans
          (Finset.sum_congr rfl fun y' _ => Finset.sum_congr rfl fun w _ => step y' w))
    have h2 : ∑ y' : Fin q, ∑ w : Index (fun _ : Letter R => q) (lstWord (List.replicate k a)),
        f y y' * lstPow a b f k z w * ((if y' = x then 1 else 0) * lstCopy (List.replicate k a) w x) =
          f y x * ∑ w : Index (fun _ : Letter R => q) (lstWord (List.replicate k a)),
            lstPow a b f k z w * lstCopy (List.replicate k a) w x := by
      rw [Finset.sum_eq_single x (fun y' _ hy' => by simp [hy']) (by simp), Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      simp only [ite_true, one_mul]
      ring
    refine h1.trans (h2.trans ?_)
    rw [← Matrix.mul_apply, ih]
    rfl

end SymPlGH.Evaluation.Odd.Typed
