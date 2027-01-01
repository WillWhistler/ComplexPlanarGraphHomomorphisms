module

public import SymPlGH.Even.Direct.HostPassage
public import SymPlGH.Even.Direct.ActualTable
public import SymPlGH.Even.Direct.EntranceLetter
public import SymPlGH.Problem.Marked.MarkedRectangularParallel
public import SymPlGH.Problem.Marked.MarkedOperatorCup
public import SymPlGH.Problem.Marked.MarkedUniformOperators

/-!
# The range projection of a word of letters is placed

See Theorem 14.1. The range projection of a letter is a
nonzero multiple of the table of an actual placed gadget on its physical word (Theorem 14.1); the
dual letter carries the reversed transpose of that gadget. The range projection of a word of
letters is the ordered parallel of the projections of its letters, so it is placed too, with
the product of the scalars; read in the letter coordinates it is a multiple of the identity.

* `wordProjector`: `Π_W(Y, Z) = Σ_x E^W_x(Y) conj(E^W_x(Z))` over the assignments of `W`.
* `PlacedWordOperator`: a nonzero multiple of the table of a placed operator on the physical word of
  a word of letters, with its current word.
* `placedWordProjector`: the projection of every word of letters is placed.
* `wordEmbed_isometry`: the coordinates of a word are orthonormal.
* `exists_placedWordProjection`: the projection on the exact physical word, read as a multiple of
  the conjugate coordinates (the compressed read of Theorem 14.1).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.TwoSorted MarkedRectangularOperator
open scoped BigOperators

section Lists

/-- The list of a function composed with reversal is the reversed list. -/
theorem ofFn_comp_rev {α : Type} {n : ℕ} (f : Fin n → α) : List.ofFn (f ∘ Fin.rev) = (List.ofFn f).reverse := by
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp only [List.getElem_ofFn, Function.comp_apply, List.getElem_reverse, List.length_ofFn]
    congr 1
    ext
    simp only [Fin.val_rev]
    simp at h₁
    omega

/-- The list of a function composed with a cast is the list of the function. -/
theorem ofFn_comp_cast {α : Type} {m n : ℕ} (h : m = n) (f : Fin n → α) :
    List.ofFn (f ∘ Fin.cast h) = List.ofFn f := by
  subst h
  rfl

/-- A sum over the assignments of a concatenated word is an iterated sum. -/
theorem sumOver_append_word {M : Type} [AddCommMonoid M] (dim : ℕ → ℕ) (U V : Word) (g : List ℕ → M) :
    sumOver dim (U ++ V) g = sumOver dim U (fun x => sumOver dim V (fun x' => g (x ++ x'))) := by
  induction U generalizing g with
  | nil => rfl
  | cons a U ih =>
      simp only [List.cons_append, sumOver]
      exact Finset.sum_congr rfl fun i _ => ih _

end Lists

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {K' : Type} [Field K'] [StarRing K']
  (ι : P.field.K →+* K') (fine : ℕ → List Bool) (embed : ℕ → ℕ → List (Fin q ⊕ Fin q) → K')
  (current : ℕ → List R.PortCurrent) (dim : ℕ → ℕ)

local notation "Colour" => Fin q ⊕ Fin q

/-- **The range projection of a word of letters** in its physical coordinates:
`Π_W(Y, Z) = Σ_x E^W_x(Y) conj(E^W_x(Z))`. -/
def wordProjector (W : Word) (Y Z : List Colour) : K' :=
  sumOver dim W (fun x => wordEmbed fine embed W x Y * star (wordEmbed fine embed W x Z))

/-- **A placed operator on a word of letters** (Theorem 14.1): a nonzero multiple of `F` is the table
of a placed operator whose physical word and current word are those of `W`. -/
def PlacedWordOperator (W : Word) (F : List Colour → List Colour → K') : Prop :=
  ∃ (b : ℕ) (v : Fin b → Bool) (pv : Fin b → R.PortCurrent) (G : MarkedRectangularOperator R v v pv pv) (c : K'),
    c ≠ 0 ∧ List.ofFn v = wordFine fine W ∧ List.ofFn pv = wordCurrent R current W ∧
      ∀ y z, ι (G.table y z) = c * F (List.ofFn y) (List.ofFn z)

omit [Field K'] [StarRing K'] in
/-- The empty placed operator, with table `1`. -/
theorem exists_emptyOperator (R : ResiduePalette P) :
    ∃ G : MarkedRectangularOperator R (Fin.elim0 : Fin 0 → Bool) (Fin.elim0 : Fin 0 → Bool)
      (Fin.elim0 : Fin 0 → R.PortCurrent) (Fin.elim0 : Fin 0 → R.PortCurrent), G.table Fin.elim0 Fin.elim0 ≠ 0 :=
  ⟨(UniformNeutralMarkedOperator.empty R false).castWordsAndCurrents (Subsingleton.elim _ _) (Subsingleton.elim _ _)
    (Subsingleton.elim _ _) (Subsingleton.elim _ _), by
    rw [table_castWordsAndCurrents, UniformNeutralMarkedOperator.table_empty]
    exact one_ne_zero⟩

variable {ι fine embed current dim}

/-- The embedding of a concatenation, in terms of the embeddings of the parts. -/
theorem wordEmbed_append_length : ∀ (W W' : Word) (as as' : List ℕ) (L L' : List Colour),
    as.length = W.length → L.length = (wordFine fine W).length →
      wordEmbed fine embed (W ++ W') (as ++ as') (L ++ L') =
        wordEmbed fine embed W as L * wordEmbed fine embed W' as' L'
  | [], W', [], as', L, L', _, hL => by
      have : L = [] := List.eq_nil_of_length_eq_zero (by simpa [wordFine] using hL)
      subst this
      simp [wordEmbed]
  | [], _, _ :: _, _, _, _, h, _ => by simp at h
  | _ :: _, _, [], _, _, _, h, _ => by simp at h
  | x :: W, W', a :: as, as', L, L', h, hL => by
      have hL' : (orFine fine x).length ≤ L.length := by
        rw [hL]
        simp [wordFine]
      simp only [List.cons_append, wordEmbed]
      rw [List.take_append_of_le_length hL', List.drop_append_of_le_length hL',
        wordEmbed_append_length W W' as as' (L.drop (orFine fine x).length) L' (by simpa using h)
          (by rw [List.length_drop, hL]; simp [wordFine]), mul_assoc]

/-- The projector of a concatenation, in terms of the projectors of the parts. -/
theorem wordProjector_append (U V : Word) (Y Y' Z Z' : List Colour) (hY : Y.length = (wordFine fine U).length)
    (hZ : Z.length = (wordFine fine U).length) :
    wordProjector fine embed dim (U ++ V) (Y ++ Y') (Z ++ Z') =
      wordProjector fine embed dim U Y Z * wordProjector fine embed dim V Y' Z' := by
  unfold wordProjector
  have right : ∀ (f : List ℕ → K') (c : K'), sumOver dim U f * c = sumOver dim U (fun x => f x * c) :=
    fun f c => (sumOver_map_hom dim (AddMonoidHom.mulRight c) U f).symm
  rw [sumOver_append_word, right]
  refine sumOver_congr dim U fun x vx => ?_
  rw [← sumOver_mul_left]
  refine sumOver_congr dim V fun x' _ => ?_
  rw [wordEmbed_append_length U V x x' Y Y' vx.length_eq.symm hY,
    wordEmbed_append_length U V x x' Z Z' vx.length_eq.symm hZ, star_mul']
  ring

/-- **Placed operators on words compose in parallel** (Theorem 14.1): the parallel of the two placed
operators, read on the concatenated word. -/
theorem PlacedWordOperator.append {U V : Word} (hU : PlacedWordOperator ι fine current U (wordProjector fine embed dim U))
    (hV : PlacedWordOperator ι fine current V (wordProjector fine embed dim V)) :
    PlacedWordOperator ι fine current (U ++ V) (wordProjector fine embed dim (U ++ V)) := by
  obtain ⟨b, v, pv, G, c, hc, hv, hpv, hG⟩ := hU
  obtain ⟨b', v', pv', G', c', hc', hv', hpv', hG'⟩ := hV
  have hb : b = (wordFine fine U).length := by rw [← hv]; simp
  refine ⟨b + b', Fin.append v v', Fin.append pv pv', G.parallel G', c * c', mul_ne_zero hc hc', ?_, ?_, ?_⟩
  · rw [List.ofFn_fin_append, hv, hv']
    simp [wordFine]
  · rw [List.ofFn_fin_append, hpv, hpv']
    simp [wordCurrent]
  · intro y z
    obtain ⟨⟨y₁, y₂⟩, rfl⟩ := (Fin.appendEquiv b b').surjective y
    obtain ⟨⟨z₁, z₂⟩, rfl⟩ := (Fin.appendEquiv b b').surjective z
    change ι ((G.parallel G').table (Fin.append y₁ y₂) (Fin.append z₁ z₂)) =
      c * c' * wordProjector fine embed dim (U ++ V) (List.ofFn (Fin.append y₁ y₂)) (List.ofFn (Fin.append z₁ z₂))
    rw [table_parallel, map_mul, hG, hG', List.ofFn_fin_append, List.ofFn_fin_append,
      wordProjector_append U V _ _ _ _ (by simp [hb]) (by simp [hb])]
    ring

/-- The empty word: a placed operator with a nonzero table on no ports. -/
theorem PlacedWordOperator.nil
    (empty : ∃ G : MarkedRectangularOperator R (Fin.elim0 : Fin 0 → Bool) (Fin.elim0 : Fin 0 → Bool)
      (Fin.elim0 : Fin 0 → R.PortCurrent) (Fin.elim0 : Fin 0 → R.PortCurrent), G.table Fin.elim0 Fin.elim0 ≠ 0) :
    PlacedWordOperator ι fine current [] (wordProjector fine embed dim []) := by
  obtain ⟨G, hG⟩ := empty
  refine ⟨0, Fin.elim0, Fin.elim0, G, ι (G.table Fin.elim0 Fin.elim0), (map_ne_zero ι).mpr hG,
    by simp [wordFine], by simp [wordCurrent], fun y z => ?_⟩
  have hy : y = Fin.elim0 := funext fun k => k.elim0
  have hz : z = Fin.elim0 := funext fun k => k.elim0
  subst hy hz
  simp [wordProjector, sumOver, wordEmbed]

/-- The list of the currents at the indices of a current list is the list. -/
theorem ofFn_currentAt_eq (c : List R.PortCurrent) {n : ℕ} (h : c.length = n) :
    List.ofFn (fun i : Fin n => currentAt R c i) = c := by
  subst h
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp [currentAt]

/-- The projection of one oriented letter on its physical word, from the coordinates of the letter. -/
theorem wordProjector_single (n : ℕ) (o : Bool) (Y Z : List Colour) (hY : Y.length = (orFine fine (n, o)).length)
    (hZ : Z.length = (orFine fine (n, o)).length) :
    wordProjector fine embed dim [(n, o)] Y Z =
      ∑ a : Fin (dim n), orEmbed embed (n, o) a Y * star (orEmbed embed (n, o) a Z) := by
  unfold wordProjector
  simp only [sumOver]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [wordEmbed, List.take_of_length_le (le_of_eq hY), List.drop_of_length_le (le_of_eq hY),
    List.take_of_length_le (le_of_eq hZ), List.drop_of_length_le (le_of_eq hZ), mul_one]

variable (ι fine embed current dim) in
/-- **The range projection of a letter is placed** (Theorem 14.1): the hypothesis on one letter, in the
form of `ActualLetter.projection`. -/
def LetterProjection (n : ℕ) : Prop :=
  ∃ c : K', c ≠ 0 ∧ ∃ G : MarkedRectangularOperator R (fine n).get (fine n).get (currentAt R (current n))
      (currentAt R (current n)),
    ∀ y z, ι (G.table y z) = c * ∑ a : Fin (dim n), embed n a (List.ofFn y) * star (embed n a (List.ofFn z))

/-- **The projection of an oriented letter is placed** (Theorem 14.1): the letter's own gadget, or for
the dual its reversed transpose (`dualTranspose`) on the reversed physical word with the reversed
negated currents. -/
theorem LetterProjection.oriented {n : ℕ} (h : LetterProjection ι fine embed current dim n)
    (currentLength : (current n).length = (fine n).length) (o : Bool) :
    PlacedWordOperator ι fine current [(n, o)] (wordProjector fine embed dim [(n, o)]) := by
  obtain ⟨c, hc, G, hG⟩ := h
  cases o
  · refine ⟨(fine n).length, (fine n).get, currentAt R (current n), G, c, hc, by simp [wordFine, orFine],
      by rw [ofFn_currentAt_eq _ currentLength]; simp [wordCurrent, orCurrent], fun y z => ?_⟩
    rw [hG, wordProjector_single n false _ _ (by simp [orFine]) (by simp [orFine])]
    rfl
  · refine ⟨(fine n).length, (fine n).get ∘ Fin.rev, fun i => -currentAt R (current n) i.rev,
      G.dualTranspose, c, hc, ?_, ?_, fun y z => ?_⟩
    · rw [ofFn_comp_rev, List.ofFn_get]
      simp [wordFine, orFine]
    · have e : (fun i : Fin (fine n).length => -currentAt R (current n) i.rev) =
          (fun i => -currentAt R (current n) i) ∘ Fin.rev := rfl
      rw [e, ofFn_comp_rev, show (fun i => -currentAt R (current n) i) =
        Neg.neg ∘ (fun i : Fin (fine n).length => currentAt R (current n) i) from rfl, ← List.map_ofFn,
        ofFn_currentAt_eq _ currentLength]
      simp [wordCurrent, orCurrent]
    · have ty : y = (y ∘ Fin.rev) ∘ Fin.rev := funext fun k => by simp
      have tz : z = (z ∘ Fin.rev) ∘ Fin.rev := funext fun k => by simp
      rw [ty, tz, G.table_dualTranspose, hG,
        wordProjector_single n true _ _ (by simp [orFine]) (by simp [orFine])]
      simp only [orEmbed, ite_true, ofFn_comp_rev, List.reverse_reverse, star_star, Function.comp_assoc]
      first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      have ry : y ∘ Fin.rev ∘ Fin.rev = y := funext fun k => by simp
      have rz : z ∘ Fin.rev ∘ Fin.rev = z := funext fun k => by simp
      rw [ry, rz]
      ring

/-- **The range projection of every word of letters is placed** (Theorem 14.1). -/
theorem placedWordProjector {letters : List ℕ}
    (empty : ∃ G : MarkedRectangularOperator R (Fin.elim0 : Fin 0 → Bool) (Fin.elim0 : Fin 0 → Bool)
      (Fin.elim0 : Fin 0 → R.PortCurrent) (Fin.elim0 : Fin 0 → R.PortCurrent), G.table Fin.elim0 Fin.elim0 ≠ 0)
    (currentLength : ∀ n ∈ letters, (current n).length = (fine n).length)
    (projection : ∀ n ∈ letters, LetterProjection ι fine embed current dim n) :
    ∀ W : Word, (∀ a ∈ W, a.1 ∈ letters) → PlacedWordOperator ι fine current W (wordProjector fine embed dim W)
  | [], _ => PlacedWordOperator.nil empty
  | a :: W, old => by
      have ha : a.1 ∈ letters := old a List.mem_cons_self
      have single := (projection a.1 ha).oriented (currentLength a.1 ha) a.2
      have rest := placedWordProjector empty currentLength projection W fun b hb => old b (List.mem_cons_of_mem a hb)
      exact PlacedWordOperator.append (U := [(a.1, a.2)]) single rest

section Isometry

/-- A sum over functions on `Fin m` is a sum over `Fin n` for `m = n`. -/
theorem sum_ofFn_length {α M : Type} [Fintype α] [AddCommMonoid M] {m n : ℕ} (h : m = n) (F : List α → M) :
    ∑ y : Fin m → α, F (List.ofFn y) = ∑ y : Fin n → α, F (List.ofFn y) := by
  subst h
  rfl

/-- A sum over functions on `Fin (m + n)` splits into sums over the two parts. -/
theorem sum_ofFn_append {α M : Type} [Fintype α] [AddCommMonoid M] (m n : ℕ) (F : List α → M) :
    ∑ y : Fin (m + n) → α, F (List.ofFn y) =
      ∑ y₁ : Fin m → α, ∑ y₂ : Fin n → α, F (List.ofFn y₁ ++ List.ofFn y₂) := by
  rw [← (Fin.appendEquiv m n).sum_comp, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun y₂ _ => by
    rw [← List.ofFn_fin_append]
    rfl

/-- A sum over functions is invariant under reversing the list. -/
theorem sum_ofFn_reverse {α M : Type} [Fintype α] [AddCommMonoid M] (m : ℕ) (F : List α → M) :
    ∑ y : Fin m → α, F (List.ofFn y).reverse = ∑ y : Fin m → α, F (List.ofFn y) := by
  refine Fintype.sum_equiv (Equiv.arrowCongr Fin.revPerm (Equiv.refl α)) _ _ fun y => ?_
  congr 1
  rw [← ofFn_comp_rev]
  congr 1

/-- **The coordinates of an oriented letter are orthonormal** (Theorem 14.1): the dual letter reads the
conjugate coordinates on the reversed word. -/
theorem orEmbed_isometry {n : ℕ}
    (iso : ∀ a b, a < dim n → b < dim n → ∑ c : Fin (fine n).length → Colour,
      star (embed n a (List.ofFn c)) * embed n b (List.ofFn c) = if a = b then 1 else 0)
    (o : Bool) (a b : ℕ) (ha : a < dim n) (hb : b < dim n) :
    ∑ c : Fin (orFine fine (n, o)).length → Colour,
      star (orEmbed embed (n, o) a (List.ofFn c)) * orEmbed embed (n, o) b (List.ofFn c) = if a = b then 1 else 0 := by
  cases o
  · exact iso a b ha hb
  · have hl : (orFine fine (n, true)).length = (fine n).length := by simp [orFine]
    rw [sum_ofFn_length hl (fun L => star (orEmbed embed (n, true) a L) * orEmbed embed (n, true) b L)]
    simp only [orEmbed, ite_true, star_star]
    rw [sum_ofFn_reverse (fine n).length (fun L => embed n a L * star (embed n b L))]
    rw [Finset.sum_congr rfl fun c _ => mul_comm _ _, iso b a hb ha]
    by_cases h : a = b
    · subst h; simp
    · simp [h, Ne.symm h]

/-- **The coordinates of a word are orthonormal** (Theorem 14.1). -/
theorem wordEmbed_isometry {letters : List ℕ}
    (iso : ∀ n ∈ letters, ∀ a b, a < dim n → b < dim n → ∑ c : Fin (fine n).length → Colour,
      star (embed n a (List.ofFn c)) * embed n b (List.ofFn c) = if a = b then 1 else 0) :
    ∀ (W : Word), (∀ a ∈ W, a.1 ∈ letters) → ∀ o x, Valid dim W o → Valid dim W x →
      ∑ y : Fin (wordFine fine W).length → Colour,
        star (wordEmbed fine embed W o (List.ofFn y)) * wordEmbed fine embed W x (List.ofFn y) =
          if o = x then 1 else 0
  | [], _, o, x, vo, vx => by
      cases vo
      cases vx
      change ∑ y : Fin 0 → Colour, _ = _
      rw [Fintype.sum_unique]
      show star (wordEmbed fine embed [] [] []) * wordEmbed fine embed [] [] [] = 1
      simp [wordEmbed]
  | a :: W, old, o, x, vo, vx => by
      rcases vo with _ | ⟨ho, vo'⟩
      rcases vx with _ | ⟨hx, vx'⟩
      rename_i o₁ o' x₁ x'
      have ha : a.1 ∈ letters := old a List.mem_cons_self
      have ih := wordEmbed_isometry iso W (fun b hb => old b (List.mem_cons_of_mem a hb)) o' x' vo' vx'
      have hl : (wordFine fine (a :: W)).length = (orFine fine a).length + (wordFine fine W).length := by
        simp [wordFine]
      have hsum := sum_ofFn_length hl (fun L => star (wordEmbed fine embed (a :: W) (o₁ :: o') L) *
        wordEmbed fine embed (a :: W) (x₁ :: x') L)
      have happ := sum_ofFn_append (orFine fine a).length (wordFine fine W).length
        (fun L => star (wordEmbed fine embed (a :: W) (o₁ :: o') L) * wordEmbed fine embed (a :: W) (x₁ :: x') L)
      rw [hsum, happ]
      have split : ∀ (y₁ : Fin (orFine fine a).length → Colour) (y₂ : Fin (wordFine fine W).length → Colour)
          (u : ℕ) (u' : List ℕ), wordEmbed fine embed (a :: W) (u :: u') (List.ofFn y₁ ++ List.ofFn y₂) =
            orEmbed embed a u (List.ofFn y₁) * wordEmbed fine embed W u' (List.ofFn y₂) := by
        intro y₁ y₂ u u'
        simp only [wordEmbed]
        rw [List.take_left' (by simp), List.drop_left' (by simp)]
      simp only [split]
      have single := orEmbed_isometry (embed := embed) (dim := dim) (fine := fine) (n := a.1)
        (iso a.1 ha) a.2 o₁ x₁ ho hx
      calc
        _ = (∑ y₁ : Fin (orFine fine a).length → Colour, star (orEmbed embed a o₁ (List.ofFn y₁)) *
              orEmbed embed a x₁ (List.ofFn y₁)) *
            ∑ y₂ : Fin (wordFine fine W).length → Colour, star (wordEmbed fine embed W o' (List.ofFn y₂)) *
              wordEmbed fine embed W x' (List.ofFn y₂) := by
          rw [Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun y₂ _ => ?_
          rw [star_mul']
          ring
        _ = _ := by
          rw [ih, single]
          by_cases h₁ : o₁ = x₁ <;> by_cases h₂ : o' = x' <;> simp [h₁, h₂]

end Isometry

omit [StarRing K'] in
/-- A placed operator on a word is read on the exact physical word and current word of the word. -/
theorem PlacedWordOperator.exact {W : Word} {F : List Colour → List Colour → K'}
    (h : PlacedWordOperator ι fine current W F) :
    ∃ c : K', c ≠ 0 ∧ ∃ G : MarkedRectangularOperator R (wordFine fine W).get (wordFine fine W).get
        (currentAt R (wordCurrent R current W)) (currentAt R (wordCurrent R current W)),
      ∀ y z, ι (G.table y z) = c * F (List.ofFn y) (List.ofFn z) := by
  obtain ⟨b, v, pv, G, c, hc, hv, hpv, hG⟩ := h
  have hb : (wordFine fine W).length = b := by rw [← hv]; simp
  have hw : v ∘ Fin.cast hb = (wordFine fine W).get := by
    funext i
    simp only [Function.comp_apply, List.get_eq_getElem]
    rw [← List.getElem_of_eq hv (by simpa [hb] using i.isLt), List.getElem_ofFn]
    rfl
  have hp : pv ∘ Fin.cast hb = currentAt R (wordCurrent R current W) := by
    funext i
    simp only [Function.comp_apply, currentAt]
    rw [← hpv]
    have hi : i.val < (List.ofFn pv).length := by simpa [hb] using i.isLt
    rw [List.getD_eq_getElem _ _ hi, List.getElem_ofFn]
    rfl
  refine ⟨c, hc, recastOperator G hb hb hw hw hp hp, fun y z => ?_⟩
  rw [recastOperator_table, hG, ofFn_comp_cast, ofFn_comp_cast]

end SymPlGH.Record.Direct
