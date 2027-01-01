module

public import SymPlGH.Evaluation.Odd.Record.ElemTensor
public import SymPlGH.Evaluation.Odd.Record.OpenEndAt

/-!
# Tensor products of letter elements along a word, over an abstract action

See Section 15.

The elements of the words over a neutral side `A` (`PhaseAction.St`) are transported along equalities of words
(`PhaseAction.castW`); their tensor product is associative up to this transport (`PhaseAction.sTen_assoc`). A list of
letter members gives two products along a word: the product `rten1` of the letter elements nested to the right (the
form of an expansion of a generator state over its own word), and the product `lten` of an element `E` of a prefix
with the letter elements of the following letters, nested to the left (the form of the chain of the prefixes). They
agree up to transport (`PhaseAction.lten_eq_sTen_rten`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Statement
open RecordDatum
open scoped BigOperators
open CombExt (pfx clsPfx length_pfx getElem_pfx clsPfx_refines)

namespace PhaseAction

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}
  (A : PhaseAction V)

/-! ## Transport along equalities of words -/

/-- **The transport of an element along an equality of words.** -/
def castW {K K' : List (Fin V.pieces)} (h : K = K') : A.St K →ₗ[L.K] A.St K' where
  toFun y := ocast R rfl (congrArg A.nw h) y
  map_add' x y := by subst h; rfl
  map_smul' c x := by subst h; rfl

/-- Casting a state along an equality of words is the cast of its map along the neutral words. -/
theorem castW_apply {K K' : List (Fin V.pieces)} (h : K = K') (y : A.St K) :
    A.castW h y = ocast R rfl (congrArg A.nw h) y := rfl

/-- Casting along `rfl` does nothing. -/
theorem castW_rfl {K : List (Fin V.pieces)} (y : A.St K) : A.castW rfl y = y := rfl

/-- Two casts compose. -/
theorem castW_castW {K K' K'' : List (Fin V.pieces)} (h₁ : K = K') (h₂ : K' = K'') (y : A.St K) :
    A.castW h₂ (A.castW h₁ y) = A.castW (h₁.trans h₂) y := by
  subst h₁ h₂
  rfl

/-- A cast state is heterogeneously equal to the state. -/
theorem castW_heq {K K' : List (Fin V.pieces)} (h : K = K') (y : A.St K) : HEq (A.castW h y) y := by
  subst h
  rfl

/-- The state tensor respects heterogeneous equality. -/
theorem heq_sTen {K₁ K₁' K₂ K₂' : List (Fin V.pieces)} (h₁ : K₁ = K₁') (h₂ : K₂ = K₂') {x : A.St K₁}
    {x' : A.St K₁'} {y : A.St K₂} {y' : A.St K₂'} (hx : HEq x x') (hy : HEq y y') :
    HEq (A.sTen x y) (A.sTen x' y') := by
  subst h₁ h₂
  cases hx
  cases hy
  rfl

/-- The state tensor with a cast right factor. -/
theorem sTen_castW_right {K₁ K₂ K₂' : List (Fin V.pieces)} (h : K₂ = K₂') (x : A.St K₁) (y : A.St K₂) :
    A.sTen x (A.castW h y) = A.castW (congrArg (K₁ ++ ·) h) (A.sTen x y) := by
  subst h
  rfl

/-- **The tensor product of elements is associative**, up to the transport along the associativity of words. -/
theorem sTen_assoc {K₁ K₂ K₃ : List (Fin V.pieces)} (x : A.St K₁) (y : A.St K₂) (z : A.St K₃) :
    A.sTen (A.sTen x y) z = A.castW (List.append_assoc K₁ K₂ K₃).symm (A.sTen x (A.sTen y z)) := by
  simp only [sTen]
  rw [castW_apply, otensor_ocast_left, otensor_ocast_right, otensor_assoc, ocast_ocast, ocast_ocast, ocast_ocast,
    ocast_ocast]

/-- Open-end elements are invariant under casting the word. -/
theorem isOE_castW {K K' : List (Fin V.pieces)} (h : K = K') {y : A.St K} (hy : A.IsOE K y) :
    A.IsOE K' (A.castW h y) := by
  subst h
  exact hy

/-! ## Products of letter elements -/

variable (xs : (b : Fin V.pieces) → ℕ → A.St [b])

/-- **The product of letter elements along a nonempty word, nested to the right**: `x_{h_0} ⊗ (x_{h_1} ⊗ ⋯)`. -/
def rten1 : (b : Fin V.pieces) → (w : List (Fin V.pieces)) → List ℕ → A.St (b :: w)
  | b, [], h => xs b (h.getD 0 0)
  | b, c :: w, h => A.sTen (xs b (h.getD 0 0)) (rten1 c w h.tail)

/-- The right tensor with one more letter. -/
theorem rten1_snoc (b : Fin V.pieces) (w : List (Fin V.pieces)) (c : Fin V.pieces) (h : List ℕ) :
    A.rten1 xs b (w ++ [c]) h =
      A.castW List.cons_append (A.sTen (A.rten1 xs b w h) (xs c (h.getD (w.length + 1) 0))) := by
  induction w generalizing b h with
  | nil => cases h <;> rfl
  | cons c' w ih =>
    have e : A.rten1 xs b (c' :: w) h = A.sTen (xs b (h.getD 0 0)) (A.rten1 xs c' w h.tail) := rfl
    show A.sTen (xs b (h.getD 0 0)) (A.rten1 xs c' (w ++ [c]) h.tail) = _
    rw [e, ih c' h.tail, sTen_castW_right, sTen_assoc, castW_castW]
    have hh : h.tail.getD (w.length + 1) 0 = h.getD ((c' :: w).length + 1) 0 := by
      cases h <;> simp
    rw [hh]

variable (a : ℕ → Fin V.pieces)

/-- **The product of an element of a prefix with the letter elements of the next `j` letters, nested to the left**,
the letter `p + i` carrying the member `h_i`. -/
def lten (p : ℕ) (h : List ℕ) : ∀ j, A.St (pfx a p) → A.St (pfx a (p + j))
  | 0, E => E
  | j + 1, E => A.sTen (lten p h j E) (xs (a (p + j)) (h.getD j 0))

/-- The left tensor of open-end elements is an open-end element. -/
theorem isOE_lten (hA : A.Laws) (hxs : ∀ b g, A.IsOE [b] (xs b g)) (p : ℕ) (h : List ℕ) (E : A.St (pfx a p))
    (hE : A.IsOE (pfx a p) E) : ∀ j, A.IsOE (pfx a (p + j)) (A.lten xs a p h j E)
  | 0 => hE
  | j + 1 => isOE_sTen hA (isOE_lten hA hxs p h E hE j) (hxs _ _)

/-- **The left-nested and the right-nested products agree** up to transport: when the letters `p, …, p + |w|` of `a`
are `b :: w`, the product `lten` of `E` with the letter elements is the tensor product of `E` with `rten1`. -/
theorem lten_heq_sTen_rten (p : ℕ) (h : List ℕ) (E : A.St (pfx a p)) (b : Fin V.pieces) (w : List (Fin V.pieces))
    (hab : ∀ i (hi : i < w.length + 1), a (p + i) = (b :: w)[i]) :
    HEq (A.lten xs a p h (w.length + 1) E) (A.sTen E (A.rten1 xs b w h)) := by
  induction w using List.reverseRecOn with
  | nil =>
    have := hab 0 (by simp)
    simp only [List.getElem_cons_zero, Nat.add_zero] at this
    subst this
    rfl
  | append_singleton w c ih =>
    have hw : ∀ i (hi : i < w.length + 1), a (p + i) = (b :: w)[i] := fun i hi => by
      have := hab i (by simp; omega)
      rw [this]
      simp only [List.getElem_cons]
      split
      · rfl
      · exact List.getElem_append_left _
    have hc := hab (w.length + 1) (by simp)
    rw [show (b :: (w ++ [c]))[w.length + 1] = c by simp] at hc
    rw [List.length_append, List.length_singleton, rten1_snoc]
    show HEq (A.sTen (A.lten xs a p h (w.length + 1) E) (xs (a (p + (w.length + 1))) (h.getD (w.length + 1) 0))) _
    have step1 : HEq (A.sTen (A.lten xs a p h (w.length + 1) E)
        (xs (a (p + (w.length + 1))) (h.getD (w.length + 1) 0)))
        (A.sTen (A.sTen E (A.rten1 xs b w h)) (xs c (h.getD (w.length + 1) 0))) :=
      heq_sTen A (V.pfx_add_eq a p b w hw) (congrArg (fun x => [x]) hc) (ih hw) (by rw [hc])
    have step2 : HEq (A.sTen (A.sTen E (A.rten1 xs b w h)) (xs c (h.getD (w.length + 1) 0)))
        (A.sTen E (A.castW List.cons_append (A.sTen (A.rten1 xs b w h) (xs c (h.getD (w.length + 1) 0))))) := by
      rw [sTen_assoc]
      exact (castW_heq A _ _).trans (heq_sTen A rfl rfl HEq.rfl (castW_heq A _ _).symm)
    exact step1.trans step2

/-- **The left-nested and the right-nested products agree**, with the transport written out. -/
theorem lten_eq_sTen_rten (p : ℕ) (h : List ℕ) (E : A.St (pfx a p)) (b : Fin V.pieces) (w : List (Fin V.pieces))
    (hab : ∀ i (hi : i < w.length + 1), a (p + i) = (b :: w)[i]) :
    A.castW (V.pfx_add_eq a p b w hab) (A.lten xs a p h (w.length + 1) E) = A.sTen E (A.rten1 xs b w h) :=
  eq_of_heq ((castW_heq A _ _).trans (A.lten_heq_sTen_rten xs a p h E b w hab))

end PhaseAction

end SymPlGH.Evaluation.Odd.Record
