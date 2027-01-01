module

public import SymPlGH.Evaluation.Odd.Record.Member.MemberRead
public import SymPlGH.Evaluation.Odd.Record.CopiesChain

/-!
# Tensor products of letter elements along a word

See Section 15.

Elements are transported along equalities of words (`castW`); the tensor product of elements is associative up to this
transport (`sTen_assoc`). A list of letter members gives two products along a word: the product `rten` of the letter
elements nested to the right (the form of an expansion of a generator state over its own word), and the product `lten`
of an element `E` of a prefix with the letter elements of the following letters, nested to the left (the form of the
chain of the prefixes). They agree up to transport (`lten_eq_sTen_rten`).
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

namespace VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (W : VerificationData R laws)

/-! ## Transport along equalities of words -/

/-- **The transport of an element along an equality of words.** -/
def castW {K K' : List (Fin W.pieces)} (h : K = K') : W.St laws K →ₗ[L.K] W.St laws K' where
  toFun y := ocast R rfl (congrArg (R.jflat W.base) h) y
  map_add' x y := by subst h; rfl
  map_smul' c x := by subst h; rfl

/-- Casting a state along an equality of words is the cast of its map along the flattened words. -/
theorem castW_apply {K K' : List (Fin W.pieces)} (h : K = K') (y : W.St laws K) :
    W.castW h y = ocast R rfl (congrArg (R.jflat W.base) h) y := rfl

/-- Casting along `rfl` does nothing. -/
theorem castW_rfl {K : List (Fin W.pieces)} (y : W.St laws K) : W.castW rfl y = y := rfl

/-- Two casts compose. -/
theorem castW_castW {K K' K'' : List (Fin W.pieces)} (h₁ : K = K') (h₂ : K' = K'') (y : W.St laws K) :
    W.castW h₂ (W.castW h₁ y) = W.castW (h₁.trans h₂) y := by
  subst h₁ h₂
  rfl

/-- A cast state is heterogeneously equal to the state. -/
theorem castW_heq {K K' : List (Fin W.pieces)} (h : K = K') (y : W.St laws K) : HEq (W.castW h y) y := by
  subst h
  rfl

/-- The state tensor respects heterogeneous equality. -/
theorem heq_sTen {K₁ K₁' K₂ K₂' : List (Fin W.pieces)} (h₁ : K₁ = K₁') (h₂ : K₂ = K₂') {x : W.St laws K₁}
    {x' : W.St laws K₁'} {y : W.St laws K₂} {y' : W.St laws K₂'} (hx : HEq x x') (hy : HEq y y') :
    HEq (W.sTen x y) (W.sTen x' y') := by
  subst h₁ h₂
  cases hx
  cases hy
  rfl

/-- The state tensor with a cast right factor. -/
theorem sTen_castW_right {K₁ K₂ K₂' : List (Fin W.pieces)} (h : K₂ = K₂') (x : W.St laws K₁) (y : W.St laws K₂) :
    W.sTen x (W.castW h y) = W.castW (congrArg (K₁ ++ ·) h) (W.sTen x y) := by
  subst h
  rfl

/-- **The tensor product of elements is associative**, up to the transport along the associativity of words. -/
theorem sTen_assoc {K₁ K₂ K₃ : List (Fin W.pieces)} (x : W.St laws K₁) (y : W.St laws K₂) (z : W.St laws K₃) :
    W.sTen (W.sTen x y) z = W.castW (List.append_assoc K₁ K₂ K₃).symm (W.sTen x (W.sTen y z)) := by
  simp only [sTen]
  rw [castW_apply, otensor_ocast_left, otensor_ocast_right, otensor_assoc, ocast_ocast, ocast_ocast, ocast_ocast,
    ocast_ocast]

/-! ## Products of letter elements -/

variable (xs : (b : Fin W.pieces) → ℕ → W.St laws [b])

/-- **The product of letter elements along a nonempty word, nested to the right**: `x_{h_0} ⊗ (x_{h_1} ⊗ ⋯)`. -/
def rten1 : (b : Fin W.pieces) → (w : List (Fin W.pieces)) → List ℕ → W.St laws (b :: w)
  | b, [], h => xs b (h.getD 0 0)
  | b, c :: w, h => W.sTen (xs b (h.getD 0 0)) (rten1 c w h.tail)

/-- The right tensor with one more letter. -/
theorem rten1_snoc (b : Fin W.pieces) (w : List (Fin W.pieces)) (c : Fin W.pieces) (h : List ℕ) :
    W.rten1 xs b (w ++ [c]) h =
      W.castW List.cons_append (W.sTen (W.rten1 xs b w h) (xs c (h.getD (w.length + 1) 0))) := by
  induction w generalizing b h with
  | nil => cases h <;> rfl
  | cons c' w ih =>
    have e : W.rten1 xs b (c' :: w) h = W.sTen (xs b (h.getD 0 0)) (W.rten1 xs c' w h.tail) := rfl
    show W.sTen (xs b (h.getD 0 0)) (W.rten1 xs c' (w ++ [c]) h.tail) = _
    rw [e, ih c' h.tail, sTen_castW_right, sTen_assoc, castW_castW]
    have hh : h.tail.getD (w.length + 1) 0 = h.getD ((c' :: w).length + 1) 0 := by
      cases h <;> simp
    rw [hh]

variable (a : ℕ → Fin W.pieces)

/-- **The product of an element of a prefix with the letter elements of the next `j` letters, nested to the left**,
the letter `p + i` carrying the member `h_i`. -/
def lten (p : ℕ) (h : List ℕ) : ∀ j, W.St laws (pfx a p) → W.St laws (pfx a (p + j))
  | 0, E => E
  | j + 1, E => W.sTen (lten p h j E) (xs (a (p + j)) (h.getD j 0))

end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (W : VerShared R laws)
variable (a : ℕ → Fin W.pieces)

/-- If `a` reads `b :: w` from position `p` on, the prefix of length `p + |w| + 1` is the prefix of
    length `p` followed by `b :: w`. -/
theorem pfx_add_eq (p : ℕ) (b : Fin W.pieces) (w : List (Fin W.pieces))
    (hab : ∀ i (hi : i < w.length + 1), a (p + i) = (b :: w)[i]) : pfx a (p + (w.length + 1)) = pfx a p ++ (b :: w) := by
  induction w using List.reverseRecOn with
  | nil =>
    have := hab 0 (by simp)
    simp only [List.getElem_cons_zero, Nat.add_zero] at this
    show pfx a p ++ [a p] = pfx a p ++ [b]
    rw [this]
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
    rw [List.length_append, List.length_singleton]
    show pfx a (p + (w.length + 1)) ++ [a (p + (w.length + 1))] = _
    rw [ih hw, hc, List.append_assoc, List.cons_append]

end VerShared

namespace VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (W : VerificationData R laws)
variable (xs : (b : Fin W.pieces) → ℕ → W.St laws [b])
variable (a : ℕ → Fin W.pieces)

/-- **The left-nested and the right-nested products agree** up to transport: when the letters `p, …, p + |w|` of `a`
are `b :: w`, the product `lten` of `E` with the letter elements is the tensor product of `E` with `rten1`. -/
theorem lten_heq_sTen_rten (p : ℕ) (h : List ℕ) (E : W.St laws (pfx a p)) (b : Fin W.pieces) (w : List (Fin W.pieces))
    (hab : ∀ i (hi : i < w.length + 1), a (p + i) = (b :: w)[i]) :
    HEq (W.lten xs a p h (w.length + 1) E) (W.sTen E (W.rten1 xs b w h)) := by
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
    show HEq (W.sTen (W.lten xs a p h (w.length + 1) E) (xs (a (p + (w.length + 1))) (h.getD (w.length + 1) 0))) _
    have step1 : HEq (W.sTen (W.lten xs a p h (w.length + 1) E)
        (xs (a (p + (w.length + 1))) (h.getD (w.length + 1) 0)))
        (W.sTen (W.sTen E (W.rten1 xs b w h)) (xs c (h.getD (w.length + 1) 0))) :=
      heq_sTen W (W.pfx_add_eq a p b w hw) (congrArg (fun x => [x]) hc) (ih hw) (by rw [hc])
    have step2 : HEq (W.sTen (W.sTen E (W.rten1 xs b w h)) (xs c (h.getD (w.length + 1) 0)))
        (W.sTen E (W.castW List.cons_append (W.sTen (W.rten1 xs b w h) (xs c (h.getD (w.length + 1) 0))))) := by
      rw [sTen_assoc]
      exact (castW_heq W _ _).trans (heq_sTen W rfl rfl HEq.rfl (castW_heq W _ _).symm)
    exact step1.trans step2

/-- **The left-nested and the right-nested products agree**, with the transport written out. -/
theorem lten_eq_sTen_rten (p : ℕ) (h : List ℕ) (E : W.St laws (pfx a p)) (b : Fin W.pieces) (w : List (Fin W.pieces))
    (hab : ∀ i (hi : i < w.length + 1), a (p + i) = (b :: w)[i]) :
    W.castW (W.pfx_add_eq a p b w hab) (W.lten xs a p h (w.length + 1) E) = W.sTen E (W.rten1 xs b w h) :=
  eq_of_heq ((castW_heq W _ _).trans (W.lten_heq_sTen_rten xs a p h E b w hab))

end VerificationData

end SymPlGH.Evaluation.Odd.Record
