module

public import SymPlGH.Evaluation.Odd.Record.Compiler
public import SymPlGH.Evaluation.Odd.Record.ComplexDatum

/-!
# The mirror of a record datum: the planar reflection

Lemma 15.23 (the norms and kernels are doubled diagrams: a state with its
mirror), Lemma 13.27. The planar reflection of a coupon reverses the order of its letters,
replaces every letter by its dual and conjugates the entries; inputs stay inputs and outputs stay
outputs. A datum is closed under it when every coupon has a mirror coupon (`Mirror`):

    couponIn (mirror k) = (couponIn k)ᵛ,   couponOut (mirror k) = (couponOut k)ᵛ,
    coupon (mirror k) (rev y) (rev x) = conj (coupon k y x),

with `wᵛ = (w.reverse).map dual`, `rev` the reversal of index tuples (`revIdx`), the coordinates of a
dual letter identified with those of the letter. The genuine cups and caps are their own mirrors.
The adjoint of a diagram is its reflection with every output bent to an input by the cups and caps.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)

section Words

variable {n : ℕ} (dim : Fin n → ℕ) (dual : Fin n → Fin n)

/-- Reversing `a :: w` and mapping the duality gives the reversed dual of `w` followed by `aᵛ`. -/
theorem reverse_cons_map (a : Fin n) (w : List (Fin n)) :
    (a :: w).reverse.map dual = w.reverse.map dual ++ [dual a] := by
  simp

/-- **The reversed index tuple**: the coordinates of `w` read as those of `wᵛ = (w.reverse).map dual`,
a letter and its dual having the same dimension. -/
def revIdx (hd : ∀ a, dim (dual a) = dim a) :
    ∀ w : List (Fin n), WordIdx dim w → WordIdx dim (w.reverse.map dual)
  | [], _ => ()
  | a :: w, x => cast (congrArg (WordIdx dim) (reverse_cons_map dual a w).symm)
      ((appendEquiv dim (w.reverse.map dual) [dual a]).symm
        (revIdx hd w x.2, (Fin.cast (hd a).symm x.1, ())))

/-- For an involutive duality, the reversed dual of `[a, aᵛ]` is `[a, aᵛ]`. -/
theorem reverse_map_pair (hdd : ∀ a, dual (dual a) = a) (a : Fin n) :
    [a, dual a].reverse.map dual = [a, dual a] := by
  simp [hdd a]

/-- For an involutive duality, the reversed dual of `[aᵛ, a]` is `[aᵛ, a]`. -/
theorem reverse_map_pair' (hdd : ∀ a, dual (dual a) = a) (a : Fin n) :
    [dual a, a].reverse.map dual = [dual a, a] := by
  simp [hdd a]

end Words

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L)

/-- **The datum is closed under the planar reflection** (Lemmas 13.27 and 15.23): every coupon has a
mirror coupon on the reversed dual words, whose entries at the reversed tuples are the conjugates;
the mirror is an involution; the cups and caps are their own mirrors. -/
structure Mirror where
  /-- The mirror coupon. -/
  mirror : Fin R.coupons → Fin R.coupons
  /-- A letter and its dual have the same dimension. -/
  dual_dim : ∀ a, R.letterDim (R.dual a) = R.letterDim a
  /-- The dual of letters is an involution. -/
  dual_dual : ∀ a, R.dual (R.dual a) = a
  /-- The mirror is an involution. -/
  mirror_mirror : ∀ k, mirror (mirror k) = k
  /-- The inputs of the mirror: the reversed dual word. -/
  mirror_in : ∀ k, R.couponIn (mirror k) = (R.couponIn k).reverse.map R.dual
  /-- The outputs of the mirror: the reversed dual word. -/
  mirror_out : ∀ k, R.couponOut (mirror k) = (R.couponOut k).reverse.map R.dual
  /-- The entries of the mirror at the reversed tuples are the conjugate entries. -/
  coupon_mirror : ∀ k (y : WordIdx R.letterDim (R.couponOut k)) (x : WordIdx R.letterDim (R.couponIn k)),
    R.coupon (mirror k)
        (cast (congrArg (WordIdx R.letterDim) (mirror_out k).symm) (revIdx R.letterDim R.dual dual_dim _ y))
        (cast (congrArg (WordIdx R.letterDim) (mirror_in k).symm) (revIdx R.letterDim R.dual dual_dim _ x)) =
      R.conj (R.coupon k y x)
  /-- The cup of a letter is its own mirror. -/
  cup_mirror : ∀ a (y : WordIdx R.letterDim [a, R.dual a]),
    R.cup a (cast (congrArg (WordIdx R.letterDim) (reverse_map_pair R.dual dual_dual a))
      (revIdx R.letterDim R.dual dual_dim _ y)) () = R.conj (R.cup a y ())
  /-- The cap of a letter is its own mirror. -/
  cap_mirror : ∀ a (x : WordIdx R.letterDim [R.dual a, a]),
    R.cap a () (cast (congrArg (WordIdx R.letterDim) (reverse_map_pair' R.dual dual_dual a))
      (revIdx R.letterDim R.dual dual_dim _ x)) = R.conj (R.cap a () x)

end RecordDatum

namespace ComplexRecordData

variable (C : ComplexRecordData)

/-- **The complex datum is closed under the planar reflection**: as `RecordDatum.Mirror`, with the
complex conjugate. -/
structure Mirror where
  /-- The mirror coupon. -/
  mirror : Fin C.coupons → Fin C.coupons
  /-- A letter and its dual have the same dimension. -/
  dual_dim : ∀ a, C.letterDim (C.dual a) = C.letterDim a
  /-- The dual of letters is an involution. -/
  dual_dual : ∀ a, C.dual (C.dual a) = a
  /-- The mirror is an involution. -/
  mirror_mirror : ∀ k, mirror (mirror k) = k
  /-- The inputs of the mirror: the reversed dual word. -/
  mirror_in : ∀ k, C.couponIn (mirror k) = (C.couponIn k).reverse.map C.dual
  /-- The outputs of the mirror: the reversed dual word. -/
  mirror_out : ∀ k, C.couponOut (mirror k) = (C.couponOut k).reverse.map C.dual
  /-- The entries of the mirror at the reversed tuples are the conjugate entries. -/
  coupon_mirror : ∀ k (y : WordIdx C.letterDim (C.couponOut k)) (x : WordIdx C.letterDim (C.couponIn k)),
    C.coupon (mirror k)
        (cast (congrArg (WordIdx C.letterDim) (mirror_out k).symm) (revIdx C.letterDim C.dual dual_dim _ y))
        (cast (congrArg (WordIdx C.letterDim) (mirror_in k).symm) (revIdx C.letterDim C.dual dual_dim _ x)) =
      starRingEnd ℂ (C.coupon k y x)
  /-- The cup of a letter is its own mirror. -/
  cup_mirror : ∀ a (y : WordIdx C.letterDim [a, C.dual a]),
    C.cup a (cast (congrArg (WordIdx C.letterDim) (reverse_map_pair C.dual dual_dual a))
      (revIdx C.letterDim C.dual dual_dim _ y)) () = starRingEnd ℂ (C.cup a y ())
  /-- The cap of a letter is its own mirror. -/
  cap_mirror : ∀ a (x : WordIdx C.letterDim [C.dual a, a]),
    C.cap a () (cast (congrArg (WordIdx C.letterDim) (reverse_map_pair' C.dual dual_dual a))
      (revIdx C.letterDim C.dual dual_dim _ x)) = starRingEnd ℂ (C.cap a () x)

variable {C}

/-- For an entry `z` of the complex data, the lifted conjugation agrees with complex conjugation at
`z`. -/
theorem lift_conj_of_mem {L : ExactFieldPresentation} {f : ℂ → L.K} {conj : L.K →+* L.K}
    (hf : ∀ z ∈ C.entries, L.complexEmbedding (f z) = z)
    (hconj : ∀ z, L.complexEmbedding (conj z) = starRingEnd ℂ (L.complexEmbedding z))
    {z : ℂ} (hz : z ∈ C.entries) (hz' : starRingEnd ℂ z ∈ C.entries) :
    f (starRingEnd ℂ z) = conj (f z) := by
  apply L.complexEmbedding.injective
  rw [hf _ hz', hconj, hf _ hz]

/-- **The mirror of the lifted datum** (Section 15): the reflection transfers through a section `f`
of the complex embedding on the entries and a conjugation of `L` compatible with it. -/
def Mirror.lift (M : C.Mirror) (L : ExactFieldPresentation) (f : ℂ → L.K) (conj : L.K →+* L.K)
    (hf : ∀ z ∈ C.entries, L.complexEmbedding (f z) = z)
    (hconj : ∀ z, L.complexEmbedding (conj z) = starRingEnd ℂ (L.complexEmbedding z)) :
    (C.lift L f conj).Mirror where
  mirror := M.mirror
  dual_dim := M.dual_dim
  dual_dual := M.dual_dual
  mirror_mirror := M.mirror_mirror
  mirror_in := M.mirror_in
  mirror_out := M.mirror_out
  coupon_mirror k y x := by
    show f (C.coupon _ _ _) = conj (f (C.coupon k y x))
    rw [M.coupon_mirror k y x]
    refine lift_conj_of_mem hf hconj (C.coupon_mem k y x) ?_
    rw [← M.coupon_mirror k y x]
    exact C.coupon_mem _ _ _
  cup_mirror a y := by
    show f (C.cup a _ ()) = conj (f (C.cup a y ()))
    rw [M.cup_mirror a y]
    refine lift_conj_of_mem hf hconj (C.cup_mem a y ()) ?_
    rw [← M.cup_mirror a y]
    exact C.cup_mem _ _ _
  cap_mirror a x := by
    show f (C.cap a () _) = conj (f (C.cap a () x))
    rw [M.cap_mirror a x]
    refine lift_conj_of_mem hf hconj (C.cap_mem a () x) ?_
    rw [← M.cap_mirror a x]
    exact C.cap_mem _ _ _

end ComplexRecordData

end SymPlGH.Evaluation.Odd.Record
