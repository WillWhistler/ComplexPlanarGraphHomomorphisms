module

public import SymPlGH.Evaluation.Ordinary.Record.Flatten

/-!
# Plane expressions as strand programs, with several strands per letter

A list of scalar factors is built and the two matrix slots are drawn on each ribbon; in counterclockwise order at
`Z = XY` the ports are `Z, X, Y`, the slots `Z.r` and `X.r`, `X.c` and `Y.r`, `Y.c` and `Z.c` are paired as in matrix
multiplication, and a multiplicity of `X` follows its own path (Lemma 17.27): every letter `a` is drawn as `s a`
strands, each carrying one coordinate in
`Fin d`, and its coordinate space is `Fin (d ^ s a)`, read as the list of its strand coordinates
(`digits`). A coupon is given by a strand program on the strands of its words (`RibbonFormS`), and
a plane expression is the strand program obtained by running the programs of its pieces in order
(`flattenSt`), the right factor of a tensor product shifted past the strands of the left factor.
Its kernel is the value of the expression (`flattenSt_spec`), and a closed expression has the value
of its strand program (`value_eq_strandValueSt`).

Strand moves change the width by `0` or `± 2`, so the strand counts of the input and the output
word of every coupon have the same parity (`strandLen_parity`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open scoped BigOperators Matrix Kronecker
open SymPlGH.Evaluation.Odd.Record

namespace Strand

variable {K : Type} [CommRing K] {d : ℕ} [NeZero d] (par : Fin d → ZMod 2)
variable {n : ℕ} (s : Fin n → ℕ)

/-- The dimension of a letter with `s a` strands. -/
abbrev strandDim (a : Fin n) : ℕ := d ^ s a

/-- The strand coordinates of a coordinate of the letter `a`. -/
def digits (a : Fin n) (i : Fin (d ^ s a)) : List (Fin d) := List.ofFn (finFunctionFinEquiv.symm i)

/-- The digit list of a letter index has one digit per strand of the letter. -/
theorem length_digits (a : Fin n) (i : Fin (d ^ s a)) : (digits s a i).length = s a := by
  simp [digits]

/-- The number of strands of a word. -/
def strandLen (w : List (Fin n)) : ℕ := (w.map s).sum

/-- The empty word has no strands. -/
theorem strandLen_nil : strandLen s [] = 0 := rfl

/-- The strands of `a :: w` are those of `a` and of `w`. -/
theorem strandLen_cons (a : Fin n) (w : List (Fin n)) : strandLen s (a :: w) = s a + strandLen s w := by
  simp [strandLen]

/-- The strand length of a concatenation is the sum. -/
theorem strandLen_append (u v : List (Fin n)) : strandLen s (u ++ v) = strandLen s u + strandLen s v := by
  simp [strandLen]

/-- The strand coordinates of a coordinate of a word. -/
def toListS : ∀ w : List (Fin n), WordIdx (strandDim (d := d) s) w → List (Fin d)
  | [], _ => []
  | a :: w, i => digits s a i.1 ++ toListS w i.2

/-- The strand list of a word index has the strand length of the word. -/
theorem length_toListS : ∀ (w : List (Fin n)) (i : WordIdx (strandDim (d := d) s) w),
    (toListS s w i).length = strandLen s w
  | [], _ => rfl
  | a :: w, i => by
    simp only [toListS, List.length_append, length_digits, length_toListS w i.2, strandLen_cons]

/-- The strand list of an index on a concatenated word is the concatenation. -/
theorem toListS_append : ∀ (u u' : List (Fin n)) (i : WordIdx (strandDim (d := d) s) (u ++ u')),
    toListS s (u ++ u') i = toListS s u (appendEquiv (strandDim (d := d) s) u u' i).1 ++
      toListS s u' (appendEquiv (strandDim (d := d) s) u u' i).2
  | [], _, _ => rfl
  | _ :: u, u', i => by
    obtain ⟨a, r⟩ := i
    simp only [List.cons_append, toListS, toListS_append u u' r, List.append_assoc]
    rfl

/-- Taking digits is injective. -/
theorem digits_injective (a : Fin n) : Function.Injective (digits (d := d) s a) := by
  intro i j h
  have := List.ofFn_injective h
  exact finFunctionFinEquiv.symm.injective this

/-- Listing the strand colours of a word index is injective. -/
theorem toListS_injective : ∀ (w : List (Fin n)), Function.Injective (toListS (d := d) s w)
  | [], _, _, _ => rfl
  | a :: w, ⟨i, r⟩, ⟨j, t⟩, h => by
    simp only [toListS] at h
    have hl : (digits s a i).length = (digits s a j).length := by rw [length_digits, length_digits]
    obtain ⟨h₁, h₂⟩ := List.append_inj h hl
    rw [digits_injective s a h₁, toListS_injective w h₂]

/-- A sum over the functions on `Fin (p + q)` splits into the two blocks. -/
theorem sum_ofFn_add (p q : ℕ) (f : List (Fin d) → K) :
    ∑ z : Fin (p + q) → Fin d, f (List.ofFn z) =
      ∑ x : Fin p → Fin d, ∑ y : Fin q → Fin d, f (List.ofFn x ++ List.ofFn y) := by
  rw [← (Fin.appendEquiv p q).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  simp [Fin.appendEquiv]

/-- A sum over the coordinates of a word is a sum over the lists of its strand length. -/
theorem sum_toListS : ∀ (w : List (Fin n)) (f : List (Fin d) → K),
    ∑ i : WordIdx (strandDim (d := d) s) w, f (toListS s w i) =
      ∑ z : Fin (strandLen s w) → Fin d, f (List.ofFn z)
  | [], f => by
    show ∑ _i : Unit, f [] = ∑ z : Fin 0 → Fin d, f (List.ofFn z)
    rw [Fintype.sum_unique, Fintype.sum_unique]
    rfl
  | a :: w, f => by
    rw [Fintype.sum_prod_type]
    have e : strandLen s (a :: w) = s a + strandLen s w := strandLen_cons s a w
    rw [show (∑ z : Fin (strandLen s (a :: w)) → Fin d, f (List.ofFn z)) =
        ∑ z : Fin (s a + strandLen s w) → Fin d, f (List.ofFn z) by rw [e]]
    rw [sum_ofFn_add]
    rw [← (finFunctionFinEquiv (m := d) (n := s a)).symm.sum_comp
      (fun x => ∑ y : Fin (strandLen s w) → Fin d, f (List.ofFn x ++ List.ofFn y))]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [toListS]
    rw [sum_toListS w (fun l => f (digits s a i ++ l))]
    rfl

/-! ## Flattening -/

variable {S : CouponSignature n}

/-- **Ribbon form of the coupons on their strands**: every coupon matrix is the kernel of a strand
program on the strands of its words. -/
structure RibbonFormS (mat : ∀ k, Matrix (WordIdx (strandDim (d := d) s) (S.output k))
    (WordIdx (strandDim (d := d) s) (S.input k)) K) (prog : Fin S.coupons → List (Move K d)) : Prop where
  inRange : ∀ k, InRange (prog k) (strandLen s (S.input k))
  widthOut : ∀ k, Strand.widthOut (prog k) (strandLen s (S.input k)) = strandLen s (S.output k)
  mat_eq : ∀ k y x, mat k y x = kern par (prog k) (toListS s _ y) (toListS s _ x)

variable {mat : ∀ k, Matrix (WordIdx (strandDim (d := d) s) (S.output k))
    (WordIdx (strandDim (d := d) s) (S.input k)) K} {prog : Fin S.coupons → List (Move K d)}

end Strand

end SymPlGH.Evaluation.Ordinary.TypedRecord
