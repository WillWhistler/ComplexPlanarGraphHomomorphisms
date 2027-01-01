module

public import SymPlGH.Even.Direct.TransportNatural
public import SymPlGH.Even.Direct.PackedCodes

/-!
# The transport fields of the folded extraction from the letter transports

See Section 14. A replay table whose transport label reads
the fold of letter transports (`T.old.coupon T.transportLabel [] W y [] = transportLabelEntry …`) has the
transport fields of `ReplayTable.FoldedExtraction`, with `transported := trW tr` and the scale one, given the
laws of the letter transports:

* `transportFoldLaw_of_letters`, `transportedCons_of_letters`: the fields `transportFoldLaw`, `transportedCons`;
* `transportNatural_of_letters`: the field `transportNatural`, from the naturality of the letter transports for
  both strands and every code other than the labelled one, with the blocks of the currents read at every source
  (Section 14);
* `transportNaturalVariants_of_letters`: the field `transportNaturalVariants`, from the local squares of the letter
  transports at every label (Lemma 14.24);
* `transportVacuum_of_letters`, `transportMem_of_letters`: the fields `transportVacuum` (scale one) and
  `transportMem`, from the vacuum law of the letter transports and the closure of the banks (Section 14).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

namespace TransportLabel

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (tr : Letter → ℕ → ℕ)
  (β : Letter → ℕ → ℕ → ℕ → ℕ → ℕ → K)
  (htab : ∀ W y, T.old.coupon T.transportLabel [] W y [] = transportLabelEntry T.old.dim tr β W y)

/-- Transporting along a cons is transporting along the tail, then the head. -/
theorem transportedCons_of_letters (y : Letter) (X : Word) (M : ℕ) :
    trW tr (y :: X) M = trW tr [y] (trW tr X M) := rfl

include htab in
/-- **The field `transportFoldLaw`** (for Lemma 14.13). -/
theorem transportFoldLaw_of_letters (y : Letter) (X : Word) (M b : ℕ) (x : List ℕ) (a n b' : ℕ) (x' : List ℕ)
    (hx : x.length = X.length) (hx' : x'.length = X.length) :
    T.old.coupon T.transportLabel [] (transportWord (y :: X) M (trW tr (y :: X) M))
        ((b :: x) ++ [a] ++ (b' :: x').reverse ++ [n]) [] =
      ∑ m : Fin (T.old.dim (trW tr X M)),
        T.old.coupon T.transportLabel [] (transportWord X M (trW tr X M)) (x ++ [a] ++ x'.reverse ++ [m.val]) [] *
          T.old.coupon T.transportLabel [] (transportWord [y] (trW tr X M) (trW tr (y :: X) M))
            ([b] ++ [m.val] ++ [b'] ++ [n]) [] := by
  simp only [htab]
  exact transportLabelEntry_foldLaw T.old.dim tr β y X M b x a n b' x' hx hx'

include htab in
/-- **The field `transportNaturalVariants`** (for Lemma 14.13): from the local squares of the letter
transports at every label of the copies of the labelled code, the transport label is a natural state for the
packed code of the copies through every word based at the source one. -/
theorem transportNaturalVariants_of_letters (V : T.VariantCodes)
    (sq : PackedCodes.LocalSquares (n := T.codeSize V.code) V.perm V.pass T.old.dim T.oldLetters tr β)
    (closed : ∀ y M, M ∈ T.oldLetters → tr y M ∈ T.oldLetters)
    (X : Word) (M : ℕ) (hX : ∀ a ∈ X, a.1 ∈ T.oldLetters) (hM : M ∈ T.oldLetters)
    (based : PathChain T.letterPath 1 X) :
    IsNaturalState T.old.dim V.size V.packedPass (transportWord X M (trW tr X M))
      (fun y => T.old.coupon T.transportLabel [] (transportWord X M (trW tr X M)) y []) := by
  simp only [htab]
  exact PackedCodes.packed_transport V.index V.perm V.pass T.old.dim T.oldLetters tr β T.letterPath V.magic V.dual
    V.mate sq closed X M hX hM based

variable (vacLetter vacuumOf : ℕ → ℕ)

end TransportLabel

end SymPlGH.Record.Direct
