module

public import SymPlGH.Evaluation.Odd.Record.FusionLaws
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedReindex
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedInvariants
public import SymPlGH.Evaluation.Odd.Record.Cap.CapKernelCaps
/-!
# The tensor rule of the fused datum

Lemma 13.25 (the tensor rule of opened maps), Lemma 15.17.

The coordinates of a concatenation of words of fused letters split as those of the two words of letters
(`FuseData.idx_append`), so the renumbering `fuseMap` carries the tensor product of opened maps of the datum to that of
the fused datum (`fuseMap_otensor`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)

variable {n : ℕ} (dim : Fin n → ℕ)

/-- The coordinates of `(p q) r` read through the reassociation of `p (q r)`. -/
theorem appendEquiv_cast_assoc : ∀ (p q r : List (Fin n)) (a : WordIdx dim p) (b : WordIdx dim (q ++ r)),
    appendEquiv dim (p ++ q) r (cast (congrArg (WordIdx dim) (List.append_assoc p q r).symm)
        ((appendEquiv dim p (q ++ r)).symm (a, b))) =
      ((appendEquiv dim p q).symm (a, (appendEquiv dim q r b).1), (appendEquiv dim q r b).2)
  | [], q, r, a, b => rfl
  | x :: p, q, r, a, b => by
    obtain ⟨i, a⟩ := a
    have ih := appendEquiv_cast_assoc p q r a b
    change appendEquiv dim (x :: (p ++ q)) r (cast (congrArg (WordIdx dim)
      (congrArg (x :: ·) (List.append_assoc p q r).symm)) ((i, (appendEquiv dim p (q ++ r)).symm (a, b)) :
      WordIdx dim (x :: (p ++ (q ++ r))))) = _
    rw [wordIdx_cast_cons dim x (congrArg (x :: ·) (List.append_assoc p q r).symm) i]
    change ((i, (appendEquiv dim (p ++ q) r (cast (congrArg (WordIdx dim) (List.append_assoc p q r).symm)
        ((appendEquiv dim p (q ++ r)).symm (a, b)))).1),
      (appendEquiv dim (p ++ q) r (cast (congrArg (WordIdx dim) (List.append_assoc p q r).symm)
        ((appendEquiv dim p (q ++ r)).symm (a, b)))).2) = _
    rw [ih]
    rfl

/-- Transport of a split along an equality of the second part. -/
alias appendEquiv_symm_cast_right' := SymPlGH.Evaluation.Odd.Record.capsIdx_right

namespace RecordDatum
variable {L : ExactFieldPresentation} {R : RecordDatum L} (F : R.FuseData)

/-- **The coordinates of a concatenation of words of fused letters** split as those of the two words of letters. -/
theorem FuseData.idx_append : ∀ (U U' : List (Fin F.n)) (z : WordIdx F.dim (U ++ U')),
    appendEquiv R.letterDim (F.flat U) (F.flat U')
        (cast (congrArg (WordIdx R.letterDim) (flatWords_append F.word U U')) ((F.idx (U ++ U')).symm z)) =
      ((F.idx U).symm (appendEquiv F.dim U U' z).1, (F.idx U').symm (appendEquiv F.dim U U' z).2)
  | [], U', z => rfl
  | k :: U, U', z => by
    obtain ⟨zk, z'⟩ := z
    have ih := FuseData.idx_append U U' z'
    have e1 : cast (congrArg (WordIdx R.letterDim) (flatWords_append F.word (k :: U) U'))
        ((F.idx ((k :: U) ++ U')).symm (zk, z')) =
        cast (congrArg (WordIdx R.letterDim) (List.append_assoc (F.word k) (F.flat U) (F.flat U')).symm)
          ((appendEquiv R.letterDim (F.word k) (F.flat U ++ F.flat U')).symm (F.coord k zk,
            cast (congrArg (WordIdx R.letterDim) (flatWords_append F.word U U')) ((F.idx (U ++ U')).symm z'))) := by
      rw [← appendEquiv_symm_cast_right' R.letterDim (F.word k) (flatWords_append F.word U U'), cast_cast]
      rfl
    refine (congrArg (appendEquiv R.letterDim (F.word k ++ F.flat U) (F.flat U')) e1).trans ?_
    rw [appendEquiv_cast_assoc, ih]
    rfl

/-- The entries of a transported opened map. -/
theorem ocast_apply' {u v u' v' : List (Fin R.letters)} (hu : u = u') (hv : v = v') (f : R.OMap u v)
    (p : R.Reg × WordIdx R.letterDim v') (q : (R.Reg × R.Reg) × WordIdx R.letterDim u') :
    ocast R hu hv f p q = f (p.1, cast (congrArg (WordIdx R.letterDim) hv.symm) p.2)
      (q.1, cast (congrArg (WordIdx R.letterDim) hu.symm) q.2) := by
  subst hu hv; rfl

end RecordDatum
end SymPlGH.Evaluation.Odd.Record
