module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.FibreRoute
public import SymPlGH.Evaluation.Ordinary.Record.Strands.CompiledRefExpr

/-!
# The points of the code legs of the compiled expression

See Lemmas 17.27 and 17.24.

The legs of the atom occurrences of a plane expression read positions of a tuple of tags
(`posIdx`): each atom reads the positions `idx a`, and the occurrences are joined as their legs are.
When every atom is read at the points of those positions, the points of all occurrences are the
points of the tuple along `posIdx` (`occIdx_eq_kIdx`). In the compiled expression with references every
reader has one leg reading its own tag and no coupon has a leg (`tagLegs`); the positions read are
tags of the expression (`posIdx_decorate_mem`), so the legs read the tuple along a map of positions
(`compiledLegPos`, `occIdx_compiledRefExpr`): the hypothesis `hpos` of the compiled reading.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary Strand LabelProp

namespace CodeLegs

variable {ι : Type} {Dp n : ℕ} {A : Type} {inp out : A → List (Fin n)} (legs : A → ℕ)

/-- **The positions read by the leg occurrences of an expression**, joined as the legs are. -/
def posIdx (idx : ∀ a, Fin (legs a) → ℕ) : ∀ {u v : List (Fin n)} (e : PExpr A inp out u v),
    Fin (legCountP legs e) → ℕ
  | _, _, .atom a => idx a
  | _, _, .id _ => Fin.elim0
  | _, _, .comp f g => appendR (posIdx idx g) (posIdx idx f)
  | _, _, .tensor f g => appendR (posIdx idx f) (posIdx idx g)

/-- Joining the code indices of two tuples is the code index of the appended tuple. -/
theorem joinIdx_kIdx (m' m : ℕ) (u : Fin m → Fin Dp) (v : Fin m' → Fin Dp) :
    joinIdx m' m ((kIdx ι Dp m).symm u, (kIdx ι Dp m').symm v) = (kIdx ι Dp (m' + m)).symm (appendR u v) := by
  rw [← splitIdx_appendR (ι := ι) m' m u v, joinIdx_splitIdx]

/-- **The points of the leg occurrences are the points of the tuple along the positions read.** -/
theorem occIdx_eq_kIdx (g : ℕ → Fin Dp) (idx : ∀ a, Fin (legs a) → ℕ)
    (tagOf : ∀ a, PIdx Dp (kWord (ι := ι) (legs a)))
    (h : ∀ a, tagOf a = (kIdx ι Dp (legs a)).symm (g ∘ idx a)) :
    ∀ {u v : List (Fin n)} (e : PExpr A inp out u v),
      occIdx legs tagOf e = (kIdx ι Dp (legCountP legs e)).symm (g ∘ posIdx legs idx e)
  | _, _, .atom a => h a
  | _, _, .id _ => rfl
  | _, _, .comp f g' => by
    show joinIdx _ _ (occIdx legs tagOf g', occIdx legs tagOf f) = _
    rw [occIdx_eq_kIdx g idx tagOf h g', occIdx_eq_kIdx g idx tagOf h f, joinIdx_kIdx, appendR_comp]
    rfl
  | _, _, .tensor f g' => by
    show joinIdx _ _ (occIdx legs tagOf f, occIdx legs tagOf g') = _
    rw [occIdx_eq_kIdx g idx tagOf h g', occIdx_eq_kIdx g idx tagOf h f, joinIdx_kIdx, appendR_comp]
    rfl

/-- A property of the entries holds for the appended references when it holds for both parts. -/
theorem appendR_mem {m' : ℕ} (P : ℕ → Prop) : ∀ {m : ℕ} (u : Fin m → ℕ) (v : Fin m' → ℕ),
    (∀ j, P (u j)) → (∀ j, P (v j)) → ∀ j, P (appendR u v j)
  | 0, _, _, _, hv, j => hv j
  | _ + 1, u, v, hu, hv, j => by
    refine Fin.cases ?_ (fun j => ?_) j
    · exact hu 0
    · show P (Fin.cons (α := fun _ => ℕ) (u 0) (appendR (Fin.tail u) v) j.succ)
      rw [Fin.cons_succ]
      exact appendR_mem P (Fin.tail u) v (fun j => hu j.succ) hv j

end CodeLegs

open CodeLegs

variable {n : ℕ} {S : CouponSignature n} (f : ℕ → TagRefs)

/-- **One code leg on every reader, none on a coupon.** -/
def tagLegs (S : CouponSignature n) (a : RefAtom (withReaders S)) : ℕ :=
  if a.1.val < S.coupons then 0 else 1

/-- The position read by a reader: the tag of its first reference. -/
def tagPos (a : RefAtom (withReaders S)) (_ : Fin (tagLegs S a)) : ℕ := a.2.1.2

namespace Ribbon

variable {N : ℕ} {W : Type} {L : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables L}
  (ρ : CompiledRoles T N W) (cfg : ConfigRule N W)

variable {ι : Type} {Dp d : ℕ} [NeZero d] (e : Fin d ≃ Fin Dp)

/-- The points of the legs of an atom at a tuple of tags: a reader at the point of its tag. -/
def tagPoint (groups : List (Group N W)) (t : Fin (tagCount (compiledExpr ρ groups)) → Fin d)
    (a : RefAtom (withReaders T.signature)) : PIdx Dp (kWord (ι := ι) (tagLegs T.signature a)) :=
  (kIdx ι Dp (tagLegs T.signature a)).symm fun _ => e ((List.ofFn t).getD a.2.1.2 0)

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
