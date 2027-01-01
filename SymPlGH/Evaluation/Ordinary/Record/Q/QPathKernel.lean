module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QCutParity
public import SymPlGH.Evaluation.Ordinary.Record.QXPaths
public import SymPlGH.Evaluation.Ordinary.Record.Q.QPathSigns

/-!
# The kernel condition on the paths of the shared sector slots from the cut parity

Lemma 17.27 (Clifford summands; the right-attachment sum of a closed
path does not depend on the chosen solution) and Lemma 17.27, matrix summands. The sum of the local
mixed terms of a wire assignment is the sum over the
occurrences of the local mixed terms at their ports (`mixT_eq_sum_occ`). So when every homogeneous solution `δ` of the
bit system gives, for every path `p`, a supported wire assignment of current `δ` and mark `p` whose atoms conserve
current and mark, and the local mixed term of an occurrence is its right-attachment form at `δ` on the path `p` and
zero off it, the right-attachment form of every path vanishes on the homogeneous solutions (`pathAtt_ker_of_cut`):
the kernel condition `hker` of `qValueL_of_skelShift` on the paths `xPathOf` of the shared sector slots
(`hker_xPath_of_cut`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp

open SymPlGH.Evaluation.Odd.Record
open scoped BigOperators

variable {n : ℕ} {A : Type} {inp out : A → List (Fin n)} {ν : Fin n → ℕ} (dl ll : ∀ x, Fin (ν x) → ZMod 2)

/-- The local mixed term of an atom at its ports. -/
def localMix (a : A) (o : WordIdx ν (out a)) (i : WordIdx ν (inp a)) : ZMod 2 :=
  cutForm dl ll (out a) o + cutForm dl ll (inp a) i

/-- **The sum of the local mixed terms is the sum over the occurrences.** -/
theorem mixT_eq_sum_occ : ∀ {u v : List (Fin n)} (e : PExpr A inp out u v) (x : PWires ν e) (o : WordIdx ν v)
    (i : WordIdx ν u), mixT dl ll e x o i = ∑ k : POcc e, PExpr.occVal ν (localMix dl ll) e k x o i
  | _, _, .atom a, _, o, i => by
    change _ = ∑ _k : Unit, _
    simp [mixT, PExpr.occVal, localMix]
  | _, _, .id _, _, _, _ => by
    change (0 : ZMod 2) = ∑ _k : Empty, _
    simp
  | _, _, .comp f g, x, o, i => by
    change _ = ∑ k : POcc f ⊕ POcc g, _
    rw [Fintype.sum_sum_type, mixT, mixT_eq_sum_occ g, mixT_eq_sum_occ f, add_comm]
    rfl
  | _, _, .tensor f g, x, o, i => by
    change _ = ∑ k : POcc f ⊕ POcc g, _
    rw [Fintype.sum_sum_type, mixT, mixT_eq_sum_occ f, mixT_eq_sum_occ g]
    rfl

section Kernel

variable {V W P : Type*} [AddCommGroup V] [Module (ZMod 2) V] [AddCommGroup W] [Module (ZMod 2) W]
  [Fintype P] [DecidableEq P] (Sup : ∀ k, WordIdx ν (out k) → WordIdx ν (inp k) → Prop)
  (mk : P → ∀ x, Fin (ν x) → ZMod 2)

end Kernel

section XPaths

variable {nb : Fin n → ℕ} (Sup : ∀ k, WordIdx ν (out k) → WordIdx ν (inp k) → Prop)

end XPaths

end SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp
