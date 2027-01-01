module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QPathKernel

/-!
# The kernel condition on the paths with a telescoping correction and the effective attachments

At the blocks of type Q, on each closed $X$ path $c=c'+t$ is substituted; at a source the potentially mixed
phase is $i^{\pm c}(-1)^{tc}$, and substitution gives $i^{\pm c'}i^{\pm t}(-1)^t$ since $[c'+t]=[c']+[t]-2[c'][t]$
modulo four; a left attachment contributes only a linear extra sign, and a right attachment contributes
$(-1)^{td}$ (Lemma 17.27).

The totals of a bit at the two boundary words of a supported wire assignment add up to the sum over the occurrences of
the totals at their ports (`tot_eq_sum_occ`); for a closed expression this sum is zero. So the local mixed terms of the
cut parity may be corrected at every occurrence by the totals of a bit at its ports (a left attachment, linear on the
ports) without changing their sum: when the corrected local terms are the attachment forms of the occurrences on a
path and zero off it, the attachment forms of every path vanish on the homogeneous solutions
(`pathAtt_ker_of_cut_corr`, `hker_xPath_of_cut_corr`). The **effective attachment row** of an atom
(`attEffRow`) is its attachment row plus its linear coefficients modulo four read modulo two: the substitution
`c = c' + t` turns `i ^ (ℓ c)` into `i ^ (ℓ c') i ^ (ℓ t) (-1) ^ (ℓ c' t)`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp

open SymPlGH.Evaluation.Odd.Record
open scoped BigOperators

variable {n : ℕ} {A : Type} {inp out : A → List (Fin n)} {ν : Fin n → ℕ}
  (Sup : ∀ k, WordIdx ν (out k) → WordIdx ν (inp k) → Prop)

/-- The totals of a bit at the ports of an atom. -/
def localTot (g : ∀ x, Fin (ν x) → ZMod 2) (a : A) (o : WordIdx ν (out a)) (i : WordIdx ν (inp a)) : ZMod 2 :=
  tot g (out a) o + tot g (inp a) i

/-- **The totals of a bit at the boundary words are the sum of the totals at the ports of the occurrences** for every
supported wire assignment. -/
theorem tot_eq_sum_occ (g : ∀ x, Fin (ν x) → ZMod 2) : ∀ {u v : List (Fin n)} (e : PExpr A inp out u v)
    (x : PWires ν e) (o : WordIdx ν v) (i : WordIdx ν u), WireGood Sup e x o i →
      tot g v o + tot g u i = ∑ k : POcc e, PExpr.occVal ν (localTot g) e k x o i
  | _, _, .atom a, _, o, i, _ => by
    change _ = ∑ _k : Unit, _
    simp [PExpr.occVal, localTot]
  | _, _, .id _, _, o, i, h => by
    change o = i at h
    subst h
    change _ = ∑ _k : Empty, _
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    exact (by decide : ∀ a : ZMod 2, a + a = 0) _
  | _, _, .comp f g', x, o, i, h => by
    obtain ⟨hg, hf⟩ := h
    have ef := tot_eq_sum_occ g f x.1 x.2.1 i hf
    have eg := tot_eq_sum_occ g g' x.2.2 o x.2.1 hg
    change _ = ∑ k : POcc f ⊕ POcc g', _
    rw [Fintype.sum_sum_type]
    change _ = (∑ k, PExpr.occVal ν (localTot g) f k x.1 x.2.1 i) +
      ∑ k, PExpr.occVal ν (localTot g) g' k x.2.2 o x.2.1
    rw [← ef, ← eg]
    exact (by decide : ∀ a b c : ZMod 2, a + c = b + c + (a + b)) _ _ _
  | _, _, .tensor (u := u) (v := v) (u' := u') (v' := v') f g', x, o, i, h => by
    obtain ⟨hf, hg⟩ := h
    have ef := tot_eq_sum_occ g f x.1 _ _ hf
    have eg := tot_eq_sum_occ g g' x.2 _ _ hg
    change _ = ∑ k : POcc f ⊕ POcc g', _
    rw [Fintype.sum_sum_type]
    change _ = (∑ k, PExpr.occVal ν (localTot g) f k x.1 (appendEquiv ν v v' o).1 (appendEquiv ν u u' i).1) +
      ∑ k, PExpr.occVal ν (localTot g) g' k x.2 (appendEquiv ν v v' o).2 (appendEquiv ν u u' i).2
    rw [← ef, ← eg, tot_append g v v' o, tot_append g u u' i]
    exact (by decide : ∀ a b c d : ZMod 2, a + b + (c + d) = a + c + (b + d)) _ _ _ _

/-- **The totals at the ports of the occurrences of a closed expression sum to zero.** -/
theorem sum_localTot_closed (g : ∀ x, Fin (ν x) → ZMod 2) (e : PExpr A inp out [] []) (x : PWires ν e)
    (h : WireGood Sup e x () ()) : ∑ k : POcc e, PExpr.occVal ν (localTot g) e k x () () = 0 := by
  rw [← tot_eq_sum_occ Sup g e x () () h]
  rfl

section Kernel

variable (dl : ∀ x, Fin (ν x) → ZMod 2) {V W P : Type*} [AddCommGroup V] [Module (ZMod 2) V] [AddCommGroup W]
  [Module (ZMod 2) W] [Fintype P] [DecidableEq P] (mk : P → ∀ x, Fin (ν x) → ZMod 2)

end Kernel

section Tables

/-- **The effective attachment row** of a bit table at an atom: the attachment row plus the linear coefficients
modulo four read modulo two (the mixed term of the substitution `c = c' + t`). -/
def attEffRow (T : QBitTable A) (a : A) : List Bool :=
  List.zipWith (fun b (l : Fin 4) => xor b (decide (l.val % 2 = 1))) (T.attT a) (T.lin a)

variable {nb : Fin n → ℕ} (dl : ∀ x, Fin (ν x) → ZMod 2)

end Tables

end SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp
