module

public import SymPlGH.Even.Direct.WordCaps
public import SymPlGH.Problem.Marked.MarkedRectangularAdjoint
public import SymPlGH.Problem.Marked.MarkedOperatorCup

/-!
# A placed map read as a typed coupon on its inputs and its flagged outputs

See Theorem 14.1. A coupon of the table is a state on its port word:
it reads the ribbons it receives as stored and the ribbons it sends flagged, as the dual word with
reversed indices. A placed map `G` from the physical word of `X` to that of `Y` gives such a state on
`X ++ dualWord Y`: its mirror adjoint `G^*` (from `Y` to `X`), bent along its input (`bendInput`), is a
placed state on the physical word of `X` followed by the reversed physical word of `Y`. Read in the
letter coordinates its entry at `a ++ n.reverse` is the conjugate of the matrix entry `⟨E^Y_n, G E^X_a⟩`
of `G`.

* `exists_bentCoupon`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.NativeOwner SymPlGH.TwoSorted MarkedRectangularOperator
open scoped BigOperators Matrix

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {K' : Type} [Field K'] [StarRing K']
  {φ : K' →+* ℂ} {embedC : P.field.K →+* ℂ}

local notation "Colour" => Fin q ⊕ Fin q

/-- The fine word of a concatenation is the concatenation of the fine words. -/
theorem wordFine_append (fine : ℕ → List Bool) (U V : Word) :
    wordFine fine (U ++ V) = wordFine fine U ++ wordFine fine V := by
  simp [wordFine, List.flatMap_append]

/-- The current word of a concatenation is the concatenation of the current words. -/
theorem wordCurrent_append (current : ℕ → List R.PortCurrent) (U V : Word) :
    wordCurrent R current (U ++ V) = wordCurrent R current U ++ wordCurrent R current V := by
  simp [wordCurrent, List.flatMap_append]

/-- **A placed map as a typed coupon** (Theorem 14.1): the bent mirror adjoint of a placed map `G` from
the physical word of `X` to that of `Y` is a placed state on the port word `X ++ dualWord Y`, whose
compression at `a ++ n.reverse` is the conjugate of the compressed entry of `G` at `(n, a)`. -/
theorem exists_bentCoupon (inj : Function.Injective φ) (starMap : ∀ z, φ (star z) = star (φ z))
    (ι : P.field.K →+* K') (hι : ∀ z, φ (ι z) = embedC z) (M : MarkedMirrorPlacement R)
    (edge : ∀ x y, embedC (P.block x y ^ (M.period - 1)) = star (embedC (P.block x y)))
    (left : ∀ m x, embedC (P.leftFields.get (M.leftLabel m) x) = star (embedC (P.leftFields.get m x)))
    (right : ∀ m y, embedC (P.rightFields.get (M.rightLabel m) y) = star (embedC (P.rightFields.get m y)))
    (fine : ℕ → List Bool) (embed : ℕ → ℕ → List Colour → K') (current : ℕ → List R.PortCurrent)
    (dim : ℕ → ℕ) (X Y : Word)
    (currentLength : ∀ a ∈ X ++ Y, (current a.1).length = (fine a.1).length)
    (G : MarkedRectangularOperator R (wordFine fine X).get (wordFine fine Y).get
      (currentAt R (wordCurrent R current X)) (currentAt R (wordCurrent R current Y))) :
    ∃ G' : MarkedRectangularOperator R (wordFine fine []).get (wordFine fine (X ++ WordNode.dualWord Y)).get
        (currentAt R (wordCurrent R current [])) (currentAt R (wordCurrent R current (X ++ WordNode.dualWord Y))),
      ∀ a n, Valid dim X a → Valid dim Y n →
        compress ι fine embed [] (X ++ WordNode.dualWord Y) G'.table (a ++ n.reverse) [] =
          star (compress ι fine embed X Y G.table n a) := by
  let A := G.adjoint M
  let B := A.bendInput
  have hX : (wordCurrent R current X).length = (wordFine fine X).length :=
    length_wordCurrent_of fun a ha => currentLength a (List.mem_append_left _ ha)
  have hY : (wordCurrent R current Y).length = (wordFine fine Y).length :=
    length_wordCurrent_of fun a ha => currentLength a (List.mem_append_right _ ha)
  have hlen : (wordFine fine (X ++ WordNode.dualWord Y)).length =
      (wordFine fine X).length + (wordFine fine Y).length := by
    rw [wordFine_append, wordFine_dualWord, List.length_append, List.length_reverse]
  have hw : Fin.append (wordFine fine X).get ((wordFine fine Y).get ∘ Fin.rev) ∘ Fin.cast hlen =
      (wordFine fine (X ++ WordNode.dualWord Y)).get := by
    apply List.ofFn_injective
    rw [ofFn_comp_cast, List.ofFn_fin_append, ofFn_comp_rev, List.ofFn_get, List.ofFn_get, List.ofFn_get]
    rw [wordFine_append, wordFine_dualWord]
  have hin : (Fin.elim0 : Fin 0 → Bool) ∘ Fin.cast (rfl : (wordFine fine []).length = 0) = (wordFine fine []).get :=
    funext fun k => k.elim0
  have hp : Fin.append (currentAt R (wordCurrent R current X))
      (fun i => -currentAt R (wordCurrent R current Y) i.rev) ∘ Fin.cast hlen =
      currentAt R (wordCurrent R current (X ++ WordNode.dualWord Y)) := by
    apply List.ofFn_injective
    have hD : (wordCurrent R current (X ++ WordNode.dualWord Y)).length =
        (wordFine fine (X ++ WordNode.dualWord Y)).length := by
      rw [hlen, wordCurrent_append, wordCurrent_dualWord, List.length_append, List.length_reverse,
        List.length_map, hX, hY]
    rw [ofFn_comp_cast, List.ofFn_fin_append, ofFn_currentAt_eq _ hX, ofFn_currentAt_eq _ hD,
      show (fun i : Fin (wordFine fine Y).length => -currentAt R (wordCurrent R current Y) i.rev) =
        (Neg.neg ∘ fun i => currentAt R (wordCurrent R current Y) i) ∘ Fin.rev from rfl,
      ofFn_comp_rev, ← List.map_ofFn, ofFn_currentAt_eq _ hY]
    rw [wordCurrent_append, wordCurrent_dualWord]
  have hq : (Fin.elim0 : Fin 0 → R.PortCurrent) ∘ Fin.cast (rfl : (wordFine fine []).length = 0) =
      currentAt R (wordCurrent R current []) := funext fun k => k.elim0
  obtain ⟨G', hT⟩ : ∃ G' : MarkedRectangularOperator R (wordFine fine []).get
      (wordFine fine (X ++ WordNode.dualWord Y)).get (currentAt R (wordCurrent R current []))
      (currentAt R (wordCurrent R current (X ++ WordNode.dualWord Y))),
      ∀ z E, G'.table z E = B.table (z ∘ Fin.cast hlen.symm) Fin.elim0 :=
    ⟨recastOperator B rfl hlen hin hw hq hp, fun z E =>
      (recastOperator_table B rfl hlen hin hw hq hp z E).trans (congrArg _ (funext fun k => k.elim0))⟩
  refine ⟨G', fun a n va vn => ?_⟩
  have adj : ∀ x y, ι (A.table x y) = star (ι (G.table y x)) := by
    intro x y
    apply inj
    have e := congrFun (congrFun (G.table_map_adjoint M embedC edge left right) x) y
    simp only [Matrix.map_apply, Matrix.conjTranspose_apply] at e
    rw [hι, e, starMap, hι]
  have bent : ∀ (x : Fin (wordFine fine X).length → Colour) (y : Fin (wordFine fine Y).length → Colour)
      (E : Fin (wordFine fine []).length → Colour),
      G'.table (Fin.append x (y ∘ Fin.rev) ∘ Fin.cast hlen) E = A.table x y := by
    intro x y E
    rw [hT]
    have c1 : (Fin.append x (y ∘ Fin.rev) ∘ Fin.cast hlen) ∘ Fin.cast hlen.symm = Fin.append x (y ∘ Fin.rev) := by
      funext k; simp
    rw [c1]
    exact A.table_bendInput y x
  have emb : ∀ (x : Fin (wordFine fine X).length → Colour) (y : Fin (wordFine fine Y).length → Colour),
      wordEmbed fine embed (X ++ WordNode.dualWord Y) (a ++ n.reverse)
          (List.ofFn (Fin.append x (y ∘ Fin.rev) ∘ Fin.cast hlen)) =
        wordEmbed fine embed X a (List.ofFn x) * star (wordEmbed fine embed Y n (List.ofFn y)) := by
    intro x y
    rw [ofFn_comp_cast, List.ofFn_fin_append, ofFn_comp_rev,
      wordEmbed_append_length X (WordNode.dualWord Y) a n.reverse _ _ va.length_eq.symm (by simp),
      wordEmbed_dualWord Y n _ vn.length_eq.symm (by simp), List.reverse_reverse]
  have unit : ∀ z : Fin (wordFine fine (X ++ WordNode.dualWord Y)).length → Colour,
      ∑ E : Fin (wordFine fine []).length → Colour,
        star (wordEmbed fine embed (X ++ WordNode.dualWord Y) (a ++ n.reverse) (List.ofFn z)) *
          ι (G'.table z E) * wordEmbed fine embed [] [] (List.ofFn E) =
        star (wordEmbed fine embed (X ++ WordNode.dualWord Y) (a ++ n.reverse) (List.ofFn z)) *
          ι (G'.table z Fin.elim0) := by
    intro z
    have : Unique (Fin (wordFine fine []).length → Colour) :=
      ⟨⟨Fin.elim0⟩, fun f => funext fun k => k.elim0⟩
    rw [Fintype.sum_unique]
    have e0 : (default : Fin (wordFine fine []).length → Colour) = Fin.elim0 := funext fun k => k.elim0
    have e2 : ∀ E : Fin (wordFine fine []).length → Colour, wordEmbed fine embed [] [] (List.ofFn E) = 1 := by
      intro E
      rw [List.eq_nil_of_length_eq_zero (show (List.ofFn E).length = 0 by simp [wordFine])]
      rfl
    rw [e2, mul_one, e0]
  unfold compress
  rw [Finset.sum_congr rfl fun z _ => unit z]
  let e : (Fin (wordFine fine (X ++ WordNode.dualWord Y)).length → Colour) ≃
      (Fin (wordFine fine X).length → Colour) × (Fin (wordFine fine Y).length → Colour) :=
    (Equiv.arrowCongr (finCongr hlen) (Equiv.refl _)).trans ((Fin.appendEquiv _ _).symm.trans
      (Equiv.prodCongr (Equiv.refl _) (Equiv.arrowCongr Fin.revPerm (Equiv.refl _))))
  have he : ∀ p, e.symm p = Fin.append p.1 (p.2 ∘ Fin.rev) ∘ Fin.cast hlen := by
    intro p
    funext k
    simp [e, Equiv.arrowCongr_apply, Fin.revPerm, Fin.appendEquiv, Function.Involutive.toPerm_symm,
      Function.Involutive.coe_toPerm]
    congr 1
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  simp only [he, emb, star_sum, star_mul', star_star]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by
    rw [bent x y Fin.elim0, adj]
    ring

end SymPlGH.Record.Direct
