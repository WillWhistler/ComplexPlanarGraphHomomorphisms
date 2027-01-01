module

public import SymPlGH.Evaluation.Odd.Record.Core.CoreSegments
public import SymPlGH.Evaluation.Odd.Record.Row.RowRestDefs

/-!
# The segment of a core in definitions that hold the segments of the cores

Lemma 14.36, Section 14.

When the definitions are `A ++ (coreSegs l |A| ++ B)`, the segments of the cores placed from the index `|A|`, the
segment of the core `i` lies at its index `placeBase`: the definitions there, as many as its length, are its segment
(`coreSegs_place`), and they end inside the definitions (`coreSegs_place_le`). When the segment of every core has the
facts of the fold at its index, the segments of the cores have them at their start (`preFacts_placeAll`,
`preFacts_coreSegs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.Record.Direct (CExpr)
open SymPlGH.Evaluation.Summation (FoldDefs)

section Facts

variable {α : Type} {N q r : ℕ} {op : Fin q → Fin q → Fin q → Fin q} {dom : (Fin N → Fin q) → Prop}
  {lab : ℕ → (Fin N → Fin q) → Fin r} {pre : FoldDefs r}

/-- **Blocks placed one after the other have the facts of the fold at their start** when every block has them at its
index. -/
theorem preFacts_placeAll {seg : α → ℕ → FoldDefs r} {len : α → ℕ} (hlen : ∀ x b, (seg x b).length = len x) :
    ∀ (l : List α) (b : ℕ), (∀ i (hi : i < l.length), PreFacts op dom lab pre (placeBase len l b i)
      (seg l[i] (placeBase len l b i))) → PreFacts op dom lab pre b (placeAll seg len l b)
  | [], b, _ => PreFacts.nil b
  | x :: l, b, h => by
      rw [placeAll]
      have h₀ := h 0 (by simp)
      have e₀ : placeBase len (x :: l) b 0 = b := by simp [placeBase]
      rw [e₀] at h₀
      refine PreFacts.append (by simpa using h₀) ?_
      rw [hlen]
      refine preFacts_placeAll hlen l (b + len x) fun i hi => ?_
      have e₁ : placeBase len (x :: l) b (i + 1) = placeBase len l (b + len x) i := by
        simp only [placeBase, List.take_succ_cons, List.map_cons, List.sum_cons, Nat.add_assoc]
      have hi' := h (i + 1) (by simp only [List.length_cons]; omega)
      rw [e₁] at hi'
      simpa using hi'

end Facts

section CoreSegs

variable {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] (inProgram outP : CExpr S → H)
  (carries : Fin S.coupons → Bool) {r₀ : ℕ} (W : ℕ) (islC : CExpr S → Bool)
  (blkC blkT : CExpr S → ℕ → H → H → ℕ → ℕ → FoldDefs r₀) (blkL : CExpr S → ℕ → ℕ → H → H → FoldDefs r₀)
  (offFn : ℕ → ℕ)
  (hlenC : ∀ c off ρ s bf bg, (blkC c off ρ s bf bg).length = W)
  (hlenT : ∀ c off ρ s bf bg, (blkT c off ρ s bf bg).length = W)
  (hlenL : ∀ c t off ρ s, (blkL c t off ρ s).length = W)

include hlenC hlenT hlenL in
/-- **The segments of the earlier cores and that of the core `i` fit in the segments of the cores.** -/
theorem placeBase_add_le_length_coreSegs (l : List (ℕ × CExpr S × ℕ × H)) (β i : ℕ) (hi : i < l.length) :
    placeBase (coreSegLen carries W islC) l β i - β + coreSegLen carries W islC l[i] ≤
      (coreSegs inProgram outP carries W islC blkC blkT blkL offFn l β).length := by
  rw [length_coreSegs inProgram outP carries W islC blkC blkT blkL offFn hlenC hlenT hlenL]
  have e : placeBase (coreSegLen carries W islC) l β i - β = ((l.take i).map (coreSegLen carries W islC)).sum := by
    simp only [placeBase, Nat.add_sub_cancel_left]
  rw [e]
  have hs : ((l.take i).map (coreSegLen carries W islC)).sum + coreSegLen carries W islC l[i] =
      ((l.map (coreSegLen carries W islC)).take (i + 1)).sum := by
    rw [← List.map_take, List.take_add_one, List.map_append, List.sum_append, List.getElem?_eq_getElem hi]
    simp
  rw [hs]
  have h := List.sum_take_add_sum_drop (l.map (coreSegLen carries W islC)) (i + 1)
  omega

include hlenC hlenT hlenL in
/-- **The segment of the core `i` lies at its index in definitions holding the segments of the cores**: in
`A ++ (coreSegs l |A| ++ B)`, the definitions from the index `placeBase l |A| i`, as many as the length of the segment
of the core, are its segment. -/
theorem coreSegs_place (A B : FoldDefs r₀) (l : List (ℕ × CExpr S × ℕ × H)) (i : ℕ) (hi : i < l.length) :
    ((A ++ (coreSegs inProgram outP carries W islC blkC blkT blkL offFn l A.length ++ B)).drop
        (placeBase (coreSegLen carries W islC) l A.length i)).take (coreSegLen carries W islC l[i]) =
      coreSeg inProgram outP carries W islC blkC blkT blkL offFn l[i]
        (placeBase (coreSegLen carries W islC) l A.length i) := by
  have hle := placeBase_add_le_length_coreSegs inProgram outP carries W islC blkC blkT blkL offFn hlenC hlenT hlenL l
    A.length i hi
  have hdt := coreSegs_drop_take inProgram outP carries W islC blkC blkT blkL offFn hlenC hlenT hlenL l A.length i hi
  have hb : placeBase (coreSegLen carries W islC) l A.length i =
      A.length + (placeBase (coreSegLen carries W islC) l A.length i - A.length) := by
    simp only [placeBase]
    omega
  rw [hb, ← List.drop_drop, List.drop_left, List.drop_append_of_le_length (by omega),
    List.take_append_of_le_length (by rw [List.length_drop]; omega), ← hb]
  rw [hb] at hdt ⊢
  simpa only [Nat.add_sub_cancel_left] using hdt

include hlenC hlenT hlenL in
/-- **The segment of the core `i` ends inside definitions holding the segments of the cores.** -/
theorem coreSegs_place_le (A B : FoldDefs r₀) (l : List (ℕ × CExpr S × ℕ × H)) (i : ℕ) (hi : i < l.length) :
    placeBase (coreSegLen carries W islC) l A.length i + coreSegLen carries W islC l[i] ≤
      (A ++ (coreSegs inProgram outP carries W islC blkC blkT blkL offFn l A.length ++ B)).length := by
  have hle := placeBase_add_le_length_coreSegs inProgram outP carries W islC blkC blkT blkL offFn hlenC hlenT hlenL l
    A.length i hi
  have hb : A.length ≤ placeBase (coreSegLen carries W islC) l A.length i := by
    simp only [placeBase]
    omega
  simp only [List.length_append]
  omega

include hlenC hlenT hlenL in
/-- **The segments of the cores have the facts of the fold at their start** when the segment of every core has them at
its index. -/
theorem preFacts_coreSegs {N q : ℕ} {op : Fin q → Fin q → Fin q → Fin q} {dom : (Fin N → Fin q) → Prop}
    {lab : ℕ → (Fin N → Fin q) → Fin r₀} {pre : FoldDefs r₀} (l : List (ℕ × CExpr S × ℕ × H)) (β : ℕ)
    (h : ∀ i (hi : i < l.length), PreFacts op dom lab pre (placeBase (coreSegLen carries W islC) l β i)
      (coreSeg inProgram outP carries W islC blkC blkT blkL offFn l[i] (placeBase (coreSegLen carries W islC) l β i))) :
    PreFacts op dom lab pre β (coreSegs inProgram outP carries W islC blkC blkT blkL offFn l β) :=
  preFacts_placeAll (length_coreSeg inProgram outP carries W islC blkC blkT blkL offFn hlenC hlenT hlenL) l β h

end CoreSegs

end SymPlGH.Evaluation.Odd.Record
