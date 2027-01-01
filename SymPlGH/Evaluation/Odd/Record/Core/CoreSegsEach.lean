module

public import SymPlGH.Evaluation.Odd.Record.Core.CoreSegPreFacts

/-!
# The segments of the cores have the facts of the fold, core by core

Lemma 14.36 at an island coefficient, with the quotient lemma of Section 12.

In definitions `A ++ S`, `S` the segments of the cores placed from `|A|`, whose first part names earlier definitions
only, the segments have the facts of the fold at their start when the segment of every core names earlier
definitions only and has the facts of the fold at its index whenever the definitions before it name earlier ones
(`preFacts_coreSegs_each`). The data of the blocks may differ from core to core: each core is read at its own data
and only its segment enters.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.Record.Direct (CExpr)
open SymPlGH.Evaluation.Summation (FoldDefs)

section CoreSegs

variable {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] (inProgram outP : CExpr S → H)
  (carries : Fin S.coupons → Bool) {r₀ : ℕ} (W : ℕ) (islC : CExpr S → Bool)
  (blkC blkT : CExpr S → ℕ → H → H → ℕ → ℕ → FoldDefs r₀) (blkL : CExpr S → ℕ → ℕ → H → H → FoldDefs r₀)
  (offFn : ℕ → ℕ)
  (hlenC : ∀ c off ρ s bf bg, (blkC c off ρ s bf bg).length = W)
  (hlenT : ∀ c off ρ s bf bg, (blkT c off ρ s bf bg).length = W)
  (hlenL : ∀ c t off ρ s, (blkL c t off ρ s).length = W)

include hlenC hlenT hlenL in
/-- **Definitions holding the segments of the cores after a first part name earlier definitions only** when the
first part does and the segment of every core does at its index. -/
theorem foldRefsAt_coreSegs_each (A : FoldDefs r₀) (l : List (ℕ × CExpr S × ℕ × H)) (hA : FoldRefsAt 0 A)
    (hR : ∀ i (hi : i < l.length), FoldRefsAt (placeBase (coreSegLen carries W islC) l A.length i)
      (coreSeg inProgram outP carries W islC blkC blkT blkL offFn l[i]
        (placeBase (coreSegLen carries W islC) l A.length i))) :
    FoldRefsAt 0 (A ++ coreSegs inProgram outP carries W islC blkC blkT blkL offFn l A.length) := by
  refine hA.append ?_
  rw [Nat.zero_add]
  exact foldRefsAt_placeAll (length_coreSeg inProgram outP carries W islC blkC blkT blkL offFn hlenC hlenT hlenL) l
    A.length hR

include hlenC hlenT hlenL in
/-- **The segments of the cores have the facts of the fold at their start, core by core** (the hypothesis `hcs` of
the parts of the fold; Section 12 and Lemma 14.36): in definitions `pre = A ++ Sg` whose first part `A`
names earlier definitions only and whose last part `Sg` is the segments of the cores from `|A|` (`hS`, `hb`), when the
segment of every core names earlier definitions only (`hR`) and has the facts of the fold at its index once every
definition before it names earlier definitions (`hP`). -/
theorem preFacts_coreSegs_each {N q : ℕ} {op : Fin q → Fin q → Fin q → Fin q} {dom : (Fin N → Fin q) → Prop}
    {lab : ℕ → (Fin N → Fin q) → Fin r₀} (pre A Sg : FoldDefs r₀) (l : List (ℕ × CExpr S × ℕ × H)) (b : ℕ)
    (hpre : pre = A ++ Sg) (hS : Sg = coreSegs inProgram outP carries W islC blkC blkT blkL offFn l b) (hb : b = A.length)
    (hA : FoldRefsAt 0 A)
    (hR : ∀ i (hi : i < l.length), FoldRefsAt (placeBase (coreSegLen carries W islC) l b i)
      (coreSeg inProgram outP carries W islC blkC blkT blkL offFn l[i] (placeBase (coreSegLen carries W islC) l b i)))
    (hP : ∀ i (hi : i < l.length),
      (∀ k (hk : k < pre.length), k < placeBase (coreSegLen carries W islC) l b i →
        ∀ pc ∈ pre[k].1, pc.1 = [] ∧ ∀ j ∈ pc.2, j < k) →
      (∀ k (hk : k < pre.length), k < placeBase (coreSegLen carries W islC) l b i → ∀ ref ∈ pre[k].2, ref.1 < k) →
      PreFacts op dom lab pre (placeBase (coreSegLen carries W islC) l b i)
        (coreSeg inProgram outP carries W islC blkC blkT blkL offFn l[i] (placeBase (coreSegLen carries W islC) l b i))) :
    PreFacts op dom lab pre b Sg := by
  subst hpre hS hb
  have hF := foldRefsAt_coreSegs_each inProgram outP carries W islC blkC blkT blkL offFn hlenC hlenT hlenL A l hA hR
  refine preFacts_coreSegs inProgram outP carries W islC blkC blkT blkL offFn hlenC hlenT hlenL l A.length
    fun i hi => hP i hi (fun k hk _ pc hpc => ?_) (fun k hk _ ref href => ?_)
  · obtain ⟨e, hj⟩ := hF.1 k hk pc hpc
    exact ⟨e, fun j hj' => by have := hj j hj'; omega⟩
  · have := hF.2 k hk ref href
    omega

end CoreSegs

end SymPlGH.Evaluation.Odd.Record
