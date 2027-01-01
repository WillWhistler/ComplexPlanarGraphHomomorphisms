module

public import SymPlGH.Even.Direct.ShorePass

/-!
# A fringe leaf is a combination of the corners of its own shore

See Section 14. The host matrix of a fringe leaf of
the shore `s` is `j_s` of a vector: its decoder read at a colour `t` is a multiple of the corner
`C_t` of the shore `s`, and every strip of its leg chain is a host passage, which carries a corner of
the shore `s` to a combination of corners of the same shore (`sum_strip_cornerMat`). So
`leafMat f = Σ_w α_w C_w` with the coefficients `leafCoef` of the decoder replayed through the chain;
a corner of the same shore next to the leaf reads one coefficient: `C_r · leafMat f = α_r C_r` and
`leafMat f · C_t = α_t C_t` (Lemma 14.7, `P_i j_L(f) = f_i P_i`).

* `ReplayTable.chainCoef`, `ReplayTable.chainOp_sum`.
* `ReplayTable.leafCoef`, `ReplayTable.leafMat_sum`.
* `ReplayTable.cornerMat_mul_sum`, `ReplayTable.sum_mul_cornerMat`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- The coefficients of a combination of corners of the shore `s` after the host passages of a chain
of strips: each strip `l`, its wire entering at its `Y out`, sends `β` to `w ↦ Σ_u β_u h^{word l.1}_{w u}(c l.1, c l.2.1)`. -/
def chainCoef (s : Bool) (word : ℕ → Word) (c : ℕ → List ℕ) : List StripLink → (ℕ → K) → ℕ → K
  | [], β => β
  | l :: rest, β => chainCoef s word c rest
      (fun w => ∑ u : Fin T.q, β u.val * wordBlock T.q (T.pass s) (word l.1) w u.val (c l.1) (c l.2.1))

/-- The strips of a chain read old words based at one, at valid assignments. -/
def ChainReads (word : ℕ → Word) (c : ℕ → List ℕ) (links : List StripLink) : Prop :=
  ∀ l ∈ links, (∀ a ∈ word l.1, a.1 ∈ T.oldLetters) ∧ PathChain T.letterPath 1 (word l.1) ∧
    Valid T.old.dim (word l.1) (c l.1) ∧ Valid T.old.dim (word l.1) (c l.2.1)

/-- **A chain of strips carries a combination of corners of its shore to a combination of corners**
(Lemma 14.7). -/
theorem chainOp_sum (s : Bool) (word : ℕ → Word) (c : ℕ → List ℕ) :
    ∀ (links : List StripLink) (β : ℕ → K), T.ChainReads word c links →
      T.chainOp word c links (∑ u : Fin T.q, β u.val • T.cornerMat s u.val) =
        ∑ w : Fin T.q, T.chainCoef s word c links β w.val • T.cornerMat s w.val
  | [], β, _ => by simp [chainOp,chainCoef]
  | l :: rest, β, reads => by
      obtain ⟨old,based,v₁,v₂⟩ := reads l List.mem_cons_self
      simp only [chainOp,LinearMap.comp_apply,chainCoef]
      rw [← chainOp_sum s word c rest _ fun l' hl' => reads l' (List.mem_cons_of_mem _ hl')]
      congr 1
      rw [map_sum]
      simp only [map_smul]
      rw [Finset.sum_congr rfl fun u _ => by
        rw [← T.sum_strip_cornerMat s (word l.1) old based (c l.1) (c l.2.1) v₁ v₂ u.val u.isLt,Finset.smul_sum]]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [smul_smul]

/-- The coefficients of a fringe leaf: its decoder at the colour of its leg, replayed through its chain. -/
def leafCoef (word : ℕ → Word) (c : ℕ → List ℕ) (f : FringeLeaf) : ℕ → K :=
  T.chainCoef f.shore word c f.links
    (fun t => T.old.coupon f.decoder [] (word f.input ++ [(T.L.strand f.shore,false)]) (c f.input ++ [t]) [])

/-- **A fringe leaf is a combination of the corners of its shore** (Section 14). -/
theorem leafMat_sum (word : ℕ → Word) (c : ℕ → List ℕ) (f : FringeLeaf) (reads : T.ChainReads word c f.links) :
    T.leafMat word c f = ∑ w : Fin T.q, T.leafCoef word c f w.val • T.cornerMat f.shore w.val := by
  unfold leafMat decoderMat leafCoef
  exact T.chainOp_sum f.shore word c f.links
    (fun t => T.old.coupon f.decoder [] (word f.input ++ [(T.L.strand f.shore,false)]) (c f.input ++ [t]) []) reads

/-- A corner of the shore `s` before a combination of corners of the same shore reads one coefficient. -/
theorem cornerMat_mul_sum (s : Bool) (α : ℕ → K) (r : Fin T.q) :
    T.cornerMat s r.val * ∑ w : Fin T.q, α w.val • T.cornerMat s w.val = α r.val • T.cornerMat s r.val := by
  rw [Finset.mul_sum]
  simp only [Matrix.mul_smul,T.cornerMat_mul_self s r]
  simp

/-- A combination of corners of the shore `s` before a corner of the same shore reads one coefficient. -/
theorem sum_mul_cornerMat (s : Bool) (α : ℕ → K) (t : Fin T.q) :
    (∑ w : Fin T.q, α w.val • T.cornerMat s w.val) * T.cornerMat s t.val = α t.val • T.cornerMat s t.val := by
  rw [Finset.sum_mul]
  simp only [Matrix.smul_mul,T.cornerMat_mul_self s _ t]
  simp

/-- The coefficients of a chain with one more strip at its end. -/
theorem chainCoef_append_single (s : Bool) (word : ℕ → Word) (c : ℕ → List ℕ) (l : StripLink) :
    ∀ (links : List StripLink) (β : ℕ → K) (w : ℕ), T.chainCoef s word c (links ++ [l]) β w =
      ∑ u : Fin T.q, T.chainCoef s word c links β u.val * wordBlock T.q (T.pass s) (word l.1) w u.val (c l.1) (c l.2.1)
  | [], _, _ => rfl
  | _ :: links, _, w => chainCoef_append_single s word c l links _ w

/-- The chain coefficient depends only on the colouring of the `y`-names. -/
theorem chainCoef_congr (s : Bool) (word : ℕ → Word) (c c' : ℕ → List ℕ) :
    ∀ (links : List StripLink), (∀ l ∈ links, c' l.1 = c l.1 ∧ c' l.2.1 = c l.2.1) → ∀ β,
      T.chainCoef s word c' links β = T.chainCoef s word c links β
  | [], _, _ => rfl
  | l :: rest, same, β => by
      simp only [chainCoef]
      rw [(same l List.mem_cons_self).1,(same l List.mem_cons_self).2]
      exact chainCoef_congr s word c c' rest (fun l' hl' => same l' (List.mem_cons_of_mem _ hl')) _

end ReplayTable

end SymPlGH.Record.Direct
