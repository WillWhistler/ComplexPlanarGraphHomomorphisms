module

public import SymPlGH.Even.Direct.Widget

/-!
# A strip through a natural old region, and two strips of one column

Theorem 14.10, the computation
`h^{W₁}_{zx} O h^{W₂}_{z'x} = h^{W₁}_{zx} h^{W₁}_{z'x} O = [z = z'] h^{W₁}_{zx} O`, written as two
region identities on the drawing:

* `ReplayTable.natural_region`: a strip whose wire, leaving at its `Y in`, feeds an old region `O : W₂ → W₁`
  natural for the passage of its strand equals a strip on the output of `O` (the naturality of
  the old content, Theorem 14.10 and Lemma 14.23);
* `ReplayTable.column_region`: a COPY node with strips of one word on two of its legs, the
  `Y` output of one feeding the other, is `[z = z']` times the COPY node with one strip (the
  blocks of one column of a magic passage are orthogonal projections, Theorem 14.1; the wire of
  each strip enters at its `Y out`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **A strip moves through a natural old region** (Theorem 14.10, the naturality of `O`). The
strip of the word `W₂` whose wire enters at `u₂` (its `Y out`) and leaves at `u₂'` (its `Y in`),
feeding the input `u₂'` of the old region `O` (output `u₁`, word `W₁`), equals the strip of `W₁` whose
wire enters at `v` and leaves at `u₁`, on the output `v` of the region `O'` that reads `u₂` as input
(`rename`), provided `O` is natural for the passage of the strand (`natural`). -/
theorem natural_region (s : Bool) (ws : WordProgram) (word : ℕ → Word) (rx lx u₂ u₂' u₁ v : ℕ) (IO : List ℕ)
    (Oold Onew : List MacroVertex) (W₁ W₂ : Word)
    (distinct : [rx,lx,u₂,u₂',u₁,v].Nodup) (ioApart : ∀ e ∈ IO, e ∉ [rx,lx,u₂,u₂',u₁,v])
    (oldAway : v ∉ portList Oold)
    (wrx : word rx = [(T.L.strand s,false)]) (wlx : word lx = [(T.L.strand s,false)])
    (wu₂ : word u₂ = W₂) (wu₂' : word u₂' = W₂) (wu₁ : word u₁ = W₁) (wv : word v = W₁)
    (oldW₁ : ∀ x ∈ W₁, x.1 ∈ T.oldLetters) (oldW₂ : ∀ x ∈ W₂, x.1 ∈ T.oldLetters)
    (c : ℕ → List ℕ)
    (natural : IsNaturalMap T.old.dim T.q (T.pass s) W₂ W₁ (fun y x =>
      regionValue T.alphabet ws word IO Oold (Function.update (Function.update c u₁ y) u₂' x)))
    (rename : ∀ c' : ℕ → List ℕ, regionValue T.alphabet ws word IO Onew c' =
      regionValue T.alphabet ws word IO Oold (Function.update (Function.update c' u₁ (c' v)) u₂' (c' u₂)))
    (i j : ℕ) (cr : c rx = [i]) (hi : i < T.q) (cl : c lx = [j]) (hj : j < T.q)
    (vu₂ : Valid T.alphabet.dim W₂ (c u₂)) (vu₁ : Valid T.alphabet.dim W₁ (c u₁)) :
    regionValue T.alphabet ws word ([u₂'] ++ IO) (stripNode (T.strip s) rx u₂' u₂ lx :: Oold) c =
      regionValue T.alphabet ws word ([v] ++ IO) (stripNode (T.strip s) rx u₁ v lx :: Onew) c := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or,or_false,List.nodup_nil,and_true] at distinct
  obtain ⟨⟨n1,n2,n3,n4,n5⟩,⟨m1,m2,m3,m4⟩,⟨k1,k2,k3⟩,⟨j1,j2⟩,l1⟩ := distinct
  have stripAway : ∀ (a b : ℕ), a ∈ [u₂,u₂',u₁,v] → b ∈ [u₂,u₂',u₁,v] →
      ∀ c' e l, e ∈ IO → vertexTensor T.alphabet ws word (Function.update c' e l) (stripNode (T.strip s) rx a b lx) =
        vertexTensor T.alphabet ws word c' (stripNode (T.strip s) rx a b lx) := by
    intro a b ha hb c' e l he
    refine vertexTensor_update T.alphabet ws word c' _ e l fun hp => ?_
    have apart := ioApart e he
    simp only [stripNode,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hp apart ha hb
    rcases hp with rfl | rfl | rfl | rfl <;> simp_all
  have factor : ∀ (a b : ℕ) (R : List MacroVertex), a ∈ [u₂,u₂',u₁,v] → b ∈ [u₂,u₂',u₁,v] → ∀ c',
      sumCol T.alphabet.dim word IO (fun c'' => ((stripNode (T.strip s) rx a b lx :: R).map
        (vertexTensor T.alphabet ws word c'')).prod) c' =
      vertexTensor T.alphabet ws word c' (stripNode (T.strip s) rx a b lx) * regionValue T.alphabet ws word IO R c' := by
    intro a b R ha hb c'
    simp only [List.map_cons,List.prod_cons]
    exact sumCol_mul_left T.alphabet.dim word IO _ _ (fun c'' e l he => stripAway a b ha hb c'' e l he) c'
  unfold regionValue
  rw [sumCol_append,sumCol_append]
  simp only [sumCol,wu₂',wv]
  simp only [factor u₂' u₂ Oold (by simp) (by simp),factor u₁ v Onew (by simp) (by simp)]
  -- the left side
  have left : ∀ x : List ℕ, Valid T.alphabet.dim W₂ x →
      vertexTensor T.alphabet ws word (Function.update c u₂' x) (stripNode (T.strip s) rx u₂' u₂ lx) *
        regionValue T.alphabet ws word IO Oold (Function.update c u₂' x) =
      regionValue T.alphabet ws word IO Oold (Function.update (Function.update c u₁ (c u₁)) u₂' x) *
        wordBlock T.q (T.pass s) W₂ j i x (c u₂) := by
    intro x vx
    rw [vertexTensor_strip T ws word _ s rx u₂' u₂ lx W₂ i j x (c u₂) wrx wlx wu₂' wu₂
      (by rw [Function.update_of_ne n3]; exact cr) (by rw [Function.update_of_ne m2]; exact cl)
      (Function.update_self ..) (by rw [Function.update_of_ne k1]) (valid_length vx) (valid_length vu₂)]
    rw [Function.update_eq_self,mul_comm]
  rw [sumOver_congr _ _ left,sumOver_old_dim T W₂ oldW₂]
  rw [← natural i j hi hj (c u₁) (c u₂) (T.valid_old_dim oldW₁ vu₁) (T.valid_old_dim oldW₂ vu₂),
    ← sumOver_old_dim T W₁ oldW₁]
  refine sumOver_congr _ _ fun y vy => ?_
  rw [vertexTensor_strip T ws word _ s rx u₁ v lx W₁ i j (c u₁) y wrx wlx wu₁ wv
    (by rw [Function.update_of_ne n5]; exact cr) (by rw [Function.update_of_ne m4]; exact cl)
    (by rw [Function.update_of_ne l1.1]) (Function.update_self ..) (valid_length vu₁) (valid_length vy)]
  congr 1
  rw [rename,Function.update_self,Function.update_of_ne k3]
  refine regionValue_eq_of_agree T.alphabet ws word Oold IO _ _ fun e notI inO => ?_
  have ev : e ≠ v := fun h => oldAway (h ▸ inO)
  by_cases e2 : e = u₂'
  · subst e2; simp
  · by_cases e1 : e = u₁
    · subst e1; simp [e2]
    · simp [e1,e2,ev]

end ReplayTable

end SymPlGH.Record.Direct
