module

public import SymPlGH.Even.Direct.Seed.SeedVertexValue

/-!
# Host cycles of rank-one corners

Lemma 14.3 (the host wire from occurrence `i` to occurrence
`i + 1` joins the two legs and gives `<w_i, w_(i+1)>`, and the cycle is `Tr` of the product of the
`|w_i><w_i|` in walk order). Every corner of a black dart is a rank-one host matrix
`u_d(a) w_d(b)`; the host ribbon written after the corner of `d` is read by the corner of the next
dart `nx d` of its black face. Summing all host ribbons gives the product over the darts of the
overlaps `∑_h w_d(h) u_(nx d)(h)` (`sumCol_hostCycle`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH
open scoped BigOperators

variable {K : Type} [CommRing K] (dim : ℕ → ℕ) (word : ℕ → Word)

omit [CommRing K] in
/-- Blocks whose factors do not read the ribbons of the other blocks, with distinct ribbons, are
apart. -/
theorem blocksApart_of_local : ∀ (blocks : List (List ℕ × ((ℕ → List ℕ) → K))),
    (blocks.flatMap Prod.fst).Nodup →
      (∀ b ∈ blocks, ∀ c e l, e ∈ blocks.flatMap Prod.fst → e ∉ b.1 → b.2 (Function.update c e l) = b.2 c) →
      BlocksApart blocks
  | [], _, _ => trivial
  | b :: bs, nd, loc => by
      rw [List.flatMap_cons] at nd
      have disj := (List.nodup_append.mp nd).2.2
      refine ⟨fun c e l he => loc b List.mem_cons_self c e l (by simp [List.flatMap_cons,he])
          fun h => disj e h e he rfl,
        fun b' hb' c e l he => loc b' (List.mem_cons_of_mem b hb') c e l (by simp [List.flatMap_cons,he])
          fun h => disj e he e (List.mem_flatMap.mpr ⟨b',hb',h⟩) rfl,
        blocksApart_of_local bs (List.nodup_append.mp nd).2.1 fun b' hb' c e l he hb =>
          loc b' (List.mem_cons_of_mem b hb') c e l (by simp [List.flatMap_cons,he]) hb⟩

variable {K' : Type} [Field K'] [StarRing K'] (T : ReplayTable K')

/-- **The host cycles** (Lemma 14.3): with the corner of every dart `d` a rank-one host
matrix `u_d(in) w_d(out)`, the host ribbon written after `d` read by the corner of `nx d`, summing
the host ribbons gives `∏_d ∑_h w_d(h) u_(nx d)(h)`. -/
theorem sumCol_hostCycle (ds : List ℕ) (hout hin nx : ℕ → ℕ) (nd : (ds.map hout).Nodup)
    (perm : (ds.map nx).Perm ds) (link : ∀ d ∈ ds, hin (nx d) = hout d)
    (words : ∀ d ∈ ds, word (hout d) = [(T.L.host,false)]) (u w : ℕ → ℕ → K') (c : ℕ → List ℕ) :
    sumCol T.alphabet.dim word (ds.map hout)
        (fun c' => (ds.map fun d => u d ((c' (hin d)).headD 0) * w d ((c' (hout d)).headD 0)).prod) c =
      (ds.map fun d => ∑ h : Fin T.q, w d h.val * u (nx d) h.val).prod := by
  have reindex : ∀ c' : ℕ → List ℕ, (ds.map fun d => u d ((c' (hin d)).headD 0)).prod =
      (ds.map fun d => u (nx d) ((c' (hout d)).headD 0)).prod := by
    intro c'
    rw [← (perm.map (fun d => u d ((c' (hin d)).headD 0))).prod_eq,List.map_map]
    exact congrArg List.prod (List.map_congr_left fun d hd => by simp [link d hd])
  let blocks : List (List ℕ × ((ℕ → List ℕ) → K')) := ds.map fun d =>
    ([hout d],fun c' => w d ((c' (hout d)).headD 0) * u (nx d) ((c' (hout d)).headD 0))
  have flat : blocks.flatMap Prod.fst = ds.map hout := by
    simp only [blocks,List.flatMap_map]
    clear reindex link words perm nd blocks
    induction ds with
    | nil => rfl
    | cons d ds ih => simp [ih]
  have integrand : (fun c' => (ds.map fun d => u d ((c' (hin d)).headD 0) * w d ((c' (hout d)).headD 0)).prod) =
      fun c' => (blocks.map fun b => b.2 c').prod := by
    funext c'
    rw [List.prod_map_mul,reindex,mul_comm,← List.prod_map_mul]
    simp only [blocks,List.map_map,Function.comp_def]
  have apart : BlocksApart blocks := by
    refine blocksApart_of_local blocks (by rw [flat]; exact nd) fun b hb c' e l _ he => ?_
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp hb
    have : hout d ≠ e := fun h => he (h ▸ List.mem_singleton_self _)
    simp only [Function.update_of_ne this]
  rw [integrand,← flat,sumCol_prod_blocks T.alphabet.dim word blocks (by rw [flat]; exact nd) apart c]
  simp only [blocks,List.map_map,Function.comp_def]
  refine congrArg List.prod (List.map_congr_left fun d hd => ?_)
  rw [sumCol_host T word (hout d) (words d hd)]
  simp

/-- **Pairs of ribbons** (Lemma 14.3): factors reading two ribbons each, the pairs
distinct, contract pair by pair. -/
theorem sumCol_pairs {K : Type} [CommRing K] (dim : ℕ → ℕ) (word : ℕ → Word) (es : List (ℕ × ℕ)) (rib : ℕ → ℕ)
    (nd : (es.flatMap fun e => [rib e.1,rib e.2]).Nodup) (F : ℕ × ℕ → List ℕ → List ℕ → K) (c : ℕ → List ℕ) :
    sumCol dim word (es.flatMap fun e => [rib e.1,rib e.2]) (fun c' => (es.map fun e => F e (c' (rib e.1)) (c' (rib e.2))).prod) c =
      (es.map fun e => sumOver dim (word (rib e.1)) fun l => sumOver dim (word (rib e.2)) fun l' => F e l l').prod := by
  let blocks : List (List ℕ × ((ℕ → List ℕ) → K)) := es.map fun e =>
    ([rib e.1,rib e.2],fun c' => F e (c' (rib e.1)) (c' (rib e.2)))
  have flat : blocks.flatMap Prod.fst = es.flatMap fun e => [rib e.1,rib e.2] := by
    simp only [blocks,List.flatMap_map]
  have apart : BlocksApart blocks := by
    refine blocksApart_of_local blocks (by rw [flat]; exact nd) fun b hb c' e l _ he => ?_
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hb
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at he
    simp only [Function.update_of_ne (Ne.symm he.1),Function.update_of_ne (Ne.symm he.2)]
  have := sumCol_prod_blocks dim word blocks (by rw [flat]; exact nd) apart c
  rw [flat] at this
  simp only [blocks,List.map_map,Function.comp_def] at this
  rw [this]
  refine congrArg List.prod (List.map_congr_left fun p hp => ?_)
  have ne : rib p.1 ≠ rib p.2 := by
    have sub : [rib p.1,rib p.2].Nodup := (List.nodup_flatMap.mp nd).1 p hp
    simpa using sub
  simp only [sumCol,Function.update_self,Function.update_of_ne ne]

end SymPlGH.Record.Direct
