module

public import SymPlGH.Even.Direct.HostPassageRegion

/-!
# A strip on a corner stem is the host passage on that corner, on the drawing

See Section 14. The region form of `stripQ_hostPass` and
`stripP_hostPass` (`ReplayTable.strip_hostPass_region`): a crossing of a gate stem next to a corner leaf is the
host passage of its word on the host edge above that leaf.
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

/-- **A strip on a corner stem is the host passage on that corner** (Lemma 14.7 and Theorem 14.10), on the drawing: the
strip of the shore `s` of the word of `yIn` (leg in `r`, leg out `ℓ`) followed by the corner `(ℓ; h → b)`, summed
over `ℓ`, equals the corner `(r; h' → b')` inside the host passage `(h; yIn; h', b'; yOut; b)`, summed over the
ends `h'`, `b'` of its segment. -/
theorem strip_hostPass_region (s : Bool) (ws : WordProgram) (word : ℕ → Word) (r ℓ h b h' b' yIn yOut : ℕ)
    (distinct : [h,b,r,ℓ,yIn,yOut,h',b'].Nodup)
    (wr : word r = [(T.L.strand s,false)]) (wℓ : word ℓ = [(T.L.strand s,false)])
    (wh : word h = [(T.L.host,false)]) (wb : word b = [(T.L.host,false)])
    (wh' : word h' = [(T.L.host,false)]) (wb' : word b' = [(T.L.host,false)])
    (wY : word yOut = word yIn) (old : ∀ a ∈ word yIn, a.1 ∈ T.oldLetters)
    (based : PathChain T.letterPath 1 (word yIn))
    (c : ℕ → List ℕ) (vIn : Valid T.alphabet.dim (word yIn) (c yIn)) (vOut : Valid T.alphabet.dim (word yIn) (c yOut))
    (t a bb : Fin T.q) (cr : c r = [t.val]) (ch : c h = [a.val]) (cb : c b = [bb.val]) :
    regionValue T.alphabet ws word [ℓ] [stripNode (T.strip s) r yIn yOut ℓ, cornerNode (T.L.corner s) ℓ h b] c =
      regionValue T.alphabet ws word [h',b']
        [cornerNode (T.L.corner s) r h' b', hostPassNode T.hostPass ⟨h,h',b',b,yIn,yOut⟩] c := by
  have nd := distinct
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true,
    not_false_eq_true] at nd
  -- the left side: the chain of one strip ending at the corner
  have L := T.chain_region s ws word h b a.val bb.val a.isLt bb.isLt [(yIn,yOut,ℓ,true)] r t.val c
    (by intro l hl; simp only [List.mem_singleton] at hl; subst hl; rfl)
    (by simpa [linkLegs] using distinct.sublist (List.sublist_append_left [h,b,r,ℓ,yIn,yOut] [h',b']))
    ⟨by intro e he; simp [linkLegs] at he; rcases he with rfl | rfl <;> assumption,
      by intro l hl; simp at hl; subst hl; exact ⟨wY,old,based⟩⟩
    (by intro l hl; simp at hl; subst hl; exact ⟨vIn,vOut⟩) ch cb cr t.isLt
  simp only [linkLegs,List.tail_cons,linkNodes,↓reduceIte,linkEnd,List.singleton_append] at L
  rw [show [stripNode (T.strip s) r yIn yOut ℓ, cornerNode (T.L.corner s) ℓ h b] =
    stripNode (T.strip s) r yIn yOut ℓ :: [cornerNode (T.L.corner s) ℓ h b] from rfl,L]
  simp only [chainOp,LinearMap.comp_apply,LinearMap.id_apply]
  rw [hostBlock_apply_expand]
  -- the right side: the corner inside the host passage
  unfold regionValue
  rw [sumCol_cons_single T.alphabet.dim word h' T.L.host wh',
    sum_dim_eq T T.dim_host (fun i => sumCol T.alphabet.dim word [b'] (fun c' =>
      ([cornerNode (T.L.corner s) r h' b',hostPassNode T.hostPass ⟨h,h',b',b,yIn,yOut⟩].map
        (vertexTensor T.alphabet ws word c')).prod) (Function.update c h' [i]))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sumCol_cons_single T.alphabet.dim word b' T.L.host wb',
    sum_dim_eq T T.dim_host (fun j => sumCol T.alphabet.dim word [] (fun c' =>
      ([cornerNode (T.L.corner s) r h' b',hostPassNode T.hostPass ⟨h,h',b',b,yIn,yOut⟩].map
        (vertexTensor T.alphabet ws word c')).prod) (Function.update (Function.update c h' [i.val]) b' [j]))]
  refine Finset.sum_congr rfl fun j _ => ?_
  set c'' := Function.update (Function.update c h' [i.val]) b' [j.val] with hc''
  obtain ⟨⟨n1,n2,n3,n4,n5,n6,n7⟩,⟨m1,m2,m3,m4,m5,m6⟩,⟨k1,k2,k3,k4,k5⟩,⟨j1,j2,j3,j4⟩,⟨i1,i2,i3⟩,⟨g1,g2⟩,f1⟩ := nd
  have up : ∀ e, e ≠ h' → e ≠ b' → c'' e = c e := fun e e₁ e₂ => by
    rw [hc'',Function.update_of_ne e₂,Function.update_of_ne e₁]
  have ch' : c'' h' = [i.val] := by rw [hc'',Function.update_of_ne f1,Function.update_self]
  have cb' : c'' b' = [j.val] := by rw [hc'',Function.update_self]
  simp only [sumCol,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
  rw [T.vertexTensor_corner s ws word c'' r h' b',
    T.vertexTensor_hostPass ws word c'' ⟨h,h',b',b,yIn,yOut⟩ (word yIn) wh wh' wb' wb rfl wY a i j bb
      (up h n6 n7 ▸ ch) ch' cb' (up b m5 m6 ▸ cb)
      (by rw [up yIn i2 i3]; exact (valid_length vIn))
      (by rw [up yOut g1 g2]; exact (valid_length vOut))]
  rw [up r k4 k5,ch',cb',cr,up yIn i2 i3,up yOut g1 g2]
  simp [cornerMat]

end ReplayTable

end SymPlGH.Record.Direct
