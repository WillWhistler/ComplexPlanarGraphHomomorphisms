module

public import SymPlGH.Even.Direct.Bigon.BigonTag1
public import SymPlGH.Even.Direct.BlackLeafAt

/-!
# The black leaf petal: the grafts of the fringe leaves

See Section 14. At an endpoint of degree two there is no other corner to receive
the fringe leaves of its shore: such a leaf is grafted onto the COPY node of the endpoint. The leaf keeps its decoder
and its chain, extended by a copy of the strip of the stem of the corner, its chain ends at a new leg `g` of the COPY
node, and its corner coupon is absorbed by the corner of the endpoint.

The graft is plane in exactly one arrangement on each side of the corner `A`:
* a leaf just before the corner (`graftBeforeOld`, `graftBeforeNew`): the new leg just before `n_A` in the COPY node,
  the stem strip cut to `y₁ → y_m`, the chain extended by `(y_m, y₂, g)`;
* a leaf just after the corner (`graftAfterOld`, `graftAfterNew`): the new leg just after `n_A`, the stem strip cut to
  `y_m → y₂`, the chain extended by `(y₁, y_m, g)`.
The value identity is the one of the slides: the two strips of one row of the passage multiply to one.

* `ReplayTable.openChain_region`, `ReplayTable.graftChain_region`: a decoder grafted at a leg of a fixed colour.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap
open scoped BigOperators

/-- A chain of strips read from its other end: the links in reverse order, each from its next leg back to its previous
leg, with the opposite orientation. -/
def revLinks : ℕ → List StripLink → List StripLink
  | _, [] => []
  | prev, (y₁,y₂,next,fr) :: rest => revLinks next rest ++ [(y₁,y₂,prev,!fr)]

/-- The decoder grafted from a fringe leaf whose chain, extended by the strip `(y, y', g, true)`, ends at the leg `g`
of a COPY node. -/
def graftOf (f : FringeLeaf) (y y' g : ℕ) : GraftedDecoder :=
  ⟨f.shore,g,revLinks f.leg (f.links ++ [(y,y',g,true)]),f.decoder,f.input⟩

/-- The link nodes of concatenated links are those of the parts, the second from the end of the
first. -/
theorem linkNodes_append' (label : ℕ) : ∀ (prev : ℕ) (l₁ l₂ : List StripLink),
    linkNodes label prev (l₁ ++ l₂) = linkNodes label prev l₁ ++ linkNodes label (linkEnd prev l₁) l₂
  | _, [], _ => rfl
  | prev, (y₁,y₂,next,fr) :: rest, l₂ => by
      simp only [List.cons_append,linkNodes,linkEnd]
      rw [linkNodes_append' label next rest l₂]

/-- The end of concatenated links is the end of the second part from the end of the first. -/
theorem linkEnd_append' : ∀ (prev : ℕ) (l₁ l₂ : List StripLink), linkEnd prev (l₁ ++ l₂) = linkEnd (linkEnd prev l₁) l₂
  | _, [], _ => rfl
  | prev, (y₁,y₂,next,fr) :: rest, l₂ => by
      simp only [List.cons_append,linkEnd]; exact linkEnd_append' next rest l₂

/-- The reversed chain has the same strips, in the reverse order. -/
theorem linkNodes_revLinks (label : ℕ) : ∀ (prev : ℕ) (links : List StripLink),
    linkNodes label (linkEnd prev links) (revLinks prev links) = (linkNodes label prev links).reverse ∧
      linkEnd (linkEnd prev links) (revLinks prev links) = prev
  | _, [] => ⟨rfl,rfl⟩
  | prev, (y₁,y₂,next,fr) :: rest => by
      obtain ⟨h₁,h₂⟩ := linkNodes_revLinks label next rest
      simp only [revLinks,linkEnd,linkNodes,List.reverse_cons]
      rw [linkNodes_append',h₁,h₂,linkEnd_append',h₂]
      refine ⟨?_,rfl⟩
      congr 1
      cases fr <;> simp [linkNodes]

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- The nodes of a grafted leaf in the orientation of its fringe chain: the decoder and the chain extended by the
strip `(y, y', g, true)` to the leg `g`. -/
def graftNodes (f : FringeLeaf) (y y' g : ℕ) : List MacroVertex :=
  decoderNode f.decoder f.input f.leg :: linkNodes (T.strip f.shore) f.leg (f.links ++ [(y,y',g,true)])

/-- **The nodes of a grafted leaf are those of the grafted decoder.** -/
theorem graftNodes_perm (f : FringeLeaf) (y y' g : ℕ) :
    (T.graftNodes f y y' g).Perm ((graftOf f y y' g).nodes T) := by
  obtain ⟨h₁,h₂⟩ := linkNodes_revLinks (T.strip f.shore) f.leg (f.links ++ [(y,y',g,true)])
  have e : linkEnd f.leg (f.links ++ [(y,y',g,true)]) = g := by rw [linkEnd_append']; rfl
  rw [e] at h₁ h₂
  simp only [graftNodes,graftOf,GraftedDecoder.nodes]
  rw [h₁,h₂]
  exact (List.Perm.cons _ (List.reverse_perm _).symm).trans (List.perm_append_singleton _ _).symm

/-- A region does not read the colour of a ribbon that is neither summed nor a port of its nodes. -/
theorem regionValue_update_away (ws : WordProgram) (word : ℕ → Word) (I : List ℕ) (R : List MacroVertex)
    (c : ℕ → List ℕ) (x : ℕ) (l : List ℕ) (hI : x ∉ I) (hR : ∀ v ∈ R, x ∉ v.2.map Prod.fst) :
    regionValue T.alphabet ws word I R (Function.update c x l) = regionValue T.alphabet ws word I R c := by
  unfold regionValue
  rw [sumCol_update_out T.alphabet.dim word x l I hI]
  congr 1
  funext c'
  congr 1
  exact List.map_congr_left fun v hv => vertexTensor_update T.alphabet ws word c' v x l (hR v hv)

/-- **A chain of strips ending at a leg of a fixed colour** (Section 14): the chain from the leg `prev`,
weighted by `β` at the colour of `prev`, each strip reading its leg in on the side of `prev`, extended by the strip
`(y, y', g, true)` to the leg `g` of colour `r`, summed over the legs after `prev`, is the coefficient of the extended
chain at `r`. -/
theorem openChain_region (s : Bool) (ws : WordProgram) (word : ℕ → Word) (y y' g r : ℕ)
    (wg : word g = [(T.L.strand s,false)]) (wy : word y' = word y) :
    ∀ (links : List StripLink) (prev : ℕ) (β : ℕ → K) (c : ℕ → List ℕ),
      (∀ l ∈ links, l.2.2.2 = true) →
      (g :: y :: y' :: (linkLegs prev links ++ chainYs links)).Nodup →
      ChainWords word T.oldLetters T.letterPath (T.L.strand s) prev links →
      (∀ l ∈ links, Valid T.alphabet.dim (word l.1) (c l.1) ∧ Valid T.alphabet.dim (word l.1) (c l.2.1)) →
      Valid T.alphabet.dim (word y) (c y) → Valid T.alphabet.dim (word y) (c y') → c g = [r] →
      ∑ t : Fin T.q, β t.val * regionValue T.alphabet ws word (linkLegs prev links).tail
          (linkNodes (T.strip s) prev (links ++ [(y,y',g,true)])) (Function.update c prev [t.val]) =
        T.chainCoef s word c (links ++ [(y,y',g,true)]) β r := by
  intro links
  induction links with
  | nil =>
      intro prev β c _ nd cw _ vy vy' cg
      have gp : g ≠ prev := by intro h; simp [h,linkLegs] at nd
      have yp : y ≠ prev := by intro h; simp [h,linkLegs] at nd
      have y'p : y' ≠ prev := by intro h; simp [h,linkLegs] at nd
      have wp : word prev = [(T.L.strand s,false)] := cw.1 prev (List.mem_singleton_self _)
      refine Finset.sum_congr rfl fun t _ => ?_
      first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
      simp only [List.nil_append,linkNodes,↓reduceIte,linkLegs,List.tail_cons,regionValue,sumCol,List.map_cons,
        List.map_nil,List.prod_cons,List.prod_nil,mul_one]
      exact T.vertexTensor_strip ws word _ s prev y y' g (word y) t.val r (c y) (c y') wp wg rfl wy
        (Function.update_self ..) (by rw [Function.update_of_ne gp]; exact cg)
        (Function.update_of_ne yp ..) (Function.update_of_ne y'p ..) (valid_length vy) (valid_length vy')
  | cons link rest ih =>
      obtain ⟨y₁,y₂,next,fr⟩ := link
      intro prev β c flags nd cw vl vy vy' cg
      have frTrue : fr = true := flags _ List.mem_cons_self
      subst frTrue
      set J := linkLegs next rest with hJ
      set F := chainYs rest with hF
      have ndAll : (g :: y :: y' :: prev :: (J ++ y₁ :: y₂ :: F)).Nodup := by
        have e : linkLegs prev ((y₁,y₂,next,true) :: rest) ++ chainYs ((y₁,y₂,next,true) :: rest) =
            prev :: (J ++ y₁ :: y₂ :: F) := by
          simp [linkLegs,chainYs,hJ,hF]
        rw [← e]; exact nd
      have nextJ : next ∈ J := head_mem_linkLegs next rest
      have sub : ∀ l' : List ℕ, (∀ x, l'.count x ≤ (g :: y :: y' :: prev :: (J ++ y₁ :: y₂ :: F)).count x) →
          l'.Nodup := fun l' h => nodup_of_count_le ndAll h
      have Jnd : J.Nodup := sub J fun x => by simp only [List.count_cons,List.count_append]; omega
      have prevOut : prev ∉ g :: y :: y' :: (J ++ y₁ :: y₂ :: F) := by
        have := sub (prev :: g :: y :: y' :: (J ++ y₁ :: y₂ :: F)) fun x => by
          simp only [List.count_cons,List.count_append]; omega
        exact (List.nodup_cons.mp this).1
      have yOut : ∀ z ∈ [y₁,y₂], z ∉ J ∧ z ≠ prev := by
        intro z hz
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
        have h₁ := sub (y₁ :: y₂ :: prev :: J) fun x => by simp only [List.count_cons,List.count_append]; omega
        simp only [List.nodup_cons,List.mem_cons,not_or] at h₁
        rcases hz with rfl | rfl
        · exact ⟨h₁.1.2.2,h₁.1.2.1⟩
        · exact ⟨h₁.2.1.2,h₁.2.1.1⟩
      have nextTail : next ∉ J.tail := by
        have := Jnd
        rw [hJ,linkLegs_eq_cons_tail next rest] at this
        exact (List.nodup_cons.mp this).1
      have pn : prev ≠ next := fun h => prevOut (by simp [h,nextJ])
      have py₁ : prev ≠ y₁ := fun h => (yOut y₁ (by simp)).2 h.symm
      have py₂ : prev ≠ y₂ := fun h => (yOut y₂ (by simp)).2 h.symm
      have ny₁ : next ≠ y₁ := fun h => (yOut y₁ (by simp)).1 (h ▸ nextJ)
      have ny₂ : next ≠ y₂ := fun h => (yOut y₂ (by simp)).1 (h ▸ nextJ)
      have wp : word prev = [(T.L.strand s,false)] := cw.1 prev List.mem_cons_self
      have wn : word next = [(T.L.strand s,false)] := cw.1 next (List.mem_cons_of_mem _ nextJ)
      obtain ⟨w₂,-,-⟩ := cw.2 (y₁,y₂,next,true) List.mem_cons_self
      obtain ⟨v₁,v₂⟩ := vl (y₁,y₂,next,true) List.mem_cons_self
      have cwRest : ChainWords word T.oldLetters T.letterPath (T.L.strand s) next rest :=
        ⟨fun e he => cw.1 e (List.mem_cons_of_mem _ he),fun l hl => cw.2 l (List.mem_cons_of_mem _ hl)⟩
      have ndRest : (g :: y :: y' :: (linkLegs next rest ++ chainYs rest)).Nodup :=
        sub _ fun x => by simp only [hJ,hF,List.count_cons,List.count_append]; omega
      -- the strip does not read the legs after `next`
      have stripAway : ∀ e ∈ J.tail, e ∉ (stripNode (T.strip s) prev y₁ y₂ next).2.map Prod.fst := by
        intro e he hp
        have eJ : e ∈ J := List.mem_of_mem_tail he
        simp only [stripNode,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl
        · exact prevOut (by simp [eJ])
        · exact (yOut _ (by simp)).1 eJ
        · exact nextTail he
        · exact (yOut _ (by simp)).1 eJ
      -- `prev` is read neither by the rest of the chain nor summed there
      have prevRest : ∀ v ∈ linkNodes (T.strip s) next (rest ++ [(y,y',g,true)]), prev ∉ v.2.map Prod.fst := by
        intro v hv hp
        obtain ⟨p,hp',ep⟩ := List.mem_map.mp hp
        have legs := linkNodes_ports (T.strip s) next (rest ++ [(y,y',g,true)]) v hv p hp'
        rw [ep,linkLegs_append_single] at legs
        simp only [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.mem_append,
          List.mem_cons,List.not_mem_nil,or_false] at legs
        apply prevOut
        simp only [hJ,hF,chainYs,List.mem_cons,List.mem_append]
        tauto
      have each : ∀ t : Fin T.q, regionValue T.alphabet ws word (linkLegs prev ((y₁,y₂,next,true) :: rest)).tail
          (linkNodes (T.strip s) prev (((y₁,y₂,next,true) :: rest) ++ [(y,y',g,true)])) (Function.update c prev [t.val]) =
          ∑ w : Fin T.q, wordBlock T.q (T.pass s) (word y₁) w.val t.val (c y₁) (c y₂) *
            regionValue T.alphabet ws word J.tail (linkNodes (T.strip s) next (rest ++ [(y,y',g,true)]))
              (Function.update c next [w.val]) := by
        intro t
        rw [show (linkLegs prev ((y₁,y₂,next,true) :: rest)).tail = next :: J.tail by
          rw [show linkLegs prev ((y₁,y₂,next,true) :: rest) = prev :: J from rfl,List.tail_cons,hJ]
          exact linkLegs_eq_cons_tail next rest]
        simp only [List.cons_append,linkNodes,↓reduceIte]
        unfold regionValue
        rw [sumCol_cons_single T.alphabet.dim word next (T.L.strand s) wn]
        have e := sum_dim_eq T (T.dim_strand s) (fun w => wordBlock T.q (T.pass s) (word y₁) w t.val (c y₁) (c y₂) *
          sumCol T.alphabet.dim word J.tail (fun c' => ((linkNodes (T.strip s) next (rest ++ [(y,y',g,true)])).map
            (vertexTensor T.alphabet ws word c')).prod) (Function.update c next [w]))
        beta_reduce at e
        rw [← e]
        refine Finset.sum_congr rfl fun w _ => ?_
        simp only [List.map_cons,List.prod_cons]
        rw [sumCol_mul_left T.alphabet.dim word J.tail _ _
          (fun c' e l he => vertexTensor_update T.alphabet ws word c' _ e l (stripAway e he))]
        have strip := T.vertexTensor_strip ws word (Function.update (Function.update c prev [t.val]) next [w.val]) s prev
          y₁ y₂ next (word y₁) t.val w.val (c y₁) (c y₂) wp wn rfl w₂
          (by rw [Function.update_of_ne pn]; exact Function.update_self ..) (Function.update_self ..)
          (by rw [Function.update_of_ne (Ne.symm ny₁),Function.update_of_ne (Ne.symm py₁)])
          (by rw [Function.update_of_ne (Ne.symm ny₂),Function.update_of_ne (Ne.symm py₂)])
          (valid_length v₁) (valid_length v₂)
        rw [strip]
        congr 1
        rw [Function.update_comm pn]
        have away := T.regionValue_update_away ws word J.tail (linkNodes (T.strip s) next (rest ++ [(y,y',g,true)]))
          (Function.update c next [w.val]) prev [t.val] (fun h => prevOut (by simp [List.mem_of_mem_tail h])) prevRest
        unfold regionValue at away
        exact away
      simp only [each]
      have step := ih next (fun w => ∑ u : Fin T.q, β u.val * wordBlock T.q (T.pass s) (word y₁) w u.val (c y₁) (c y₂)) c
        (fun l hl => flags l (List.mem_cons_of_mem _ hl)) ndRest cwRest
        (fun l hl => vl l (List.mem_cons_of_mem _ hl)) vy vy' cg
      rw [show ((y₁,y₂,next,true) :: rest) ++ [(y,y',g,true)] = (y₁,y₂,next,true) :: (rest ++ [(y,y',g,true)]) from rfl]
      simp only [chainCoef]
      rw [← step]
      simp only [Finset.mul_sum,Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun u _ => ?_
      ring

/-- **A decoder grafted at a leg of a fixed colour** (Lemma 14.9): the decoder of the leaf `f` and its chain extended by
the strip `(y, y', g, true)`, summed over the legs of the chain of `f`, read the colour `r` of `g`: the coefficient of the
extended chain at `r`. -/
theorem graftChain_region (ws : WordProgram) (word : ℕ → Word) (f : FringeLeaf) (y y' g r : ℕ) (c : ℕ → List ℕ)
    (good : T.LeafGood word c f) (cg : c g = [r])
    (nd : (g :: y :: y' :: f.input :: (linkLegs f.leg f.links ++ chainYs f.links)).Nodup)
    (wg : word g = [(T.L.strand f.shore,false)]) (wy : word y' = word y)
    (vy : Valid T.alphabet.dim (word y) (c y)) (vy' : Valid T.alphabet.dim (word y) (c y')) :
    regionValue T.alphabet ws word (linkLegs f.leg f.links) (T.graftNodes f y y' g) c =
      T.chainCoef f.shore word c (f.links ++ [(y,y',g,true)])
        (fun t => T.old.coupon f.decoder [] (word f.input ++ [(T.L.strand f.shore,false)]) (c f.input ++ [t]) []) r := by
  have sub : ∀ l' : List ℕ, (∀ x, l'.count x ≤ (g :: y :: y' :: f.input :: (linkLegs f.leg f.links ++
      chainYs f.links)).count x) → l'.Nodup := fun l' h => nodup_of_count_le nd h
  have legMem : f.leg ∈ linkLegs f.leg f.links := head_mem_linkLegs f.leg f.links
  have legsNd : (linkLegs f.leg f.links).Nodup := sub _ fun x => by
    simp only [List.count_cons,List.count_append]; omega
  have tailAway : f.leg ∉ (linkLegs f.leg f.links).tail := by
    have := legsNd
    rw [linkLegs_eq_cons_tail f.leg f.links] at this
    exact (List.nodup_cons.mp this).1
  have inputOut : f.input ∉ linkLegs f.leg f.links := by
    have := sub (f.input :: linkLegs f.leg f.links) fun x => by simp only [List.count_cons,List.count_append]; omega
    exact (List.nodup_cons.mp this).1
  have zLeg : f.input ≠ f.leg := fun h => inputOut (h ▸ legMem)
  have decAway : ∀ e ∈ (linkLegs f.leg f.links).tail, e ∉ (decoderNode f.decoder f.input f.leg).2.map Prod.fst := by
    intro e he hp
    simp only [decoderNode,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl
    · exact inputOut (List.mem_of_mem_tail he)
    · exact tailAway he
  have wl : word f.leg = [(T.L.strand f.shore,false)] := good.chain.1 f.leg legMem
  have open_ := T.openChain_region f.shore ws word y y' g r wg wy f.links f.leg
    (fun t => T.old.coupon f.decoder [] (word f.input ++ [(T.L.strand f.shore,false)]) (c f.input ++ [t]) []) c
    good.flags (sub _ fun x => by simp only [List.count_cons,List.count_append]; omega) good.chain good.valid vy vy' cg
  rw [← open_]
  unfold regionValue
  conv_lhs => rw [linkLegs_eq_cons_tail f.leg f.links,sumCol_cons_single T.alphabet.dim word f.leg (T.L.strand f.shore) wl]
  have e := sum_dim_eq T (T.dim_strand f.shore) (fun t =>
    T.old.coupon f.decoder [] (word f.input ++ [(T.L.strand f.shore,false)]) (c f.input ++ [t]) [] *
      sumCol T.alphabet.dim word (linkLegs f.leg f.links).tail
        (fun c' => ((linkNodes (T.strip f.shore) f.leg (f.links ++ [(y,y',g,true)])).map
          (vertexTensor T.alphabet ws word c')).prod) (Function.update c f.leg [t]))
  beta_reduce at e
  rw [← e]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [graftNodes,List.map_cons,List.prod_cons]
  rw [sumCol_mul_left T.alphabet.dim word _ _ _
    (fun c' e l he => vertexTensor_update T.alphabet ws word c' _ e l (decAway e he))]
  rw [vertexTensor_decoder T good.member,Function.update_of_ne zLeg,Function.update_self,wl]

/-- The coefficient of a grafted decoder: the coefficients of the leaf read through the copied strip. -/
theorem graft_coef (word : ℕ → Word) (c : ℕ → List ℕ) (f : FringeLeaf) (y y' g r : ℕ) :
    T.chainCoef f.shore word c (f.links ++ [(y,y',g,true)])
        (fun t => T.old.coupon f.decoder [] (word f.input ++ [(T.L.strand f.shore,false)]) (c f.input ++ [t]) []) r =
      ∑ u : Fin T.q, T.leafCoef word c f u.val * wordBlock T.q (T.pass f.shore) (word y) r u.val (c y) (c y') := by
  rw [T.chainCoef_append_single]
  rfl

/-- The region before the graft, the leaf before the corner of `A`: its value at fixed colours. -/
theorem graftOld_before (s : Bool) (ws : WordProgram) (word : ℕ → Word) (f : FringeLeaf) (hs : f.shore = s)
    (ℓA nA y₁ y₂ hin hmid hout : ℕ) (W : Word) (fin : f.hostIn = hin) (fout : f.hostOut = hmid)
    (nd : (nA :: ℓA :: y₁ :: y₂ :: hout :: hin :: hmid :: f.input ::
      (linkLegs f.leg f.links ++ chainYs f.links)).Nodup)
    (wℓ : word ℓA = [(T.L.strand s,false)]) (wn : word nA = [(T.L.strand s,false)])
    (whmid : word hmid = [(T.L.host,false)]) (wy₁ : word y₁ = W) (wy₂ : word y₂ = W)
    (c : ℕ → List ℕ) (good : T.LeafGood word c f) (r t a₀ b₀ : ℕ) (ht : t < T.q) (ha₀ : a₀ < T.q) (hb₀ : b₀ < T.q)
    (cn : c nA = [r]) (cℓ : c ℓA = [t]) (cin : c hin = [a₀]) (cout : c hout = [b₀])
    (vy₁ : Valid T.alphabet.dim W (c y₁)) (vy₂ : Valid T.alphabet.dim W (c y₂)) :
    regionValue T.alphabet ws word (hmid :: linkLegs f.leg f.links)
        (stripNode (T.strip s) ℓA y₁ y₂ nA :: (FringeLeaf.nodes T f ++ [cornerNode (T.L.corner s) ℓA hmid hout])) c =
      wordBlock T.q (T.pass s) W r t (c y₁) (c y₂) * (T.leafCoef word c f t * T.cornerMat s t ⟨a₀,ha₀⟩ ⟨b₀,hb₀⟩) := by
  set R := linkLegs f.leg f.links ++ chainYs f.links with hR
  have sub : ∀ l' : List ℕ, (∀ x, l'.count x ≤ (nA :: ℓA :: y₁ :: y₂ :: hout :: hin :: hmid :: f.input :: R).count x) →
      l'.Nodup := fun l' h => nodup_of_count_le nd h
  have ribF : leafRibbons f = hmid :: f.input :: R := by simp [leafRibbons,hR,chainYs,fout]
  have oldSplit : regionValue T.alphabet ws word (hmid :: linkLegs f.leg f.links)
      (stripNode (T.strip s) ℓA y₁ y₂ nA :: (FringeLeaf.nodes T f ++ [cornerNode (T.L.corner s) ℓA hmid hout])) c =
      regionValue T.alphabet ws word [] [stripNode (T.strip s) ℓA y₁ y₂ nA] c *
        regionValue T.alphabet ws word (hmid :: pathInternal [f])
          ([f].flatMap (FringeLeaf.nodes T) ++ [cornerNode (T.L.corner s) ℓA hmid hout]) c := by
    have := regionValue_append T.alphabet ws word [] (hmid :: linkLegs f.leg f.links)
      [stripNode (T.strip s) ℓA y₁ y₂ nA]
      (FringeLeaf.nodes T f ++ [cornerNode (T.L.corner s) ℓA hmid hout]) List.nodup_nil ?_ (by simp) c
    · simpa [pathInternal] using this
    · intro v hv e he hp
      have nd' := sub (nA :: ℓA :: y₁ :: y₂ :: hmid :: linkLegs f.leg f.links)
        (fun x => by simp only [hR,List.count_cons,List.count_append,List.count_nil]; omega)
      rw [List.mem_singleton] at hv
      subst hv
      simp only [stripNode,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hp
      simp only [List.nodup_cons,List.mem_cons,not_or] at nd'
      grind
  have ndOld : (hin :: [f].flatMap leafRibbons).Nodup := by
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,ribF]
    exact sub _ fun x => by simp only [hR,List.count_cons,List.count_append,List.count_nil]; omega
  have ndℓ : (ℓA :: hout :: hin :: hmid :: f.input :: R).Nodup :=
    sub _ fun x => by simp only [hR,List.count_cons,List.count_append,List.count_nil]; omega
  have ndhm : (hmid :: f.input :: R).Nodup := sub _ fun x => by
    simp only [hR,List.count_cons,List.count_append,List.count_nil]; omega
  have oldCorner := T.shorePathCorner_region s ws word [f] ℓA hin hout hmid c t a₀ b₀ ha₀ hb₀ cℓ cin cout
    ⟨fin,fout.symm⟩ ndOld (List.cons_ne_nil _ _) (fun f' hf' => by rw [List.mem_singleton.mp hf']; exact good)
    (fun f' hf' => by rw [List.mem_singleton.mp hf',fout]; exact whmid) whmid
    (by rw [List.flatMap_cons,List.flatMap_nil,List.append_nil,ribF]
        simp only [List.nodup_cons,List.mem_cons,not_or] at ndℓ
        simp only [List.mem_cons,not_or]; exact ⟨ndℓ.1.2.1,ndℓ.1.2.2.1,ndℓ.1.2.2.2.1,ndℓ.1.2.2.2.2⟩)
    (by rw [List.flatMap_cons,List.flatMap_nil,List.append_nil,ribF]
        simp only [List.nodup_cons,List.mem_cons,not_or] at ndℓ
        simp only [List.mem_cons,not_or]; exact ⟨ndℓ.2.1.1,ndℓ.2.1.2.1,ndℓ.2.1.2.2.1,ndℓ.2.1.2.2.2⟩)
    (by
      simp only [pathInternal]
      intro h
      exact (List.nodup_cons.mp ndhm).1 (List.mem_cons_of_mem _ (List.mem_append_left _ h)))
    (fun f' hf' e he => by
      rw [List.mem_singleton.mp hf'] at he
      intro h; subst h
      simp only [leafOld,List.mem_cons] at he
      rcases he with h | h
      · exact (List.nodup_cons.mp ndhm).1 (by rw [h]; exact List.mem_cons_self)
      · exact (List.nodup_cons.mp ndhm).1 (List.mem_cons_of_mem _ (by rw [hR]; exact List.mem_append_right _ h)))
  have readsF : T.ChainReads word c f.links := T.chainReads_of_chain word c _ f.leg f.links good.chain good.valid
  rw [oldSplit,oldCorner,regionValue_nil_nodes]
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
    T.vertexTensor_strip ws word c s ℓA y₁ y₂ nA W t r (c y₁) (c y₂) wℓ wn wy₁ wy₂ cℓ cn rfl rfl
      (valid_length vy₁) (valid_length vy₂)]
  rw [T.leafMat_sum word c f readsF,hs,
    show t = (⟨t,ht⟩ : Fin T.q).val from rfl,T.sum_mul_cornerMat s _ ⟨t,ht⟩]
  simp only [Matrix.smul_apply,smul_eq_mul]

/-- The region after the graft before the corner of `A`: the cut strip `(ℓ_A; y₁ → y_m; n_A)`, the corner of `A` and
the grafted leaf, its chain extended by `(y_m, y₂, g)`, at fixed colours, `g` of the colour of `n_A`. -/
theorem graftNew_before (s : Bool) (ws : WordProgram) (word : ℕ → Word) (f : FringeLeaf) (hs : f.shore = s)
    (ℓA nA y₁ y₂ ym hin hout g : ℕ) (W : Word)
    (nd : (nA :: ℓA :: y₁ :: y₂ :: ym :: hout :: g :: hin :: f.input ::
      (linkLegs f.leg f.links ++ chainYs f.links)).Nodup)
    (wℓ : word ℓA = [(T.L.strand s,false)]) (wn : word nA = [(T.L.strand s,false)])
    (wg : word g = [(T.L.strand s,false)]) (wy₁ : word y₁ = W) (wy₂ : word y₂ = W) (wym : word ym = W)
    (oldW : ∀ a ∈ W, a.1 ∈ T.oldLetters)
    (c : ℕ → List ℕ) (good : T.LeafGood word c f) (r t a₀ b₀ : ℕ) (ht : t < T.q) (ha₀ : a₀ < T.q) (hb₀ : b₀ < T.q)
    (cn : c nA = [r]) (cg : c g = [r]) (cℓ : c ℓA = [t]) (cin : c hin = [a₀]) (cout : c hout = [b₀])
    (vy₁ : Valid T.alphabet.dim W (c y₁)) (vy₂ : Valid T.alphabet.dim W (c y₂)) :
    regionValue T.alphabet ws word (ym :: linkLegs f.leg f.links)
        (stripNode (T.strip s) ℓA y₁ ym nA :: cornerNode (T.L.corner s) ℓA hin hout :: T.graftNodes f ym y₂ g) c =
      wordBlock T.q (T.pass s) W r t (c y₁) (c y₂) * (T.leafCoef word c f t * T.cornerMat s t ⟨a₀,ha₀⟩ ⟨b₀,hb₀⟩) := by
  set R := linkLegs f.leg f.links ++ chainYs f.links with hR
  have sub : ∀ l' : List ℕ, (∀ x, l'.count x ≤ (nA :: ℓA :: y₁ :: y₂ :: ym :: hout :: g :: hin :: f.input :: R).count x) →
      l'.Nodup := fun l' h => nodup_of_count_le nd h
  have ndm := sub (ym :: nA :: ℓA :: y₁ :: y₂ :: hin :: hout :: g :: f.input :: chainYs f.links)
    (fun x => by simp only [hR,List.count_cons,List.count_append,List.count_nil]; omega)
  simp only [List.nodup_cons,List.mem_cons,not_or] at ndm
  obtain ⟨⟨mn,mℓ,my₁,my₂,mhin,mhout,mg,minput,mYs⟩,-⟩ := ndm
  have lenW : ∀ l, Valid T.alphabet.dim W l → l.length = W.length := fun l v => valid_length v
  set α := T.leafCoef word c f with hα
  have inner : ∀ l, Valid T.alphabet.dim W l →
      regionValue T.alphabet ws word (linkLegs f.leg f.links)
        (stripNode (T.strip s) ℓA y₁ ym nA :: cornerNode (T.L.corner s) ℓA hin hout :: T.graftNodes f ym y₂ g)
        (Function.update c ym l) =
        wordBlock T.q (T.pass s) W r t (c y₁) l * T.cornerMat s t ⟨a₀,ha₀⟩ ⟨b₀,hb₀⟩ *
          ∑ u : Fin T.q, α u.val * wordBlock T.q (T.pass s) W r u.val l (c y₂) := by
    intro l vl
    set cl := Function.update c ym l with hcl
    have upd : ∀ e, e ≠ ym → cl e = c e := fun e he => Function.update_of_ne he _ _
    have clm : cl ym = l := Function.update_self ..
    have split := regionValue_append T.alphabet ws word [] (linkLegs f.leg f.links)
      [stripNode (T.strip s) ℓA y₁ ym nA,cornerNode (T.L.corner s) ℓA hin hout] (T.graftNodes f ym y₂ g)
      List.nodup_nil ?_ (by simp) cl
    swap
    · intro v hv e he hp
      have nd' := sub (ℓA :: y₁ :: nA :: ym :: hin :: hout :: linkLegs f.leg f.links)
        (fun x => by simp only [hR,List.count_cons,List.count_append,List.count_nil]; omega)
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl | rfl <;>
        simp only [stripNode,cornerNode,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hp <;>
        simp only [List.nodup_cons,List.mem_cons,List.mem_append,not_or] at nd' <;> grind
    have good' : T.LeafGood word cl f := T.agree_leafGood word c cl f good fun e he => upd e fun h => mYs (h ▸ he)
    have graft := T.graftChain_region ws word f ym y₂ g r cl good' (by rw [upd g (Ne.symm mg)]; exact cg)
      (sub _ fun x => by simp only [hR,List.count_cons,List.count_append,List.count_nil]; omega)
      (by rw [hs]; exact wg) (wy₂.trans wym.symm) (by rw [wym,clm]; exact vl)
      (by rw [wym,upd _ (Ne.symm my₂)]; exact vy₂)
    rw [graft_coef] at graft
    have coef : ∀ u : Fin T.q, T.leafCoef word cl f u.val = α u.val := by
      intro u
      have same : ∀ l' ∈ f.links, cl l'.1 = c l'.1 ∧ cl l'.2.1 = c l'.2.1 := fun l' h =>
        ⟨upd _ fun e => mYs (e ▸ List.mem_flatMap.mpr ⟨l',h,by simp⟩),
          upd _ fun e => mYs (e ▸ List.mem_flatMap.mpr ⟨l',h,by simp⟩)⟩
      simp only [hα,leafCoef]
      rw [T.chainCoef_congr f.shore word c cl f.links same,upd _ (Ne.symm minput)]
    refine split.trans ?_
    rw [regionValue_nil_nodes,graft]
    simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,coef,wym,hs,clm,
      upd _ (Ne.symm my₂)]
    rw [T.vertexTensor_strip ws word cl s ℓA y₁ ym nA W t r (cl y₁) (cl ym) wℓ wn wy₁ wym
        (by rw [upd _ (Ne.symm mℓ)]; exact cℓ) (by rw [upd _ (Ne.symm mn)]; exact cn) rfl rfl
        (by rw [upd _ (Ne.symm my₁)]; exact lenW _ vy₁) (by rw [clm]; exact lenW _ vl),
      T.cornerNode_entry s ws word cl ℓA hin hout t a₀ b₀ ha₀ hb₀ (by rw [upd _ (Ne.symm mℓ)]; exact cℓ)
        (by rw [upd _ (Ne.symm mhin)]; exact cin) (by rw [upd _ (Ne.symm mhout)]; exact cout),
      upd _ (Ne.symm my₁),clm]
  show sumOver T.alphabet.dim (word ym) (fun l => regionValue T.alphabet ws word (linkLegs f.leg f.links)
    (stripNode (T.strip s) ℓA y₁ ym nA :: cornerNode (T.L.corner s) ℓA hin hout :: T.graftNodes f ym y₂ g)
      (Function.update c ym l)) = _
  rw [wym,sumOver_congr_gen T.alphabet.dim W inner]
  have oldY₁ := T.valid_old_dim oldW vy₁
  have oldY₂ := T.valid_old_dim oldW vy₂
  have expand : ∀ l, wordBlock T.q (T.pass s) W r t (c y₁) l * T.cornerMat s t ⟨a₀,ha₀⟩ ⟨b₀,hb₀⟩ *
      (∑ u : Fin T.q, α u.val * wordBlock T.q (T.pass s) W r u.val l (c y₂)) =
      ∑ u : Fin T.q, (T.cornerMat s t ⟨a₀,ha₀⟩ ⟨b₀,hb₀⟩ * α u.val) *
        (wordBlock T.q (T.pass s) W r t (c y₁) l * wordBlock T.q (T.pass s) W r u.val l (c y₂)) := by
    intro l
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    ring
  simp only [expand]
  rw [sumOver_finset_sum]
  have each : ∀ u : Fin T.q, sumOver T.alphabet.dim W (fun l =>
      (T.cornerMat s t ⟨a₀,ha₀⟩ ⟨b₀,hb₀⟩ * α u.val) *
        (wordBlock T.q (T.pass s) W r t (c y₁) l * wordBlock T.q (T.pass s) W r u.val l (c y₂))) =
      (T.cornerMat s t ⟨a₀,ha₀⟩ ⟨b₀,hb₀⟩ * α u.val) *
        (if t = u.val then wordBlock T.q (T.pass s) W r t (c y₁) (c y₂) else 0) := by
    intro u
    have mulL : ∀ (k : K) (F : List ℕ → K), sumOver T.alphabet.dim W (fun l => k * F l) =
        k * sumOver T.alphabet.dim W F := fun k F => by
      simpa only [smul_eq_mul] using (smul_sumOver T.alphabet.dim W k F).symm
    rw [mulL,← (T.magic s).wordBlock_rowOrthogonal W oldW r t u.val ht u.isLt (c y₁) (c y₂) oldY₁ oldY₂,
      T.sumOver_old_dim W oldW]
  simp only [each]
  rw [Fintype.sum_eq_single ⟨t,ht⟩ fun u hu => by
    have : t ≠ u.val := fun e => hu (Fin.ext e.symm)
    simp [this]]
  simp only [↓reduceIte]
  ring

/-- **A new leg of a COPY node at the colour of `n_A`** (Lemma 14.9): two regions that agree when
the new leg `g` carries
the colour of `n_A` agree with the COPY node, on `n_A :: others` before and on a list of legs that is a permutation of
`n_A :: g :: others` after, summed over `n_A`, `g` and a third ribbon `ℓ` of the strand. -/
theorem copyExtra_region (s : Bool) (ws : WordProgram) (word : ℕ → Word) (nA g ℓ : ℕ) (others legs' I I' : List ℕ)
    (R R' : List MacroVertex) (wn : word nA = [(T.L.strand s,false)]) (wg : word g = [(T.L.strand s,false)])
    (wℓ : word ℓ = [(T.L.strand s,false)]) (nd : [nA,g,ℓ].Nodup) (perm : legs'.Perm (nA :: g :: others))
    (gOthers : g ∉ others) (gI : g ∉ I) (gR : ∀ v ∈ R, g ∉ v.2.map Prod.fst)
    (copyAway : ∀ e, e ∈ I ∨ e ∈ I' → e ∉ nA :: g :: others) (c : ℕ → List ℕ)
    (h : ∀ c' : ℕ → List ℕ, (∀ e, e ≠ nA → e ≠ g → e ≠ ℓ → c' e = c e) → ∀ r t, r < T.q → t < T.q →
      c' nA = [r] → c' g = [r] → c' ℓ = [t] →
        regionValue T.alphabet ws word I R c' = regionValue T.alphabet ws word I' R' c') :
    regionValue T.alphabet ws word (nA :: ℓ :: I) (copyNode T.L (nA :: others) :: R) c =
      regionValue T.alphabet ws word (nA :: g :: ℓ :: I') (copyNode T.L legs' :: R') c := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nd
  obtain ⟨⟨ng,nℓ⟩,gℓ,-⟩ := nd
  have pull : ∀ (legs J : List ℕ) (Q : List MacroVertex) (c₃ : ℕ → List ℕ), (∀ e ∈ J, e ∉ legs) →
      sumCol T.alphabet.dim word J (fun c' => ((copyNode T.L legs :: Q).map
        (vertexTensor T.alphabet ws word c')).prod) c₃ =
        vertexTensor T.alphabet ws word c₃ (copyNode T.L legs) * regionValue T.alphabet ws word J Q c₃ := by
    intro legs J Q c₃ hJ
    simp only [List.map_cons,List.prod_cons]
    exact sumCol_mul_left T.alphabet.dim word J _ _ (fun c' e l he => vertexTensor_update T.alphabet ws word c' _ e l
      (by simpa [copyNode] using hJ e he)) c₃
  have awayOld : ∀ e ∈ I, e ∉ nA :: others := fun e he hm => copyAway e (Or.inl he) (by
    rcases List.mem_cons.mp hm with h | h
    · exact h ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
  have awayNew : ∀ e ∈ I', e ∉ legs' := fun e he hm => copyAway e (Or.inr he) (perm.subset hm)
  unfold regionValue
  simp only [sumCol_cons_single T.alphabet.dim word nA _ wn,sumCol_cons_single T.alphabet.dim word g _ wg,
    sumCol_cons_single T.alphabet.dim word ℓ _ wℓ]
  refine Finset.sum_congr rfl fun i _ => ?_
  symm
  rw [Fintype.sum_eq_single i ?_]
  · symm
    refine Finset.sum_congr rfl fun k _ => ?_
    set c₂ := Function.update (Function.update c nA [i.val]) ℓ [k.val] with hc₂
    set c₃ := Function.update (Function.update (Function.update c nA [i.val]) g [i.val]) ℓ [k.val] with hc₃
    rw [pull _ I R c₂ awayOld,pull _ I' R' c₃ awayNew]
    have hi : i.val < T.q := T.dim_strand s ▸ i.isLt
    have hk : k.val < T.q := T.dim_strand s ▸ k.isLt
    have e₃₂ : c₃ = Function.update c₂ g [i.val] := by
      rw [hc₃,hc₂,Function.update_comm gℓ]
    have copyEq : vertexTensor T.alphabet ws word c₂ (copyNode T.L (nA :: others)) =
        vertexTensor T.alphabet ws word c₃ (copyNode T.L legs') := by
      rw [vertexTensor_copyNode T.physical,vertexTensor_copyNode T.physical]
      refine if_congr ?_ rfl rfl
      rw [AllEqual.perm_iff (perm.flatMap_right c₃)]
      have cn₂ : c₂ nA = [i.val] := by simp [hc₂,nℓ]
      have cn₃ : c₃ nA = [i.val] := by simp [hc₃,nℓ,ng]
      have cg₃ : c₃ g = [i.val] := by simp [hc₃,gℓ]
      have oth : others.flatMap c₃ = others.flatMap c₂ := by
        rw [e₃₂]
        exact List.flatMap_congr fun o ho => Function.update_of_ne (fun (h : o = g) => gOthers (h ▸ ho)) _ _
      simp only [List.flatMap_cons,cn₂,cn₃,cg₃,oth,List.singleton_append,List.cons_append,List.nil_append]
      constructor
      · intro all a ha b hb
        exact all a (by simp only [List.mem_cons] at ha ⊢; tauto) b (by simp only [List.mem_cons] at hb ⊢; tauto)
      · intro all a ha b hb
        exact all a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)
    rw [copyEq]
    congr 1
    have gAway : regionValue T.alphabet ws word I R c₃ = regionValue T.alphabet ws word I R c₂ := by
      rw [e₃₂]; exact T.regionValue_update_away ws word I R c₂ g [i.val] gI gR
    rw [← gAway]
    exact h c₃ (fun e h₁ h₂ h₃ => by simp [hc₃,h₁,h₂,h₃]) i.val k.val hi hk (by simp [hc₃,nℓ,ng])
      (by simp [hc₃,gℓ]) (by simp [hc₃])
  · intro j hj
    refine Finset.sum_eq_zero fun k _ => ?_
    set c₃ := Function.update (Function.update (Function.update c nA [i.val]) g [j.val]) ℓ [k.val] with hc₃
    rw [pull _ I' R' c₃ awayNew]
    have zero : vertexTensor T.alphabet ws word c₃ (copyNode T.L legs') = 0 := by
      rw [vertexTensor_copyNode T.physical]
      split_ifs with all
      · exfalso
        rw [AllEqual.perm_iff (perm.flatMap_right c₃)] at all
        have cn₃ : c₃ nA = [i.val] := by simp [hc₃,nℓ,ng]
        have cg₃ : c₃ g = [j.val] := by simp [hc₃,gℓ]
        simp only [List.flatMap_cons,cn₃,cg₃,List.singleton_append,List.cons_append,List.nil_append] at all
        exact hj (Fin.ext ((allEqual_cons_cons _ _ _).mp all).1)
      · rfl
    rw [zero,zero_mul]

/-- **The graft of a fringe leaf before the corner of `A`** (Section 14): with the COPY node on
`n_A :: others`, the region of the strip on the stem of `A`, the leaf `f` just before the corner of `A` and the corner
equals the region of the COPY node with the new leg `g` last, the cut strip `(ℓ_A; y₁ → y_m; n_A)`, the corner of `A`
reading the host ribbon the leaf read, and the decoder of `f` grafted at `g` through its chain extended by
`(y_m, y₂, g)`, at every assignment valid on the boundary. -/
theorem graft_region_before (s : Bool) (ws : WordProgram) (word : ℕ → Word) (f : FringeLeaf) (hs : f.shore = s)
    (ℓA nA y₁ y₂ ym hin hmid hout g : ℕ) (W : Word) (others : List ℕ)
    (fin : f.hostIn = hin) (fout : f.hostOut = hmid)
    (nd : (nA :: ℓA :: y₁ :: y₂ :: ym :: hout :: g :: hin :: hmid :: f.input ::
      (linkLegs f.leg f.links ++ chainYs f.links)).Nodup)
    (othersOut : ∀ o ∈ others, o ∉ ym :: g :: hmid :: linkLegs f.leg f.links)
    (wℓ : word ℓA = [(T.L.strand s,false)]) (wn : word nA = [(T.L.strand s,false)])
    (wg : word g = [(T.L.strand s,false)])
    (whin : word hin = [(T.L.host,false)]) (whmid : word hmid = [(T.L.host,false)])
    (whout : word hout = [(T.L.host,false)])
    (wy₁ : word y₁ = W) (wy₂ : word y₂ = W) (wym : word ym = W) (oldW : ∀ a ∈ W, a.1 ∈ T.oldLetters)
    (c : ℕ → List ℕ) (good : T.LeafGood word c f)
    (vhin : Valid T.alphabet.dim (word hin) (c hin)) (vhout : Valid T.alphabet.dim (word hout) (c hout))
    (vy₁ : Valid T.alphabet.dim W (c y₁)) (vy₂ : Valid T.alphabet.dim W (c y₂)) :
    regionValue T.alphabet ws word (nA :: ℓA :: hmid :: linkLegs f.leg f.links)
        (copyNode T.L (nA :: others) :: stripNode (T.strip s) ℓA y₁ y₂ nA ::
          (FringeLeaf.nodes T f ++ [cornerNode (T.L.corner s) ℓA hmid hout])) c =
      regionValue T.alphabet ws word (nA :: g :: ℓA :: ym :: linkLegs f.leg f.links)
        (copyNode T.L (nA :: (others ++ [g])) :: stripNode (T.strip s) ℓA y₁ ym nA ::
          cornerNode (T.L.corner s) ℓA hin hout :: T.graftNodes f ym y₂ g) c := by
  have sub := fun (l' : List ℕ) (h : ∀ x, l'.count x ≤ (nA :: ℓA :: y₁ :: y₂ :: ym :: hout :: g :: hin :: hmid ::
      f.input :: (linkLegs f.leg f.links ++ chainYs f.links)).count x) => nodup_of_count_le nd h
  have nd3 : [nA,g,ℓA].Nodup := sub _ fun x => by simp only [List.count_cons,List.count_append,List.count_nil]; omega
  have gℓA : g ≠ ℓA := by
    have := nd3; simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at this; exact this.2.1
  have gnA : g ≠ nA := by
    have := nd3; simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at this
    exact fun h => this.1.1 h.symm
  have ndx := sub (nA :: g :: ℓA :: y₁ :: y₂ :: hin :: hout :: hmid :: f.input :: (linkLegs f.leg f.links ++
    chainYs f.links)) (fun x => by simp only [List.count_cons,List.count_append,List.count_nil]; omega)
  simp only [List.nodup_cons,List.mem_cons,List.mem_append,not_or] at ndx
  obtain ⟨⟨-,-,ny₁,ny₂,nhin,nhout,nhmid,ninput,nL,nYs⟩,⟨-,gy₁,gy₂,ghin,ghout,ghmid,ginput,gL,gYs⟩,
    ⟨ℓy₁,ℓy₂,ℓhin,ℓhout,ℓhmid,ℓinput,ℓL,ℓYs⟩,-⟩ := ndx
  have ndI := sub (nA :: g :: ym :: hmid :: linkLegs f.leg f.links)
    (fun x => by simp only [List.count_cons,List.count_append,List.count_nil]; omega)
  simp only [List.nodup_cons,List.mem_cons,List.mem_append,not_or] at ndI
  refine T.copyExtra_region s ws word nA g ℓA others _ _ _ _ _ wn wg wℓ nd3
    (List.Perm.cons nA (List.perm_append_singleton g others)) (fun h => othersOut g h (List.mem_cons_of_mem _
      List.mem_cons_self)) ?_ ?_ ?_ c ?_
  · intro h
    rcases List.mem_cons.mp h with h | h
    · exact ghmid h
    · exact gL h
  · intro v hv hp
    rcases List.mem_cons.mp hv with rfl | hv
    · simp only [stripNode,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with h | h | h | h
      · exact gℓA h
      · exact gy₁ h
      · exact gnA h
      · exact gy₂ h
    · rcases List.mem_append.mp hv with hv | hv
      · obtain ⟨p,hp',ep⟩ := List.mem_map.mp hp
        have := leaf_ports T f v hv p hp'
        rw [ep] at this
        simp only [leafRibbons,List.mem_cons,List.mem_append,fin,fout] at this
        rcases this with h | h | h | h | h
        · exact ghin h
        · exact ghmid h
        · exact ginput h
        · exact gL h
        · exact gYs h
      · rw [List.mem_singleton] at hv
        subst hv
        simp only [cornerNode,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hp
        rcases hp with h | h | h
        · exact gℓA h
        · exact ghmid h
        · exact ghout h
  · intro e he hmem
    have hOut : e ∉ others := fun h => by
      have := othersOut e h
      simp only [List.mem_cons,not_or] at this
      rcases he with he | he <;> rcases List.mem_cons.mp he with rfl | he
      · exact this.2.2.1 rfl
      · exact this.2.2.2 he
      · exact this.1 rfl
      · exact this.2.2.2 he
    rcases List.mem_cons.mp hmem with rfl | hmem
    · rcases he with he | he <;> rcases List.mem_cons.mp he with h | h
      · exact nhmid h
      · exact nL h
      · exact ndI.1.2.1 h
      · exact nL h
    rcases List.mem_cons.mp hmem with rfl | hmem
    · rcases he with he | he <;> rcases List.mem_cons.mp he with h | h
      · exact ghmid h
      · exact gL h
      · exact ndI.2.1.1 h
      · exact gL h
    · exact hOut hmem
  · intro c' agree r t hr ht cn cg cℓ
    have ag : ∀ e, e ≠ nA → e ≠ g → e ≠ ℓA → c' e = c e := agree
    obtain ⟨a₀,ca₀,ha₀⟩ := T.host_single word c hin whin vhin
    obtain ⟨b₀,cb₀,hb₀⟩ := T.host_single word c hout whout vhout
    have good' := T.agree_leafGood word c c' f good fun e he =>
      ag e (fun h => nYs (h ▸ he)) (fun h => gYs (h ▸ he)) (fun h => ℓYs (h ▸ he))
    have vy₁' : Valid T.alphabet.dim W (c' y₁) := by rw [ag y₁ (Ne.symm ny₁) (Ne.symm gy₁) (Ne.symm ℓy₁)]; exact vy₁
    have vy₂' : Valid T.alphabet.dim W (c' y₂) := by rw [ag y₂ (Ne.symm ny₂) (Ne.symm gy₂) (Ne.symm ℓy₂)]; exact vy₂
    have cin' : c' hin = [a₀] := by rw [ag hin (Ne.symm nhin) (Ne.symm ghin) (Ne.symm ℓhin)]; exact ca₀
    have cout' : c' hout = [b₀] := by rw [ag hout (Ne.symm nhout) (Ne.symm ghout) (Ne.symm ℓhout)]; exact cb₀
    rw [T.graftOld_before s ws word f hs ℓA nA y₁ y₂ hin hmid hout W fin fout
        (sub _ fun x => by simp only [List.count_cons,List.count_append,List.count_nil]; omega)
        wℓ wn whmid wy₁ wy₂ c' good' r t a₀ b₀ ht ha₀ hb₀ cn cℓ cin' cout' vy₁' vy₂',
      T.graftNew_before s ws word f hs ℓA nA y₁ y₂ ym hin hout g W
        (sub _ fun x => by simp only [List.count_cons,List.count_append,List.count_nil]; omega)
        wℓ wn wg wy₁ wy₂ wym oldW c' good' r t a₀ b₀ ht ha₀ hb₀ cn cg cℓ cin' cout' vy₁' vy₂']

/-- The region before the graft, the leaf after the corner of `A`: its value at fixed colours. -/
theorem graftOld_after (s : Bool) (ws : WordProgram) (word : ℕ → Word) (f : FringeLeaf) (hs : f.shore = s)
    (ℓA nA y₁ y₂ hin hmid hout : ℕ) (W : Word) (fin : f.hostIn = hmid) (fout : f.hostOut = hout)
    (nd : (nA :: ℓA :: y₁ :: y₂ :: hout :: hin :: hmid :: f.input ::
      (linkLegs f.leg f.links ++ chainYs f.links)).Nodup)
    (wℓ : word ℓA = [(T.L.strand s,false)]) (wn : word nA = [(T.L.strand s,false)])
    (whmid : word hmid = [(T.L.host,false)]) (whout : word hout = [(T.L.host,false)])
    (wy₁ : word y₁ = W) (wy₂ : word y₂ = W)
    (c : ℕ → List ℕ) (good : T.LeafGood word c f) (r t a₀ b₀ : ℕ) (ht : t < T.q) (ha₀ : a₀ < T.q) (hb₀ : b₀ < T.q)
    (cn : c nA = [r]) (cℓ : c ℓA = [t]) (cin : c hin = [a₀]) (cout : c hout = [b₀])
    (vy₁ : Valid T.alphabet.dim W (c y₁)) (vy₂ : Valid T.alphabet.dim W (c y₂)) :
    regionValue T.alphabet ws word (hmid :: linkLegs f.leg f.links)
        (stripNode (T.strip s) ℓA y₁ y₂ nA :: cornerNode (T.L.corner s) ℓA hin hmid :: FringeLeaf.nodes T f) c =
      wordBlock T.q (T.pass s) W r t (c y₁) (c y₂) * (T.leafCoef word c f t * T.cornerMat s t ⟨a₀,ha₀⟩ ⟨b₀,hb₀⟩) := by
  set R := linkLegs f.leg f.links ++ chainYs f.links with hR
  have sub : ∀ l' : List ℕ, (∀ x, l'.count x ≤ (nA :: ℓA :: y₁ :: y₂ :: hout :: hin :: hmid :: f.input :: R).count x) →
      l'.Nodup := fun l' h => nodup_of_count_le nd h
  have ribF : leafRibbons f = hout :: f.input :: R := by simp [leafRibbons,hR,chainYs,fout]
  have oldSplit : regionValue T.alphabet ws word (hmid :: linkLegs f.leg f.links)
      (stripNode (T.strip s) ℓA y₁ y₂ nA :: cornerNode (T.L.corner s) ℓA hin hmid :: FringeLeaf.nodes T f) c =
      regionValue T.alphabet ws word [] [stripNode (T.strip s) ℓA y₁ y₂ nA] c *
        regionValue T.alphabet ws word (hmid :: pathInternal [f])
          (cornerNode (T.L.corner s) ℓA hin hmid :: [f].flatMap (FringeLeaf.nodes T)) c := by
    have := regionValue_append T.alphabet ws word [] (hmid :: linkLegs f.leg f.links)
      [stripNode (T.strip s) ℓA y₁ y₂ nA]
      (cornerNode (T.L.corner s) ℓA hin hmid :: FringeLeaf.nodes T f) List.nodup_nil ?_ (by simp) c
    · simpa [pathInternal] using this
    · intro v hv e he hp
      have nd' := sub (nA :: ℓA :: y₁ :: y₂ :: hmid :: linkLegs f.leg f.links)
        (fun x => by simp only [hR,List.count_cons,List.count_append,List.count_nil]; omega)
      rw [List.mem_singleton] at hv
      subst hv
      simp only [stripNode,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hp
      simp only [List.nodup_cons,List.mem_cons,not_or] at nd'
      grind
  have ndOld : (hmid :: [f].flatMap leafRibbons).Nodup := by
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,ribF]
    exact sub _ fun x => by simp only [hR,List.count_cons,List.count_append,List.count_nil]; omega
  have ndℓ : (ℓA :: hin :: hmid :: hout :: f.input :: R).Nodup :=
    sub _ fun x => by simp only [hR,List.count_cons,List.count_append,List.count_nil]; omega
  have oldCorner := T.shoreCornerPath_region s ws word [f] ℓA hin hout hmid c t a₀ b₀ ha₀ hb₀ cℓ cin cout
    ⟨fin,fout.symm⟩ ndOld (fun f' hf' => by rw [List.mem_singleton.mp hf']; exact good)
    (fun f' hf' => by rw [List.mem_singleton.mp hf',fout]; exact whout) whmid
    (by rw [List.flatMap_cons,List.flatMap_nil,List.append_nil,ribF]
        simp only [List.nodup_cons,List.mem_cons,not_or] at ndℓ
        simp only [List.mem_cons,not_or]; exact ⟨ndℓ.1.2.1,ndℓ.1.2.2.1,ndℓ.1.2.2.2.1,ndℓ.1.2.2.2.2⟩)
    (by rw [List.flatMap_cons,List.flatMap_nil,List.append_nil,ribF]
        simp only [List.nodup_cons,List.mem_cons,not_or] at ndℓ
        simp only [List.mem_cons,not_or]; exact ⟨ndℓ.2.1.1,ndℓ.2.1.2.1,ndℓ.2.1.2.2.1,ndℓ.2.1.2.2.2⟩)
    (by
      simp only [List.nodup_cons,List.mem_cons,not_or] at ndℓ
      exact fun h => ndℓ.2.2.1.1 h.symm)
  have readsF : T.ChainReads word c f.links := T.chainReads_of_chain word c _ f.leg f.links good.chain good.valid
  rw [oldSplit,oldCorner,regionValue_nil_nodes]
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
    T.vertexTensor_strip ws word c s ℓA y₁ y₂ nA W t r (c y₁) (c y₂) wℓ wn wy₁ wy₂ cℓ cn rfl rfl
      (valid_length vy₁) (valid_length vy₂)]
  rw [T.leafMat_sum word c f readsF,hs,
    show t = (⟨t,ht⟩ : Fin T.q).val from rfl,T.cornerMat_mul_sum s _ ⟨t,ht⟩]
  simp only [Matrix.smul_apply,smul_eq_mul]

/-- The region after the graft after the corner of `A`: the cut strip `(ℓ_A; y_m → y₂; n_A)`, the corner of `A` and the
grafted leaf, its chain extended by `(y₁, y_m, g)`, at fixed colours, `g` of the colour of `n_A`. -/
theorem graftNew_after (s : Bool) (ws : WordProgram) (word : ℕ → Word) (f : FringeLeaf) (hs : f.shore = s)
    (ℓA nA y₁ y₂ ym hin hout g : ℕ) (W : Word)
    (nd : (nA :: ℓA :: y₁ :: y₂ :: ym :: hout :: g :: hin :: f.input ::
      (linkLegs f.leg f.links ++ chainYs f.links)).Nodup)
    (wℓ : word ℓA = [(T.L.strand s,false)]) (wn : word nA = [(T.L.strand s,false)])
    (wg : word g = [(T.L.strand s,false)]) (wy₁ : word y₁ = W) (wy₂ : word y₂ = W) (wym : word ym = W)
    (oldW : ∀ a ∈ W, a.1 ∈ T.oldLetters)
    (c : ℕ → List ℕ) (good : T.LeafGood word c f) (r t a₀ b₀ : ℕ) (ht : t < T.q) (ha₀ : a₀ < T.q) (hb₀ : b₀ < T.q)
    (cn : c nA = [r]) (cg : c g = [r]) (cℓ : c ℓA = [t]) (cin : c hin = [a₀]) (cout : c hout = [b₀])
    (vy₁ : Valid T.alphabet.dim W (c y₁)) (vy₂ : Valid T.alphabet.dim W (c y₂)) :
    regionValue T.alphabet ws word (ym :: linkLegs f.leg f.links)
        (stripNode (T.strip s) ℓA ym y₂ nA :: cornerNode (T.L.corner s) ℓA hin hout :: T.graftNodes f y₁ ym g) c =
      wordBlock T.q (T.pass s) W r t (c y₁) (c y₂) * (T.leafCoef word c f t * T.cornerMat s t ⟨a₀,ha₀⟩ ⟨b₀,hb₀⟩) := by
  set R := linkLegs f.leg f.links ++ chainYs f.links with hR
  have sub : ∀ l' : List ℕ, (∀ x, l'.count x ≤ (nA :: ℓA :: y₁ :: y₂ :: ym :: hout :: g :: hin :: f.input :: R).count x) →
      l'.Nodup := fun l' h => nodup_of_count_le nd h
  have ndm := sub (ym :: nA :: ℓA :: y₁ :: y₂ :: hin :: hout :: g :: f.input :: chainYs f.links)
    (fun x => by simp only [hR,List.count_cons,List.count_append,List.count_nil]; omega)
  simp only [List.nodup_cons,List.mem_cons,not_or] at ndm
  obtain ⟨⟨mn,mℓ,my₁,my₂,mhin,mhout,mg,minput,mYs⟩,-⟩ := ndm
  have lenW : ∀ l, Valid T.alphabet.dim W l → l.length = W.length := fun l v => valid_length v
  set α := T.leafCoef word c f with hα
  have inner : ∀ l, Valid T.alphabet.dim W l →
      regionValue T.alphabet ws word (linkLegs f.leg f.links)
        (stripNode (T.strip s) ℓA ym y₂ nA :: cornerNode (T.L.corner s) ℓA hin hout :: T.graftNodes f y₁ ym g)
        (Function.update c ym l) =
        wordBlock T.q (T.pass s) W r t l (c y₂) * T.cornerMat s t ⟨a₀,ha₀⟩ ⟨b₀,hb₀⟩ *
          ∑ u : Fin T.q, α u.val * wordBlock T.q (T.pass s) W r u.val (c y₁) l := by
    intro l vl
    set cl := Function.update c ym l with hcl
    have upd : ∀ e, e ≠ ym → cl e = c e := fun e he => Function.update_of_ne he _ _
    have clm : cl ym = l := Function.update_self ..
    have split := regionValue_append T.alphabet ws word [] (linkLegs f.leg f.links)
      [stripNode (T.strip s) ℓA ym y₂ nA,cornerNode (T.L.corner s) ℓA hin hout] (T.graftNodes f y₁ ym g)
      List.nodup_nil ?_ (by simp) cl
    swap
    · intro v hv e he hp
      have nd' := sub (ℓA :: y₂ :: nA :: ym :: hin :: hout :: linkLegs f.leg f.links)
        (fun x => by simp only [hR,List.count_cons,List.count_append,List.count_nil]; omega)
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl | rfl <;>
        simp only [stripNode,cornerNode,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hp <;>
        simp only [List.nodup_cons,List.mem_cons,List.mem_append,not_or] at nd' <;> grind
    have good' : T.LeafGood word cl f := T.agree_leafGood word c cl f good fun e he => upd e fun h => mYs (h ▸ he)
    have graft := T.graftChain_region ws word f y₁ ym g r cl good' (by rw [upd g (Ne.symm mg)]; exact cg)
      (sub _ fun x => by simp only [hR,List.count_cons,List.count_append,List.count_nil]; omega)
      (by rw [hs]; exact wg) (wym.trans wy₁.symm) (by rw [wy₁,upd _ (Ne.symm my₁)]; exact vy₁)
      (by rw [wy₁,clm]; exact vl)
    rw [graft_coef] at graft
    have coef : ∀ u : Fin T.q, T.leafCoef word cl f u.val = α u.val := by
      intro u
      have same : ∀ l' ∈ f.links, cl l'.1 = c l'.1 ∧ cl l'.2.1 = c l'.2.1 := fun l' h =>
        ⟨upd _ fun e => mYs (e ▸ List.mem_flatMap.mpr ⟨l',h,by simp⟩),
          upd _ fun e => mYs (e ▸ List.mem_flatMap.mpr ⟨l',h,by simp⟩)⟩
      simp only [hα,leafCoef]
      rw [T.chainCoef_congr f.shore word c cl f.links same,upd _ (Ne.symm minput)]
    refine split.trans ?_
    rw [regionValue_nil_nodes,graft]
    simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,coef,wy₁,hs,clm,
      upd _ (Ne.symm my₁)]
    rw [T.vertexTensor_strip ws word cl s ℓA ym y₂ nA W t r (cl ym) (cl y₂) wℓ wn wym wy₂
        (by rw [upd _ (Ne.symm mℓ)]; exact cℓ) (by rw [upd _ (Ne.symm mn)]; exact cn) rfl rfl
        (by rw [clm]; exact lenW _ vl) (by rw [upd _ (Ne.symm my₂)]; exact lenW _ vy₂),
      T.cornerNode_entry s ws word cl ℓA hin hout t a₀ b₀ ha₀ hb₀ (by rw [upd _ (Ne.symm mℓ)]; exact cℓ)
        (by rw [upd _ (Ne.symm mhin)]; exact cin) (by rw [upd _ (Ne.symm mhout)]; exact cout),
      upd _ (Ne.symm my₂),clm]
  show sumOver T.alphabet.dim (word ym) (fun l => regionValue T.alphabet ws word (linkLegs f.leg f.links)
    (stripNode (T.strip s) ℓA ym y₂ nA :: cornerNode (T.L.corner s) ℓA hin hout :: T.graftNodes f y₁ ym g)
      (Function.update c ym l)) = _
  rw [wym,sumOver_congr_gen T.alphabet.dim W inner]
  have oldY₁ := T.valid_old_dim oldW vy₁
  have oldY₂ := T.valid_old_dim oldW vy₂
  have expand : ∀ l, wordBlock T.q (T.pass s) W r t l (c y₂) * T.cornerMat s t ⟨a₀,ha₀⟩ ⟨b₀,hb₀⟩ *
      (∑ u : Fin T.q, α u.val * wordBlock T.q (T.pass s) W r u.val (c y₁) l) =
      ∑ u : Fin T.q, (T.cornerMat s t ⟨a₀,ha₀⟩ ⟨b₀,hb₀⟩ * α u.val) *
        (wordBlock T.q (T.pass s) W r u.val (c y₁) l * wordBlock T.q (T.pass s) W r t l (c y₂)) := by
    intro l
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    ring
  simp only [expand]
  rw [sumOver_finset_sum]
  have each : ∀ u : Fin T.q, sumOver T.alphabet.dim W (fun l =>
      (T.cornerMat s t ⟨a₀,ha₀⟩ ⟨b₀,hb₀⟩ * α u.val) *
        (wordBlock T.q (T.pass s) W r u.val (c y₁) l * wordBlock T.q (T.pass s) W r t l (c y₂))) =
      (T.cornerMat s t ⟨a₀,ha₀⟩ ⟨b₀,hb₀⟩ * α u.val) *
        (if u.val = t then wordBlock T.q (T.pass s) W r u.val (c y₁) (c y₂) else 0) := by
    intro u
    have mulL : ∀ (k : K) (F : List ℕ → K), sumOver T.alphabet.dim W (fun l => k * F l) =
        k * sumOver T.alphabet.dim W F := fun k F => by
      simpa only [smul_eq_mul] using (smul_sumOver T.alphabet.dim W k F).symm
    rw [mulL,← (T.magic s).wordBlock_rowOrthogonal W oldW r u.val t u.isLt ht (c y₁) (c y₂) oldY₁ oldY₂,
      T.sumOver_old_dim W oldW]
  simp only [each]
  rw [Fintype.sum_eq_single ⟨t,ht⟩ fun u hu => by
    have : u.val ≠ t := fun e => hu (Fin.ext e)
    simp [this]]
  simp only [↓reduceIte]
  ring

/-- **The graft of a fringe leaf after the corner of `A`** (Section 14): with the COPY node on
`n_A :: others`, the region of the strip on the stem of `A`, the corner of `A` and the leaf `f` just after it equals the
region of the COPY node with the new leg `g` just after `n_A`, the cut strip `(ℓ_A; y_m → y₂; n_A)`, the corner of `A`
writing the host ribbon the leaf wrote, and the decoder of `f` grafted at `g` through its chain extended by
`(y₁, y_m, g)`, at every assignment valid on the boundary. -/
theorem graft_region_after (s : Bool) (ws : WordProgram) (word : ℕ → Word) (f : FringeLeaf) (hs : f.shore = s)
    (ℓA nA y₁ y₂ ym hin hmid hout g : ℕ) (W : Word) (others : List ℕ)
    (fin : f.hostIn = hmid) (fout : f.hostOut = hout)
    (nd : (nA :: ℓA :: y₁ :: y₂ :: ym :: hout :: g :: hin :: hmid :: f.input ::
      (linkLegs f.leg f.links ++ chainYs f.links)).Nodup)
    (othersOut : ∀ o ∈ others, o ∉ ym :: g :: hmid :: linkLegs f.leg f.links)
    (wℓ : word ℓA = [(T.L.strand s,false)]) (wn : word nA = [(T.L.strand s,false)])
    (wg : word g = [(T.L.strand s,false)])
    (whin : word hin = [(T.L.host,false)]) (whmid : word hmid = [(T.L.host,false)])
    (whout : word hout = [(T.L.host,false)])
    (wy₁ : word y₁ = W) (wy₂ : word y₂ = W) (wym : word ym = W) (oldW : ∀ a ∈ W, a.1 ∈ T.oldLetters)
    (c : ℕ → List ℕ) (good : T.LeafGood word c f)
    (vhin : Valid T.alphabet.dim (word hin) (c hin)) (vhout : Valid T.alphabet.dim (word hout) (c hout))
    (vy₁ : Valid T.alphabet.dim W (c y₁)) (vy₂ : Valid T.alphabet.dim W (c y₂)) :
    regionValue T.alphabet ws word (nA :: ℓA :: hmid :: linkLegs f.leg f.links)
        (copyNode T.L (nA :: others) :: stripNode (T.strip s) ℓA y₁ y₂ nA ::
          cornerNode (T.L.corner s) ℓA hin hmid :: FringeLeaf.nodes T f) c =
      regionValue T.alphabet ws word (nA :: g :: ℓA :: ym :: linkLegs f.leg f.links)
        (copyNode T.L (nA :: g :: others) :: stripNode (T.strip s) ℓA ym y₂ nA ::
          cornerNode (T.L.corner s) ℓA hin hout :: T.graftNodes f y₁ ym g) c := by
  have sub := fun (l' : List ℕ) (h : ∀ x, l'.count x ≤ (nA :: ℓA :: y₁ :: y₂ :: ym :: hout :: g :: hin :: hmid ::
      f.input :: (linkLegs f.leg f.links ++ chainYs f.links)).count x) => nodup_of_count_le nd h
  have nd3 : [nA,g,ℓA].Nodup := sub _ fun x => by simp only [List.count_cons,List.count_append,List.count_nil]; omega
  have gℓA : g ≠ ℓA := by
    have := nd3; simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at this; exact this.2.1
  have gnA : g ≠ nA := by
    have := nd3; simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at this
    exact fun h => this.1.1 h.symm
  have ndx := sub (nA :: g :: ℓA :: y₁ :: y₂ :: hin :: hout :: hmid :: f.input :: (linkLegs f.leg f.links ++
    chainYs f.links)) (fun x => by simp only [List.count_cons,List.count_append,List.count_nil]; omega)
  simp only [List.nodup_cons,List.mem_cons,List.mem_append,not_or] at ndx
  obtain ⟨⟨-,-,ny₁,ny₂,nhin,nhout,nhmid,ninput,nL,nYs⟩,⟨-,gy₁,gy₂,ghin,ghout,ghmid,ginput,gL,gYs⟩,
    ⟨ℓy₁,ℓy₂,ℓhin,ℓhout,ℓhmid,ℓinput,ℓL,ℓYs⟩,-⟩ := ndx
  have ndI := sub (nA :: g :: ym :: hmid :: linkLegs f.leg f.links)
    (fun x => by simp only [List.count_cons,List.count_append,List.count_nil]; omega)
  simp only [List.nodup_cons,List.mem_cons,List.mem_append,not_or] at ndI
  refine T.copyExtra_region s ws word nA g ℓA others _ _ _ _ _ wn wg wℓ nd3 (List.Perm.refl _)
    (fun h => othersOut g h (List.mem_cons_of_mem _ List.mem_cons_self)) ?_ ?_ ?_ c ?_
  · intro h
    rcases List.mem_cons.mp h with h | h
    · exact ghmid h
    · exact gL h
  · intro v hv hp
    rcases List.mem_cons.mp hv with rfl | hv
    · simp only [stripNode,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with h | h | h | h
      · exact gℓA h
      · exact gy₁ h
      · exact gnA h
      · exact gy₂ h
    rcases List.mem_cons.mp hv with rfl | hv
    · simp only [cornerNode,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with h | h | h
      · exact gℓA h
      · exact ghin h
      · exact ghmid h
    · obtain ⟨p,hp',ep⟩ := List.mem_map.mp hp
      have := leaf_ports T f v hv p hp'
      rw [ep] at this
      simp only [leafRibbons,List.mem_cons,List.mem_append,fin,fout] at this
      rcases this with h | h | h | h | h
      · exact ghmid h
      · exact ghout h
      · exact ginput h
      · exact gL h
      · exact gYs h
  · intro e he hmem
    have hOut : e ∉ others := fun h => by
      have := othersOut e h
      simp only [List.mem_cons,not_or] at this
      rcases he with he | he <;> rcases List.mem_cons.mp he with rfl | he
      · exact this.2.2.1 rfl
      · exact this.2.2.2 he
      · exact this.1 rfl
      · exact this.2.2.2 he
    rcases List.mem_cons.mp hmem with rfl | hmem
    · rcases he with he | he <;> rcases List.mem_cons.mp he with h | h
      · exact nhmid h
      · exact nL h
      · exact ndI.1.2.1 h
      · exact nL h
    rcases List.mem_cons.mp hmem with rfl | hmem
    · rcases he with he | he <;> rcases List.mem_cons.mp he with h | h
      · exact ghmid h
      · exact gL h
      · exact ndI.2.1.1 h
      · exact gL h
    · exact hOut hmem
  · intro c' agree r t hr ht cn cg cℓ
    have ag : ∀ e, e ≠ nA → e ≠ g → e ≠ ℓA → c' e = c e := agree
    obtain ⟨a₀,ca₀,ha₀⟩ := T.host_single word c hin whin vhin
    obtain ⟨b₀,cb₀,hb₀⟩ := T.host_single word c hout whout vhout
    have good' := T.agree_leafGood word c c' f good fun e he =>
      ag e (fun h => nYs (h ▸ he)) (fun h => gYs (h ▸ he)) (fun h => ℓYs (h ▸ he))
    have vy₁' : Valid T.alphabet.dim W (c' y₁) := by rw [ag y₁ (Ne.symm ny₁) (Ne.symm gy₁) (Ne.symm ℓy₁)]; exact vy₁
    have vy₂' : Valid T.alphabet.dim W (c' y₂) := by rw [ag y₂ (Ne.symm ny₂) (Ne.symm gy₂) (Ne.symm ℓy₂)]; exact vy₂
    have cin' : c' hin = [a₀] := by rw [ag hin (Ne.symm nhin) (Ne.symm ghin) (Ne.symm ℓhin)]; exact ca₀
    have cout' : c' hout = [b₀] := by rw [ag hout (Ne.symm nhout) (Ne.symm ghout) (Ne.symm ℓhout)]; exact cb₀
    rw [T.graftOld_after s ws word f hs ℓA nA y₁ y₂ hin hmid hout W fin fout
        (sub _ fun x => by simp only [List.count_cons,List.count_append,List.count_nil]; omega)
        wℓ wn whmid whout wy₁ wy₂ c' good' r t a₀ b₀ ht ha₀ hb₀ cn cℓ cin' cout' vy₁' vy₂',
      T.graftNew_after s ws word f hs ℓA nA y₁ y₂ ym hin hout g W
        (sub _ fun x => by simp only [List.count_cons,List.count_append,List.count_nil]; omega)
        wℓ wn wg wy₁ wy₂ wym oldW c' good' r t a₀ b₀ ht ha₀ hb₀ cn cg cℓ cin' cout' vy₁' vy₂']

/-! ## The grafts on the drawing -/

/-- The ports of a grafted leaf: its decoder input, its legs twice but the new leg `g` once, the `Y` ribbons of its chain
and the two `Y` ribbons of the copied strip. -/
theorem graftNodes_portList (f : FringeLeaf) (y y' g : ℕ) :
    (portList (T.graftNodes f y y' g)).Perm
      (f.input :: (linkLegs f.leg f.links ++ (linkLegs f.leg f.links ++ (g :: (chainYs f.links ++ [y,y']))))) := by
  have chain := List.perm_iff_count.mp (linkNodes_portList (T.strip f.shore) f.leg (f.links ++ [(y,y',g,true)]))
  have ne : linkLegs f.leg f.links ≠ [] := by rw [linkLegs_eq_cons_tail]; exact List.cons_ne_nil _ _
  rw [List.perm_iff_count]
  intro x
  have c := chain x
  rw [linkLegs_append_single,List.dropLast_concat,List.tail_append_of_ne_nil ne] at c
  have s₂ := congrArg (fun l => List.count x l) (linkLegs_eq_cons_tail f.leg f.links)
  simp only [List.count_append,List.count_cons,List.count_nil] at s₂
  simp only [graftNodes,portList,List.flatMap_cons,List.flatMap_append,List.flatMap_nil,List.append_nil,
    decoderNode,List.map_cons,List.map_nil,List.count_append,List.count_cons,List.count_nil,chainYs] at c ⊢
  omega

/-- The region of a graft before the corner of `A`: the COPY node, the strip on the stem of `A`, the leaf and the
corner of `A`. -/
def graftBeforeOld (s : Bool) (f : FringeLeaf) (ℓA nA y₁ y₂ hmid hout : ℕ) (others : List ℕ) : List MacroVertex :=
  copyNode T.L (nA :: others) :: stripNode (T.strip s) ℓA y₁ y₂ nA ::
    (FringeLeaf.nodes T f ++ [cornerNode (T.L.corner s) ℓA hmid hout])

/-- The nodes written by a graft before the corner of `A`. -/
def graftBeforeNew (s : Bool) (f : FringeLeaf) (ℓA nA y₁ y₂ ym hin hout g : ℕ) (others : List ℕ) :
    List MacroVertex :=
  copyNode T.L (nA :: (others ++ [g])) :: stripNode (T.strip s) ℓA y₁ ym nA ::
    cornerNode (T.L.corner s) ℓA hin hout :: T.graftNodes f ym y₂ g

/-- The region of a graft after the corner of `A`: the COPY node, the strip on the stem of `A`, the corner of `A` and
the leaf. -/
def graftAfterOld (s : Bool) (f : FringeLeaf) (ℓA nA y₁ y₂ hin hmid : ℕ) (others : List ℕ) : List MacroVertex :=
  copyNode T.L (nA :: others) :: stripNode (T.strip s) ℓA y₁ y₂ nA ::
    cornerNode (T.L.corner s) ℓA hin hmid :: FringeLeaf.nodes T f

/-- The nodes written by a graft after the corner of `A`. -/
def graftAfterNew (s : Bool) (f : FringeLeaf) (ℓA nA y₁ y₂ ym hin hout g : ℕ) (others : List ℕ) :
    List MacroVertex :=
  copyNode T.L (nA :: g :: others) :: stripNode (T.strip s) ℓA ym y₂ nA ::
    cornerNode (T.L.corner s) ℓA hin hout :: T.graftNodes f y₁ ym g

end ReplayTable

/-- The ribbons written by a graft, with their word addresses: the COPY leg and the corner leg of `A`, the cut piece
`y_m` of the wire (the address of `y`), the legs of the leaf and the new leg `g` (the address of the leg of the leaf). -/
def graftFresh (m : Macro) (f : FringeLeaf) (nA ℓA ym y g : ℕ) : List (ℕ × ℕ) :=
  [(nA,m.address nA),(ℓA,m.address ℓA),(ym,m.address y)] ++ ((linkLegs f.leg f.links).map fun e => (e,m.address e)) ++
    [(g,m.address f.leg)]

/-- The fresh ribbons of a graft are named `nA`, `ℓA` and `ym`, followed by the legs of the links
    of the leaf and then `g`. -/
theorem graftFresh_names (m : Macro) (f : FringeLeaf) (nA ℓA ym y g : ℕ) :
    (graftFresh m f nA ℓA ym y g).map Prod.fst = nA :: ℓA :: ym :: (linkLegs f.leg f.links ++ [g]) := by
  simp [graftFresh,Function.comp_def]

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The graft of a leaf before the corner of `A`, on the drawing** (Lemma 14.9): the COPY leg `n_A`, the corner leg
`ℓ_A`, the host ribbon `hmid` and the legs of the leaf are internal; `y_m` and `g` are created. -/
def graftBefore (m : Macro) (s : Bool) (f : FringeLeaf) (ℓA nA y₁ y₂ ym hin hmid hout g : ℕ) (others : List ℕ) :
    Macro :=
  m.replaceRegion (T.graftBeforeOld s f ℓA nA y₁ y₂ hmid hout others) (T.graftBeforeNew s f ℓA nA y₁ y₂ ym hin hout g others)
    (nA :: ℓA :: hmid :: linkLegs f.leg f.links) (graftFresh m f nA ℓA ym y₂ g)

/-- **The graft of a leaf before the corner of `A`, on the drawing: value and well-formedness** (Lemma 14.9,
`graft_region_before`). -/
theorem macroDenote_graftBefore (m : Macro) (wf : m.WellFormed) (s : Bool) (f : FringeLeaf) (hs : f.shore = s)
    (ℓA nA y₁ y₂ ym hin hmid hout g : ℕ) (W : Word) (others : List ℕ)
    (sub : (T.graftBeforeOld s f ℓA nA y₁ y₂ hmid hout others).Subperm m.2.2)
    (fin : f.hostIn = hin) (fout : f.hostOut = hmid)
    (nd : (nA :: ℓA :: y₁ :: y₂ :: ym :: hout :: g :: hin :: hmid :: f.input ::
      (linkLegs f.leg f.links ++ chainYs f.links)).Nodup)
    (othersOut : ∀ o ∈ others, o ∉ nA :: ℓA :: y₁ :: y₂ :: ym :: hout :: g :: hin :: hmid :: f.input ::
      (linkLegs f.leg f.links ++ chainYs f.links))
    (ymNew : ym ∉ m.2.1.map Prod.fst) (gNew : g ∉ m.2.1.map Prod.fst)
    (wℓ : macroWord m ℓA = [(T.L.strand s,false)]) (wn : macroWord m nA = [(T.L.strand s,false)])
    (whin : macroWord m hin = [(T.L.host,false)]) (whmid : macroWord m hmid = [(T.L.host,false)])
    (whout : macroWord m hout = [(T.L.host,false)])
    (wy₁ : macroWord m y₁ = W) (wy₂ : macroWord m y₂ = W) (oldW : ∀ a ∈ W, a.1 ∈ T.oldLetters)
    (member : f.decoder ∈ T.decoders f.shore) (flags : ∀ l ∈ f.links, l.2.2.2 = true)
    (chain : ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand f.shore) f.leg f.links)
    (oldInput : ∀ a ∈ macroWord m f.input, a.1 ∈ T.oldLetters) :
    macroDenote T.alphabet m =
        macroDenote T.alphabet (T.graftBefore m s f ℓA nA y₁ y₂ ym hin hmid hout g others) ∧
      (T.graftBefore m s f ℓA nA y₁ y₂ ym hin hmid hout g others).WellFormed := by
  set R := T.graftBeforeOld s f ℓA nA y₁ y₂ hmid hout others with hR
  set R' := T.graftBeforeNew s f ℓA nA y₁ y₂ ym hin hout g others with hR'
  set I := nA :: ℓA :: hmid :: linkLegs f.leg f.links with hI
  set fr := graftFresh m f nA ℓA ym y₂ g with hfr
  set legs := linkLegs f.leg f.links with hlegs
  have names : fr.map Prod.fst = nA :: ℓA :: ym :: (legs ++ [g]) := by rw [hfr,graftFresh_names]
  set Bd := others ++ (y₁ :: y₂ :: hin :: hout :: leafOld f) with hBd
  have sub' := fun (l' : List ℕ) (h : ∀ x, l'.count x ≤ (nA :: ℓA :: y₁ :: y₂ :: ym :: hout :: g :: hin :: hmid ::
      f.input :: (legs ++ chainYs f.links)).count x) => nodup_of_count_le nd h
  have leafOldEq : leafOld f = f.input :: chainYs f.links := rfl
  have portsR : (portList R).Perm (I ++ (I ++ Bd)) := by
    have lp := List.perm_iff_count.mp (leafNodes_portList T f)
    rw [List.perm_iff_count]; intro x
    have c := lp x
    rw [hR,graftBeforeOld,portList_cons,portList_cons,portList_append]
    simp only [ports_copyNode,stripNode,cornerNode,List.map_cons,List.map_nil,portList,List.flatMap_cons,
      List.flatMap_nil,List.append_nil,List.count_append,List.count_cons,List.count_nil,fin,fout,hI,hBd,
      leafOldEq,hlegs] at c ⊢
    omega
  have portsR' : (portList R').Perm (fr.map Prod.fst ++ (fr.map Prod.fst ++ Bd)) := by
    rw [List.perm_iff_count]; intro x
    have c := List.perm_iff_count.mp (T.graftNodes_portList f ym y₂ g) x
    rw [names,hR',graftBeforeNew,portList_cons,portList_cons,portList_cons]
    simp only [List.count_append]
    rw [c]
    simp only [ports_copyNode,stripNode,cornerNode,List.map_cons,List.map_nil,List.count_append,List.count_cons,
      List.count_nil,hBd,leafOldEq,hlegs,List.mem_cons]
    omega
  have ndI : I.Nodup := sub' _ fun x => by
    simp only [hI,List.count_cons,List.count_append,List.count_nil]; omega
  have ndF : (fr.map Prod.fst).Nodup := by
    rw [names]; exact sub' _ fun x => by simp only [List.count_cons,List.count_append,List.count_nil]; omega
  have IBd : ∀ x ∈ I, x ∉ Bd := by
    intro x hx hb
    rcases List.mem_append.mp hb with hb | hb
    · exact othersOut x hb (by
        simp only [hI,List.mem_cons] at hx
        simp only [List.mem_cons,List.mem_append]
        rcases hx with h | h | h | h <;> simp [h])
    · have nd₂ := sub' (y₁ :: y₂ :: hin :: hout :: f.input :: chainYs f.links ++ I)
        (fun z => by simp only [hI,List.count_cons,List.count_append,List.count_nil]; omega)
      exact List.disjoint_of_nodup_append nd₂ hb hx
  have FBd : ∀ x ∈ fr.map Prod.fst, x ∉ Bd := by
    rw [names]
    intro x hx hb
    rcases List.mem_append.mp hb with hb | hb
    · exact othersOut x hb (by
        simp only [List.mem_cons,List.mem_append,List.mem_singleton] at hx ⊢
        tauto)
    · have nd₂ := sub' (y₁ :: y₂ :: hin :: hout :: f.input :: chainYs f.links ++
          (nA :: ℓA :: ym :: (legs ++ [g])))
        (fun z => by simp only [List.count_cons,List.count_append,List.count_nil]; omega)
      exact List.disjoint_of_nodup_append nd₂ hb hx
  have regionNames : ∀ x ∈ portList R, x ∈ m.2.1.map Prod.fst := fun x hx => m.portList_mem wf sub hx
  have inR : ∀ x, x ∈ I ∨ x ∈ Bd → x ∈ m.2.1.map Prod.fst := fun x hx => regionNames x (portsR.symm.subset (by
    rcases hx with hx | hx
    · exact List.mem_append_left _ hx
    · exact List.mem_append_right _ (List.mem_append_right _ hx)))
  have freshOut : ∀ e ∈ fr.map Prod.fst, e ∈ m.2.1.map Prod.fst → e ∈ I := by
    rw [names]
    intro e he hm
    simp only [List.mem_cons,List.mem_append,List.mem_singleton,List.not_mem_nil,or_false] at he
    simp only [hI,List.mem_cons]
    rcases he with h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact absurd (h ▸ hm) ymNew
    · exact Or.inr (Or.inr (Or.inr h))
    · exact absurd (h ▸ hm) gNew
  have legMem : f.leg ∈ legs := head_mem_linkLegs f.leg f.links
  have inILegs : ∀ e ∈ legs, e ∈ I := fun e he =>
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he))
  have addresses : ∀ r ∈ fr, r.2 < m.1.length := by
    intro r hr
    simp only [hfr,graftFresh,List.mem_append,List.mem_cons,List.mem_singleton,List.mem_map,
      List.not_mem_nil,or_false] at hr
    have inI : ∀ x ∈ I, m.address x < m.1.length := fun x hx => m.address_lt wf x (inR x (Or.inl hx))
    rcases hr with ((h | h | h) | ⟨e,he,h⟩) | h <;> subst h
    · exact inI nA (by simp [hI])
    · exact inI ℓA (by simp [hI])
    · exact m.address_lt wf y₂ (inR _ (Or.inr (by simp [hBd])))
    · exact inI e (inILegs e he)
    · exact inI f.leg (inILegs _ legMem)
  have inl : ∀ v ∈ R', ∃ l, v.1 = .inl l := by
    intro v hv
    simp only [hR',graftBeforeNew,graftNodes,List.mem_cons] at hv
    rcases hv with h | h | h | h | hv
    · exact ⟨_,by rw [h]; rfl⟩
    · exact ⟨_,by rw [h]; rfl⟩
    · exact ⟨_,by rw [h]; rfl⟩
    · exact ⟨_,by rw [h]; rfl⟩
    · exact ⟨_,linkNodes_label _ _ _ v hv⟩
  have recipes : ∀ v ∈ R', ∀ recipe, v.1 = .inr recipe → recipe.Within m.1.length := by
    intro v hv recipe hr
    obtain ⟨l,hl⟩ := inl v hv
    rw [hl] at hr
    cases hr
  have wf₀ := m.wellFormed_replaceRegion_ports wf R R' I fr sub Bd portsR portsR' ndI ndF IBd FBd freshOut
    addresses recipes
  have twice : ∀ x ∈ I, (portList R).count x = 2 := by
    intro x hx
    rw [(List.perm_iff_count.mp portsR) x,List.count_append,List.count_append,List.count_eq_one_of_mem ndI hx,
      List.count_eq_zero_of_not_mem (IBd x hx)]
  refine ⟨?_,wf₀⟩
  rw [← one_mul (macroDenote T.alphabet (T.graftBefore m s f ℓA nA y₁ y₂ ym hin hmid hout g others))]
  refine macroDenote_replaceRegion T.alphabet m R R' I fr 1 sub wf.names (fun x hx => inR x (Or.inl hx)) ndI
    freshOut ndF
    (fun v hv p hp => ⟨wf.ports v ((eraseAll_append_perm m.2.2 R sub).subset (List.mem_append_left _ hv)) p hp,
      fun h => eraseAll_away m wf R sub p.1 (twice p.1 h) v hv (List.mem_map_of_mem hp)⟩)
    (fun v hv recipe hr => wf.recipes v ((eraseAll_append_perm m.2.2 R sub).subset (List.mem_append_left _ hv))
      recipe hr) ?_
  intro c valid
  rw [one_mul]
  have yg : ym ≠ g := by
    have dist := sub' [ym,g] fun x => by simp only [List.count_cons,List.count_append,List.count_nil]; omega
    simpa using dist
  set W' : ℕ → Word := fun e => if e = ym then macroWord m y₂ else if e = g then macroWord m f.leg else
    macroWord m e with hW'
  have W'old : ∀ e ∈ m.2.1.map Prod.fst, W' e = macroWord m e := fun e he => by
    have h1 : e ≠ ym := fun h => ymNew (h ▸ he)
    have h3 : e ≠ g := fun h => gNew (h ▸ he)
    simp [hW',h1,h3]
  have W'I : ∀ e ∈ I, W' e = macroWord m e := fun e he => W'old e (inR e (Or.inl he))
  have W'B : ∀ e ∈ Bd, W' e = macroWord m e := fun e he => W'old e (inR e (Or.inr he))
  have vB : ∀ e ∈ Bd, Valid T.alphabet.dim (W' e) (c e) := fun e he => by
    rw [W'B e he]
    exact valid e (List.mem_filter.mpr ⟨inR e (Or.inr he),by simpa using fun h => IBd e h he⟩)
  have left : regionValue T.alphabet m.1 (macroWord m) I R c = regionValue T.alphabet m.1 W' I R c :=
    (regionValue_congr_word T.alphabet m.1 _ _ I R (fun e he => by
      rcases he with he | he
      · exact W'I e he
      · exact W'old e (regionNames e he)) c).symm
  have right : regionValue T.alphabet m.1 (macroWord (m.replaceRegion R R' I fr)) (fr.map Prod.fst) R' c =
      regionValue T.alphabet m.1 W' (fr.map Prod.fst) R' c := by
    refine (regionValue_congr_word T.alphabet m.1 _ _ _ R' (fun e he => ?_) c).symm
    have he' : e ∈ fr.map Prod.fst ∨ e ∈ Bd := by
      rcases he with he | he
      · exact Or.inl he
      · rcases List.mem_append.mp (portsR'.subset he) with h | h
        · exact Or.inl h
        · rcases List.mem_append.mp h with h | h
          · exact Or.inl h
          · exact Or.inr h
    rcases he' with he' | he'
    · obtain ⟨⟨e',a⟩,hmem,rfl⟩ := List.mem_map.mp he'
      rw [macroWord_replaceRegion_fresh m R R' I fr ndF e' a hmem (freshOut e' he')]
      simp only [hfr,graftFresh,List.mem_append,List.mem_cons,List.mem_singleton,List.mem_map,Prod.mk.injEq,
        List.not_mem_nil,or_false] at hmem
      rcases hmem with ((⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) | ⟨x,hx,rfl,rfl⟩) | ⟨rfl,rfl⟩
      · exact W'I e' (by simp [hI])
      · exact W'I e' (by simp [hI])
      · simp only [hW',↓reduceIte]; rfl
      · exact W'I x (inILegs x hx)
      · simp only [hW',Ne.symm yg,↓reduceIte]; rfl
    · rw [macroWord_replaceRegion m R R' I fr e (fun h => IBd e h he') (fun h => FBd e h he')]
      exact W'B e he'
  rw [left,right,names]
  have inBd : ∀ e ∈ leafOld f, e ∈ Bd := fun e he => by simp [hBd,he]
  have chainOld : ∀ l ∈ f.links, l.1 ∈ leafOld f ∧ l.2.1 ∈ leafOld f := fun l hl =>
    ⟨List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨l,hl,by simp⟩),
      List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨l,hl,by simp⟩)⟩
  have good' : T.LeafGood W' c f := by
    refine ⟨member,flags,⟨fun e he => ?_,fun l hl => ?_⟩,fun l hl => ?_,?_⟩
    · rw [W'I e (inILegs e he)]; exact chain.1 e he
    · obtain ⟨c₁,c₂⟩ := chainOld l hl
      rw [W'B _ (inBd _ c₁),W'B _ (inBd _ c₂)]
      exact chain.2 l hl
    · obtain ⟨c₁,c₂⟩ := chainOld l hl
      refine ⟨vB _ (inBd _ c₁),?_⟩
      have v₂ := vB _ (inBd _ c₂)
      rw [W'B _ (inBd _ c₂),(chain.2 l hl).1,← W'B _ (inBd _ c₁)] at v₂
      exact v₂
    · rw [W'B _ (inBd _ List.mem_cons_self)]; exact oldInput
  have mem : ∀ e ∈ [hin,hout,y₁,y₂], e ∈ Bd := fun e he => by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> simp [hBd]
  have reorder : regionValue T.alphabet m.1 W' (nA :: ℓA :: ym :: (legs ++ [g])) R' c =
      regionValue T.alphabet m.1 W' (nA :: g :: ℓA :: ym :: legs) R' c := by
    refine regionValue_perm_internal T.alphabet m.1 W' R' ?_ (by rw [← names]; exact ndF) c
    rw [List.perm_iff_count]; intro x
    simp only [List.count_cons,List.count_append,List.count_nil]; omega
  rw [reorder]
  exact T.graft_region_before s m.1 W' f hs ℓA nA y₁ y₂ ym hin hmid hout g W others fin fout nd
    (fun o ho h => othersOut o ho (by
      simp only [List.mem_cons] at h
      rcases h with h | h | h | h
      · simp [h]
      · simp [h]
      · simp [h]
      · simp [h,hlegs]))
    ((W'I _ (by simp [hI])).trans wℓ) ((W'I _ (by simp [hI])).trans wn)
    (by simp only [hW',Ne.symm yg,↓reduceIte]; rw [chain.1 f.leg legMem,hs])
    ((W'B _ (mem hin (by simp))).trans whin) ((W'I _ (by simp [hI])).trans whmid)
    ((W'B _ (mem hout (by simp))).trans whout)
    ((W'B _ (mem y₁ (by simp))).trans wy₁) ((W'B _ (mem y₂ (by simp))).trans wy₂)
    (by simp only [hW',↓reduceIte]; exact wy₂) oldW c good'
    (vB _ (mem hin (by simp))) (vB _ (mem hout (by simp)))
    (by have := vB _ (mem y₁ (by simp)); rwa [W'B _ (mem y₁ (by simp)),wy₁] at this)
    (by have := vB _ (mem y₂ (by simp)); rwa [W'B _ (mem y₂ (by simp)),wy₂] at this)

/-- **The graft of a leaf after the corner of `A`, on the drawing** (Lemma 14.9): the COPY leg `n_A`, the corner leg
`ℓ_A`, the host ribbon `hmid` and the legs of the leaf are internal; `y_m` and `g` are created. -/
def graftAfter (m : Macro) (s : Bool) (f : FringeLeaf) (ℓA nA y₁ y₂ ym hin hmid hout g : ℕ) (others : List ℕ) :
    Macro :=
  m.replaceRegion (T.graftAfterOld s f ℓA nA y₁ y₂ hin hmid others) (T.graftAfterNew s f ℓA nA y₁ y₂ ym hin hout g others)
    (nA :: ℓA :: hmid :: linkLegs f.leg f.links) (graftFresh m f nA ℓA ym y₁ g)

/-- **The graft of a leaf after the corner of `A`, on the drawing: value and well-formedness** (Lemma 14.9,
`graft_region_after`). -/
theorem macroDenote_graftAfter (m : Macro) (wf : m.WellFormed) (s : Bool) (f : FringeLeaf) (hs : f.shore = s)
    (ℓA nA y₁ y₂ ym hin hmid hout g : ℕ) (W : Word) (others : List ℕ)
    (sub : (T.graftAfterOld s f ℓA nA y₁ y₂ hin hmid others).Subperm m.2.2)
    (fin : f.hostIn = hmid) (fout : f.hostOut = hout)
    (nd : (nA :: ℓA :: y₁ :: y₂ :: ym :: hout :: g :: hin :: hmid :: f.input ::
      (linkLegs f.leg f.links ++ chainYs f.links)).Nodup)
    (othersOut : ∀ o ∈ others, o ∉ nA :: ℓA :: y₁ :: y₂ :: ym :: hout :: g :: hin :: hmid :: f.input ::
      (linkLegs f.leg f.links ++ chainYs f.links))
    (ymNew : ym ∉ m.2.1.map Prod.fst) (gNew : g ∉ m.2.1.map Prod.fst)
    (wℓ : macroWord m ℓA = [(T.L.strand s,false)]) (wn : macroWord m nA = [(T.L.strand s,false)])
    (whin : macroWord m hin = [(T.L.host,false)]) (whmid : macroWord m hmid = [(T.L.host,false)])
    (whout : macroWord m hout = [(T.L.host,false)])
    (wy₁ : macroWord m y₁ = W) (wy₂ : macroWord m y₂ = W) (oldW : ∀ a ∈ W, a.1 ∈ T.oldLetters)
    (member : f.decoder ∈ T.decoders f.shore) (flags : ∀ l ∈ f.links, l.2.2.2 = true)
    (chain : ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand f.shore) f.leg f.links)
    (oldInput : ∀ a ∈ macroWord m f.input, a.1 ∈ T.oldLetters) :
    macroDenote T.alphabet m =
        macroDenote T.alphabet (T.graftAfter m s f ℓA nA y₁ y₂ ym hin hmid hout g others) ∧
      (T.graftAfter m s f ℓA nA y₁ y₂ ym hin hmid hout g others).WellFormed := by
  set R := T.graftAfterOld s f ℓA nA y₁ y₂ hin hmid others with hR
  set R' := T.graftAfterNew s f ℓA nA y₁ y₂ ym hin hout g others with hR'
  set I := nA :: ℓA :: hmid :: linkLegs f.leg f.links with hI
  set fr := graftFresh m f nA ℓA ym y₁ g with hfr
  set legs := linkLegs f.leg f.links with hlegs
  have names : fr.map Prod.fst = nA :: ℓA :: ym :: (legs ++ [g]) := by rw [hfr,graftFresh_names]
  set Bd := others ++ (y₁ :: y₂ :: hin :: hout :: leafOld f) with hBd
  have sub' := fun (l' : List ℕ) (h : ∀ x, l'.count x ≤ (nA :: ℓA :: y₁ :: y₂ :: ym :: hout :: g :: hin :: hmid ::
      f.input :: (legs ++ chainYs f.links)).count x) => nodup_of_count_le nd h
  have leafOldEq : leafOld f = f.input :: chainYs f.links := rfl
  have portsR : (portList R).Perm (I ++ (I ++ Bd)) := by
    have lp := List.perm_iff_count.mp (leafNodes_portList T f)
    rw [List.perm_iff_count]; intro x
    have c := lp x
    rw [hR,graftAfterOld,portList_cons,portList_cons,portList_cons]
    simp only [ports_copyNode,stripNode,cornerNode,List.map_cons,List.map_nil,portList,List.flatMap_cons,
      List.flatMap_nil,List.append_nil,List.count_append,List.count_cons,List.count_nil,fin,fout,hI,hBd,
      leafOldEq,hlegs] at c ⊢
    omega
  have portsR' : (portList R').Perm (fr.map Prod.fst ++ (fr.map Prod.fst ++ Bd)) := by
    rw [List.perm_iff_count]; intro x
    have c := List.perm_iff_count.mp (T.graftNodes_portList f y₁ ym g) x
    rw [names,hR',graftAfterNew,portList_cons,portList_cons,portList_cons]
    simp only [List.count_append]
    rw [c]
    simp only [ports_copyNode,stripNode,cornerNode,List.map_cons,List.map_nil,List.count_append,List.count_cons,
      List.count_nil,hBd,leafOldEq,hlegs,List.mem_cons]
    omega
  have ndI : I.Nodup := sub' _ fun x => by
    simp only [hI,List.count_cons,List.count_append,List.count_nil]; omega
  have ndF : (fr.map Prod.fst).Nodup := by
    rw [names]; exact sub' _ fun x => by simp only [List.count_cons,List.count_append,List.count_nil]; omega
  have IBd : ∀ x ∈ I, x ∉ Bd := by
    intro x hx hb
    rcases List.mem_append.mp hb with hb | hb
    · exact othersOut x hb (by
        simp only [hI,List.mem_cons] at hx
        simp only [List.mem_cons,List.mem_append]
        rcases hx with h | h | h | h <;> simp [h])
    · have nd₂ := sub' (y₁ :: y₂ :: hin :: hout :: f.input :: chainYs f.links ++ I)
        (fun z => by simp only [hI,List.count_cons,List.count_append,List.count_nil]; omega)
      exact List.disjoint_of_nodup_append nd₂ hb hx
  have FBd : ∀ x ∈ fr.map Prod.fst, x ∉ Bd := by
    rw [names]
    intro x hx hb
    rcases List.mem_append.mp hb with hb | hb
    · exact othersOut x hb (by
        simp only [List.mem_cons,List.mem_append,List.mem_singleton] at hx ⊢
        tauto)
    · have nd₂ := sub' (y₁ :: y₂ :: hin :: hout :: f.input :: chainYs f.links ++
          (nA :: ℓA :: ym :: (legs ++ [g])))
        (fun z => by simp only [List.count_cons,List.count_append,List.count_nil]; omega)
      exact List.disjoint_of_nodup_append nd₂ hb hx
  have regionNames : ∀ x ∈ portList R, x ∈ m.2.1.map Prod.fst := fun x hx => m.portList_mem wf sub hx
  have inR : ∀ x, x ∈ I ∨ x ∈ Bd → x ∈ m.2.1.map Prod.fst := fun x hx => regionNames x (portsR.symm.subset (by
    rcases hx with hx | hx
    · exact List.mem_append_left _ hx
    · exact List.mem_append_right _ (List.mem_append_right _ hx)))
  have freshOut : ∀ e ∈ fr.map Prod.fst, e ∈ m.2.1.map Prod.fst → e ∈ I := by
    rw [names]
    intro e he hm
    simp only [List.mem_cons,List.mem_append,List.mem_singleton,List.not_mem_nil,or_false] at he
    simp only [hI,List.mem_cons]
    rcases he with h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact absurd (h ▸ hm) ymNew
    · exact Or.inr (Or.inr (Or.inr h))
    · exact absurd (h ▸ hm) gNew
  have legMem : f.leg ∈ legs := head_mem_linkLegs f.leg f.links
  have inILegs : ∀ e ∈ legs, e ∈ I := fun e he =>
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he))
  have addresses : ∀ r ∈ fr, r.2 < m.1.length := by
    intro r hr
    simp only [hfr,graftFresh,List.mem_append,List.mem_cons,List.mem_singleton,List.mem_map,
      List.not_mem_nil,or_false] at hr
    have inI : ∀ x ∈ I, m.address x < m.1.length := fun x hx => m.address_lt wf x (inR x (Or.inl hx))
    rcases hr with ((h | h | h) | ⟨e,he,h⟩) | h <;> subst h
    · exact inI nA (by simp [hI])
    · exact inI ℓA (by simp [hI])
    · exact m.address_lt wf y₁ (inR _ (Or.inr (by simp [hBd])))
    · exact inI e (inILegs e he)
    · exact inI f.leg (inILegs _ legMem)
  have inl : ∀ v ∈ R', ∃ l, v.1 = .inl l := by
    intro v hv
    simp only [hR',graftAfterNew,graftNodes,List.mem_cons] at hv
    rcases hv with h | h | h | h | hv
    · exact ⟨_,by rw [h]; rfl⟩
    · exact ⟨_,by rw [h]; rfl⟩
    · exact ⟨_,by rw [h]; rfl⟩
    · exact ⟨_,by rw [h]; rfl⟩
    · exact ⟨_,linkNodes_label _ _ _ v hv⟩
  have recipes : ∀ v ∈ R', ∀ recipe, v.1 = .inr recipe → recipe.Within m.1.length := by
    intro v hv recipe hr
    obtain ⟨l,hl⟩ := inl v hv
    rw [hl] at hr
    cases hr
  have wf₀ := m.wellFormed_replaceRegion_ports wf R R' I fr sub Bd portsR portsR' ndI ndF IBd FBd freshOut
    addresses recipes
  have twice : ∀ x ∈ I, (portList R).count x = 2 := by
    intro x hx
    rw [(List.perm_iff_count.mp portsR) x,List.count_append,List.count_append,List.count_eq_one_of_mem ndI hx,
      List.count_eq_zero_of_not_mem (IBd x hx)]
  refine ⟨?_,wf₀⟩
  rw [← one_mul (macroDenote T.alphabet (T.graftAfter m s f ℓA nA y₁ y₂ ym hin hmid hout g others))]
  refine macroDenote_replaceRegion T.alphabet m R R' I fr 1 sub wf.names (fun x hx => inR x (Or.inl hx)) ndI
    freshOut ndF
    (fun v hv p hp => ⟨wf.ports v ((eraseAll_append_perm m.2.2 R sub).subset (List.mem_append_left _ hv)) p hp,
      fun h => eraseAll_away m wf R sub p.1 (twice p.1 h) v hv (List.mem_map_of_mem hp)⟩)
    (fun v hv recipe hr => wf.recipes v ((eraseAll_append_perm m.2.2 R sub).subset (List.mem_append_left _ hv))
      recipe hr) ?_
  intro c valid
  rw [one_mul]
  have yg : ym ≠ g := by
    have dist := sub' [ym,g] fun x => by simp only [List.count_cons,List.count_append,List.count_nil]; omega
    simpa using dist
  set W' : ℕ → Word := fun e => if e = ym then macroWord m y₁ else if e = g then macroWord m f.leg else
    macroWord m e with hW'
  have W'old : ∀ e ∈ m.2.1.map Prod.fst, W' e = macroWord m e := fun e he => by
    have h1 : e ≠ ym := fun h => ymNew (h ▸ he)
    have h3 : e ≠ g := fun h => gNew (h ▸ he)
    simp [hW',h1,h3]
  have W'I : ∀ e ∈ I, W' e = macroWord m e := fun e he => W'old e (inR e (Or.inl he))
  have W'B : ∀ e ∈ Bd, W' e = macroWord m e := fun e he => W'old e (inR e (Or.inr he))
  have vB : ∀ e ∈ Bd, Valid T.alphabet.dim (W' e) (c e) := fun e he => by
    rw [W'B e he]
    exact valid e (List.mem_filter.mpr ⟨inR e (Or.inr he),by simpa using fun h => IBd e h he⟩)
  have left : regionValue T.alphabet m.1 (macroWord m) I R c = regionValue T.alphabet m.1 W' I R c :=
    (regionValue_congr_word T.alphabet m.1 _ _ I R (fun e he => by
      rcases he with he | he
      · exact W'I e he
      · exact W'old e (regionNames e he)) c).symm
  have right : regionValue T.alphabet m.1 (macroWord (m.replaceRegion R R' I fr)) (fr.map Prod.fst) R' c =
      regionValue T.alphabet m.1 W' (fr.map Prod.fst) R' c := by
    refine (regionValue_congr_word T.alphabet m.1 _ _ _ R' (fun e he => ?_) c).symm
    have he' : e ∈ fr.map Prod.fst ∨ e ∈ Bd := by
      rcases he with he | he
      · exact Or.inl he
      · rcases List.mem_append.mp (portsR'.subset he) with h | h
        · exact Or.inl h
        · rcases List.mem_append.mp h with h | h
          · exact Or.inl h
          · exact Or.inr h
    rcases he' with he' | he'
    · obtain ⟨⟨e',a⟩,hmem,rfl⟩ := List.mem_map.mp he'
      rw [macroWord_replaceRegion_fresh m R R' I fr ndF e' a hmem (freshOut e' he')]
      simp only [hfr,graftFresh,List.mem_append,List.mem_cons,List.mem_singleton,List.mem_map,Prod.mk.injEq,
        List.not_mem_nil,or_false] at hmem
      rcases hmem with ((⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) | ⟨x,hx,rfl,rfl⟩) | ⟨rfl,rfl⟩
      · exact W'I e' (by simp [hI])
      · exact W'I e' (by simp [hI])
      · simp only [hW',↓reduceIte]; rfl
      · exact W'I x (inILegs x hx)
      · simp only [hW',Ne.symm yg,↓reduceIte]; rfl
    · rw [macroWord_replaceRegion m R R' I fr e (fun h => IBd e h he') (fun h => FBd e h he')]
      exact W'B e he'
  rw [left,right,names]
  have inBd : ∀ e ∈ leafOld f, e ∈ Bd := fun e he => by simp [hBd,he]
  have chainOld : ∀ l ∈ f.links, l.1 ∈ leafOld f ∧ l.2.1 ∈ leafOld f := fun l hl =>
    ⟨List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨l,hl,by simp⟩),
      List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨l,hl,by simp⟩)⟩
  have good' : T.LeafGood W' c f := by
    refine ⟨member,flags,⟨fun e he => ?_,fun l hl => ?_⟩,fun l hl => ?_,?_⟩
    · rw [W'I e (inILegs e he)]; exact chain.1 e he
    · obtain ⟨c₁,c₂⟩ := chainOld l hl
      rw [W'B _ (inBd _ c₁),W'B _ (inBd _ c₂)]
      exact chain.2 l hl
    · obtain ⟨c₁,c₂⟩ := chainOld l hl
      refine ⟨vB _ (inBd _ c₁),?_⟩
      have v₂ := vB _ (inBd _ c₂)
      rw [W'B _ (inBd _ c₂),(chain.2 l hl).1,← W'B _ (inBd _ c₁)] at v₂
      exact v₂
    · rw [W'B _ (inBd _ List.mem_cons_self)]; exact oldInput
  have mem : ∀ e ∈ [hin,hout,y₁,y₂], e ∈ Bd := fun e he => by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> simp [hBd]
  have reorder : regionValue T.alphabet m.1 W' (nA :: ℓA :: ym :: (legs ++ [g])) R' c =
      regionValue T.alphabet m.1 W' (nA :: g :: ℓA :: ym :: legs) R' c := by
    refine regionValue_perm_internal T.alphabet m.1 W' R' ?_ (by rw [← names]; exact ndF) c
    rw [List.perm_iff_count]; intro x
    simp only [List.count_cons,List.count_append,List.count_nil]; omega
  rw [reorder]
  exact T.graft_region_after s m.1 W' f hs ℓA nA y₁ y₂ ym hin hmid hout g W others fin fout nd
    (fun o ho h => othersOut o ho (by
      simp only [List.mem_cons] at h
      rcases h with h | h | h | h
      · simp [h]
      · simp [h]
      · simp [h]
      · simp [h,hlegs]))
    ((W'I _ (by simp [hI])).trans wℓ) ((W'I _ (by simp [hI])).trans wn)
    (by simp only [hW',Ne.symm yg,↓reduceIte]; rw [chain.1 f.leg legMem,hs])
    ((W'B _ (mem hin (by simp))).trans whin) ((W'I _ (by simp [hI])).trans whmid)
    ((W'B _ (mem hout (by simp))).trans whout)
    ((W'B _ (mem y₁ (by simp))).trans wy₁) ((W'B _ (mem y₂ (by simp))).trans wy₂)
    (by simp only [hW',↓reduceIte]; exact wy₁) oldW c good'
    (vB _ (mem hin (by simp))) (vB _ (mem hout (by simp)))
    (by have := vB _ (mem y₁ (by simp)); rwa [W'B _ (mem y₁ (by simp)),wy₁] at this)
    (by have := vB _ (mem y₂ (by simp)); rwa [W'B _ (mem y₂ (by simp)),wy₂] at this)

end ReplayTable

end SymPlGH.Record.Direct
