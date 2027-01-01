module

public import SymPlGH.Even.Direct.Bigon.BigonSlideStep

/-!
# The plane slides of a fringe leaf

See Lemma 14.9. A fringe leaf of the shore of a vertex moves from the corner `A` of
the vertex to the bare corner `B` through the COPY node of the vertex. On the drawing the move is plane in exactly one
arrangement on each side of `A`:
* a leaf just before the corner of `A` moves to just after the corner of `B` when the leg `r_B` is just before `n_A` in
  the COPY node (`n_A :: others ++ [r_B]`), the stem strip of `A` cut to `y₁ → y_m` and the chain of the leaf extended by
  `(y_m, y₂, g)` (`slide_region_beforePlane`, the identity of `slide_region_before`);
* a leaf just after the corner of `A` moves to just before the corner of `B` when `r_B` is just after `n_A`
  (`n_A :: r_B :: others`), the stem strip cut to `y_m → y₂` and the chain extended by `(y₁, y_m, g)`
  (`slide_region_afterPlane`).
A COPY node reads its legs as a set of colours (`regionValue_copy_perm`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

/-- The leaf moved to just before the corner `B`: one more strip `(y₁, y_m, g)` at the end of its chain, between the
host ribbons `bin → b₀`. -/
def slideLeafBefore (f : FringeLeaf) (y₁ ym g bin b₀ : ℕ) : FringeLeaf :=
  { f with links := f.links ++ [(y₁,ym,g,true)], hostIn := bin, hostOut := b₀ }

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **A COPY node reads its legs as a set of colours.** -/
theorem regionValue_copy_perm (ws : WordProgram) (word : ℕ → Word) (I : List ℕ) (legs legs' : List ℕ)
    (perm : legs.Perm legs') (R : List MacroVertex) (c : ℕ → List ℕ) :
    regionValue T.alphabet ws word I (copyNode T.L legs :: R) c =
      regionValue T.alphabet ws word I (copyNode T.L legs' :: R) c := by
  unfold regionValue
  congr 1
  funext c'
  simp only [List.map_cons,List.prod_cons]
  congr 1
  rw [vertexTensor_copyNode T.physical,vertexTensor_copyNode T.physical]
  exact if_congr (AllEqual.perm_iff (perm.flatMap_right c')) rfl rfl

/-- **The slide of a fringe leaf before the corner of `A`, the bare corner `B` just before `A`** (Lemma 14.9): the
identity of `slide_region_before` with the COPY node on `n_A :: others ++ [r_B]`. -/
theorem slide_region_beforePlane (s : Bool) (ws : WordProgram) (word : ℕ → Word) (f : FringeLeaf) (hs : f.shore = s)
    (ℓA nA rB y₁ y₂ ym hin hmid hout bin bout b₀ g : ℕ) (W : Word) (others : List ℕ)
    (fin : f.hostIn = hin) (fout : f.hostOut = hmid)
    (nd : (nA :: rB :: ℓA :: y₁ :: y₂ :: ym :: hout :: bin :: bout :: b₀ :: g :: hin :: hmid :: f.input ::
      (linkLegs f.leg f.links ++ chainYs f.links)).Nodup)
    (othersOut : ∀ o ∈ others, o ∉ ym :: b₀ :: g :: hmid :: linkLegs f.leg f.links)
    (wℓ : word ℓA = [(T.L.strand s,false)]) (wn : word nA = [(T.L.strand s,false)])
    (wr : word rB = [(T.L.strand s,false)]) (wg : word g = [(T.L.strand s,false)])
    (whin : word hin = [(T.L.host,false)]) (whmid : word hmid = [(T.L.host,false)])
    (whout : word hout = [(T.L.host,false)]) (wbin : word bin = [(T.L.host,false)])
    (wb₀ : word b₀ = [(T.L.host,false)]) (wbout : word bout = [(T.L.host,false)])
    (wy₁ : word y₁ = W) (wy₂ : word y₂ = W) (wym : word ym = W)
    (oldW : ∀ a ∈ W, a.1 ∈ T.oldLetters) (basedW : PathChain T.letterPath 1 W)
    (c : ℕ → List ℕ) (good : T.LeafGood word c f)
    (vhin : Valid T.alphabet.dim (word hin) (c hin)) (vhout : Valid T.alphabet.dim (word hout) (c hout))
    (vbin : Valid T.alphabet.dim (word bin) (c bin)) (vbout : Valid T.alphabet.dim (word bout) (c bout))
    (vy₁ : Valid T.alphabet.dim W (c y₁)) (vy₂ : Valid T.alphabet.dim W (c y₂)) :
    regionValue T.alphabet ws word (nA :: rB :: ℓA :: hmid :: linkLegs f.leg f.links)
        (copyNode T.L (nA :: (others ++ [rB])) :: stripNode (T.strip s) ℓA y₁ y₂ nA ::
          cornerNode (T.L.corner s) rB bin bout :: (FringeLeaf.nodes T f ++ [cornerNode (T.L.corner s) ℓA hmid hout])) c =
      regionValue T.alphabet ws word (nA :: rB :: ℓA :: ym :: b₀ :: linkLegs f.leg (f.links ++ [(ym,y₂,g,true)]))
        (copyNode T.L (nA :: (others ++ [rB])) :: stripNode (T.strip s) ℓA y₁ ym nA ::
          cornerNode (T.L.corner s) ℓA hin hout ::
          (cornerNode (T.L.corner s) rB bin b₀ :: FringeLeaf.nodes T (slideLeaf f ym y₂ g b₀ bout))) c := by
  have perm : (nA :: (others ++ [rB])).Perm (nA :: rB :: others) :=
    List.Perm.cons nA (List.perm_append_singleton rB others)
  rw [T.regionValue_copy_perm ws word _ _ _ perm,T.regionValue_copy_perm ws word _ _ _ perm]
  exact T.slide_region_before s ws word f hs ℓA nA rB y₁ y₂ ym hin hmid hout bin bout b₀ g W others fin fout nd
    othersOut wℓ wn wr wg whin whmid whout wbin wb₀ wbout wy₁ wy₂ wym oldW basedW c good vhin vhout vbin vbout vy₁ vy₂

/-- **The slide after the corner of `A` to before the corner of `B`, at fixed colours** (Section 14): the strip
`(ℓ_A; y_m → y₂; n_A)`, the corner of `A`, the moved leaf `slideLeafBefore f y₁ y_m g bin b₀` and the corner of `B` after
it, summed over the internal ribbons, when the legs `n_A`, `r_B` carry one colour `r`. -/
theorem slideNew_afterPlane (s : Bool) (ws : WordProgram) (word : ℕ → Word) (f : FringeLeaf) (hs : f.shore = s)
    (ℓA nA rB y₁ y₂ ym hin hmid hout bin bout b₀ g : ℕ) (W : Word)
    (nd : (nA :: rB :: ℓA :: y₁ :: y₂ :: ym :: hout :: bin :: bout :: b₀ :: g :: hin :: hmid :: f.input ::
      (linkLegs f.leg f.links ++ chainYs f.links)).Nodup)
    (wℓ : word ℓA = [(T.L.strand s,false)]) (wn : word nA = [(T.L.strand s,false)])
    (wg : word g = [(T.L.strand s,false)]) (wb₀ : word b₀ = [(T.L.host,false)])
    (wy₁ : word y₁ = W) (wy₂ : word y₂ = W) (wym : word ym = W)
    (oldW : ∀ a ∈ W, a.1 ∈ T.oldLetters) (basedW : PathChain T.letterPath 1 W)
    (c : ℕ → List ℕ) (good : T.LeafGood word c f) (r t a₀ b₀' a₁ b₁ : ℕ) (hr : r < T.q) (ht : t < T.q)
    (ha₀ : a₀ < T.q) (hb₀ : b₀' < T.q) (ha₁ : a₁ < T.q) (hb₁ : b₁ < T.q)
    (cn : c nA = [r]) (crB : c rB = [r]) (cℓ : c ℓA = [t])
    (cin : c hin = [a₀]) (cout : c hout = [b₀']) (cbin : c bin = [a₁]) (cbout : c bout = [b₁])
    (vy₁ : Valid T.alphabet.dim W (c y₁)) (vy₂ : Valid T.alphabet.dim W (c y₂)) :
    regionValue T.alphabet ws word (ym :: b₀ :: linkLegs f.leg (f.links ++ [(y₁,ym,g,true)]))
        (stripNode (T.strip s) ℓA ym y₂ nA :: cornerNode (T.L.corner s) ℓA hin hout ::
          (FringeLeaf.nodes T (slideLeafBefore f y₁ ym g bin b₀) ++ [cornerNode (T.L.corner s) rB b₀ bout])) c =
      wordBlock T.q (T.pass s) W r t (c y₁) (c y₂) * T.cornerMat s r ⟨a₁,ha₁⟩ ⟨b₁,hb₁⟩ *
        (T.leafCoef word c f t * T.cornerMat s t ⟨a₀,ha₀⟩ ⟨b₀',hb₀⟩) := by
  set R := linkLegs f.leg f.links ++ chainYs f.links with hR
  have cnt : ∀ l' : List ℕ, (∀ x, l'.count x ≤ (nA :: rB :: ℓA :: y₁ :: y₂ :: ym :: hout :: bin :: bout :: b₀ :: g ::
      hin :: hmid :: f.input :: R).count x) → l'.Nodup := fun l' h => nodup_of_count_le nd h
  set α := T.leafCoef word c f with hα
  have lenW : ∀ l, Valid T.alphabet.dim W l → l.length = W.length := fun l v => valid_length v
  set f' := slideLeafBefore f y₁ ym g bin b₀ with hf'
  have legs' : linkLegs f.leg (f.links ++ [(y₁,ym,g,true)]) = linkLegs f.leg f.links ++ [g] :=
    linkLegs_append_single y₁ ym g true f.leg f.links
  have ribF' : leafRibbons f' = b₀ :: f.input :: (linkLegs f.leg f.links ++ [g] ++ (chainYs f.links ++ [y₁,ym])) := by
    simp [leafRibbons,hf',slideLeafBefore,legs',chainYs]
  have ndNew : (bin :: [f'].flatMap leafRibbons).Nodup := by
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,ribF']
    exact cnt _ fun x => by simp only [hR,List.count_cons,List.count_append,List.count_nil]; omega
  have rBOut : rB ∉ bin :: [f'].flatMap leafRibbons := by
    have h := cnt (rB :: bin :: b₀ :: f.input :: (linkLegs f.leg f.links ++ [g] ++ (chainYs f.links ++ [y₁,ym])))
      (fun x => by simp only [hR,List.count_cons,List.count_append,List.count_nil]; omega)
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,ribF']
    exact (List.nodup_cons.mp h).1
  have boutOut : bout ∉ bin :: [f'].flatMap leafRibbons := by
    have h := cnt (bout :: bin :: b₀ :: f.input :: (linkLegs f.leg f.links ++ [g] ++ (chainYs f.links ++ [y₁,ym])))
      (fun x => by simp only [hR,List.count_cons,List.count_append,List.count_nil]; omega)
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,ribF']
    exact (List.nodup_cons.mp h).1
  have ndb := cnt (b₀ :: f.input :: (linkLegs f.leg f.links ++ [g] ++ (chainYs f.links ++ [y₁,ym])))
    (fun x => by simp only [hR,List.count_cons,List.count_append,List.count_nil]; omega)
  have ndm := cnt (ym :: nA :: rB :: ℓA :: y₁ :: y₂ :: hin :: hout :: bin :: bout :: f.input :: chainYs f.links)
    (fun x => by simp only [hR,List.count_cons,List.count_append,List.count_nil]; omega)
  simp only [List.nodup_cons,List.mem_cons,not_or] at ndm
  obtain ⟨⟨mn,mrB,mℓ,my₁,my₂,mhin,mhout,mbin,mbout,minput,mYs⟩,-⟩ := ndm
  have inner : ∀ l, Valid T.alphabet.dim W l →
      regionValue T.alphabet ws word (b₀ :: linkLegs f.leg (f.links ++ [(y₁,ym,g,true)]))
        (stripNode (T.strip s) ℓA ym y₂ nA :: cornerNode (T.L.corner s) ℓA hin hout ::
          (FringeLeaf.nodes T f' ++ [cornerNode (T.L.corner s) rB b₀ bout])) (Function.update c ym l) =
        wordBlock T.q (T.pass s) W r t l (c y₂) * T.cornerMat s t ⟨a₀,ha₀⟩ ⟨b₀',hb₀⟩ *
          ((∑ u : Fin T.q, α u.val * wordBlock T.q (T.pass s) W r u.val (c y₁) l) *
            T.cornerMat s r ⟨a₁,ha₁⟩ ⟨b₁,hb₁⟩) := by
    intro l vl
    set cl := Function.update c ym l with hcl
    have upd : ∀ e, e ≠ ym → cl e = c e := fun e he => Function.update_of_ne he _ _
    have clm : cl ym = l := Function.update_self ..
    have split := regionValue_append T.alphabet ws word [] (b₀ :: linkLegs f.leg (f.links ++ [(y₁,ym,g,true)]))
      [stripNode (T.strip s) ℓA ym y₂ nA,cornerNode (T.L.corner s) ℓA hin hout]
      (FringeLeaf.nodes T f' ++ [cornerNode (T.L.corner s) rB b₀ bout]) List.nodup_nil ?_ (by simp) cl
    swap
    · intro v hv e he hp
      rw [legs'] at he
      have nd' := cnt (ℓA :: y₂ :: nA :: ym :: hin :: hout :: b₀ :: g :: linkLegs f.leg f.links)
        (fun x => by simp only [hR,List.count_cons,List.count_append,List.count_nil]; omega)
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl | rfl <;>
        simp only [stripNode,cornerNode,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hp <;>
        simp only [List.mem_cons,List.mem_append,List.mem_singleton] at he <;>
        simp only [List.nodup_cons,List.mem_cons,List.mem_append,not_or] at nd' <;> grind
    have good' : T.LeafGood word cl f' := by
      refine ⟨good.member,?_,⟨?_,?_⟩,?_,good.oldInput⟩
      · intro l' hl'
        rcases List.mem_append.mp hl' with h | h
        · exact good.flags l' h
        · rw [List.mem_singleton.mp h]
      · intro e he
        change e ∈ linkLegs f.leg (f.links ++ [(y₁,ym,g,true)]) at he
        rw [legs'] at he
        rcases List.mem_append.mp he with h | h
        · exact good.chain.1 e h
        · rw [List.mem_singleton.mp h,wg]
          show _ = [(T.L.strand f.shore,false)]
          rw [hs]
      · intro l' hl'
        rcases List.mem_append.mp hl' with h | h
        · exact good.chain.2 l' h
        · rw [List.mem_singleton.mp h]
          exact ⟨wym.trans wy₁.symm,by rw [wy₁]; exact oldW,by rw [wy₁]; exact basedW⟩
      · intro l' hl'
        rcases List.mem_append.mp hl' with h | h
        · have a := fun (x : ℕ) (hx : x ∈ chainYs f.links) (e : x = ym) => mYs (e ▸ hx)
          have h₁ : l'.1 ∈ chainYs f.links := List.mem_flatMap.mpr ⟨l',h,by simp⟩
          have h₂ : l'.2.1 ∈ chainYs f.links := List.mem_flatMap.mpr ⟨l',h,by simp⟩
          rw [upd _ (a _ h₁),upd _ (a _ h₂)]
          exact good.valid l' h
        · rw [List.mem_singleton.mp h]
          show Valid T.alphabet.dim (word y₁) (cl y₁) ∧ Valid T.alphabet.dim (word y₁) (cl ym)
          rw [wy₁,clm,upd _ (Ne.symm my₁)]
          exact ⟨vy₁,vl⟩
    have newCorner := T.shorePathCorner_region s ws word [f'] rB bin bout b₀ cl r a₁ b₁ ha₁ hb₁
      (by rw [upd _ (Ne.symm mrB)]; exact crB) (by rw [upd _ (Ne.symm mbin)]; exact cbin)
      (by rw [upd _ (Ne.symm mbout)]; exact cbout) ⟨rfl,rfl⟩ ndNew (List.cons_ne_nil _ _)
      (fun f'' hf'' => by rw [List.mem_singleton.mp hf'']; exact good') (fun f'' hf'' => by
        rw [List.mem_singleton.mp hf'']; exact wb₀) wb₀ rBOut boutOut
      (by
        simp only [pathInternal,hf',slideLeafBefore,legs']
        intro h
        have := (List.nodup_cons.mp ndb).1
        exact this (List.mem_cons_of_mem _ (List.mem_append_left _ h)))
      (fun f'' hf'' e he => by
        rw [List.mem_singleton.mp hf''] at he
        intro h
        apply (List.nodup_cons.mp ndb).1
        rw [← h]
        simp only [leafOld,hf',slideLeafBefore,chainYs,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
          List.append_nil,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at he ⊢
        (first | (clear * -; tauto) | tauto))
    have readsF' : T.ChainReads word cl f'.links := T.chainReads_of_chain word cl _ f'.leg f'.links good'.chain good'.valid
    have coef : T.leafCoef word cl f' r = ∑ u : Fin T.q, α u.val * wordBlock T.q (T.pass s) W r u.val (c y₁) l := by
      have same : ∀ l' ∈ f.links, cl l'.1 = c l'.1 ∧ cl l'.2.1 = c l'.2.1 := fun l' h =>
        ⟨upd _ fun e => mYs (e ▸ List.mem_flatMap.mpr ⟨l',h,by simp⟩),
          upd _ fun e => mYs (e ▸ List.mem_flatMap.mpr ⟨l',h,by simp⟩)⟩
      simp only [leafCoef,hf',slideLeafBefore]
      rw [T.chainCoef_append_single]
      dsimp only
      rw [T.chainCoef_congr f.shore word c cl f.links same,upd _ (Ne.symm minput),
        upd _ (Ne.symm my₁),clm,wy₁,hs]
      simp only [hα,leafCoef,hs]
    refine split.trans ?_
    rw [regionValue_nil_nodes]
    have nc : regionValue T.alphabet ws word (b₀ :: linkLegs f.leg (f.links ++ [(y₁,ym,g,true)]))
        (FringeLeaf.nodes T f' ++ [cornerNode (T.L.corner s) rB b₀ bout]) cl =
        regionValue T.alphabet ws word (b₀ :: pathInternal [f'])
          ([f'].flatMap (FringeLeaf.nodes T) ++ [cornerNode (T.L.corner s) rB b₀ bout]) cl := by
      simp [pathInternal,hf',slideLeafBefore]
    rw [nc,newCorner]
    simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
    rw [T.vertexTensor_strip ws word cl s ℓA ym y₂ nA W t r (cl ym) (cl y₂) wℓ wn wym wy₂
        (by rw [upd _ (Ne.symm mℓ)]; exact cℓ) (by rw [upd _ (Ne.symm mn)]; exact cn) rfl rfl
        (by rw [clm]; exact lenW _ vl) (by rw [upd _ (Ne.symm my₂)]; exact lenW _ vy₂),
      T.cornerNode_entry s ws word cl ℓA hin hout t a₀ b₀' ha₀ hb₀ (by rw [upd _ (Ne.symm mℓ)]; exact cℓ)
        (by rw [upd _ (Ne.symm mhin)]; exact cin) (by rw [upd _ (Ne.symm mhout)]; exact cout),
      T.leafMat_sum word cl f' readsF',show f'.shore = s from hs,show r = (⟨r,hr⟩ : Fin T.q).val from rfl,
      T.sum_mul_cornerMat s _ ⟨r,hr⟩,coef,upd _ (Ne.symm my₂),clm]
    simp only [Matrix.smul_apply,smul_eq_mul]
  show sumOver T.alphabet.dim (word ym) (fun l => regionValue T.alphabet ws word
    (b₀ :: linkLegs f.leg (f.links ++ [(y₁,ym,g,true)]))
      (stripNode (T.strip s) ℓA ym y₂ nA :: cornerNode (T.L.corner s) ℓA hin hout ::
        (FringeLeaf.nodes T f' ++ [cornerNode (T.L.corner s) rB b₀ bout])) (Function.update c ym l)) = _
  rw [wym,sumOver_congr_gen T.alphabet.dim W inner]
  have oldY₁ := T.valid_old_dim oldW vy₁
  have oldY₂ := T.valid_old_dim oldW vy₂
  have expand : ∀ l, wordBlock T.q (T.pass s) W r t l (c y₂) * T.cornerMat s t ⟨a₀,ha₀⟩ ⟨b₀',hb₀⟩ *
      ((∑ u : Fin T.q, α u.val * wordBlock T.q (T.pass s) W r u.val (c y₁) l) * T.cornerMat s r ⟨a₁,ha₁⟩ ⟨b₁,hb₁⟩) =
      ∑ u : Fin T.q, (T.cornerMat s t ⟨a₀,ha₀⟩ ⟨b₀',hb₀⟩ * T.cornerMat s r ⟨a₁,ha₁⟩ ⟨b₁,hb₁⟩ * α u.val) *
        (wordBlock T.q (T.pass s) W r u.val (c y₁) l * wordBlock T.q (T.pass s) W r t l (c y₂)) := by
    intro l
    rw [Finset.sum_mul,Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    ring
  simp only [expand]
  rw [sumOver_finset_sum]
  have each : ∀ u : Fin T.q, sumOver T.alphabet.dim W (fun l =>
      (T.cornerMat s t ⟨a₀,ha₀⟩ ⟨b₀',hb₀⟩ * T.cornerMat s r ⟨a₁,ha₁⟩ ⟨b₁,hb₁⟩ * α u.val) *
        (wordBlock T.q (T.pass s) W r u.val (c y₁) l * wordBlock T.q (T.pass s) W r t l (c y₂))) =
      (T.cornerMat s t ⟨a₀,ha₀⟩ ⟨b₀',hb₀⟩ * T.cornerMat s r ⟨a₁,ha₁⟩ ⟨b₁,hb₁⟩ * α u.val) *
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

/-- **The slide of a fringe leaf after the corner of `A` to before the bare corner `B` just after
`A`** (Section 14): with the COPY node on `n_A :: r_B :: others`, the region of the strip on the stem of `A`, the
corner of `B`, the corner of `A` and the leaf just after it equals the region of the cut strip `(ℓ_A; y_m → y₂; n_A)`,
the corner of `A` writing the host ribbon the leaf wrote, the moved leaf, its chain extended by `(y₁, y_m, g)`, and the
corner of `B` reading the ribbon the moved leaf writes, at every assignment valid on the boundary. -/
theorem slide_region_afterPlane (s : Bool) (ws : WordProgram) (word : ℕ → Word) (f : FringeLeaf) (hs : f.shore = s)
    (ℓA nA rB y₁ y₂ ym hin hmid hout bin bout b₀ g : ℕ) (W : Word) (others : List ℕ)
    (fin : f.hostIn = hmid) (fout : f.hostOut = hout)
    (nd : (nA :: rB :: ℓA :: y₁ :: y₂ :: ym :: hout :: bin :: bout :: b₀ :: g :: hin :: hmid :: f.input ::
      (linkLegs f.leg f.links ++ chainYs f.links)).Nodup)
    (othersOut : ∀ o ∈ others, o ∉ ym :: b₀ :: g :: hmid :: linkLegs f.leg f.links)
    (wℓ : word ℓA = [(T.L.strand s,false)]) (wn : word nA = [(T.L.strand s,false)])
    (wr : word rB = [(T.L.strand s,false)]) (wg : word g = [(T.L.strand s,false)])
    (whin : word hin = [(T.L.host,false)]) (whmid : word hmid = [(T.L.host,false)])
    (whout : word hout = [(T.L.host,false)]) (wbin : word bin = [(T.L.host,false)])
    (wb₀ : word b₀ = [(T.L.host,false)]) (wbout : word bout = [(T.L.host,false)])
    (wy₁ : word y₁ = W) (wy₂ : word y₂ = W) (wym : word ym = W)
    (oldW : ∀ a ∈ W, a.1 ∈ T.oldLetters) (basedW : PathChain T.letterPath 1 W)
    (c : ℕ → List ℕ) (good : T.LeafGood word c f)
    (vhin : Valid T.alphabet.dim (word hin) (c hin)) (vhout : Valid T.alphabet.dim (word hout) (c hout))
    (vbin : Valid T.alphabet.dim (word bin) (c bin)) (vbout : Valid T.alphabet.dim (word bout) (c bout))
    (vy₁ : Valid T.alphabet.dim W (c y₁)) (vy₂ : Valid T.alphabet.dim W (c y₂)) :
    regionValue T.alphabet ws word (nA :: rB :: ℓA :: hmid :: linkLegs f.leg f.links)
        (copyNode T.L (nA :: rB :: others) :: stripNode (T.strip s) ℓA y₁ y₂ nA ::
          cornerNode (T.L.corner s) rB bin bout :: (cornerNode (T.L.corner s) ℓA hin hmid :: FringeLeaf.nodes T f)) c =
      regionValue T.alphabet ws word (nA :: rB :: ℓA :: ym :: b₀ :: linkLegs f.leg (f.links ++ [(y₁,ym,g,true)]))
        (copyNode T.L (nA :: rB :: others) :: stripNode (T.strip s) ℓA ym y₂ nA ::
          cornerNode (T.L.corner s) ℓA hin hout ::
          (FringeLeaf.nodes T (slideLeafBefore f y₁ ym g bin b₀) ++ [cornerNode (T.L.corner s) rB b₀ bout])) c := by
  have sub := fun (l' : List ℕ) (h : ∀ x, l'.count x ≤ (nA :: rB :: ℓA :: y₁ :: y₂ :: ym :: hout :: bin :: bout ::
      b₀ :: g :: hin :: hmid :: f.input :: (linkLegs f.leg f.links ++ chainYs f.links)).count x) => nodup_of_count_le nd h
  have nd3 : [nA,rB,ℓA].Nodup := sub _ fun x => by simp only [List.count_cons,List.count_append,List.count_nil]; omega
  have ndx := sub (nA :: rB :: ℓA :: y₁ :: y₂ :: hin :: hout :: bin :: bout :: chainYs f.links)
    (fun x => by simp only [List.count_cons,List.count_append,List.count_nil]; omega)
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at ndx
  obtain ⟨⟨-,-,ny₁,ny₂,nhin,nhout,nbin,nbout,nYs⟩,⟨-,ry₁,ry₂,rhin,rhout,rbin,rbout,rYs⟩,
    ⟨ℓy₁,ℓy₂,ℓhin,ℓhout,ℓbin,ℓbout,ℓYs⟩,-⟩ := ndx
  have ndI := sub (nA :: rB :: ym :: b₀ :: g :: hmid :: linkLegs f.leg f.links)
    (fun x => by simp only [List.count_cons,List.count_append,List.count_nil]; omega)
  refine T.copyTwo_region s ws word nA rB ℓA others _ _ _ _ wn wr wℓ nd3 ?_ c ?_
  · intro e he hmem
    rw [linkLegs_append_single] at he
    simp only [List.nodup_cons,List.mem_cons,List.mem_append,List.mem_singleton,not_or] at ndI
    rcases List.mem_cons.mp hmem with rfl | hmem
    · grind
    rcases List.mem_cons.mp hmem with rfl | hmem
    · grind
    · have := othersOut e hmem
      simp only [List.mem_cons,List.mem_append,List.mem_singleton,not_or] at this
      grind
  · intro c' agree r t hr ht cn cr cℓ
    have ag : ∀ e, e ≠ nA → e ≠ rB → e ≠ ℓA → c' e = c e := agree
    obtain ⟨a₀,ca₀,ha₀⟩ := T.host_single word c hin whin vhin
    obtain ⟨b₀',cb₀,hb₀⟩ := T.host_single word c hout whout vhout
    obtain ⟨a₁,ca₁,ha₁⟩ := T.host_single word c bin wbin vbin
    obtain ⟨b₁,cb₁,hb₁⟩ := T.host_single word c bout wbout vbout
    have good' := T.agree_leafGood word c c' f good fun e he =>
      ag e (fun h => nYs (h ▸ he)) (fun h => rYs (h ▸ he)) (fun h => ℓYs (h ▸ he))
    have vy₁' : Valid T.alphabet.dim W (c' y₁) := by rw [ag y₁ (Ne.symm ny₁) (Ne.symm ry₁) (Ne.symm ℓy₁)]; exact vy₁
    have vy₂' : Valid T.alphabet.dim W (c' y₂) := by rw [ag y₂ (Ne.symm ny₂) (Ne.symm ry₂) (Ne.symm ℓy₂)]; exact vy₂
    rw [T.slideOld_after s ws word f hs ℓA nA rB y₁ y₂ ym hin hmid hout bin bout b₀ g W fin fout nd wℓ wn whmid whout
        wy₁ wy₂ c' good' r t a₀ b₀' a₁ b₁ ht ha₀ hb₀ ha₁ hb₁ cn cr cℓ
        (by rw [ag hin (Ne.symm nhin) (Ne.symm rhin) (Ne.symm ℓhin)]; exact ca₀)
        (by rw [ag hout (Ne.symm nhout) (Ne.symm rhout) (Ne.symm ℓhout)]; exact cb₀)
        (by rw [ag bin (Ne.symm nbin) (Ne.symm rbin) (Ne.symm ℓbin)]; exact ca₁)
        (by rw [ag bout (Ne.symm nbout) (Ne.symm rbout) (Ne.symm ℓbout)]; exact cb₁) vy₁' vy₂',
      T.slideNew_afterPlane s ws word f hs ℓA nA rB y₁ y₂ ym hin hmid hout bin bout b₀ g W nd wℓ wn wg wb₀ wy₁ wy₂ wym
        oldW basedW c' good' r t a₀ b₀' a₁ b₁ hr ht ha₀ hb₀ ha₁ hb₁ cn cr cℓ
        (by rw [ag hin (Ne.symm nhin) (Ne.symm rhin) (Ne.symm ℓhin)]; exact ca₀)
        (by rw [ag hout (Ne.symm nhout) (Ne.symm rhout) (Ne.symm ℓhout)]; exact cb₀)
        (by rw [ag bin (Ne.symm nbin) (Ne.symm rbin) (Ne.symm ℓbin)]; exact ca₁)
        (by rw [ag bout (Ne.symm nbout) (Ne.symm rbout) (Ne.symm ℓbout)]; exact cb₁) vy₁' vy₂']

/-! ## The plane slides on the drawing -/

/-- The region of a plane slide, the leaf before the corner of `A`, the leg of `B` just before `n_A`. -/
def slideBeforeOldPlane (s : Bool) (f : FringeLeaf) (ℓA nA rB y₁ y₂ hmid hout bin bout : ℕ) (others : List ℕ) :
    List MacroVertex :=
  copyNode T.L (nA :: (others ++ [rB])) :: stripNode (T.strip s) ℓA y₁ y₂ nA ::
    cornerNode (T.L.corner s) rB bin bout :: (FringeLeaf.nodes T f ++ [cornerNode (T.L.corner s) ℓA hmid hout])

/-- The nodes written by a plane slide of a leaf before the corner of `A`. -/
def slideNewNodesPlane (s : Bool) (f : FringeLeaf) (ℓA nA rB y₁ y₂ ym hin hout bin bout b₀ g : ℕ) (others : List ℕ) :
    List MacroVertex :=
  copyNode T.L (nA :: (others ++ [rB])) :: stripNode (T.strip s) ℓA y₁ ym nA ::
    cornerNode (T.L.corner s) ℓA hin hout ::
    (cornerNode (T.L.corner s) rB bin b₀ :: FringeLeaf.nodes T (slideLeaf f ym y₂ g b₀ bout))

/-- **The plane slide of a leaf before the corner of `A`, on the drawing** (Lemma 14.9): as `slideBefore`, the leg of
`B` just before `n_A` in the COPY node. -/
def slideBeforePlane (m : Macro) (s : Bool) (f : FringeLeaf) (ℓA nA rB y₁ y₂ ym hin hmid hout bin bout b₀ g : ℕ)
    (others : List ℕ) : Macro :=
  (m.replaceRegion (T.slideBeforeOldPlane s f ℓA nA rB y₁ y₂ hmid hout bin bout others)
    (T.slideNewNodesPlane s f ℓA nA rB y₁ y₂ ym hin hout bin bout b₀ g others)
    (nA :: rB :: ℓA :: hmid :: linkLegs f.leg f.links)
    (slideFresh m f nA rB ℓA ym y₂ b₀ hmid g)).rename (Equiv.swap b₀ bout)

/-- The nodes written by the plane slide of a leaf after the corner of `A` to before the corner of `B`. -/
def slideNewNodesAfterPlane (s : Bool) (f : FringeLeaf) (ℓA nA rB y₁ y₂ ym hin hout bin bout b₀ g : ℕ)
    (others : List ℕ) : List MacroVertex :=
  copyNode T.L (nA :: rB :: others) :: stripNode (T.strip s) ℓA ym y₂ nA ::
    cornerNode (T.L.corner s) ℓA hin hout ::
    (FringeLeaf.nodes T (slideLeafBefore f y₁ ym g bin b₀) ++ [cornerNode (T.L.corner s) rB b₀ bout])

/-- **The plane slide of a leaf after the corner of `A` to before the corner of `B`, on the drawing** (Lemma 14.9): the
cut piece `y_m` takes the address of `y₁`; the names `b₀` and `bin` are exchanged on the whole drawing, so that the corner
of `B` reads its own host ribbon again and the moved leaf sits between it and the ribbon it read before. -/
def slideAfterPlane (m : Macro) (s : Bool) (f : FringeLeaf) (ℓA nA rB y₁ y₂ ym hin hmid hout bin bout b₀ g : ℕ)
    (others : List ℕ) : Macro :=
  (m.replaceRegion (T.slideAfterOld s f ℓA nA rB y₁ y₂ hin hmid bin bout others)
    (T.slideNewNodesAfterPlane s f ℓA nA rB y₁ y₂ ym hin hout bin bout b₀ g others)
    (nA :: rB :: ℓA :: hmid :: linkLegs f.leg f.links)
    (slideFresh m f nA rB ℓA ym y₁ b₀ hmid g)).rename (Equiv.swap b₀ bin)

/-- Sliding a leaf before a plane adds two ribbons to its old ribbons. -/
theorem leafOld_slideLeafBefore (f : FringeLeaf) (y₁ ym g bin b₀ : ℕ) :
    leafOld (slideLeafBefore f y₁ ym g bin b₀) = leafOld f ++ [y₁,ym] := by
  simp [leafOld,slideLeafBefore]

/-- **The plane slide of a leaf before the corner of `A`, on the drawing: value and well-formedness** (Lemma 14.9,
`slide_region_beforePlane`). -/
theorem macroDenote_slideBeforePlane (m : Macro) (wf : m.WellFormed) (s : Bool) (f : FringeLeaf) (hs : f.shore = s)
    (ℓA nA rB y₁ y₂ ym hin hmid hout bin bout b₀ g : ℕ) (W : Word) (others : List ℕ)
    (sub : (T.slideBeforeOldPlane s f ℓA nA rB y₁ y₂ hmid hout bin bout others).Subperm m.2.2)
    (fin : f.hostIn = hin) (fout : f.hostOut = hmid)
    (nd : (nA :: rB :: ℓA :: y₁ :: y₂ :: ym :: hout :: bin :: bout :: b₀ :: g :: hin :: hmid :: f.input ::
      (linkLegs f.leg f.links ++ chainYs f.links)).Nodup)
    (othersOut : ∀ o ∈ others, o ∉ nA :: rB :: ℓA :: y₁ :: y₂ :: ym :: hout :: bin :: bout :: b₀ :: g :: hin :: hmid ::
      f.input :: (linkLegs f.leg f.links ++ chainYs f.links))
    (ymNew : ym ∉ m.2.1.map Prod.fst) (b₀New : b₀ ∉ m.2.1.map Prod.fst) (gNew : g ∉ m.2.1.map Prod.fst)
    (wℓ : macroWord m ℓA = [(T.L.strand s,false)]) (wn : macroWord m nA = [(T.L.strand s,false)])
    (wr : macroWord m rB = [(T.L.strand s,false)])
    (whin : macroWord m hin = [(T.L.host,false)]) (whmid : macroWord m hmid = [(T.L.host,false)])
    (whout : macroWord m hout = [(T.L.host,false)]) (wbin : macroWord m bin = [(T.L.host,false)])
    (wbout : macroWord m bout = [(T.L.host,false)])
    (wy₁ : macroWord m y₁ = W) (wy₂ : macroWord m y₂ = W)
    (oldW : ∀ a ∈ W, a.1 ∈ T.oldLetters) (basedW : PathChain T.letterPath 1 W)
    (member : f.decoder ∈ T.decoders f.shore) (flags : ∀ l ∈ f.links, l.2.2.2 = true)
    (chain : ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand f.shore) f.leg f.links)
    (oldInput : ∀ a ∈ macroWord m f.input, a.1 ∈ T.oldLetters) :
    macroDenote T.alphabet m =
        macroDenote T.alphabet (T.slideBeforePlane m s f ℓA nA rB y₁ y₂ ym hin hmid hout bin bout b₀ g others) ∧
      (T.slideBeforePlane m s f ℓA nA rB y₁ y₂ ym hin hmid hout bin bout b₀ g others).WellFormed := by
  set R := T.slideBeforeOldPlane s f ℓA nA rB y₁ y₂ hmid hout bin bout others with hR
  set R' := T.slideNewNodesPlane s f ℓA nA rB y₁ y₂ ym hin hout bin bout b₀ g others with hR'
  set I := nA :: rB :: ℓA :: hmid :: linkLegs f.leg f.links with hI
  set fr := slideFresh m f nA rB ℓA ym y₂ b₀ hmid g with hfr
  set legs := linkLegs f.leg f.links with hlegs
  have names : fr.map Prod.fst = nA :: rB :: ℓA :: ym :: b₀ :: (legs ++ [g]) := by
    rw [hfr,slideFresh_names,linkLegs_append_single]
  set Bd := others ++ (y₁ :: y₂ :: bin :: bout :: hin :: hout :: leafOld f) with hBd
  have sub' := fun (l' : List ℕ) (h : ∀ x, l'.count x ≤ (nA :: rB :: ℓA :: y₁ :: y₂ :: ym :: hout :: bin :: bout ::
      b₀ :: g :: hin :: hmid :: f.input :: (legs ++ chainYs f.links)).count x) => nodup_of_count_le nd h
  have leafOldEq : leafOld f = f.input :: chainYs f.links := rfl
  have oCnt : ∀ x, x ∈ nA :: rB :: ℓA :: y₁ :: y₂ :: ym :: hout :: bin :: bout :: b₀ :: g :: hin :: hmid ::
      f.input :: (legs ++ chainYs f.links) → others.count x = 0 := fun x hx =>
    List.count_eq_zero_of_not_mem fun h => othersOut x h hx
  have portsR : (portList R).Perm (I ++ (I ++ Bd)) := by
    have lp := List.perm_iff_count.mp (leafNodes_portList T f)
    rw [List.perm_iff_count]; intro x
    have c := lp x
    rw [hR,slideBeforeOldPlane,portList_cons,portList_cons,portList_cons,portList_append]
    simp only [ports_copyNode,stripNode,cornerNode,List.map_cons,List.map_nil,portList,List.flatMap_cons,
      List.flatMap_nil,List.append_nil,List.count_append,List.count_cons,List.count_nil,fin,fout,hI,hBd,
      leafOldEq,hlegs] at c ⊢
    omega
  have lfp : FringeLeaf.nodes T (slideLeaf f ym y₂ g b₀ bout) = FringeLeaf.nodes T (slideLeaf f ym y₂ g b₀ bout) := rfl
  have portsR' : (portList R').Perm (fr.map Prod.fst ++ (fr.map Prod.fst ++ Bd)) := by
    rw [List.perm_iff_count]; intro x
    have c : (portList (FringeLeaf.nodes T (slideLeaf f ym y₂ g b₀ bout))).count x =
        (b₀ :: bout :: (legs ++ [g] ++ (legs ++ [g] ++ (leafOld f ++ [ym,y₂])))).count x := by
      rw [List.perm_iff_count.mp (leafNodes_portList T _) x,leafOld_slideLeaf]
      show List.count x (b₀ :: bout :: (linkLegs f.leg (f.links ++ [(ym,y₂,g,true)]) ++
        (linkLegs f.leg (f.links ++ [(ym,y₂,g,true)]) ++ (leafOld f ++ [ym,y₂])))) = _
      rw [linkLegs_append_single]
    rw [names,hR',slideNewNodesPlane,portList_cons,portList_cons,portList_cons,portList_cons]
    simp only [List.count_append]
    rw [c]
    simp only [ports_copyNode,stripNode,cornerNode,List.map_cons,List.map_nil,List.count_append,List.count_cons,
      List.count_nil,hBd,leafOldEq]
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
        rcases hx with h | h | h | h | h <;> simp [h])
    · have nd₂ := sub' (y₁ :: y₂ :: bin :: bout :: hin :: hout :: f.input :: chainYs f.links ++ I)
        (fun z => by simp only [hI,List.count_cons,List.count_append,List.count_nil]; omega)
      exact List.disjoint_of_nodup_append nd₂ hb hx
  have FBd : ∀ x ∈ fr.map Prod.fst, x ∉ Bd := by
    rw [names]
    intro x hx hb
    rcases List.mem_append.mp hb with hb | hb
    · exact othersOut x hb (by
        simp only [List.mem_cons,List.mem_append,List.mem_singleton] at hx ⊢
        (first | (clear * -; tauto) | tauto))
    · have nd₂ := sub' (y₁ :: y₂ :: bin :: bout :: hin :: hout :: f.input :: chainYs f.links ++
          (nA :: rB :: ℓA :: ym :: b₀ :: (legs ++ [g])))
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
    rcases he with h | h | h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact absurd (h ▸ hm) ymNew
    · exact absurd (h ▸ hm) b₀New
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    · exact absurd (h ▸ hm) gNew
  have legMem : f.leg ∈ legs := head_mem_linkLegs f.leg f.links
  have inILegs : ∀ e ∈ legs, e ∈ I := fun e he =>
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he)))
  have addresses : ∀ r ∈ fr, r.2 < m.1.length := by
    intro r hr
    simp only [hfr,slideFresh,List.mem_append,List.mem_cons,List.mem_singleton,List.mem_map,
      List.not_mem_nil,or_false] at hr
    have inI : ∀ x ∈ I, m.address x < m.1.length := fun x hx => m.address_lt wf x (inR x (Or.inl hx))
    rcases hr with ((h | h | h | h | h) | ⟨e,he,h⟩) | h <;> subst h
    · exact inI nA (by simp [hI])
    · exact inI rB (by simp [hI])
    · exact inI ℓA (by simp [hI])
    · exact m.address_lt wf y₂ (inR _ (Or.inr (by simp [hBd])))
    · exact inI hmid (by simp [hI])
    · exact inI e (inILegs e he)
    · exact inI f.leg (inILegs _ legMem)
  have inl : ∀ v ∈ R', ∃ l, v.1 = .inl l := by
    intro v hv
    simp only [hR',slideNewNodesPlane,FringeLeaf.nodes,List.mem_cons,List.mem_append,List.mem_singleton,
      List.not_mem_nil,or_false] at hv
    rcases hv with h | h | h | h | h | hv | h
    · exact ⟨_,by rw [h]; rfl⟩
    · exact ⟨_,by rw [h]; rfl⟩
    · exact ⟨_,by rw [h]; rfl⟩
    · exact ⟨_,by rw [h]; rfl⟩
    · exact ⟨_,by rw [h]; rfl⟩
    · exact ⟨_,linkNodes_label _ _ _ v hv⟩
    · exact ⟨_,by rw [h]; rfl⟩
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
  set m₀ := m.replaceRegion R R' I fr with hm₀
  have val : macroDenote T.alphabet m = macroDenote T.alphabet m₀ := by
    rw [← one_mul (macroDenote T.alphabet m₀)]
    refine macroDenote_replaceRegion T.alphabet m R R' I fr 1 sub wf.names (fun x hx => inR x (Or.inl hx)) ndI
      freshOut ndF
      (fun v hv p hp => ⟨wf.ports v ((eraseAll_append_perm m.2.2 R sub).subset (List.mem_append_left _ hv)) p hp,
        fun h => eraseAll_away m wf R sub p.1 (twice p.1 h) v hv (List.mem_map_of_mem hp)⟩)
      (fun v hv recipe hr => wf.recipes v ((eraseAll_append_perm m.2.2 R sub).subset (List.mem_append_left _ hv))
        recipe hr) ?_
    intro c valid
    rw [one_mul]
    have dist := sub' [ym,b₀,g] fun x => by simp only [List.count_cons,List.count_append,List.count_nil]; omega
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at dist
    obtain ⟨⟨yb,yg⟩,bg,-⟩ := dist
    set W' : ℕ → Word := fun e => if e = ym then macroWord m y₂ else if e = b₀ then macroWord m hmid else
      if e = g then macroWord m f.leg else macroWord m e with hW'
    have W'old : ∀ e ∈ m.2.1.map Prod.fst, W' e = macroWord m e := fun e he => by
      have h1 : e ≠ ym := fun h => ymNew (h ▸ he)
      have h2 : e ≠ b₀ := fun h => b₀New (h ▸ he)
      have h3 : e ≠ g := fun h => gNew (h ▸ he)
      simp [hW',h1,h2,h3]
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
    have right : regionValue T.alphabet m.1 (macroWord m₀) (fr.map Prod.fst) R' c =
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
        simp only [hfr,slideFresh,List.mem_append,List.mem_cons,List.mem_singleton,List.mem_map,Prod.mk.injEq,
          List.not_mem_nil,or_false] at hmem
        rcases hmem with ((⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) | ⟨x,hx,rfl,rfl⟩) | ⟨rfl,rfl⟩
        · exact W'I e' (by simp [hI])
        · exact W'I e' (by simp [hI])
        · exact W'I e' (by simp [hI])
        · simp only [hW',↓reduceIte]; rfl
        · simp only [hW',Ne.symm yb,↓reduceIte]; rfl
        · exact W'I x (inILegs x hx)
        · simp only [hW',Ne.symm yg,Ne.symm bg,↓reduceIte]; rfl
      · rw [macroWord_replaceRegion m R R' I fr e (fun h => IBd e h he') (fun h => FBd e h he')]
        exact W'B e he'
    rw [left,right,names,show legs ++ [g] = linkLegs f.leg (f.links ++ [(ym,y₂,g,true)]) from
      (linkLegs_append_single ym y₂ g true f.leg f.links).symm]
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
    have mem : ∀ e ∈ [hin,hout,bin,bout,y₁,y₂], e ∈ Bd := fun e he => by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hBd]
    exact T.slide_region_beforePlane s m.1 W' f hs ℓA nA rB y₁ y₂ ym hin hmid hout bin bout b₀ g W others fin fout nd
      (fun o ho h => othersOut o ho (by
        simp only [List.mem_cons] at h
        rcases h with h | h | h | h | h
        · simp [h]
        · simp [h]
        · simp [h]
        · simp [h]
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ h))))))))))))))))
      ((W'I _ (by simp [hI])).trans wℓ) ((W'I _ (by simp [hI])).trans wn) ((W'I _ (by simp [hI])).trans wr)
      (by simp only [hW',Ne.symm yg,Ne.symm bg,↓reduceIte]; rw [chain.1 f.leg legMem,hs])
      ((W'B _ (mem hin (by simp))).trans whin) ((W'I _ (by simp [hI])).trans whmid)
      ((W'B _ (mem hout (by simp))).trans whout) ((W'B _ (mem bin (by simp))).trans wbin)
      (by simp only [hW',Ne.symm yb,↓reduceIte]; exact whmid) ((W'B _ (mem bout (by simp))).trans wbout)
      ((W'B _ (mem y₁ (by simp))).trans wy₁) ((W'B _ (mem y₂ (by simp))).trans wy₂)
      (by simp only [hW',↓reduceIte]; exact wy₂) oldW basedW c good'
      (vB _ (mem hin (by simp))) (vB _ (mem hout (by simp))) (vB _ (mem bin (by simp))) (vB _ (mem bout (by simp)))
      (by have := vB _ (mem y₁ (by simp)); rwa [W'B _ (mem y₁ (by simp)),wy₁] at this)
      (by have := vB _ (mem y₂ (by simp)); rwa [W'B _ (mem y₂ (by simp)),wy₂] at this)
  exact ⟨val.trans (macroDenote_rename T.alphabet (Equiv.swap b₀ bout).injective m₀).symm,
    Macro.wellFormed_rename m₀ wf₀ _ (Equiv.swap b₀ bout).injective⟩

/-- **The plane slide of a leaf after the corner of `A` to before the corner of `B`, on the drawing: value and
well-formedness** (Lemma 14.9, `slide_region_afterPlane`). -/
theorem macroDenote_slideAfterPlane (m : Macro) (wf : m.WellFormed) (s : Bool) (f : FringeLeaf) (hs : f.shore = s)
    (ℓA nA rB y₁ y₂ ym hin hmid hout bin bout b₀ g : ℕ) (W : Word) (others : List ℕ)
    (sub : (T.slideAfterOld s f ℓA nA rB y₁ y₂ hin hmid bin bout others).Subperm m.2.2)
    (fin : f.hostIn = hmid) (fout : f.hostOut = hout)
    (nd : (nA :: rB :: ℓA :: y₁ :: y₂ :: ym :: hout :: bin :: bout :: b₀ :: g :: hin :: hmid :: f.input ::
      (linkLegs f.leg f.links ++ chainYs f.links)).Nodup)
    (othersOut : ∀ o ∈ others, o ∉ nA :: rB :: ℓA :: y₁ :: y₂ :: ym :: hout :: bin :: bout :: b₀ :: g :: hin :: hmid ::
      f.input :: (linkLegs f.leg f.links ++ chainYs f.links))
    (ymNew : ym ∉ m.2.1.map Prod.fst) (b₀New : b₀ ∉ m.2.1.map Prod.fst) (gNew : g ∉ m.2.1.map Prod.fst)
    (wℓ : macroWord m ℓA = [(T.L.strand s,false)]) (wn : macroWord m nA = [(T.L.strand s,false)])
    (wr : macroWord m rB = [(T.L.strand s,false)])
    (whin : macroWord m hin = [(T.L.host,false)]) (whmid : macroWord m hmid = [(T.L.host,false)])
    (whout : macroWord m hout = [(T.L.host,false)]) (wbin : macroWord m bin = [(T.L.host,false)])
    (wbout : macroWord m bout = [(T.L.host,false)])
    (wy₁ : macroWord m y₁ = W) (wy₂ : macroWord m y₂ = W)
    (oldW : ∀ a ∈ W, a.1 ∈ T.oldLetters) (basedW : PathChain T.letterPath 1 W)
    (member : f.decoder ∈ T.decoders f.shore) (flags : ∀ l ∈ f.links, l.2.2.2 = true)
    (chain : ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand f.shore) f.leg f.links)
    (oldInput : ∀ a ∈ macroWord m f.input, a.1 ∈ T.oldLetters) :
    macroDenote T.alphabet m =
        macroDenote T.alphabet (T.slideAfterPlane m s f ℓA nA rB y₁ y₂ ym hin hmid hout bin bout b₀ g others) ∧
      (T.slideAfterPlane m s f ℓA nA rB y₁ y₂ ym hin hmid hout bin bout b₀ g others).WellFormed := by
  set R := T.slideAfterOld s f ℓA nA rB y₁ y₂ hin hmid bin bout others with hR
  set R' := T.slideNewNodesAfterPlane s f ℓA nA rB y₁ y₂ ym hin hout bin bout b₀ g others with hR'
  set I := nA :: rB :: ℓA :: hmid :: linkLegs f.leg f.links with hI
  set fr := slideFresh m f nA rB ℓA ym y₁ b₀ hmid g with hfr
  set legs := linkLegs f.leg f.links with hlegs
  have names : fr.map Prod.fst = nA :: rB :: ℓA :: ym :: b₀ :: (legs ++ [g]) := by
    rw [hfr,slideFresh_names,linkLegs_append_single]
  set Bd := others ++ (y₁ :: y₂ :: bin :: bout :: hin :: hout :: leafOld f) with hBd
  have sub' := fun (l' : List ℕ) (h : ∀ x, l'.count x ≤ (nA :: rB :: ℓA :: y₁ :: y₂ :: ym :: hout :: bin :: bout ::
      b₀ :: g :: hin :: hmid :: f.input :: (legs ++ chainYs f.links)).count x) => nodup_of_count_le nd h
  have leafOldEq : leafOld f = f.input :: chainYs f.links := rfl
  have oCnt : ∀ x, x ∈ nA :: rB :: ℓA :: y₁ :: y₂ :: ym :: hout :: bin :: bout :: b₀ :: g :: hin :: hmid ::
      f.input :: (legs ++ chainYs f.links) → others.count x = 0 := fun x hx =>
    List.count_eq_zero_of_not_mem fun h => othersOut x h hx
  have portsR : (portList R).Perm (I ++ (I ++ Bd)) := by
    have lp := List.perm_iff_count.mp (leafNodes_portList T f)
    rw [List.perm_iff_count]; intro x
    have c := lp x
    rw [hR,slideAfterOld,portList_cons,portList_cons,portList_cons,portList_cons]
    simp only [ports_copyNode,stripNode,cornerNode,List.map_cons,List.map_nil,portList,List.flatMap_cons,
      List.flatMap_nil,List.append_nil,List.count_append,List.count_cons,List.count_nil,fin,fout,hI,hBd,
      leafOldEq,hlegs] at c ⊢
    omega
  have portsR' : (portList R').Perm (fr.map Prod.fst ++ (fr.map Prod.fst ++ Bd)) := by
    rw [List.perm_iff_count]; intro x
    have c : (portList (FringeLeaf.nodes T (slideLeafBefore f y₁ ym g bin b₀))).count x =
        (bin :: b₀ :: (legs ++ [g] ++ (legs ++ [g] ++ (leafOld f ++ [y₁,ym])))).count x := by
      rw [List.perm_iff_count.mp (leafNodes_portList T _) x,leafOld_slideLeafBefore]
      show List.count x (bin :: b₀ :: (linkLegs f.leg (f.links ++ [(y₁,ym,g,true)]) ++
        (linkLegs f.leg (f.links ++ [(y₁,ym,g,true)]) ++ (leafOld f ++ [y₁,ym])))) = _
      rw [linkLegs_append_single]
    rw [names,hR',slideNewNodesAfterPlane,portList_cons,portList_cons,portList_cons,portList_append]
    simp only [List.count_append]
    rw [c]
    simp only [ports_copyNode,stripNode,cornerNode,portList,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      List.map_cons,List.map_nil,List.count_append,List.count_cons,List.count_nil,hBd,leafOldEq]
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
        rcases hx with h | h | h | h | h <;> simp [h])
    · have nd₂ := sub' (y₁ :: y₂ :: bin :: bout :: hin :: hout :: f.input :: chainYs f.links ++ I)
        (fun z => by simp only [hI,List.count_cons,List.count_append,List.count_nil]; omega)
      exact List.disjoint_of_nodup_append nd₂ hb hx
  have FBd : ∀ x ∈ fr.map Prod.fst, x ∉ Bd := by
    rw [names]
    intro x hx hb
    rcases List.mem_append.mp hb with hb | hb
    · exact othersOut x hb (by
        simp only [List.mem_cons,List.mem_append,List.mem_singleton] at hx ⊢
        (first | (clear * -; tauto) | tauto))
    · have nd₂ := sub' (y₁ :: y₂ :: bin :: bout :: hin :: hout :: f.input :: chainYs f.links ++
          (nA :: rB :: ℓA :: ym :: b₀ :: (legs ++ [g])))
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
    rcases he with h | h | h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact absurd (h ▸ hm) ymNew
    · exact absurd (h ▸ hm) b₀New
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    · exact absurd (h ▸ hm) gNew
  have legMem : f.leg ∈ legs := head_mem_linkLegs f.leg f.links
  have inILegs : ∀ e ∈ legs, e ∈ I := fun e he =>
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he)))
  have addresses : ∀ r ∈ fr, r.2 < m.1.length := by
    intro r hr
    simp only [hfr,slideFresh,List.mem_append,List.mem_cons,List.mem_singleton,List.mem_map,
      List.not_mem_nil,or_false] at hr
    have inI : ∀ x ∈ I, m.address x < m.1.length := fun x hx => m.address_lt wf x (inR x (Or.inl hx))
    rcases hr with ((h | h | h | h | h) | ⟨e,he,h⟩) | h <;> subst h
    · exact inI nA (by simp [hI])
    · exact inI rB (by simp [hI])
    · exact inI ℓA (by simp [hI])
    · exact m.address_lt wf y₁ (inR _ (Or.inr (by simp [hBd])))
    · exact inI hmid (by simp [hI])
    · exact inI e (inILegs e he)
    · exact inI f.leg (inILegs _ legMem)
  have inl : ∀ v ∈ R', ∃ l, v.1 = .inl l := by
    intro v hv
    simp only [hR',slideNewNodesAfterPlane,FringeLeaf.nodes,List.mem_cons,List.mem_append,List.mem_singleton,
      List.not_mem_nil,or_false] at hv
    rcases hv with h | h | h | hv
    · exact ⟨_,by rw [h]; rfl⟩
    · exact ⟨_,by rw [h]; rfl⟩
    · exact ⟨_,by rw [h]; rfl⟩
    · rcases hv with (h | hv | h) | h
      · exact ⟨_,by rw [h]; rfl⟩
      · exact ⟨_,linkNodes_label _ _ _ v hv⟩
      · exact ⟨_,by rw [h]; rfl⟩
      · exact ⟨_,by rw [h]; rfl⟩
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
  set m₀ := m.replaceRegion R R' I fr with hm₀
  have val : macroDenote T.alphabet m = macroDenote T.alphabet m₀ := by
    rw [← one_mul (macroDenote T.alphabet m₀)]
    refine macroDenote_replaceRegion T.alphabet m R R' I fr 1 sub wf.names (fun x hx => inR x (Or.inl hx)) ndI
      freshOut ndF
      (fun v hv p hp => ⟨wf.ports v ((eraseAll_append_perm m.2.2 R sub).subset (List.mem_append_left _ hv)) p hp,
        fun h => eraseAll_away m wf R sub p.1 (twice p.1 h) v hv (List.mem_map_of_mem hp)⟩)
      (fun v hv recipe hr => wf.recipes v ((eraseAll_append_perm m.2.2 R sub).subset (List.mem_append_left _ hv))
        recipe hr) ?_
    intro c valid
    rw [one_mul]
    have dist := sub' [ym,b₀,g] fun x => by simp only [List.count_cons,List.count_append,List.count_nil]; omega
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at dist
    obtain ⟨⟨yb,yg⟩,bg,-⟩ := dist
    set W' : ℕ → Word := fun e => if e = ym then macroWord m y₁ else if e = b₀ then macroWord m hmid else
      if e = g then macroWord m f.leg else macroWord m e with hW'
    have W'old : ∀ e ∈ m.2.1.map Prod.fst, W' e = macroWord m e := fun e he => by
      have h1 : e ≠ ym := fun h => ymNew (h ▸ he)
      have h2 : e ≠ b₀ := fun h => b₀New (h ▸ he)
      have h3 : e ≠ g := fun h => gNew (h ▸ he)
      simp [hW',h1,h2,h3]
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
    have right : regionValue T.alphabet m.1 (macroWord m₀) (fr.map Prod.fst) R' c =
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
        simp only [hfr,slideFresh,List.mem_append,List.mem_cons,List.mem_singleton,List.mem_map,Prod.mk.injEq,
          List.not_mem_nil,or_false] at hmem
        rcases hmem with ((⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) | ⟨x,hx,rfl,rfl⟩) | ⟨rfl,rfl⟩
        · exact W'I e' (by simp [hI])
        · exact W'I e' (by simp [hI])
        · exact W'I e' (by simp [hI])
        · simp only [hW',↓reduceIte]; rfl
        · simp only [hW',Ne.symm yb,↓reduceIte]; rfl
        · exact W'I x (inILegs x hx)
        · simp only [hW',Ne.symm yg,Ne.symm bg,↓reduceIte]; rfl
      · rw [macroWord_replaceRegion m R R' I fr e (fun h => IBd e h he') (fun h => FBd e h he')]
        exact W'B e he'
    rw [left,right,names,show legs ++ [g] = linkLegs f.leg (f.links ++ [(y₁,ym,g,true)]) from
      (linkLegs_append_single y₁ ym g true f.leg f.links).symm]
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
    have mem : ∀ e ∈ [hin,hout,bin,bout,y₁,y₂], e ∈ Bd := fun e he => by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hBd]
    exact T.slide_region_afterPlane s m.1 W' f hs ℓA nA rB y₁ y₂ ym hin hmid hout bin bout b₀ g W others fin fout nd
      (fun o ho h => othersOut o ho (by
        simp only [List.mem_cons] at h
        rcases h with h | h | h | h | h
        · simp [h]
        · simp [h]
        · simp [h]
        · simp [h]
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ h))))))))))))))))
      ((W'I _ (by simp [hI])).trans wℓ) ((W'I _ (by simp [hI])).trans wn) ((W'I _ (by simp [hI])).trans wr)
      (by simp only [hW',Ne.symm yg,Ne.symm bg,↓reduceIte]; rw [chain.1 f.leg legMem,hs])
      ((W'B _ (mem hin (by simp))).trans whin) ((W'I _ (by simp [hI])).trans whmid)
      ((W'B _ (mem hout (by simp))).trans whout) ((W'B _ (mem bin (by simp))).trans wbin)
      (by simp only [hW',Ne.symm yb,↓reduceIte]; exact whmid) ((W'B _ (mem bout (by simp))).trans wbout)
      ((W'B _ (mem y₁ (by simp))).trans wy₁) ((W'B _ (mem y₂ (by simp))).trans wy₂)
      (by simp only [hW',↓reduceIte]; exact wy₁) oldW basedW c good'
      (vB _ (mem hin (by simp))) (vB _ (mem hout (by simp))) (vB _ (mem bin (by simp))) (vB _ (mem bout (by simp)))
      (by have := vB _ (mem y₁ (by simp)); rwa [W'B _ (mem y₁ (by simp)),wy₁] at this)
      (by have := vB _ (mem y₂ (by simp)); rwa [W'B _ (mem y₂ (by simp)),wy₂] at this)
  exact ⟨val.trans (macroDenote_rename T.alphabet (Equiv.swap b₀ bin).injective m₀).symm,
    Macro.wellFormed_rename m₀ wf₀ _ (Equiv.swap b₀ bin).injective⟩

end ReplayTable

end SymPlGH.Record.Direct
