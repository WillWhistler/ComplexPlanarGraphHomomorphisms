module

public import SymPlGH.Even.Direct.Degree.DegreeTwo
public import SymPlGH.Even.Direct.HostLaws
public import SymPlGH.Even.Direct.DualWordPath

/-!
# Fringe leaves as host matrices

See Section 14. The corner coupon of a
shore at a colour is a host matrix (`P_x` on the shore L, `Q_y` on the shore R). A strip of an old
word `W` on the leg of a corner, read from the far side of the leg, is the host passage of `W`
applied to the corner: `Σ_{t'} h^W_{t' t}(y, y') C_{t'} = Γ^W_{y y'}(C_t)` (the regular reads of the
host passage, Lemma 14.7; the strip reads its leg in on the side of the decoder, its wire enters at its `Y out`
and leaves at its `Y in`, Theorem 14.1). So a corner with a chain of strips on its leg, summed over the colours of
the leg ribbons beyond its first, is the composite host passage of the words of the chain applied
to the corner at the colour of the first leg ribbon (`chain_region`).

* `ReplayTable.cornerMat`: the corner of a shore at a colour as a host matrix.
* `ReplayTable.sum_strip_cornerMat`: one strip read into a corner is a host passage.
* `ReplayTable.chainOp`: the composite host passage of a chain of strips.
* `ReplayTable.chain_region`: a chain of strips ending at a corner is the composite host passage of
  the corner.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.CopyPartition
open scoped BigOperators

/-- The legs of a link chain are the previous leg followed by the rest. -/
theorem linkLegs_eq_cons_tail (prev : ℕ) : ∀ links : List StripLink,
    linkLegs prev links = prev :: (linkLegs prev links).tail
  | [] => rfl
  | (_,_,_,_) :: _ => rfl

/-- The host ribbons read along a host path carry the word of its start when the leaves write it. -/
theorem hostPath_hostIn_word (word : ℕ → Word) (w : Word) (finish : ℕ) :
    ∀ (fs : List FringeLeaf) (start : ℕ), HostPath start fs finish → word start = w →
      (∀ f ∈ fs, word f.hostOut = w) → ∀ f ∈ fs, word f.hostIn = w := by
  intro fs
  induction fs with
  | nil => intro _ _ _ _ f hf; exact absurd hf List.not_mem_nil
  | cons g gs ih =>
      intro start path hs outs f hf
      obtain ⟨hg,rest⟩ := path
      rcases List.mem_cons.mp hf with rfl | hf
      · rw [hg]; exact hs
      · exact ih g.hostOut rest (outs g List.mem_cons_self) (fun f' hf' => outs f' (List.mem_cons_of_mem _ hf')) f hf

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- The corner coupon of the shore `s` at the colour `t` as a host matrix. -/
def cornerMat (s : Bool) (t : ℕ) : Matrix (Fin T.q) (Fin T.q) K :=
  fun a b => if s then cornerQEntry T.H [t,a.val,b.val] else cornerPEntry [t,a.val,b.val]

/-- The corner matrix on the unflipped side is `Pm`. -/
theorem cornerMat_false (x : Fin T.q) : T.cornerMat false x.val = T.Pm x := by
  ext a b
  simp only [cornerMat,Bool.false_eq_true,↓reduceIte,cornerPEntry,checkerboardRowProjection_apply]
  by_cases ha : a = x <;> by_cases hb : b = x
  · subst ha; subst hb; simp
  · subst ha
    have : b.val ≠ a.val := fun h => hb (Fin.ext h)
    simp [hb,this]
  · have : a.val ≠ x.val := fun h => ha (Fin.ext h)
    simp [ha,this]
  · have : a.val ≠ x.val := fun h => ha (Fin.ext h)
    simp [ha,this]

/-- The corner matrix on the flipped side is `Qm`. -/
theorem cornerMat_true (y : Fin T.q) : T.cornerMat true y.val = T.Qm y := by
  ext a b
  simp only [cornerMat,↓reduceIte,cornerQEntry,checkerboardColumnProjection_apply,Fintype.card_fin,natEntry,
    a.isLt,b.isLt,y.isLt,and_self,↓reduceDIte]
  ring

/-- **A strip read into a corner is a host passage** (Lemma 14.7): `Σ_{t'} h^W_{t' t}(y', y) C_{t'} =
Γ^W_{y' y}(C_t)` for a word of old letters based at the source one. -/
theorem sum_strip_cornerMat (s : Bool) (W : Word) (old : ∀ a ∈ W, a.1 ∈ T.oldLetters)
    (based : PathChain T.letterPath 1 W) (y' y : List ℕ) (v' : Valid T.old.dim W y') (v : Valid T.old.dim W y)
    (t : ℕ) (ht : t < T.q) :
    ∑ t' : Fin T.q, wordBlock T.q (T.pass s) W t'.val t y' y • T.cornerMat s t'.val =
      T.hostBlock W y' y (T.cornerMat s t) := by
  cases s
  · rw [show T.cornerMat false t = T.Pm ⟨t,ht⟩ from T.cornerMat_false ⟨t,ht⟩,
      T.hostReadsP W old based y' y v' v ⟨t,ht⟩]
    simp only [T.cornerMat_false]
  · rw [show T.cornerMat true t = T.Qm ⟨t,ht⟩ from T.cornerMat_true ⟨t,ht⟩,
      T.hostReadsQ W old based y' y v' v ⟨t,ht⟩]
    simp only [T.cornerMat_true]

/-- **The composite host passage of a chain of strips** (Section 14): the host passages of the words
of the links, the link next to the root first. -/
def chainOp (word : ℕ → Word) (c : ℕ → List ℕ) :
    List StripLink → Matrix (Fin T.q) (Fin T.q) K →ₗ[K] Matrix (Fin T.q) (Fin T.q) K
  | [] => LinearMap.id
  | l :: rest => (chainOp word c rest).comp (T.hostBlock (word l.1) (c l.1) (c l.2.1))

/-- The chain operator depends only on the colouring of the `y`-names. -/
theorem chainOp_congr (word : ℕ → Word) (c c' : ℕ → List ℕ) :
    ∀ links : List StripLink, (∀ l ∈ links, c' l.1 = c l.1 ∧ c' l.2.1 = c l.2.1) →
      T.chainOp word c' links = T.chainOp word c links
  | [], _ => rfl
  | l :: rest, same => by
      simp only [chainOp]
      rw [chainOp_congr word c c' rest fun l' hl' => same l' (List.mem_cons_of_mem _ hl'),
        (same l List.mem_cons_self).1,(same l List.mem_cons_self).2]

/-- **A chain of strips ending at a corner** (Section 14): the chain of the shore `s` from the
leg ribbon `prev` at the colour `t`, each strip reading its leg in on the side of `prev`, followed by
the corner coupon `(linkEnd; hin → hout)`, summed over the leg ribbons after `prev`, is the entry
`(a, b)` of the composite host passage of the chain applied to the corner `C_t`. -/
theorem chain_region (s : Bool) (ws : WordProgram) (word : ℕ → Word) (hin hout a b : ℕ)
    (ha : a < T.q) (hb : b < T.q) :
    ∀ (links : List StripLink) (prev t : ℕ) (c : ℕ → List ℕ),
      (∀ l ∈ links, l.2.2.2 = true) →
      (hin :: hout :: (linkLegs prev links ++ links.flatMap fun l => [l.1,l.2.1])).Nodup →
      ChainWords word T.oldLetters T.letterPath (T.L.strand s) prev links →
      (∀ l ∈ links, Valid T.alphabet.dim (word l.1) (c l.1) ∧ Valid T.alphabet.dim (word l.1) (c l.2.1)) →
      c hin = [a] → c hout = [b] → c prev = [t] → t < T.q →
      regionValue T.alphabet ws word (linkLegs prev links).tail
          (linkNodes (T.strip s) prev links ++ [cornerNode (T.L.corner s) (linkEnd prev links) hin hout]) c =
        T.chainOp word c links (T.cornerMat s t) ⟨a,ha⟩ ⟨b,hb⟩ := by
  intro links
  induction links with
  | nil =>
      intro prev t c _ _ _ _ ca cb cp _
      simp only [linkLegs,List.tail_cons,linkNodes,linkEnd,List.nil_append,regionValue,sumCol,List.map_cons,
        List.map_nil,List.prod_cons,List.prod_nil,mul_one,vertexTensor_corner,cp,ca,cb,chainOp,LinearMap.id_apply,
        cornerMat,List.singleton_append,List.cons_append]
  | cons link rest ih =>
      obtain ⟨y₁,y₂,next,fr⟩ := link
      intro prev t c flags nd cw vl ca cb cp ht
      have frTrue : fr = true := flags _ List.mem_cons_self
      subst frTrue
      set J := linkLegs next rest with hJ
      set F := rest.flatMap fun l => [l.1,l.2.1] with hF
      have ndList : (hin :: hout :: prev :: (J ++ y₁ :: y₂ :: F)).Nodup := by
        simpa [linkLegs,hJ,hF] using nd
      obtain ⟨inN,outN,prevN,ndJ⟩ : hin ∉ hout :: prev :: (J ++ y₁ :: y₂ :: F) ∧
          hout ∉ prev :: (J ++ y₁ :: y₂ :: F) ∧ prev ∉ J ++ y₁ :: y₂ :: F ∧ (J ++ y₁ :: y₂ :: F).Nodup := by
        simp only [List.nodup_cons] at ndList
        exact ⟨ndList.1,ndList.2.1,ndList.2.2.1,ndList.2.2.2⟩
      obtain ⟨Jnd,Ynd,dis⟩ := List.nodup_append.mp ndJ
      have nextJ : next ∈ J := head_mem_linkLegs next rest
      have y₁J : y₁ ∉ J := fun h => dis y₁ h y₁ List.mem_cons_self rfl
      have y₂J : y₂ ∉ J := fun h => dis y₂ h y₂ (List.mem_cons_of_mem _ List.mem_cons_self) rfl
      have ny₁ : next ≠ y₁ := fun h => y₁J (h ▸ nextJ)
      have ny₂ : next ≠ y₂ := fun h => y₂J (h ▸ nextJ)
      have pn : prev ≠ next := fun h => prevN (List.mem_append_left _ (h ▸ nextJ))
      have py₁ : prev ≠ y₁ := fun h => prevN (List.mem_append_right _ (h ▸ List.mem_cons_self))
      have py₂ : prev ≠ y₂ := fun h => prevN (List.mem_append_right _ (h ▸ List.mem_cons_of_mem _ List.mem_cons_self))
      have y₁₂ : y₁ ≠ y₂ := fun h => (List.nodup_cons.mp Ynd).1 (h ▸ List.mem_cons_self)
      have inNext : hin ≠ next := fun h => inN (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_append_left _ (h ▸ nextJ))))
      have outNext : hout ≠ next := fun h => outN (List.mem_cons_of_mem _ (List.mem_append_left _ (h ▸ nextJ)))
      have ndIH : (hin :: hout :: (J ++ F)).Nodup :=
        ndList.sublist ((((List.Sublist.append (List.Sublist.refl J)
          (((List.Sublist.refl F).cons y₂).cons y₁)).cons prev).cons_cons hout).cons_cons hin)
      have cwRest : ChainWords word T.oldLetters T.letterPath (T.L.strand s) next rest :=
        ⟨fun e he => cw.1 e (List.mem_cons_of_mem _ he),fun l hl => cw.2 l (List.mem_cons_of_mem _ hl)⟩
      have wp : word prev = [(T.L.strand s,false)] := cw.1 prev List.mem_cons_self
      have wn : word next = [(T.L.strand s,false)] := cw.1 next (List.mem_cons_of_mem _ nextJ)
      obtain ⟨w₂,oldY,based⟩ := cw.2 (y₁,y₂,next,true) List.mem_cons_self
      obtain ⟨v₁,v₂⟩ := vl (y₁,y₂,next,true) List.mem_cons_self
      have hJc : J = next :: J.tail := hJ.trans (linkLegs_eq_cons_tail next rest)
      have tailJ : ∀ e ∈ J.tail, e ∈ J := fun e he => List.mem_of_mem_tail he
      have stripAway : ∀ e ∈ J.tail, e ∉ (stripNode (T.strip s) prev y₁ y₂ next).2.map Prod.fst := by
        intro e he hp
        have eJ := tailJ e he
        have nextNot : next ∉ J.tail := (List.nodup_cons.mp (hJc ▸ Jnd)).1
        simp only [stripNode,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl
        · exact prevN (List.mem_append_left _ eJ)
        · exact y₁J eJ
        · exact nextNot he
        · exact y₂J eJ
      rw [show linkLegs prev ((y₁,y₂,next,true) :: rest) = prev :: J from rfl,List.tail_cons,hJc]
      unfold regionValue
      rw [sumCol_cons_single T.alphabet.dim word next (T.L.strand s) wn]
      have each : ∀ i : Fin (T.alphabet.dim (T.L.strand s)),
          sumCol T.alphabet.dim word J.tail
            (fun c' => ((linkNodes (T.strip s) prev ((y₁,y₂,next,true) :: rest) ++
              [cornerNode (T.L.corner s) (linkEnd prev ((y₁,y₂,next,true) :: rest)) hin hout]).map
                (vertexTensor T.alphabet ws word c')).prod) (Function.update c next [i.val]) =
            wordBlock T.q (T.pass s) (word y₁) i.val t (c y₁) (c y₂) *
              T.chainOp word c rest (T.cornerMat s i.val) ⟨a,ha⟩ ⟨b,hb⟩ := by
        intro i
        have hi : i.val < T.q := (T.dim_strand s) ▸ i.isLt
        simp only [linkNodes,↓reduceIte,linkEnd,List.cons_append,List.map_cons,List.prod_cons]
        rw [sumCol_mul_left T.alphabet.dim word J.tail _ _
          (fun c' e l he => vertexTensor_update T.alphabet ws word c' _ e l (stripAway e he))]
        have strip := vertexTensor_strip T ws word (Function.update c next [i.val]) s prev y₁ y₂ next (word y₁)
          t i.val (c y₁) (c y₂) wp wn rfl w₂ (by rw [Function.update_of_ne pn]; exact cp)
          (Function.update_self ..) (Function.update_of_ne (Ne.symm ny₁) ..)
          (Function.update_of_ne (Ne.symm ny₂) ..) (valid_length v₁) (valid_length v₂)
        rw [strip]
        congr 1
        have step := ih next i.val (Function.update c next [i.val]) (fun l hl => flags l (List.mem_cons_of_mem _ hl))
          ndIH cwRest
          (fun l hl => by
            have hy : l.1 ≠ next ∧ l.2.1 ≠ next := by
              constructor <;> intro h <;> refine dis next nextJ next ?_ rfl <;>
                refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨l,hl,?_⟩)) <;>
                simp [h]
            rw [Function.update_of_ne hy.1,Function.update_of_ne hy.2]
            exact vl l (List.mem_cons_of_mem _ hl))
          (by rw [Function.update_of_ne inNext]; exact ca) (by rw [Function.update_of_ne outNext]; exact cb)
          (Function.update_self ..) hi
        unfold regionValue at step
        refine step.trans ?_
        rw [T.chainOp_congr word c (Function.update c next [i.val]) rest fun l hl => by
          have hy : l.1 ≠ next ∧ l.2.1 ≠ next := by
            constructor <;> intro h <;> refine dis next nextJ next ?_ rfl <;>
              refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨l,hl,?_⟩)) <;>
              simp [h]
          exact ⟨Function.update_of_ne hy.1 _ _,Function.update_of_ne hy.2 _ _⟩]
      simp only [each]
      have e := sum_dim_eq T (T.dim_strand s) (fun i => wordBlock T.q (T.pass s) (word y₁) i t (c y₁) (c y₂) *
        T.chainOp word c rest (T.cornerMat s i) ⟨a,ha⟩ ⟨b,hb⟩)
      beta_reduce at e
      rw [e]
      have read := T.sum_strip_cornerMat s (word y₁) oldY based (c y₁) (c y₂)
        (T.valid_old_dim oldY v₁) (T.valid_old_dim oldY v₂) t ht
      simp only [chainOp,LinearMap.comp_apply]
      rw [← read,map_sum,Matrix.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul,Matrix.smul_apply,smul_eq_mul]

/-- The host matrix of a bare decoder leaf: the decoder `l` of the shore `s` on its input ribbon `z`,
read at the colour of the corner coupon. -/
def decoderMat (s : Bool) (l : ℕ) (word : ℕ → Word) (z : ℕ) (c : ℕ → List ℕ) : Matrix (Fin T.q) (Fin T.q) K :=
  ∑ t : Fin T.q, T.old.coupon l [] (word z ++ [(T.L.strand s,false)]) (c z ++ [t.val]) [] • T.cornerMat s t.val

/-- The host matrix of a fringe leaf: its decoder read through the composite host passage of its leg
chain (Section 14). -/
def leafMat (word : ℕ → Word) (c : ℕ → List ℕ) (f : FringeLeaf) : Matrix (Fin T.q) (Fin T.q) K :=
  T.chainOp word c f.links (T.decoderMat f.shore f.decoder word f.input c)

/-- **A fringe leaf is its host matrix** (Section 14): the decoder, the chain of strips on its leg (each
reading its leg in on the side of the decoder) and the corner coupon, summed over the leg ribbons,
are the entry `(a, b)` of `leafMat` at the host ribbons `hostIn`, `hostOut`. -/
theorem leaf_region (ws : WordProgram) (word : ℕ → Word) (f : FringeLeaf) (member : f.decoder ∈ T.decoders f.shore)
    (a b : ℕ) (ha : a < T.q) (hb : b < T.q) (c : ℕ → List ℕ)
    (flags : ∀ l ∈ f.links, l.2.2.2 = true)
    (nd : (f.hostIn :: f.hostOut :: f.input :: (linkLegs f.leg f.links ++ f.links.flatMap fun l => [l.1,l.2.1])).Nodup)
    (cw : ChainWords word T.oldLetters T.letterPath (T.L.strand f.shore) f.leg f.links)
    (vl : ∀ l ∈ f.links, Valid T.alphabet.dim (word l.1) (c l.1) ∧ Valid T.alphabet.dim (word l.1) (c l.2.1))
    (ca : c f.hostIn = [a]) (cb : c f.hostOut = [b]) :
    regionValue T.alphabet ws word (linkLegs f.leg f.links) (FringeLeaf.nodes T f) c =
      T.leafMat word c f ⟨a,ha⟩ ⟨b,hb⟩ := by
  have ndList := nd
  simp only [List.nodup_cons,List.mem_cons,List.mem_append,not_or] at ndList
  obtain ⟨⟨inOut,inIn,inRest⟩,⟨outIn,outRest⟩,⟨zRest,rest⟩⟩ := ndList
  have legMem : f.leg ∈ linkLegs f.leg f.links := head_mem_linkLegs f.leg f.links
  have zLeg : f.input ≠ f.leg := fun h => zRest.1 (h ▸ legMem)
  have inLeg : f.hostIn ≠ f.leg := fun h => inRest.1 (h ▸ legMem)
  have outLeg : f.hostOut ≠ f.leg := fun h => outRest.1 (h ▸ legMem)
  have wl : word f.leg = [(T.L.strand f.shore,false)] := cw.1 f.leg legMem
  have ndChain : (f.hostIn :: f.hostOut :: (linkLegs f.leg f.links ++ f.links.flatMap fun l => [l.1,l.2.1])).Nodup :=
    nd.sublist (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.sublist_cons_self _ _)))
  have legsNd : (linkLegs f.leg f.links).Nodup :=
      (List.nodup_append.mp (List.nodup_cons.mp (List.nodup_cons.mp ndChain).2).2).1
  have tailAway : f.leg ∉ (linkLegs f.leg f.links).tail := by
    have := legsNd
    rw [linkLegs_eq_cons_tail f.leg f.links] at this
    exact (List.nodup_cons.mp this).1
  have decAway : ∀ e ∈ (linkLegs f.leg f.links).tail, e ∉ (decoderNode f.decoder f.input f.leg).2.map Prod.fst := by
    intro e he hp
    simp only [decoderNode,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl
    · exact zRest.1 (List.mem_of_mem_tail he)
    · exact tailAway he
  unfold regionValue
  rw [linkLegs_eq_cons_tail f.leg f.links,sumCol_cons_single T.alphabet.dim word f.leg (T.L.strand f.shore) wl]
  have each : ∀ t : Fin (T.alphabet.dim (T.L.strand f.shore)),
      sumCol T.alphabet.dim word (linkLegs f.leg f.links).tail
        (fun c' => ((FringeLeaf.nodes T f).map (vertexTensor T.alphabet ws word c')).prod)
            (Function.update c f.leg [t.val]) =
      T.old.coupon f.decoder [] (word f.input ++ [(T.L.strand f.shore,false)]) (c f.input ++ [t.val]) [] *
        T.chainOp word c f.links (T.cornerMat f.shore t.val) ⟨a,ha⟩ ⟨b,hb⟩ := by
    intro t
    have ht : t.val < T.q := (T.dim_strand f.shore) ▸ t.isLt
    simp only [FringeLeaf.nodes,List.map_cons,List.prod_cons]
    rw [sumCol_mul_left T.alphabet.dim word _ _ _
      (fun c' e l he => vertexTensor_update T.alphabet ws word c' _ e l (decAway e he))]
    rw [vertexTensor_decoder T member,Function.update_of_ne zLeg,Function.update_self,wl]
    congr 1
    have chain := T.chain_region f.shore ws word f.hostIn f.hostOut a b ha hb f.links f.leg t.val
      (Function.update c f.leg [t.val]) flags ndChain cw
      (fun l hl => by
        have hy : l.1 ≠ f.leg ∧ l.2.1 ≠ f.leg := by
          constructor <;> intro h <;>
            exact List.disjoint_of_nodup_append (List.nodup_cons.mp (List.nodup_cons.mp ndChain).2).2 legMem
              (List.mem_flatMap.mpr ⟨l,hl,by simp [h]⟩)
        rw [Function.update_of_ne hy.1,Function.update_of_ne hy.2]
        exact vl l hl)
      (by rw [Function.update_of_ne inLeg]; exact ca) (by rw [Function.update_of_ne outLeg]; exact cb)
      (Function.update_self ..) ht
    unfold regionValue at chain
    rw [chain,T.chainOp_congr word c (Function.update c f.leg [t.val]) f.links fun l hl => by
      have hy : l.1 ≠ f.leg ∧ l.2.1 ≠ f.leg := by
        constructor <;> intro h <;>
          exact List.disjoint_of_nodup_append (List.nodup_cons.mp (List.nodup_cons.mp ndChain).2).2 legMem
            (List.mem_flatMap.mpr ⟨l,hl,by simp [h]⟩)
      exact ⟨Function.update_of_ne hy.1 _ _,Function.update_of_ne hy.2 _ _⟩]
  simp only [each]
  have e := sum_dim_eq T (T.dim_strand f.shore) (fun t =>
    T.old.coupon f.decoder [] (word f.input ++ [(T.L.strand f.shore,false)]) (c f.input ++ [t]) [] *
      T.chainOp word c f.links (T.cornerMat f.shore t) ⟨a,ha⟩ ⟨b,hb⟩)
  beta_reduce at e
  rw [e]
  simp only [leafMat,decoderMat,map_sum,map_smul,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]

/-- The ribbons of a fringe leaf other than its host input: its host output, its decoder input, its
leg ribbons and the `Y` ribbons of its leg chain. -/
def leafRibbons (f : FringeLeaf) : List ℕ :=
  f.hostOut :: f.input :: (linkLegs f.leg f.links ++ f.links.flatMap fun l => [l.1,l.2.1])

/-- The old ribbons of a fringe leaf: its decoder input and the `Y` ribbons of its leg chain. -/
def leafOld (f : FringeLeaf) : List ℕ := f.input :: f.links.flatMap fun l => [l.1,l.2.1]

/-- Every old ribbon of a leaf is a leaf ribbon. -/
theorem leafOld_mem_ribbons (f : FringeLeaf) : ∀ e ∈ leafOld f, e ∈ leafRibbons f := by
  intro e he
  simp only [leafOld,List.mem_cons] at he
  simp only [leafRibbons,List.mem_cons,List.mem_append]
  rcases he with h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inr h))

/-- The `y`-names of a link of a leaf are leaf ribbons. -/
theorem link_mem_leafRibbons (f : FringeLeaf) (link : StripLink) (hl : link ∈ f.links) :
    link.1 ∈ leafRibbons f ∧ link.2.1 ∈ leafRibbons f := by
  constructor <;> simp only [leafRibbons,List.mem_cons,List.mem_append] <;> right <;> right <;> right <;>
    exact List.mem_flatMap.mpr ⟨link,hl,by simp⟩

/-- The internal ribbons of a host path through fringe leaves: the leg ribbons of every leaf and the
host ribbons between consecutive leaves. -/
def pathInternal : List FringeLeaf → List ℕ
  | [] => []
  | [f] => linkLegs f.leg f.links
  | f :: g :: rest => f.hostOut :: (linkLegs f.leg f.links ++ pathInternal (g :: rest))

/-- The internal ribbons of a path form a sublist of its leaf ribbons. -/
theorem pathInternal_sublist : ∀ fs : List FringeLeaf, (pathInternal fs).Sublist (fs.flatMap leafRibbons)
  | [] => List.Sublist.slnil
  | [f] => by
      simp only [pathInternal,List.flatMap_cons,List.flatMap_nil,List.append_nil,leafRibbons]
      exact ((List.sublist_append_left _ _).cons _).cons _
  | f :: g :: rest => by
      simp only [pathInternal,List.flatMap_cons,leafRibbons,List.cons_append]
      refine List.Sublist.cons_cons _ (List.Sublist.cons _ ?_)
      rw [List.append_assoc]
      refine List.Sublist.append (List.Sublist.refl _) ?_
      have := pathInternal_sublist (g :: rest)
      simp only [List.flatMap_cons] at this
      exact this.trans (List.sublist_append_right _ _)

/-- Every port of a node of a leaf is its host input or a leaf ribbon. -/
theorem leaf_ports {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (f : FringeLeaf) :
    ∀ v ∈ FringeLeaf.nodes T f, ∀ p ∈ v.2, p.1 ∈ f.hostIn :: leafRibbons f := by
  intro v hv p hp
  simp only [FringeLeaf.nodes,List.mem_cons,List.mem_append,List.mem_singleton] at hv
  simp only [leafRibbons,List.mem_cons,List.mem_append]
  rcases hv with rfl | hv | hv
  · simp only [decoderNode,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (head_mem_linkLegs _ _))))
  · rcases linkNodes_ports _ _ _ v hv p hp with h | h
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  · simp only [List.not_mem_nil,or_false] at hv
    subst hv
    simp only [cornerNode,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inl (linkEnd_mem _ _))))
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)

/-- Every port of a node of a host path is its start or a leaf ribbon. -/
theorem path_ports {K : Type} [Field K] [StarRing K] (T : ReplayTable K) :
    ∀ (fs : List FringeLeaf) (start finish : ℕ), HostPath start fs finish →
      ∀ v ∈ fs.flatMap (FringeLeaf.nodes T), ∀ p ∈ v.2, p.1 ∈ start :: fs.flatMap leafRibbons
  | [], _, _, _, v, hv, _, _ => absurd hv (by simp)
  | f :: rest, start, finish, path, v, hv, p, hp => by
      obtain ⟨hin,path'⟩ := path
      rcases List.mem_append.mp hv with hv | hv
      · have := leaf_ports T f v hv p hp
        rw [hin] at this
        simp only [List.mem_cons,List.flatMap_cons,List.mem_append] at this ⊢
        rcases this with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · have := path_ports T rest f.hostOut finish path' v hv p hp
        simp only [List.mem_cons,List.flatMap_cons,List.mem_append,leafRibbons] at this ⊢
        rcases this with h | h
        · exact Or.inr (Or.inl (Or.inl h))
        · exact Or.inr (Or.inr h)

/-- The conditions on a fringe leaf for its host matrix (`leaf_region`). -/
structure LeafGood (word : ℕ → Word) (c : ℕ → List ℕ) (f : FringeLeaf) : Prop where
  member : f.decoder ∈ T.decoders f.shore
  flags : ∀ l ∈ f.links, l.2.2.2 = true
  chain : ChainWords word T.oldLetters T.letterPath (T.L.strand f.shore) f.leg f.links
  valid : ∀ l ∈ f.links, Valid T.alphabet.dim (word l.1) (c l.1) ∧ Valid T.alphabet.dim (word l.1) (c l.2.1)
  oldInput : ∀ a ∈ word f.input, a.1 ∈ T.oldLetters

/-- A leaf stays good after updating the colouring. -/
theorem leafGood_update (word : ℕ → Word) (c : ℕ → List ℕ) (f : FringeLeaf) (e : ℕ) (l : List ℕ)
    (away : ∀ link ∈ f.links, link.1 ≠ e ∧ link.2.1 ≠ e) (good : T.LeafGood word c f) :
    T.LeafGood word (Function.update c e l) f :=
  ⟨good.member,good.flags,good.chain,fun link hl => by
    rw [Function.update_of_ne (away link hl).1,Function.update_of_ne (away link hl).2]
    exact good.valid link hl,good.oldInput⟩

/-- The leaf matrix depends on the colouring only through its values at the input and the link
    ribbons of the leaf. -/
theorem leafMat_congr (word : ℕ → Word) (c c' : ℕ → List ℕ) (f : FringeLeaf)
    (same : ∀ e ∈ f.input :: f.links.flatMap (fun l => [l.1,l.2.1]), c' e = c e) :
    T.leafMat word c' f = T.leafMat word c f := by
  unfold leafMat
  rw [T.chainOp_congr word c c' f.links fun l hl =>
      ⟨same _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨l,hl,by simp⟩)),
      same _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨l,hl,by simp⟩))⟩]
  congr 1
  simp only [decoderMat,same f.input List.mem_cons_self]

/-- The end of a nonempty host path is a leaf ribbon. -/
theorem path_finish_mem : ∀ (fs : List FringeLeaf) (start finish : ℕ), HostPath start fs finish → fs ≠ [] →
    finish ∈ fs.flatMap leafRibbons
  | [], _, _, _, h => absurd rfl h
  | [f], _, finish, path, _ => by
      obtain ⟨_,e⟩ := path
      have : finish = f.hostOut := e
      simp [this,leafRibbons]
  | f :: g :: rest, _, finish, path, _ => by
      obtain ⟨_,path'⟩ := path
      have := path_finish_mem (g :: rest) f.hostOut finish path' (List.cons_ne_nil _ _)
      exact List.mem_append_right _ this

/-- **A host path through fringe leaves is the product of their host matrices** (Section 14):
summed over its internal ribbons, the host path from `start` (colour `a`) to `finish` (colour `b`)
is the entry `(a, b)` of the product of the host matrices of its leaves. -/
theorem hostPath_region (ws : WordProgram) (word : ℕ → Word) (b : ℕ) (hb : b < T.q) :
    ∀ (fs : List FringeLeaf) (start finish a : ℕ) (ha : a < T.q) (c : ℕ → List ℕ),
      HostPath start fs finish → (start :: fs.flatMap leafRibbons).Nodup →
      (∀ f ∈ fs, T.LeafGood word c f) → (∀ f ∈ fs, word f.hostOut = [(T.L.host,false)]) →
      c start = [a] → c finish = [b] →
      regionValue T.alphabet ws word (pathInternal fs) (fs.flatMap (FringeLeaf.nodes T)) c =
        (fs.map (T.leafMat word c)).prod ⟨a,ha⟩ ⟨b,hb⟩
  | [], start, finish, a, ha, c, path, _, _, _, ca, cb => by
      have e : finish = start := path
      subst e
      rw [ca] at cb
      have ab : a = b := by simpa using cb
      subst ab
      simp [regionValue,pathInternal,sumCol]
  | [f], start, finish, a, ha, c, path, nd, good, _, ca, cb => by
      obtain ⟨hin,path'⟩ := path
      have e : finish = f.hostOut := path'
      subst e; subst hin
      have nd' : (f.hostIn :: f.hostOut :: f.input ::
          (linkLegs f.leg f.links ++ f.links.flatMap fun l => [l.1,l.2.1])).Nodup := by
        simpa [leafRibbons] using nd
      have g := good f List.mem_cons_self
      simp only [pathInternal,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.map_cons,List.map_nil,
        List.prod_cons,List.prod_nil,mul_one]
      exact T.leaf_region ws word f g.member a b ha hb c g.flags nd' g.chain g.valid ca cb
  | f :: g :: rest, start, finish, a, ha, c, path, nd, good, hosts, ca, cb => by
      obtain ⟨hin,path'⟩ := path
      subst hin
      set A := linkLegs f.leg f.links with hA
      set B := pathInternal (g :: rest) with hB
      set h := f.hostOut with hh
      have flat : (f :: g :: rest).flatMap leafRibbons = leafRibbons f ++ (g :: rest).flatMap leafRibbons := rfl
      rw [flat] at nd
      set R := (g :: rest).flatMap leafRibbons with hR
      set Ys := f.links.flatMap fun l => [l.1,l.2.1] with hYs
      have shape : f.hostIn :: (leafRibbons f ++ R) = f.hostIn :: h :: (f.input :: (A ++ Ys) ++ R) := by
        simp [leafRibbons,hA,hYs,hh]
      rw [shape] at nd
      have ndRest : (h :: R).Nodup := nd.sublist (((List.sublist_append_right _ R).cons_cons h).cons _)
      have ndLeaf : (f.hostIn :: h :: f.input :: (A ++ Ys)).Nodup :=
        nd.sublist (((List.sublist_append_left _ R).cons_cons h).cons_cons _)
      have disj : ∀ e ∈ f.hostIn :: h :: f.input :: (A ++ Ys), e ∈ R → False := by
        intro e he heR
        have nd' := nd
        rw [← List.cons_append,← List.cons_append] at nd'
        exact List.disjoint_of_nodup_append nd' he heR
      have hR' : h ∉ R := (List.nodup_cons.mp ndRest).1
      have BR : ∀ e ∈ B, e ∈ R := fun e he => (pathInternal_sublist (g :: rest)).subset he
      have hA' : h ∉ A := fun hm => (List.nodup_cons.mp (List.nodup_cons.mp ndLeaf).2).1
        (List.mem_cons_of_mem _ (List.mem_append_left _ hm))
      have gIn : g.hostIn = h := path'.1
      have Fports : ∀ v ∈ FringeLeaf.nodes T f, ∀ e ∈ B, e ∉ v.2.map Prod.fst := by
        intro v hv e he hp
        obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hp
        exact disj p.1 (leaf_ports T f v hv p hp') (BR _ he)
      have Gports : ∀ v ∈ (g :: rest).flatMap (FringeLeaf.nodes T), ∀ e ∈ A, e ∉ v.2.map Prod.fst := by
        intro v hv e he hp
        obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hp
        have := path_ports T (g :: rest) h finish path' v hv p hp'
        rcases List.mem_cons.mp this with h' | h'
        · exact hA' (h' ▸ he)
        · exact disj p.1 (by simp [he]) h'
      have wh : word h = [(T.L.host,false)] := hosts f List.mem_cons_self
      simp only [pathInternal]
      rw [List.flatMap_cons,← hA,← hB]
      unfold regionValue
      rw [sumCol_cons_single T.alphabet.dim word h T.L.host wh]
      simp only [sumCol_append]
      have each : ∀ m : Fin (T.alphabet.dim T.L.host),
          sumCol T.alphabet.dim word A (fun c₁ => sumCol T.alphabet.dim word B
            (fun c₂ => ((FringeLeaf.nodes T f ++ (g :: rest).flatMap (FringeLeaf.nodes T)).map
              (vertexTensor T.alphabet ws word c₂)).prod) c₁) (Function.update c h [m.val]) =
          T.leafMat word c f ⟨a,ha⟩ ⟨m.val,(T.dim_host ▸ m.isLt)⟩ *
            ((g :: rest).map (T.leafMat word c)).prod ⟨m.val,(T.dim_host ▸ m.isLt)⟩ ⟨b,hb⟩ := by
        intro m
        have hm : m.val < T.q := T.dim_host ▸ m.isLt
        simp only [List.map_append,List.prod_append]
        have inner : ∀ c₁ : ℕ → List ℕ, sumCol T.alphabet.dim word B
            (fun c₂ => ((FringeLeaf.nodes T f).map (vertexTensor T.alphabet ws word c₂)).prod *
              (((g :: rest).flatMap (FringeLeaf.nodes T)).map (vertexTensor T.alphabet ws word c₂)).prod) c₁ =
            ((FringeLeaf.nodes T f).map (vertexTensor T.alphabet ws word c₁)).prod *
              regionValue T.alphabet ws word B ((g :: rest).flatMap (FringeLeaf.nodes T)) c₁ := fun c₁ =>
          sumCol_mul_left T.alphabet.dim word B _ _
            (fun c' e l he => prod_update T.alphabet ws word _ c' e l fun v hv => Fports v hv e he) c₁
        simp only [inner]
        have restSame : ∀ c₁ : ℕ → List ℕ, (∀ e ∉ A, c₁ e = Function.update c h [m.val] e) →
            regionValue T.alphabet ws word B ((g :: rest).flatMap (FringeLeaf.nodes T)) c₁ =
              regionValue T.alphabet ws word B ((g :: rest).flatMap (FringeLeaf.nodes T))
                  (Function.update c h [m.val]) := by
          intro c₁ out
          refine regionValue_eq_of_agree T.alphabet ws word _ B _ _ fun e _ hp => out e fun he => ?_
          obtain ⟨v,hv,hp'⟩ := List.mem_flatMap.mp hp
          exact Gports v hv e he hp'
        have ndA : A.Nodup := ((List.nodup_append.mp (List.nodup_cons.mp (List.nodup_cons.mp
          (List.nodup_cons.mp ndLeaf).2).2).2).1)
        rw [sumCol_congr T.alphabet.dim word A ndA _ (fun c₁ => regionValue T.alphabet ws word B
            ((g :: rest).flatMap (FringeLeaf.nodes T)) (Function.update c h [m.val]) *
              ((FringeLeaf.nodes T f).map (vertexTensor T.alphabet ws word c₁)).prod) _
          fun c₁ _ out => by rw [restSame c₁ out,mul_comm],
          sumCol_mul_left T.alphabet.dim word A _ _ (fun _ _ _ _ => rfl),mul_comm]
        have finishR : finish ∈ R := path_finish_mem (g :: rest) h finish path' (List.cons_ne_nil _ _)
        have gGood : ∀ f' ∈ g :: rest, T.LeafGood word (Function.update c h [m.val]) f' := fun f' hf' =>
          T.leafGood_update word c f' h _ (fun link hl =>
            ⟨fun e => hR' (by rw [← e]; exact List.mem_flatMap.mpr ⟨f',hf',(link_mem_leafRibbons f' link hl).1⟩),
              fun e => hR' (by rw [← e]; exact List.mem_flatMap.mpr ⟨f',hf',(link_mem_leafRibbons f' link hl).2⟩)⟩)
            (good f' (List.mem_cons_of_mem _ hf'))
        have ih := hostPath_region ws word b hb (g :: rest) h finish m.val hm (Function.update c h [m.val]) path'
          (by simpa [hR] using ndRest) gGood (fun f' hf' => hosts f' (List.mem_cons_of_mem _ hf'))
          (Function.update_self ..)
              (by rw [Function.update_of_ne (fun e : finish = h => hR' (by rw [← e]; exact finishR))]; exact cb)
        rw [ih]
        have hNotOld : ∀ e ∈ leafOld f, e ≠ h := by
          intro e he eh
          apply (List.nodup_cons.mp (List.nodup_cons.mp ndLeaf).2).1
          rw [← eh]
          simp only [leafOld,List.mem_cons] at he
          rcases he with he | he
          · rw [he]; exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_append_right _ he)
        have hRestOld : ∀ f' ∈ g :: rest, ∀ e ∈ leafOld f', e ≠ h := fun f' hf' e he eh =>
          hR' (eh ▸ List.mem_flatMap.mpr ⟨f',hf',leafOld_mem_ribbons f' e he⟩)
        have fGood := T.leafGood_update word c f h [m.val] (fun link hl =>
            ⟨hNotOld _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨link,hl,by simp⟩)),
              hNotOld _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨link,hl,by simp⟩))⟩)
          (good f List.mem_cons_self)
        have ndF : (f.hostIn :: f.hostOut :: f.input ::
            (linkLegs f.leg f.links ++ f.links.flatMap fun l => [l.1,l.2.1])).Nodup :=
          ndLeaf
        have inH : f.hostIn ≠ h := fun e => (List.nodup_cons.mp ndLeaf).1 (by rw [e]; exact List.mem_cons_self)
        have leaf := T.leaf_region ws word f fGood.member a m.val ha hm (Function.update c h [m.val]) fGood.flags ndF
          fGood.chain fGood.valid (by rw [Function.update_of_ne inH]; exact ca) (Function.update_self ..)
        unfold regionValue at leaf
        rw [leaf]
        rw [T.leafMat_congr word c (Function.update c h [m.val]) f
            (fun e he => Function.update_of_ne (hNotOld e he) _ _)]
        rw [show (g :: rest).map (T.leafMat word (Function.update c h [m.val])) =
            (g :: rest).map (T.leafMat word c) from
          List.map_congr_left fun f' hf' => T.leafMat_congr word c _ f' fun e he =>
            Function.update_of_ne (hRestOld f' hf' e he) _ _]
      rw [Finset.sum_congr rfl fun m _ => each m,show ((f :: g :: rest).map (T.leafMat word c)).prod =
        T.leafMat word c f * ((g :: rest).map (T.leafMat word c)).prod from rfl,Matrix.mul_apply]
      exact Fintype.sum_equiv (finCongr T.dim_host) _ _ fun m => rfl

end ReplayTable

end SymPlGH.Record.Direct
