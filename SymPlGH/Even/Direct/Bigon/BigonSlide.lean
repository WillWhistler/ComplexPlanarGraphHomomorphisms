module

public import SymPlGH.Even.Direct.Leaf.LeafCoefficients
public import SymPlGH.Even.Direct.ChainWalk

/-!
# A fringe leaf next to a corner moves to another corner of the same vertex

See Section 14. At a vertex `x`
of the shore `s` let the stem of the corner `A` carry exactly one strip, read towards the root (`ℓ_A →
n_A`, the old wire `y₁ → y₂`), and let the corner `B` of `x` be bare (its leg `r_B` a leg of the COPY
node of `x`). A fringe leaf `f` of the shore `s` just before the corner `A` reads the colour `t` of `A`:
`leafMat f · C_t = α_t C_t`. Placed just after the corner `B` with one more strip on its own leg (the
same wire, cut once more: `y₁ → y_m` through the stem of `A`, then `y_m → y₂` through the leaf), it reads
`Σ_u α_u h_{r u}(y_m, y₂)` (the wire of each strip entering at its `Y out`, Theorem 14.1), and the two
strips of one row of the passage multiply to one:
`Σ_{y_m} h_{r t}(y₁, y_m) h_{r u}(y_m, y₂) = [t = u] h_{r t}(y₁, y₂)` (`wordBlock_rowOrthogonal`). The
new strip reads its leg in on the side of the decoder, so the leaf keeps the orientation of a fringe
leaf.

* `slideLeaf`: the leaf after the move.
* `ReplayTable.slide_inner`: the identity at fixed colours of the three legs.
* `ReplayTable.slide_region`: the identity with the COPY node of `x`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

/-- A list counted inside a list without repetition is without repetition. -/
theorem _root_.SymPlGH.Record.Direct.nodup_of_count_le_of_nodup {α : Type} [DecidableEq α] {l l' : List α} (nd : l.Nodup)
    (h : ∀ x, l'.count x ≤ l.count x) : l'.Nodup := by
  obtain ⟨l₁,hp,hs⟩ := List.subperm_ext_iff.mpr fun x (_ : x ∈ l') => h x
  exact hp.nodup_iff.mp (nd.sublist hs)

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

/-- The leaf moved to the corner `B`: one more strip `(y_m, y₂, g)` at the end of its chain, between the
host ribbons `b₀ → b`. -/
def slideLeaf (f : FringeLeaf) (ym y₂ g b₀ b : ℕ) : FringeLeaf :=
  { f with links := f.links ++ [(ym,y₂,g,true)], hostIn := b₀, hostOut := b }

/-- A sublist of counts of a list without repetition has no repetition. -/
theorem nodup_of_count_le {l l' : List ℕ} (nd : l.Nodup) (h : ∀ x, l'.count x ≤ l.count x) : l'.Nodup :=
  (SymPlGH.Record.Direct.nodup_of_count_le_of_nodup (nd := nd)) h

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- The region value with no ribbon words is the product of the vertex tensors of the region. -/
theorem regionValue_nil_nodes (ws : WordProgram) (word : ℕ → Word) (R : List MacroVertex) (c : ℕ → List ℕ) :
    regionValue T.alphabet ws word [] R c = (R.map (vertexTensor T.alphabet ws word c)).prod := rfl

/-- The links of the chain read their words. -/
theorem chainReads_of_chain (word : ℕ → Word) (c : ℕ → List ℕ) (x prev : ℕ) (links : List StripLink)
    (cw : ChainWords word T.oldLetters T.letterPath x prev links)
    (valid : ∀ l ∈ links, Valid T.alphabet.dim (word l.1) (c l.1) ∧ Valid T.alphabet.dim (word l.1) (c l.2.1)) :
    T.ChainReads word c links := by
  intro l hl
  obtain ⟨_,old,based⟩ := cw.2 l hl
  exact ⟨old,based,T.valid_old_dim old (valid l hl).1,T.valid_old_dim old (valid l hl).2⟩

/-- **The slide at fixed colours** (Section 14): the strip `(ℓ_A → n_A; y₁ → y₂)` on the stem
of `A`, the corner of `B`, the leaf `f` and the corner of `A` after it equal, summed over the
internal ribbons, the strip `(ℓ_A → n_A; y₁ → y_m)`, the corner of `A`, the corner of `B` and the
moved leaf `slideLeaf f y_m y₂ g b₀ b`, when the legs `n_A`, `r_B` carry one colour `r`. -/
theorem slide_new (s : Bool) (ws : WordProgram) (word : ℕ → Word) (f : FringeLeaf) (hs : f.shore = s)
    (ℓA nA rB y₁ y₂ ym hin hmid hout bin bout b₀ g : ℕ) (W : Word)
    (nd : (nA :: rB :: ℓA :: y₁ :: y₂ :: ym :: hout :: bin :: bout :: b₀ :: g :: hin :: hmid :: f.input ::
      (linkLegs f.leg f.links ++ chainYs f.links)).Nodup)
    (wℓ : word ℓA = [(T.L.strand s,false)]) (wn : word nA = [(T.L.strand s,false)])
    (wg : word g = [(T.L.strand s,false)])
    (wb₀ : word b₀ = [(T.L.host,false)]) (wbout : word bout = [(T.L.host,false)])
    (wy₁ : word y₁ = W) (wy₂ : word y₂ = W) (wym : word ym = W)
    (oldW : ∀ a ∈ W, a.1 ∈ T.oldLetters) (basedW : PathChain T.letterPath 1 W)
    (c : ℕ → List ℕ) (good : T.LeafGood word c f) (r t a₀ b₀' a₁ b₁ : ℕ) (hr : r < T.q) (ht : t < T.q)
    (ha₀ : a₀ < T.q) (hb₀ : b₀' < T.q) (ha₁ : a₁ < T.q) (hb₁ : b₁ < T.q)
    (cn : c nA = [r]) (crB : c rB = [r]) (cℓ : c ℓA = [t])
    (cin : c hin = [a₀]) (cout : c hout = [b₀']) (cbin : c bin = [a₁]) (cbout : c bout = [b₁])
    (vy₁ : Valid T.alphabet.dim W (c y₁)) (vy₂ : Valid T.alphabet.dim W (c y₂)) :
    regionValue T.alphabet ws word (ym :: b₀ :: linkLegs f.leg (f.links ++ [(ym,y₂,g,true)]))
        (stripNode (T.strip s) ℓA y₁ ym nA :: cornerNode (T.L.corner s) ℓA hin hout ::
          (cornerNode (T.L.corner s) rB bin b₀ :: FringeLeaf.nodes T (slideLeaf f ym y₂ g b₀ bout))) c =
      wordBlock T.q (T.pass s) W r t (c y₁) (c y₂) * T.cornerMat s r ⟨a₁,ha₁⟩ ⟨b₁,hb₁⟩ *
        (T.leafCoef word c f t * T.cornerMat s t ⟨a₀,ha₀⟩ ⟨b₀',hb₀⟩) := by
  set R := linkLegs f.leg f.links ++ chainYs f.links with hR
  have sub : ∀ l' : List ℕ, (∀ x, l'.count x ≤ (nA :: rB :: ℓA :: y₁ :: y₂ :: ym :: hout :: bin :: bout :: b₀ :: g ::
      hin :: hmid :: f.input :: R).count x) → l'.Nodup := fun l' h => nodup_of_count_le nd h
  have notIn : ∀ (a : ℕ) (l' : List ℕ), (a :: l').Nodup → a ∉ l' := fun a l' h => (List.nodup_cons.mp h).1
  have readsF : T.ChainReads word c f.links := T.chainReads_of_chain word c _ f.leg f.links good.chain good.valid
  set α := T.leafCoef word c f with hα
  have lenW : ∀ l, Valid T.alphabet.dim W l → l.length = W.length := fun l v => valid_length v
  set f' := slideLeaf f ym y₂ g b₀ bout with hf'
  have legs' : linkLegs f.leg (f.links ++ [(ym,y₂,g,true)]) = linkLegs f.leg f.links ++ [g] :=
    linkLegs_append_single ym y₂ g true f.leg f.links
  have ribF' : leafRibbons f' = bout :: f.input :: (linkLegs f.leg f.links ++ [g] ++ (chainYs f.links ++ [ym,y₂])) := by
    simp [leafRibbons,hf',slideLeaf,legs',chainYs]
  have cnt : ∀ l' : List ℕ, (∀ x, l'.count x ≤ (nA :: rB :: ℓA :: y₁ :: y₂ :: ym :: hout :: bin :: bout :: b₀ :: g ::
      hin :: hmid :: f.input :: R).count x) → l'.Nodup := sub
  have ndNew : (b₀ :: [f'].flatMap leafRibbons).Nodup := by
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,ribF']
    exact cnt _ fun x => by simp only [hR,List.count_cons,List.count_append,List.count_nil]; omega
  have rBOut : rB ∉ b₀ :: [f'].flatMap leafRibbons := by
    have h := cnt (rB :: b₀ :: bout :: f.input :: (linkLegs f.leg f.links ++ [g] ++ (chainYs f.links ++ [ym,y₂])))
      (fun x => by simp only [hR,List.count_cons,List.count_append,List.count_nil]; omega)
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,ribF']
    exact (List.nodup_cons.mp h).1
  have binOut : bin ∉ b₀ :: [f'].flatMap leafRibbons := by
    have h := cnt (bin :: b₀ :: bout :: f.input :: (linkLegs f.leg f.links ++ [g] ++ (chainYs f.links ++ [ym,y₂])))
      (fun x => by simp only [hR,List.count_cons,List.count_append,List.count_nil]; omega)
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,ribF']
    exact (List.nodup_cons.mp h).1
  have ndm := cnt (ym :: nA :: rB :: ℓA :: y₁ :: y₂ :: hin :: hout :: bin :: bout :: f.input :: chainYs f.links)
    (fun x => by simp only [hR,List.count_cons,List.count_append,List.count_nil]; omega)
  simp only [List.nodup_cons,List.mem_cons,not_or] at ndm
  obtain ⟨⟨mn,mrB,mℓ,my₁,my₂,mhin,mhout,mbin,mbout,minput,mYs⟩,-⟩ := ndm
  have ndb := cnt (b₀ :: bout :: [])
    (fun x => by simp only [hR,List.count_cons,List.count_append,List.count_nil]; omega)
  have b₀bout : bout ≠ b₀ := fun h => (List.nodup_cons.mp ndb).1 (by rw [h]; exact List.mem_cons_self)
  have inner : ∀ l, Valid T.alphabet.dim W l →
      regionValue T.alphabet ws word (b₀ :: linkLegs f.leg (f.links ++ [(ym,y₂,g,true)]))
        (stripNode (T.strip s) ℓA y₁ ym nA :: cornerNode (T.L.corner s) ℓA hin hout ::
          (cornerNode (T.L.corner s) rB bin b₀ :: FringeLeaf.nodes T f')) (Function.update c ym l) =
        wordBlock T.q (T.pass s) W r t (c y₁) l * T.cornerMat s t ⟨a₀,ha₀⟩ ⟨b₀',hb₀⟩ *
          ((∑ u : Fin T.q, α u.val * wordBlock T.q (T.pass s) W r u.val l (c y₂)) *
            T.cornerMat s r ⟨a₁,ha₁⟩ ⟨b₁,hb₁⟩) := by
    intro l vl
    set cl := Function.update c ym l with hcl
    have upd : ∀ e, e ≠ ym → cl e = c e := fun e he => Function.update_of_ne he _ _
    have clm : cl ym = l := Function.update_self ..
    have split := regionValue_append T.alphabet ws word [] (b₀ :: linkLegs f.leg (f.links ++ [(ym,y₂,g,true)]))
      [stripNode (T.strip s) ℓA y₁ ym nA,cornerNode (T.L.corner s) ℓA hin hout]
      (cornerNode (T.L.corner s) rB bin b₀ :: FringeLeaf.nodes T f') List.nodup_nil ?_ (by simp) cl
    swap
    · intro v hv e he hp
      rw [legs'] at he
      have nd' := cnt (ℓA :: y₁ :: nA :: ym :: hin :: hout :: b₀ :: g :: linkLegs f.leg f.links)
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
        change e ∈ linkLegs f.leg (f.links ++ [(ym,y₂,g,true)]) at he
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
          exact ⟨wy₂.trans wym.symm,by rw [wym]; exact oldW,by rw [wym]; exact basedW⟩
      · intro l' hl'
        rcases List.mem_append.mp hl' with h | h
        · have a := fun (x : ℕ) (hx : x ∈ chainYs f.links) (e : x = ym) => mYs (e ▸ hx)
          have h₁ : l'.1 ∈ chainYs f.links := List.mem_flatMap.mpr ⟨l',h,by simp⟩
          have h₂ : l'.2.1 ∈ chainYs f.links := List.mem_flatMap.mpr ⟨l',h,by simp⟩
          rw [upd _ (a _ h₁),upd _ (a _ h₂)]
          exact good.valid l' h
        · rw [List.mem_singleton.mp h]
          show Valid T.alphabet.dim (word ym) (cl ym) ∧ Valid T.alphabet.dim (word ym) (cl y₂)
          rw [wym,clm,upd _ (Ne.symm my₂)]
          exact ⟨vl,vy₂⟩
    have newCorner := T.shoreCornerPath_region s ws word [f'] rB bin bout b₀ cl r a₁ b₁ ha₁ hb₁
      (by rw [upd _ (Ne.symm mrB)]; exact crB) (by rw [upd _ (Ne.symm mbin)]; exact cbin)
      (by rw [upd _ (Ne.symm mbout)]; exact cbout) ⟨rfl,rfl⟩ ndNew
      (fun f'' hf'' => by rw [List.mem_singleton.mp hf'']; exact good') (fun f'' hf'' => by
        rw [List.mem_singleton.mp hf'']; exact wbout) wb₀ rBOut binOut b₀bout
    have readsF' : T.ChainReads word cl f'.links :=
      T.chainReads_of_chain word cl _ f'.leg f'.links good'.chain good'.valid
    have coef : T.leafCoef word cl f' r = ∑ u : Fin T.q, α u.val * wordBlock T.q (T.pass s) W r u.val l (c y₂) := by
      have same : ∀ l' ∈ f.links, cl l'.1 = c l'.1 ∧ cl l'.2.1 = c l'.2.1 := fun l' h =>
        ⟨upd _ fun e => mYs (e ▸ List.mem_flatMap.mpr ⟨l',h,by simp⟩),
          upd _ fun e => mYs (e ▸ List.mem_flatMap.mpr ⟨l',h,by simp⟩)⟩
      simp only [leafCoef,hf',slideLeaf]
      rw [T.chainCoef_append_single]
      dsimp only
      rw [T.chainCoef_congr f.shore word c cl f.links same,upd _ (Ne.symm minput),
        upd _ (Ne.symm my₂),clm,wym,hs]
      simp only [hα,leafCoef,hs]
    refine split.trans ?_
    rw [regionValue_nil_nodes]
    have nc : regionValue T.alphabet ws word (b₀ :: linkLegs f.leg (f.links ++ [(ym,y₂,g,true)]))
        (cornerNode (T.L.corner s) rB bin b₀ :: FringeLeaf.nodes T f') cl =
        regionValue T.alphabet ws word (b₀ :: pathInternal [f'])
          (cornerNode (T.L.corner s) rB bin b₀ :: [f'].flatMap (FringeLeaf.nodes T)) cl := by
      simp [pathInternal,hf',slideLeaf]
    rw [nc,newCorner]
    simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
    rw [T.vertexTensor_strip ws word cl s ℓA y₁ ym nA W t r (cl y₁) (cl ym) wℓ wn wy₁ wym
        (by rw [upd _ (Ne.symm mℓ)]; exact cℓ) (by rw [upd _ (Ne.symm mn)]; exact cn) rfl rfl
        (by rw [upd _ (Ne.symm my₁)]; exact lenW _ vy₁) (by rw [clm]; exact lenW _ vl),
      T.cornerNode_entry s ws word cl ℓA hin hout t a₀ b₀' ha₀ hb₀ (by rw [upd _ (Ne.symm mℓ)]; exact cℓ)
        (by rw [upd _ (Ne.symm mhin)]; exact cin) (by rw [upd _ (Ne.symm mhout)]; exact cout),
      T.leafMat_sum word cl f' readsF',show f'.shore = s from hs,show r = (⟨r,hr⟩ : Fin T.q).val from rfl,
      T.cornerMat_mul_sum s _ ⟨r,hr⟩,coef,upd _ (Ne.symm my₁),clm]
    simp only [Matrix.smul_apply,smul_eq_mul]
  show sumOver T.alphabet.dim (word ym) (fun l => regionValue T.alphabet ws word
    (b₀ :: linkLegs f.leg (f.links ++ [(ym,y₂,g,true)]))
      (stripNode (T.strip s) ℓA y₁ ym nA :: cornerNode (T.L.corner s) ℓA hin hout ::
        (cornerNode (T.L.corner s) rB bin b₀ :: FringeLeaf.nodes T f')) (Function.update c ym l)) = _
  rw [wym,sumOver_congr_gen T.alphabet.dim W inner]
  have oldY₁ := T.valid_old_dim oldW vy₁
  have oldY₂ := T.valid_old_dim oldW vy₂
  have expand : ∀ l, wordBlock T.q (T.pass s) W r t (c y₁) l * T.cornerMat s t ⟨a₀,ha₀⟩ ⟨b₀',hb₀⟩ *
      ((∑ u : Fin T.q, α u.val * wordBlock T.q (T.pass s) W r u.val l (c y₂)) * T.cornerMat s r ⟨a₁,ha₁⟩ ⟨b₁,hb₁⟩) =
      ∑ u : Fin T.q, (T.cornerMat s t ⟨a₀,ha₀⟩ ⟨b₀',hb₀⟩ * T.cornerMat s r ⟨a₁,ha₁⟩ ⟨b₁,hb₁⟩ * α u.val) *
        (wordBlock T.q (T.pass s) W r t (c y₁) l * wordBlock T.q (T.pass s) W r u.val l (c y₂)) := by
    intro l
    rw [Finset.sum_mul,Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    ring
  simp only [expand]
  rw [sumOver_finset_sum]
  have each : ∀ u : Fin T.q, sumOver T.alphabet.dim W (fun l =>
      (T.cornerMat s t ⟨a₀,ha₀⟩ ⟨b₀',hb₀⟩ * T.cornerMat s r ⟨a₁,ha₁⟩ ⟨b₁,hb₁⟩ * α u.val) *
        (wordBlock T.q (T.pass s) W r t (c y₁) l * wordBlock T.q (T.pass s) W r u.val l (c y₂))) =
      (T.cornerMat s t ⟨a₀,ha₀⟩ ⟨b₀',hb₀⟩ * T.cornerMat s r ⟨a₁,ha₁⟩ ⟨b₁,hb₁⟩ * α u.val) *
        (if t = u.val then wordBlock T.q (T.pass s) W r t (c y₁) (c y₂) else 0) := by
    intro u
    have mulL : ∀ (k : K) (F : List ℕ → K), sumOver T.alphabet.dim W (fun l => k * F l) =
        k * sumOver T.alphabet.dim W F := fun k F => by
      simpa only [smul_eq_mul] using (smul_sumOver T.alphabet.dim W k F).symm
    rw [mulL,← (T.magic s).wordBlock_rowOrthogonal W oldW r t u.val ht u.isLt (c y₁) (c y₂) oldY₁ oldY₂,
      T.sumOver_old_dim W oldW]
  simp only [each]
  rw [Fintype.sum_eq_single ⟨t,ht⟩ fun u hu => by
    have : u.val ≠ t := fun e => hu (Fin.ext e)
    simp [this,Ne.symm this]]
  simp only [↓reduceIte]
  ring

/-- The region before the slide, the leaf before the corner of `A`: its value at fixed colours. -/
theorem slideOld_before (s : Bool) (ws : WordProgram) (word : ℕ → Word) (f : FringeLeaf) (hs : f.shore = s)
    (ℓA nA rB y₁ y₂ ym hin hmid hout bin bout b₀ g : ℕ) (W : Word)
    (fin : f.hostIn = hin) (fout : f.hostOut = hmid)
    (nd : (nA :: rB :: ℓA :: y₁ :: y₂ :: ym :: hout :: bin :: bout :: b₀ :: g :: hin :: hmid :: f.input ::
      (linkLegs f.leg f.links ++ chainYs f.links)).Nodup)
    (wℓ : word ℓA = [(T.L.strand s,false)]) (wn : word nA = [(T.L.strand s,false)])
    (whmid : word hmid = [(T.L.host,false)]) (wy₁ : word y₁ = W) (wy₂ : word y₂ = W)
    (c : ℕ → List ℕ) (good : T.LeafGood word c f) (r t a₀ b₀' a₁ b₁ : ℕ) (ht : t < T.q)
    (ha₀ : a₀ < T.q) (hb₀ : b₀' < T.q) (ha₁ : a₁ < T.q) (hb₁ : b₁ < T.q)
    (cn : c nA = [r]) (crB : c rB = [r]) (cℓ : c ℓA = [t])
    (cin : c hin = [a₀]) (cout : c hout = [b₀']) (cbin : c bin = [a₁]) (cbout : c bout = [b₁])
    (vy₁ : Valid T.alphabet.dim W (c y₁)) (vy₂ : Valid T.alphabet.dim W (c y₂)) :
    regionValue T.alphabet ws word (hmid :: linkLegs f.leg f.links)
        (stripNode (T.strip s) ℓA y₁ y₂ nA :: cornerNode (T.L.corner s) rB bin bout ::
          (FringeLeaf.nodes T f ++ [cornerNode (T.L.corner s) ℓA hmid hout])) c =
      wordBlock T.q (T.pass s) W r t (c y₁) (c y₂) * T.cornerMat s r ⟨a₁,ha₁⟩ ⟨b₁,hb₁⟩ *
        (T.leafCoef word c f t * T.cornerMat s t ⟨a₀,ha₀⟩ ⟨b₀',hb₀⟩) := by
  set R := linkLegs f.leg f.links ++ chainYs f.links with hR
  have sub : ∀ l' : List ℕ, (∀ x, l'.count x ≤ (nA :: rB :: ℓA :: y₁ :: y₂ :: ym :: hout :: bin :: bout :: b₀ :: g ::
      hin :: hmid :: f.input :: R).count x) → l'.Nodup := fun l' h => nodup_of_count_le nd h
  have ribF : leafRibbons f = hmid :: f.input :: R := by simp [leafRibbons,hR,chainYs,fout]
  have oldSplit : regionValue T.alphabet ws word (hmid :: linkLegs f.leg f.links)
      (stripNode (T.strip s) ℓA y₁ y₂ nA :: cornerNode (T.L.corner s) rB bin bout ::
        (FringeLeaf.nodes T f ++ [cornerNode (T.L.corner s) ℓA hmid hout])) c =
      regionValue T.alphabet ws word [] [stripNode (T.strip s) ℓA y₁ y₂ nA,cornerNode (T.L.corner s) rB bin bout] c *
        regionValue T.alphabet ws word (hmid :: pathInternal [f])
          ([f].flatMap (FringeLeaf.nodes T) ++ [cornerNode (T.L.corner s) ℓA hmid hout]) c := by
    have := regionValue_append T.alphabet ws word [] (hmid :: linkLegs f.leg f.links)
      [stripNode (T.strip s) ℓA y₁ y₂ nA,cornerNode (T.L.corner s) rB bin bout]
      (FringeLeaf.nodes T f ++ [cornerNode (T.L.corner s) ℓA hmid hout]) List.nodup_nil ?_ (by simp) c
    · simpa [pathInternal] using this
    · intro v hv e he hp
      have nd' := sub (nA :: rB :: ℓA :: y₁ :: y₂ :: bin :: bout :: hmid :: linkLegs f.leg f.links)
        (fun x => by simp only [hR,List.count_cons,List.count_append,List.count_nil]; omega)
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl | rfl <;>
        simp only [stripNode,cornerNode,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hp <;>
        simp only [List.nodup_cons,List.mem_cons,not_or] at nd' <;> grind
  have ndOld : (hin :: [f].flatMap leafRibbons).Nodup := by
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,ribF]
    exact sub _ fun x => by simp only [hR,List.count_cons,List.count_append,List.count_nil]; omega
  have ndℓ : (ℓA :: hout :: hin :: hmid :: f.input :: R).Nodup :=
    sub _ fun x => by simp only [hR,List.count_cons,List.count_append,List.count_nil]; omega
  have ndhm : (hmid :: f.input :: R).Nodup := sub _ fun x => by
    simp only [hR,List.count_cons,List.count_append,List.count_nil]; omega
  have oldCorner := T.shorePathCorner_region s ws word [f] ℓA hin hout hmid c t a₀ b₀' ha₀ hb₀ cℓ cin cout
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
      (valid_length vy₁) (valid_length vy₂),
    T.cornerNode_entry s ws word c rB bin bout r a₁ b₁ ha₁ hb₁ crB cbin cbout]
  rw [T.leafMat_sum word c f readsF,hs,
    show t = (⟨t,ht⟩ : Fin T.q).val from rfl,T.sum_mul_cornerMat s _ ⟨t,ht⟩]
  simp only [Matrix.smul_apply,smul_eq_mul,mul_assoc]

/-- The region before the slide, the leaf after the corner of `A`: its value at fixed colours. -/
theorem slideOld_after (s : Bool) (ws : WordProgram) (word : ℕ → Word) (f : FringeLeaf) (hs : f.shore = s)
    (ℓA nA rB y₁ y₂ ym hin hmid hout bin bout b₀ g : ℕ) (W : Word)
    (fin : f.hostIn = hmid) (fout : f.hostOut = hout)
    (nd : (nA :: rB :: ℓA :: y₁ :: y₂ :: ym :: hout :: bin :: bout :: b₀ :: g :: hin :: hmid :: f.input ::
      (linkLegs f.leg f.links ++ chainYs f.links)).Nodup)
    (wℓ : word ℓA = [(T.L.strand s,false)]) (wn : word nA = [(T.L.strand s,false)])
    (whmid : word hmid = [(T.L.host,false)]) (whout : word hout = [(T.L.host,false)])
    (wy₁ : word y₁ = W) (wy₂ : word y₂ = W)
    (c : ℕ → List ℕ) (good : T.LeafGood word c f) (r t a₀ b₀' a₁ b₁ : ℕ) (ht : t < T.q)
    (ha₀ : a₀ < T.q) (hb₀ : b₀' < T.q) (ha₁ : a₁ < T.q) (hb₁ : b₁ < T.q)
    (cn : c nA = [r]) (crB : c rB = [r]) (cℓ : c ℓA = [t])
    (cin : c hin = [a₀]) (cout : c hout = [b₀']) (cbin : c bin = [a₁]) (cbout : c bout = [b₁])
    (vy₁ : Valid T.alphabet.dim W (c y₁)) (vy₂ : Valid T.alphabet.dim W (c y₂)) :
    regionValue T.alphabet ws word (hmid :: linkLegs f.leg f.links)
        (stripNode (T.strip s) ℓA y₁ y₂ nA :: cornerNode (T.L.corner s) rB bin bout ::
          (cornerNode (T.L.corner s) ℓA hin hmid :: FringeLeaf.nodes T f)) c =
      wordBlock T.q (T.pass s) W r t (c y₁) (c y₂) * T.cornerMat s r ⟨a₁,ha₁⟩ ⟨b₁,hb₁⟩ *
        (T.leafCoef word c f t * T.cornerMat s t ⟨a₀,ha₀⟩ ⟨b₀',hb₀⟩) := by
  set R := linkLegs f.leg f.links ++ chainYs f.links with hR
  have sub : ∀ l' : List ℕ, (∀ x, l'.count x ≤ (nA :: rB :: ℓA :: y₁ :: y₂ :: ym :: hout :: bin :: bout :: b₀ :: g ::
      hin :: hmid :: f.input :: R).count x) → l'.Nodup := fun l' h => nodup_of_count_le nd h
  have ribF : leafRibbons f = hout :: f.input :: R := by simp [leafRibbons,hR,chainYs,fout]
  have oldSplit : regionValue T.alphabet ws word (hmid :: linkLegs f.leg f.links)
      (stripNode (T.strip s) ℓA y₁ y₂ nA :: cornerNode (T.L.corner s) rB bin bout ::
        (cornerNode (T.L.corner s) ℓA hin hmid :: FringeLeaf.nodes T f)) c =
      regionValue T.alphabet ws word [] [stripNode (T.strip s) ℓA y₁ y₂ nA,cornerNode (T.L.corner s) rB bin bout] c *
        regionValue T.alphabet ws word (hmid :: pathInternal [f])
          (cornerNode (T.L.corner s) ℓA hin hmid :: [f].flatMap (FringeLeaf.nodes T)) c := by
    have := regionValue_append T.alphabet ws word [] (hmid :: linkLegs f.leg f.links)
      [stripNode (T.strip s) ℓA y₁ y₂ nA,cornerNode (T.L.corner s) rB bin bout]
      (cornerNode (T.L.corner s) ℓA hin hmid :: FringeLeaf.nodes T f) List.nodup_nil ?_ (by simp) c
    · simpa [pathInternal] using this
    · intro v hv e he hp
      have nd' := sub (nA :: rB :: ℓA :: y₁ :: y₂ :: bin :: bout :: hmid :: linkLegs f.leg f.links)
        (fun x => by simp only [hR,List.count_cons,List.count_append,List.count_nil]; omega)
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl | rfl <;>
        simp only [stripNode,cornerNode,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hp <;>
        simp only [List.nodup_cons,List.mem_cons,not_or] at nd' <;> grind
  have ndOld : (hmid :: [f].flatMap leafRibbons).Nodup := by
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,ribF]
    exact sub _ fun x => by simp only [hR,List.count_cons,List.count_append,List.count_nil]; omega
  have ndℓ : (ℓA :: hin :: hmid :: hout :: f.input :: R).Nodup :=
    sub _ fun x => by simp only [hR,List.count_cons,List.count_append,List.count_nil]; omega
  have oldCorner := T.shoreCornerPath_region s ws word [f] ℓA hin hout hmid c t a₀ b₀' ha₀ hb₀ cℓ cin cout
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
      (valid_length vy₁) (valid_length vy₂),
    T.cornerNode_entry s ws word c rB bin bout r a₁ b₁ ha₁ hb₁ crB cbin cbout]
  rw [T.leafMat_sum word c f readsF,hs,
    show t = (⟨t,ht⟩ : Fin T.q).val from rfl,T.cornerMat_mul_sum s _ ⟨t,ht⟩]
  simp only [Matrix.smul_apply,smul_eq_mul,mul_assoc]

/-- **Two regions that agree when two legs of a COPY node carry one colour** agree with the COPY node,
summed over the two legs and a third ribbon `ℓ` of the strand. -/
theorem copyTwo_region (s : Bool) (ws : WordProgram) (word : ℕ → Word) (nA rB ℓ : ℕ) (others I I' : List ℕ)
    (R R' : List MacroVertex) (wn : word nA = [(T.L.strand s,false)]) (wr : word rB = [(T.L.strand s,false)])
    (wℓ : word ℓ = [(T.L.strand s,false)]) (nd : [nA,rB,ℓ].Nodup)
    (copyAway : ∀ e, e ∈ I ∨ e ∈ I' → e ∉ nA :: rB :: others) (c : ℕ → List ℕ)
    (h : ∀ c' : ℕ → List ℕ, (∀ e, e ≠ nA → e ≠ rB → e ≠ ℓ → c' e = c e) → ∀ r t, r < T.q → t < T.q →
      c' nA = [r] → c' rB = [r] → c' ℓ = [t] →
        regionValue T.alphabet ws word I R c' = regionValue T.alphabet ws word I' R' c') :
    regionValue T.alphabet ws word (nA :: rB :: ℓ :: I) (copyNode T.L (nA :: rB :: others) :: R) c =
      regionValue T.alphabet ws word (nA :: rB :: ℓ :: I') (copyNode T.L (nA :: rB :: others) :: R') c := by
  unfold regionValue
  simp only [sumCol_cons_single T.alphabet.dim word nA _ wn,sumCol_cons_single T.alphabet.dim word rB _ wr,
    sumCol_cons_single T.alphabet.dim word ℓ _ wℓ]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  set c₃ := Function.update (Function.update (Function.update c nA [i.val]) rB [j.val]) ℓ [k.val] with hc₃
  have pull : ∀ (J : List ℕ) (Q : List MacroVertex), (∀ e ∈ J, e ∈ I ∨ e ∈ I') →
      sumCol T.alphabet.dim word J (fun c' => ((copyNode T.L (nA :: rB :: others) :: Q).map
        (vertexTensor T.alphabet ws word c')).prod) c₃ =
        vertexTensor T.alphabet ws word c₃ (copyNode T.L (nA :: rB :: others)) *
          regionValue T.alphabet ws word J Q c₃ := by
    intro J Q hJ
    simp only [List.map_cons,List.prod_cons]
    exact sumCol_mul_left T.alphabet.dim word J _ _ (fun c' e l he => vertexTensor_update T.alphabet ws word c' _ e l
      (by simpa [copyNode] using copyAway e (hJ e he))) c₃
  rw [pull I R fun e he => Or.inl he,pull I' R' fun e he => Or.inr he]
  have hi : i.val < T.q := T.dim_strand s ▸ i.isLt
  have hj : j.val < T.q := T.dim_strand s ▸ j.isLt
  have hk : k.val < T.q := T.dim_strand s ▸ k.isLt
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nd
  obtain ⟨⟨nr,nℓ⟩,rℓ,-⟩ := nd
  have cn : c₃ nA = [i.val] := by simp [hc₃,nr,nℓ]
  have cr : c₃ rB = [j.val] := by simp [hc₃,rℓ]
  have cℓ : c₃ ℓ = [k.val] := by simp [hc₃]
  by_cases e : j.val = i.val
  · congr 1
    exact h c₃ (fun x h₁ h₂ h₃ => by simp [hc₃,h₁,h₂,h₃]) i.val k.val hi hk cn (by rw [cr,e]) cℓ
  · have zero : vertexTensor T.alphabet ws word c₃ (copyNode T.L (nA :: rB :: others)) = 0 := by
      rw [vertexTensor_copyNode T.physical]
      simp only [List.flatMap_cons,cn,cr,List.singleton_append,List.cons_append]
      split_ifs with all
      · exact absurd ((allEqual_cons_cons _ _ _).mp all).1 e
      · rfl
    rw [zero,zero_mul,zero_mul]

/-- The fringe leaf is still good for the changed assignment. -/
theorem agree_leafGood (word : ℕ → Word) (c c' : ℕ → List ℕ) (f : FringeLeaf) (good : T.LeafGood word c f)
    (agree : ∀ e ∈ chainYs f.links, c' e = c e) : T.LeafGood word c' f :=
  ⟨good.member,good.flags,good.chain,fun l hl => by
    rw [agree l.1 (List.mem_flatMap.mpr ⟨l,hl,by simp⟩),agree l.2.1 (List.mem_flatMap.mpr ⟨l,hl,by simp⟩)]
    exact good.valid l hl,good.oldInput⟩

/-- The host ribbon carries a single letter below `q`. -/
theorem host_single (word : ℕ → Word) (c : ℕ → List ℕ) (e : ℕ) (w : word e = [(T.L.host,false)])
    (v : Valid T.alphabet.dim (word e) (c e)) : ∃ a, c e = [a] ∧ a < T.q := by
  rw [w] at v
  obtain ⟨a,ha,lt⟩ := valid_single T.alphabet.dim v
  exact ⟨a,ha,T.dim_host ▸ lt⟩

/-- **The slide of a fringe leaf before the corner of `A`** (Section 14): with the COPY
node of the vertex on the legs `n_A`, `r_B` and `others`, the region of the strip on the stem of `A`,
the corner of `B`, the leaf `f` and the corner of `A` equals the region of the cut strip, the corner
of `A`, the corner of `B` and the moved leaf, at every assignment valid on the boundary. -/
theorem slide_region_before (s : Bool) (ws : WordProgram) (word : ℕ → Word) (f : FringeLeaf) (hs : f.shore = s)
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
        (copyNode T.L (nA :: rB :: others) :: stripNode (T.strip s) ℓA y₁ y₂ nA ::
          cornerNode (T.L.corner s) rB bin bout ::
            (FringeLeaf.nodes T f ++ [cornerNode (T.L.corner s) ℓA hmid hout])) c =
      regionValue T.alphabet ws word (nA :: rB :: ℓA :: ym :: b₀ :: linkLegs f.leg (f.links ++ [(ym,y₂,g,true)]))
        (copyNode T.L (nA :: rB :: others) :: stripNode (T.strip s) ℓA y₁ ym nA ::
          cornerNode (T.L.corner s) ℓA hin hout ::
          (cornerNode (T.L.corner s) rB bin b₀ :: FringeLeaf.nodes T (slideLeaf f ym y₂ g b₀ bout))) c := by
  have sub := fun (l' : List ℕ) (h : ∀ x, l'.count x ≤ (nA :: rB :: ℓA :: y₁ :: y₂ :: ym :: hout :: bin :: bout ::
      b₀ :: g :: hin :: hmid :: f.input :: (linkLegs f.leg f.links ++ chainYs f.links)).count x) =>
    nodup_of_count_le nd h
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
    rw [T.slideOld_before s ws word f hs ℓA nA rB y₁ y₂ ym hin hmid hout bin bout b₀ g W fin fout nd wℓ wn whmid wy₁
        wy₂ c' good' r t a₀ b₀' a₁ b₁ ht ha₀ hb₀ ha₁ hb₁ cn cr cℓ
        (by rw [ag hin (Ne.symm nhin) (Ne.symm rhin) (Ne.symm ℓhin)]; exact ca₀)
        (by rw [ag hout (Ne.symm nhout) (Ne.symm rhout) (Ne.symm ℓhout)]; exact cb₀)
        (by rw [ag bin (Ne.symm nbin) (Ne.symm rbin) (Ne.symm ℓbin)]; exact ca₁)
        (by rw [ag bout (Ne.symm nbout) (Ne.symm rbout) (Ne.symm ℓbout)]; exact cb₁) vy₁' vy₂',
      T.slide_new s ws word f hs ℓA nA rB y₁ y₂ ym hin hmid hout bin bout b₀ g W nd wℓ wn wg wb₀ wbout wy₁ wy₂ wym
        oldW basedW c' good' r t a₀ b₀' a₁ b₁ hr ht ha₀ hb₀ ha₁ hb₁ cn cr cℓ
        (by rw [ag hin (Ne.symm nhin) (Ne.symm rhin) (Ne.symm ℓhin)]; exact ca₀)
        (by rw [ag hout (Ne.symm nhout) (Ne.symm rhout) (Ne.symm ℓhout)]; exact cb₀)
        (by rw [ag bin (Ne.symm nbin) (Ne.symm rbin) (Ne.symm ℓbin)]; exact ca₁)
        (by rw [ag bout (Ne.symm nbout) (Ne.symm rbout) (Ne.symm ℓbout)]; exact cb₁) vy₁' vy₂']

end ReplayTable

end SymPlGH.Record.Direct
