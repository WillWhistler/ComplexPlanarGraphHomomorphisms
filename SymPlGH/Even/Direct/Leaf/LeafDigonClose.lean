module

public import SymPlGH.Even.Direct.Leaf.LeafDigonSweepSpec
public import SymPlGH.Even.Direct.Leaf.LeafPetalBare

/-!
# The closing of a black leaf petal whose hub has degree two

See Lemmas 14.9 and 14.11. After the sweep of the digon the face is bounded by the two corners alone, each
endpoint a COPY node on its one leg and the legs of its grafted decoders, with one strip on the stem of its corner
(`DigonEnds`). The closing depends on the endpoints that received grafts:

* both: the two stems are cleared onto the legs of the grafted decoders and the face is deleted, for the factor `q⁻¹`
  (`digonEnds_both`; the closing of `tag2WriteT`);
* one: the endpoint without graft (its one-leg COPY node, its strip and its corner) is the host identity and is merged
  away (`mergeStem_spec`, `digonEnds_mergeA`); the other corner then reads the host ribbon it writes; its stem is
  cleared
  onto the legs of its grafted decoders and the corner is deleted with its COPY leg, the trace of a corner projector
  being one (`loopSide_close`); the factor is `1`;
* none: after the merge of the endpoint of the leaf, the chain of the hub contracts at its one-leg COPY node
  (`dropChain`) and the corner of the hub with its COPY node of one leg, on its own host loop, is the scalar `q`
  (`loneCorner_region`, `digonEnds_none`).

The text keeps the two strand ends at the end of Lemma 14.9 as constant decoders on the empty word (the bend of the
counit); the replay table has no such decoder, and an endpoint without graft is instead summed into the host identity,
as at the hub of degree at least three (`tag2WriteBare`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.CopyPartition
open scoped BigOperators

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-! ## A lone corner on its own host loop -/

/-- **A corner on its own host loop with a COPY node of one leg is the scalar `q`** (Lemmas 14.9 and 14.11): summed over
its leg and its host loop, the trace of a corner projector is one at every colour of the leg. -/
theorem loneCorner_region (s : Bool) (hq : (T.q : K) ≠ 0) (ws : WordProgram) (word : ℕ → Word) (ℓA h : ℕ)
    (nd : ℓA ≠ h) (wℓA : word ℓA = [(T.L.strand s,false)]) (wh : word h = [(T.L.host,false)]) (c : ℕ → List ℕ) :
    regionValue T.alphabet ws word [ℓA,h] [copyNode T.L [ℓA],cornerNode (T.L.corner s) ℓA h h] c = (T.q : K) := by
  unfold regionValue
  simp only [sumCol_cons_single T.alphabet.dim word ℓA _ wℓA,sumCol_cons_single T.alphabet.dim word h _ wh]
  simp only [sumCol,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
  have each : ∀ (t : Fin (T.alphabet.dim (T.L.strand s))) (a : Fin (T.alphabet.dim T.L.host)),
      vertexTensor T.alphabet ws word (Function.update (Function.update c ℓA [t.val]) h [a.val])
          (copyNode T.L [ℓA]) *
        vertexTensor T.alphabet ws word (Function.update (Function.update c ℓA [t.val]) h [a.val])
          (cornerNode (T.L.corner s) ℓA h h) =
      T.cornerMat s t.val ⟨a.val,T.dim_host ▸ a.isLt⟩ ⟨a.val,T.dim_host ▸ a.isLt⟩ := by
    intro t a
    have cA : Function.update (Function.update c ℓA [t.val]) h [a.val] ℓA = [t.val] := by simp [nd]
    have ch : Function.update (Function.update c ℓA [t.val]) h [a.val] h = [a.val] := by simp
    rw [vertexTensor_copyNode T.physical,
      T.cornerNode_entry s ws word _ ℓA h h t.val a.val a.val (T.dim_host ▸ a.isLt) (T.dim_host ▸ a.isLt) cA ch ch]
    have all : AllEqual ([ℓA].flatMap (Function.update (Function.update c ℓA [t.val]) h [a.val])) := by
      rw [List.flatMap_cons,List.flatMap_nil,List.append_nil,cA]
      exact (allEqual_cons_iff _ _).mpr fun d hd => absurd hd List.not_mem_nil
    rw [ite_eq_left all,one_mul]
  simp only [each]
  have tr : ∀ t : Fin (T.alphabet.dim (T.L.strand s)), ∑ a : Fin (T.alphabet.dim T.L.host),
      T.cornerMat s t.val ⟨a.val,T.dim_host ▸ a.isLt⟩ ⟨a.val,T.dim_host ▸ a.isLt⟩ = 1 := by
    intro t
    rw [← T.trace_cornerMat hq s ⟨t.val,T.dim_strand s ▸ t.isLt⟩,Matrix.trace]
    exact Fintype.sum_equiv (finCongr T.dim_host) _ _ fun a => rfl
  simp only [tr,Finset.sum_const,Finset.card_univ,Fintype.card_fin,T.dim_strand,nsmul_eq_mul,mul_one]

/-- The drawing after the deletion of a corner on its own host loop with its COPY node of one leg. -/
def deleteLoneCorner (m : Macro) (s : Bool) (ℓA h : ℕ) : Macro :=
  m.replaceRegion [copyNode T.L [ℓA],cornerNode (T.L.corner s) ℓA h h] [] [ℓA,h] []

/-- Up to permutation, the ports of a lone copy and its corner are `ℓA` and `h`, each twice. -/
theorem deleteLoneCorner_portList (s : Bool) (ℓA h : ℕ) :
    (portList [copyNode T.L [ℓA],cornerNode (T.L.corner s) ℓA h h]).Perm ([ℓA,h] ++ ([ℓA,h] ++ [])) := by
  rw [List.perm_iff_count]; intro x
  simp only [portList,List.flatMap_cons,List.flatMap_nil,ports_copyNode,cornerNode,List.map_cons,List.map_nil,
    List.append_nil,List.count_append,List.count_cons,List.count_nil]
  omega

/-- **The deletion of a corner on its own host loop with its COPY node of one leg, on the drawing**
(Lemmas 14.9 and 14.11): the value is `q` times the value after the deletion, the drawing stays well
formed, and the deletion is a
typed step. -/
theorem macroDenote_deleteLoneCorner (m : Macro) (wf : m.WellFormed) (hq : (T.q : K) ≠ 0) (s : Bool) (ℓA h : ℕ)
    (sub : [copyNode T.L [ℓA],cornerNode (T.L.corner s) ℓA h h].Subperm m.2.2) (nd : ℓA ≠ h)
    (wℓA : macroWord m ℓA = [(T.L.strand s,false)]) (wh : macroWord m h = [(T.L.host,false)]) :
    macroDenote T.alphabet m = (T.q : K) * macroDenote T.alphabet (T.deleteLoneCorner m s ℓA h) ∧
      (T.deleteLoneCorner m s ℓA h).WellFormed ∧
      ∀ (R : RouteTyping), TypedStep T R m (T.deleteLoneCorner m s ℓA h) := by
  set R := [copyNode T.L [ℓA],cornerNode (T.L.corner s) ℓA h h] with hR
  have inM : ∀ v ∈ m.2.2, ∀ p ∈ v.2, p.1 ∈ m.2.1.map Prod.fst := fun v hv p hp => wf.ports v hv p hp
  have regionPorts : ∀ x ∈ portList R, x ∈ m.2.1.map Prod.fst := by
    intro x hx
    obtain ⟨v,hv,hp⟩ := List.mem_flatMap.mp hx
    obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hp
    exact inM v (sub.subset hv) p hp'
  have ndAll : [ℓA,h].Nodup := by simp [nd]
  have portsR := T.deleteLoneCorner_portList s ℓA h
  have twice : ∀ x ∈ [ℓA,h], (portList R).count x = 2 :=
    count_two_of_perm portsR ndAll (fun x _ hx => absurd hx List.not_mem_nil)
  have wf' := m.wellFormed_replaceRegion_ports wf R [] [ℓA,h] [] sub [] portsR (by simp [portList]) ndAll
    List.nodup_nil (by simp) (by simp) (by simp) (by simp) (by simp)
  refine ⟨?_,wf',fun Rt => typedStep_replaceRegion T Rt m wf R [] [ℓA,h] [] sub twice (by simp)
    (fun v hv => absurd hv List.not_mem_nil)⟩
  refine macroDenote_replaceRegion T.alphabet m R [] [ℓA,h] [] _ sub wf.names
    (fun x hx => regionPorts x (by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl <;> simp [hR,portList,ports_copyNode,cornerNode]))
    ndAll (by simp) List.nodup_nil
    (fun v hv p hp => ⟨inM v ((eraseAll_append_perm m.2.2 R sub).subset (List.mem_append_left _ hv)) p hp,fun hm =>
      eraseAll_away m wf R sub p.1 (twice p.1 hm) v hv (List.mem_map_of_mem hp)⟩)
    (fun v hv recipe hr =>
      wf.recipes v ((eraseAll_append_perm m.2.2 R sub).subset (List.mem_append_left _ hv)) recipe hr)
    ?_
  intro c _
  rw [hR,T.loneCorner_region s hq m.1 (macroWord m) ℓA h nd wℓA wh c]
  simp [regionValue,sumCol]

/-! ## The two endpoints at the end of the sweep -/

/-- **The two endpoints of degree two of a digon at the end of the sweep** (Lemma 14.9): the endpoint `A` of the shore
`tA` with its corner from `a` to `b` and the endpoint `B` of the shore `tB` with its corner from `b` to `a`, each a COPY
node on its one leg and the legs of its grafted decoders with one strip on the stem of its corner; the other nodes `X`;
the named ribbons distinct, the other legs apart from them and distinct; the words of the endpoints; every name below
the base or written before the step `k`; and `e₀` an empty word. -/
structure DigonEnds (m : Macro) (tA tB : Bool) (A B : GraftSide) (a b : ℕ) (X : List MacroVertex) (base e₀ k : ℕ) :
    Prop where
  wf : m.WellFormed
  nodes : m.2.2.Perm (T.graftSideNodes tA A a b ++ T.graftSideNodes tB B b a ++ X)
  nd : (graftNames A ++ graftNames B ++ [a,b]).Nodup
  others : ∀ o ∈ A.others ++ B.others, o ∉ graftNames A ++ graftNames B ++ [a,b]
  othersNd : (A.others ++ B.others).Nodup
  wordsA : T.GraftSideWords (macroWord m) tA A
  wordsB : T.GraftSideWords (macroWord m) tB B
  othersA : ∀ o ∈ A.others, macroWord m o = [(T.L.strand tA,false)]
  othersB : ∀ o ∈ B.others, macroWord m o = [(T.L.strand tB,false)]
  hostA : macroWord m a = [(T.L.host,false)]
  hostB : macroWord m b = [(T.L.host,false)]
  fresh : ∀ e ∈ m.2.1.map Prod.fst, e < base ∨ ∃ k' j, k' < k ∧ e = sweepName base k' j
  empty : m.1.word e₀ = [] ∧ e₀ < m.1.length

/-- The named ribbons and the other legs of the endpoints are ribbons of the drawing. -/
theorem DigonEnds.namesIn {m : Macro} {tA tB : Bool} {A B : GraftSide} {a b : ℕ} {X : List MacroVertex}
    {base e₀ k : ℕ} (E : T.DigonEnds m tA tB A B a b X base e₀ k) :
    ∀ x ∈ graftNames A ++ graftNames B ++ [a,b] ++ (A.others ++ B.others), x ∈ m.2.1.map Prod.fst := by
  intro x hx
  have port : x ∈ portList (T.graftSideNodes tA A a b ++ T.graftSideNodes tB B b a) := by
    rw [portList_append,T.portList_graftSideNodes,T.portList_graftSideNodes]
    simp only [graftNames,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx ⊢
    tauto
  obtain ⟨v,hv,hp⟩ := List.mem_flatMap.mp port
  obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hp
  exact E.wf.ports v (E.nodes.symm.subset (List.mem_append_left _ hv)) p hp'

/-- **The end of the sweep of the digon, read from the endpoint of the leaf**: the endpoint `V` of the leaf, with its
corner from `w` to `uIn`, first. -/
theorem SweepStateT.ends_vu {m : Macro} {s : Bool} {U V : GraftSide} {uIn w base e₀ k : ℕ} {X : List MacroVertex}
    (St : T.SweepStateT m s U V uIn w w [] base e₀ k X) : T.DigonEnds m (!s) s V U w uIn X base e₀ k := by
  have C := St.core
  have nd := C.nd
  simp only [List.flatMap_nil] at nd
  refine ⟨C.wf,C.nodes.trans ?_,?_,fun o ho h => C.others o ?_ ?_,?_,St.wordsV,St.wordsU,St.othersV,St.othersU,
    C.hosts w (by simp),St.hostIn,C.fresh,C.empty⟩
  · simp only [List.flatMap_nil,List.append_nil]
    exact List.perm_append_comm.append_right X
  · refine nodup_of_count_le nd fun x => ?_
    simp only [digonNames,graftNames,List.count_cons,List.count_append,List.count_nil]; omega
  · simp only [List.mem_append] at ho ⊢; tauto
  · simp only [digonNames,graftNames,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at h ⊢; tauto
  · exact (List.perm_append_comm.nodup_iff).mp St.othersNd

/-- **The end of the sweep of the digon, read from the endpoint of the hub**: the endpoint `U` of the hub, with its
corner from `uIn` to `w`, first. -/
theorem SweepStateT.ends_uv {m : Macro} {s : Bool} {U V : GraftSide} {uIn w base e₀ k : ℕ} {X : List MacroVertex}
    (St : T.SweepStateT m s U V uIn w w [] base e₀ k X) : T.DigonEnds m s (!s) U V uIn w X base e₀ k := by
  have C := St.core
  have nd := C.nd
  simp only [List.flatMap_nil] at nd
  refine ⟨C.wf,C.nodes.trans ?_,?_,fun o ho h => C.others o ho ?_,St.othersNd,St.wordsU,St.wordsV,St.othersU,
    St.othersV,St.hostIn,C.hosts w (by simp),C.fresh,C.empty⟩
  · simp only [List.flatMap_nil,List.append_nil]
    exact List.Perm.refl _
  · refine nodup_of_count_le nd fun x => ?_
    simp only [digonNames,graftNames,List.count_cons,List.count_append,List.count_nil]; omega
  · simp only [digonNames,graftNames,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at h ⊢; tauto

/-! ## The endpoint without graft is merged into the host identity -/

/-- **The endpoint `A` without graft is merged into the host identity** (Section 14): its one-leg COPY node,
its strip and its corner are summed out, the host ribbon `b` is merged into `a` and the second `Y` ribbon of the strip
into the first; the value is kept, the drawing stays well formed, the corner of `B` then reads the host ribbon `a` it
writes, the other ribbons keep their names and words, and the merge is a typed step. -/
theorem digonEnds_mergeA (m : Macro) (tA tB : Bool) (A B : GraftSide) (a b : ℕ) (X : List MacroVertex)
    (base e₀ k : ℕ) (E : T.DigonEnds m tA tB A B a b X base e₀ k) (bare : A.others = []) :
    let ρ := mergeRename (stemPairs a b [(A.y₁,A.y₂,A.ℓ,false)])
    let m₁ := m.mergeRegion (T.stemRegion tA A.n a b [(A.y₁,A.y₂,A.ℓ,false)]) (linkLegs A.n [(A.y₁,A.y₂,A.ℓ,false)])
      (stemPairs a b [(A.y₁,A.y₂,A.ℓ,false)])
    macroDenote T.alphabet m = macroDenote T.alphabet m₁ ∧ m₁.WellFormed ∧
    m₁.2.2.Perm ([copyNode T.L (B.n :: B.others),stripNode (T.strip tB) B.ℓ B.y₁ B.y₂ B.n] ++
      ([cornerNode (T.L.corner tB) B.ℓ a a] ++ X.map (renameNode ρ))) ∧
    (∀ x ∈ m.2.1.map Prod.fst, x ∉ [A.n,A.ℓ,b,A.y₂] → x ∈ m₁.2.1.map Prod.fst ∧ macroWord m₁ x = macroWord m x) ∧
    (∀ x ∈ m₁.2.1.map Prod.fst, x ∈ m.2.1.map Prod.fst) ∧
    m₁.1 = m.1 ∧
    ∀ (R : RouteTyping), TypedStep T R m m₁ := by
  intro ρ m₁
  obtain ⟨vℓ,vn,vy,vold,vbased⟩ := E.wordsA
  have names := E.namesIn T
  have ndAll := E.nd
  have sub : ∀ l : List ℕ, (∀ x, l.count x ≤ (graftNames A ++ graftNames B ++ [a,b]).count x) → l.Nodup :=
    fun l h => nodup_of_count_le ndAll h
  have stemEq : T.stemRegion tA A.n a b [(A.y₁,A.y₂,A.ℓ,false)] = T.graftSideNodes tA A a b := by
    simp [stemRegion,graftSideNodes,bare,linkNodes,linkEnd]
  have hn₀ : m.2.2.Perm (T.stemRegion tA A.n a b [(A.y₁,A.y₂,A.ℓ,false)] ++ (T.graftSideNodes tB B b a ++ X)) := by
    rw [stemEq,← List.append_assoc]; exact E.nodes
  have nd₀ : (a :: b :: (linkLegs A.n [(A.y₁,A.y₂,A.ℓ,false)] ++
      [(A.y₁,A.y₂,A.ℓ,false)].flatMap fun l => [l.1,l.2.1])).Nodup :=
    sub _ fun x => by
      simp only [linkLegs,List.flatMap_cons,List.flatMap_nil,List.append_nil,graftNames,List.count_cons,
        List.count_append,List.count_nil]
      omega
  have cw₀ : ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand tA) A.n [(A.y₁,A.y₂,A.ℓ,false)] := by
    refine ⟨fun e he => ?_,fun l hl => ?_⟩
    · simp only [linkLegs,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at he
      rcases he with rfl | rfl
      · exact vn
      · exact vℓ
    · rw [List.mem_singleton.mp hl]; exact ⟨vy,vold,vbased⟩
  obtain ⟨v₀,wf₀,n₀⟩ := T.mergeStem_spec m E.wf tA A.n a b [(A.y₁,A.y₂,A.ℓ,false)] _ hn₀ nd₀ cw₀ E.hostA E.hostB
  have ndP : ((stemPairs a b [(A.y₁,A.y₂,A.ℓ,false)]).map Prod.fst ++
      (stemPairs a b [(A.y₁,A.y₂,A.ℓ,false)]).map Prod.snd).Nodup :=
    sub _ fun x => by
      simp only [stemPairs,List.map_cons,List.map_nil,graftNames,List.count_cons,List.count_append,List.count_nil]
      omega
  have ρb : ρ b = a := mergeRename_snd _ ndP (a,b) (by simp [stemPairs])
  have sndEq : (stemPairs a b [(A.y₁,A.y₂,A.ℓ,false)]).map Prod.snd = [b,A.y₂] := by simp [stemPairs]
  have ρfix : ∀ x, x ≠ b → x ≠ A.y₂ → ρ x = x := fun x h₁ h₂ =>
    mergeRename_off_snd _ x (by rw [sndEq]; simp [h₁,h₂])
  -- the named ribbons of `B` and `a` are apart from the merged ribbons of `A`
  have nd12 : ([B.n,B.ℓ,B.y₁,B.y₂,a] ++ [A.n,A.ℓ,b,A.y₂]).Nodup := sub _ fun x => by
    simp only [graftNames,List.cons_append,List.nil_append,List.count_cons,List.count_append,List.count_nil]
    omega
  have apart : ∀ x ∈ [B.n,B.ℓ,B.y₁,B.y₂,a], ∀ c ∈ [A.n,A.ℓ,b,A.y₂], x ≠ c :=
    fun x hx c hc e => List.disjoint_of_nodup_append nd12 hx (e ▸ hc)
  have othNe : ∀ o ∈ B.others, o ∉ [A.n,A.ℓ,b,A.y₂] := fun o ho h => E.others o (List.mem_append_right _ ho) (by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    simp only [graftNames,List.mem_append,List.mem_cons,List.not_mem_nil,or_false]
    tauto)
  have fixB : ∀ x ∈ [B.n,B.ℓ,B.y₁,B.y₂,a], ρ x = x := fun x hx =>
    ρfix x (apart x hx b (by simp)) (apart x hx A.y₂ (by simp))
  have sideRen : (T.graftSideNodes tB B b a).map (renameNode ρ) =
      [copyNode T.L (B.n :: B.others),stripNode (T.strip tB) B.ℓ B.y₁ B.y₂ B.n,cornerNode (T.L.corner tB) B.ℓ a a] := by
    have hO : ∀ o ∈ B.others, ρ o = o := fun o ho =>
      ρfix o (fun e => othNe o ho (by simp [e])) (fun e => othNe o ho (by simp [e]))
    have e₁ : renameNode ρ (copyNode T.L (B.n :: B.others)) = copyNode T.L (B.n :: B.others) :=
      renameNode_eq_self ρ _ fun p hp => by
        simp only [copyNode,List.mem_map,List.mem_cons] at hp
        obtain ⟨x,hx,rfl⟩ := hp
        rcases hx with rfl | hx
        · exact fixB _ (by simp)
        · exact hO x hx
    have e₂ : renameNode ρ (stripNode (T.strip tB) B.ℓ B.y₁ B.y₂ B.n) = stripNode (T.strip tB) B.ℓ B.y₁ B.y₂ B.n :=
      renameNode_eq_self ρ _ fun p hp => by
        simp only [stripNode,List.mem_cons,List.not_mem_nil,or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl <;> exact fixB _ (by simp)
    have e₃ : renameNode ρ (cornerNode (T.L.corner tB) B.ℓ b a) = cornerNode (T.L.corner tB) B.ℓ a a := by
      simp only [renameNode,cornerNode,List.map_cons,List.map_nil,ρb,fixB B.ℓ (by simp),fixB a (by simp)]
    simp only [graftSideNodes,List.map_cons,List.map_nil,e₁,e₂,e₃]
  have hn₁ : m₁.2.2.Perm ([copyNode T.L (B.n :: B.others),stripNode (T.strip tB) B.ℓ B.y₁ B.y₂ B.n] ++
      ([cornerNode (T.L.corner tB) B.ℓ a a] ++ X.map (renameNode ρ))) := by
    refine n₀.trans ?_
    rw [List.map_append,sideRen]
    simp only [List.cons_append,List.nil_append]
    exact List.Perm.refl _
  have notIS : ∀ x, x ∉ [A.n,A.ℓ,b,A.y₂] → x ∉ linkLegs A.n [(A.y₁,A.y₂,A.ℓ,false)] ∧
      x ∉ (stemPairs a b [(A.y₁,A.y₂,A.ℓ,false)]).map Prod.snd := by
    intro x hx
    rw [sndEq]
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hx
    refine ⟨?_,?_⟩
    · simp only [linkLegs,List.mem_cons,List.not_mem_nil,or_false,not_or]; exact ⟨hx.1,hx.2.1⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]; exact ⟨hx.2.2.1,hx.2.2.2⟩
  refine ⟨v₀,wf₀,hn₁,fun x hx h => ⟨(Macro.mem_names_mergeRegion m _ _ _ x).mpr ⟨hx,(notIS x h).1,(notIS x h).2⟩,
    Macro.macroWord_mergeRegion m _ _ _ x (notIS x h).1 (notIS x h).2⟩,
    fun x hx => ((Macro.mem_names_mergeRegion m _ _ _ x).mp hx).1,rfl,fun R => ?_⟩
  -- the typing
  have nd6 : ([A.n,A.ℓ] ++ [A.y₁,A.y₂,a,b]).Nodup := sub _ fun x => by
    simp only [graftNames,List.cons_append,List.nil_append,List.count_cons,List.count_append,List.count_nil]
    omega
  have portsR : (portList (T.stemRegion tA A.n a b [(A.y₁,A.y₂,A.ℓ,false)])).Perm
      ([A.n,A.ℓ] ++ ([A.n,A.ℓ] ++ [A.y₁,A.y₂,a,b])) := by
    rw [stemEq,T.portList_graftSideNodes,bare,List.perm_iff_count]; intro v
    simp only [List.nil_append,List.cons_append,List.count_cons,List.count_nil]
    omega
  have nd2 : [A.n,A.ℓ].Nodup := nd6.sublist (List.sublist_append_left _ _)
  have out2 : ∀ x ∈ [A.n,A.ℓ], x ∉ [A.y₁,A.y₂,a,b] := fun x hx hb => List.disjoint_of_nodup_append nd6 hx hb
  have notI : ∀ x ∈ [A.y₁,A.y₂,a,b], x ∉ [A.n,A.ℓ] := fun x hx hb => List.disjoint_of_nodup_append nd6 hb hx
  have nd4 : [A.y₁,A.y₂,a,b].Nodup := (List.nodup_append.mp nd6).2.1
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true,
    not_false_eq_true] at nd4
  exact typedStep_mergeRegion T R m E.wf _ _ _
    ((List.sublist_append_left _ _).subperm.trans hn₀.symm.subperm) (count_two_of_perm portsR nd2 out2)
    (fun p hp => by
      simp only [stemPairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl | rfl
      · exact E.hostB.trans E.hostA.symm
      · exact vy)
    (fun p hp => by
      rw [sndEq]
      simp only [stemPairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl | rfl
      · refine ⟨notI a (by simp),?_⟩
        simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
        exact ⟨nd4.2.2,Ne.symm nd4.2.1.1⟩
      · refine ⟨notI A.y₁ (by simp),?_⟩
        simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
        exact ⟨nd4.1.2.2,nd4.1.1⟩)
    ndP

/-! ## The endpoint on its own host loop is cleared and deleted -/

/-- The endpoint `B` whose corner reads the host ribbon `a` it writes, closed: its stem cleared onto the legs of its
grafted decoders at the step `K`, then its corner deleted with its COPY leg. -/
def closeLoopSide (m : Macro) (t : Bool) (B : GraftSide) (a base K e₀ : ℕ) : Macro :=
  T.deleteLoop (T.clearOpt m t B.n [(B.y₁,B.y₂,B.ℓ,false)] (clearChain base K B.others 0) (sweepName base K 0)
    (chainOut (sweepName base K 0) (clearChain base K B.others 0)) e₀) t B.ℓ a
    ((clearChain base K B.others 0).map (·.2.1))

/-- **The endpoint `B` whose corner reads the host ribbon it writes** (Lemma 14.9): its stem is cleared onto the legs of
its grafted decoders and its corner is deleted with its COPY leg; the value is kept, the drawing stays well formed, it
holds the other nodes, the nodes of the clearing and the COPY node on the new legs, the other ribbons keep their names
and words, and the closing is a typed step. -/
theorem loopSide_close (m : Macro) (wf : m.WellFormed) (hq : (T.q : K) ≠ 0) (t : Bool) (B : GraftSide) (a : ℕ)
    (Y : List MacroVertex) (base K e₀ : ℕ)
    (hn : m.2.2.Perm ([copyNode T.L (B.n :: B.others),stripNode (T.strip t) B.ℓ B.y₁ B.y₂ B.n] ++
      ([cornerNode (T.L.corner t) B.ℓ a a] ++ Y)))
    (one : B.others ≠ []) (nd : (B.others ++ [B.n,B.ℓ,B.y₁,B.y₂]).Nodup) (ℓa : B.ℓ ≠ a) (na : B.n ≠ a)
    (aIn : a ∈ m.2.1.map Prod.fst) (wB : T.GraftSideWords (macroWord m) t B)
    (wO : ∀ o ∈ B.others, macroWord m o = [(T.L.strand t,false)]) (wa : macroWord m a = [(T.L.host,false)])
    (fresh : ∀ e ∈ m.2.1.map Prod.fst, e < base ∨ ∃ k' j, k' < K ∧ e = sweepName base k' j)
    (empty : m.1.word e₀ = []) (helen : e₀ < m.1.length)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) :
    macroDenote T.alphabet m = macroDenote T.alphabet (T.closeLoopSide m t B a base K e₀) ∧
    (T.closeLoopSide m t B a base K e₀).WellFormed ∧
    (∃ J, (T.closeLoopSide m t B a base K e₀).2.2.Perm
      (Y ++ J ++ [copyNode T.L ((clearChain base K B.others 0).map (·.2.1))])) ∧
    (∀ x ∈ m.2.1.map Prod.fst, x ∉ [B.n,B.ℓ,a] → x ∈ (T.closeLoopSide m t B a base K e₀).2.1.map Prod.fst ∧
      macroWord (T.closeLoopSide m t B a base K e₀) x = macroWord m x) ∧
    (∀ x ∈ (T.closeLoopSide m t B a base K e₀).2.1.map Prod.fst,
      x < base ∨ ∃ k' j, k' < K + 1 ∧ x = sweepName base k' j) ∧
    (∀ x ∈ (clearChain base K B.others 0).map (·.2.1),
      macroWord (T.closeLoopSide m t B a base K e₀) x = [(T.L.strand t,false)]) ∧
    ∀ (R : RouteTyping), T.PhysicalOne R → TypedStep T R m (T.closeLoopSide m t B a base K e₀) := by
  set m₂ := T.clearOpt m t B.n [(B.y₁,B.y₂,B.ℓ,false)] (clearChain base K B.others 0) (sweepName base K 0)
    (chainOut (sweepName base K 0) (clearChain base K B.others 0)) e₀ with hm₂
  obtain ⟨oy,hoy⟩ : ∃ oy, oy = (clearChain base K B.others 0).map (·.2.1) := ⟨_,rfl⟩
  have e₃ : T.closeLoopSide m t B a base K e₀ = T.deleteLoop m₂ t B.ℓ a oy := by rw [hoy]; rfl
  rw [e₃,← hoy]
  set m₃ := T.deleteLoop m₂ t B.ℓ a oy with hm₃
  obtain ⟨wℓ,wn,wy,oldY,basedY⟩ := wB
  have hnS : m.2.2.Perm ([copyNode T.L ((GraftSide.asSide B).n :: B.others),
      stripNode (T.strip t) (GraftSide.asSide B).ℓ (GraftSide.asSide B).y₁ (GraftSide.asSide B).y₂
        (GraftSide.asSide B).n] ++ ([cornerNode (T.L.corner t) B.ℓ a a] ++ Y)) := hn
  have spec := T.clearSide_spec m wf t (GraftSide.asSide B) B.others _ base K e₀ one hnS nd wℓ wn wO wy oldY basedY
    fresh empty helen mates
  simp only [GraftSide.asSide] at spec
  obtain ⟨v₂,wf₂,⟨J₂,n₂⟩,keep₂,fresh₂,legs₂,legsJ₂,ndoy,legsNe₂,-,-⟩ := spec
  rw [← hm₂] at v₂ wf₂ n₂ keep₂ fresh₂ legs₂
  rw [← hoy] at n₂ legs₂ legsJ₂ ndoy legsNe₂
  have kℓ : B.ℓ ∈ m₂.2.1.map Prod.fst ∧ macroWord m₂ B.ℓ = macroWord m B.ℓ := by
    have ℓn : B.ℓ ≠ B.n := fun e => by
      have := nd.sublist (List.sublist_append_right _ _)
      simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at this
      exact this.1.1 e.symm
    have ℓIn : B.ℓ ∈ m.2.1.map Prod.fst := wf.ports _ (hn.symm.subset (List.mem_append_left _
      (List.mem_cons_of_mem _ List.mem_cons_self))) (B.ℓ,false) (by simp [stripNode])
    exact keep₂ B.ℓ ℓIn ℓn
  have ka : a ∈ m₂.2.1.map Prod.fst ∧ macroWord m₂ a = macroWord m a := keep₂ a aIn (Ne.symm na)
  have newK : ∀ j, sweepName base K j ∉ m.2.1.map Prod.fst := sweepName_not_mem m base K fresh
  have ℓIn : B.ℓ ∈ m.2.1.map Prod.fst := wf.ports _ (hn.symm.subset (List.mem_append_left _
    (List.mem_cons_of_mem _ List.mem_cons_self))) (B.ℓ,false) (by simp [stripNode])
  have away : ∀ o ∈ oy, o ≠ B.ℓ ∧ o ≠ a := fun o ho => by
    obtain ⟨j,hj⟩ := legsJ₂ o ho
    exact ⟨fun e => newK j (hj ▸ e ▸ ℓIn),fun e => newK j (hj ▸ e ▸ aIn)⟩
  have p : m₂.2.2.Perm ([copyNode T.L (B.ℓ :: oy),cornerNode (T.L.corner t) B.ℓ a a] ++ (Y ++ J₂)) := by
    refine n₂.trans ?_
    rw [List.perm_iff_count]; intro v
    simp only [List.count_append,List.count_cons,List.count_nil,List.cons_append,List.nil_append,List.append_assoc]
    omega
  have subL : [copyNode T.L (B.ℓ :: oy),cornerNode (T.L.corner t) B.ℓ a a].Subperm m₂.2.2 :=
    (List.sublist_append_left _ _).subperm.trans p.symm.subperm
  obtain ⟨v₃,wf₃⟩ := T.macroDenote_deleteLoop m₂ wf₂ hq t B.ℓ a _ legsNe₂ subL ℓa away
    (by rw [kℓ.2]; exact wℓ) (by rw [ka.2]; exact wa) legs₂
  refine ⟨v₂.trans v₃,wf₃,⟨J₂,?_⟩,fun x hx hI => ?_,fun x hx => ?_,fun x hx => ?_,fun R P => ?_⟩
  · have er := eraseAll_perm [copyNode T.L (B.ℓ :: oy),cornerNode (T.L.corner t) B.ℓ a a] p
    rw [eraseAll_append_left] at er
    show (eraseAll m₂.2.2 [copyNode T.L (B.ℓ :: oy),cornerNode (T.L.corner t) B.ℓ a a] ++
      [copyNode T.L oy]).Perm _
    refine (er.append_right _).trans ?_
    simp only [List.append_assoc]
    exact List.Perm.refl _
  · simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hI
    obtain ⟨h₁,h₂,h₃⟩ := hI
    have a₂ := keep₂ x hx h₁
    have xI : x ∉ [B.ℓ,a] := by simp [h₂,h₃]
    refine ⟨(mem_names_replaceRegion m₂ _ _ _ _ x).mpr (Or.inl ⟨a₂.1,xI⟩),?_⟩
    rw [show m₃ = m₂.replaceRegion [copyNode T.L (B.ℓ :: oy),cornerNode (T.L.corner t) B.ℓ a a]
      [copyNode T.L oy] [B.ℓ,a] [] from rfl,macroWord_replaceRegion m₂ _ _ _ [] x xI (by simp),a₂.2]
  · rcases (mem_names_replaceRegion m₂ _ _ _ _ x).mp hx with ⟨h,-⟩ | h
    · exact fresh₂ x h
    · exact absurd h List.not_mem_nil
  · have hx' := hx
    obtain ⟨-,awa⟩ := away x hx
    have ax : x ∉ [B.ℓ,a] := by simp [(away x hx).1,awa]
    rw [show m₃ = m₂.replaceRegion [copyNode T.L (B.ℓ :: oy),cornerNode (T.L.corner t) B.ℓ a a]
      [copyNode T.L oy] [B.ℓ,a] [] from rfl,macroWord_replaceRegion m₂ _ _ _ [] x ax (by simp)]
    exact legs₂ x hx'
  · have t₂ : TypedStep T R m m₂ := T.clearSide_typed R P m wf t (GraftSide.asSide B) B.others _ base K e₀ one hnS nd
      wℓ wn wy oldY basedY fresh empty helen
    have t₃ : TypedStep T R m₂ m₃ := by
      refine typedStep_replaceRegion T R m₂ wf₂ _ _ [B.ℓ,a] [] subL (fun x hx => ?_)
        (fun e he => absurd he List.not_mem_nil) (fun v hv => ?_)
      · have c0 : ∀ y ∈ [B.ℓ,a], oy.count y = 0 := fun y hy => List.count_eq_zero_of_not_mem fun hm => by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
          rcases hy with rfl | rfl
          · exact (away _ hm).1 rfl
          · exact (away _ hm).2 rfl
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        have cU := c0 B.ℓ (by simp)
        have cw := c0 a (by simp)
        rcases hx with rfl | rfl <;>
          simp [portList,ports_copyNode,cornerNode,List.count_cons,List.count_nil,cU,cw,ℓa,Ne.symm ℓa]
      · simp only [List.mem_singleton] at hv
        subst hv
        exact P.copy _ _
    exact t₂.trans T t₃

end ReplayTable

end SymPlGH.Record.Direct
