module

public import SymPlGH.Even.Direct.Leaf.LeafWrittenGrafts
public import SymPlGH.Even.Direct.Leaf.LeafDigonCloseFacts
public import SymPlGH.Even.Direct.Leaf.LeafPetalTrack
public import SymPlGH.Even.Direct.PhysPart
public import SymPlGH.Even.Direct.Leaf.LeafNextGrafts
public import SymPlGH.Even.Direct.White.WhiteBigonChordSub

/-!
# The grafts of the sweep of the digon

See Lemmas 14.9 and 14.11. Along the sweep of a black leaf petal whose hub has degree
two, every leaf of the interval is grafted onto the COPY node of one endpoint: the decoders grafted onto the COPY node
of the hub are `sweepGraftsU`, those grafted onto the COPY node of the leaf `sweepGraftsV`, and their roots are the
other legs of the two COPY nodes at the end of the sweep (`sweepEndT_othersU_roots`, `sweepEndT_othersV_roots`). The
other nodes of the states of the sweep only grow, and their physical nodes grow by the nodes of the grafted decoders
(`sweepT_phys`). A clearing of a COPY node moves one strip onto each of its other legs, so the grafted decoders after
the clearing have the moved strips followed by their nodes (`clearGrafts_nodes`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

/-- The sweep over no leaves writes no grafts on the `U` side. -/
theorem sweepGraftsU_nil (s : Bool) (base n k y₁ : ℕ) : sweepGraftsU s base n k [] y₁ = [] := by
  cases n <;> rfl

/-- The sweep over no leaves writes no grafts on the `V` side. -/
theorem sweepGraftsV_nil (s : Bool) (base n k y₂ vIn : ℕ) : sweepGraftsV s base n k [] y₂ vIn = [] := by
  cases n <;> rfl

/-- **The other legs of the COPY node of the hub at the end of the sweep of the digon** are the roots of the decoders
grafted onto it, the last graft first, followed by those before. -/
theorem sweepEndT_othersU_roots (s : Bool) (base : ℕ) : ∀ (n k : ℕ) (fs : List FringeLeaf) (U V : GraftSide)
    (uOut vIn : ℕ), (sweepEndT s base n k fs U V uOut vIn).1.others =
      (sweepGraftsU s base n k fs U.y₁).map GraftedDecoder.root ++ U.others
  | 0, _, _, _, _, _, _ => rfl
  | _ + 1, _, [], _, _, _, _ => rfl
  | n + 1, k, f :: rest, U, V, uOut, vIn => by
      simp only [sweepEndT,sweepGraftsU]
      split_ifs with hf
      · rw [sweepEndT_othersU_roots s base n (k+1) rest _ V f.hostOut vIn]
        simp [graftOf]
      · exact sweepEndT_othersU_roots s base n (k+2) _ U _ uOut _

/-- **The other legs of the COPY node of the leaf at the end of the sweep of the digon** are those before, followed by
the roots of the decoders grafted onto it in the order of the sweep. -/
theorem sweepEndT_othersV_roots (s : Bool) (base : ℕ) : ∀ (n k : ℕ) (fs : List FringeLeaf) (U V : GraftSide)
    (uOut vIn : ℕ), (sweepEndT s base n k fs U V uOut vIn).2.1.others =
      V.others ++ (sweepGraftsV s base n k fs V.y₂ vIn).map GraftedDecoder.root
  | 0, _, _, _, _, _, _ => by simp [sweepEndT,sweepGraftsV]
  | _ + 1, _, [], _, _, _, _ => by simp [sweepEndT,sweepGraftsV]
  | n + 1, k, f :: rest, U, V, uOut, vIn => by
      simp only [sweepEndT,sweepGraftsV]
      split_ifs with hf
      · exact sweepEndT_othersV_roots s base n (k+1) rest _ V f.hostOut vIn
      · rw [sweepEndT_othersV_roots s base n (k+2) _ U _ uOut _]
        simp [graftOf]

/-- **The grafted decoders of one endpoint after the clearing of its COPY node** (Section 14): when the
roots of the grafts are the distinct old legs of the clearing chain `ts`, the nodes of the cleared grafts are the
strips moved by the clearing, followed by the nodes of the grafts. -/
theorem clearGrafts_nodes {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (t : Bool) (B : ℕ)
    (ts : List (ℕ × ℕ × ℕ)) (G : List GraftedDecoder) (roots : G.map GraftedDecoder.root = ts.map (·.1))
    (nd : (ts.map (·.1)).Nodup) (shores : ∀ g ∈ G, g.shore = t) :
    ((G.map (clearGraft B (revChain ts))).flatMap (GraftedDecoder.nodes T)).Perm
      (stripChain (T.strip t) B (revChain ts) ++ G.flatMap (GraftedDecoder.nodes T)) := by
  have ndR : ((revChain ts).map (·.1)).Nodup := by rw [revChain_fst]; exact List.nodup_reverse.mpr nd
  have one : ∀ g ∈ G, (clearGraft B (revChain ts) g).nodes T =
      linkNodes (T.strip t) (clearLeg (revChain ts) g.root) ((clearLinks B (revChain ts)).lookup g.root).toList ++
        g.nodes T := by
    intro g hg
    have mem : g.root ∈ (revChain ts).map (·.1) := by
      rw [revChain_fst,List.mem_reverse,← roots]; exact List.mem_map_of_mem hg
    obtain ⟨⟨y,w,r',fr⟩,hl,e₁,e₂,-⟩ := clearLinks_lookup B (revChain ts) g.root mem
    simp only at e₁ e₂
    subst e₁ e₂
    simp only [clearGraft,GraftedDecoder.nodes,hl,Option.toList_some,List.singleton_append,linkNodes,linkEnd,
      Bool.false_eq_true,↓reduceIte,shores g hg,List.cons_append,List.nil_append]
  have hG : (G.map (clearGraft B (revChain ts))).flatMap (GraftedDecoder.nodes T) =
      G.flatMap fun g => linkNodes (T.strip t) (clearLeg (revChain ts) g.root)
        ((clearLinks B (revChain ts)).lookup g.root).toList ++ g.nodes T := by
    rw [List.flatMap_map]
    exact List.flatMap_congr fun g hg => one g hg
  rw [hG,← revChain_sum (T.strip t) B ts nd]
  have split : ∀ (A C : GraftedDecoder → List MacroVertex) (l : List GraftedDecoder),
      (l.flatMap fun g => A g ++ C g).Perm (l.flatMap A ++ l.flatMap C) := by
    intro A C l
    induction l with
    | nil => exact List.Perm.refl _
    | cons a l ih =>
        simp only [List.flatMap_cons,List.append_assoc]
        refine List.Perm.append_left _ ?_
        refine (ih.append_left (C a)).trans ?_
        rw [← List.append_assoc,← List.append_assoc]
        exact List.perm_append_comm.append_right _
  refine (split _ _ G).trans (List.Perm.append_right _ ?_)
  have e : (G.flatMap fun g => linkNodes (T.strip t) (clearLeg (revChain ts) g.root)
      ((clearLinks B (revChain ts)).lookup g.root).toList) = (ts.map (·.1)).flatMap fun o =>
        linkNodes (T.strip t) (clearLeg (revChain ts) o) ((clearLinks B (revChain ts)).lookup o).toList := by
    rw [← roots,List.flatMap_map]
  rw [e]
  exact (List.reverse_perm _).symm.flatMap_right _

/-- Every graft written on the `U` side lies on the shore `s`. -/
theorem sweepGraftsU_shore (s : Bool) (base : ℕ) : ∀ (n k : ℕ) (fs : List FringeLeaf) (y₁ : ℕ),
    ∀ g ∈ sweepGraftsU s base n k fs y₁, g.shore = s
  | 0, _, _, _ => fun g h => absurd h List.not_mem_nil
  | _ + 1, _, [], _ => fun g h => absurd h List.not_mem_nil
  | n + 1, k, f :: rest, y₁ => by
      intro g hg
      simp only [sweepGraftsU] at hg
      split_ifs at hg with hf
      · rcases List.mem_append.mp hg with hg | hg
        · exact sweepGraftsU_shore s base n (k+1) rest _ g hg
        · rw [List.mem_singleton.mp hg]; exact hf
      · exact sweepGraftsU_shore s base n (k+2) _ y₁ g hg

/-- Without grafts onto the COPY node of the hub, the sweep of the digon leaves the hub as it was. -/
theorem sweepEndT_U_of_nil (s : Bool) (base : ℕ) : ∀ (n k : ℕ) (fs : List FringeLeaf) (U V : GraftSide)
    (uOut vIn : ℕ), sweepGraftsU s base n k fs U.y₁ = [] → (sweepEndT s base n k fs U V uOut vIn).1 = U
  | 0, _, _, _, _, _, _ => fun _ => rfl
  | _ + 1, _, [], _, _, _, _ => fun _ => rfl
  | n + 1, k, f :: rest, U, V, uOut, vIn => by
      intro h
      simp only [sweepGraftsU] at h
      simp only [sweepEndT]
      split_ifs with hf
      · simp [hf] at h
      · simp only [hf,↓reduceIte] at h
        exact sweepEndT_U_of_nil s base n (k+2) _ U _ uOut _ h

/-- Without grafts onto the COPY node of the leaf, the sweep of the digon leaves the leaf as it was. -/
theorem sweepEndT_V_of_nil (s : Bool) (base : ℕ) : ∀ (n k : ℕ) (fs : List FringeLeaf) (U V : GraftSide)
    (uOut vIn : ℕ), sweepGraftsV s base n k fs V.y₂ vIn = [] → (sweepEndT s base n k fs U V uOut vIn).2.1 = V
  | 0, _, _, _, _, _, _ => fun _ => rfl
  | _ + 1, _, [], _, _, _, _ => fun _ => rfl
  | n + 1, k, f :: rest, U, V, uOut, vIn => by
      intro h
      simp only [sweepGraftsV] at h
      simp only [sweepEndT]
      split_ifs with hf
      · simp only [hf,↓reduceIte] at h
        exact sweepEndT_V_of_nil s base n (k+1) rest _ V f.hostOut vIn h
      · simp [hf] at h

/-- **A ribbon with two ports on some nodes of a well-formed drawing is a port of none of the others.** -/
theorem notPort_of_twice (m : Macro) (wf : m.WellFormed) (A B : List MacroVertex) (hn : m.2.2.Perm (A ++ B)) (x : ℕ)
    (hx : x ∈ m.ribbonNames) (two : 2 ≤ (portList A).count x) : ∀ v ∈ B, ∀ p ∈ v.2, p.1 ≠ x := by
  intro v hv p hp e
  have t := wf.twice x hx
  have c : (m.2.2.flatMap fun v => v.2.map Prod.fst).count x = (portList A).count x + (portList B).count x := by
    rw [(hn.flatMap_right fun v => v.2.map Prod.fst).count_eq x,List.flatMap_append,List.count_append]
    rfl
  have pB : 0 < (portList B).count x :=
    List.count_pos_iff.mpr (List.mem_flatMap.mpr ⟨v,hv,List.mem_map.mpr ⟨p,hp,e⟩⟩)
  omega

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- The nodes of a leaf grafted with the strip `(y, y', g)` are physical and are those of its grafted decoder. -/
theorem physOf_graftNodes (f : FringeLeaf) (y y' g : ℕ) (dec : f.decoder ∈ T.decoders f.shore) (X : List MacroVertex) :
    (T.physOf (X ++ T.graftNodes f y y' g)).Perm (T.physOf X ++ (graftOf f y y' g).nodes T) := by
  rw [T.physOf_append,T.physOf_of_phys _ (T.graftNodes_phys f y y' g dec)]
  exact (T.graftNodes_perm f y y' g).append_left _

/-- **The other nodes along the sweep of the digon** (Lemma 14.9): from a state of the sweep at the step `k`, the sweep
of `n` leaves reaches the state at its end whose other nodes hold those before, and whose physical other nodes are
those before followed by the nodes of the decoders grafted onto the COPY nodes of the hub and of the leaf. -/
theorem sweepT_phys (s : Bool) (base e₀ : ℕ) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) :
    ∀ (n k : ℕ) (fs : List FringeLeaf) (m : Macro) (U V : GraftSide) (uIn uOut vIn : ℕ) (X : List MacroVertex),
      fs.length ≤ n → T.SweepStateT m s U V uIn uOut vIn fs base e₀ k X →
      ∃ X' : List MacroVertex, T.SweepStateT (T.sweepT s base e₀ n k fs m U V uIn vIn) s
        (sweepEndT s base n k fs U V uOut vIn).1 (sweepEndT s base n k fs U V uOut vIn).2.1 uIn
        (sweepEndT s base n k fs U V uOut vIn).2.2 (sweepEndT s base n k fs U V uOut vIn).2.2 [] base e₀
        (k + 2 * n) X' ∧ (∀ v ∈ X, v ∈ X') ∧
        (T.physOf X').Perm (T.physOf X ++ ((sweepGraftsU s base n k fs U.y₁).flatMap (GraftedDecoder.nodes T) ++
          (sweepGraftsV s base n k fs V.y₂ vIn).flatMap (GraftedDecoder.nodes T))) := by
  intro n
  induction n with
  | zero =>
      intro k fs m U V uIn uOut vIn X len St
      have : fs = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst this
      have hv : vIn = uOut := St.core.path
      subst hv
      exact ⟨X,St.mono T (by omega),fun _ h => h,by simp [sweepGraftsU,sweepGraftsV]⟩
  | succ n ih =>
      intro k fs m U V uIn uOut vIn X len St
      rcases fs with _ | ⟨f,rest⟩
      · have hv : vIn = uOut := St.core.path
        subst hv
        exact ⟨X,St.mono T (by omega),fun _ h => h,by simp [sweepGraftsU,sweepGraftsV]⟩
      have lenRest : rest.length ≤ n := by simpa using len
      have dec : f.decoder ∈ T.decoders f.shore := (St.core.leaves f List.mem_cons_self).1.member
      simp only [sweepT,sweepEndT,sweepGraftsU,sweepGraftsV]
      split_ifs with hf
      · have St' := T.sweepStateT_after_next m s U V uIn uOut vIn f rest base e₀ k X St hf
        obtain ⟨X',St'',sub,ph⟩ := ih (k+1) rest _ (graftNextAfter U base k) V uIn f.hostOut vIn _ lenRest St'
        refine ⟨X',St''.mono T (by omega),fun v hv => sub v (List.mem_append_left _ hv),ph.trans ?_⟩
        refine ((T.physOf_graftNodes f U.y₁ (sweepName base k 0) (sweepName base k 1) dec X).append_right _).trans ?_
        simp only [graftNextAfter,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]
        rw [List.perm_iff_count]; intro x; simp only [List.count_append]; omega
      · have hf' : f.shore = !s := by cases hs : f.shore <;> cases s <;> simp_all
        by_cases ne : rest = []
        · subst ne
          have hv : vIn = f.hostOut := St.core.path.2
          subst hv
          have p0 : T.passOpt m (!s) (sweepPassName base k []) [] (linkEnd f.leg f.links) f.hostIn f.hostOut
              f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀ = m := by
            simp [passOpt]
          simp only [p0,passedLeaf_nil,List.map_nil,shiftPath,sweepGraftsU_nil,sweepGraftsV_nil]
          have St₁ : T.SweepStateT m s U V uIn uOut f.hostOut ([] ++ [f]) base e₀ (k+1) X :=
            St.mono T (Nat.le_succ k)
          have St₂ := T.sweepStateT_graft_next m s U V uIn uOut f.hostOut [] f base e₀ (k+1) X St₁ hf'
          obtain ⟨X',St'',sub,ph⟩ := ih (k+2) [] _ U (graftNext V base (k+1)) uIn uOut f.hostIn _
            (Nat.zero_le _) St₂
          refine ⟨X',St''.mono T (by omega),fun v hv => sub v (List.mem_append_left _ hv),ph.trans ?_⟩
          simp only [sweepGraftsU_nil,sweepGraftsV_nil,List.flatMap_nil,List.append_nil,List.nil_append,
            List.flatMap_cons]
          exact T.physOf_graftNodes f _ _ _ dec X
        · have p0 : T.passOpt m (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn
              f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀ =
              T.passStep m (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn
              f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀ := by
            simp only [passOpt,ne,↓reduceIte]
          simp only [p0]
          obtain ⟨-,St₁⟩ := T.sweepStateT_pass_next m s U V uIn uOut vIn f rest base e₀ k X St hf' ne mates
          have hfp : (passedLeaf rest f (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) vIn).shore =
              !s := hf'
          have St₂ := T.sweepStateT_graft_next _ s U V uIn f.hostIn vIn _ _ base e₀ (k+1) _ St₁ hfp
          obtain ⟨X',St'',sub,ph⟩ := ih (k+2) _ _ U (graftNext V base (k+1)) uIn f.hostIn _ _ (by
            rw [shiftPath_length,List.length_map]; exact lenRest) St₂
          have uOutEq : f.hostIn = uOut := St.core.path.1
          subst uOutEq
          refine ⟨X',St''.mono T (by omega),fun v hv => sub v (List.mem_append_left _ (List.mem_append_left _ hv)),
            ph.trans ?_⟩
          have decP : (passedLeaf rest f (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) vIn).decoder ∈
              T.decoders (passedLeaf rest f (sweepName base k 3) (sweepName base k 4) (sweepName base k 5)
                vIn).shore := dec
          refine ((T.physOf_graftNodes _ _ _ _ decP _).append_right _).trans ?_
          rw [T.physOf_append,T.physOf_of_nonPhys [bundleNode e₀ (m.crossAt (pathCrossings rest)) (sweepName base k 5)
            (pathCrossings rest),unbundleNode e₀ (m.crossAt (pathCrossings rest)) (sweepName base k 4)
            (sweepPassName base k rest) (pathCrossings rest)] (by
              intro v hv
              simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
              rcases hv with rfl | rfl <;> rfl),List.append_nil]
          simp only [graftNext,List.flatMap_cons]
          rw [List.perm_iff_count]; intro x; simp only [List.count_append]; omega

/-- **Both endpoints grafted, on the physical nodes** (Lemma 14.9): the stem of the leaf is cleared onto its grafts at
the step `k`, that of the hub at the step `k + 1`, and the face is deleted. -/
theorem physOf_closeDigonBoth (m : Macro) (s : Bool) (U V : GraftSide) (uIn w base k e₀ : ℕ) (P : List MacroVertex)
    (h : (T.physOf m.2.2).Perm (T.graftSideNodes s U uIn w ++ T.graftSideNodes (!s) V w uIn ++ P)) :
    (T.physOf (T.closeDigonBoth m s U V uIn w base k e₀).2.2).Perm
      (P ++ (stripChain (T.strip (!s)) (sweepName base k 0) (revChain (clearChain base k V.others 0)) ++
        stripChain (T.strip s) (sweepName base (k+1) 0) (revChain (clearChain base (k+1) U.others 0))) ++
        [copyNode T.L ((clearChain base k V.others 0).map (·.2.1)),
          copyNode T.L ((clearChain base (k+1) U.others 0).map (·.2.1))]) := by
  set tsV := clearChain base k V.others 0 with htsV
  set tsU := clearChain base (k+1) U.others 0 with htsU
  set cV := stripChain (T.strip (!s)) (sweepName base k 0) (revChain tsV) with hcV
  set cU := stripChain (T.strip s) (sweepName base (k+1) 0) (revChain tsU) with hcU
  set m₁ := T.clearOpt m (!s) V.n [(V.y₁,V.y₂,V.ℓ,false)] tsV (sweepName base k 0)
    (chainOut (sweepName base k 0) tsV) e₀ with hm₁
  have h₁ : (T.physOf m₁.2.2).Perm ((T.graftSideNodes s U uIn w ++ [cornerNode (T.L.corner (!s)) V.ℓ w uIn] ++ P) ++
      (cV ++ [copyNode T.L (V.ℓ :: tsV.map (·.2.1))])) := by
    refine (T.physOf_step (R := copyNode T.L (V.n :: V.others) :: linkNodes (T.strip (!s)) V.n
      [(V.y₁,V.y₂,V.ℓ,false)]) (P := T.graftSideNodes s U uIn w ++ [cornerNode (T.L.corner (!s)) V.ℓ w uIn] ++ P)
      (fun v hv => ?_) (h.trans ?_) (fun X hn => T.physOf_clearOpt m (!s) V.n V.others _ tsV _ _ e₀ X hn
        (clearChain_fst base k _ 0) rfl)).trans (List.Perm.of_eq ?_)
    · rcases List.mem_cons.mp hv with rfl | hv
      · exact T.physNode_copy _
      · exact T.physNode_linkNodes _ _ _ v hv
    · rw [List.perm_iff_count]; intro v
      simp only [graftSideNodes,linkNodes,Bool.false_eq_true,↓reduceIte,List.count_append,List.count_cons,
        List.count_nil,List.cons_append,List.nil_append]
      omega
    · simp only [clearOthers,List.cons_ne_nil,↓reduceIte,linkEnd,hcV]
  set m₂ := T.clearOpt m₁ s U.n [(U.y₁,U.y₂,U.ℓ,false)] tsU (sweepName base (k+1) 0)
    (chainOut (sweepName base (k+1) 0) tsU) e₀ with hm₂
  have h₂ : (T.physOf m₂.2.2).Perm (([cornerNode (T.L.corner s) U.ℓ uIn w,cornerNode (T.L.corner (!s)) V.ℓ w uIn] ++
      P ++ (cV ++ [copyNode T.L (V.ℓ :: tsV.map (·.2.1))])) ++ (cU ++ [copyNode T.L (U.ℓ :: tsU.map (·.2.1))])) := by
    refine (T.physOf_step (R := copyNode T.L (U.n :: U.others) :: linkNodes (T.strip s) U.n [(U.y₁,U.y₂,U.ℓ,false)])
      (P := [cornerNode (T.L.corner s) U.ℓ uIn w,cornerNode (T.L.corner (!s)) V.ℓ w uIn] ++ P ++
        (cV ++ [copyNode T.L (V.ℓ :: tsV.map (·.2.1))])) (fun v hv => ?_) (h₁.trans ?_)
      (fun X hn => T.physOf_clearOpt m₁ s U.n U.others _ tsU _ _ e₀ X hn
        (clearChain_fst base (k+1) _ 0) rfl)).trans (List.Perm.of_eq ?_)
    · rcases List.mem_cons.mp hv with rfl | hv
      · exact T.physNode_copy _
      · exact T.physNode_linkNodes _ _ _ v hv
    · rw [List.perm_iff_count]; intro v
      simp only [graftSideNodes,linkNodes,Bool.false_eq_true,↓reduceIte,List.count_append,List.count_cons,
        List.count_nil,List.cons_append,List.nil_append]
    · simp only [clearOthers,List.cons_ne_nil,↓reduceIte,linkEnd,hcU]
  have h₃ := T.physOf_step (m := m₂)
    (m' := T.deleteFace m₂ (!s) V.ℓ U.ℓ uIn w (tsV.map (·.2.1)) (tsU.map (·.2.1)))
    (R := T.deleteFaceNodes (!s) V.ℓ U.ℓ uIn w (tsV.map (·.2.1)) (tsU.map (·.2.1)))
    (P := P ++ (cV ++ cU))
    (fun v hv => by
      simp only [deleteFaceNodes,List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact T.physNode_copy _
      · exact T.physNode_corner _ _ _ _
      · exact T.physNode_corner _ _ _ _
      · exact T.physNode_copy _)
    (h₂.trans (by
      rw [List.perm_iff_count]; intro v
      simp only [deleteFaceNodes,Bool.not_not,List.count_append,List.count_cons,List.count_nil,List.cons_append,
        List.nil_append]
      omega))
    (fun X hn => by
      unfold deleteFace
      refine (T.physOf_replaceRegion m₂ _ _ _ _ X hn).trans (List.Perm.of_eq ?_)
      rw [T.physOf_of_phys [copyNode T.L (tsV.map (·.2.1)),copyNode T.L (tsU.map (·.2.1))] (fun v hv => by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
        rcases hv with rfl | rfl <;> exact T.physNode_copy _)])
  unfold closeDigonBoth
  exact h₃

/-- **An endpoint on its own host loop, closed, on the physical nodes** (Lemma 14.9): its stem is cleared onto its
grafts at the step `K` and its corner is deleted with its COPY leg. -/
theorem physOf_closeLoopSide (m : Macro) (t : Bool) (B : GraftSide) (a base K e₀ : ℕ) (P : List MacroVertex)
    (h : (T.physOf m.2.2).Perm ([copyNode T.L (B.n :: B.others),stripNode (T.strip t) B.ℓ B.y₁ B.y₂ B.n,
      cornerNode (T.L.corner t) B.ℓ a a] ++ P)) :
    (T.physOf (T.closeLoopSide m t B a base K e₀).2.2).Perm
      (P ++ stripChain (T.strip t) (sweepName base K 0) (revChain (clearChain base K B.others 0)) ++
        [copyNode T.L ((clearChain base K B.others 0).map (·.2.1))]) := by
  set ts := clearChain base K B.others 0 with hts
  set c := stripChain (T.strip t) (sweepName base K 0) (revChain ts) with hc
  set m₁ := T.clearOpt m t B.n [(B.y₁,B.y₂,B.ℓ,false)] ts (sweepName base K 0) (chainOut (sweepName base K 0) ts) e₀
    with hm₁
  have h₁ : (T.physOf m₁.2.2).Perm (([cornerNode (T.L.corner t) B.ℓ a a] ++ P) ++
      (c ++ [copyNode T.L (B.ℓ :: ts.map (·.2.1))])) := by
    refine (T.physOf_step (R := copyNode T.L (B.n :: B.others) :: linkNodes (T.strip t) B.n [(B.y₁,B.y₂,B.ℓ,false)])
      (P := [cornerNode (T.L.corner t) B.ℓ a a] ++ P) (fun v hv => ?_) (h.trans ?_)
      (fun X hn => T.physOf_clearOpt m t B.n B.others _ ts _ _ e₀ X hn (clearChain_fst base K _ 0) rfl)).trans
      (List.Perm.of_eq ?_)
    · rcases List.mem_cons.mp hv with rfl | hv
      · exact T.physNode_copy _
      · exact T.physNode_linkNodes _ _ _ v hv
    · rw [List.perm_iff_count]; intro v
      simp only [linkNodes,Bool.false_eq_true,↓reduceIte,List.count_append,List.count_cons,List.count_nil,
        List.cons_append,List.nil_append]
    · simp only [clearOthers,List.cons_ne_nil,↓reduceIte,linkEnd,hc]
  have h₂ := T.physOf_step (m := m₁) (m' := T.deleteLoop m₁ t B.ℓ a (ts.map (·.2.1)))
    (R := [copyNode T.L (B.ℓ :: ts.map (·.2.1)),cornerNode (T.L.corner t) B.ℓ a a]) (P := P ++ c)
    (fun v hv => by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl | rfl
      · exact T.physNode_copy _
      · exact T.physNode_corner _ _ _ _)
    (h₁.trans (by
      rw [List.perm_iff_count]; intro v
      simp only [List.count_append,List.count_cons,List.count_nil,List.cons_append,List.nil_append]
      omega))
    (fun X hn => by
      unfold deleteLoop
      refine (T.physOf_replaceRegion m₁ _ _ _ _ X hn).trans (List.Perm.of_eq ?_)
      rw [T.physOf_of_phys [copyNode T.L (ts.map (·.2.1))] (fun v hv => by
        rw [List.mem_singleton.mp hv]; exact T.physNode_copy _)])
  unfold closeLoopSide
  exact h₂

/-- **The endpoint of the leaf without graft merged into the host identity, then the hub closed on its host loop, on
the physical nodes** (Lemma 14.9), when the merge fixes the nodes `P` and the named ribbons of the hub. -/
theorem physOf_closeDigonV (m : Macro) (s : Bool) (U V : GraftSide) (uIn w base k e₀ : ℕ) (P : List MacroVertex)
    (bareV : V.others = [])
    (h : (T.physOf m.2.2).Perm (T.graftSideNodes s U uIn w ++ T.graftSideNodes (!s) V w uIn ++ P))
    (fixU : ∀ x ∈ U.n :: U.ℓ :: U.y₁ :: U.y₂ :: U.others, x ≠ uIn ∧ x ≠ V.y₂) (wu : w ≠ uIn) (wy : w ≠ V.y₂)
    (fixP : ∀ v ∈ P, renameNode (mergeRename (stemPairs w uIn [(V.y₁,V.y₂,V.ℓ,false)])) v = v) :
    (T.physOf (T.closeDigonV m s U V uIn w base k e₀).2.2).Perm
      (P ++ stripChain (T.strip s) (sweepName base k 0) (revChain (clearChain base k U.others 0)) ++
        [copyNode T.L ((clearChain base k U.others 0).map (·.2.1))]) := by
  set ρ := mergeRename (stemPairs w uIn [(V.y₁,V.y₂,V.ℓ,false)]) with hρ
  have ρoff : ∀ x, x ≠ uIn → x ≠ V.y₂ → ρ x = x := fun x h₁ h₂ => mergeRename_off_snd _ x (by
    simp only [stemPairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false]
    intro h; rcases h with h | h
    · exact h₁ h
    · exact h₂ h)
  have ρu : ρ uIn = w := by simp [hρ,stemPairs,mergeRename_cons]
  have h₁ := T.physOf_mergeStep (m := m) (R := T.stemRegion (!s) V.n w uIn [(V.y₁,V.y₂,V.ℓ,false)])
    (P := T.graftSideNodes s U uIn w ++ P) (linkLegs V.n [(V.y₁,V.y₂,V.ℓ,false)])
    (stemPairs w uIn [(V.y₁,V.y₂,V.ℓ,false)])
    (fun v hv => by
      simp only [stemRegion,linkNodes,Bool.false_eq_true,↓reduceIte,linkEnd,List.cons_append,List.nil_append,
        List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl | rfl | rfl
      · exact T.physNode_copy _
      · exact T.physNode_strip _ _ _ _ _
      · exact T.physNode_corner _ _ _ _)
    (h.trans (by
      rw [List.perm_iff_count]; intro v
      simp only [graftSideNodes,stemRegion,bareV,linkNodes,Bool.false_eq_true,↓reduceIte,linkEnd,List.count_append,
        List.count_cons,List.count_nil,List.cons_append,List.nil_append]
      omega))
  have eU : (T.graftSideNodes s U uIn w ++ P).map (renameNode ρ) =
      [copyNode T.L (U.n :: U.others),stripNode (T.strip s) U.ℓ U.y₁ U.y₂ U.n,cornerNode (T.L.corner s) U.ℓ w w] ++
        P := by
    have fx : ∀ x ∈ U.n :: U.ℓ :: U.y₁ :: U.y₂ :: U.others, ρ x = x := fun x hx =>
      ρoff x (fixU x hx).1 (fixU x hx).2
    rw [List.map_append,(List.map_congr_left fixP).trans (List.map_id P)]
    simp only [graftSideNodes,List.map_cons,List.map_nil,renameNode_copyNode,renameNode_stripNode,
      renameNode_cornerNode,ρu,ρoff w wu wy]
    rw [fx U.n (by simp),fx U.ℓ (by simp),fx U.y₁ (by simp),fx U.y₂ (by simp),
      (List.map_congr_left fun x hx => fx x (by simp [hx])).trans (List.map_id U.others)]
  rw [eU] at h₁
  unfold closeDigonV
  exact T.physOf_closeLoopSide _ s U w base k e₀ P h₁

/-- **The endpoint of the hub without graft merged into the host identity, then the leaf closed on its host loop, on
the physical nodes** (Lemma 14.9), when the merge fixes the nodes `P` and the named ribbons of the leaf. -/
theorem physOf_closeDigonU (m : Macro) (s : Bool) (U V : GraftSide) (uIn w base k e₀ : ℕ) (P : List MacroVertex)
    (bareU : U.others = [])
    (h : (T.physOf m.2.2).Perm (T.graftSideNodes s U uIn w ++ T.graftSideNodes (!s) V w uIn ++ P))
    (fixV : ∀ x ∈ V.n :: V.ℓ :: V.y₁ :: V.y₂ :: V.others, x ≠ w ∧ x ≠ U.y₂) (uw : uIn ≠ w) (uy : uIn ≠ U.y₂)
    (fixP : ∀ v ∈ P, renameNode (mergeRename (stemPairs uIn w [(U.y₁,U.y₂,U.ℓ,false)])) v = v) :
    (T.physOf (T.closeDigonU m s U V uIn w base k e₀).2.2).Perm
      (P ++ stripChain (T.strip (!s)) (sweepName base k 0) (revChain (clearChain base k V.others 0)) ++
        [copyNode T.L ((clearChain base k V.others 0).map (·.2.1))]) := by
  set ρ := mergeRename (stemPairs uIn w [(U.y₁,U.y₂,U.ℓ,false)]) with hρ
  have ρoff : ∀ x, x ≠ w → x ≠ U.y₂ → ρ x = x := fun x h₁ h₂ => mergeRename_off_snd _ x (by
    simp only [stemPairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false]
    intro h; rcases h with h | h
    · exact h₁ h
    · exact h₂ h)
  have ρw : ρ w = uIn := by simp [hρ,stemPairs,mergeRename_cons]
  have h₁ := T.physOf_mergeStep (m := m) (R := T.stemRegion s U.n uIn w [(U.y₁,U.y₂,U.ℓ,false)])
    (P := T.graftSideNodes (!s) V w uIn ++ P) (linkLegs U.n [(U.y₁,U.y₂,U.ℓ,false)])
    (stemPairs uIn w [(U.y₁,U.y₂,U.ℓ,false)])
    (fun v hv => by
      simp only [stemRegion,linkNodes,Bool.false_eq_true,↓reduceIte,linkEnd,List.cons_append,List.nil_append,
        List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl | rfl | rfl
      · exact T.physNode_copy _
      · exact T.physNode_strip _ _ _ _ _
      · exact T.physNode_corner _ _ _ _)
    (h.trans (by
      rw [List.perm_iff_count]; intro v
      simp only [graftSideNodes,stemRegion,bareU,linkNodes,Bool.false_eq_true,↓reduceIte,linkEnd,List.count_append,
        List.count_cons,List.count_nil,List.cons_append,List.nil_append]))
  have eV : (T.graftSideNodes (!s) V w uIn ++ P).map (renameNode ρ) =
      [copyNode T.L (V.n :: V.others),stripNode (T.strip (!s)) V.ℓ V.y₁ V.y₂ V.n,
        cornerNode (T.L.corner (!s)) V.ℓ uIn uIn] ++ P := by
    have fx : ∀ x ∈ V.n :: V.ℓ :: V.y₁ :: V.y₂ :: V.others, ρ x = x := fun x hx =>
      ρoff x (fixV x hx).1 (fixV x hx).2
    rw [List.map_append,(List.map_congr_left fixP).trans (List.map_id P)]
    simp only [graftSideNodes,List.map_cons,List.map_nil,renameNode_copyNode,renameNode_stripNode,
      renameNode_cornerNode,ρw,ρoff uIn uw uy]
    rw [fx V.n (by simp),fx V.ℓ (by simp),fx V.y₁ (by simp),fx V.y₂ (by simp),
      (List.map_congr_left fun x hx => fx x (by simp [hx])).trans (List.map_id V.others)]
  rw [eV] at h₁
  unfold closeDigonU
  exact T.physOf_closeLoopSide _ (!s) V uIn base k e₀ P h₁

/-- **Neither endpoint grafted, on the physical nodes** (Lemma 14.9): the endpoint of the leaf merged into the host
identity, the chain of the hub contracted and the lone corner of the hub deleted with its COPY node leave the nodes `P`
when both merges fix them. -/
theorem physOf_closeDigonNone (m : Macro) (s : Bool) (U V : GraftSide) (uIn w : ℕ) (P : List MacroVertex)
    (bareU : U.others = []) (bareV : V.others = [])
    (h : (T.physOf m.2.2).Perm (T.graftSideNodes s U uIn w ++ T.graftSideNodes (!s) V w uIn ++ P))
    (fixU : ∀ x ∈ [U.n,U.ℓ,U.y₁,U.y₂], x ≠ uIn ∧ x ≠ V.y₂) (wu : w ≠ uIn) (wy : w ≠ V.y₂)
    (fixP : ∀ v ∈ P, renameNode (mergeRename (stemPairs w uIn [(V.y₁,V.y₂,V.ℓ,false)])) v = v)
    (fixP₂ : ∀ v ∈ P, renameNode (mergeRename (chainPairs [(U.y₁,U.y₂,U.ℓ,false)])) v = v)
    (ℓU : U.ℓ ≠ U.y₂) (wU : w ≠ U.y₂) :
    (T.physOf (T.closeDigonNone m s U V uIn w).2.2).Perm P := by
  set ρ := mergeRename (stemPairs w uIn [(V.y₁,V.y₂,V.ℓ,false)]) with hρ
  have ρoff : ∀ x, x ≠ uIn → x ≠ V.y₂ → ρ x = x := fun x h₁ h₂ => mergeRename_off_snd _ x (by
    simp only [stemPairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false]
    intro h; rcases h with h | h
    · exact h₁ h
    · exact h₂ h)
  have ρu : ρ uIn = w := by simp [hρ,stemPairs,mergeRename_cons]
  set m₁ := m.mergeRegion (T.stemRegion (!s) V.n w uIn [(V.y₁,V.y₂,V.ℓ,false)])
    (linkLegs V.n [(V.y₁,V.y₂,V.ℓ,false)]) (stemPairs w uIn [(V.y₁,V.y₂,V.ℓ,false)]) with hm₁
  have h₁ := T.physOf_mergeStep (m := m) (R := T.stemRegion (!s) V.n w uIn [(V.y₁,V.y₂,V.ℓ,false)])
    (P := T.graftSideNodes s U uIn w ++ P) (linkLegs V.n [(V.y₁,V.y₂,V.ℓ,false)])
    (stemPairs w uIn [(V.y₁,V.y₂,V.ℓ,false)])
    (fun v hv => by
      simp only [stemRegion,linkNodes,Bool.false_eq_true,↓reduceIte,linkEnd,List.cons_append,List.nil_append,
        List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl | rfl | rfl
      · exact T.physNode_copy _
      · exact T.physNode_strip _ _ _ _ _
      · exact T.physNode_corner _ _ _ _)
    (h.trans (by
      rw [List.perm_iff_count]; intro v
      simp only [graftSideNodes,stemRegion,bareV,linkNodes,Bool.false_eq_true,↓reduceIte,linkEnd,List.count_append,
        List.count_cons,List.count_nil,List.cons_append,List.nil_append]
      omega))
  have eU : (T.graftSideNodes s U uIn w ++ P).map (renameNode ρ) =
      [copyNode T.L [U.n],stripNode (T.strip s) U.ℓ U.y₁ U.y₂ U.n,cornerNode (T.L.corner s) U.ℓ w w] ++ P := by
    have fx : ∀ x ∈ [U.n,U.ℓ,U.y₁,U.y₂], ρ x = x := fun x hx => ρoff x (fixU x hx).1 (fixU x hx).2
    rw [List.map_append,(List.map_congr_left fixP).trans (List.map_id P)]
    simp only [graftSideNodes,bareU,List.map_cons,List.map_nil,renameNode_copyNode,renameNode_stripNode,
      renameNode_cornerNode,ρu,ρoff w wu wy]
    rw [fx U.n (by simp),fx U.ℓ (by simp),fx U.y₁ (by simp),fx U.y₂ (by simp)]
  rw [eU] at h₁
  -- the chain of the hub contracted at its one-leg COPY node
  set σ := mergeRename (chainPairs [(U.y₁,U.y₂,U.ℓ,false)]) with hσ
  have σoff : ∀ x, x ≠ U.y₂ → σ x = x := fun x hx => mergeRename_off_snd _ x (by
    simp only [chainPairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false]
    exact fun h => hx h)
  have h₂ := T.physOf_mergeStep (m := m₁) (R := copyNode T.L [U.n] :: linkNodes (T.strip s) U.n
    [(U.y₁,U.y₂,U.ℓ,false)]) (P := [cornerNode (T.L.corner s) U.ℓ w w] ++ P)
    (linkLegs U.n [(U.y₁,U.y₂,U.ℓ,false)]).dropLast (chainPairs [(U.y₁,U.y₂,U.ℓ,false)])
    (fun v hv => by
      rcases List.mem_cons.mp hv with rfl | hv
      · exact T.physNode_copy _
      · exact T.physNode_linkNodes _ _ _ v hv)
    (h₁.trans (by
      simp only [linkNodes,Bool.false_eq_true,↓reduceIte,List.cons_append,List.nil_append]
      exact List.Perm.refl _))
  have eC : ([cornerNode (T.L.corner s) U.ℓ w w] ++ P).map (renameNode σ) =
      [cornerNode (T.L.corner s) U.ℓ w w] ++ P := by
    rw [List.map_append,(List.map_congr_left fixP₂).trans (List.map_id P)]
    simp only [List.map_cons,List.map_nil,renameNode_cornerNode,σoff U.ℓ ℓU,σoff w wU]
  rw [eC] at h₂
  set m₂ := T.dropChain m₁ s U.n [(U.y₁,U.y₂,U.ℓ,false)] with hm₂
  have h₂' : (T.physOf m₂.2.2).Perm ([cornerNode (T.L.corner s) U.ℓ w w] ++ P ++ [copyNode T.L [U.ℓ]]) := by
    have e : m₂.2.2 = (m₁.mergeRegion (copyNode T.L [U.n] :: linkNodes (T.strip s) U.n [(U.y₁,U.y₂,U.ℓ,false)])
        (linkLegs U.n [(U.y₁,U.y₂,U.ℓ,false)]).dropLast (chainPairs [(U.y₁,U.y₂,U.ℓ,false)])).2.2 ++
          [copyNode T.L [linkEnd U.n [(U.y₁,U.y₂,U.ℓ,false)]]] := rfl
    rw [e,T.physOf_append,T.physOf_of_phys [copyNode T.L [linkEnd U.n [(U.y₁,U.y₂,U.ℓ,false)]]] (fun v hv => by
      rw [List.mem_singleton.mp hv]; exact T.physNode_copy _)]
    exact h₂.append_right _
  have h₃ := T.physOf_step (m := m₂) (m' := T.deleteLoneCorner m₂ s U.ℓ w)
    (R := [copyNode T.L [U.ℓ],cornerNode (T.L.corner s) U.ℓ w w]) (P := P)
    (fun v hv => by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl | rfl
      · exact T.physNode_copy _
      · exact T.physNode_corner _ _ _ _)
    (h₂'.trans (by
      rw [List.perm_iff_count]; intro v
      simp only [List.count_append,List.count_cons,List.count_nil,List.cons_append,List.nil_append]
      omega))
    (fun X hn => by
      unfold deleteLoneCorner
      refine (T.physOf_replaceRegion m₂ _ _ _ _ X hn).trans (List.Perm.of_eq ?_)
      rw [T.physOf_nil,List.append_nil])
  rw [List.append_nil] at h₃
  unfold closeDigonNone
  exact h₃

/-- **The physical nodes after the digon** (Lemmas 14.9, 14.11 and 14.22): when the nodes outside the region of the
petal are not physical, the physical nodes written by the digon are its detached COPY nodes and the nodes of their
grafted decoders. -/
theorem tag2WriteDigon_physOf (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (rr : M.rot (M.rot (M.face d)) = M.face d) (b : ℕ)
    (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (rest : T.physOf (blackDigonRest T M hostIn legs old root stem fringe d) = []) :
    (T.physOf (T.tag2WriteDigon M hostIn root stem fringe d b m).2.2).Perm
      ((detachedDigon M hostIn root stem fringe d b).map (copyNode T.L) ++
        (graftsDigon M hostIn root stem fringe d b).flatMap (GraftedDecoder.nodes T)) := by
  obtain ⟨-,⟨X,St,pX,bV,bU⟩,-⟩ := T.digonPrepare_state_rest M m hostIn legs physical old root stem fringe W d bl rr b
    hb mates
  rw [rest,List.map_nil,List.map_nil] at pX
  obtain ⟨X',St',sub,pX'⟩ := T.sweepT_phys (M.shore (M.face d)) b m.1.length mates
    (tag1Interval M hostIn fringe d b).length 8 (tag1Interval M hostIn fringe d b) _ _ _ _ _ _ X le_rfl St
  rw [pX,List.nil_append] at pX'
  have DE := St'.ends_uv
  set s := M.shore (M.face d) with hs
  set n := (tag1Interval M hostIn fringe d b).length with hn
  set E := sweepEndT s b n 8 (tag1Interval M hostIn fringe d b) (leafSide (root (M.face d)) (stem (M.face d)) b 4)
    (leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1)
    (hostName (M.name (M.face d))) (passIn (fringe d) (hostIn d) (hostName (M.name d))) with hE
  set Ug := sweepGraftsU s b n 8 (tag1Interval M hostIn fringe d b) (sweepName b 4 1) with hUg
  set Vg := sweepGraftsV s b n 8 (tag1Interval M hostIn fringe d b) (sweepName b 1 2)
    (passIn (fringe d) (hostIn d) (hostName (M.name d))) with hVg
  set uIn := hostIn (M.face d) with huIn
  set ms := T.sweepT s b m.1.length n 8 (tag1Interval M hostIn fringe d b)
    (T.tag2PrepareT M hostIn root stem fringe d b m)
    (leafSide (root (M.face d)) (stem (M.face d)) b 4)
    (leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1) uIn
    (passIn (fringe d) (hostIn d) (hostName (M.name d))) with hms
  replace pX' : (T.physOf X').Perm (Ug.flatMap (GraftedDecoder.nodes T) ++ Vg.flatMap (GraftedDecoder.nodes T)) := pX'
  have oU : E.1.others = Ug.map GraftedDecoder.root := by
    rw [hE,sweepEndT_othersU_roots]; simp [leafSide,hUg]
  have oV : E.2.1.others = Vg.map GraftedDecoder.root := by
    rw [hE,sweepEndT_othersV_roots]; simp [leafSide,hVg]
  have ndO : (E.1.others ++ E.2.1.others).Nodup := DE.othersNd
  have nd := DE.nd
  simp only [graftNames,List.cons_append,List.nil_append] at nd
  have G : ∀ v ∈ T.graftSideNodes s E.1 uIn E.2.2 ++ T.graftSideNodes (!s) E.2.1 E.2.2 uIn, T.physNode v = true := by
    intro v hv
    simp only [graftSideNodes,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with (rfl | rfl | rfl) | (rfl | rfl | rfl)
    · exact T.physNode_copy _
    · exact T.physNode_strip _ _ _ _ _
    · exact T.physNode_corner _ _ _ _
    · exact T.physNode_copy _
    · exact T.physNode_strip _ _ _ _ _
    · exact T.physNode_corner _ _ _ _
  have hP : (T.physOf ms.2.2).Perm (T.graftSideNodes s E.1 uIn E.2.2 ++ T.graftSideNodes (!s) E.2.1 E.2.2 uIn ++
      T.physOf X') := by
    refine (T.physOf_perm DE.nodes).trans (List.Perm.of_eq ?_)
    rw [T.physOf_append,T.physOf_of_phys _ G]
  -- the ports of the physical other nodes avoid the ribbons with two ports on the endpoints or on a junction
  have names := DE.namesIn
  have avoid : ∀ (x : ℕ) (J : List MacroVertex), x ∈ ms.ribbonNames → (∀ v ∈ J, v ∈ X' ∧ T.physNode v = false) →
      J.Nodup →
      2 ≤ (portList (T.graftSideNodes s E.1 uIn E.2.2 ++ T.graftSideNodes (!s) E.2.1 E.2.2 uIn ++ J)).count x →
      ∀ v ∈ T.physOf X', ∀ p ∈ v.2, p.1 ≠ x := by
    intro x J hx hJ ndJ two v hv
    have vX : v ∈ X' := (List.mem_filter.mp hv).1
    have vP : T.physNode v = true := by simpa [physOf] using (List.mem_filter.mp hv).2
    have sub' : J.Subperm X' := List.subperm_of_subset ndJ fun u hu => (hJ u hu).1
    obtain ⟨Y,hY⟩ : ∃ Y, X'.Perm (J ++ Y) :=
      ⟨eraseAll X' J,(eraseAll_append_perm X' J sub').symm.trans List.perm_append_comm⟩
    have vY : v ∈ Y := by
      rcases List.mem_append.mp (hY.subset vX) with h | h
      · have := (hJ v h).2; rw [vP] at this; exact absurd this (by simp)
      · exact h
    exact notPort_of_twice ms DE.wf _ Y (DE.nodes.trans ((hY.append_left _).trans
      (List.Perm.of_eq (List.append_assoc _ _ _).symm))) x hx two v vY
  have inN : ∀ x ∈ [E.1.n,E.1.ℓ,E.1.y₁,E.1.y₂,E.2.1.n,E.2.1.ℓ,E.2.1.y₁,E.2.1.y₂,uIn,E.2.2],
      x ∈ ms.ribbonNames := fun x hx => names x (List.mem_append_left _ (by simpa [graftNames] using hx))
  have gU := T.portList_graftSideNodes s E.1 uIn E.2.2
  have gV := T.portList_graftSideNodes (!s) E.2.1 E.2.2 uIn
  have cnt2 : ∀ x, x ∈ portList (T.graftSideNodes s E.1 uIn E.2.2) →
      x ∈ portList (T.graftSideNodes (!s) E.2.1 E.2.2 uIn ++ []) →
      2 ≤ (portList (T.graftSideNodes s E.1 uIn E.2.2 ++ T.graftSideNodes (!s) E.2.1 E.2.2 uIn ++ [])).count x := by
    intro x h₁ h₂
    rw [List.append_nil] at h₂
    rw [List.append_nil,portList_append,List.count_append]
    have := List.count_pos_iff.mpr h₁
    have := List.count_pos_iff.mpr h₂
    omega
  have cnt2J : ∀ (x : ℕ) (J : List MacroVertex), x ∈ portList (T.graftSideNodes s E.1 uIn E.2.2 ++
      T.graftSideNodes (!s) E.2.1 E.2.2 uIn) → x ∈ portList J →
      2 ≤ (portList (T.graftSideNodes s E.1 uIn E.2.2 ++ T.graftSideNodes (!s) E.2.1 E.2.2 uIn ++ J)).count x := by
    intro x J h₁ h₂
    rw [portList_append,List.count_append]
    have := List.count_pos_iff.mpr h₁
    have := List.count_pos_iff.mpr h₂
    omega
  have nilJ : ∀ v ∈ ([] : List MacroVertex), v ∈ X' ∧ T.physNode v = false := fun v h => absurd h List.not_mem_nil
  have bundleJ : ∀ y, bundleNode m.1.length m.1.length y [] ∈ X' →
      ∀ v ∈ [bundleNode m.1.length m.1.length y []], v ∈ X' ∧ T.physNode v = false := fun y hy v hv => by
    rw [List.mem_singleton.mp hv]; exact ⟨hy,rfl⟩
  have k₀ : 8 + 2 * n = 8 + 2 * (tag1Interval M hostIn fringe d b).length := rfl
  show (T.physOf (T.closeDigon ms s E.1 E.2.1 uIn E.2.2 b (8 + 2 * n) m.1.length).2.2).Perm
    (((if E.2.1.others = [] then [] else [(clearChain b (8 + 2 * n) E.2.1.others 0).map (·.2.1)]) ++
      (if E.1.others = [] then [] else [(clearChain b (if E.2.1.others = [] then 8 + 2 * n else 8 + 2 * n + 1)
        E.1.others 0).map (·.2.1)])).map (copyNode T.L) ++
      (Vg.map (clearGraft (sweepName b (8 + 2 * n) 0) (revChain (clearChain b (8 + 2 * n) E.2.1.others 0))) ++
        Ug.map (clearGraft (sweepName b (if E.2.1.others = [] then 8 + 2 * n else 8 + 2 * n + 1) 0)
          (revChain (clearChain b (if E.2.1.others = [] then 8 + 2 * n else 8 + 2 * n + 1) E.1.others 0)))).flatMap
        (GraftedDecoder.nodes T))
  have ndV : (E.2.1.others).Nodup := (List.nodup_append.mp ndO).2.1
  have ndU : (E.1.others).Nodup := (List.nodup_append.mp ndO).1
  have rootsV : ∀ K, Vg.map GraftedDecoder.root = (clearChain b K E.2.1.others 0).map (·.1) := fun K => by
    rw [clearChain_fst,oV]
  have rootsU : ∀ K, Ug.map GraftedDecoder.root = (clearChain b K E.1.others 0).map (·.1) := fun K => by
    rw [clearChain_fst,oU]
  have shV := sweepGraftsV_shore s b n 8 (tag1Interval M hostIn fringe d b) (sweepName b 1 2)
    (passIn (fringe d) (hostIn d) (hostName (M.name d)))
  have shU := sweepGraftsU_shore s b n 8 (tag1Interval M hostIn fringe d b) (sweepName b 4 1)
  unfold closeDigon
  by_cases hU : E.1.others = []
  · have Ug0 : Ug = [] := List.map_eq_nil_iff.mp (oU.symm.trans hU)
    have EU : E.1 = leafSide (root (M.face d)) (stem (M.face d)) b 4 :=
      sweepEndT_U_of_nil s b n 8 _ _ _ _ _ Ug0
    by_cases hV : E.2.1.others = []
    · -- neither endpoint grafted
      have Vg0 : Vg = [] := List.map_eq_nil_iff.mp (oV.symm.trans hV)
      simp only [Ug0,Vg0,List.flatMap_nil,List.append_nil] at pX'
      have P0 : T.physOf X' = [] := List.Perm.eq_nil pX'
      rw [P0,List.append_nil] at hP
      simp only [hU,hV,↓reduceIte,Ug0,Vg0,List.map_nil,List.append_nil,List.flatMap_nil]
      refine T.physOf_closeDigonNone ms s E.1 E.2.1 uIn E.2.2 [] hU hV (by rw [List.append_nil]; exact hP)
        (fun x hx => ⟨?_,?_⟩) ?_ ?_ (fun _ h => absurd h List.not_mem_nil) (fun _ h => absurd h List.not_mem_nil)
        ?_ ?_
      all_goals
        first
        | (simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
           rcases hx with rfl | rfl | rfl | rfl <;> (intro h; rw [h] at nd; simp at nd))
        | (intro h; rw [h] at nd; simp at nd)
    · -- the hub without graft, the leaf grafted
      simp only [Ug0,List.flatMap_nil,List.nil_append] at pX'
      have EUy : E.1.y₂ = sweepName b 4 2 := by rw [EU]; rfl
      have fixP : ∀ v ∈ T.physOf X',
          renameNode (mergeRename (stemPairs uIn E.2.2 [(E.1.y₁,E.1.y₂,E.1.ℓ,false)])) v = v := by
        intro v hv
        refine renameNode_eq_self _ v fun p hp => mergeRename_off_snd _ _ ?_
        have a₁ := avoid E.2.2 [] (inN _ (by simp)) nilJ List.nodup_nil
          (cnt2 _ (by rw [gU]; simp) (by rw [List.append_nil,gV]; simp)) v hv p hp
        have a₂ := avoid E.1.y₂ [bundleNode m.1.length m.1.length E.1.y₂ []] (inN _ (by simp))
          (bundleJ _ (by rw [EUy]; exact sub _ bU)) (List.nodup_singleton _)
          (cnt2J _ _ (by rw [portList_append,gU]; simp) (by simp [portList,bundleNode])) v hv p hp
        simp only [stemPairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false,not_or]
        exact ⟨a₁,a₂⟩
      have othOut : ∀ o ∈ E.2.1.others, o ≠ E.2.2 ∧ o ≠ E.1.y₂ := fun o ho =>
        ⟨fun h => DE.others o (List.mem_append_right _ ho) (by rw [h]; simp [graftNames]),
          fun h => DE.others o (List.mem_append_right _ ho) (by rw [h]; simp [graftNames])⟩
      have r := T.physOf_closeDigonU ms s E.1 E.2.1 uIn E.2.2 b (8 + 2 * n) m.1.length (T.physOf X') hU hP
        (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx
          · exact ⟨fun h => by rw [h] at nd; simp at nd,fun h => by rw [h] at nd; simp at nd⟩
          rcases List.mem_cons.mp hx with rfl | hx
          · exact ⟨fun h => by rw [h] at nd; simp at nd,fun h => by rw [h] at nd; simp at nd⟩
          rcases List.mem_cons.mp hx with rfl | hx
          · exact ⟨fun h => by rw [h] at nd; simp at nd,fun h => by rw [h] at nd; simp at nd⟩
          rcases List.mem_cons.mp hx with rfl | hx
          · exact ⟨fun h => by rw [h] at nd; simp at nd,fun h => by rw [h] at nd; simp at nd⟩
          exact othOut x hx)
        (fun h => by rw [h] at nd; simp at nd) (fun h => by rw [h] at nd; simp at nd) fixP
      simp only [hU,hV,↓reduceIte,Ug0,List.map_nil,List.append_nil,List.map_cons]
      have cg := clearGrafts_nodes T (!s) (sweepName b (8 + 2 * n) 0) (clearChain b (8 + 2 * n) E.2.1.others 0) Vg
        (rootsV _) (by rw [clearChain_fst]; exact ndV) shV
      refine r.trans ?_
      refine ((pX'.append_right _).append_right _).trans ?_
      refine List.Perm.trans ?_ ((cg.symm).cons _)
      rw [List.perm_iff_count]; intro x; simp only [List.count_append,List.count_cons,List.count_nil]; omega
  · have Ugn : Ug ≠ [] := fun h => hU (by rw [oU,h]; rfl)
    by_cases hV : E.2.1.others = []
    · -- the leaf without graft, the hub grafted
      have Vg0 : Vg = [] := List.map_eq_nil_iff.mp (oV.symm.trans hV)
      have EV : E.2.1 = leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1)
          (sweepName b 0 2)) b 1 := sweepEndT_V_of_nil s b n 8 _ _ _ _ _ Vg0
      simp only [Vg0,List.flatMap_nil,List.append_nil] at pX'
      have EVy : E.2.1.y₂ = sweepName b 1 2 := by rw [EV]; rfl
      have fixP : ∀ v ∈ T.physOf X',
          renameNode (mergeRename (stemPairs E.2.2 uIn [(E.2.1.y₁,E.2.1.y₂,E.2.1.ℓ,false)])) v = v := by
        intro v hv
        refine renameNode_eq_self _ v fun p hp => mergeRename_off_snd _ _ ?_
        have a₁ := avoid uIn [] (inN _ (by simp)) nilJ List.nodup_nil
          (cnt2 _ (by rw [gU]; simp) (by rw [List.append_nil,gV]; simp)) v hv p hp
        have a₂ := avoid E.2.1.y₂ [bundleNode m.1.length m.1.length E.2.1.y₂ []] (inN _ (by simp))
          (bundleJ _ (by rw [EVy]; exact sub _ bV)) (List.nodup_singleton _)
          (cnt2J _ _ (by rw [portList_append,gV]; simp) (by simp [portList,bundleNode])) v hv p hp
        simp only [stemPairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false,not_or]
        exact ⟨a₁,a₂⟩
      have othOut : ∀ o ∈ E.1.others, o ≠ uIn ∧ o ≠ E.2.1.y₂ := fun o ho =>
        ⟨fun h => DE.others o (List.mem_append_left _ ho) (by rw [h]; simp [graftNames]),
          fun h => DE.others o (List.mem_append_left _ ho) (by rw [h]; simp [graftNames])⟩
      have r := T.physOf_closeDigonV ms s E.1 E.2.1 uIn E.2.2 b (8 + 2 * n) m.1.length (T.physOf X') hV hP
        (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx
          · exact ⟨fun h => by rw [h] at nd; simp at nd,fun h => by rw [h] at nd; simp at nd⟩
          rcases List.mem_cons.mp hx with rfl | hx
          · exact ⟨fun h => by rw [h] at nd; simp at nd,fun h => by rw [h] at nd; simp at nd⟩
          rcases List.mem_cons.mp hx with rfl | hx
          · exact ⟨fun h => by rw [h] at nd; simp at nd,fun h => by rw [h] at nd; simp at nd⟩
          rcases List.mem_cons.mp hx with rfl | hx
          · exact ⟨fun h => by rw [h] at nd; simp at nd,fun h => by rw [h] at nd; simp at nd⟩
          exact othOut x hx)
        (fun h => by rw [h] at nd; simp at nd) (fun h => by rw [h] at nd; simp at nd) fixP
      simp only [hU,hV,↓reduceIte,Vg0,List.map_nil,List.nil_append,List.map_cons]
      have cg := clearGrafts_nodes T s (sweepName b (8 + 2 * n) 0) (clearChain b (8 + 2 * n) E.1.others 0) Ug
        (rootsU _) (by rw [clearChain_fst]; exact ndU) shU
      refine r.trans ?_
      refine ((pX'.append_right _).append_right _).trans ?_
      refine List.Perm.trans ?_ ((cg.symm).cons _)
      rw [List.perm_iff_count]; intro x; simp only [List.count_append,List.count_cons,List.count_nil]; omega
    · -- both endpoints grafted
      have r := T.physOf_closeDigonBoth ms s E.1 E.2.1 uIn E.2.2 b (8 + 2 * n) m.1.length (T.physOf X') hP
      simp only [hU,hV,↓reduceIte,List.map_cons,List.map_nil,List.singleton_append,List.cons_append,
        List.nil_append,List.flatMap_append]
      have cgV := clearGrafts_nodes T (!s) (sweepName b (8 + 2 * n) 0) (clearChain b (8 + 2 * n) E.2.1.others 0) Vg
        (rootsV _) (by rw [clearChain_fst]; exact ndV) shV
      have cgU := clearGrafts_nodes T s (sweepName b (8 + 2 * n + 1) 0) (clearChain b (8 + 2 * n + 1) E.1.others 0) Ug
        (rootsU _) (by rw [clearChain_fst]; exact ndU) shU
      refine r.trans ?_
      refine (((pX'.append_right _).append_right _)).trans ?_
      refine List.Perm.trans ?_ (((cgV.append cgU).symm).cons _ |>.cons _)
      rw [List.perm_iff_count]; intro x; simp only [List.count_append,List.count_cons,List.count_nil]; omega

/-- **A written state whose live map is a digon** (Lemma 14.11): when the vertex cut at the leaf leaves no dart, every
black dart is `d` or `face d` and every vertex is that of `d` or of `face d`, so the nodes outside the region of the
petal are the old nodes, none of them physical. -/
theorem blackDigonRest_physOf (M M' : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (oldNP : ∀ v ∈ old, T.physNode v = false)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair)
    (empty : M'.count = 0) :
    T.physOf (blackDigonRest T M hostIn legs old root stem fringe d) = [] := by
  have col := W.coloured
  obtain ⟨ee,-,-,-,-,-,rb,-,vr⟩ := bl.facts col W.shored
  have all : ∀ i < M.count, i ∈ M.vertexErased d := by
    intro i hi
    have c := step.count
    rw [empty] at c
    have nil : dartCrosswalk M.count (M.vertexErased d) = [] := List.eq_nil_of_length_eq_zero c.symm
    by_contra hn
    have : i ∈ dartCrosswalk M.count (M.vertexErased d) := mem_dartCrosswalk.mpr ⟨hi,hn⟩
    rw [nil] at this
    exact absurd this List.not_mem_nil
  have pdW : M.black (M.pair d) = false := by rw [col.blackPair d bl.lt,bl.black]; rfl
  have hB : (M.blackDarts.filter fun i => decide (i ∉ [d,M.face d])) = [] := by
    refine List.filter_eq_nil_iff.mpr fun i hi => ?_
    obtain ⟨ilt,ib⟩ := (M.mem_blackDarts i).mp hi
    have hm := all i ilt
    simp only [LiveMap.vertexErased,List.mem_cons,List.not_mem_nil,or_false] at hm
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or,decide_eq_true_eq,not_and,not_not]
    rcases hm with rfl | rfl | rfl | rfl
    · exact fun h => absurd rfl h
    · rw [rb] at ib; exact absurd ib (by simp)
    · rw [pdW] at ib; exact absurd ib (by simp)
    · exact fun _ => ee.symm
  have pdlt : M.pair d < M.count := col.pairLt d bl.lt
  have vpd : M.vertex (M.pair d) = M.vertex (M.face d) := (col.vertex_rot (M.pair d) pdlt).symm
  have hV : (M.vertexReps.filter fun v => decide (v ∉ [M.vertex d,M.vertex (M.face d)])) = [] := by
    refine List.filter_eq_nil_iff.mpr fun v hv => ?_
    simp only [LiveMap.vertexReps,LiveMap.darts,List.mem_filter,List.mem_range,decide_eq_true_eq] at hv
    obtain ⟨vlt,vv⟩ := hv
    have hm := all v vlt
    simp only [LiveMap.vertexErased,List.mem_cons,List.not_mem_nil,or_false] at hm
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or,decide_eq_true_eq,not_and,not_not]
    rcases hm with rfl | rfl | rfl | rfl
    · exact fun h => absurd vv.symm h
    · exact fun h => absurd (vv.symm.trans vr) h
    · exact fun _ => vv.symm.trans vpd
    · exact fun _ => by rw [← ee] at vv ⊢; exact vv.symm
  unfold blackDigonRest
  simp only [hB,hV,List.map_nil,List.flatMap_nil,List.nil_append]
  exact T.physOf_of_nonPhys old oldNP

/-- Every leg of a chain of strips ending at a decoder is a port of two of its nodes, the first leg once more at the
node it hangs from. -/
theorem chain_legs_count (label dec inp : ℕ) (x : ℕ) : ∀ (prev : ℕ) (links : List StripLink),
    2 * (linkLegs prev links).count x ≤
      (portList (linkNodes label prev links ++ [decoderNode dec inp (linkEnd prev links)])).count x +
        (if prev = x then 1 else 0)
  | prev, [] => by
      simp only [linkLegs,linkNodes,linkEnd,List.nil_append,portList,decoderNode,List.flatMap_cons,
        List.flatMap_nil,List.map_cons,List.map_nil,List.append_nil,List.count_cons,List.count_nil,beq_iff_eq]
      split_ifs <;> omega
  | prev, (y₁,y₂,next,fr) :: rest => by
      have ih := chain_legs_count label dec inp x next rest
      have hs : (if prev = x then 1 else 0) + (if next = x then 1 else 0) ≤
          (portList [if fr then stripNode label prev y₁ y₂ next else stripNode label next y₁ y₂ prev]).count x := by
        split_ifs <;> simp_all [portList,stripNode,List.count_cons] <;> split_ifs <;> omega
      simp only [linkLegs,linkNodes,linkEnd,List.cons_append,List.count_cons,beq_iff_eq]
      have e : portList ((if fr then stripNode label prev y₁ y₂ next else stripNode label next y₁ y₂ prev) ::
          (linkNodes label next rest ++ [decoderNode dec inp (linkEnd next rest)])) =
          portList [if fr then stripNode label prev y₁ y₂ next else stripNode label next y₁ y₂ prev] ++
            portList (linkNodes label next rest ++ [decoderNode dec inp (linkEnd next rest)]) := by
        rw [← portList_append]; rfl
      rw [e,List.count_append]
      split_ifs at hs ih ⊢ <;> omega

/-- **The legs of the grafts at detached COPY nodes are distinct** (Section 42): in a well-formed drawing that holds the
COPY nodes on the roots of the grafts and the nodes of the grafts, every leg of a graft is a port of two of these nodes,
so no leg occurs twice. -/
theorem graftLegs_of_ports (m : Macro) (wf : m.WellFormed) (detached : List (List ℕ)) (grafts : List GraftedDecoder)
    (rest : List MacroVertex)
    (hn : m.2.2.Perm (detached.map (copyNode T.L) ++ grafts.flatMap (GraftedDecoder.nodes T) ++ rest))
    (roots : detached.flatten.Perm (grafts.map GraftedDecoder.root)) :
    (grafts.flatMap fun g => linkLegs g.root g.links).Nodup := by
  rw [List.nodup_iff_count_le_one]
  intro x
  have hc : 2 * (grafts.flatMap fun g => linkLegs g.root g.links).count x ≤
      (portList (detached.map (copyNode T.L) ++ grafts.flatMap (GraftedDecoder.nodes T))).count x := by
    rw [portList_append,List.count_append]
    have pc : (portList (detached.map (copyNode T.L))).count x = (grafts.map GraftedDecoder.root).count x := by
      have : portList (detached.map (copyNode T.L)) = detached.flatten := by
        simp only [portList,List.flatMap_map,ports_copyNode]
        rw [List.flatten_eq_flatMap]
        rfl
      rw [this]
      exact roots.count_eq x
    rw [pc]
    clear pc roots hn
    induction grafts with
    | nil => simp
    | cons g gs ih =>
        have hg := chain_legs_count (T.strip g.shore) g.decoder g.input x g.root g.links
        simp only [List.flatMap_cons,List.map_cons,List.count_append,List.count_cons,beq_iff_eq,portList_append]
        have e : (portList (g.nodes T)) = portList (linkNodes (T.strip g.shore) g.root g.links ++
            [decoderNode g.decoder g.input (linkEnd g.root g.links)]) := rfl
        rw [e]
        split_ifs at hg ⊢ <;> omega
  have sub : (detached.map (copyNode T.L) ++ grafts.flatMap (GraftedDecoder.nodes T)).Subperm m.2.2 :=
    ((List.sublist_append_left _ rest).subperm).trans hn.symm.subperm
  have le := portList_count_le sub x
  by_cases hx : x ∈ m.ribbonNames
  · have t := wf.twice x hx
    have e : (portList m.2.2).count x = (m.2.2.flatMap fun v => v.2.map Prod.fst).count x := rfl
    omega
  · have z : (portList m.2.2).count x = 0 := List.count_eq_zero.mpr fun h => by
      obtain ⟨v,hv,hp⟩ := List.mem_flatMap.mp h
      obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hp
      exact hx (wf.ports v hv p hp')
    omega

end ReplayTable

end SymPlGH.Record.Direct
