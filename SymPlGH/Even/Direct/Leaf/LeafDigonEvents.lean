module

public import SymPlGH.Even.Direct.Leaf.LeafDigonWrite
public import SymPlGH.Even.Direct.Leaf.LeafPetalHub

/-!
# The events of a black leaf petal whose hub has degree two

See Section 14. The events of the writer of the digon, in the
order of its steps: the pass of the corner of `d`, the sweep (a continuation onto the new wire of every graft at either
endpoint, and the events of every pass), and the clearings of the closing at the endpoints that received grafts
(`tag2EventsDigon`). The preparations of the endpoints, the merges and the deletions write no event: they keep the words
of the ribbons they keep. The events are a well-formed record named above the base (`wiringWellFormed_tag2EventsDigon`,
`tag2EventsDigon_above`), and the state after the move keeps the record clauses (`tag2StateDigon_record`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- The events of the sweep of the digon, by the recursion of the sweep: a continuation onto the new wire of every
graft at the hub and of every graft at the leaf, and the events of every pass of a leaf of the shore of the leaf over
the rest of the interval (its auxiliary names at the next step, slots from 3 on). -/
def sweepEventsT (s : Bool) (base e₀ : ℕ) : ℕ → ℕ → List FringeLeaf → Macro → GraftSide → GraftSide → ℕ → ℕ →
    List WiringEvent
  | 0, _, _, _, _, _, _, _ => []
  | _ + 1, _, [], _, _, _, _, _ => []
  | n + 1, k, f :: rest, m, U, V, uIn, vIn =>
    if f.shore = s then
      slideEvents (fun e => (macroWord m e).length) U.y₁ (sweepName base k 0) ++
      sweepEventsT s base e₀ n (k+1) rest
        (T.graftAfter m s f U.ℓ U.n U.y₁ U.y₂ (sweepName base k 0) uIn f.hostIn f.hostOut (sweepName base k 1) U.others)
        { U with y₁ := sweepName base k 0, others := sweepName base k 1 :: U.others } V uIn vIn
    else
      let σ := sweepPassName base k rest
      let m₁ := T.passOpt m (!s) σ rest (linkEnd f.leg f.links) f.hostIn vIn f.hostOut
        (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀
      let f' := passedLeaf rest f (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) vIn
      (if rest = [] then [] else passEvents (fun e => (macroWord m e).length) (fun j => sweepName base (k+1) (3 + j))
        σ rest (sweepName base k 4) (sweepName base k 5)) ++
      slideEvents (fun e => (macroWord m₁ e).length) V.y₂ (sweepName base (k+1) 0) ++
      sweepEventsT s base e₀ n (k+2) (shiftPath f.hostIn f.hostOut (rest.map (renameLeaf σ)))
        (T.graftBefore m₁ (!s) f' V.ℓ V.n V.y₁ V.y₂ (sweepName base (k+1) 0) f'.hostIn vIn uIn
          (sweepName base (k+1) 1) V.others)
        U { V with y₂ := sweepName base (k+1) 0, others := V.others ++ [sweepName base (k+1) 1] } uIn f'.hostIn

/-- The sweep over no leaves has no events. -/
theorem sweepEventsT_nil (s : Bool) (base e₀ : ℕ) : ∀ (n k : ℕ) (m : Macro) (U V : GraftSide) (uIn vIn : ℕ),
    T.sweepEventsT s base e₀ n k [] m U V uIn vIn = []
  | 0, _, _, _, _, _, _ => rfl
  | _ + 1, _, _, _, _, _, _ => rfl

/-- The outputs of the events of the sweep of the digon are named above the base. -/
theorem sweepEventsT_above (s : Bool) (base e₀ : ℕ) : ∀ (n k : ℕ) (fs : List FringeLeaf) (m : Macro) (U V : GraftSide)
    (uIn vIn : ℕ), ∀ ev ∈ T.sweepEventsT s base e₀ n k fs m U V uIn vIn, ∀ out ∈ ev.outputs,
      ∃ k' j, out.1 = sweepName base k' j := by
  intro n
  induction n with
  | zero => intro k fs m U V uIn vIn ev hev; simp [sweepEventsT] at hev
  | succ n ih =>
      intro k fs m U V uIn vIn ev hev out hout
      rcases fs with _ | ⟨f,rest⟩
      · simp [sweepEventsT] at hev
      have slideOut : ∀ (len : ℕ → ℕ) (y k' j' : ℕ), ev ∈ slideEvents len y (sweepName base k' j') →
          ∃ k'' j, out.1 = sweepName base k'' j := fun len y k' j' h => by
        simp [slideEvents] at h; subst h
        simp [WiringEvent.outputs,WiringEvent.inputCount,WiringEvent.continuation,WiringEvent.join] at hout
        subst hout; exact ⟨k',j',rfl⟩
      by_cases hf : f.shore = s
      · simp only [sweepEventsT,hf,↓reduceIte,List.mem_append] at hev
        rcases hev with h | h
        · exact slideOut _ _ _ _ h
        · exact ih _ _ _ _ _ _ _ ev h out hout
      · simp only [sweepEventsT,hf,↓reduceIte,List.mem_append] at hev
        rcases hev with (h | h) | h
        · by_cases hr : rest = []
          · simp [hr] at h
          · simp only [hr,↓reduceIte] at h
            rcases passEvents_outputs _ _ _ _ _ _ ev h out hout with h' | h' | h' | ⟨j,h'⟩
            · exact ⟨k,4,h'⟩
            · exact ⟨k,5,h'⟩
            · obtain ⟨x,-,h''⟩ := List.mem_map.mp h'; exact ⟨k,6 + (rest.flatMap leafOld).idxOf x,h''.symm⟩
            · exact ⟨k+1,3 + j,h'⟩
        · exact slideOut _ _ _ _ h
        · exact ih _ _ _ _ _ _ _ ev h out hout

/-- The names of a state of the sweep of the digon: the old ribbons of the leaves of the interval, the first wire of the
strip of the hub and the second wire of the strip of the leaf are ribbons of the drawing. -/
theorem SweepStateT.olds {m : Macro} {s : Bool} {U V : GraftSide} {uIn uOut vIn : ℕ}
    {fs : List FringeLeaf} {base e₀ k : ℕ} {X : List MacroVertex}
    (St : T.SweepStateT m s U V uIn uOut vIn fs base e₀ k X) :
    (∀ e ∈ fs.flatMap leafOld, e < base ∨ ∃ k' j, k' < k ∧ e = sweepName base k' j) ∧
    (U.y₁ < base ∨ ∃ k' j, k' < k ∧ U.y₁ = sweepName base k' j) ∧
    (V.y₂ < base ∨ ∃ k' j, k' < k ∧ V.y₂ = sweepName base k' j) ∧ (fs.flatMap leafOld).Nodup := by
  have C := St.core
  have names := C.namesIn T
  refine ⟨fun e he => C.fresh e (names e ?_),C.fresh _ (names _ (by simp [digonNames,graftNames])),
    C.fresh _ (names _ (by simp [digonNames,graftNames])),?_⟩
  · obtain ⟨f,hf,he⟩ := List.mem_flatMap.mp he
    exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨f,hf,leafOld_mem_ribbons f e he⟩))
  · have sub : (fs.flatMap leafOld).Sublist (digonNames U V uIn ++ (uOut :: fs.flatMap leafRibbons)) := by
      refine List.Sublist.trans ?_ (List.sublist_append_right _ _)
      refine List.Sublist.trans ?_ (List.sublist_cons_self _ _)
      exact List.Sublist.flatMap_right _ fun f _ => by
        simp only [leafOld,leafRibbons]
        exact ((List.sublist_append_right _ _).cons_cons _).cons _
    exact C.nd.sublist sub

/-- **The events of the sweep of the digon are a well-formed record** (Section 14), named below the
step `k + 2n`, written
from the step `k` on. -/
theorem sweepEventsT_wf (s : Bool) (base e₀ : ℕ) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) :
    ∀ (n k : ℕ) (fs : List FringeLeaf) (m : Macro) (U V : GraftSide) (uIn uOut vIn : ℕ)
      (X : List MacroVertex), fs.length ≤ n → T.SweepStateT m s U V uIn uOut vIn fs base e₀ k X →
      WiringWellFormed (T.sweepEventsT s base e₀ n k fs m U V uIn vIn) ∧
        NamesBefore base (k + 2 * n) (T.sweepEventsT s base e₀ n k fs m U V uIn vIn) ∧
        OutputsFrom base k (T.sweepEventsT s base e₀ n k fs m U V uIn vIn) := by
  have triv : ∀ κ κ', WiringWellFormed ([] : List WiringEvent) ∧ NamesBefore base κ [] ∧ OutputsFrom base κ' [] :=
    fun _ _ => ⟨wiringWellFormed_nil,fun _ h => absurd h List.not_mem_nil,fun _ h => absurd h List.not_mem_nil⟩
  intro n
  induction n with
  | zero => intro k fs m U V uIn uOut vIn X _ _; exact triv _ _
  | succ n ih =>
      intro k fs m U V uIn uOut vIn X len St
      rcases fs with _ | ⟨f,rest⟩
      · exact triv _ _
      have lenRest : rest.length ≤ n := by simpa using len
      obtain ⟨olds,uy,vy,ndOld⟩ := St.olds T
      by_cases hf : f.shore = s
      · simp only [sweepEventsT,hf,↓reduceIte]
        have St' := T.sweepStateT_after_next m s U V uIn uOut vIn f rest base e₀ k X St hf
        obtain ⟨w₂,n₂,o₂⟩ := ih (k+1) rest _ (graftNextAfter U base k) V uIn f.hostOut vIn _ lenRest St'
        obtain ⟨w₁,n₁,o₁⟩ := slideEvents_step (fun e => (macroWord m e).length) base k U.y₁ uy
        exact ⟨wiringWellFormed_append_steps base (k+1) _ _ w₁ w₂ n₁ o₂,
          (n₁.mono (by omega)).append (n₂.mono (by omega)),o₁.append (o₂.mono (by omega))⟩
      · have hf' : f.shore = !s := by cases hs : f.shore <;> cases s <;> simp_all
        simp only [sweepEventsT,hf,↓reduceIte]
        have vy' : V.y₂ < base ∨ ∃ k' j, k' < k + 1 ∧ V.y₂ = sweepName base k' j :=
          vy.imp_right fun ⟨k',j,hk,e⟩ => ⟨k',j,by omega,e⟩
        obtain ⟨wS,nS,oS⟩ := slideEvents_step (fun e => (macroWord (T.passOpt m (!s) (sweepPassName base k rest)
          rest (linkEnd f.leg f.links) f.hostIn vIn f.hostOut (sweepName base k 3) (sweepName base k 4)
          (sweepName base k 5) e₀) e).length) base (k+1) V.y₂ vy'
        by_cases ne : rest = []
        · subst ne
          simp only [↓reduceIte,List.nil_append,List.map_nil,shiftPath,sweepEventsT_nil,List.append_nil]
          exact ⟨wS,nS.mono (by omega),oS.mono (by omega)⟩
        · simp only [ne,↓reduceIte]
          have oldsR : ∀ e ∈ rest.flatMap leafOld, e < base ∨ ∃ k' j, k' < k ∧ e = sweepName base k' j :=
            fun e he => olds e (by simp only [List.flatMap_cons]; exact List.mem_append_right _ he)
          have ndR : (rest.flatMap leafOld).Nodup := by
            simp only [List.flatMap_cons] at ndOld; exact (List.nodup_append.mp ndOld).2.1
          obtain ⟨wP,nP,oP⟩ := passEvents_step_wf_idx (fun e => (macroWord m e).length) base k 4 5 6 rest (by omega)
            (by omega) ndR oldsR
          have avoid := passEvents_step_avoid (fun e => (macroWord m e).length) base k 4 5 6 rest oldsR
          have p0 : T.passOpt m (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn
              f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀ =
              T.passStep m (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn
              f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀ := by
            simp only [passOpt,ne,↓reduceIte]
          obtain ⟨-,St₁⟩ := T.sweepStateT_pass_next m s U V uIn uOut vIn f rest base e₀ k X St hf' ne mates
          have hfp : (passedLeaf rest f (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) vIn).shore =
              !s := hf'
          have St₂ := T.sweepStateT_graft_next _ s U V uIn f.hostIn vIn _ _ base e₀ (k+1) _ St₁ hfp
          obtain ⟨wR,nR,oR⟩ := ih (k+2) _ _ U (graftNext V base (k+1)) uIn f.hostIn _ _ (by
            rw [shiftPath_length,List.length_map]; exact lenRest) St₂
          rw [p0] at wS nS oS ⊢
          have wPS : WiringWellFormed (passEvents (fun e => (macroWord m e).length)
              (fun j => sweepName base (k+1) (3 + j)) (sweepPassName base k rest) rest (sweepName base k 4)
              (sweepName base k 5) ++ slideEvents (fun e => (macroWord (T.passStep m (!s)
                (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn f.hostOut
                (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀) e).length) V.y₂
              (sweepName base (k+1) 0)) := by
            refine wiringWellFormed_append_apart _ _ wP wS (fun ev hev out hout ev' hev' iv hiv e => ?_)
            simp only [slideEvents,List.mem_singleton] at hev; subst hev
            simp [WiringEvent.outputs,WiringEvent.inputCount,WiringEvent.continuation,WiringEvent.join] at hout
            subst hout
            exact avoid ev' hev' iv hiv e
          refine ⟨wiringWellFormed_append_steps base (k+2) _ _ wPS wR (nP.append nS) oR,
            ((nP.mono (by omega)).append (nS.mono (by omega))).append (nR.mono (by omega)),
            (oP.append (oS.mono (by omega))).append (oR.mono (by omega))⟩

/-- The events of the closing of the digon, by the endpoints that received grafts: the clearing of each grafted
endpoint (the leaf at the step `k`, the hub at the step `k + 1` when both are grafted). The merge of a bare endpoint
and the deletions write no event. -/
def closeDigonEvents (m : Macro) (s : Bool) (U V : GraftSide) (uIn w base k e₀ : ℕ) : List WiringEvent :=
  if U.others = [] then
    (if V.others = [] then [] else
      clearStepEvents (m.mergeRegion (T.stemRegion s U.n uIn w [(U.y₁,U.y₂,U.ℓ,false)])
        (linkLegs U.n [(U.y₁,U.y₂,U.ℓ,false)]) (stemPairs uIn w [(U.y₁,U.y₂,U.ℓ,false)])) base k V.others
        [(V.y₁,V.y₂,V.ℓ,false)])
  else if V.others = [] then
    clearStepEvents (m.mergeRegion (T.stemRegion (!s) V.n w uIn [(V.y₁,V.y₂,V.ℓ,false)])
      (linkLegs V.n [(V.y₁,V.y₂,V.ℓ,false)]) (stemPairs w uIn [(V.y₁,V.y₂,V.ℓ,false)])) base k U.others
      [(U.y₁,U.y₂,U.ℓ,false)]
  else
    clearStepEvents m base k V.others [(V.y₁,V.y₂,V.ℓ,false)] ++
      clearStepEvents (T.clearOpt m (!s) V.n [(V.y₁,V.y₂,V.ℓ,false)] (clearChain base k V.others 0)
        (sweepName base k 0) (chainOut (sweepName base k 0) (clearChain base k V.others 0)) e₀) base (k+1) U.others
        [(U.y₁,U.y₂,U.ℓ,false)]

/-- The outputs of the events of the closing of the digon are named above the base. -/
theorem closeDigonEvents_above (m : Macro) (s : Bool) (U V : GraftSide) (uIn w base k e₀ : ℕ) :
    ∀ ev ∈ T.closeDigonEvents m s U V uIn w base k e₀, ∀ out ∈ ev.outputs, ∃ k' j, out.1 = sweepName base k' j := by
  intro ev hev out hout
  unfold closeDigonEvents at hev
  split_ifs at hev
  · exact absurd hev List.not_mem_nil
  · exact clearStepEvents_above _ _ _ _ _ ev hev out hout
  · exact clearStepEvents_above _ _ _ _ _ ev hev out hout
  · rcases List.mem_append.mp hev with h | h
    · exact clearStepEvents_above _ _ _ _ _ ev h out hout
    · exact clearStepEvents_above _ _ _ _ _ ev h out hout

/-- **The events of the closing of the digon are a well-formed record** (Section 14), named below
the step `k + 2`, written
from the step `k` on, when the `Y` ribbons of the two strips are below the base or of a step before `k`. -/
theorem closeDigonEvents_wf (m : Macro) (s : Bool) (U V : GraftSide) (uIn w base k e₀ : ℕ)
    (ys : ∀ y ∈ [U.y₁,U.y₂,V.y₁,V.y₂], y < base ∨ ∃ k' j, k' < k ∧ y = sweepName base k' j) :
    WiringWellFormed (T.closeDigonEvents m s U V uIn w base k e₀) ∧
      NamesBefore base (k + 2) (T.closeDigonEvents m s U V uIn w base k e₀) ∧
      OutputsFrom base k (T.closeDigonEvents m s U V uIn w base k e₀) := by
  have clearPart : ∀ (m' : Macro) (k' : ℕ) (os : List ℕ) (links : List StripLink), os ≠ [] →
      (∀ y ∈ chainYs links, y < base ∨ ∃ k'' j, k'' < k' ∧ y = sweepName base k'' j) →
      WiringWellFormed (clearStepEvents m' base k' os links) ∧
        NamesBefore base (k'+1) (clearStepEvents m' base k' os links) ∧
        OutputsFrom base k' (clearStepEvents m' base k' os links) := fun m' k' os links one h =>
    ⟨clearStepEvents_wf m' base k' os links one (chainCross_before links h),
      clearStepEvents_names m' base k' os links one (chainCross_before links h),
      clearStepEvents_outputs m' base k' os links one⟩
  have two : ∀ (y₁ y₂ r k' : ℕ), (y₁ < base ∨ ∃ k'' j, k'' < k' ∧ y₁ = sweepName base k'' j) →
      (y₂ < base ∨ ∃ k'' j, k'' < k' ∧ y₂ = sweepName base k'' j) →
      ∀ y ∈ chainYs [(y₁,y₂,r,false)], y < base ∨ ∃ k'' j, k'' < k' ∧ y = sweepName base k'' j := by
    intro y₁ y₂ r k' h₁ h₂ y hy
    rw [chainYs_cons] at hy
    simp only [chainYs,List.flatMap_nil,List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl | rfl
    · exact h₁
    · exact h₂
  have lift : ∀ {y : ℕ}, (y < base ∨ ∃ k' j, k' < k ∧ y = sweepName base k' j) →
      y < base ∨ ∃ k' j, k' < k + 1 ∧ y = sweepName base k' j :=
    fun h => h.imp_right fun ⟨k',j,hk,e⟩ => ⟨k',j,by omega,e⟩
  unfold closeDigonEvents
  split_ifs with hU hV hV
  · exact ⟨wiringWellFormed_nil,fun _ h => absurd h List.not_mem_nil,fun _ h => absurd h List.not_mem_nil⟩
  · obtain ⟨w₁,n₁,o₁⟩ := clearPart _ k _ _ hV (two _ _ _ _ (ys V.y₁ (by simp)) (ys V.y₂ (by simp)))
    exact ⟨w₁,n₁.mono (by omega),o₁⟩
  · obtain ⟨w₁,n₁,o₁⟩ := clearPart _ k _ _ hU (two _ _ _ _ (ys U.y₁ (by simp)) (ys U.y₂ (by simp)))
    exact ⟨w₁,n₁.mono (by omega),o₁⟩
  · obtain ⟨w₁,n₁,o₁⟩ := clearPart _ k _ _ hV (two _ _ _ _ (ys V.y₁ (by simp)) (ys V.y₂ (by simp)))
    obtain ⟨w₂,n₂,o₂⟩ := clearPart _ (k+1) _ _ hU (two _ _ _ _ (lift (ys U.y₁ (by simp))) (lift (ys U.y₂ (by simp))))
    exact ⟨wiringWellFormed_append_steps base (k+1) _ _ w₁ w₂ n₁ o₂,(n₁.mono (by omega)).append n₂,
      o₁.append (o₂.mono (by omega))⟩

/-- **The events of the black leaf petal whose hub has degree two** (tag 2, Lemmas 14.9, 14.11 and 14.23), in the order
of the steps of `tag2WriteDigon`. -/
def tag2EventsDigon (M : LiveMap) (hostIn : ℕ → ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (d b : ℕ) (m : Macro) : List WiringEvent :=
  let e := M.face d
  let se := M.shore e
  let e₀ := m.1.length
  let U := leafSide (root e) (stem e) b 4
  let V := leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1
  let fs := tag1Interval M hostIn fringe d b
  let vIn := passIn (fringe d) (hostIn d) (hostName (M.name d))
  let n := fs.length
  let m₈ := T.tag2PrepareT M hostIn root stem fringe d b m
  let E := sweepEndT se b n 8 fs U V (hostName (M.name e)) vIn
  (if fringe d = [] then [] else passEvents (fun x => (macroWord (m.extendWords [.empty]) x).length)
      (fun j => sweepName b 1 (3 + j)) (passName b 0 5 ((fringe d).flatMap leafOld)) (fringe d) (sweepName b 0 1)
      (sweepName b 0 2)) ++
    T.sweepEventsT se b e₀ n 8 fs m₈ U V (hostIn e) vIn ++
    T.closeDigonEvents (T.sweepT se b e₀ n 8 fs m₈ U V (hostIn e) vIn) se E.1 E.2.1 (hostIn e) E.2.2 b (8 + 2 * n) e₀

/-- **The outputs of the events of the digon are named above the base** (Section 14). -/
theorem tag2EventsDigon_above (M : LiveMap) (hostIn : ℕ → ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (d b : ℕ) (m : Macro) :
    ∀ ev ∈ T.tag2EventsDigon M hostIn root stem fringe d b m, ∀ out ∈ ev.outputs, b ≤ out.1 := by
  intro ev hev out hout
  suffices h : ∃ k j, out.1 = sweepName b k j by obtain ⟨k,j,h⟩ := h; rw [h]; exact sweepName_ge b k j
  simp only [tag2EventsDigon,List.mem_append] at hev
  rcases hev with (h | h) | h
  · split_ifs at h
    · exact absurd h List.not_mem_nil
    · rcases passEvents_outputs _ _ _ _ _ _ ev h out hout with h' | h' | h' | ⟨j,h'⟩
      · exact ⟨0,1,h'⟩
      · exact ⟨0,2,h'⟩
      · obtain ⟨x,-,h''⟩ := List.mem_map.mp h'; exact ⟨0,5 + ((fringe d).flatMap leafOld).idxOf x,h''.symm⟩
      · exact ⟨1,3 + j,h'⟩
  · exact T.sweepEventsT_above _ _ _ _ _ _ _ _ _ _ _ ev h out hout
  · exact T.closeDigonEvents_above _ _ _ _ _ _ _ _ _ ev h out hout

/-- **The events of the digon are a well-formed record** (Section 14): given the distinct old
ribbons of the fringe leaves
of `d` below the base and the state of the sweep that the preparation reaches. -/
theorem wiringWellFormed_tag2EventsDigon (M : LiveMap) (hostIn : ℕ → ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (d b : ℕ) (m : Macro)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (oldLeaf : ∀ x ∈ (fringe d).flatMap leafOld, x < b) (ndLeaf : ((fringe d).flatMap leafOld).Nodup)
    (X : List MacroVertex)
    (St : T.SweepStateT (T.tag2PrepareT M hostIn root stem fringe d b m) (M.shore (M.face d))
      (leafSide (root (M.face d)) (stem (M.face d)) b 4)
      (leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1)
      (hostIn (M.face d)) (hostName (M.name (M.face d))) (passIn (fringe d) (hostIn d) (hostName (M.name d)))
      (tag1Interval M hostIn fringe d b) b m.1.length 8 X) :
    WiringWellFormed (T.tag2EventsDigon M hostIn root stem fringe d b m) := by
  set n := (tag1Interval M hostIn fringe d b).length with hn
  obtain ⟨wS,nS,oS⟩ := T.sweepEventsT_wf (M.shore (M.face d)) b m.1.length mates n 8 _ _ _ _ _ _ _ X le_rfl St
  obtain ⟨-,X',Sf⟩ := T.sweepT_spec (M.shore (M.face d)) b m.1.length mates n 8 _ _ _ _ _ _ _ X le_rfl St
  have fin := Sf.core.namesIn T
  have ys : ∀ y ∈ [(sweepEndT (M.shore (M.face d)) b n 8 (tag1Interval M hostIn fringe d b)
        (leafSide (root (M.face d)) (stem (M.face d)) b 4)
        (leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1)
        (hostName (M.name (M.face d))) (passIn (fringe d) (hostIn d) (hostName (M.name d)))).1.y₁,
      (sweepEndT (M.shore (M.face d)) b n 8 (tag1Interval M hostIn fringe d b)
        (leafSide (root (M.face d)) (stem (M.face d)) b 4)
        (leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1)
        (hostName (M.name (M.face d))) (passIn (fringe d) (hostIn d) (hostName (M.name d)))).1.y₂,
      (sweepEndT (M.shore (M.face d)) b n 8 (tag1Interval M hostIn fringe d b)
        (leafSide (root (M.face d)) (stem (M.face d)) b 4)
        (leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1)
        (hostName (M.name (M.face d))) (passIn (fringe d) (hostIn d) (hostName (M.name d)))).2.1.y₁,
      (sweepEndT (M.shore (M.face d)) b n 8 (tag1Interval M hostIn fringe d b)
        (leafSide (root (M.face d)) (stem (M.face d)) b 4)
        (leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1)
        (hostName (M.name (M.face d))) (passIn (fringe d) (hostIn d) (hostName (M.name d)))).2.1.y₂],
      y < b ∨ ∃ k' j, k' < 8 + 2 * n ∧ y = sweepName b k' j := by
    intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl <;> exact Sf.core.fresh _ (fin _ (by simp [digonNames,graftNames]))
  obtain ⟨wC,nC,oC⟩ := T.closeDigonEvents_wf _ (M.shore (M.face d)) _ _ (hostIn (M.face d)) _ b (8 + 2 * n)
    m.1.length ys
  have hA : WiringWellFormed (if fringe d = [] then [] else passEvents
      (fun x => (macroWord (m.extendWords [.empty]) x).length) (fun j => sweepName b 1 (3 + j))
      (passName b 0 5 ((fringe d).flatMap leafOld)) (fringe d) (sweepName b 0 1) (sweepName b 0 2)) ∧
      NamesBefore b 2 (if fringe d = [] then [] else passEvents
      (fun x => (macroWord (m.extendWords [.empty]) x).length) (fun j => sweepName b 1 (3 + j))
      (passName b 0 5 ((fringe d).flatMap leafOld)) (fringe d) (sweepName b 0 1) (sweepName b 0 2)) := by
    split_ifs
    · exact ⟨wiringWellFormed_nil,fun _ h => absurd h List.not_mem_nil⟩
    · obtain ⟨w,nm,-⟩ := passEvents_step_wf_idx _ b 0 1 2 5 (fringe d) (by omega)
        (by omega) ndLeaf (fun x hx => Or.inl (oldLeaf x hx))
      exact ⟨w,nm⟩
  unfold tag2EventsDigon
  dsimp only
  have w₁ := wiringWellFormed_append_steps b 8 _ _ hA.1 wS (hA.2.mono (by omega)) oS
  exact wiringWellFormed_append_steps b (8 + 2 * n) _ _ w₁ wC ((hA.2.mono (by omega)).append nS) oC

/-- **The replay state after the black leaf petal whose hub has degree two** (tag 2, Lemmas 14.9, 14.11 and 14.23): the
drawing of `tag2WriteDigon`, the events of `tag2EventsDigon`, the starts of `MacroState.afterMove`, names above the
fresh base of the state. -/
def tag2StateDigon (M : LiveMap) (hostIn : ℕ → ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (d : ℕ) (s : MacroState) : MacroState :=
  s.afterMove (T.tag2WriteDigon M hostIn root stem fringe d s.freshBase s.1)
    (T.tag2EventsDigon M hostIn root stem fringe d s.freshBase s.1)

/-- **The record clauses after the black leaf petal whose hub has degree two** (Lemmas 14.23 and 14.34): the record well
formed, the entrance names kept. -/
theorem tag2StateDigon_record (M : LiveMap) (hostIn : ℕ → ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (d : ℕ) (s : MacroState) (wiring : WiringWellFormed s.wiring)
    (newWF : WiringWellFormed (T.tag2EventsDigon M hostIn root stem fringe d s.freshBase s.1)) :
    WiringWellFormed (T.tag2StateDigon M hostIn root stem fringe d s).wiring ∧
      ∀ e ∈ recordNames s.wiring, e ∈ recordNames (T.tag2StateDigon M hostIn root stem fringe d s).wiring :=
  ⟨afterMove_wiring s _ _ wiring newWF fun ev hev out hout =>
      Or.inr (T.tag2EventsDigon_above M hostIn root stem fringe d s.freshBase s.1 ev hev out hout),
    fun e he => afterMove_recordNames s _ _ e he⟩

end ReplayTable

end SymPlGH.Record.Direct
