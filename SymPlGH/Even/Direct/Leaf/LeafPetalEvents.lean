module

public import SymPlGH.Even.Direct.Leaf.LeafPetalBare

/-!
# The events of the black leaf petal

See Section 14. The events of the writers of the black leaf petal with a
hub of degree at least three, in the order of their steps: the pass of the corner of `d`, the clearings of the
preparation of the hub, the sweep (a continuation onto the new wire of every slide at the hub and onto the fresh ribbon
of the junction after its visit, onto the new wire of every graft at the endpoint of degree two, and the events of every
pass), and the clearings of the closing (`tag2Events`,
`tag2EventsBare`). The contraction of the chain at the endpoint of degree two, the merges and the deletions write no
event: they keep the words of the ribbons they keep. The events are a well-formed record named above the base
(`wiringWellFormed_tag2Events`, `tag2Events_above` and their bare forms).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- The events of the sweep of the black leaf petal, by the recursion of the sweep: a continuation onto the new wire of
every slide at the hub and onto the fresh ribbon of the junction after its visit, a continuation onto the new wire of
every graft at the endpoint of degree two, and the events of every pass of a leaf of the other shore over the rest of
the interval (its auxiliary names at the next step, slots from 3 on). -/
def sweepEvents2 (s : Bool) (base e₀ : ℕ) : ℕ → ℕ → List FringeLeaf → Macro → SlideSide → GraftSide → ℕ → ℕ →
    List WiringEvent
  | 0, _, _, _, _, _, _, _ => []
  | _ + 1, _, [], _, _, _, _, _ => []
  | n + 1, k, f :: rest, m, U, V, uIn, vIn =>
    if f.shore = s then
      let m' := T.slideAfterPlane m s f U.ℓ U.n U.r U.y₁ U.y₂ (sweepName base k 0) uIn f.hostIn f.hostOut U.bin U.bout
        (sweepName base k 1) (sweepName base k 2) U.others
      slideEvents (fun e => (macroWord m e).length) U.y₁ (sweepName base k 0) ++
      slideEvents (fun e => (macroWord m' e).length) (sweepName base k 0) (sweepName base k 3) ++
      sweepEvents2 s base e₀ n (k+1) rest (T.slideAfterJ m s f U uIn base k e₀) { U with y₁ := sweepName base k 0 } V
        uIn vIn
    else
      let σ := sweepPassName base k rest
      let m₁ := T.passOpt m (!s) σ rest (linkEnd f.leg f.links) f.hostIn vIn f.hostOut
        (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀
      let f' := passedLeaf rest f (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) vIn
      (if rest = [] then [] else passEvents (fun e => (macroWord m e).length) (fun j => sweepName base (k+1) (3 + j))
        σ rest (sweepName base k 4) (sweepName base k 5)) ++
      slideEvents (fun e => (macroWord m₁ e).length) V.y₂ (sweepName base (k+1) 0) ++
      sweepEvents2 s base e₀ n (k+2) (shiftPath f.hostIn f.hostOut (rest.map (renameLeaf σ)))
        (T.graftBefore m₁ (!s) f' V.ℓ V.n V.y₁ V.y₂ (sweepName base (k+1) 0) f'.hostIn vIn uIn
          (sweepName base (k+1) 1) V.others)
        U { V with y₂ := sweepName base (k+1) 0, others := V.others ++ [sweepName base (k+1) 1] } uIn f'.hostIn

/-- The sweep over no leaves has no events. -/
theorem sweepEvents2_nil (s : Bool) (base e₀ : ℕ) : ∀ (n k : ℕ) (m : Macro) (U : SlideSide) (V : GraftSide)
    (uIn vIn : ℕ), T.sweepEvents2 s base e₀ n k [] m U V uIn vIn = []
  | 0, _, _, _, _, _, _ => rfl
  | _ + 1, _, _, _, _, _, _ => rfl

/-- The outputs of the events of the sweep of the black leaf petal are named above the base. -/
theorem sweepEvents2_above (s : Bool) (base e₀ : ℕ) : ∀ (n k : ℕ) (fs : List FringeLeaf) (m : Macro) (U : SlideSide)
    (V : GraftSide) (uIn vIn : ℕ), ∀ ev ∈ T.sweepEvents2 s base e₀ n k fs m U V uIn vIn, ∀ out ∈ ev.outputs,
      ∃ k' j, out.1 = sweepName base k' j := by
  intro n
  induction n with
  | zero => intro k fs m U V uIn vIn ev hev; simp [sweepEvents2] at hev
  | succ n ih =>
      intro k fs m U V uIn vIn ev hev out hout
      rcases fs with _ | ⟨f,rest⟩
      · simp [sweepEvents2] at hev
      have slideOut : ∀ (len : ℕ → ℕ) (y k' j' : ℕ), ev ∈ slideEvents len y (sweepName base k' j') →
          ∃ k'' j, out.1 = sweepName base k'' j := fun len y k' j' h => by
        simp [slideEvents] at h; subst h
        simp [WiringEvent.outputs,WiringEvent.inputCount,WiringEvent.continuation,WiringEvent.join] at hout
        subst hout; exact ⟨k',j',rfl⟩
      by_cases hf : f.shore = s
      · simp only [sweepEvents2,hf,↓reduceIte,List.mem_append] at hev
        rcases hev with (h | h) | h
        · exact slideOut _ _ _ _ h
        · exact slideOut _ _ _ _ h
        · exact ih _ _ _ _ _ _ _ ev h out hout
      · simp only [sweepEvents2,hf,↓reduceIte,List.mem_append] at hev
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

/-- The names of a state of the sweep of the black leaf petal: the old ribbons of the leaves of the interval, the first
wire of the strip of the hub and the second wire of the strip of the endpoint of degree two are ribbons of the
drawing. -/
theorem SweepState2.olds {m : Macro} {s : Bool} {U : SlideSide} {V : GraftSide} {uIn uOut vIn : ℕ}
    {fs : List FringeLeaf} {base e₀ k : ℕ} {X : List MacroVertex}
    (St : T.SweepState2 m s U V uIn uOut vIn fs base e₀ k X) :
    (∀ e ∈ fs.flatMap leafOld, e < base ∨ ∃ k' j, k' < k ∧ e = sweepName base k' j) ∧
    (U.y₁ < base ∨ ∃ k' j, k' < k ∧ U.y₁ = sweepName base k' j) ∧
    (V.y₂ < base ∨ ∃ k' j, k' < k ∧ V.y₂ = sweepName base k' j) ∧ (fs.flatMap leafOld).Nodup := by
  have C := St.core
  have names := C.namesIn T
  refine ⟨fun e he => C.fresh e (names e ?_),C.fresh _ (names _ (by simp [coreNames])),
    C.fresh _ (names _ (by simp [coreNames,graftNames])),?_⟩
  · obtain ⟨f,hf,he⟩ := List.mem_flatMap.mp he
    exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨f,hf,leafOld_mem_ribbons f e he⟩))
  · have sub : (fs.flatMap leafOld).Sublist (coreNames U (graftNames V) uIn ++ (uOut :: fs.flatMap leafRibbons)) := by
      refine List.Sublist.trans ?_ (List.sublist_append_right _ _)
      refine List.Sublist.trans ?_ (List.sublist_cons_self _ _)
      exact List.Sublist.flatMap_right _ fun f _ => by
        simp only [leafOld,leafRibbons]
        exact ((List.sublist_append_right _ _).cons_cons _).cons _
    exact C.nd.sublist sub

/-- **The events of the sweep of the black leaf petal are a well-formed record** (Section 14), named below the step
`k + 2n`, written from the step `k` on. -/
theorem sweepEvents2_wf (s : Bool) (base e₀ : ℕ) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) :
    ∀ (n k : ℕ) (fs : List FringeLeaf) (m : Macro) (U : SlideSide) (V : GraftSide) (uIn uOut vIn : ℕ)
      (X : List MacroVertex), fs.length ≤ n → T.SweepState2 m s U V uIn uOut vIn fs base e₀ k X →
      WiringWellFormed (T.sweepEvents2 s base e₀ n k fs m U V uIn vIn) ∧
        NamesBefore base (k + 2 * n) (T.sweepEvents2 s base e₀ n k fs m U V uIn vIn) ∧
        OutputsFrom base k (T.sweepEvents2 s base e₀ n k fs m U V uIn vIn) := by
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
      · simp only [sweepEvents2,hf,↓reduceIte]
        have St' := T.sweepState2_afterJ_next m s U V uIn uOut vIn f rest base e₀ k X St hf
        obtain ⟨w₂,n₂,o₂⟩ := ih (k+1) rest _ _ V uIn f.hostOut vIn _ lenRest St'
        obtain ⟨w₁,n₁,o₁⟩ := slideEvents_step (fun e => (macroWord m e).length) base k U.y₁ uy
        -- the junction after the visit
        have hJ : ∀ len : ℕ → ℕ, WiringWellFormed (slideEvents len (sweepName base k 0) (sweepName base k 3)) ∧
            NamesBefore base (k+1) (slideEvents len (sweepName base k 0) (sweepName base k 3)) ∧
            OutputsFrom base k (slideEvents len (sweepName base k 0) (sweepName base k 3)) := fun len =>
          slideEvents_slot len base k 3 (sweepName base k 0) (Or.inr ⟨k,0,Nat.lt_succ_self k,rfl⟩)
            (fun h => by have := (sweepName_injective base h).2; omega)
        have apart : ∀ len' : ℕ → ℕ, ∀ ev ∈ slideEvents len' (sweepName base k 0) (sweepName base k 3),
            ∀ out ∈ ev.outputs, ∀ ev' ∈ slideEvents (fun e => (macroWord m e).length) U.y₁ (sweepName base k 0),
              ∀ iv ∈ ev'.2, iv.1 ≠ out.1 := by
          intro len' ev hev out hout ev' hev' iv hiv e
          simp only [slideEvents,List.mem_singleton] at hev hev'; subst hev; subst hev'
          simp [WiringEvent.outputs,WiringEvent.inputCount,WiringEvent.continuation,WiringEvent.join] at hout
          subst hout
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hiv
          rcases hiv with rfl | rfl
          · exact ne_sweepName_of_before uy 3 e
          · have e' : sweepName base k 0 = sweepName base k 3 := e
            have := (sweepName_injective base e').2; omega
        exact ⟨wiringWellFormed_append_steps base (k+1) _ _ (wiringWellFormed_append_apart _ _ w₁ (hJ _).1 (apart _)) w₂
            (n₁.append (hJ _).2.1) o₂,
          ((n₁.append (hJ _).2.1).mono (by omega)).append (n₂.mono (by omega)),
          (o₁.append (hJ _).2.2).append (o₂.mono (by omega))⟩
      · have hf' : f.shore = !s := by cases hs : f.shore <;> cases s <;> simp_all
        simp only [sweepEvents2,hf,↓reduceIte]
        have vy' : V.y₂ < base ∨ ∃ k' j, k' < k + 1 ∧ V.y₂ = sweepName base k' j :=
          vy.imp_right fun ⟨k',j,hk,e⟩ => ⟨k',j,by omega,e⟩
        obtain ⟨wS,nS,oS⟩ := slideEvents_step (fun e => (macroWord (T.passOpt m (!s) (sweepPassName base k rest)
          rest (linkEnd f.leg f.links) f.hostIn vIn f.hostOut (sweepName base k 3) (sweepName base k 4)
          (sweepName base k 5) e₀) e).length) base (k+1) V.y₂ vy'
        by_cases ne : rest = []
        · subst ne
          simp only [↓reduceIte,List.nil_append,List.map_nil,shiftPath,sweepEvents2_nil,List.append_nil]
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
          have St₁ := T.sweepState2_pass_next m s U V uIn uOut vIn f rest base e₀ k X St hf' ne mates
          have St₂ := T.sweepState2_graft_next _ s U V uIn f.hostIn vIn _ _ base e₀ (k+1) _ St₁ hf'
          obtain ⟨wR,nR,oR⟩ := ih (k+2) _ _ U _ uIn f.hostIn _ _ (by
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

/-- The events of the pass of the corner of `d` and of the preparation of the hub, at the steps 0 to 6. -/
def tag2PrepEvents (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (d b : ℕ) (m : Macro) : List WiringEvent :=
  let e := M.face d
  let ay := M.rot (M.rot e)
  let sd := M.shore d
  let se := M.shore e
  let osy := tag1OthersY M legs root d
  let e₀ := m.1.length
  let m₂ := T.insertHostCopy (m.extendWords [.empty]) (T.L.corner se) (legName (M.name ay)) (hostIn ay)
    (hostName (M.name ay)) (sweepName b 0 4)
  let m₃ := T.permCopy m₂ (legs (M.vertex e)) (rotateAt (root e) (legs (M.vertex e)))
  let σ := passName b 0 5 ((fringe d).flatMap leafOld)
  let m₄ := T.passOpt m₃ sd σ (fringe d) (linkEnd (root d) (stem d)) (hostIn d) (hostIn e) (hostName (M.name d))
    (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2) e₀
  let La := passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)
  let m₅ := T.leafPrepare m₄ sd (root d) La b 1 e₀
  let m₅' := T.insertStrip m₅ se (root e) (sweepName b 4 0) (sweepName b 4 1) (sweepName b 4 2) e₀ (root ay :: osy)
  let m₇ := T.sideA m₅ se (root e) (root ay :: osy) (stem e) b 4 e₀
  let resty := ((clearChain b 5 osy.reverse 0).map (·.2.1)).reverse
  let LBy := (sweepName b 5 (2 * osy.length),sweepName b 5 (2 * osy.length + 2),root ay,false) :: stem ay
  (if fringe d = [] then [] else passEvents (fun x => (macroWord m₃ x).length) (fun j => sweepName b 1 (3 + j)) σ
      (fringe d) (sweepName b 0 1) (sweepName b 0 2)) ++
    clearStepEventsRev m₅' b 5 (root ay :: osy) ((sweepName b 4 1,sweepName b 4 2,root e,false) :: stem e) ++
    clearStepEventsRev m₇ b 6 (resty ++ [linkEnd (root e) (stem e)]) LBy

/-- The events of the preparation and of the sweep of the black leaf petal, up to the step `8 + 2n`. -/
def tag2SweptEvents (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (d b : ℕ) (m : Macro) : List WiringEvent :=
  let fs := tag1Interval M hostIn fringe d b
  T.tag2PrepEvents M hostIn legs root stem fringe d b m ++
    T.sweepEvents2 (M.shore (M.face d)) b m.1.length fs.length 8 fs (T.tag2Prepare M hostIn legs root stem fringe d b m)
      (tag1SideY M legs root stem d b)
      (leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1)
      (hostIn (M.face d)) (passIn (fringe d) (hostIn d) (hostName (M.name d)))

/-- **The events of the black leaf petal** (tag 2, Lemmas 14.9 and 14.23), a hub of degree at least three and a leaf of
the shore of `v` on the interval, in the order of the steps of `tag2Write`. -/
def tag2Events (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (d b : ℕ) (m : Macro) : List WiringEvent :=
  let e := M.face d
  let se := M.shore e
  let e₀ := m.1.length
  let U := tag1SideY M legs root stem d b
  let V := leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1
  let fs := tag1Interval M hostIn fringe d b
  let vIn := passIn (fringe d) (hostIn d) (hostName (M.name d))
  let n := fs.length
  let m₉ := T.sweep2 se b e₀ n 8 fs (T.tag2Prepare M hostIn legs root stem fringe d b m) U V (hostIn e) vIn
  let E := sweepEnd2 se b n 8 fs U V vIn
  let kc := 8 + 2 * n
  let m₉' := T.clearOpt m₉ (!se) E.2.1.n [(E.2.1.y₁,E.2.1.y₂,E.2.1.ℓ,false)] (clearChain b kc E.2.1.others 0)
    (sweepName b kc 0) (chainOut (sweepName b kc 0) (clearChain b kc E.2.1.others 0)) e₀
  T.tag2SweptEvents M hostIn legs root stem fringe d b m ++
    clearStepEvents m₉ b kc E.2.1.others [(E.2.1.y₁,E.2.1.y₂,E.2.1.ℓ,false)] ++
    clearStepEvents m₉' b (kc + 1) (E.1.r :: E.1.others) [(E.1.y₁,E.1.y₂,E.1.ℓ,false)]

/-- **The events of the black leaf petal without grafts** (tag 2, Lemmas 14.9 and 14.23), in the order of the steps of
`tag2WriteBare`: the merge of the endpoint of degree two writes no event. -/
def tag2EventsBare (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (d b : ℕ) (m : Macro) : List WiringEvent :=
  let e := M.face d
  let se := M.shore e
  let e₀ := m.1.length
  let U := tag1SideY M legs root stem d b
  let V := leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1
  let fs := tag1Interval M hostIn fringe d b
  let vIn := passIn (fringe d) (hostIn d) (hostName (M.name d))
  let n := fs.length
  let m₉ := T.sweep2 se b e₀ n 8 fs (T.tag2Prepare M hostIn legs root stem fringe d b m) U V (hostIn e) vIn
  let E := sweepEnd2 se b n 8 fs U V vIn
  let m₁ := m₉.mergeRegion (T.stemRegion (!se) E.2.1.n E.2.2 (hostIn e) [(E.2.1.y₁,E.2.1.y₂,E.2.1.ℓ,false)])
    (linkLegs E.2.1.n [(E.2.1.y₁,E.2.1.y₂,E.2.1.ℓ,false)]) (stemPairs E.2.2 (hostIn e) [(E.2.1.y₁,E.2.1.y₂,E.2.1.ℓ,false)])
  T.tag2SweptEvents M hostIn legs root stem fringe d b m ++
    clearStepEvents m₁ b (8 + 2 * n) (E.1.r :: E.1.others) [(E.1.y₁,E.1.y₂,E.1.ℓ,false)]

/-- The outputs of the events of the preparation and of the sweep are named above the base. -/
theorem tag2SweptEvents_above (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d b : ℕ) (m : Macro) :
    ∀ ev ∈ T.tag2SweptEvents M hostIn legs root stem fringe d b m, ∀ out ∈ ev.outputs,
      ∃ k j, out.1 = sweepName b k j := by
  intro ev hev out hout
  simp only [tag2SweptEvents,tag2PrepEvents,List.mem_append] at hev
  rcases hev with ((h | h) | h) | h
  · split_ifs at h
    · exact absurd h List.not_mem_nil
    · rcases passEvents_outputs _ _ _ _ _ _ ev h out hout with h' | h' | h' | ⟨j,h'⟩
      · exact ⟨0,1,h'⟩
      · exact ⟨0,2,h'⟩
      · obtain ⟨x,-,h''⟩ := List.mem_map.mp h'; exact ⟨0,5 + ((fringe d).flatMap leafOld).idxOf x,h''.symm⟩
      · exact ⟨1,3 + j,h'⟩
  · rw [clearStepEventsRev_eq] at h; exact clearStepEvents_above _ _ _ _ _ ev h out hout
  · rw [clearStepEventsRev_eq] at h; exact clearStepEvents_above _ _ _ _ _ ev h out hout
  · exact T.sweepEvents2_above _ _ _ _ _ _ _ _ _ _ _ ev h out hout

/-- **The outputs of the events of the black leaf petal are named above the base** (Section 14): the form used by
`wiringWellFormed_append_of_base`. -/
theorem tag2Events_above (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d b : ℕ) (m : Macro) :
    ∀ ev ∈ T.tag2Events M hostIn legs root stem fringe d b m, ∀ out ∈ ev.outputs, b ≤ out.1 := by
  intro ev hev out hout
  suffices h : ∃ k j, out.1 = sweepName b k j by obtain ⟨k,j,h⟩ := h; rw [h]; exact sweepName_ge b k j
  simp only [tag2Events,List.mem_append] at hev
  rcases hev with (h | h) | h
  · exact T.tag2SweptEvents_above M hostIn legs root stem fringe d b m ev h out hout
  · exact clearStepEvents_above _ _ _ _ _ ev h out hout
  · exact clearStepEvents_above _ _ _ _ _ ev h out hout

/-- **The outputs of the events of the black leaf petal without grafts are named above the base** (Section 14). -/
theorem tag2EventsBare_above (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d b : ℕ) (m : Macro) :
    ∀ ev ∈ T.tag2EventsBare M hostIn legs root stem fringe d b m, ∀ out ∈ ev.outputs, b ≤ out.1 := by
  intro ev hev out hout
  suffices h : ∃ k j, out.1 = sweepName b k j by obtain ⟨k,j,h⟩ := h; rw [h]; exact sweepName_ge b k j
  simp only [tag2EventsBare,List.mem_append] at hev
  rcases hev with h | h
  · exact T.tag2SweptEvents_above M hostIn legs root stem fringe d b m ev h out hout
  · exact clearStepEvents_above _ _ _ _ _ ev h out hout

/-- **The events of the preparation and of the sweep of the black leaf petal are a well-formed record** (Section 14),
named below the step `8 + 2n`: given the old `Y` ribbons of the stems of `e` and of the bare corner `ay`, the distinct
old ribbons of the fringe leaves of `d`, and the state of the sweep that the preparation reaches. -/
theorem tag2SweptEvents_wf (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d b : ℕ) (m : Macro)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (oldStem : ∀ j ∈ [M.face d,M.rot (M.rot (M.face d))], ∀ y ∈ chainYs (stem j), y < b)
    (oldLeaf : ∀ x ∈ (fringe d).flatMap leafOld, x < b) (ndLeaf : ((fringe d).flatMap leafOld).Nodup)
    (X : List MacroVertex)
    (St : T.SweepState2 (T.tag2Prepare M hostIn legs root stem fringe d b m) (M.shore (M.face d))
      (tag1SideY M legs root stem d b)
      (leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1)
      (hostIn (M.face d)) (hostName (M.name (M.face d))) (passIn (fringe d) (hostIn d) (hostName (M.name d)))
      (tag1Interval M hostIn fringe d b) b m.1.length 8 X) :
    WiringWellFormed (T.tag2SweptEvents M hostIn legs root stem fringe d b m) ∧
      NamesBefore b (8 + 2 * (tag1Interval M hostIn fringe d b).length)
        (T.tag2SweptEvents M hostIn legs root stem fringe d b m) := by
  set n := (tag1Interval M hostIn fringe d b).length with hn
  have sn : ∀ {k k' j : ℕ}, k' < k → sweepName b k' j < b ∨ ∃ k'' j', k'' < k ∧ sweepName b k' j = sweepName b k'' j' :=
    fun h => Or.inr ⟨_,_,h,rfl⟩
  have stemB : ∀ j ∈ [M.face d,M.rot (M.rot (M.face d))], ∀ k,
      ∀ y ∈ chainYs (stem j), y < b ∨ ∃ k' j', k' < k ∧ y = sweepName b k' j' := fun j hj k y hy =>
    Or.inl (oldStem j hj y hy)
  obtain ⟨wS,nS,oS⟩ := T.sweepEvents2_wf (M.shore (M.face d)) b m.1.length mates n 8 _ _ _ _ _ _ _ X le_rfl St
  have step : ∀ {κ₀ κ κ' : ℕ} {P Q : List WiringEvent}, κ₀ ≤ κ → κ ≤ κ' → WiringWellFormed P ∧ NamesBefore b κ₀ P →
      WiringWellFormed Q ∧ NamesBefore b κ' Q ∧ OutputsFrom b κ Q → WiringWellFormed (P ++ Q) ∧ NamesBefore b κ' (P ++ Q) :=
    fun {κ₀} {κ} {κ'} {P} {Q} le₀ le hP hQ => ⟨wiringWellFormed_append_steps b κ P Q hP.1 hQ.1 (hP.2.mono le₀) hQ.2.2,
      (hP.2.mono (le₀.trans le)).append hQ.2.1⟩
  have clearPartRev : ∀ (m' : Macro) (k : ℕ) (os : List ℕ) (links : List StripLink), os ≠ [] →
      (∀ y ∈ chainYs links, y < b ∨ ∃ k' j, k' < k ∧ y = sweepName b k' j) →
      WiringWellFormed (clearStepEventsRev m' b k os links) ∧ NamesBefore b (k+1) (clearStepEventsRev m' b k os links) ∧
        OutputsFrom b k (clearStepEventsRev m' b k os links) := fun m' k os links one h => by
    rw [clearStepEventsRev_eq]
    have one' : os.reverse ≠ [] := by simpa using one
    exact ⟨clearStepEvents_wf m' b k os.reverse links one' (chainCross_before links h),
      clearStepEvents_names m' b k os.reverse links one' (chainCross_before links h),
      clearStepEvents_outputs m' b k os.reverse links one'⟩
  have pe := stemB (M.face d) (by simp)
  have pby := stemB (M.rot (M.rot (M.face d))) (by simp)
  have yCons : ∀ (y₁ y₂ r : ℕ) (L : List StripLink) (k : ℕ), (y₁ < b ∨ ∃ k' j, k' < k ∧ y₁ = sweepName b k' j) →
      (y₂ < b ∨ ∃ k' j, k' < k ∧ y₂ = sweepName b k' j) →
      (∀ y ∈ chainYs L, y < b ∨ ∃ k' j, k' < k ∧ y = sweepName b k' j) →
      ∀ y ∈ chainYs ((y₁,y₂,r,false) :: L), y < b ∨ ∃ k' j, k' < k ∧ y = sweepName b k' j := by
    intro y₁ y₂ r L k h₁ h₂ hL y hy
    rw [chainYs_cons] at hy
    simp only [List.mem_cons] at hy
    rcases hy with rfl | rfl | hy
    · exact h₁
    · exact h₂
    · exact hL y hy
  have hA : ∀ (len : ℕ → ℕ), WiringWellFormed (if fringe d = [] then [] else passEvents len
      (fun j => sweepName b 1 (3 + j)) (passName b 0 5 ((fringe d).flatMap leafOld)) (fringe d) (sweepName b 0 1)
      (sweepName b 0 2)) ∧ NamesBefore b 2 (if fringe d = [] then [] else passEvents len
      (fun j => sweepName b 1 (3 + j)) (passName b 0 5 ((fringe d).flatMap leafOld)) (fringe d) (sweepName b 0 1)
      (sweepName b 0 2)) := fun len => by
    split_ifs
    · exact ⟨wiringWellFormed_nil,fun _ h => absurd h List.not_mem_nil⟩
    · obtain ⟨w,nm,-⟩ := passEvents_step_wf_idx len b 0 1 2 5 (fringe d) (by omega)
        (by omega) ndLeaf (fun x hx => Or.inl (oldLeaf x hx))
      exact ⟨w,nm⟩
  unfold tag2SweptEvents tag2PrepEvents
  dsimp only
  refine step (κ₀ := 7) (κ := 8) (κ' := 8 + 2 * n) (by omega) (by omega) ?_ ⟨wS,nS,oS⟩
  refine step (κ₀ := 6) (κ := 6) (κ' := 7) le_rfl (by omega) ?_
    (clearPartRev _ 6 _ _ (by simp) (yCons _ _ _ _ 6 (sn (by omega)) (sn (by omega)) (pby 6)))
  exact step (κ₀ := 2) (κ := 5) (κ' := 6) (by omega) (by omega) (hA _)
    (clearPartRev _ 5 _ _ (List.cons_ne_nil _ _) (yCons _ _ _ _ 5 (sn (by omega)) (sn (by omega)) (pe 5)))

/-- The ribbons of the strips of the two sides at the end of the sweep of the black leaf petal are below the base or
of a step before `8 + 2n`. -/
theorem tag2SweepEnd_ys (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d b : ℕ) (m : Macro)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) (X : List MacroVertex)
    (St : T.SweepState2 (T.tag2Prepare M hostIn legs root stem fringe d b m) (M.shore (M.face d))
      (tag1SideY M legs root stem d b)
      (leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1)
      (hostIn (M.face d)) (hostName (M.name (M.face d))) (passIn (fringe d) (hostIn d) (hostName (M.name d)))
      (tag1Interval M hostIn fringe d b) b m.1.length 8 X) :
    let E := sweepEnd2 (M.shore (M.face d)) b (tag1Interval M hostIn fringe d b).length 8
      (tag1Interval M hostIn fringe d b) (tag1SideY M legs root stem d b)
      (leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1)
      (passIn (fringe d) (hostIn d) (hostName (M.name d)))
    ∀ y ∈ [E.1.y₁,E.1.y₂,E.2.1.y₁,E.2.1.y₂],
      y < b ∨ ∃ k' j, k' < 8 + 2 * (tag1Interval M hostIn fringe d b).length ∧ y = sweepName b k' j := by
  intro E y hy
  obtain ⟨X',Sf,-⟩ := T.sweep2_end (M.shore (M.face d)) b m.1.length mates _ 8 _ _ _ _ _ _ _ X le_rfl St
  have fin := Sf.core.namesIn T
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl <;> exact Sf.core.fresh _ (fin _ (by simp [E,coreNames,graftNames]))

/-- **The events of the black leaf petal are a well-formed record** (Section 14): given the old `Y`
ribbons of the stems of
`e` and of the bare corner `ay`, the distinct old ribbons of the fringe leaves of `d`, a leaf of the shore of `v` on
the interval, and the state of the sweep that the preparation reaches. -/
theorem wiringWellFormed_tag2Events (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d b : ℕ) (m : Macro)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (oldStem : ∀ j ∈ [M.face d,M.rot (M.rot (M.face d))], ∀ y ∈ chainYs (stem j), y < b)
    (oldLeaf : ∀ x ∈ (fringe d).flatMap leafOld, x < b) (ndLeaf : ((fringe d).flatMap leafOld).Nodup)
    (graft : ∃ f ∈ tag1Interval M hostIn fringe d b, f.shore ≠ M.shore (M.face d))
    (X : List MacroVertex)
    (St : T.SweepState2 (T.tag2Prepare M hostIn legs root stem fringe d b m) (M.shore (M.face d))
      (tag1SideY M legs root stem d b)
      (leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1)
      (hostIn (M.face d)) (hostName (M.name (M.face d))) (passIn (fringe d) (hostIn d) (hostName (M.name d)))
      (tag1Interval M hostIn fringe d b) b m.1.length 8 X) :
    WiringWellFormed (T.tag2Events M hostIn legs root stem fringe d b m) := by
  set n := (tag1Interval M hostIn fringe d b).length with hn
  obtain ⟨wP,nP⟩ := T.tag2SweptEvents_wf M hostIn legs root stem fringe d b m mates oldStem oldLeaf ndLeaf X St
  have ys := T.tag2SweepEnd_ys M hostIn legs root stem fringe d b m mates X St
  dsimp only at ys
  have ne : (sweepEnd2 (M.shore (M.face d)) b n 8 (tag1Interval M hostIn fringe d b) (tag1SideY M legs root stem d b)
      (leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1)
      (passIn (fringe d) (hostIn d) (hostName (M.name d)))).2.1.others ≠ [] :=
    sweepEnd2_others_ne _ b n 8 _ _ _ _ le_rfl graft
  have step : ∀ {κ₀ κ κ' : ℕ} {P Q : List WiringEvent}, κ₀ ≤ κ → κ ≤ κ' → WiringWellFormed P ∧ NamesBefore b κ₀ P →
      WiringWellFormed Q ∧ NamesBefore b κ' Q ∧ OutputsFrom b κ Q → WiringWellFormed (P ++ Q) ∧ NamesBefore b κ' (P ++ Q) :=
    fun {κ₀} {κ} {κ'} {P} {Q} le₀ le hP hQ => ⟨wiringWellFormed_append_steps b κ P Q hP.1 hQ.1 (hP.2.mono le₀) hQ.2.2,
      (hP.2.mono (le₀.trans le)).append hQ.2.1⟩
  have clearPart : ∀ (m' : Macro) (k : ℕ) (os : List ℕ) (links : List StripLink), os ≠ [] →
      (∀ y ∈ chainYs links, y < b ∨ ∃ k' j, k' < k ∧ y = sweepName b k' j) →
      WiringWellFormed (clearStepEvents m' b k os links) ∧ NamesBefore b (k+1) (clearStepEvents m' b k os links) ∧
        OutputsFrom b k (clearStepEvents m' b k os links) := fun m' k os links one h =>
    ⟨clearStepEvents_wf m' b k os links one (chainCross_before links h),
      clearStepEvents_names m' b k os links one (chainCross_before links h),clearStepEvents_outputs m' b k os links one⟩
  have two : ∀ (y₁ y₂ r k : ℕ), (y₁ < b ∨ ∃ k' j, k' < k ∧ y₁ = sweepName b k' j) →
      (y₂ < b ∨ ∃ k' j, k' < k ∧ y₂ = sweepName b k' j) →
      ∀ y ∈ chainYs [(y₁,y₂,r,false)], y < b ∨ ∃ k' j, k' < k ∧ y = sweepName b k' j := by
    intro y₁ y₂ r k h₁ h₂ y hy
    rw [chainYs_cons] at hy
    simp only [chainYs,List.flatMap_nil,List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl | rfl
    · exact h₁
    · exact h₂
  have lift : ∀ {y : ℕ}, (y < b ∨ ∃ k' j, k' < 8 + 2 * n ∧ y = sweepName b k' j) →
      y < b ∨ ∃ k' j, k' < 8 + 2 * n + 1 ∧ y = sweepName b k' j :=
    fun h => h.imp_right fun ⟨k',j,hk,e⟩ => ⟨k',j,by omega,e⟩
  unfold tag2Events
  dsimp only
  refine (step (κ₀ := 8 + 2 * n + 1) (κ := 8 + 2 * n + 1) (κ' := 8 + 2 * n + 2) le_rfl (by omega) ?_
    (clearPart _ _ _ _ (List.cons_ne_nil _ _) (two _ _ _ _ (lift (ys _ (by simp))) (lift (ys _ (by simp)))))).1
  exact step (κ₀ := 8 + 2 * n) (κ := 8 + 2 * n) (κ' := 8 + 2 * n + 1) le_rfl (by omega) ⟨wP,nP⟩
    (clearPart _ _ _ _ ne (two _ _ _ _ (ys _ (by simp)) (ys _ (by simp))))

/-- **The events of the black leaf petal without grafts are a well-formed record** (Section 14). -/
theorem wiringWellFormed_tag2EventsBare (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d b : ℕ) (m : Macro)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (oldStem : ∀ j ∈ [M.face d,M.rot (M.rot (M.face d))], ∀ y ∈ chainYs (stem j), y < b)
    (oldLeaf : ∀ x ∈ (fringe d).flatMap leafOld, x < b) (ndLeaf : ((fringe d).flatMap leafOld).Nodup)
    (X : List MacroVertex)
    (St : T.SweepState2 (T.tag2Prepare M hostIn legs root stem fringe d b m) (M.shore (M.face d))
      (tag1SideY M legs root stem d b)
      (leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1)
      (hostIn (M.face d)) (hostName (M.name (M.face d))) (passIn (fringe d) (hostIn d) (hostName (M.name d)))
      (tag1Interval M hostIn fringe d b) b m.1.length 8 X) :
    WiringWellFormed (T.tag2EventsBare M hostIn legs root stem fringe d b m) := by
  set n := (tag1Interval M hostIn fringe d b).length with hn
  obtain ⟨wP,nP⟩ := T.tag2SweptEvents_wf M hostIn legs root stem fringe d b m mates oldStem oldLeaf ndLeaf X St
  have ys := T.tag2SweepEnd_ys M hostIn legs root stem fringe d b m mates X St
  dsimp only at ys
  have two : ∀ (y₁ y₂ r k : ℕ), (y₁ < b ∨ ∃ k' j, k' < k ∧ y₁ = sweepName b k' j) →
      (y₂ < b ∨ ∃ k' j, k' < k ∧ y₂ = sweepName b k' j) →
      ∀ y ∈ chainYs [(y₁,y₂,r,false)], y < b ∨ ∃ k' j, k' < k ∧ y = sweepName b k' j := by
    intro y₁ y₂ r k h₁ h₂ y hy
    rw [chainYs_cons] at hy
    simp only [chainYs,List.flatMap_nil,List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl | rfl
    · exact h₁
    · exact h₂
  unfold tag2EventsBare
  dsimp only
  exact wiringWellFormed_append_steps b (8 + 2 * n) _ _ wP
    (clearStepEvents_wf _ b _ _ _ (List.cons_ne_nil _ _)
      (chainCross_before _ (two _ _ _ _ (ys _ (by simp)) (ys _ (by simp))))) nP
    (clearStepEvents_outputs _ b _ _ _ (List.cons_ne_nil _ _))

end ReplayTable

end SymPlGH.Record.Direct
