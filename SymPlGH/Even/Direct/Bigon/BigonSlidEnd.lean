module

public import SymPlGH.Even.Direct.Bigon.BigonSlidWords
public import SymPlGH.Even.Direct.Bigon.BigonSweepNodes
public import SymPlGH.Even.Direct.Bigon.BigonTrack
public import SymPlGH.Even.Direct.Degree.DegreeTwoNextCData

/-!
# The slid leaves at the end of the sweep

See Lemma 14.9. Every leaf slid by the sweep keeps the structure of a fringe leaf to
the end of the sweep (`sweep_slidShapes`): it joins the other nodes of the state of the sweep after its step, which
carries it along, renamed by the slides after it (`sweep_trackWord`); so the leaves slid to the bare corners, as
`sweepSlidU` and `sweepSlidV` write them, read their words in the drawing at the end of the sweep.

* `ReplayTable.LeafShape.renameAll`: a renamed fringe leaf keeps its structure when its ribbons keep their words.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **A renamed fringe leaf keeps its structure** when its renamed input, legs and `Y` ribbons carry the words of the
ribbons they rename. -/
theorem LeafShape.renameAll {word word' : ℕ → Word} {f : FringeLeaf} (h : T.LeafShape word f) (ρ : ℕ → ℕ)
    (same : ∀ e ∈ f.input :: (linkLegs f.leg f.links ++ chainYs f.links), word' (ρ e) = word e) :
    T.LeafShape word' (f.renameAll ρ) := by
  refine ⟨h.member,fun l hl => ?_,ChainWords.renameAll ρ (fun e he => same e (List.mem_cons_of_mem _ he)) h.chain,
    fun a ha => ?_⟩
  · obtain ⟨l₀,hl₀,rfl⟩ := List.mem_map.mp hl
    exact h.flags l₀ hl₀
  · have e : word' (ρ f.input) = word f.input := same f.input List.mem_cons_self
    have ha' : a ∈ word' (ρ f.input) := ha
    rw [e] at ha'
    exact h.oldInput a ha'

/-- A ribbon of a fringe leaf is a port of one of its nodes. -/
theorem leaf_port_of_mem (f : FringeLeaf) (e : ℕ) (he : e ∈ f.input :: (linkLegs f.leg f.links ++ chainYs f.links)) :
    ∃ v ∈ FringeLeaf.nodes T f, ∃ p ∈ v.2, p.1 = e := by
  have h := leafRibbons_ports T f e (List.mem_cons_of_mem _ he)
  obtain ⟨v,hv,hp⟩ := List.mem_flatMap.mp h
  obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hp
  exact ⟨v,hv,p,hp',rfl⟩

/-- The two host ribbons of a fringe leaf are ports of its nodes. -/
theorem leaf_hostPorts (f : FringeLeaf) :
    (∃ v ∈ FringeLeaf.nodes T f, ∃ p ∈ v.2, p.1 = f.hostIn) ∧
        ∃ v ∈ FringeLeaf.nodes T f, ∃ p ∈ v.2, p.1 = f.hostOut := by
  constructor
  · obtain ⟨v,hv,hp⟩ := List.mem_flatMap.mp ((leafNodes_portList T f).symm.subset List.mem_cons_self)
    obtain ⟨p,hp',e⟩ := List.mem_map.mp hp
    exact ⟨v,hv,p,hp',e⟩
  · obtain ⟨v,hv,hp⟩ := List.mem_flatMap.mp (leafRibbons_ports T f f.hostOut List.mem_cons_self)
    obtain ⟨p,hp',e⟩ := List.mem_map.mp hp
    exact ⟨v,hv,p,hp',e⟩

/-- **A leaf among the other nodes of a state of the sweep keeps its structure to the end of the sweep**, renamed along
the sweep. -/
theorem sweep_leafShape (s : Bool) (base e₀ : ℕ) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (n k : ℕ) (fs : List FringeLeaf) (m : Macro) (U V : SlideSide) (uIn uOut vIn : ℕ) (X : List MacroVertex)
    (len : fs.length ≤ n) (St : T.SweepState m s U V uIn uOut vIn fs base e₀ k X) (g : FringeLeaf)
    (gX : ∀ v ∈ FringeLeaf.nodes T g, v ∈ X)
    (shape : T.LeafShape (macroWord m) g ∧ PathChain T.letterPath 1 (macroWord m g.input) ∧
      macroWord m g.hostIn = [(T.L.host,false)] ∧ macroWord m g.hostOut = [(T.L.host,false)]) :
    T.LeafShape (macroWord (T.sweep s base e₀ n k fs m U V uIn vIn)) (g.renameAll (sweepTrackName s base n k fs U V)) ∧
      PathChain T.letterPath 1 (macroWord (T.sweep s base e₀ n k fs m U V uIn vIn)
        (g.renameAll (sweepTrackName s base n k fs U V)).input) ∧
      macroWord (T.sweep s base e₀ n k fs m U V uIn vIn) (g.renameAll (sweepTrackName s base n k fs U V)).hostIn =
        [(T.L.host,false)] ∧
      macroWord (T.sweep s base e₀ n k fs m U V uIn vIn) (g.renameAll (sweepTrackName s base n k fs U V)).hostOut =
        [(T.L.host,false)] := by
  have port : ∀ v ∈ FringeLeaf.nodes T g, ∀ p ∈ v.2,
      macroWord (T.sweep s base e₀ n k fs m U V uIn vIn) (sweepTrackName s base n k fs U V p.1) = macroWord m p.1 :=
    fun v hv p hp => T.sweep_trackWord s base e₀ mates n k fs m U V uIn uOut vIn X len St v (gX v hv) p hp
  have tw : ∀ e ∈ g.input :: (linkLegs g.leg g.links ++ chainYs g.links),
      macroWord (T.sweep s base e₀ n k fs m U V uIn vIn) (sweepTrackName s base n k fs U V e) = macroWord m e := by
    intro e he
    obtain ⟨v,hv,p,hp,rfl⟩ := T.leaf_port_of_mem g e he
    exact port v hv p hp
  obtain ⟨⟨vi,hvi,pi,hpi,ei⟩,⟨vo,hvo,po,hpo,eo⟩⟩ := T.leaf_hostPorts g
  have hin := port vi hvi pi hpi
  have hout := port vo hvo po hpo
  rw [ei] at hin
  rw [eo] at hout
  refine ⟨shape.1.renameAll T _ tw,?_,hin.trans shape.2.2.1,hout.trans shape.2.2.2⟩
  show PathChain T.letterPath 1 (macroWord (T.sweep s base e₀ n k fs m U V uIn vIn)
    (sweepTrackName s base n k fs U V g.input))
  rw [tw g.input List.mem_cons_self]
  exact shape.2.1

/-- **The leaves slid by the sweep keep the structure of fringe leaves to its end** (Section 14). -/
theorem sweep_slidShapes (s : Bool) (base e₀ : ℕ) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) :
    ∀ (n k : ℕ) (fs : List FringeLeaf) (m : Macro) (U V : SlideSide) (uIn uOut vIn : ℕ) (X : List MacroVertex),
      fs.length ≤ n → T.SweepState m s U V uIn uOut vIn fs base e₀ k X →
      ∀ g ∈ sweepSlidU s base n k fs U V ++ sweepSlidV s base n k fs U V vIn,
        T.LeafShape (macroWord (T.sweep s base e₀ n k fs m U V uIn vIn)) g ∧
        PathChain T.letterPath 1 (macroWord (T.sweep s base e₀ n k fs m U V uIn vIn) g.input) ∧
        macroWord (T.sweep s base e₀ n k fs m U V uIn vIn) g.hostIn = [(T.L.host,false)] ∧
        macroWord (T.sweep s base e₀ n k fs m U V uIn vIn) g.hostOut = [(T.L.host,false)] := by
  intro n
  induction n with
  | zero => intro k fs m U V uIn uOut vIn X _ _ g hg; simp [sweepSlidU,sweepSlidV] at hg
  | succ n ih =>
      intro k fs m U V uIn uOut vIn X len St g hg
      rcases fs with _ | ⟨f,rest⟩
      · simp [sweepSlidU,sweepSlidV] at hg
      have lenRest : rest.length ≤ n := by simpa using len
      by_cases hf : f.shore = s
      · simp only [sweepSlidU,sweepSlidV,hf,↓reduceIte,List.cons_append,List.mem_cons] at hg
        rw [T.sweep_after s base e₀ n k f rest m U V uIn vIn hf]
        have St' := T.sweepState_afterJ_next m s U V uIn uOut vIn f rest base e₀ k X St hf
        rcases hg with rfl | hg
        · refine T.sweep_leafShape s base e₀ mates n (k+1) rest _ _ V uIn f.hostOut vIn _ lenRest St' _
            (fun v hv => List.mem_append_left _ (List.mem_append_right _ hv)) ?_
          exact T.sweepCore_afterJ_slidShape m s U _ _ _ uIn uOut vIn f rest base e₀ k X (St.toCore T)
        · exact ih (k+1) rest _ _ V uIn f.hostOut vIn _ lenRest St' g hg
      · have hf' : f.shore = !s := by cases hs : f.shore <;> cases s <;> simp_all
        simp only [sweepSlidU,sweepSlidV,hf,↓reduceIte] at hg
        rw [T.sweep_pass s base e₀ n k f rest m U V uIn vIn hf]
        by_cases ne : rest = []
        · subst ne
          have hv : vIn = f.hostOut := St.path.2
          subst hv
          have p0 : T.passOpt m (!s) (sweepPassName base k []) [] (linkEnd f.leg f.links) f.hostIn f.hostOut
              f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀ = m := by
            simp [passOpt]
          simp only [p0,passedLeaf_nil,List.map_nil,shiftPath] at hg ⊢
          have St₁ : T.SweepState m s U V uIn uOut f.hostOut ([] ++ [f]) base e₀ (k+1) X := St.mono T (Nat.le_succ k)
          have yoNew := sweepName_not_mem m base k St.fresh 0
          have St₂ := T.sweepState_beforeJ_next m s U V uIn uOut f.hostOut [] f base e₀ k X St₁ hf' yoNew
          rw [← List.append_assoc,List.mem_append,List.mem_singleton] at hg
          rcases hg with hg | rfl
          · exact ih (k+2) [] _ U _ uIn uOut f.hostIn _ (Nat.zero_le _) St₂ g hg
          · refine T.sweep_leafShape s base e₀ mates n (k+2) [] _ U _ uIn uOut f.hostIn _ (Nat.zero_le _) St₂ _
              (fun v hv => List.mem_append_left _ (List.mem_append_right _ hv)) ?_
            exact T.sweepState_beforeJ_slidShape m s U V uIn uOut [] f base e₀ k X St₁ yoNew
        · have p0 : T.passOpt m (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn
              f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀ =
              T.passStep m (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn
              f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀ := by
            simp only [passOpt,ne,↓reduceIte]
          simp only [p0]
          have St₁ := T.sweepState_pass_next m s U V uIn uOut vIn f rest base e₀ k X St hf' ne mates
          have yoNew := T.sweepState_pass_yoNew m s U V uIn uOut vIn f rest base e₀ k X St
          rw [p0] at yoNew
          have St₂ := T.sweepState_beforeJ_next _ s U V uIn f.hostIn vIn _ _ base e₀ k _ St₁ hf' yoNew
          rw [← List.append_assoc,List.mem_append,List.mem_singleton] at hg
          rcases hg with hg | rfl
          · exact ih (k+2) _ _ U _ uIn f.hostIn _ _ (by rw [shiftPath_length,List.length_map]; exact lenRest) St₂
              g hg
          · refine T.sweep_leafShape s base e₀ mates n (k+2) _ _ U _ uIn f.hostIn _ _
              (by rw [shiftPath_length,List.length_map]; exact lenRest) St₂ _
              (fun v hv => List.mem_append_left _ (List.mem_append_right _ hv)) ?_
            exact T.sweepState_beforeJ_slidShape _ s U V uIn f.hostIn _ _ base e₀ k _ St₁ yoNew

end ReplayTable

end SymPlGH.Record.Direct
