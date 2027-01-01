module

public import SymPlGH.Even.Direct.Tag1Numbers

/-!
# The numbers of the state after the black bigon move

Lemma 14.23 (the count). The events of a move have kinds at most `4`,
starts `0` and lengths at most a bound (`EventShape`). The events of the black bigon move read the words of the drawings
of its steps, and a bundled wire reads the concatenation of crossed words, which its step appends to the word program:
the concatenated word of crossings has at most two to the program before it and the crossings letters
(`crossLength_le_two_pow`), and a clearing (`ReplayTable.le_length_clearOpt`) and a corner pass
(`ReplayTable.le_length_passOpt`) append at least one word per crossing. So every length is at most two to the word
program after the step, hence after the move: for a clearing (`clearStepEvents_eventShape`), the steps of the
preparation (`ReplayTable.passOpt_eventShape`, `ReplayTable.sideA_eventShape`, `ReplayTable.sideBX_eventShape`,
`ReplayTable.sideBY_eventShape`), the sweep (`ReplayTable.sweepEvents_eventShape`), the closing
(`ReplayTable.closeFace_eventShape`) and the move (`ReplayTable.tag1Events_eventShape`).

The state after the move keeps its numbers below `B` (`MacroState.NumbersBelow.tag1State`) when `B` is above the labels
and the decoders of the table, the slots of the move, two to the word program after the move and the ports after the
move.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

/-- The kinds, starts and lengths of the events `E` are at most `4`, `0` and `L`. -/
def EventShape (L : ℕ) (E : List WiringEvent) : Prop :=
  ∀ ev ∈ E, ev.1 ≤ 4 ∧ ∀ iv ∈ ev.2, iv.2.1 = 0 ∧ iv.2.2 ≤ L

namespace EventShape

/-- The empty event list has the event shape. -/
theorem nil (L : ℕ) : EventShape L [] := fun _ h => absurd h List.not_mem_nil

/-- The event shape is preserved by concatenation. -/
theorem append {L : ℕ} {E E' : List WiringEvent} (h : EventShape L E) (h' : EventShape L E') :
    EventShape L (E ++ E') := fun ev hev => (List.mem_append.mp hev).elim (h ev) (h' ev)

/-- The event shape holds for every larger bound. -/
theorem mono {L L' : ℕ} {E : List WiringEvent} (h : EventShape L E) (hL : L ≤ L') : EventShape L' E :=
  fun ev hev => ⟨(h ev hev).1, fun iv hiv => ⟨((h ev hev).2 iv hiv).1, ((h ev hev).2 iv hiv).2.trans hL⟩⟩

/-- **Events of a bounded shape have their numbers below `B`** when their names are below `B`, `4 ≤ B` and their
lengths are at most `B`. -/
theorem numbers_below {L B : ℕ} {E : List WiringEvent} (h : EventShape L E) (h4 : 4 ≤ B) (hL : L ≤ B)
    (hn : ∀ e ∈ recordNames E, e ≤ B) :
    ∀ ev ∈ E, ev.1 ≤ B ∧ ∀ iv ∈ ev.2, iv.1 ≤ B ∧ iv.2.1 ≤ B ∧ iv.2.2 ≤ B :=
  events_numbersBelow hn fun ev hev => ⟨(h ev hev).1.trans h4, fun iv hiv =>
    ⟨by rw [((h ev hev).2 iv hiv).1]; exact Nat.zero_le _, ((h ev hev).2 iv hiv).2.trans hL⟩⟩

end EventShape

/-- **The concatenated word of crossings of a drawing** has at most two to its word program and the crossings
letters. -/
theorem crossLength_le_two_pow (m : Macro) (ξ : List (ℕ × Bool)) :
    crossLength (fun e => (macroWord m e).length) ξ ≤ 2 ^ (m.1.length + ξ.length) := by
  refine (crossLength_le fun p _ => macroWord_length_le m p.1).trans ?_
  rw [pow_add, Nat.mul_comm]
  exact Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le

/-- The clearing events have the event shape of the crossing length. -/
theorem clearEvents_eventShape (len tmp : ℕ → ℕ) (links : List StripLink) (ts : List (ℕ × ℕ × ℕ)) (B B' : ℕ) :
    EventShape (crossLength len (chainCross links)) (clearEvents len tmp links ts B B') :=
  EventShape.append (bundleEvents_shape len tmp B _) (contEvents_shape B _ _)

/-- **The events of a clearing on a drawing** have lengths at most two to its word program and the crossings of the
chain. -/
theorem clearStepEvents_eventShape (m : Macro) (base k : ℕ) (os : List ℕ) (links : List StripLink) :
    EventShape (2 ^ (m.1.length + (chainCross links).length)) (clearStepEvents m base k os links) := by
  unfold clearStepEvents
  split_ifs
  · exact EventShape.nil _
  · exact (clearEvents_eventShape _ _ _ _ _ _).mono (crossLength_le_two_pow m _)

/-- The reversed clearing step events have the event shape of a power of two. -/
theorem clearStepEventsRev_eventShape (m : Macro) (base k : ℕ) (os : List ℕ) (links : List StripLink) :
    EventShape (2 ^ (m.1.length + (chainCross links).length)) (clearStepEventsRev m base k os links) := by
  rw [clearStepEventsRev_eq]
  exact clearStepEvents_eventShape m base k os.reverse links

/-- **The event of a slide on a drawing** has its length at most two to its word program. -/
theorem slideEvents_eventShape (m : Macro) (y₂ ym : ℕ) :
    EventShape (2 ^ m.1.length) (slideEvents (fun e => (macroWord m e).length) y₂ ym) := by
  intro ev hev
  simp only [slideEvents, List.mem_singleton] at hev
  subst hev
  refine ⟨by simp [WiringEvent.continuation], fun iv hiv => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hiv
  rcases hiv with rfl | rfl <;> exact ⟨rfl, macroWord_length_le m y₂⟩

/-- **The events of a corner pass on a drawing** have lengths at most two to its word program and the crossings of the
passed path. -/
theorem passEvents_eventShape (m : Macro) (tmp σ : ℕ → ℕ) (fs : List FringeLeaf) (B B' : ℕ) :
    EventShape (2 ^ (m.1.length + (pathCrossings fs).length))
      (passEvents (fun e => (macroWord m e).length) tmp σ fs B B') :=
  passEvents_shape _ tmp σ fs B B' (crossLength_le_two_pow m _) fun e _ =>
    (macroWord_length_le m e).trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ _))

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **A clearing appends at least one word per crossing** of its chain to the word program. -/
theorem le_length_clearOpt (m : Macro) (s : Bool) (root : ℕ) {links : List StripLink} (hl : links ≠ [])
    (ts : List (ℕ × ℕ × ℕ)) (B B' e₀ : ℕ) :
    m.1.length + (chainCross links).length ≤ (T.clearOpt m s root links ts B B' e₀).1.length := by
  simp only [ReplayTable.clearOpt, hl, ↓reduceIte, ReplayTable.permCopy_prog, ReplayTable.clearStep,
    ReplayTable.bundleChainStep, Macro.replaceRegion, Macro.withCross, Macro.extendWords, List.length_append,
    CoreProg.length_crossNodes]
  omega

/-- **A corner pass appends at least one word per crossing** of its passed path to the word program. -/
theorem le_length_passOpt (m : Macro) (s : Bool) (σ : ℕ → ℕ) {fs : List FringeLeaf} (hfs : fs ≠ [])
    (ℓ a b h g B B' e₀ : ℕ) :
    m.1.length + (pathCrossings fs).length ≤ (T.passOpt m s σ fs ℓ a b h g B B' e₀).1.length := by
  simp only [ReplayTable.passOpt, hfs, ↓reduceIte, ReplayTable.passStep, Macro.replaceRegion, Macro.withCross,
    Macro.extendWords, List.length_append, CoreProg.length_crossNodes]
  omega

/-- The events of a corner pass have lengths at most two to the word program after the pass. -/
theorem passOpt_eventShape (m : Macro) (s : Bool) (σ : ℕ → ℕ) (fs : List FringeLeaf) (ℓ a b h g B B' e₀ : ℕ)
    (tmp σ' : ℕ → ℕ) (C C' : ℕ) :
    EventShape (2 ^ (T.passOpt m s σ fs ℓ a b h g B B' e₀).1.length)
      (if fs = [] then [] else passEvents (fun e => (macroWord m e).length) tmp σ' fs C C') := by
  split_ifs with hfs
  · exact EventShape.nil _
  · exact (passEvents_eventShape m tmp σ' fs C C').mono
      (Nat.pow_le_pow_right (by norm_num) (T.le_length_passOpt m s σ hfs ℓ a b h g B B' e₀))

/-- The events of the first half of the preparation of an endpoint have lengths at most two to the word program after
it. -/
theorem sideA_eventShape (m : Macro) (t : Bool) (ra : ℕ) (others : List ℕ) (La : List StripLink) (base K e₀ : ℕ) :
    EventShape (2 ^ (T.sideA m t ra others La base K e₀).1.length)
      (clearStepEventsRev (T.insertStrip m t ra (sweepName base K 0) (sweepName base K 1) (sweepName base K 2) e₀
        others) base (K + 1) others ((sweepName base K 1, sweepName base K 2, ra, false) :: La)) := by
  unfold ReplayTable.sideA
  exact (clearStepEventsRev_eventShape _ _ _ _ _).mono
    (Nat.pow_le_pow_right (by norm_num) (T.le_length_clearOpt _ _ _ (List.cons_ne_nil _ _) _ _ _ _))

/-- The events of the second half of the preparation of the endpoint `x` have lengths at most two to the word program
after it. -/
theorem sideBX_eventShape (m : Macro) (t : Bool) (ℓ f : ℕ) (rest : List ℕ) (L : List StripLink) (base K e₀ : ℕ) :
    EventShape (2 ^ (T.sideBX m t ℓ f rest L base K e₀).1.length) (clearStepEventsRev m base K (ℓ :: rest) L) := by
  by_cases hL : L = []
  · subst hL
    exact EventShape.nil _
  · refine (clearStepEventsRev_eventShape _ _ _ _ _).mono (Nat.pow_le_pow_right (by norm_num) ?_)
    unfold ReplayTable.sideBX
    rw [ReplayTable.permCopy_prog]
    exact T.le_length_clearOpt (T.permCopy m (ℓ :: (rest ++ [f])) (f :: ℓ :: rest)) _ _ hL _ _ _ _

/-- The events of the second half of the preparation of the endpoint `y` have lengths at most two to the word program
after it. -/
theorem sideBY_eventShape (m : Macro) (t : Bool) (ℓ f : ℕ) (rest : List ℕ) (L : List StripLink) (base K e₀ : ℕ) :
    EventShape (2 ^ (T.sideBY m t ℓ f rest L base K e₀).1.length) (clearStepEventsRev m base K (rest ++ [ℓ]) L) := by
  by_cases hL : L = []
  · subst hL
    exact EventShape.nil _
  · refine (clearStepEventsRev_eventShape _ _ _ _ _).mono (Nat.pow_le_pow_right (by norm_num) ?_)
    unfold ReplayTable.sideBY
    rw [ReplayTable.permCopy_prog]
    exact T.le_length_clearOpt (T.permCopy m (ℓ :: f :: rest) (f :: (rest ++ [ℓ]))) _ _ hL _ _ _ _

/-- The events of the closing of the face have lengths at most two to the word program after it. -/
theorem closeFace_eventShape (m : Macro) (s : Bool) (U V : SlideSide) (uIn w base k e₀ : ℕ) :
    EventShape (2 ^ (T.closeFace m s U V uIn w base k e₀).1.length)
        (clearStepEvents m base k (V.others ++ [V.r]) [(V.y₁, V.y₂, V.ℓ, false)]) ∧
      EventShape (2 ^ (T.closeFace m s U V uIn w base k e₀).1.length)
        (clearStepEvents (T.clearOpt m (!s) V.n [(V.y₁, V.y₂, V.ℓ, false)] (clearChain base k (V.others ++ [V.r]) 0)
          (sweepName base k 0) (chainOut (sweepName base k 0) (clearChain base k (V.others ++ [V.r]) 0)) e₀)
          base (k + 1) (U.r :: U.others) [(U.y₁, U.y₂, U.ℓ, false)]) := by
  have h₁ := T.le_length_clearOpt m (!s) V.n (List.cons_ne_nil (V.y₁, V.y₂, V.ℓ, false) [])
    (clearChain base k (V.others ++ [V.r]) 0) (sweepName base k 0)
    (chainOut (sweepName base k 0) (clearChain base k (V.others ++ [V.r]) 0)) e₀
  have h₂ := T.le_length_clearOpt (T.clearOpt m (!s) V.n [(V.y₁, V.y₂, V.ℓ, false)]
      (clearChain base k (V.others ++ [V.r]) 0) (sweepName base k 0)
      (chainOut (sweepName base k 0) (clearChain base k (V.others ++ [V.r]) 0)) e₀) s U.n
    (List.cons_ne_nil (U.y₁, U.y₂, U.ℓ, false) []) (clearChain base (k + 1) (U.r :: U.others) 0)
    (sweepName base (k + 1) 0) (chainOut (sweepName base (k + 1) 0) (clearChain base (k + 1) (U.r :: U.others) 0)) e₀
  -- the deletion of the face keeps the word program
  have e : (T.closeFace m s U V uIn w base k e₀).1 = (T.clearOpt (T.clearOpt m (!s) V.n [(V.y₁, V.y₂, V.ℓ, false)]
      (clearChain base k (V.others ++ [V.r]) 0) (sweepName base k 0)
      (chainOut (sweepName base k 0) (clearChain base k (V.others ++ [V.r]) 0)) e₀) s U.n [(U.y₁, U.y₂, U.ℓ, false)]
      (clearChain base (k + 1) (U.r :: U.others) 0) (sweepName base (k + 1) 0)
      (chainOut (sweepName base (k + 1) 0) (clearChain base (k + 1) (U.r :: U.others) 0)) e₀).1 := rfl
  rw [e]
  exact ⟨(clearStepEvents_eventShape _ _ _ _ _).mono (Nat.pow_le_pow_right (by norm_num) (by omega)),
    (clearStepEvents_eventShape _ _ _ _ _).mono (Nat.pow_le_pow_right (by norm_num) h₂)⟩

/-- **The events of the sweep** have lengths at most two to the word program after the sweep: a slide reads the words
of its drawing, and a pass reads at most two to the program before it and its crossings, which it appends. -/
theorem sweepEvents_eventShape (s : Bool) (base e₀ : ℕ) : ∀ (n k : ℕ) (fs : List FringeLeaf) (m : Macro)
    (U V : SlideSide) (uIn vIn : ℕ), EventShape (2 ^ (T.sweep s base e₀ n k fs m U V uIn vIn).1.length)
      (T.sweepEvents s base e₀ n k fs m U V uIn vIn) := by
  intro n
  induction n with
  | zero => intro k fs m U V uIn vIn; exact EventShape.nil _
  | succ n ih =>
      intro k fs m U V uIn vIn
      rcases fs with _ | ⟨f, rest⟩
      · exact EventShape.nil _
      by_cases hf : f.shore = s
      · rw [T.sweepEvents_after s base e₀ n k f rest m U V uIn vIn hf,
          T.sweep_after s base e₀ n k f rest m U V uIn vIn hf]
        have hP : m.1.length ≤ (T.sweep s base e₀ n (k + 1) rest (T.slideAfterJ m s f U uIn base k e₀)
            { U with y₁ := sweepName base k 0 } V uIn vIn).1.length :=
          (T.progExtends_sweep s base e₀ n (k + 1) rest (T.slideAfterJ m s f U uIn base k e₀)
            { U with y₁ := sweepName base k 0 } V uIn vIn).length_le
        have hp := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hP
        exact EventShape.append (EventShape.append ((slideEvents_eventShape _ _ _).mono hp)
          ((slideEvents_eventShape _ _ _).mono hp)) (ih _ _ _ _ _ _ _)
      · rw [T.sweepEvents_pass s base e₀ n k f rest m U V uIn vIn hf,
          T.sweep_pass s base e₀ n k f rest m U V uIn vIn hf]
        have hP := (T.progExtends_sweep s base e₀ n (k + 2)
          (shiftPath f.hostIn f.hostOut (rest.map (renameLeaf (sweepPassName base k rest))))
          (T.slideBeforeJ (T.passOpt m (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn
            f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀) s
            (passedLeaf rest f (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) vIn) V uIn vIn base k
            e₀) U { V with y₂ := sweepName base (k + 1) 0 } uIn
          (passedLeaf rest f (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) vIn).hostIn).length_le
        have hp := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hP
        exact EventShape.append (EventShape.append ((T.passOpt_eventShape m (!s) (sweepPassName base k rest) rest
          (linkEnd f.leg f.links) f.hostIn vIn f.hostOut (sweepName base k 3) (sweepName base k 4)
          (sweepName base k 5) e₀ _ _ _ _).mono hp) (EventShape.append ((slideEvents_eventShape _ _ _).mono hp)
          ((slideEvents_eventShape _ _ _).mono hp))) (ih _ _ _ _ _ _ _)

/-- **The events of the black bigon move** have kinds at most `4`, starts `0` and lengths at most two to the word
program after the move. -/
theorem tag1Events_eventShape (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d b : ℕ) (m : Macro) :
    EventShape (2 ^ (T.tag1Write M hostIn legs root stem fringe d b m).1.length)
      (T.tag1Events M hostIn legs root stem fringe d b m) := by
  unfold ReplayTable.tag1Events
  extract_lets e bx ay sd se osx osy e₀ m₁ m₂ m₃ σ m₄ La m₄' m₅ restx LBx m₆ m₆' m₇ resty LBy m₈ U V fs vIn n m₉ E
    kc m₉'
  -- the word programs of the steps are prefixes of the program after the move
  have p₁₀ : (T.closeFace m₉ se E.1 E.2.1 (hostIn e) E.2.2 b kc e₀).1.length ≤
      (T.tag1Write M hostIn legs root stem fringe d b m).1.length := by
    unfold ReplayTable.tag1Write
    exact (progExtends_mergeRegion (progExtends_mergeRegion (ProgExtends.refl _) _ _ _) _ _ _).length_le
  have p₉ : m₉.1.length ≤ (T.closeFace m₉ se E.1 E.2.1 (hostIn e) E.2.2 b kc e₀).1.length :=
    (T.progExtends_closeFace m₉ se E.1 E.2.1 (hostIn e) E.2.2 b kc e₀).length_le
  have p₈ : m₈.1.length ≤ m₉.1.length := (T.progExtends_sweep se b e₀ n 8 fs m₈ U V (hostIn e) vIn).length_le
  have p₇ : m₇.1.length ≤ m₈.1.length := (T.progExtends_sideBY m₇ se (linkEnd (root e) (stem e))
    (sweepName b 5 (2 * osy.length + 1)) resty LBy b 6 e₀).length_le
  have p₆ : m₆.1.length ≤ m₇.1.length :=
    (T.progExtends_sideA m₆ se (root e) (root ay :: osy) (stem e) b 4 e₀).length_le
  have p₅ : m₅.1.length ≤ m₆.1.length :=
    (T.progExtends_sideBX m₅ sd (linkEnd (root d) La) (sweepName b 2 1) restx LBx b 3 e₀).length_le
  have p₄ : m₄.1.length ≤ m₅.1.length := (T.progExtends_sideA m₄ sd (root d) (osx ++ [root bx]) La b 1 e₀).length_le
  have pow : ∀ {a a' : ℕ}, a ≤ a' → 2 ^ a ≤ 2 ^ a' := fun h => Nat.pow_le_pow_right (by norm_num) h
  refine EventShape.append (EventShape.append (EventShape.append (EventShape.append (EventShape.append
    (EventShape.append (EventShape.append ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · exact (T.passOpt_eventShape m₃ sd σ (fringe d) (linkEnd (root d) (stem d)) (hostIn d) (hostIn e)
      (hostName (M.name d)) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2) e₀ _ _ _ _).mono
      (pow (p₄.trans (p₅.trans (p₆.trans (p₇.trans (p₈.trans (p₉.trans p₁₀)))))))
  · exact (T.sideA_eventShape m₄ sd (root d) (osx ++ [root bx]) La b 1 e₀).mono
      (pow (p₅.trans (p₆.trans (p₇.trans (p₈.trans (p₉.trans p₁₀))))))
  · exact (T.sideBX_eventShape m₅ sd (linkEnd (root d) La) (sweepName b 2 1) restx LBx b 3 e₀).mono
      (pow (p₆.trans (p₇.trans (p₈.trans (p₉.trans p₁₀)))))
  · exact (T.sideA_eventShape m₆ se (root e) (root ay :: osy) (stem e) b 4 e₀).mono
      (pow (p₇.trans (p₈.trans (p₉.trans p₁₀))))
  · exact (T.sideBY_eventShape m₇ se (linkEnd (root e) (stem e)) (sweepName b 5 (2 * osy.length + 1)) resty LBy b 6
      e₀).mono (pow (p₈.trans (p₉.trans p₁₀)))
  · exact (T.sweepEvents_eventShape se b e₀ n 8 fs m₈ U V (hostIn e) vIn).mono (pow (p₉.trans p₁₀))
  · exact (T.closeFace_eventShape m₉ se E.1 E.2.1 (hostIn e) E.2.2 b kc e₀).1.mono (pow p₁₀)
  · exact (T.closeFace_eventShape m₉ se E.1 E.2.1 (hostIn e) E.2.2 b kc e₀).2.mono (pow p₁₀)

end ReplayTable

namespace MacroState.NumbersBelow

variable {B : ℕ} {s : MacroState} {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The black bigon move keeps the numbers of the state below `B`** (Lemma 14.23) when `B` is above the labels and the
decoders of the table, the slots of the move, two to the word program after the move and the ports after the move. -/
theorem tag1State (h : s.NumbersBelow B) (h5 : 5 ≤ B)
    (hlab : T.L.copy ≤ B ∧ ∀ t, T.strip t ≤ B ∧ T.L.corner t ≤ B) (hdec : ∀ t, ∀ l ∈ T.decoders t, l ≤ B)
    {M : LiveMap} {hostIn : ℕ → ℕ} {legs : ℕ → List ℕ} {physical old : List MacroVertex} {root : ℕ → ℕ}
    {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf}
    (W : WrittenData T M s.1 hostIn legs physical old root stem fringe) {d : ℕ} (bb : M.BlackBigonAt d) {Kk J : ℕ}
    (hs : ∀ k ≤ Kk, ∀ j ≤ J, sweepName s.freshBase k j ≤ B)
    (hK : 10 + 2 * (tag1Interval M hostIn fringe d s.freshBase).length ≤ Kk)
    (hJ : 4 * ((tag1Interval M hostIn fringe d s.freshBase).map fun f => f.links.length + 2).sum +
      4 * tag1PrepCount M legs root stem fringe d ≤ J)
    (hP : 2 ^ (T.tag1Write M hostIn legs root stem fringe d s.freshBase s.1).1.length ≤ B)
    (hports : ((T.tag1Write M hostIn legs root stem fringe d s.freshBase s.1).2.2.map fun v => v.2.length).sum ≤ B) :
    (T.tag1State M hostIn legs root stem fringe d s).NumbersBelow B := by
  have hm : ∀ e ∈ s.1.2.1.map Prod.fst, e ≤ B := fun e he => by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
    exact (h.2.1 r hr).1
  have hb : ∀ x ∈ s.1.2.1.map Prod.fst, x < s.freshBase := fun _ hx => s.drawingName_lt_freshBase hx
  have hW : (T.tag1Write M hostIn legs root stem fringe d s.freshBase s.1).1.length ≤ B :=
    Nat.lt_two_pow_self.le.trans hP
  have nW := h.tag1Write T h5 hlab hdec W bb hb hs hK hJ hW
  have NB : NamesBelow M B ⟨s.1, hostIn, legs, root, stem, fringe, [], fun _ => 0⟩ :=
    W.namesBelow hm _ hm rfl rfl rfl rfl rfl
  obtain ⟨-, inB, -⟩ := blackBigon_darts T s.1 hostIn legs physical old root stem fringe W d bb
  have hd := inB d (by simp)
  have he := inB (M.face d) (by simp)
  have hn := T.names_tag1Events_le M hostIn legs root stem fringe d s.freshBase s.1 (NB.hostIn d hd)
    (NB.names d hd).2 (fun f hf => NB.fringe d hd f hf) (fun f hf => NB.fringe _ he f hf)
    (fun o ho => ⟨NB.root o (inB o ho), fun l hl => NB.stem o (inB o ho) l hl⟩) hs hK hJ
  have hE := (T.tag1Events_eventShape M hostIn legs root stem fringe d s.freshBase s.1).numbers_below (by omega) hP hn
  obtain ⟨w₁, w₂, w₃, -, -, -, -⟩ := nW
  obtain ⟨-, -, -, e₄, e₅, e₆, -⟩ := h
  unfold ReplayTable.tag1State MacroState.afterMove
  refine ⟨w₁, w₂, w₃, fun ev hev => ?_, e₅, e₆, fun ne hne => ?_⟩
  · rcases List.mem_append.mp hev with h' | h'
    · exact e₄ ev h'
    · exact hE ev h'
  · dsimp only [MacroState.nesting] at hne
    unfold Macro.nestingOf at hne
    obtain ⟨c, -, rfl⟩ := List.mem_map.mp hne
    have hc : (T.tag1Write M hostIn legs root stem fringe d s.freshBase s.1).toMap.dartCount ≤ B := by
      rw [← Macro.length_portList]
      simp only [Macro.portList, List.length_flatMap]
      exact hports
    exact ⟨(Nat.lt_of_lt_of_le c.isLt hc).le, fun p hp => by simp at hp⟩

end MacroState.NumbersBelow

end SymPlGH.Record.Direct
