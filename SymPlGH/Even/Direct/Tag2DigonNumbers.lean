module

public import SymPlGH.Even.Direct.Tag2Numbers
public import SymPlGH.Even.Direct.Leaf.LeafDigonState

/-!
# The numbers of the state after the move of tag 2 at a hub of degree two

See Lemmas 14.9, 14.11 and 14.23 (the count). The steps of the black
leaf petal whose hub has degree two append word nodes only by the empty word and the concatenated words of the
crossings of the passes and the clearings, and their new ribbons read words of names of the drawing, so the drawing
after the move is grown from the program of the state with the empty word (`ReplayTable.grown_tag2WriteDigon`); its
events have lengths at most two to its word program (`ReplayTable.tag2EventsDigon_eventShape`). With the hub of degree
at least three (`MacroState.NumbersBelow.tag2StateHub`), the move of tag 2 keeps the numbers of the state below a bound
that is at least `5`, above the coupon labels after the move, the labels of the record, two to the word program, the
names and the ports after the move (`MacroState.NumbersBelow.tag2State`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

namespace Grown

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) {Λ : ℕ} {ws₀ : WordProgram} {m : Macro}

/-- Deleting a lone corner keeps a state grown. -/
theorem deleteLoneCorner (h : Grown Λ ws₀ m) (s : Bool) (ℓA h' : ℕ) : Grown Λ ws₀ (T.deleteLoneCorner m s ℓA h') :=
  h.replaceRegion _ _ _ fun _ hp => absurd hp List.not_mem_nil

/-- Closing a loop side keeps a state grown. -/
theorem closeLoopSide (h : Grown Λ ws₀ m) (t : Bool) (B : GraftSide) (a base K₀ e₀ : ℕ) :
    Grown Λ ws₀ (T.closeLoopSide m t B a base K₀ e₀) :=
  (h.clearOpt T _ _ _ _ _ _ _).deleteLoop T _ _ _ _

/-- Closing a digon keeps a state grown. -/
theorem closeDigon (h : Grown Λ ws₀ m) (s : Bool) (U V : GraftSide) (uIn w base k e₀ : ℕ) :
    Grown Λ ws₀ (T.closeDigon m s U V uIn w base k e₀) := by
  unfold ReplayTable.closeDigon ReplayTable.closeDigonNone ReplayTable.closeDigonU ReplayTable.closeDigonV
    ReplayTable.closeDigonBoth
  split_ifs
  · exact ((h.mergeRegion _ _ _).dropChain T _ _ _).deleteLoneCorner T _ _ _
  · exact (h.mergeRegion _ _ _).closeLoopSide T _ _ _ _ _ _
  · exact (h.mergeRegion _ _ _).closeLoopSide T _ _ _ _ _ _
  · exact ((h.clearOpt T _ _ _ _ _ _ _).clearOpt T _ _ _ _ _ _ _).deleteFace T _ _ _ _ _ _ _

end Grown

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) {Λ : ℕ} {ws₀ : WordProgram}

/-- **The preparation of the digon writes a grown drawing** (Lemmas 14.9 and 14.23) from the drawing with the empty word
appended. -/
theorem grown_tag2PrepareT (M : LiveMap) (hostIn : ℕ → ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (d b : ℕ) {m : Macro} (h : Grown Λ ws₀ (m.extendWords [.empty]))
    (he₀ : m.1.length < ws₀.length) : Grown Λ ws₀ (T.tag2PrepareT M hostIn root stem fringe d b m) := by
  unfold tag2PrepareT
  exact ((h.passOpt T _ _ _ _ _ _ _ _ _ _ _).leafPrepare T _ _ _ _ _ _ he₀).leafPrepare T _ _ _ _ _ _ he₀

/-- **The writer of the black leaf petal whose hub has degree two writes a grown drawing**
(Lemmas 14.9, 14.11 and 14.23). -/
theorem grown_tag2WriteDigon (M : LiveMap) (hostIn : ℕ → ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (d b : ℕ) {m : Macro} (h : Grown Λ ws₀ (m.extendWords [.empty]))
    (he₀ : m.1.length < ws₀.length) : Grown Λ ws₀ (T.tag2WriteDigon M hostIn root stem fringe d b m) := by
  unfold tag2WriteDigon
  dsimp only
  exact (Grown.sweepT T _ _ _ _ _ _ _ _ _ _ _ (T.grown_tag2PrepareT M hostIn root stem fringe d b h he₀)).closeDigon T
    _ _ _ _ _ _ _ _

/-- A step grown from any program does not shorten the program: the word program of a grown drawing extends it. -/
theorem length_le_of_grown {m m' : Macro} (h : Grown Λ ws₀ m) (step : Grown Λ m.1 m → Grown Λ m.1 m') :
    m.1.length ≤ m'.1.length :=
  (step (Grown.start h.pos h.addrs)).length_le

/-- **The events of the sweep of the digon** have lengths at most two to the word program after the sweep, for a
sweep from a grown drawing. -/
theorem sweepEventsT_eventShape (s : Bool) (base e₀ : ℕ) : ∀ (n k : ℕ) (fs : List FringeLeaf) (m : Macro)
    (U V : GraftSide) (uIn vIn : ℕ), Grown Λ ws₀ m →
      EventShape (2 ^ (T.sweepT s base e₀ n k fs m U V uIn vIn).1.length)
        (T.sweepEventsT s base e₀ n k fs m U V uIn vIn) := by
  intro n
  induction n with
  | zero => intro k fs m U V uIn vIn _; exact EventShape.nil _
  | succ n ih =>
      intro k fs m U V uIn vIn h
      rcases fs with _ | ⟨f, rest⟩
      · exact EventShape.nil _
      by_cases hf : f.shore = s
      · simp only [ReplayTable.sweepT, ReplayTable.sweepEventsT, hf, ↓reduceIte]
        have g₁ := h.graftAfter T s f U.ℓ U.n U.y₁ U.y₂ (sweepName base k 0) uIn f.hostIn f.hostOut
          (sweepName base k 1) U.others
        have l₁ := length_le_of_grown h fun g => g.graftAfter T s f U.ℓ U.n U.y₁ U.y₂ (sweepName base k 0) uIn f.hostIn
          f.hostOut (sweepName base k 1) U.others
        have l₂ := length_le_of_grown g₁ fun g => Grown.sweepT T s base e₀ n (k + 1) rest _
          { U with y₁ := sweepName base k 0, others := sweepName base k 1 :: U.others } V uIn vIn g
        exact ((slideEvents_eventShape _ _ _).pow_mono (l₁.trans l₂)).append (ih _ _ _ _ _ _ _ g₁)
      · simp only [ReplayTable.sweepT, ReplayTable.sweepEventsT, hf, ↓reduceIte]
        obtain ⟨m₁, hm₁⟩ : ∃ m₁, m₁ = T.passOpt m (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links)
            f.hostIn vIn f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀ := ⟨_, rfl⟩
        have hp₁ := T.passOpt_eventShape m (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn
          f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀
          (fun j => sweepName base (k + 1) (3 + j)) (sweepPassName base k rest) (sweepName base k 4)
          (sweepName base k 5)
        have g₁ : Grown Λ ws₀ m₁ := by
          rw [hm₁]
          exact h.passOpt T _ _ _ _ _ _ _ _ _ _ _
        rw [← hm₁] at hp₁ ⊢
        have g₂ := g₁.graftBefore T (!s)
          (passedLeaf rest f (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) vIn) V.ℓ V.n V.y₁ V.y₂
          (sweepName base (k + 1) 0)
          (passedLeaf rest f (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) vIn).hostIn vIn uIn
          (sweepName base (k + 1) 1) V.others
        have l₁ := length_le_of_grown g₁ fun g => g.graftBefore T (!s)
          (passedLeaf rest f (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) vIn) V.ℓ V.n V.y₁ V.y₂
          (sweepName base (k + 1) 0)
          (passedLeaf rest f (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) vIn).hostIn vIn uIn
          (sweepName base (k + 1) 1) V.others
        have l₂ := length_le_of_grown g₂ fun g => Grown.sweepT T s base e₀ n (k + 2)
          (shiftPath f.hostIn f.hostOut (rest.map (renameLeaf (sweepPassName base k rest)))) _ U
          { V with y₂ := sweepName base (k + 1) 0, others := V.others ++ [sweepName base (k + 1) 1] } uIn
          (passedLeaf rest f (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) vIn).hostIn g
        exact EventShape.append (EventShape.append (hp₁.pow_mono (l₁.trans l₂))
          ((slideEvents_eventShape _ _ _).pow_mono (l₁.trans l₂))) (ih _ _ _ _ _ _ _ g₂)

/-- **The events of the closing of the digon** have lengths at most two to the word program after it. -/
theorem closeDigonEvents_eventShape (m : Macro) (s : Bool) (U V : GraftSide) (uIn w base k e₀ : ℕ) :
    EventShape (2 ^ (T.closeDigon m s U V uIn w base k e₀).1.length) (T.closeDigonEvents m s U V uIn w base k e₀) := by
  unfold closeDigon closeDigonEvents closeDigonNone closeDigonU closeDigonV closeDigonBoth closeLoopSide
  split_ifs with hU hV hV'
  · exact EventShape.nil _
  · have h₂ := T.le_length_clearOpt (m.mergeRegion (T.stemRegion s U.n uIn w [(U.y₁, U.y₂, U.ℓ, false)])
        (linkLegs U.n [(U.y₁, U.y₂, U.ℓ, false)]) (stemPairs uIn w [(U.y₁, U.y₂, U.ℓ, false)])) (!s) V.n
      (List.cons_ne_nil (V.y₁, V.y₂, V.ℓ, false) []) (clearChain base k V.others 0) (sweepName base k 0)
      (chainOut (sweepName base k 0) (clearChain base k V.others 0)) e₀
    exact (clearStepEvents_eventShape _ _ _ _ _).mono (Nat.pow_le_pow_right (by norm_num) h₂)
  · have h₂ := T.le_length_clearOpt (m.mergeRegion (T.stemRegion (!s) V.n w uIn [(V.y₁, V.y₂, V.ℓ, false)])
        (linkLegs V.n [(V.y₁, V.y₂, V.ℓ, false)]) (stemPairs w uIn [(V.y₁, V.y₂, V.ℓ, false)])) s U.n
      (List.cons_ne_nil (U.y₁, U.y₂, U.ℓ, false) []) (clearChain base k U.others 0) (sweepName base k 0)
      (chainOut (sweepName base k 0) (clearChain base k U.others 0)) e₀
    exact (clearStepEvents_eventShape _ _ _ _ _).mono (Nat.pow_le_pow_right (by norm_num) h₂)
  · have h₁ := T.le_length_clearOpt m (!s) V.n (List.cons_ne_nil (V.y₁, V.y₂, V.ℓ, false) [])
      (clearChain base k V.others 0) (sweepName base k 0)
      (chainOut (sweepName base k 0) (clearChain base k V.others 0)) e₀
    have h₂ := T.le_length_clearOpt (T.clearOpt m (!s) V.n [(V.y₁, V.y₂, V.ℓ, false)] (clearChain base k V.others 0)
        (sweepName base k 0) (chainOut (sweepName base k 0) (clearChain base k V.others 0)) e₀) s U.n
      (List.cons_ne_nil (U.y₁, U.y₂, U.ℓ, false) []) (clearChain base (k + 1) U.others 0)
      (sweepName base (k + 1) 0) (chainOut (sweepName base (k + 1) 0) (clearChain base (k + 1) U.others 0)) e₀
    have e : (T.deleteFace (T.clearOpt (T.clearOpt m (!s) V.n [(V.y₁, V.y₂, V.ℓ, false)]
        (clearChain base k V.others 0) (sweepName base k 0)
        (chainOut (sweepName base k 0) (clearChain base k V.others 0)) e₀) s U.n [(U.y₁, U.y₂, U.ℓ, false)]
        (clearChain base (k + 1) U.others 0) (sweepName base (k + 1) 0)
        (chainOut (sweepName base (k + 1) 0) (clearChain base (k + 1) U.others 0)) e₀) (!s) V.ℓ U.ℓ uIn w
        ((clearChain base k V.others 0).map (·.2.1)) ((clearChain base (k + 1) U.others 0).map (·.2.1))).1 =
        (T.clearOpt (T.clearOpt m (!s) V.n [(V.y₁, V.y₂, V.ℓ, false)] (clearChain base k V.others 0)
        (sweepName base k 0) (chainOut (sweepName base k 0) (clearChain base k V.others 0)) e₀) s U.n
        [(U.y₁, U.y₂, U.ℓ, false)] (clearChain base (k + 1) U.others 0) (sweepName base (k + 1) 0)
        (chainOut (sweepName base (k + 1) 0) (clearChain base (k + 1) U.others 0)) e₀).1 := rfl
    rw [e]
    exact ((clearStepEvents_eventShape _ _ _ _ _).mono (Nat.pow_le_pow_right (by norm_num) (by omega))).append
      ((clearStepEvents_eventShape _ _ _ _ _).mono (Nat.pow_le_pow_right (by norm_num) h₂))

/-- **The events of the black leaf petal whose hub has degree two** have lengths at most two to the word program after
the move (for Lemma 14.13), for a move from a grown drawing with the empty word appended. -/
theorem tag2EventsDigon_eventShape (M : LiveMap) (hostIn : ℕ → ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (d b : ℕ) {m : Macro} (h : Grown Λ ws₀ (m.extendWords [.empty]))
    (he₀ : m.1.length < ws₀.length) :
    EventShape (2 ^ (T.tag2WriteDigon M hostIn root stem fringe d b m).1.length)
      (T.tag2EventsDigon M hostIn root stem fringe d b m) := by
  have g₈ := T.grown_tag2PrepareT M hostIn root stem fringe d b h he₀
  unfold tag2EventsDigon
  extract_lets e se e₀ U V fs vIn n m₈ E
  have e₁ : (T.tag2WriteDigon M hostIn root stem fringe d b m).1 = (T.closeDigon (T.sweepT se b e₀ n 8 fs m₈ U V
      (hostIn e) vIn) se E.1 E.2.1 (hostIn e) E.2.2 b (8 + 2 * n) e₀).1 := by
    unfold tag2WriteDigon
    rfl
  rw [e₁]
  have g₉ := Grown.sweepT T se b e₀ n 8 fs m₈ U V (hostIn e) vIn g₈
  have l₉ := length_le_of_grown g₉ fun g => g.closeDigon T se E.1 E.2.1 (hostIn e) E.2.2 b (8 + 2 * n) e₀
  have l₈ := length_le_of_grown g₈ fun g => Grown.sweepT T se b e₀ n 8 fs m₈ U V (hostIn e) vIn g
  have l₄ : (T.passOpt (m.extendWords [.empty]) (M.shore d) (passName b 0 5 ((fringe d).flatMap leafOld)) (fringe d)
      (linkEnd (root d) (stem d)) (hostIn d) (hostIn e) (hostName (M.name d)) (sweepName b 0 0) (sweepName b 0 1)
      (sweepName b 0 2) e₀).1.length ≤ m₈.1.length := by
    have g₄ := h.passOpt T (M.shore d) (passName b 0 5 ((fringe d).flatMap leafOld)) (fringe d)
      (linkEnd (root d) (stem d)) (hostIn d) (hostIn e) (hostName (M.name d)) (sweepName b 0 0) (sweepName b 0 1)
      (sweepName b 0 2) e₀
    exact length_le_of_grown g₄ fun g => (g.leafPrepare T _ _ _ _ _ _ (he₀.trans_le g₄.length_le)).leafPrepare T _ _ _
      _ _ _ (he₀.trans_le g₄.length_le)
  refine EventShape.append (EventShape.append ?_ ?_) ?_
  · exact (T.passOpt_eventShape (m.extendWords [.empty]) (M.shore d) (passName b 0 5 ((fringe d).flatMap leafOld))
      (fringe d) (linkEnd (root d) (stem d)) (hostIn d) (hostIn e) (hostName (M.name d)) (sweepName b 0 0)
      (sweepName b 0 1) (sweepName b 0 2) e₀ _ _ _ _).pow_mono (l₄.trans (l₈.trans l₉))
  · exact (T.sweepEventsT_eventShape se b e₀ n 8 fs m₈ U V (hostIn e) vIn g₈).pow_mono l₉
  · exact T.closeDigonEvents_eventShape _ se E.1 E.2.1 (hostIn e) E.2.2 b (8 + 2 * n) e₀

end ReplayTable

namespace MacroState.NumbersBelow

variable {B : ℕ} {s : MacroState} {K : Type} [Field K] [StarRing K] {T : ReplayTable K}

/-- **The move of tag 2 whose hub has degree two keeps the numbers of the state below `B`**
(Lemmas 14.9, 14.11 and 14.23), under the conditions of `afterMove_of_grown` on the state after it. -/
theorem tag2StateDigon (h : s.NumbersBelow B) (h5 : 5 ≤ B) {M M' : LiveMap} {hostIn : ℕ → ℕ} {root : ℕ → ℕ}
    {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf} {d : ℕ} (wf : s.1.WellFormed) {entrance : MacroState}
    {hostIn' : ℕ → ℕ} {legs' : ℕ → List ℕ} {detached' : List (List ℕ)} {physical' old' : List MacroVertex}
    (shape : Shape T entrance M' (T.tag2StateDigon M hostIn root stem fringe d s) hostIn' legs' detached' physical'
      old')
    (hinl : ∀ v ∈ (T.tag2StateDigon M hostIn root stem fringe d s).1.2.2, ∀ l, v.1 = .inl l → l ≤ B)
    (hrec : ∀ l ∈ T.recordLabels, l ≤ B)
    (hP : 2 ^ (T.tag2StateDigon M hostIn root stem fringe d s).1.1.length ≤ B)
    (hnames : (T.tag2StateDigon M hostIn root stem fringe d s).nameBound ≤ B)
    (hports : ((T.tag2StateDigon M hostIn root stem fringe d s).1.2.2.map fun v => v.2.length).sum ≤ B) :
    (T.tag2StateDigon M hostIn root stem fringe d s).NumbersBelow B := by
  have h₀ := grown_extendWords_empty (B := B) wf
  exact h.afterMove_of_grown h5 (T.grown_tag2WriteDigon M hostIn root stem fringe d s.freshBase h₀ (by simp))
    (T.tag2EventsDigon_eventShape M hostIn root stem fringe d s.freshBase h₀ (by simp)) shape hinl hrec hP hnames
    hports

/-- **The move of tag 2 keeps the numbers of the state below `B`** (Lemmas 14.9, 14.11 and 14.23) when the state after
it is a shape, `B` is at least `5`, above its coupon labels, the labels of the record, two to its word program, its
names and its ports: the move of the digon or of a hub of degree at least three. -/
theorem tag2State (h : s.NumbersBelow B) (h5 : 5 ≤ B) {M M' : LiveMap} {hostIn : ℕ → ℕ} {legs : ℕ → List ℕ}
    {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf} {d : ℕ} (wf : s.1.WellFormed)
    {entrance : MacroState} {hostIn' : ℕ → ℕ} {legs' : ℕ → List ℕ} {detached' : List (List ℕ)}
    {physical' old' : List MacroVertex}
    (shape : Shape T entrance M' (T.tag2State M hostIn legs root stem fringe d s) hostIn' legs' detached' physical'
      old')
    (hinl : ∀ v ∈ (T.tag2State M hostIn legs root stem fringe d s).1.2.2, ∀ l, v.1 = .inl l → l ≤ B)
    (hrec : ∀ l ∈ T.recordLabels, l ≤ B)
    (hP : 2 ^ (T.tag2State M hostIn legs root stem fringe d s).1.1.length ≤ B)
    (hnames : (T.tag2State M hostIn legs root stem fringe d s).nameBound ≤ B)
    (hports : ((T.tag2State M hostIn legs root stem fringe d s).1.2.2.map fun v => v.2.length).sum ≤ B) :
    (T.tag2State M hostIn legs root stem fringe d s).NumbersBelow B := by
  unfold ReplayTable.tag2State at shape hinl hP hnames hports ⊢
  split_ifs at shape hinl hP hnames hports ⊢
  · exact h.tag2StateDigon h5 wf shape hinl hrec hP hnames hports
  · exact h.tag2StateHub h5 wf shape hinl hrec hP hnames hports

end MacroState.NumbersBelow

end SymPlGH.Record.Direct
