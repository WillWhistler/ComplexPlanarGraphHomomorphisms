module

public import SymPlGH.Even.Direct.MoveNumbers
public import SymPlGH.Even.Direct.Leaf.LeafPetalHub
public import SymPlGH.Even.Direct.Leaf.LeafPetalOldNodes

/-!
# The numbers of the state after the move of tag 2

See Lemmas 14.9 and 14.23 (the count). The steps of the black leaf
petal with a hub of degree at least three append word nodes only by the empty word and the concatenated words of the
crossings of the passes and the clearings; their new ribbons read words of names of the drawing. So the drawing after
the move is grown from the program of the state with the empty word (`ReplayTable.grown_tag2WriteHub`). A slide reads
the words of its drawing, a pass at most two to the program before it and its crossings, which it appends, and a
clearing at most two to the program after it, so the events of the move have lengths at most two to the word program
after it (`ReplayTable.tag2EventsHub_eventShape`). A move written with `MacroState.afterMove` whose drawing is grown and
whose events have that shape keeps the numbers of the state below a bound above the coupon labels after the move, the
labels of the record, two to the word program, the names and the ports after the move
(`MacroState.NumbersBelow.afterMove_of_grown`, `MacroState.NumbersBelow.tag2StateHub`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

namespace Grown

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) {Λ : ℕ} {ws₀ : WordProgram} {m : Macro}

/-- Merging a region keeps a state grown. -/
theorem mergeRegion (h : Grown Λ ws₀ m) (R : List MacroVertex) (I : List ℕ) (pairs : List (ℕ × ℕ)) :
    Grown Λ ws₀ (m.mergeRegion R I pairs) :=
  ⟨h.words, h.pos, fun r hr => h.addrs r (List.mem_filter.mp hr).1⟩

/-- Inserting a host copy keeps a state grown. -/
theorem insertHostCopy (h : Grown Λ ws₀ m) (label r bin bout u : ℕ) :
    Grown Λ ws₀ (T.insertHostCopy m label r bin bout u) :=
  h.replaceRegion _ _ _ fun p hp => by
    rw [List.mem_singleton] at hp
    subst hp
    exact h.address_lt bin

/-- Dropping a chain keeps a state grown. -/
theorem dropChain (h : Grown Λ ws₀ m) (s : Bool) (r₀ : ℕ) (links : List StripLink) :
    Grown Λ ws₀ (T.dropChain m s r₀ links) := by
  have hm := h.mergeRegion (copyNode T.L [r₀] :: linkNodes (T.strip s) r₀ links) (linkLegs r₀ links).dropLast
    (chainPairs links)
  exact ⟨hm.words, hm.pos, hm.addrs⟩

/-- The leaf preparation keeps a state grown. -/
theorem leafPrepare (h : Grown Λ ws₀ m) (s : Bool) (r : ℕ) (La : List StripLink) (base K₀ e₀ : ℕ)
    (he₀ : e₀ < ws₀.length) : Grown Λ ws₀ (T.leafPrepare m s r La base K₀ e₀) :=
  (h.dropChain T s r La).insertStrip T (he₀.trans_le (h.dropChain T s r La).length_le)

/-- Side step `A` keeps a state grown. -/
theorem sideA (h : Grown Λ ws₀ m) (t : Bool) (ra : ℕ) (others : List ℕ) (La : List StripLink) (base K₀ e₀ : ℕ)
    (he₀ : e₀ < ws₀.length) : Grown Λ ws₀ (T.sideA m t ra others La base K₀ e₀) :=
  (h.insertStrip T (he₀.trans_le h.length_le)).clearOpt T _ _ _ _ _ _ _

/-- Side step `BY` keeps a state grown. -/
theorem sideBY (h : Grown Λ ws₀ m) (t : Bool) (ℓ f : ℕ) (rest : List ℕ) (L : List StripLink) (base K₀ e₀ : ℕ) :
    Grown Λ ws₀ (T.sideBY m t ℓ f rest L base K₀ e₀) :=
  ((h.permCopy T _ _).clearOpt T _ _ _ _ _ _ _).permCopy T _ _

/-- Sliding after a plane keeps a state grown. -/
theorem slideAfterPlane (h : Grown Λ ws₀ m) (s : Bool) (f : FringeLeaf)
    (ℓA nA rB y₁ y₂ ym hin hmid hout bin bout b₀ g : ℕ) (others : List ℕ) :
    Grown Λ ws₀ (T.slideAfterPlane m s f ℓA nA rB y₁ y₂ ym hin hmid hout bin bout b₀ g others) := by
  unfold ReplayTable.slideAfterPlane
  refine (h.replaceRegion _ _ _ fun p hp => ?_).rename _
  simp only [slideFresh, List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at hp
  rcases hp with ((rfl | rfl | rfl | rfl | rfl) | ⟨e, -, rfl⟩) | rfl <;> exact h.address_lt _

omit [Field K] [StarRing K] in
/-- Writing a junction keeps a state grown. -/
theorem junctionAfter (h : Grown Λ ws₀ m) (label legIn yIn y legOut yo e₀ : ℕ) :
    Grown Λ ws₀ (m.junctionAfter label legIn yIn y legOut yo e₀) :=
  h.replaceRegion _ _ _ fun p hp => by
    rw [List.mem_singleton] at hp
    subst hp
    exact h.address_lt y

/-- Sliding after a junction keeps a state grown. -/
theorem slideAfterJ (h : Grown Λ ws₀ m) (s : Bool) (f : FringeLeaf) (U : SlideSide) (uIn base k e₀ : ℕ) :
    Grown Λ ws₀ (T.slideAfterJ m s f U uIn base k e₀) :=
  (h.slideAfterPlane T _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).junctionAfter _ _ _ _ _ _ _

/-- Grafting before a plane keeps a state grown. -/
theorem graftBefore (h : Grown Λ ws₀ m) (s : Bool) (f : FringeLeaf) (ℓA nA y₁ y₂ ym hin hmid hout g : ℕ)
    (others : List ℕ) : Grown Λ ws₀ (T.graftBefore m s f ℓA nA y₁ y₂ ym hin hmid hout g others) := by
  unfold ReplayTable.graftBefore
  refine h.replaceRegion _ _ _ fun p hp => ?_
  simp only [graftFresh, List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at hp
  rcases hp with ((rfl | rfl | rfl) | ⟨e, -, rfl⟩) | rfl <;> exact h.address_lt _

/-- Grafting after a plane keeps a state grown. -/
theorem graftAfter (h : Grown Λ ws₀ m) (s : Bool) (f : FringeLeaf) (ℓA nA y₁ y₂ ym hin hmid hout g : ℕ)
    (others : List ℕ) : Grown Λ ws₀ (T.graftAfter m s f ℓA nA y₁ y₂ ym hin hmid hout g others) := by
  unfold ReplayTable.graftAfter
  refine h.replaceRegion _ _ _ fun p hp => ?_
  simp only [graftFresh, List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at hp
  rcases hp with ((rfl | rfl | rfl) | ⟨e, -, rfl⟩) | rfl <;> exact h.address_lt _

/-- Deleting a face keeps a state grown. -/
theorem deleteFace (h : Grown Λ ws₀ m) (s : Bool) (ℓA ℓQ h₁ h₂ : ℕ) (ox oy : List ℕ) :
    Grown Λ ws₀ (T.deleteFace m s ℓA ℓQ h₁ h₂ ox oy) :=
  h.replaceRegion _ _ _ fun _ hp => absurd hp List.not_mem_nil

/-- Deleting a loop keeps a state grown. -/
theorem deleteLoop (h : Grown Λ ws₀ m) (s : Bool) (ℓA h' : ℕ) (ox : List ℕ) :
    Grown Λ ws₀ (T.deleteLoop m s ℓA h' ox) :=
  h.replaceRegion _ _ _ fun _ hp => absurd hp List.not_mem_nil

/-- The double closing keeps a state grown. -/
theorem close2 (h : Grown Λ ws₀ m) (s : Bool) (U : SlideSide) (V : GraftSide) (uIn w base k e₀ : ℕ) :
    Grown Λ ws₀ (T.close2 m s U V uIn w base k e₀) :=
  ((h.clearOpt T _ _ _ _ _ _ _).clearOpt T _ _ _ _ _ _ _).deleteFace T _ _ _ _ _ _ _

/-- The bare closing keeps a state grown. -/
theorem closeBare (h : Grown Λ ws₀ m) (s : Bool) (U : SlideSide) (V : GraftSide) (uIn w base k e₀ : ℕ) :
    Grown Λ ws₀ (T.closeBare m s U V uIn w base k e₀) :=
  ((h.mergeRegion _ _ _).clearOpt T _ _ _ _ _ _ _).deleteLoop T _ _ _ _

/-- The sweep of the black leaf petal keeps a state grown. -/
theorem sweep2 (s : Bool) (base e₀ : ℕ) : ∀ (n k : ℕ) (fs : List FringeLeaf) (m : Macro) (U : SlideSide)
    (V : GraftSide) (uIn vIn : ℕ), Grown Λ ws₀ m → Grown Λ ws₀ (T.sweep2 s base e₀ n k fs m U V uIn vIn) := by
  intro n
  induction n with
  | zero => intro k fs m U V uIn vIn h; exact h
  | succ n ih =>
      intro k fs m U V uIn vIn h
      rcases fs with _ | ⟨f, rest⟩
      · exact h
      · simp only [ReplayTable.sweep2]
        split_ifs
        · exact ih _ _ _ _ _ _ _ (h.slideAfterJ T _ _ _ _ _ _ _)
        · exact ih _ _ _ _ _ _ _ ((h.passOpt T _ _ _ _ _ _ _ _ _ _ _).graftBefore T _ _ _ _ _ _ _ _ _ _ _ _)

/-- The sweep of the digon keeps a state grown. -/
theorem sweepT (s : Bool) (base e₀ : ℕ) : ∀ (n k : ℕ) (fs : List FringeLeaf) (m : Macro) (U V : GraftSide)
    (uIn vIn : ℕ), Grown Λ ws₀ m → Grown Λ ws₀ (T.sweepT s base e₀ n k fs m U V uIn vIn) := by
  intro n
  induction n with
  | zero => intro k fs m U V uIn vIn h; exact h
  | succ n ih =>
      intro k fs m U V uIn vIn h
      rcases fs with _ | ⟨f, rest⟩
      · exact h
      · simp only [ReplayTable.sweepT]
        split_ifs
        · exact ih _ _ _ _ _ _ _ (h.graftAfter T _ _ _ _ _ _ _ _ _ _ _ _)
        · exact ih _ _ _ _ _ _ _ ((h.passOpt T _ _ _ _ _ _ _ _ _ _ _).graftBefore T _ _ _ _ _ _ _ _ _ _ _ _)

end Grown

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) {Λ : ℕ} {ws₀ : WordProgram}

/-- **The preparation of the black leaf petal writes a grown drawing** (Lemmas 14.9 and 14.23) from the drawing with the
empty word appended. -/
theorem grown_tag2Prepare (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d b : ℕ) {m : Macro}
    (h : Grown Λ ws₀ (m.extendWords [.empty])) (he₀ : m.1.length < ws₀.length) :
    Grown Λ ws₀ (T.tag2Prepare M hostIn legs root stem fringe d b m) := by
  unfold tag2Prepare
  dsimp only
  refine Grown.sideBY T ?_ _ _ _ _ _ _ _ _
  refine Grown.sideA T ?_ _ _ _ _ _ _ _ he₀
  refine Grown.leafPrepare T ?_ _ _ _ _ _ _ he₀
  exact ((h.insertHostCopy T _ _ _ _ _).permCopy T _ _).passOpt T _ _ _ _ _ _ _ _ _ _ _

/-- **The writer of the black leaf petal with grafts writes a grown drawing** (Lemmas 14.9 and 14.23). -/
theorem grown_tag2Write (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d b : ℕ) {m : Macro}
    (h : Grown Λ ws₀ (m.extendWords [.empty])) (he₀ : m.1.length < ws₀.length) :
    Grown Λ ws₀ (T.tag2Write M hostIn legs root stem fringe d b m) := by
  unfold tag2Write
  dsimp only
  exact ((Grown.sweep2 T _ _ _ _ _ _ _ _ _ _ _ (T.grown_tag2Prepare M hostIn legs root stem fringe d b h he₀)).close2 T
    _ _ _ _ _ _ _ _).mergeRegion _ _ _

/-- **The writer of the black leaf petal without grafts writes a grown drawing** (Lemmas 14.9 and 14.23). -/
theorem grown_tag2WriteBare (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d b : ℕ) {m : Macro}
    (h : Grown Λ ws₀ (m.extendWords [.empty])) (he₀ : m.1.length < ws₀.length) :
    Grown Λ ws₀ (T.tag2WriteBare M hostIn legs root stem fringe d b m) := by
  unfold tag2WriteBare
  dsimp only
  exact ((Grown.sweep2 T _ _ _ _ _ _ _ _ _ _ _ (T.grown_tag2Prepare M hostIn legs root stem fringe d b h he₀)).closeBare
    T _ _ _ _ _ _ _ _).mergeRegion _ _ _

/-- **The writer of the black leaf petal with a hub of degree at least three writes a grown
drawing** (Lemmas 14.9 and 14.23). -/
theorem grown_tag2WriteHub (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d b : ℕ) {m : Macro}
    (h : Grown Λ ws₀ (m.extendWords [.empty])) (he₀ : m.1.length < ws₀.length) :
    Grown Λ ws₀ (T.tag2WriteHub M hostIn legs root stem fringe d b m) := by
  unfold tag2WriteHub
  split_ifs
  · exact T.grown_tag2WriteBare M hostIn legs root stem fringe d b h he₀
  · exact T.grown_tag2Write M hostIn legs root stem fringe d b h he₀

end ReplayTable

/-! ## The events of the move -/

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The events of the sweep of the black leaf petal** have lengths at most two to the word program after the sweep: a
slide reads the words of its drawing, a pass reads at most two to the program before it and its crossings, which it
appends, and a graft reads the words of the drawing after the pass. -/
theorem sweepEvents2_eventShape (s : Bool) (base e₀ : ℕ) : ∀ (n k : ℕ) (fs : List FringeLeaf) (m : Macro)
    (U : SlideSide) (V : GraftSide) (uIn vIn : ℕ), EventShape (2 ^ (T.sweep2 s base e₀ n k fs m U V uIn vIn).1.length)
      (T.sweepEvents2 s base e₀ n k fs m U V uIn vIn) := by
  intro n
  induction n with
  | zero => intro k fs m U V uIn vIn; exact EventShape.nil _
  | succ n ih =>
      intro k fs m U V uIn vIn
      rcases fs with _ | ⟨f, rest⟩
      · exact EventShape.nil _
      by_cases hf : f.shore = s
      · simp only [ReplayTable.sweep2, ReplayTable.sweepEvents2, hf, ↓reduceIte]
        have hP : (T.slideAfterJ m s f U uIn base k e₀).1.length ≤ (T.sweep2 s base e₀ n (k + 1) rest
            (T.slideAfterJ m s f U uIn base k e₀) { U with y₁ := sweepName base k 0 } V uIn vIn).1.length :=
          (T.progExtends_sweep2 s base e₀ n (k + 1) rest _ _ V uIn vIn).length_le
        have h₀ : m.1.length ≤ (T.slideAfterJ m s f U uIn base k e₀).1.length :=
          (T.progExtends_slideAfterJ m s f U uIn base k e₀).length_le
        have h₁ : (T.slideAfterPlane m s f U.ℓ U.n U.r U.y₁ U.y₂ (sweepName base k 0) uIn f.hostIn f.hostOut U.bin
            U.bout (sweepName base k 1) (sweepName base k 2) U.others).1.length =
            (T.slideAfterJ m s f U uIn base k e₀).1.length := rfl
        exact EventShape.append (EventShape.append ((slideEvents_eventShape _ _ _).pow_mono (h₀.trans hP))
          ((slideEvents_eventShape _ _ _).pow_mono (h₁.le.trans hP))) (ih _ _ _ _ _ _ _)
      · simp only [ReplayTable.sweep2, ReplayTable.sweepEvents2, hf, ↓reduceIte]
        obtain ⟨m₁, hm₁⟩ : ∃ m₁, m₁ = T.passOpt m (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links)
            f.hostIn vIn f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀ := ⟨_, rfl⟩
        have hp₁ := T.passOpt_eventShape m (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn
          f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀
          (fun j => sweepName base (k + 1) (3 + j)) (sweepPassName base k rest) (sweepName base k 4)
          (sweepName base k 5)
        rw [← hm₁] at hp₁ ⊢
        have hP := (T.progExtends_sweep2 s base e₀ n (k + 2)
          (shiftPath f.hostIn f.hostOut (rest.map (renameLeaf (sweepPassName base k rest))))
          (T.graftBefore m₁ (!s) (passedLeaf rest f (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) vIn)
            V.ℓ V.n V.y₁ V.y₂ (sweepName base (k + 1) 0)
            (passedLeaf rest f (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) vIn).hostIn vIn uIn
            (sweepName base (k + 1) 1) V.others) U
          { V with y₂ := sweepName base (k + 1) 0, others := V.others ++ [sweepName base (k + 1) 1] } uIn
          (passedLeaf rest f (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) vIn).hostIn).length_le
        have hg := (T.progExtends_graftBefore m₁ (!s)
          (passedLeaf rest f (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) vIn)
          V.ℓ V.n V.y₁ V.y₂ (sweepName base (k + 1) 0)
          (passedLeaf rest f (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) vIn).hostIn vIn uIn
          (sweepName base (k + 1) 1) V.others).length_le
        exact EventShape.append (EventShape.append (hp₁.pow_mono (hg.trans hP))
          ((slideEvents_eventShape _ _ _).pow_mono (hg.trans hP))) (ih _ _ _ _ _ _ _)

/-- The events of the closing of the black leaf petal with grafts have lengths at most two to the word program after
it. -/
theorem close2_eventShape (m : Macro) (s : Bool) (U : SlideSide) (V : GraftSide) (uIn w base k e₀ : ℕ) :
    EventShape (2 ^ (T.close2 m s U V uIn w base k e₀).1.length)
        (clearStepEvents m base k V.others [(V.y₁, V.y₂, V.ℓ, false)]) ∧
      EventShape (2 ^ (T.close2 m s U V uIn w base k e₀).1.length)
        (clearStepEvents (T.clearOpt m (!s) V.n [(V.y₁, V.y₂, V.ℓ, false)] (clearChain base k V.others 0)
          (sweepName base k 0) (chainOut (sweepName base k 0) (clearChain base k V.others 0)) e₀)
          base (k + 1) (U.r :: U.others) [(U.y₁, U.y₂, U.ℓ, false)]) := by
  have h₁ := T.le_length_clearOpt m (!s) V.n (List.cons_ne_nil (V.y₁, V.y₂, V.ℓ, false) [])
    (clearChain base k V.others 0) (sweepName base k 0) (chainOut (sweepName base k 0) (clearChain base k V.others 0))
    e₀
  have h₂ := T.le_length_clearOpt (T.clearOpt m (!s) V.n [(V.y₁, V.y₂, V.ℓ, false)] (clearChain base k V.others 0)
      (sweepName base k 0) (chainOut (sweepName base k 0) (clearChain base k V.others 0)) e₀) s U.n
    (List.cons_ne_nil (U.y₁, U.y₂, U.ℓ, false) []) (clearChain base (k + 1) (U.r :: U.others) 0)
    (sweepName base (k + 1) 0) (chainOut (sweepName base (k + 1) 0) (clearChain base (k + 1) (U.r :: U.others) 0)) e₀
  have e : (T.close2 m s U V uIn w base k e₀).1 = (T.clearOpt (T.clearOpt m (!s) V.n [(V.y₁, V.y₂, V.ℓ, false)]
      (clearChain base k V.others 0) (sweepName base k 0)
      (chainOut (sweepName base k 0) (clearChain base k V.others 0)) e₀) s U.n [(U.y₁, U.y₂, U.ℓ, false)]
      (clearChain base (k + 1) (U.r :: U.others) 0) (sweepName base (k + 1) 0)
      (chainOut (sweepName base (k + 1) 0) (clearChain base (k + 1) (U.r :: U.others) 0)) e₀).1 := rfl
  rw [e]
  exact ⟨(clearStepEvents_eventShape _ _ _ _ _).mono (Nat.pow_le_pow_right (by norm_num) (by omega)),
    (clearStepEvents_eventShape _ _ _ _ _).mono (Nat.pow_le_pow_right (by norm_num) h₂)⟩

/-- The events of the closing of the black leaf petal without grafts have lengths at most two to the word program
after it. -/
theorem closeBare_eventShape (m : Macro) (s : Bool) (U : SlideSide) (V : GraftSide) (uIn w base k e₀ : ℕ) :
    EventShape (2 ^ (T.closeBare m s U V uIn w base k e₀).1.length)
      (clearStepEvents (m.mergeRegion (T.stemRegion (!s) V.n w uIn [(V.y₁, V.y₂, V.ℓ, false)])
        (linkLegs V.n [(V.y₁, V.y₂, V.ℓ, false)]) (stemPairs w uIn [(V.y₁, V.y₂, V.ℓ, false)]))
        base k (U.r :: U.others) [(U.y₁, U.y₂, U.ℓ, false)]) := by
  have h₂ := T.le_length_clearOpt (m.mergeRegion (T.stemRegion (!s) V.n w uIn [(V.y₁, V.y₂, V.ℓ, false)])
      (linkLegs V.n [(V.y₁, V.y₂, V.ℓ, false)]) (stemPairs w uIn [(V.y₁, V.y₂, V.ℓ, false)])) s U.n
    (List.cons_ne_nil (U.y₁, U.y₂, U.ℓ, false) []) (clearChain base k (U.r :: U.others) 0) (sweepName base k 0)
    (chainOut (sweepName base k 0) (clearChain base k (U.r :: U.others) 0)) e₀
  exact (clearStepEvents_eventShape _ _ _ _ _).mono (Nat.pow_le_pow_right (by norm_num) h₂)

/-- The events of the pass of the corner of `d` and of the preparation of the hub have lengths at most two to the word
program after the preparation. -/
theorem tag2PrepEvents_eventShape (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d b : ℕ) (m : Macro) :
    EventShape (2 ^ (T.tag2Prepare M hostIn legs root stem fringe d b m).1.length)
      (T.tag2PrepEvents M hostIn legs root stem fringe d b m) := by
  unfold tag2PrepEvents
  extract_lets e ay sd se osy e₀ m₂ m₃ σ m₄ La m₅ m₅' m₇ resty LBy
  have p₈ : m₇.1.length ≤ (T.tag2Prepare M hostIn legs root stem fringe d b m).1.length := by
    unfold tag2Prepare
    exact (T.progExtends_sideBY m₇ se (linkEnd (root e) (stem e)) (sweepName b 5 (2 * osy.length + 1)) resty LBy b 6
      e₀).length_le
  have p₇ : m₅.1.length ≤ m₇.1.length := (T.progExtends_sideA m₅ se (root e) (root ay :: osy) (stem e) b 4 e₀).length_le
  have p₅ : m₄.1.length ≤ m₅.1.length := (T.progExtends_leafPrepare m₄ sd (root d) La b 1 e₀).length_le
  have hBY : (T.sideBY m₇ se (linkEnd (root e) (stem e)) (sweepName b 5 (2 * osy.length + 1)) resty LBy b 6 e₀).1 =
      (T.tag2Prepare M hostIn legs root stem fringe d b m).1 := by
    unfold tag2Prepare
    rfl
  refine EventShape.append (EventShape.append ?_ ?_) ?_
  · exact (T.passOpt_eventShape m₃ sd σ (fringe d) (linkEnd (root d) (stem d)) (hostIn d) (hostIn e)
      (hostName (M.name d)) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2) e₀ _ _ _ _).pow_mono
      (p₅.trans (p₇.trans p₈))
  · exact (T.sideA_eventShape m₅ se (root e) (root ay :: osy) (stem e) b 4 e₀).pow_mono p₈
  · have h := T.sideBY_eventShape m₇ se (linkEnd (root e) (stem e)) (sweepName b 5 (2 * osy.length + 1)) resty LBy b
      6 e₀
    rw [hBY] at h
    exact h

/-- The events of the preparation and of the sweep of the black leaf petal have lengths at most two to the word program
after the sweep. -/
theorem tag2SweptEvents_eventShape (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d b : ℕ) (m : Macro) :
    EventShape (2 ^ (T.sweep2 (M.shore (M.face d)) b m.1.length (tag1Interval M hostIn fringe d b).length 8
      (tag1Interval M hostIn fringe d b) (T.tag2Prepare M hostIn legs root stem fringe d b m)
      (tag1SideY M legs root stem d b)
      (leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1)
      (hostIn (M.face d)) (passIn (fringe d) (hostIn d) (hostName (M.name d)))).1.length)
      (T.tag2SweptEvents M hostIn legs root stem fringe d b m) := by
  unfold tag2SweptEvents
  dsimp only
  exact ((T.tag2PrepEvents_eventShape M hostIn legs root stem fringe d b m).pow_mono
    (T.progExtends_sweep2 _ _ _ _ _ _ _ _ _ _ _).length_le).append (T.sweepEvents2_eventShape _ _ _ _ _ _ _ _ _ _ _)

/-- **The events of the black leaf petal with grafts** have lengths at most two to the word program after the move. -/
theorem tag2Events_eventShape (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d b : ℕ) (m : Macro) :
    EventShape (2 ^ (T.tag2Write M hostIn legs root stem fringe d b m).1.length)
      (T.tag2Events M hostIn legs root stem fringe d b m) := by
  unfold tag2Events
  extract_lets e se e₀ U V fs vIn n m₉ E kc m₉'
  have hc := T.close2_eventShape m₉ se E.1 E.2.1 (hostIn e) E.2.2 b kc e₀
  have e₁ : (T.tag2Write M hostIn legs root stem fringe d b m).1 =
      (T.close2 m₉ se E.1 E.2.1 (hostIn e) E.2.2 b kc e₀).1 := by
    unfold tag2Write
    rfl
  have p₉ := (T.progExtends_close2 m₉ se E.1 E.2.1 (hostIn e) E.2.2 b kc e₀).length_le
  rw [e₁]
  exact EventShape.append (EventShape.append
    ((T.tag2SweptEvents_eventShape M hostIn legs root stem fringe d b m).pow_mono p₉) hc.1) hc.2

/-- **The events of the black leaf petal without grafts** have lengths at most two to the word program after the
move. -/
theorem tag2EventsBare_eventShape (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d b : ℕ) (m : Macro) :
    EventShape (2 ^ (T.tag2WriteBare M hostIn legs root stem fringe d b m).1.length)
      (T.tag2EventsBare M hostIn legs root stem fringe d b m) := by
  unfold tag2EventsBare
  extract_lets e se e₀ U V fs vIn n m₉ E m₁
  have hc := T.closeBare_eventShape m₉ se E.1 E.2.1 (hostIn e) E.2.2 b (8 + 2 * n) e₀
  have e₁ : (T.tag2WriteBare M hostIn legs root stem fringe d b m).1 =
      (T.closeBare m₉ se E.1 E.2.1 (hostIn e) E.2.2 b (8 + 2 * n) e₀).1 := by
    unfold tag2WriteBare
    rfl
  have p₉ := (T.progExtends_closeBare m₉ se E.1 E.2.1 (hostIn e) E.2.2 b (8 + 2 * n) e₀).length_le
  rw [e₁]
  exact ((T.tag2SweptEvents_eventShape M hostIn legs root stem fringe d b m).pow_mono p₉).append hc

/-- **The events of the black leaf petal with a hub of degree at least three** have lengths at most two to the word
program after the move (for Lemma 14.13). -/
theorem tag2EventsHub_eventShape (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d b : ℕ) (m : Macro) :
    EventShape (2 ^ (T.tag2WriteHub M hostIn legs root stem fringe d b m).1.length)
      (T.tag2EventsHub M hostIn legs root stem fringe d b m) := by
  unfold tag2WriteHub tag2EventsHub
  split_ifs
  · exact T.tag2EventsBare_eventShape M hostIn legs root stem fringe d b m
  · exact T.tag2Events_eventShape M hostIn legs root stem fringe d b m

end ReplayTable

/-! ## The numbers after the move -/

namespace MacroState.NumbersBelow

variable {B : ℕ} {s : MacroState} {K : Type} [Field K] [StarRing K] {T : ReplayTable K}

/-- **The move of tag 2 with a hub of degree at least three keeps the numbers of the state below
`B`** (Lemmas 14.9 and 14.23), under the conditions of `afterMove_of_grown` on the state after it. -/
theorem tag2StateHub (h : s.NumbersBelow B) (h5 : 5 ≤ B) {M M' : LiveMap} {hostIn : ℕ → ℕ} {legs : ℕ → List ℕ}
    {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf} {d : ℕ} (wf : s.1.WellFormed)
    {entrance : MacroState} {hostIn' : ℕ → ℕ} {legs' : ℕ → List ℕ} {detached' : List (List ℕ)}
    {physical' old' : List MacroVertex}
    (shape : Shape T entrance M' (T.tag2StateHub M hostIn legs root stem fringe d s) hostIn' legs' detached' physical'
      old')
    (hinl : ∀ v ∈ (T.tag2StateHub M hostIn legs root stem fringe d s).1.2.2, ∀ l, v.1 = .inl l → l ≤ B)
    (hrec : ∀ l ∈ T.recordLabels, l ≤ B)
    (hP : 2 ^ (T.tag2StateHub M hostIn legs root stem fringe d s).1.1.length ≤ B)
    (hnames : (T.tag2StateHub M hostIn legs root stem fringe d s).nameBound ≤ B)
    (hports : ((T.tag2StateHub M hostIn legs root stem fringe d s).1.2.2.map fun v => v.2.length).sum ≤ B) :
    (T.tag2StateHub M hostIn legs root stem fringe d s).NumbersBelow B := by
  have h₀ := grown_extendWords_empty (B := B) wf
  have g := T.grown_tag2WriteHub M hostIn legs root stem fringe d s.freshBase h₀ (by simp)
  exact h.afterMove_of_grown h5 g (T.tag2EventsHub_eventShape M hostIn legs root stem fringe d s.freshBase s.1) shape
    hinl hrec hP hnames hports

end MacroState.NumbersBelow

end SymPlGH.Record.Direct
