module

public import SymPlGH.Even.Direct.Core.CoreTag2Sweep
public import SymPlGH.Even.Direct.Core.CoreSweepCap
public import SymPlGH.Even.Direct.Tag2Grows

/-!
# The cap of the sweeps of the black leaf petal as a fold

Lemma 14.23 (the count) and Lemma 14.34. The fold of the steps of the sweeps of the
black leaf petal (`leafSweepStepProgram`) is a bounded fold. A graft keeps the numbers of the drawing below a bound when what
it writes is below it (`MacroState.NumbersBelow.graftBefore`, `…graftAfter`), and adds the ports of one COPY node, one
strip, one corner and the grafted leaf (`ReplayTable.portSum_graftBefore`, `ReplayTable.portSum_graftAfter`). A state
of the sweep fits the bounds `B L X N O` of the sweep of tag 1 with the other legs of both endpoints and the leaves to
come together at most `X` (`LeafSweepFits`): a graft gives one more leg to an endpoint and takes one leaf. One step
keeps this (`LeafSweepFits.step`), a fitting state is a state of the sweep of tag 1 that fits (`LeafSweepFits.to_fits`),
and the input of the fold fits bounds given by its length (`leafSweepFits_start`, `leafSweepFits_steps`). So every
state the fold reaches is at most `leafSweepCap` times the sixth power of the length of its input
(`leafSweepFold_cap`), and the bounded fold with that cap is the fold of the steps (`leafSweepFoldProgram`,
`leafSweepFoldProgram_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

/-! ## The numbers and the ports of a graft -/

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- The graft nodes of bounded names have numbers below `B`. -/
theorem graftNodes_numbersBelow {B : ℕ} (hlab : ∀ t, T.strip t ≤ B ∧ T.L.corner t ≤ B) {f : FringeLeaf}
    (hf : LeafNamesLe B f) (hd : f.decoder ≤ B) {y y' g : ℕ} (hy : y ≤ B) (hy' : y' ≤ B) (hg : g ≤ B) :
    ∀ v ∈ T.graftNodes f y y' g, v.NumbersBelow B := by
  obtain ⟨hi, hleg, -, -, hl⟩ := hf
  intro v hv
  simp only [graftNodes, List.mem_cons] at hv
  rcases hv with rfl | hv
  · exact decoderNode_numbersBelow hd hi hleg
  · refine linkNodes_numbersBelow (hlab _).1 _ _ hleg (fun l hl' => ?_) v hv
    rcases List.mem_append.mp hl' with h | h
    · exact hl l h
    · rw [List.mem_singleton] at h
      subst h
      exact ⟨hy, hy', hg⟩

/-- The graft nodes have four ports per link plus six. -/
theorem portSum_graftNodes (f : FringeLeaf) (y y' g : ℕ) :
    portSum (T.graftNodes f y y' g) = 4 * f.links.length + 6 := by
  simp only [graftNodes, portSum_cons, portSum_linkNodes, decoderNode, List.length_cons, List.length_nil,
    List.length_append]
  omega

/-- Grafting before a plane adds a bounded number of ports. -/
theorem portSum_graftBefore (m : Macro) (s : Bool) (f : FringeLeaf) (ℓA nA y₁ y₂ ym hin hmid hout g : ℕ)
    (others : List ℕ) :
    portSum (T.graftBefore m s f ℓA nA y₁ y₂ ym hin hmid hout g others).2.2 ≤
      portSum m.2.2 + (others.length + 4 * f.links.length + 15) := by
  unfold graftBefore
  refine (portSum_replaceRegion_le _ _ _ _ _).trans ?_
  simp only [graftBeforeNew, portSum_cons, portSum_graftNodes, copyNode, stripNode, cornerNode, List.length_cons,
    List.length_map, List.length_append, List.length_nil]
  omega

/-- Grafting after a plane adds a bounded number of ports. -/
theorem portSum_graftAfter (m : Macro) (s : Bool) (f : FringeLeaf) (ℓA nA y₁ y₂ ym hin hmid hout g : ℕ)
    (others : List ℕ) :
    portSum (T.graftAfter m s f ℓA nA y₁ y₂ ym hin hmid hout g others).2.2 ≤
      portSum m.2.2 + (others.length + 4 * f.links.length + 15) := by
  unfold graftAfter
  refine (portSum_replaceRegion_le _ _ _ _ _).trans ?_
  simp only [graftAfterNew, portSum_cons, portSum_graftNodes, copyNode, stripNode, cornerNode, List.length_cons,
    List.length_map, List.length_nil]
  omega

end ReplayTable

namespace MacroState.NumbersBelow

variable {B : ℕ} {s : MacroState}

/-- The fresh ribbons of a graft with bounded names are bounded. -/
theorem graftFresh_numbers (h : s.NumbersBelow B) {f : FringeLeaf} (hf : LeafNamesLe B f) {nA ℓA ym y g : ℕ}
    (hn : ∀ x ∈ [nA, ℓA, ym, g], x ≤ B) : ∀ p ∈ graftFresh s.1 f nA ℓA ym y g, p.1 ≤ B ∧ p.2 ≤ B := by
  intro p hp
  simp only [graftFresh, List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at hp
  rcases hp with ((rfl | rfl | rfl) | ⟨e, he, rfl⟩) | rfl
  · exact ⟨hn _ (by simp), h.address_le _⟩
  · exact ⟨hn _ (by simp), h.address_le _⟩
  · exact ⟨hn _ (by simp), h.address_le _⟩
  · exact ⟨linkLegs_le _ _ hf.2.1 (fun l hl => (hf.2.2.2.2 l hl).2.2) e he, h.address_le _⟩
  · exact ⟨hn _ (by simp), h.address_le _⟩

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The graft of a leaf before the corner of `A` keeps the numbers below `B`.** -/
theorem graftBefore (h : s.NumbersBelow B) (hlab : T.L.copy ≤ B ∧ ∀ t, T.strip t ≤ B ∧ T.L.corner t ≤ B)
    {t : Bool} {f : FringeLeaf} (hf : LeafNamesLe B f) (hd : f.decoder ≤ B) {ℓA nA y₁ y₂ ym hin hmid hout g : ℕ}
    {others : List ℕ} (hn : ∀ x ∈ [ℓA, nA, y₁, y₂, ym, hin, hout, g], x ≤ B) (ho : ∀ o ∈ others, o ≤ B) :
    MacroState.NumbersBelow B (T.graftBefore s.1 t f ℓA nA y₁ y₂ ym hin hmid hout g others, s.2) := by
  have hℓ := hn ℓA (by simp)
  have hnA := hn nA (by simp)
  have hy₁ := hn y₁ (by simp)
  have hy₂ := hn y₂ (by simp)
  have hym := hn ym (by simp)
  have hin' := hn hin (by simp)
  have hout' := hn hout (by simp)
  have hg := hn g (by simp)
  unfold ReplayTable.graftBefore
  refine h.replaceRegion (fun v hv => ?_) (h.graftFresh_numbers hf (fun x hx => ?_))
  · simp only [graftBeforeNew, List.mem_cons] at hv
    rcases hv with rfl | rfl | rfl | hv
    · refine copyNode_numbersBelow hlab.1 fun x hx => ?_
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | hx | rfl
      · exact hnA
      · exact ho x hx
      · exact hg
    · exact stripNode_numbersBelow (hlab.2 t).1 hℓ hy₁ hym hnA
    · exact cornerNode_numbersBelow (hlab.2 t).2 hℓ hin' hout'
    · exact T.graftNodes_numbersBelow hlab.2 hf hd hym hy₂ hg v hv
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption

/-- **The graft of a leaf after the corner of `A` keeps the numbers below `B`.** -/
theorem graftAfter (h : s.NumbersBelow B) (hlab : T.L.copy ≤ B ∧ ∀ t, T.strip t ≤ B ∧ T.L.corner t ≤ B)
    {t : Bool} {f : FringeLeaf} (hf : LeafNamesLe B f) (hd : f.decoder ≤ B) {ℓA nA y₁ y₂ ym hin hmid hout g : ℕ}
    {others : List ℕ} (hn : ∀ x ∈ [ℓA, nA, y₁, y₂, ym, hin, hout, g], x ≤ B) (ho : ∀ o ∈ others, o ≤ B) :
    MacroState.NumbersBelow B (T.graftAfter s.1 t f ℓA nA y₁ y₂ ym hin hmid hout g others, s.2) := by
  have hℓ := hn ℓA (by simp)
  have hnA := hn nA (by simp)
  have hy₁ := hn y₁ (by simp)
  have hy₂ := hn y₂ (by simp)
  have hym := hn ym (by simp)
  have hin' := hn hin (by simp)
  have hout' := hn hout (by simp)
  have hg := hn g (by simp)
  unfold ReplayTable.graftAfter
  refine h.replaceRegion (fun v hv => ?_) (h.graftFresh_numbers hf (fun x hx => ?_))
  · simp only [graftAfterNew, List.mem_cons] at hv
    rcases hv with rfl | rfl | rfl | hv
    · refine copyNode_numbersBelow hlab.1 fun x hx => ?_
      simp only [List.mem_cons] at hx
      rcases hx with rfl | rfl | hx
      · exact hnA
      · exact hg
      · exact ho x hx
    · exact stripNode_numbersBelow (hlab.2 t).1 hℓ hym hy₂ hnA
    · exact cornerNode_numbersBelow (hlab.2 t).2 hℓ hin' hout'
    · exact T.graftNodes_numbersBelow hlab.2 hf hd hy₁ hym hg v hv
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption

end MacroState.NumbersBelow

/-! ## The bounds of a state of the sweeps -/

/-- **A state of the sweep of the black leaf petal fits the bounds** `B L X N O`: as a state of the sweep of tag 1
(`SweepFits`), with the other legs of both endpoints and the leaves to come together at most `X`. -/
structure LeafSweepFits (B L X N O : ℕ) (tl : List StrandStart × (List Expr × List NestingEntry)) (st : SweepSt) :
    Prop where
  nums : st.core.NumbersBelow B
  tail : st.1.2.2 = tl
  leaves : ∀ f ∈ st.2.2.1, LeafNamesLe B f ∧ f.decoder ≤ B
  sideU : st.2.2.2.1.NumbersBelow B
  sideV : st.2.2.2.2.1.NumbersBelow B
  vIn : st.2.2.2.2.2.1 ≤ B
  vx : st.2.2.2.2.2.2.1.NumbersBelow B
  vy : st.2.2.2.2.2.2.2.NumbersBelow B
  weight : (st.2.2.1.map fun f => f.links.length + 2).sum ≤ L
  others : st.2.2.2.1.others.length + st.2.2.2.2.1.others.length + st.2.2.1.length ≤ X
  vxCount : st.2.2.2.2.2.2.1.2.length + st.2.2.2.2.2.2.1.recipeCount ≤ X
  vyCount : st.2.2.2.2.2.2.2.2.length + st.2.2.2.2.2.2.2.recipeCount ≤ X
  steps : st.2.1 + 2 * st.2.2.1.length ≤ N
  count : st.core.objectCount + sweepAllowance L X * st.2.2.1.length ≤ O

/-- The leaf sweep bound gives the sweep bound. -/
theorem LeafSweepFits.to_fits {B L X N O : ℕ} {tl : List StrandStart × (List Expr × List NestingEntry)}
    {st : SweepSt} (h : LeafSweepFits B L X N O tl st) : SweepFits B L X N O tl st :=
  ⟨h.nums, h.tail, h.leaves, h.sideU, h.sideV, h.vIn, h.vx, h.vy, h.weight, by have := h.others; omega,
    by have := h.others; omega, h.vxCount, h.vyCount, h.steps, h.count⟩

/-- The sweep bound gives the leaf sweep bound when the other ribbons are few. -/
theorem SweepFits.toLeaf {B L X N O : ℕ} {tl : List StrandStart × (List Expr × List NestingEntry)} {st : SweepSt}
    (h : SweepFits B L X N O tl st)
    (ho : st.2.2.2.1.others.length + st.2.2.2.2.1.others.length + st.2.2.1.length ≤ X) :
    LeafSweepFits B L X N O tl st :=
  ⟨h.nums, h.tail, h.leaves, h.sideU, h.sideV, h.vIn, h.vx, h.vy, h.weight, ho, h.vxCount, h.vyCount, h.steps,
    h.count⟩

/-- A graft side with bounded names gives a bounded slide side. -/
theorem GraftSide.toSlide_numbersBelow {B : ℕ} {V : GraftSide}
    (h : ∀ x ∈ V.n :: V.ℓ :: V.y₁ :: V.y₂ :: V.others, x ≤ B) :
    V.toSlide.NumbersBelow B := by
  intro x hx
  simp only [GraftSide.toSlide, List.mem_cons] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | hx
  · exact h _ (by simp)
  · exact Nat.zero_le _
  · exact h _ (by simp)
  · exact h _ (by simp)
  · exact h _ (by simp)
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · exact h _ (by simp [hx])

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **One step of the sweep of the black leaf petal keeps the bounds** when `B` is above the labels, the empty word,
the host ribbon read by `U`, the slots of the steps to come and the lengths of the words the step reads. -/
theorem LeafSweepFits.step {B L X N O : ℕ} {tl : List StrandStart × (List Expr × List NestingEntry)} {st : SweepSt}
    (h : LeafSweepFits B L X N O tl st) (b s : Bool) (base e₀ uIn : ℕ) (h5 : 5 ≤ B)
    (hlab : T.L.copy ≤ B ∧ ∀ t, T.strip t ≤ B ∧ T.L.corner t ≤ B) (he₀ : e₀ ≤ B) (huIn : uIn ≤ B)
    (hs : ∀ k' ≤ N, ∀ j ≤ 4 * L + 10, sweepName base k' j ≤ B) (hW : O + 4 * L + 1 ≤ B)
    (hE : 2 ^ (O + 4 * L + 1) * (2 * L + 1) ≤ B) :
    LeafSweepFits B L X N O tl (T.leafSweepStep (b, (s, (base, (e₀, uIn)))) st) := by
  obtain ⟨⟨m, ev, tl'⟩, k, fs, U, V, vIn, vx, vy⟩ := st
  rcases fs with _ | ⟨f, rest⟩
  · exact h
  by_cases hsh : f.shore = s
  · cases b
    · -- the slide after the corner of `U`, as in the sweep of tag 1
      have e : T.leafSweepStep (false, (s, (base, (e₀, uIn)))) ((m, (ev, tl')), (k, (f :: rest, (U, (V, (vIn,
          (vx, vy))))))) = T.sweepStep (s, (base, (e₀, uIn))) ((m, (ev, tl')), (k, (f :: rest, (U, (V, (vIn,
            (vx, vy))))))) := by
        simp only [ReplayTable.leafSweepStep, ReplayTable.sweepStep, hsh, ↓reduceIte, Bool.false_eq_true]
      rw [e]
      have ho := h.others
      have hF := h.to_fits.step T s base e₀ uIn h5 hlab he₀ huIn hs hW hE
      refine hF.toLeaf ?_
      dsimp only at ho
      simp only [ReplayTable.sweepStep, hsh, ↓reduceIte]
      simp only [List.length_cons] at ho
      omega
    · -- the graft after the corner of `U`
      simp only [ReplayTable.leafSweepStep, hsh, ↓reduceIte]
      obtain ⟨hnums, htail, hleaves, hU, hV, hvIn, hvx, hvy, hweight, ho, hcx, hcy, hsteps, hcount⟩ := h
      dsimp only [SweepSt.core] at hnums hcount
      dsimp only at htail hleaves hU hV hvIn hvx hvy hweight ho hcx hcy hsteps hcount
      simp only [List.map_cons, List.sum_cons, List.length_cons] at hweight hsteps hcount ho
      rw [mul_add_one] at hcount
      obtain ⟨hf₁, hfd⟩ := hleaves f List.mem_cons_self
      have hrest : ∀ g ∈ rest, LeafNamesLe B g ∧ g.decoder ≤ B := fun g hg => hleaves g (List.mem_cons_of_mem _ hg)
      have hm1 : m.1.length ≤ O := by
        have : m.1.length ≤ MacroState.objectCount (m, (ev, ([], ([], [])))) := by
          simp only [MacroState.objectCount]
          omega
        omega
      have hpow : ∀ a ≤ O + 4 * L + 1, 2 ^ a ≤ B := fun a ha =>
        (Nat.pow_le_pow_right (by norm_num) ha).trans ((Nat.le_mul_of_pos_right _ (by omega)).trans hE)
      have hk : ∀ j ≤ 4 * L + 10, sweepName base k j ≤ B := fun j hj => hs k (by omega) j hj
      have s₀ := hk 0 (by omega)
      have s₁ := hk 1 (by omega)
      obtain ⟨hUn, hUr, hUℓ, hUy₁, hUy₂, hUbin, hUbout, hUo⟩ := hU.fields
      have hfin := hf₁.2.2.1
      have hfout := hf₁.2.2.2.1
      have hE₁ := slideEvents_numbersBelow (fun e => (macroWord m e).length) (by omega) hUy₁ s₀
        ((macroWord_length_le m _).trans (hpow _ (by omega)))
      have hg := T.graftAfter_grows m s f U.ℓ U.n U.y₁ U.y₂ (sweepName base k 0) uIn f.hostIn f.hostOut
        (sweepName base k 1) U.others
      have hp := T.portSum_graftAfter m s f U.ℓ U.n U.y₁ U.y₂ (sweepName base k 0) uIn f.hostIn f.hostOut
        (sweepName base k 1) U.others
      have hfl : f.links.length ≤ L := by omega
      refine ⟨?_, htail, fun g hg => hrest g hg, ?_, hV, hvIn, hvx, hvy, by dsimp only; omega, ?_, hcx, hcy,
        by dsimp only; omega, ?_⟩
      · dsimp only [SweepSt.core, SlideSide.toGraft]
        refine (hnums.graftAfter T hlab hf₁ hfd (fun x hx => ?_) hUo).record fun e he => hE₁ e he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
      · refine GraftSide.toSlide_numbersBelow fun x hx => ?_
        simp only [SlideSide.toGraft, List.mem_cons] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | hx
        · exact hUn
        · exact hUℓ
        · exact s₀
        · exact hUy₂
        · exact s₁
        · exact hUo x hx
      · dsimp only [GraftSide.toSlide, SlideSide.toGraft]
        simp only [List.length_cons]
        omega
      · dsimp only [SweepSt.core, SlideSide.toGraft]
        have hc := objectCount_core_le (ev := ev) (E := slideEvents (fun e => (macroWord m e).length) U.y₁
          (sweepName base k 0)) hg hp
        rw [evSize_slideEvents] at hc
        have hΔ : f.links.length + 5 + (f.links.length + 5) + 0 + 0 + (U.others.length + 4 * f.links.length + 15) +
            3 ≤ sweepAllowance L X := by
          unfold sweepAllowance
          omega
        omega
  · -- the pass over the rest of the interval and the graft before the corner of `V`
    simp only [ReplayTable.leafSweepStep, hsh, ↓reduceIte]
    obtain ⟨hnums, htail, hleaves, hU, hV, hvIn, hvx, hvy, hweight, ho, hcx, hcy, hsteps, hcount⟩ := h
    dsimp only [SweepSt.core] at hnums hcount
    dsimp only at htail hleaves hU hV hvIn hvx hvy hweight ho hcx hcy hsteps hcount
    simp only [List.map_cons, List.sum_cons, List.length_cons] at hweight hsteps hcount ho
    rw [mul_add_one] at hcount
    obtain ⟨hf₁, hfd⟩ := hleaves f List.mem_cons_self
    have hrest : ∀ g ∈ rest, LeafNamesLe B g ∧ g.decoder ≤ B := fun g hg => hleaves g (List.mem_cons_of_mem _ hg)
    have hm1 : m.1.length ≤ O := by
      have : m.1.length ≤ MacroState.objectCount (m, (ev, ([], ([], [])))) := by
        simp only [MacroState.objectCount]
        omega
      omega
    have hpow : ∀ a ≤ O + 4 * L + 1, 2 ^ a ≤ B := fun a ha =>
      (Nat.pow_le_pow_right (by norm_num) ha).trans ((Nat.le_mul_of_pos_right _ (by omega)).trans hE)
    have hk : ∀ j ≤ 4 * L + 10, sweepName base k j ≤ B := fun j hj => hs k (by omega) j hj
    have hk₁ : ∀ j ≤ 4 * L + 10, sweepName base (k + 1) j ≤ B := fun j hj => hs (k + 1) (by omega) j hj
    have s₃ := hk 3 (by omega)
    have s₄ := hk 4 (by omega)
    have s₅ := hk 5 (by omega)
    have t₀ := hk₁ 0 (by omega)
    have t₁ := hk₁ 1 (by omega)
    obtain ⟨hVn, hVr, hVℓ, hVy₁, hVy₂, hVbin, hVbout, hVo⟩ := hV.fields
    have hfin := hf₁.2.2.1
    have hfout := hf₁.2.2.2.1
    have hlinkEnd : linkEnd f.leg f.links ≤ B := linkEnd_le _ _ hf₁.2.1 fun l hl => (hf₁.2.2.2.2 l hl).2.2
    set σ := sweepPassName base k rest with hσdef
    have hσ : ∀ e, σ e ≤ B := sweepPassName_le hs (by omega) (by omega)
    set m₁ := T.passOpt m (!s) σ rest (linkEnd f.leg f.links) f.hostIn vIn f.hostOut (sweepName base k 3)
      (sweepName base k 4) (sweepName base k 5) e₀ with hm₁
    set f' := passedLeaf rest f (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) vIn with hf'def
    have hf' : LeafNamesLe B f' := hf₁.passedLeaf rest s₃ s₄ s₅ hvIn
    have hf'in := hf'.2.2.1
    have hl' : f'.links.length ≤ f.links.length + 1 :=
      length_passLinks_le rest f.links (sweepName base k 3) (sweepName base k 4) (sweepName base k 5)
    have g₁ := T.passOpt_grows m (!s) σ rest (linkEnd f.leg f.links) f.hostIn vIn f.hostOut (sweepName base k 3)
      (sweepName base k 4) (sweepName base k 5) e₀
    have hw₁ : m₁.1.length ≤ m.1.length + 4 * L + 1 := by
      have : m₁.1.length ≤ m.1.length + (4 * (rest.map fun f => f.links.length + 2).sum + 1) := g₁.words
      omega
    have hξ := length_pathCrossings rest
    have hξ' := sum_double_le rest
    have hWc : (m.withCross (pathCrossings rest)).1.length ≤ B := by
      have := crossNodes_length_le m.address m.1.length (pathCrossings rest)
      simp only [Macro.withCross, Macro.extendWords, List.length_append]
      omega
    have hEp : ∀ e ∈ (if rest = [] then [] else passEvents (fun e => (macroWord m e).length)
        (fun j => sweepName base (k + 1) (3 + j)) σ rest (sweepName base k 4) (sweepName base k 5)),
        e.1 ≤ B ∧ ∀ iv ∈ e.2, iv.1 ≤ B ∧ iv.2.1 ≤ B ∧ iv.2.2 ≤ B := by
      split_ifs
      · intro e he
        exact absurd he List.not_mem_nil
      · refine passEvents_numbersBelow _ _ σ rest (by omega) s₄ s₅ (fun e he => ⟨?_, hσ e, ?_⟩)
          (fun j hj => hk₁ _ (by omega)) ?_
        · obtain ⟨g, hg, he'⟩ := List.mem_flatMap.mp he
          exact leafOld_le (hrest g hg).1 e he'
        · exact (macroWord_length_le m _).trans (hpow _ (by omega))
        · refine (crossLength_le fun p _ => macroWord_length_le m p.1).trans ?_
          refine le_trans ?_ hE
          rw [Nat.mul_comm]
          exact Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by omega)) (by omega)
    have hE₁ := slideEvents_numbersBelow (fun e => (macroWord m₁ e).length) (by omega) hVy₂ t₀
      ((macroWord_length_le m₁ _).trans (hpow _ (by omega)))
    have hg := g₁.trans (T.graftBefore_grows m₁ (!s) f' V.ℓ V.n V.y₁ V.y₂ (sweepName base (k + 1) 0) f'.hostIn vIn
      uIn (sweepName base (k + 1) 1) V.others)
    have hp : portSum (T.graftBefore m₁ (!s) f' V.ℓ V.n V.y₁ V.y₂ (sweepName base (k + 1) 0) f'.hostIn vIn uIn
        (sweepName base (k + 1) 1) V.others).2.2 ≤ portSum m.2.2 + (8 * (rest.map fun f => f.links.length + 2).sum +
          9 + (V.others.length + 4 * f'.links.length + 15)) := by
      have := T.portSum_graftBefore m₁ (!s) f' V.ℓ V.n V.y₁ V.y₂ (sweepName base (k + 1) 0) f'.hostIn vIn uIn
        (sweepName base (k + 1) 1) V.others
      have : portSum m₁.2.2 ≤ portSum m.2.2 + 8 * (rest.map fun f => f.links.length + 2).sum + 9 :=
        T.portSum_passOpt m (!s) σ rest (linkEnd f.leg f.links) f.hostIn vIn f.hostOut (sweepName base k 3)
          (sweepName base k 4) (sweepName base k 5) e₀
      omega
    have hsum : ((shiftPath f.hostIn f.hostOut (rest.map (renameLeaf σ))).map fun f => f.links.length + 2).sum =
        (rest.map fun f => f.links.length + 2).sum := by
      rw [sum_shiftPath (fun n => n + 2), sum_renameLeaf (fun n => n + 2)]
    have hlen : (shiftPath f.hostIn f.hostOut (rest.map (renameLeaf σ))).length = rest.length := by
      rw [shiftPath_length, List.length_map]
    refine ⟨?_, htail, shiftPath_renameLeaf_numbers hfin hfout hσ hrest, hU, ?_, hf'in, hvx, hvy,
      by dsimp only; rw [hsum]; omega, ?_, hcx, hcy, by dsimp only; rw [hlen]; omega, ?_⟩
    · dsimp only [SweepSt.core, SlideSide.toGraft]
      refine ((hnums.passOpt T h5 hlab (fun x hx => ?_) hrest hσ hWc).graftBefore T hlab hf' hfd
        (fun x hx => ?_) hVo).record fun e he => ?_
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
      · rcases List.mem_append.mp he with he | he
        · exact hEp e he
        · exact hE₁ e he
    · refine GraftSide.toSlide_numbersBelow fun x hx => ?_
      simp only [SlideSide.toGraft, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | hx | rfl
      · exact hVn
      · exact hVℓ
      · exact hVy₁
      · exact t₀
      · exact hVo x hx
      · exact t₁
    · dsimp only [GraftSide.toSlide, SlideSide.toGraft]
      rw [hlen, List.length_append, List.length_singleton]
      omega
    · dsimp only [SweepSt.core, SlideSide.toGraft]
      have hc := objectCount_core_le (ev := ev) (E := (if rest = [] then [] else passEvents
        (fun e => (macroWord m e).length) (fun j => sweepName base (k + 1) (3 + j)) σ rest (sweepName base k 4)
          (sweepName base k 5)) ++ slideEvents (fun e => (macroWord m₁ e).length) V.y₂ (sweepName base (k + 1) 0))
        hg hp
      have hpe : evSize (if rest = [] then [] else passEvents (fun e => (macroWord m e).length)
          (fun j => sweepName base (k + 1) (3 + j)) σ rest (sweepName base k 4) (sweepName base k 5)) ≤
          20 * (rest.map fun f => f.links.length + 2).sum + 6 := by
        split_ifs
        · simp
        · exact evSize_passEvents _ _ _ _ _ _
      rw [evSize_append, evSize_slideEvents] at hc
      have hΔ : (rest.map fun f => f.links.length + 2).sum + 4 + (f'.links.length + 5) +
          (3 * (rest.map fun f => f.links.length + 2).sum + 4 + (f'.links.length + 5)) +
          (4 * (rest.map fun f => f.links.length + 2).sum + 1 + 0) + (10 + 0) +
          (8 * (rest.map fun f => f.links.length + 2).sum + 9 + (V.others.length + 4 * f'.links.length + 15)) +
          (20 * (rest.map fun f => f.links.length + 2).sum + 6 + 3) ≤ sweepAllowance L X := by
        unfold sweepAllowance
        omega
      rw [hlen]
      omega

namespace CoreProg

open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (NB BB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (boundedFold boundedFold_run)
open SymPlGH.Complexity.TM2ThreadedListFold (stateAfter)

/-! ## The bounds of the input of the fold -/

/-- The objects of a bound for the steps of the sweep of the black leaf petal on an input of length `s`. -/
def leafSweepObjects (s : ℕ) : ℕ := s + sweepAllowance (2 * s) (3 * s) * s

/-- **The input of the fold fits the bounds** given by its length. -/
theorem leafSweepFits_start (st₀ : SweepSt) {s B : ℕ} (hs : sweepStB.size st₀ ≤ s) (hB : 2 ^ s ≤ B) :
    LeafSweepFits B (2 * s) (3 * s) (2 ^ s + 2 * s) (leafSweepObjects s) st₀.1.2.2 st₀ := by
  obtain ⟨⟨m, ev, tl⟩, k, fs, U, V, vIn, vx, vy⟩ := st₀
  rw [sweepSt_size] at hs
  dsimp only at hs
  have hm : macroStateBits.size (m, (ev, tl)) ≤ s := by omega
  have hFs : fLsB.size fs ≤ s := by omega
  have hvIn : natBitEncoding.size vIn ≤ s := by omega
  have hleaf : ∀ f ∈ fs, fLB.size f ≤ s := fun f hf => (elementSize_le_listBitEncodingSize fLB hf).trans hFs
  have hlen : fs.length + (fs.map fLB.size).sum ≤ fLsB.size fs := length_add_sum_le_size fLB fs
  have hU := side_numbers_of_size (q := s) (by omega) hB (U := U)
  have hV := side_numbers_of_size (q := s) (by omega) hB (U := V)
  have hx := macroVertex_numbers_of_size (q := s) (by omega) hB (v := vx)
  have hy := macroVertex_numbers_of_size (q := s) (by omega) hB (v := vy)
  have hk : k < 2 ^ s := lt_two_pow_of_size_le (by omega)
  have hc : MacroState.objectCount (m, (ev, ([], ([], [])))) ≤ s := by
    have h₁ := objectCount_le_size (m, (ev, tl))
    have h₂ : MacroState.objectCount (m, (ev, ([], ([], [])))) ≤ MacroState.objectCount (m, (ev, tl)) := by
      simp only [MacroState.objectCount, MacroState.wiring, MacroState.strands, MacroState.probes, List.length_nil,
        List.map_nil, List.sum_nil]
      omega
    omega
  have hw : (fs.map fun f => f.links.length + 2).sum ≤ 2 * s := by
    have h₁ : (fs.map fun f => f.links.length + 2).sum ≤ (fs.map fun f => fLB.size f + 2).sum :=
      List.sum_le_sum fun f hf => by
        have := (leaf_numbers_of_size (le_refl (fLB.size f)) (le_refl _)).2
        omega
    have h₂ : (fs.map fun f => fLB.size f + 2).sum = (fs.map fLB.size).sum + 2 * fs.length := by
      rw [List.sum_map_add]
      simp only [List.map_const', List.sum_replicate, smul_eq_mul]
      omega
    omega
  refine ⟨(core_numbers_of_size hm hB), rfl, fun f hf => (leaf_numbers_of_size (hleaf f hf) hB).1, hU.1, hV.1,
    (lt_two_pow_of_size_le hvIn).le.trans hB, hx.1, hy.1, hw, ?_, by dsimp only; omega, by dsimp only; omega, ?_, ?_⟩
  · dsimp only
    have := hU.2
    have := hV.2
    omega
  · dsimp only
    omega
  · dsimp only [SweepSt.core, leafSweepObjects]
    have : sweepAllowance (2 * s) (3 * s) * fs.length ≤ sweepAllowance (2 * s) (3 * s) * s :=
      Nat.mul_le_mul_left _ (by omega)
    omega

/-- The bits of the bound on the numbers of the sweep of the black leaf petal on an input of length `s`. -/
def leafSweepBits (C : CoreLabels) (s : ℕ) : ℕ := leafSweepObjects s + 12 * s + Nat.size C.total + 12

/-- The sweep bits are at most the leaf sweep bits. -/
theorem sweepBits_le_leafSweepBits (C : CoreLabels) (s : ℕ) : sweepBits C s ≤ leafSweepBits C s := by
  have : sweepAllowance (2 * s) s * s ≤ sweepAllowance (2 * s) (3 * s) * s :=
    Nat.mul_le_mul_right _ (by unfold sweepAllowance; omega)
  unfold sweepBits leafSweepBits sweepObjects leafSweepObjects
  omega

/-- The sweep names used by the leaf sweep are at most `2 ^ leafSweepBits C s`. -/
theorem leafSweepNames_le (C : CoreLabels) {s base : ℕ} (hb : base < 2 ^ s) :
    ∀ k' ≤ 2 ^ s + 2 * s, ∀ j ≤ 4 * (2 * s) + 10, sweepName base k' j ≤ 2 ^ leafSweepBits C s :=
  fun k' hk' j hj => (sweepNames_le C hb k' hk' j hj).trans
    (Nat.pow_le_pow_right (by norm_num) (sweepBits_le_leafSweepBits C s))

/-- **The steps of the fold keep the bounds given by the length of its input.** -/
theorem leafSweepFits_steps {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (st₀ : SweepSt) (c : LeafSweepCtx)
    {s : ℕ} (hs : sweepStB.size st₀ ≤ s) (hc : leafSweepCtxB.size c ≤ s) : ∀ j : ℕ,
    LeafSweepFits (2 ^ leafSweepBits (ofTable T) s) (2 * s) (3 * s) (2 ^ s + 2 * s) (leafSweepObjects s) st₀.1.2.2
      ((List.replicate j c).foldl (fun st c => T.leafSweepStep c st) st₀)
  | 0 => leafSweepFits_start st₀ hs (Nat.pow_le_pow_right (by norm_num) (by
      unfold leafSweepBits leafSweepObjects
      omega))
  | j + 1 => by
      rw [List.replicate_succ', List.foldl_append, List.foldl_cons, List.foldl_nil]
      obtain ⟨b, sh, base, e₀, uIn⟩ := c
      have hc' := hc
      simp only [leafSweepCtxB, sweepCtxB, NB, BB, prodBitEncoding_size, boolBitEncoding_size] at hc'
      have hQ : ∀ a ≤ leafSweepBits (ofTable T) s, 2 ^ a ≤ 2 ^ leafSweepBits (ofTable T) s := fun a ha =>
        Nat.pow_le_pow_right (by norm_num) ha
      have hsQ := hQ s (by unfold leafSweepBits leafSweepObjects; omega)
      have hlab := labels_le_total T
      have htot := (Nat.lt_size_self (ofTable T).total).le.trans (hQ _ (by unfold leafSweepBits; omega))
      refine (leafSweepFits_steps T st₀ _ hs hc j).step T b sh base e₀ uIn
        ((show 5 ≤ 2 ^ 3 by norm_num).trans (hQ 3 (by unfold leafSweepBits; omega)))
        ⟨hlab.1.trans htot, fun t => ⟨(hlab.2 t).1.trans htot, (hlab.2 t).2.trans htot⟩⟩
        ((lt_two_pow_of_size_le (by omega)).le.trans hsQ) ((lt_two_pow_of_size_le (by omega)).le.trans hsQ)
        (leafSweepNames_le _ (lt_two_pow_of_size_le (by omega))) ?_ ?_
      · exact (Nat.lt_two_pow_self).le.trans (hQ _ (by unfold leafSweepBits; omega))
      · have h₁ : 2 * (2 * s) + 1 ≤ 2 ^ (4 * s + 1) := by
          have := (Nat.lt_two_pow_self (n := 4 * s + 1)).le
          omega
        calc 2 ^ (leafSweepObjects s + 4 * (2 * s) + 1) * (2 * (2 * s) + 1)
            ≤ 2 ^ (leafSweepObjects s + 4 * (2 * s) + 1) * 2 ^ (4 * s + 1) := Nat.mul_le_mul_left _ h₁
          _ = 2 ^ (leafSweepObjects s + 12 * s + 2) := by rw [← pow_add]; ring_nf
          _ ≤ 2 ^ leafSweepBits (ofTable T) s := hQ _ (by unfold leafSweepBits; omega)

/-- The cap of the fold of the sweep of the black leaf petal. -/
def leafSweepCap (C : CoreLabels) : ℕ := 10 ^ 9 * (Nat.size C.total + 300)

/-- **The fold of the sweep of the black leaf petal reaches only states of polynomial length**: every state after
`j ≤ n` steps is at most `leafSweepCap` times the sixth power of the length of the input. -/
theorem leafSweepFold_cap {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (st₀ : SweepSt) (c : LeafSweepCtx)
    {n j : ℕ} (hj : j ≤ n) :
    sweepStB.size ((List.replicate j c).foldl (fun st c => T.leafSweepStep c st) st₀) ≤
      leafSweepCap (ofTable T) * ((prodBitEncoding sweepStB (listBitEncoding leafSweepCtxB)).size
        (st₀, List.replicate n c) + 1) ^ 6 := by
  set s := (prodBitEncoding sweepStB (listBitEncoding leafSweepCtxB)).size (st₀, List.replicate n c) with hsdef
  have hsplit := prodBitEncoding_size sweepStB (listBitEncoding leafSweepCtxB) (st₀, List.replicate n c)
  dsimp only at hsplit
  have hs : sweepStB.size st₀ ≤ s := by omega
  have hcap : s ≤ leafSweepCap (ofTable T) * (s + 1) ^ 6 := by
    have h₁ : s + 1 ≤ (s + 1) ^ 6 := Nat.le_self_pow (by norm_num) _
    have h₂ : 1 ≤ leafSweepCap (ofTable T) := Nat.one_le_iff_ne_zero.mpr (by unfold leafSweepCap; positivity)
    nlinarith
  rcases Nat.eq_zero_or_pos j with rfl | hpos
  · exact hs.trans hcap
  have hc : leafSweepCtxB.size c ≤ s := by
    have hmem : c ∈ List.replicate n c := List.mem_replicate.mpr ⟨by omega, rfl⟩
    have := elementSize_le_listBitEncodingSize leafSweepCtxB hmem
    omega
  have hfit := leafSweepFits_steps T st₀ c hs hc j
  set Q := leafSweepBits (ofTable T) s with hQdef
  have hN : 2 ^ s + 2 * s ≤ 2 ^ Q := by
    have h₁ : 2 ^ s + 2 * s ≤ 2 ^ (s + 2) := by
      have := (Nat.lt_two_pow_self (n := s))
      rw [pow_add]
      omega
    exact h₁.trans (Nat.pow_le_pow_right (by norm_num) (by rw [hQdef]; unfold leafSweepBits; omega))
  refine (hfit.to_fits.size_le hN).trans ?_
  have htail : TailB.size st₀.1.2.2 ≤ s := by
    have := macroState_size_le_core st₀.1.1 st₀.1.2.1 st₀.1.2.2
    rw [sweepSt_size] at hs
    simp only [macroStateBits, TailB, prodBitEncoding_size] at this hs ⊢
    omega
  rw [Nat.size_pow]
  have hZ : leafSweepObjects s + 2 * s + 3 * s + TailB.size st₀.1.2.2 + 1 ≤ 300 * (s + 1) ^ 2 := by
    unfold leafSweepObjects sweepAllowance
    nlinarith
  have hQ : Q + 1 + 1 ≤ (Nat.size (ofTable T).total + 300) * (s + 1) ^ 2 := by
    have h₁ : Nat.size (ofTable T).total ≤ Nat.size (ofTable T).total * (s + 1) ^ 2 :=
      Nat.le_mul_of_pos_right _ (by positivity)
    have h₂ : s + (40 * (2 * s) + 3 * s + 100) * s + 12 * s + 14 ≤ 300 * (s + 1) ^ 2 := by nlinarith
    rw [hQdef, Nat.add_mul]
    unfold leafSweepBits leafSweepObjects sweepAllowance
    omega
  calc 2500 * ((leafSweepObjects s + 2 * s + 3 * s + TailB.size st₀.1.2.2 + 1) *
        (leafSweepObjects s + 2 * s + 3 * s + TailB.size st₀.1.2.2 + 1) * (Q + 1 + 1))
      ≤ 2500 * ((300 * (s + 1) ^ 2) * (300 * (s + 1) ^ 2) *
          ((Nat.size (ofTable T).total + 300) * (s + 1) ^ 2)) := by
        gcongr
    _ = 225000000 * (Nat.size (ofTable T).total + 300) * (s + 1) ^ 6 := by ring
    _ ≤ 10 ^ 9 * (Nat.size (ofTable T).total + 300) * (s + 1) ^ 6 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num))
    _ = leafSweepCap (ofTable T) * (s + 1) ^ 6 := by unfold leafSweepCap; ring

/-- **The sweeps of the black leaf petal as a bounded fold** of their steps. -/
def leafSweepFoldProgram (C : CoreLabels) :
    Program (SweepSt × List LeafSweepCtx) SweepSt (prodBitEncoding sweepStB (listBitEncoding leafSweepCtxB))
      sweepStB :=
  boundedFold sweepStB leafSweepCtxB (leafSweepStepProgram C) sweepReset (leafSweepCap C) 6

/-- Running the program `leafSweepFoldProgram (ofTable T)` on `(st₀, List.replicate n c)` returns
`(List.replicate n c).foldl (fun st c => T.leafSweepStep c st) st₀`. -/
theorem leafSweepFoldProgram_run {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (st₀ : SweepSt) (c : LeafSweepCtx)
    (n : ℕ) : (leafSweepFoldProgram (ofTable T)).run (st₀, List.replicate n c) =
      (List.replicate n c).foldl (fun st c => T.leafSweepStep c st) st₀ := by
  have e : (fun st c => (leafSweepStepProgram (ofTable T)).run (st, c)) = fun st c => T.leafSweepStep c st := by
    funext st c
    exact leafSweepStepProgram_run T st c
  unfold leafSweepFoldProgram
  rw [boundedFold_run]
  · rw [e]
  · intro consumed remaining hsplit
    have hc := eq_replicate_of_append hsplit
    have hlen : consumed.length ≤ n := by
      have := congrArg List.length hsplit
      simp only [List.length_replicate, List.length_append] at this
      omega
    rw [stateAfter, e, hc]
    exact leafSweepFold_cap T st₀ c hlen

end CoreProg

end SymPlGH.Record.Direct
