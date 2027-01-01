module

public import SymPlGH.Even.Direct.Core.CoreSweepFold
public import SymPlGH.Even.Direct.DrawingNumbers
public import SymPlGH.Even.Direct.Replay.ReplayPolynomial
public import SymPlGH.Even.Direct.Replay.ReplaySize
public import SymPlGH.Even.Direct.Core.CoreFuseCaps
public import SymPlGH.Even.Direct.Tag1Record
public import SymPlGH.Even.Direct.Core.CoreFuseLoopProg

/-!
# The cap of the sweep as a fold

Lemma 14.23 (the count) and Lemma 14.34. The fold of the steps of the sweep
(`sweepStepProgram`) is a bounded fold: every state it reaches is at most a polynomial in the length of its input long. A
state of the sweep fits the bounds `B L X N O` (`SweepFits`) when its numbers are at most `B`, the weight of the rest
of the interval at most `L`, the other legs of the endpoints and the ports and recipes of the tracked nodes at most
`X`, its step with two for every leaf to come at most `N`, and its objects with an allowance for every leaf to come at
most `O`. One step keeps this (`SweepFits.step`) when `B` is above the names, labels and lengths the step writes. A
fitting state is at most a multiple of the square of its bounds times the bits of `B` long (`SweepFits.size_le`), and
the input of the fold fits bounds given by its length `s` (`sweepFits_start`, `sweepFits_steps`: `B` of
`sweepBits` bits, quadratic in `s`, and `O` quadratic in `s`). So every state the fold reaches is at most `sweepCap`
times the sixth power of the length of its input (`sweepFold_cap`), and the bounded fold with that cap is the fold of
the steps (`sweepFoldProgram`, `sweepFoldProgram_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

/-- The numbers of an endpoint are at most `B`. -/
def SlideSide.NumbersBelow (B : ℕ) (U : SlideSide) : Prop :=
  ∀ x ∈ U.n :: U.r :: U.ℓ :: U.y₁ :: U.y₂ :: U.bin :: U.bout :: U.others, x ≤ B

namespace SlideSide.NumbersBelow

variable {B : ℕ} {U : SlideSide}

/-- The numbers of a side bounded by `B` give bounds on each of its fields. -/
theorem fields (h : U.NumbersBelow B) : U.n ≤ B ∧ U.r ≤ B ∧ U.ℓ ≤ B ∧ U.y₁ ≤ B ∧ U.y₂ ≤ B ∧ U.bin ≤ B ∧
    U.bout ≤ B ∧ ∀ o ∈ U.others, o ≤ B :=
  ⟨h _ (by simp), h _ (by simp), h _ (by simp), h _ (by simp), h _ (by simp), h _ (by simp), h _ (by simp),
    fun o ho => h o (by simp [ho])⟩

/-- Replacing the first `y`-name of a bounded side by a bounded name keeps it bounded. -/
theorem with_y₁ (h : U.NumbersBelow B) {x : ℕ} (hx : x ≤ B) : ({ U with y₁ := x } : SlideSide).NumbersBelow B := by
  obtain ⟨h₁, h₂, h₃, -, h₅, h₆, h₇, h₈⟩ := h.fields
  intro y hy
  simp only [List.mem_cons] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | hy
  · exact h₁
  · exact h₂
  · exact h₃
  · exact hx
  · exact h₅
  · exact h₆
  · exact h₇
  · exact h₈ y hy

/-- Replacing the second `y`-name of a bounded side by a bounded name keeps it bounded. -/
theorem with_y₂ (h : U.NumbersBelow B) {x : ℕ} (hx : x ≤ B) : ({ U with y₂ := x } : SlideSide).NumbersBelow B := by
  obtain ⟨h₁, h₂, h₃, h₄, -, h₆, h₇, h₈⟩ := h.fields
  intro y hy
  simp only [List.mem_cons] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | hy
  · exact h₁
  · exact h₂
  · exact h₃
  · exact h₄
  · exact hx
  · exact h₆
  · exact h₇
  · exact h₈ y hy

end SlideSide.NumbersBelow

/-- The replay state of a state of the sweep without its strands, probes and nesting record. -/
def SweepSt.core (st : SweepSt) : MacroState := (st.1.1, (st.1.2.1, ([], ([], []))))

/-- The allowance for the growth of the drawing and the record in one step of the sweep. -/
def sweepAllowance (L X : ℕ) : ℕ := 40 * L + X + 100

/-- **A state of the sweep fits the bounds** `B L X N O`: its numbers are at most `B`, the weight of the rest of the
interval is at most `L`, the other legs of the endpoints and the ports and recipes of the tracked nodes at most `X`, its
step and two for every leaf to come at most `N`, and its objects and an allowance for every leaf to come at most `O`;
its strands, probes and nesting record are `tl`. -/
structure SweepFits (B L X N O : ℕ) (tl : List StrandStart × (List Expr × List NestingEntry)) (st : SweepSt) :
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
  othersU : st.2.2.2.1.others.length ≤ X
  othersV : st.2.2.2.2.1.others.length ≤ X
  vxCount : st.2.2.2.2.2.2.1.2.length + st.2.2.2.2.2.2.1.recipeCount ≤ X
  vyCount : st.2.2.2.2.2.2.2.2.length + st.2.2.2.2.2.2.2.recipeCount ≤ X
  steps : st.2.1 + 2 * st.2.2.1.length ≤ N
  count : st.core.objectCount + sweepAllowance L X * st.2.2.1.length ≤ O

/-- The words of a drawing have at most two to the power of its word program letters. -/
theorem macroWord_length_le (m : Macro) (e : ℕ) : (macroWord m e).length ≤ 2 ^ m.1.length := by
  rw [CoreProg.macroWord_length]
  have h := (CoreProg.foldl_lens_le m.1 [] (by simp)).1
  rw [List.length_nil, Nat.zero_add] at h
  exact CoreProg.getD_le_of_forall h _

/-- The objects of a replay state without strands, probes and nesting record grow by the growth of its drawing, the
ports of the new nodes and the size of the new events. -/
theorem objectCount_core_le {m m' : Macro} {ev E : List WiringEvent} {a r w c p : ℕ} (hg : Grows m m' a r w c)
    (hp : portSum m'.2.2 ≤ portSum m.2.2 + p) :
    MacroState.objectCount (m', (ev ++ E, ([], ([], [])))) ≤
      MacroState.objectCount (m, (ev, ([], ([], [])))) + a + r + w + c + p + evSize E := by
  have h₁ := hg.nodes
  have h₂ := hg.ribbons
  have h₃ := hg.words
  have h₄ := hg.recipes
  unfold recipeSum nodeSum at h₄
  unfold portSum nodeSum at hp
  simp only [MacroState.objectCount, MacroState.wiring, MacroState.strands, MacroState.probes, evSize,
    List.length_append, List.map_append, List.sum_append, List.length_nil, List.map_nil, List.sum_nil]
  omega

/-- Renaming a node does not change its recipe count. -/
theorem renameNode_recipeCount (σ : ℕ → ℕ) (v : MacroVertex) : (renameNode σ v).recipeCount = v.recipeCount := rfl

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **One step of the sweep keeps the bounds** when `B` is above the labels, the empty word, the host ribbon read by
`U`, the slots of the steps to come and the lengths of the words the step reads. -/
theorem SweepFits.step {B L X N O : ℕ} {tl : List StrandStart × (List Expr × List NestingEntry)} {st : SweepSt}
    (h : SweepFits B L X N O tl st) (s : Bool) (base e₀ uIn : ℕ) (h5 : 5 ≤ B)
    (hlab : T.L.copy ≤ B ∧ ∀ t, T.strip t ≤ B ∧ T.L.corner t ≤ B) (he₀ : e₀ ≤ B) (huIn : uIn ≤ B)
    (hs : ∀ k' ≤ N, ∀ j ≤ 4 * L + 10, sweepName base k' j ≤ B) (hW : O + 4 * L + 1 ≤ B)
    (hE : 2 ^ (O + 4 * L + 1) * (2 * L + 1) ≤ B) :
    SweepFits B L X N O tl (T.sweepStep (s, base, e₀, uIn) st) := by
  obtain ⟨⟨m, ev, tl'⟩, k, fs, U, V, vIn, vx, vy⟩ := st
  rcases fs with _ | ⟨f, rest⟩
  · exact h
  obtain ⟨hnums, htail, hleaves, hU, hV, hvIn, hvx, hvy, hweight, hoU, hoV, hcx, hcy, hsteps, hcount⟩ := h
  dsimp only [SweepSt.core] at hnums hcount
  dsimp only at htail hleaves hU hV hvIn hvx hvy hweight hoU hoV hcx hcy hsteps hcount
  simp only [List.map_cons, List.sum_cons, List.length_cons] at hweight hsteps hcount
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
  have s₀ := hk 0 (by omega)
  have s₁ := hk 1 (by omega)
  have s₂ := hk 2 (by omega)
  have s₃ := hk 3 (by omega)
  have s₄ := hk 4 (by omega)
  have s₅ := hk 5 (by omega)
  have t₀ := hk₁ 0 (by omega)
  have t₁ := hk₁ 1 (by omega)
  have t₂ := hk₁ 2 (by omega)
  obtain ⟨hUn, hUr, hUℓ, hUy₁, hUy₂, hUbin, hUbout, hUo⟩ := hU.fields
  obtain ⟨hVn, hVr, hVℓ, hVy₁, hVy₂, hVbin, hVbout, hVo⟩ := hV.fields
  have hfin := hf₁.2.2.1
  have hfout := hf₁.2.2.2.1
  have hlinkEnd : linkEnd f.leg f.links ≤ B := linkEnd_le _ _ hf₁.2.1 fun l hl => (hf₁.2.2.2.2 l hl).2.2
  have hstrip := (hlab.2 f.shore).1
  by_cases hsh : f.shore = s
  · -- the slide after the corner of `U`
    simp only [ReplayTable.sweepStep, hsh, ↓reduceIte]
    set mA := T.slideAfterPlane m s f U.ℓ U.n U.r U.y₁ U.y₂ (sweepName base k 0) uIn f.hostIn f.hostOut U.bin U.bout
      (sweepName base k 1) (sweepName base k 2) U.others with hmA
    have hwA : mA.1.length ≤ m.1.length := by
      have := (T.slideAfterPlane_grows m s f U.ℓ U.n U.r U.y₁ U.y₂ (sweepName base k 0) uIn f.hostIn f.hostOut U.bin
        U.bout (sweepName base k 1) (sweepName base k 2) U.others).words
      omega
    have hE₁ := slideEvents_numbersBelow (fun e => (macroWord m e).length) (by omega) hUy₁ s₀
      ((macroWord_length_le m _).trans (hpow _ (by omega)))
    have hE₂ := slideEvents_numbersBelow (fun e => (macroWord mA e).length) (by omega) s₀ s₃
      ((macroWord_length_le mA _).trans (hpow _ (by omega)))
    have hg := T.slideAfterJ_grows m s f U uIn base k e₀
    have hp : portSum (T.slideAfterJ m s f U uIn base k e₀).2.2 ≤
        portSum m.2.2 + (U.others.length + 4 * f.links.length + 27) := by
      unfold ReplayTable.slideAfterJ
      refine (portSum_junctionAfter _ _ _ _ _ _ _ _).trans ?_
      have := T.portSum_slideAfterPlane m s f U.ℓ U.n U.r U.y₁ U.y₂ (sweepName base k 0) uIn f.hostIn f.hostOut U.bin
        U.bout (sweepName base k 1) (sweepName base k 2) U.others
      omega
    refine ⟨?_, htail, fun g hg => hrest g hg, hU.with_y₁ s₀, hV, hvIn, hvx.rename fun e he => swap_le s₁ hUbin he,
      hvy.rename fun e he => swap_le s₁ hUbin he, by dsimp only; omega, hoU, hoV, ?_, ?_, by dsimp only; omega, ?_⟩
    · dsimp only [SweepSt.core]
      unfold ReplayTable.slideAfterJ
      refine ((hnums.slideAfterPlane T hlab hf₁ hfd (fun x hx => ?_) hUo).junctionAfter h5 (fun x hx => ?_)).record
        fun e he => ?_
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        omega
      · rcases List.mem_append.mp he with he | he
        · exact hE₁ e he
        · exact hE₂ e he
    · rw [renameNode_length, renameNode_recipeCount]
      exact hcx
    · rw [renameNode_length, renameNode_recipeCount]
      exact hcy
    · dsimp only [SweepSt.core]
      have hc := objectCount_core_le (ev := ev) (E := slideEvents (fun e => (macroWord m e).length) U.y₁
        (sweepName base k 0) ++ slideEvents (fun e => (macroWord mA e).length) (sweepName base k 0)
          (sweepName base k 3)) hg hp
      rw [evSize_append, evSize_slideEvents, evSize_slideEvents] at hc
      have hΔ : f.links.length + 9 + (f.links.length + 8) + 0 + 5 + (U.others.length + 4 * f.links.length + 27) +
          (3 + 3) ≤ sweepAllowance L X := by
        unfold sweepAllowance
        omega
      omega
  · -- the pass over the rest of the interval and the slide before the corner of `V`
    simp only [ReplayTable.sweepStep, hsh, ↓reduceIte]
    set σ := sweepPassName base k rest with hσdef
    have hσ : ∀ e, σ e ≤ B := sweepPassName_le hs (by omega) (by omega)
    set m₁ := T.passOpt m (!s) σ rest (linkEnd f.leg f.links) f.hostIn vIn f.hostOut (sweepName base k 3)
      (sweepName base k 4) (sweepName base k 5) e₀ with hm₁
    set f' := passedLeaf rest f (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) vIn with hf'def
    set m₂ := T.slideBeforePlane m₁ (!s) f' V.ℓ V.n V.r V.y₁ V.y₂ (sweepName base (k + 1) 0) f'.hostIn vIn uIn V.bin
      V.bout (sweepName base (k + 1) 1) (sweepName base (k + 1) 2) V.others with hm₂
    have hf' : LeafNamesLe B f' := hf₁.passedLeaf rest s₃ s₄ s₅ hvIn
    have hf'in := hf'.2.2.1
    have hlinkEnd' : linkEnd f'.leg f'.links ≤ B := linkEnd_le _ _ hf'.2.1 fun l hl => (hf'.2.2.2.2 l hl).2.2
    have hstrip' := (hlab.2 f'.shore).1
    have hl' : f'.links.length ≤ f.links.length + 1 :=
      length_passLinks_le rest f.links (sweepName base k 3) (sweepName base k 4) (sweepName base k 5)
    have hξ := length_pathCrossings rest
    have hξ' := sum_double_le rest
    have g₁ := T.passOpt_grows m (!s) σ rest (linkEnd f.leg f.links) f.hostIn vIn f.hostOut (sweepName base k 3)
      (sweepName base k 4) (sweepName base k 5) e₀
    have hw₁ : m₁.1.length ≤ m.1.length + 4 * L + 1 := by
      have : m₁.1.length ≤ m.1.length + (4 * (rest.map fun f => f.links.length + 2).sum + 1) := g₁.words
      omega
    have hw₂ : m₂.1.length ≤ m₁.1.length := by
      have := (T.slideBeforePlane_grows m₁ (!s) f' V.ℓ V.n V.r V.y₁ V.y₂ (sweepName base (k + 1) 0) f'.hostIn vIn uIn
        V.bin V.bout (sweepName base (k + 1) 1) (sweepName base (k + 1) 2) V.others).words
      omega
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
    have hE₂ := slideEvents_numbersBelow (fun e => (macroWord m₂ e).length) (by omega) hVy₂ s₀
      ((macroWord_length_le m₂ _).trans (hpow _ (by omega)))
    have hg := g₁.trans (T.slideBeforeJ_grows m₁ s f' V uIn vIn base k e₀)
    have hp : portSum (T.slideBeforeJ m₁ s f' V uIn vIn base k e₀).2.2 ≤
        portSum m.2.2 + (8 * (rest.map fun f => f.links.length + 2).sum + 9 + V.others.length +
          4 * f'.links.length + 27) := by
      unfold ReplayTable.slideBeforeJ
      refine (portSum_junctionAfter _ _ _ _ _ _ _ _).trans ?_
      have := T.portSum_slideBeforePlane m₁ (!s) f' V.ℓ V.n V.r V.y₁ V.y₂ (sweepName base (k + 1) 0) f'.hostIn vIn uIn
        V.bin V.bout (sweepName base (k + 1) 1) (sweepName base (k + 1) 2) V.others
      have : portSum m₁.2.2 ≤ portSum m.2.2 + 8 * (rest.map fun f => f.links.length + 2).sum + 9 :=
        T.portSum_passOpt m (!s) σ rest (linkEnd f.leg f.links) f.hostIn vIn f.hostOut (sweepName base k 3)
          (sweepName base k 4) (sweepName base k 5) e₀
      omega
    have hsum : ((shiftPath f.hostIn f.hostOut (rest.map (renameLeaf σ))).map fun f => f.links.length + 2).sum =
        (rest.map fun f => f.links.length + 2).sum := by
      rw [sum_shiftPath (fun n => n + 2), sum_renameLeaf (fun n => n + 2)]
    have hlen : (shiftPath f.hostIn f.hostOut (rest.map (renameLeaf σ))).length = rest.length := by
      rw [shiftPath_length, List.length_map]
    refine ⟨?_, htail, shiftPath_renameLeaf_numbers hfin hfout hσ hrest, hU, hV.with_y₂ t₀, hf'in,
      hvx.rename fun e he => swap_le t₁ hVbout he, hvy.rename fun e he => swap_le t₁ hVbout he,
      by dsimp only; rw [hsum]; omega, hoU, hoV, ?_, ?_, by dsimp only; rw [hlen]; omega, ?_⟩
    · dsimp only [SweepSt.core]
      unfold ReplayTable.slideBeforeJ
      refine (((hnums.passOpt T h5 hlab (fun x hx => ?_) hrest hσ hWc).slideBeforePlane T hlab hf' hfd
        (fun x hx => ?_) hVo).junctionAfter h5 (fun x hx => ?_)).record fun e he => ?_
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        omega
      · rcases List.mem_append.mp he with he | he
        · rcases List.mem_append.mp he with he | he
          · exact hEp e he
          · exact hE₁ e he
        · exact hE₂ e he
    · rw [renameNode_length, renameNode_recipeCount]
      exact hcx
    · rw [renameNode_length, renameNode_recipeCount]
      exact hcy
    · dsimp only [SweepSt.core]
      have hc := objectCount_core_le (ev := ev) (E := (if rest = [] then [] else passEvents
        (fun e => (macroWord m e).length) (fun j => sweepName base (k + 1) (3 + j)) σ rest (sweepName base k 4)
          (sweepName base k 5)) ++ slideEvents (fun e => (macroWord m₁ e).length) V.y₂ (sweepName base (k + 1) 0) ++
            slideEvents (fun e => (macroWord m₂ e).length) V.y₂ (sweepName base k 0)) hg hp
      have hpe : evSize (if rest = [] then [] else passEvents (fun e => (macroWord m e).length)
          (fun j => sweepName base (k + 1) (3 + j)) σ rest (sweepName base k 4) (sweepName base k 5)) ≤
          20 * (rest.map fun f => f.links.length + 2).sum + 6 := by
        split_ifs
        · simp
        · exact evSize_passEvents _ _ _ _ _ _
      rw [evSize_append, evSize_append, evSize_slideEvents, evSize_slideEvents] at hc
      have hΔ : (rest.map fun f => f.links.length + 2).sum + 4 + f'.links.length + 9 +
          (3 * (rest.map fun f => f.links.length + 2).sum + 4 + (f'.links.length + 8)) +
          (4 * (rest.map fun f => f.links.length + 2).sum + 1 + 0) + (10 + 5) +
          (8 * (rest.map fun f => f.links.length + 2).sum + 9 + V.others.length + 4 * f'.links.length + 27) +
          (20 * (rest.map fun f => f.links.length + 2).sum + 6 + 3 + 3) ≤ sweepAllowance L X := by
        unfold sweepAllowance
        omega
      rw [hlen]
      omega

namespace CoreProg

open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (NB BB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (boundedFold boundedFold_run)
open SymPlGH.Complexity.TM2ThreadedListFold (stateAfter)

/-- The encoding of the strands, probes and nesting record of a replay state. -/
abbrev TailB : BitEncoding (List StrandStart × (List Expr × List NestingEntry)) :=
  prodBitEncoding (listBitEncoding (prodBitEncoding natBitEncoding natBitEncoding))
    (prodBitEncoding (listBitEncoding exprBits) (listBitEncoding (prodBitEncoding natBitEncoding
      (optionBitEncoding (prodBitEncoding natBitEncoding natBitEncoding)))))

/-! ## The length of a fitting state -/

/-- The size of a macro state with a tail is at most the size with an empty tail plus the size of
the tail. -/
theorem macroState_size_le_core (m : Macro) (ev : List WiringEvent)
    (tl : List StrandStart × (List Expr × List NestingEntry)) :
    macroStateBits.size (m, (ev, tl)) ≤ macroStateBits.size (m, (ev, ([], ([], [])))) + TailB.size tl := by
  simp only [macroStateBits, TailB, prodBitEncoding_size]
  omega

/-- A fringe leaf with names at most `B` has size linear in its links and in the size of `B`. -/
theorem leaf_size_le {B : ℕ} {f : FringeLeaf} (hf : LeafNamesLe B f) (hd : f.decoder ≤ B) :
    fLB.size f ≤ 40 * (f.links.length + 1) * (Nat.size B + 1) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hf
  have hl : linksB.size f.links ≤ 2 * (f.links.length * (6 * Nat.size B + 4 + 1) + 1) :=
    listBitEncoding_size_le _ _ _ fun l hl => by
      obtain ⟨a, b, c⟩ := h₅ l hl
      have := nat_size_le_of_le a
      have := nat_size_le_of_le b
      have := nat_size_le_of_le c
      simp only [LinkB, prodBitEncoding_size, boolBitEncoding_size]
      omega
  have := nat_size_le_of_le hd
  have := nat_size_le_of_le h₁
  have := nat_size_le_of_le h₂
  have := nat_size_le_of_le h₃
  have := nat_size_le_of_le h₄
  have e₁ : 40 * (f.links.length + 1) * (Nat.size B + 1) =
      40 * (f.links.length * Nat.size B) + 40 * f.links.length + 40 * Nat.size B + 40 := by ring
  have e₂ : f.links.length * (6 * Nat.size B + 4 + 1) = 6 * (f.links.length * Nat.size B) + 5 * f.links.length := by
    ring
  rw [e₂] at hl
  rw [e₁]
  change fTB.size (fringeTuple f) ≤ _
  simp only [fTB, NB, fringeTuple, prodBitEncoding_size, boolBitEncoding_size]
  omega

/-- A side with numbers at most `B` has size linear in its other ribbons and in the size of `B`. -/
theorem side_size_le {B : ℕ} {U : SlideSide} (hU : U.NumbersBelow B) :
    SideB.size U ≤ 20 * (U.others.length + 1) * (Nat.size B + 1) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := hU.fields
  have ho : nsB.size U.others ≤ 2 * (U.others.length * (Nat.size B + 1) + 1) :=
    listBitEncoding_size_le _ _ _ fun o ho => nat_size_le_of_le (h₈ o ho)
  have := nat_size_le_of_le h₁
  have := nat_size_le_of_le h₂
  have := nat_size_le_of_le h₃
  have := nat_size_le_of_le h₄
  have := nat_size_le_of_le h₅
  have := nat_size_le_of_le h₆
  have := nat_size_le_of_le h₇
  have e₁ : 20 * (U.others.length + 1) * (Nat.size B + 1) =
      20 * (U.others.length * Nat.size B) + 20 * U.others.length + 20 * Nat.size B + 20 := by ring
  have e₂ : U.others.length * (Nat.size B + 1) = U.others.length * Nat.size B + U.others.length := by ring
  rw [e₂] at ho
  rw [e₁]
  change sideTB.size (sideTuple U) ≤ _
  simp only [sideTB, NB, sideTuple, prodBitEncoding_size]
  omega

/-- A node with numbers at most `B` has size linear in its ports and recipe count and in the size of
`B`. -/
theorem macroVertex_size_le {B : ℕ} {v : MacroVertex} (hv : v.NumbersBelow B) :
    macroVertexBits.size v ≤ 30 * (v.2.length + v.recipeCount + 1) * (Nat.size B + 1) := by
  obtain ⟨h₁, h₂, h₃⟩ := hv
  have hp : (listBitEncoding (prodBitEncoding natBitEncoding boolBitEncoding)).size v.2 ≤
      2 * (v.2.length * (2 * Nat.size B + 2 + 1) + 1) :=
    listBitEncoding_size_le _ _ _ fun p hp => by
      have := nat_size_le_of_le (h₃ p hp)
      simp only [prodBitEncoding_size, boolBitEncoding_size]
      omega
  have hs : (sumBitEncoding natBitEncoding exprBits).size v.1 ≤
      2 * (v.recipeCount * (7 * Nat.size B + 4) + 1) + Nat.size B + 1 := by
    unfold MacroVertex.recipeCount
    rcases e : v.1 with l | r
    · rw [sumBitEncoding_size_inl]
      have := nat_size_le_of_le (h₁ l e)
      simp only
      omega
    · rw [sumBitEncoding_size_inr]
      have := expr_size_le r (h₂ r e)
      simp only
      omega
  have e₁ : 30 * (v.2.length + v.recipeCount + 1) * (Nat.size B + 1) = 30 * (v.2.length * Nat.size B) +
      30 * (v.recipeCount * Nat.size B) + 30 * v.2.length + 30 * v.recipeCount + 30 * Nat.size B + 30 := by ring
  have e₂ : v.2.length * (2 * Nat.size B + 2 + 1) = 2 * (v.2.length * Nat.size B) + 3 * v.2.length := by ring
  have e₃ : v.recipeCount * (7 * Nat.size B + 4) = 7 * (v.recipeCount * Nat.size B) + 4 * v.recipeCount := by ring
  rw [e₂] at hp
  rw [e₃] at hs
  rw [e₁]
  simp only [macroVertexBits, prodBitEncoding_size]
  omega

/-- The bit size of a sweep state is the sum of the sizes of its components with framing bits. -/
theorem sweepSt_size (st : SweepSt) : sweepStB.size st = 2 * macroStateBits.size st.1 + 1 +
    (2 * natBitEncoding.size st.2.1 + 1 + (2 * fLsB.size st.2.2.1 + 1 + (2 * SideB.size st.2.2.2.1 + 1 +
      (2 * SideB.size st.2.2.2.2.1 + 1 + (2 * natBitEncoding.size st.2.2.2.2.2.1 + 1 +
        (2 * macroVertexBits.size st.2.2.2.2.2.2.1 + 1 + macroVertexBits.size st.2.2.2.2.2.2.2)))))) := by
  simp only [sweepStB, prodBitEncoding_size]

/-- Products of two numbers at most `Z` are at most `Z * Z`. -/
theorem le_square_mul {Z b x y : ℕ} (hx : x ≤ Z) (hy : y ≤ Z) : x * y * (b + 1) ≤ Z * Z * (b + 1) :=
  Nat.mul_le_mul_right _ (Nat.mul_le_mul hx hy)

/-- **The length of a fitting state of the sweep** is at most a multiple of the square of its bounds and the bits of
`B`. -/
theorem _root_.SymPlGH.Record.Direct.SweepFits.size_le {B L X N O : ℕ}
    {tl : List StrandStart × (List Expr × List NestingEntry)} {st : SweepSt}
    (h : SweepFits B L X N O tl st) (hN : N ≤ B) :
    sweepStB.size st ≤ 2500 * ((O + L + X + TailB.size tl + 1) * (O + L + X + TailB.size tl + 1) *
      (Nat.size B + 1)) := by
  obtain ⟨⟨m, ev, tl'⟩, k, fs, U, V, vIn, vx, vy⟩ := st
  obtain ⟨hnums, htail, hleaves, hU, hV, hvIn, hvx, hvy, hweight, hoU, hoV, hcx, hcy, hsteps, hcount⟩ := h
  dsimp only [SweepSt.core] at hnums hcount
  dsimp only at htail hleaves hU hV hvIn hvx hvy hweight hoU hoV hcx hcy hsteps hcount
  subst htail
  set b := Nat.size B with hb
  set Z := O + L + X + TailB.size tl' + 1 with hZ
  set P := Z * Z * (b + 1) with hP
  have hZ1 : 1 ≤ Z := by omega
  have hZZ : Z ≤ Z * Z := Nat.le_mul_of_pos_left Z (by omega)
  have hZP : Z ≤ P := hZZ.trans (Nat.le_mul_of_pos_right _ (by omega))
  have hbP : b + 1 ≤ P := Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (by omega))
  -- the replay state
  have hMS : macroStateBits.size (m, (ev, tl')) ≤ 1000 * P + TailB.size tl' := by
    refine (macroState_size_le_core m ev tl').trans (Nat.add_le_add_right ?_ _)
    refine (macroState_size_le _ hnums (Nat.zero_le _)).trans ?_
    have hoc : MacroState.objectCount (m, (ev, ([], ([], [])))) + 1 ≤ Z := by omega
    rw [sq, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (le_square_mul hoc hoc)
  -- the step and the host ribbon of `V`
  have hk : natBitEncoding.size k ≤ b := nat_size_le_of_le (by omega)
  have hvIn' : natBitEncoding.size vIn ≤ b := nat_size_le_of_le hvIn
  -- the rest of the interval
  have hlinks : ∀ f ∈ fs, f.links.length ≤ L := fun f hf => by
    have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun f : FringeLeaf => f.links.length + 2) hf)
    omega
  have hfsL : fs.length ≤ L := by
    have : (fs.map fun f => 2).sum ≤ (fs.map fun f => f.links.length + 2).sum :=
      List.sum_le_sum fun f _ => by omega
    simp only [List.map_const', List.sum_replicate, smul_eq_mul] at this
    omega
  have hFL : fLsB.size fs ≤ 84 * P := by
    have h₁ : fLsB.size fs ≤ 2 * (fs.length * (40 * (L + 1) * (b + 1) + 1) + 1) :=
      listBitEncoding_size_le fLB fs (40 * (L + 1) * (b + 1)) fun f hf =>
      (leaf_size_le (hleaves f hf).1 (hleaves f hf).2).trans
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by have := hlinks f hf; omega)))
    have h₂ : fs.length * (40 * (L + 1) * (b + 1) + 1) = 40 * (fs.length * (L + 1) * (b + 1)) + fs.length := by
      ring
    have h₃ := le_square_mul (b := b) (show fs.length ≤ Z by omega) (show L + 1 ≤ Z by omega)
    rw [h₂] at h₁
    omega
  -- the endpoints and the tracked nodes
  have hSU : SideB.size U ≤ 20 * P := (side_size_le hU).trans (by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (le_square_mul (Z := Z) (x := U.others.length + 1) (y := 1) (by omega) hZ1 |>.trans'
      (by rw [Nat.mul_one])))
  have hSV : SideB.size V ≤ 20 * P := (side_size_le hV).trans (by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (le_square_mul (Z := Z) (x := V.others.length + 1) (y := 1) (by omega) hZ1 |>.trans'
      (by rw [Nat.mul_one])))
  have hVx : macroVertexBits.size vx ≤ 30 * P := (macroVertex_size_le hvx).trans (by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (le_square_mul (Z := Z) (x := vx.2.length + vx.recipeCount + 1) (y := 1) (by omega)
      hZ1 |>.trans' (by rw [Nat.mul_one])))
  have hVy : macroVertexBits.size vy ≤ 30 * P := (macroVertex_size_le hvy).trans (by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (le_square_mul (Z := Z) (x := vy.2.length + vy.recipeCount + 1) (y := 1) (by omega)
      hZ1 |>.trans' (by rw [Nat.mul_one])))
  rw [sweepSt_size]
  dsimp only
  omega

/-! ## The bounds of the input of the fold -/

/-- A fringe leaf of size at most `q` has names below `2 ^ q` and at most `q` links. -/
theorem leaf_numbers_of_size {f : FringeLeaf} {q B : ℕ} (h : fLB.size f ≤ q) (hB : 2 ^ q ≤ B) :
    (LeafNamesLe B f ∧ f.decoder ≤ B) ∧ f.links.length ≤ q := by
  have hle : ∀ x, natBitEncoding.size x ≤ q → x ≤ B := fun x hx => (lt_two_pow_of_size_le hx).le.trans hB
  have hlen : f.links.length ≤ linksB.size f.links := length_le_listBitEncodingSize LinkB f.links
  change fTB.size (fringeTuple f) ≤ q at h
  simp only [fTB, NB, fringeTuple, prodBitEncoding_size, boolBitEncoding_size] at h
  refine ⟨⟨⟨hle _ (by omega), hle _ (by omega), hle _ (by omega), hle _ (by omega), fun l hl => ?_⟩,
    hle _ (by omega)⟩, by omega⟩
  have hl' : LinkB.size l ≤ linksB.size f.links := elementSize_le_listBitEncodingSize LinkB hl
  simp only [LinkB, prodBitEncoding_size, boolBitEncoding_size] at hl'
  exact ⟨hle _ (by omega), hle _ (by omega), hle _ (by omega)⟩

/-- A side of size at most `q` has numbers below `2 ^ q` and at most `q` other ribbons. -/
theorem side_numbers_of_size {U : SlideSide} {q B : ℕ} (h : SideB.size U ≤ q) (hB : 2 ^ q ≤ B) :
    U.NumbersBelow B ∧ U.others.length ≤ q := by
  have hle : ∀ x, natBitEncoding.size x ≤ q → x ≤ B := fun x hx => (lt_two_pow_of_size_le hx).le.trans hB
  have ho : ∀ o ∈ U.others, natBitEncoding.size o ≤ nsB.size U.others := fun o ho =>
    elementSize_le_listBitEncodingSize NB ho
  have hlen : U.others.length ≤ nsB.size U.others := length_le_listBitEncodingSize NB U.others
  change sideTB.size (sideTuple U) ≤ q at h
  simp only [sideTB, NB, sideTuple, prodBitEncoding_size] at h
  refine ⟨fun x hx => ?_, by omega⟩
  simp only [List.mem_cons] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | hx
  · exact hle _ (by omega)
  · exact hle _ (by omega)
  · exact hle _ (by omega)
  · exact hle _ (by omega)
  · exact hle _ (by omega)
  · exact hle _ (by omega)
  · exact hle _ (by omega)
  · exact hle _ ((ho x hx).trans (by omega))

/-- A node of size at most `q` has numbers below `2 ^ q` and at most `q` ports and recipe nodes. -/
theorem macroVertex_numbers_of_size {v : MacroVertex} {q B : ℕ} (h : macroVertexBits.size v ≤ q) (hB : 2 ^ q ≤ B) :
    v.NumbersBelow B ∧ v.2.length + v.recipeCount ≤ q := by
  have hle : ∀ x, natBitEncoding.size x ≤ q → x ≤ B := fun x hx => (lt_two_pow_of_size_le hx).le.trans hB
  have hsz : 2 * (sumBitEncoding natBitEncoding exprBits).size v.1 + 1 +
      (listBitEncoding (prodBitEncoding natBitEncoding boolBitEncoding)).size v.2 ≤ q := by
    rw [← prodBitEncoding_size]
    exact h
  have hlen := length_le_listBitEncodingSize (prodBitEncoding natBitEncoding boolBitEncoding) v.2
  refine ⟨⟨fun l hl => ?_, fun e he => ?_, fun p hp => ?_⟩, ?_⟩
  · rw [hl, sumBitEncoding_size_inl] at hsz
    exact hle _ (by omega)
  · rw [he, sumBitEncoding_size_inr] at hsz
    intro t ht
    have := expr_nums_of_size (m := q) (by omega) t ht
    exact ⟨this.1.trans hB, this.2.1.trans hB, this.2.2.1.trans hB, this.2.2.2.trans hB⟩
  · have := elementSize_le_listBitEncodingSize (prodBitEncoding natBitEncoding boolBitEncoding) hp
    exact (port_lt_of_size (m := q) (this.trans (by omega))).le.trans hB
  · unfold MacroVertex.recipeCount
    rcases e : v.1 with l | r
    · rw [e, sumBitEncoding_size_inl] at hsz
      simp only
      omega
    · rw [e, sumBitEncoding_size_inr] at hsz
      have := nodeCount_le_size r
      simp only
      omega

/-- A macro state of size at most `q` has numbers below `2 ^ q`. -/
theorem core_numbers_of_size {m : Macro} {ev : List WiringEvent} {tl : List StrandStart × (List Expr ×
    List NestingEntry)} {q B : ℕ} (h : macroStateBits.size (m, (ev, tl)) ≤ q) (hB : 2 ^ q ≤ B) :
    MacroState.NumbersBelow B (m, (ev, ([], ([], [])))) := by
  have hle : ∀ x, natBitEncoding.size x ≤ q → x ≤ B := fun x hx => (lt_two_pow_of_size_le hx).le.trans hB
  simp only [macroStateBits, macroBits, prodBitEncoding_size] at h
  refine ⟨fun nd hnd => ?_, fun r hr => ?_, fun v hv => ?_, fun e he => ?_, fun _ h' => absurd h' List.not_mem_nil,
    fun _ h' => absurd h' List.not_mem_nil, fun _ h' => absurd h' List.not_mem_nil⟩
  · have hs : wordNodeBits.size nd ≤ (listBitEncoding wordNodeBits).size m.1 := elementSize_le_listBitEncodingSize _ hnd
    change (prodBitEncoding natBitEncoding (prodBitEncoding natBitEncoding natBitEncoding)).size (wordNodeCode nd) ≤
      _ at hs
    simp only [prodBitEncoding_size] at hs
    exact ⟨hle _ (by omega), hle _ (by omega), hle _ (by omega)⟩
  · have hs : (prodBitEncoding natBitEncoding natBitEncoding).size r ≤
        (listBitEncoding (prodBitEncoding natBitEncoding natBitEncoding)).size m.2.1 :=
      elementSize_le_listBitEncodingSize _ hr
    rw [prodBitEncoding_size] at hs
    exact ⟨hle _ (by omega), hle _ (by omega)⟩
  · have hs : macroVertexBits.size v ≤ (listBitEncoding macroVertexBits).size m.2.2 :=
      elementSize_le_listBitEncodingSize _ hv
    exact (macroVertex_numbers_of_size (q := q) (by omega) hB).1
  · have hs : wiringEventBits.size e ≤ (listBitEncoding wiringEventBits).size ev :=
      elementSize_le_listBitEncodingSize _ he
    rw [show wiringEventBits.size e = _ from prodBitEncoding_size _ _ e] at hs
    refine ⟨hle _ (by omega), fun iv hiv => ?_⟩
    have h₂ : (prodBitEncoding natBitEncoding (prodBitEncoding natBitEncoding natBitEncoding)).size iv ≤
        (listBitEncoding (prodBitEncoding natBitEncoding (prodBitEncoding natBitEncoding natBitEncoding))).size e.2 :=
      elementSize_le_listBitEncodingSize _ hiv
    simp only [prodBitEncoding_size] at h₂
    exact ⟨hle _ (by omega), hle _ (by omega), hle _ (by omega)⟩

/-- The objects of a bound for the steps of the sweep on an input of length `s`. -/
def sweepObjects (s : ℕ) : ℕ := s + sweepAllowance (2 * s) s * s

/-- **The input of the fold fits the bounds** given by its length. -/
theorem sweepFits_start (st₀ : SweepSt) {s B : ℕ} (hs : sweepStB.size st₀ ≤ s) (hB : 2 ^ s ≤ B) :
    SweepFits B (2 * s) s (2 ^ s + 2 * s) (sweepObjects s) st₀.1.2.2 st₀ := by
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
    (lt_two_pow_of_size_le hvIn).le.trans hB, hx.1, hy.1, hw, hU.2, hV.2, hx.2, hy.2, ?_, ?_⟩
  · dsimp only
    omega
  · dsimp only [SweepSt.core, sweepObjects]
    have : sweepAllowance (2 * s) s * fs.length ≤ sweepAllowance (2 * s) s * s :=
      Nat.mul_le_mul_left _ (by omega)
    omega

/-- The sum of the labels of the core tables. -/
def CoreLabels.total (C : CoreLabels) : ℕ := C.cornerP + C.cornerQ + C.copy + C.stripF + C.stripT

/-- The copy, strip and corner labels are at most the total of the table reader. -/
theorem labels_le_total {K : Type} [Field K] [StarRing K] (T : ReplayTable K) :
    T.L.copy ≤ (ofTable T).total ∧ ∀ t, T.strip t ≤ (ofTable T).total ∧ T.L.corner t ≤ (ofTable T).total := by
  refine ⟨by simp only [CoreLabels.total, ofTable]; omega, fun t => ⟨?_, ?_⟩⟩
  · rw [← ofTable_strip]
    cases t <;> simp only [CoreLabels.strip, CoreLabels.total, ofTable, Bool.false_eq_true, ↓reduceIte] <;> omega
  · rw [← ofTable_corner]
    cases t <;> simp only [CoreLabels.corner, CoreLabels.total, ofTable, Bool.false_eq_true, ↓reduceIte] <;> omega

/-- The bits of the bound on the numbers of the sweep on an input of length `s`. -/
def sweepBits (C : CoreLabels) (s : ℕ) : ℕ := sweepObjects s + 12 * s + Nat.size C.total + 12

/-- The sweep names used by a sweep of bounded length are at most `2 ^ sweepBits C s`. -/
theorem sweepNames_le (C : CoreLabels) {s base : ℕ} (hb : base < 2 ^ s) :
    ∀ k' ≤ 2 ^ s + 2 * s, ∀ j ≤ 4 * (2 * s) + 10, sweepName base k' j ≤ 2 ^ sweepBits C s := by
  intro k' hk' j hj
  have hA : s < 2 ^ s := Nat.lt_two_pow_self
  have hmax : max k' j + 1 ≤ 16 * 2 ^ s := by
    have := max_le (show k' ≤ 16 * 2 ^ s - 1 by omega) (show j ≤ 16 * 2 ^ s - 1 by omega)
    omega
  have hpair := Nat.pair_lt_max_add_one_sq k' j
  have hsq : (max k' j + 1) ^ 2 ≤ (16 * 2 ^ s) ^ 2 := Nat.pow_le_pow_left hmax 2
  have hQ : 2 ^ (2 * s + 10) ≤ 2 ^ sweepBits C s :=
    Nat.pow_le_pow_right (by norm_num) (by unfold sweepBits sweepObjects; omega)
  have e₁ : (2 : ℕ) ^ (2 * s + 10) = 1024 * (2 ^ s * 2 ^ s) := by
    rw [show 2 * s + 10 = s + s + 10 by ring, pow_add, pow_add]
    ring
  have e₂ : (16 * 2 ^ s) ^ 2 = 256 * (2 ^ s * 2 ^ s) := by ring
  have hAA : 2 ^ s ≤ 2 ^ s * 2 ^ s := Nat.le_mul_self _
  unfold sweepName
  omega

/-- **The steps of the fold keep the bounds given by the length of its input.** -/
theorem sweepFits_steps {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (st₀ : SweepSt) (c : SweepCtx) {s : ℕ}
    (hs : sweepStB.size st₀ ≤ s) (hc : sweepCtxB.size c ≤ s) : ∀ j : ℕ,
    SweepFits (2 ^ sweepBits (ofTable T) s) (2 * s) s (2 ^ s + 2 * s) (sweepObjects s) st₀.1.2.2
      ((List.replicate j c).foldl (fun st c => T.sweepStep c st) st₀)
  | 0 => sweepFits_start st₀ hs (Nat.pow_le_pow_right (by norm_num) (by unfold sweepBits sweepObjects; omega))
  | j + 1 => by
      rw [List.replicate_succ', List.foldl_append, List.foldl_cons, List.foldl_nil]
      obtain ⟨sh, base, e₀, uIn⟩ := c
      have hc' := hc
      simp only [sweepCtxB, NB, BB, prodBitEncoding_size, boolBitEncoding_size] at hc'
      have hQ : ∀ a ≤ sweepBits (ofTable T) s, 2 ^ a ≤ 2 ^ sweepBits (ofTable T) s := fun a ha =>
        Nat.pow_le_pow_right (by norm_num) ha
      have hsQ := hQ s (by unfold sweepBits sweepObjects; omega)
      have hlab := labels_le_total T
      have htot := (Nat.lt_size_self (ofTable T).total).le.trans (hQ _ (by unfold sweepBits; omega))
      refine (sweepFits_steps T st₀ _ hs hc j).step T sh base e₀ uIn
        ((show 5 ≤ 2 ^ 3 by norm_num).trans (hQ 3 (by unfold sweepBits; omega)))
        ⟨hlab.1.trans htot, fun t => ⟨(hlab.2 t).1.trans htot, (hlab.2 t).2.trans htot⟩⟩
        ((lt_two_pow_of_size_le (by omega)).le.trans hsQ) ((lt_two_pow_of_size_le (by omega)).le.trans hsQ)
        (sweepNames_le _ (lt_two_pow_of_size_le (by omega))) ?_ ?_
      · exact (Nat.lt_two_pow_self).le.trans (hQ _ (by unfold sweepBits; omega))
      · have h₁ : 2 * (2 * s) + 1 ≤ 2 ^ (4 * s + 1) := by
          have := (Nat.lt_two_pow_self (n := 4 * s + 1)).le
          omega
        calc 2 ^ (sweepObjects s + 4 * (2 * s) + 1) * (2 * (2 * s) + 1)
            ≤ 2 ^ (sweepObjects s + 4 * (2 * s) + 1) * 2 ^ (4 * s + 1) := Nat.mul_le_mul_left _ h₁
          _ = 2 ^ (sweepObjects s + 12 * s + 2) := by rw [← pow_add]; ring_nf
          _ ≤ 2 ^ sweepBits (ofTable T) s := hQ _ (by unfold sweepBits; omega)

/-- The cap of the fold of the sweep. -/
def sweepCap (C : CoreLabels) : ℕ := 10 ^ 8 * (Nat.size C.total + 210)

/-- **The fold of the sweep reaches only states of polynomial length**: every state after `j ≤ n` steps is at most
`sweepCap` times the sixth power of the length of the input. -/
theorem sweepFold_cap {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (st₀ : SweepSt) (c : SweepCtx)
    {n j : ℕ} (hj : j ≤ n) :
    sweepStB.size ((List.replicate j c).foldl (fun st c => T.sweepStep c st) st₀) ≤
      sweepCap (ofTable T) * ((prodBitEncoding sweepStB (listBitEncoding sweepCtxB)).size
        (st₀, List.replicate n c) + 1) ^ 6 := by
  set s := (prodBitEncoding sweepStB (listBitEncoding sweepCtxB)).size (st₀, List.replicate n c) with hsdef
  have hsplit := prodBitEncoding_size sweepStB (listBitEncoding sweepCtxB) (st₀, List.replicate n c)
  dsimp only at hsplit
  have hs : sweepStB.size st₀ ≤ s := by omega
  have hcap : s ≤ sweepCap (ofTable T) * (s + 1) ^ 6 := by
    have h₁ : s + 1 ≤ (s + 1) ^ 6 := Nat.le_self_pow (by norm_num) _
    have h₂ : 1 ≤ sweepCap (ofTable T) := Nat.one_le_iff_ne_zero.mpr (by unfold sweepCap; positivity)
    nlinarith
  rcases Nat.eq_zero_or_pos j with rfl | hpos
  · exact hs.trans hcap
  have hc : sweepCtxB.size c ≤ s := by
    have hmem : c ∈ List.replicate n c := List.mem_replicate.mpr ⟨by omega, rfl⟩
    have := elementSize_le_listBitEncodingSize sweepCtxB hmem
    omega
  have hfit := sweepFits_steps T st₀ c hs hc j
  set Q := sweepBits (ofTable T) s with hQdef
  have hN : 2 ^ s + 2 * s ≤ 2 ^ Q := by
    have h₁ : 2 ^ s + 2 * s ≤ 2 ^ (s + 2) := by
      have := (Nat.lt_two_pow_self (n := s))
      rw [pow_add]
      omega
    exact h₁.trans (Nat.pow_le_pow_right (by norm_num) (by rw [hQdef]; unfold sweepBits; omega))
  refine (hfit.size_le hN).trans ?_
  have htail : TailB.size st₀.1.2.2 ≤ s := by
    have := macroState_size_le_core st₀.1.1 st₀.1.2.1 st₀.1.2.2
    rw [sweepSt_size] at hs
    simp only [macroStateBits, TailB, prodBitEncoding_size] at this hs ⊢
    omega
  rw [Nat.size_pow]
  have hZ : sweepObjects s + 2 * s + s + TailB.size st₀.1.2.2 + 1 ≤ 200 * (s + 1) ^ 2 := by
    unfold sweepObjects sweepAllowance
    nlinarith
  have hQ : Q + 1 + 1 ≤ (Nat.size (ofTable T).total + 210) * (s + 1) ^ 2 := by
    have h₁ : Nat.size (ofTable T).total ≤ Nat.size (ofTable T).total * (s + 1) ^ 2 :=
      Nat.le_mul_of_pos_right _ (by positivity)
    have h₂ : s + (40 * (2 * s) + s + 100) * s + 12 * s + 14 ≤ 210 * (s + 1) ^ 2 := by nlinarith
    rw [hQdef, Nat.add_mul]
    unfold sweepBits sweepObjects sweepAllowance
    omega
  calc 2500 * ((sweepObjects s + 2 * s + s + TailB.size st₀.1.2.2 + 1) *
        (sweepObjects s + 2 * s + s + TailB.size st₀.1.2.2 + 1) * (Q + 1 + 1))
      ≤ 2500 * ((200 * (s + 1) ^ 2) * (200 * (s + 1) ^ 2) * ((Nat.size (ofTable T).total + 210) * (s + 1) ^ 2)) := by
        gcongr
    _ = sweepCap (ofTable T) * (s + 1) ^ 6 := by unfold sweepCap; ring

/-- A state of the sweep for the reset of its fold. -/
def sweepReset : SweepSt :=
  ((([], ([], [])), ([], ([], ([], [])))), (0, ([], (⟨0, 0, 0, 0, 0, 0, 0, []⟩, (⟨0, 0, 0, 0, 0, 0, 0, []⟩,
    (0, ((Sum.inl 0, []), (Sum.inl 0, []))))))))

/-- **The sweep as a bounded fold** of its steps. -/
def sweepFoldProgram (C : CoreLabels) :
    Program (SweepSt × List SweepCtx) SweepSt (prodBitEncoding sweepStB (listBitEncoding sweepCtxB)) sweepStB :=
  boundedFold sweepStB sweepCtxB (sweepStepProgram C) sweepReset (sweepCap C) 6

/-- Running the program `sweepFoldProgram (ofTable T)` on `(st₀, List.replicate n c)` returns
`(List.replicate n c).foldl (fun st c => T.sweepStep c st) st₀`. -/
theorem sweepFoldProgram_run {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (st₀ : SweepSt) (c : SweepCtx) (n : ℕ) :
    (sweepFoldProgram (ofTable T)).run (st₀, List.replicate n c) =
      (List.replicate n c).foldl (fun st c => T.sweepStep c st) st₀ := by
  have e : (fun st c => (sweepStepProgram (ofTable T)).run (st, c)) = fun st c => T.sweepStep c st := by
    funext st c
    exact sweepStepProgram_run T st c
  unfold sweepFoldProgram
  rw [boundedFold_run]
  · rw [e]
  · intro consumed remaining hsplit
    have hc := eq_replicate_of_append hsplit
    have hlen : consumed.length ≤ n := by
      have := congrArg List.length hsplit
      simp only [List.length_replicate, List.length_append] at this
      omega
    rw [stateAfter, e, hc]
    exact sweepFold_cap T st₀ c hlen

end CoreProg

end SymPlGH.Record.Direct
