module

public import SymPlGH.Even.Direct.Core.CoreSweepFold
public import SymPlGH.Even.Direct.Leaf.LeafDigonEvents

/-!
# The sweeps of the black leaf petal as a fold

Lemmas 14.9, 14.11 and 14.23. The sweep of the black leaf petal
(`ReplayTable.sweep2`, a hub of degree at least three) and that of the digon (`ReplayTable.sweepT`, a hub of degree two)
are one fold on the states of the sweep of tag 1 (`SweepSt`), one step per leaf of the interval
(`ReplayTable.leafSweepStep`). Its constants are those of a sweep and whether the hub has degree two
(`LeafSweepCtx`). An endpoint of degree two is kept as an endpoint of a slide without bare corner
(`GraftSide.toSlide`, `SlideSide.toGraft`). A leaf of the shore of the hub slides after the corner of `U` at a hub of
degree at least three, and is grafted after it at a hub of degree two; a leaf of the other shore passes the rest of the
interval and is grafted before the corner of `V`. The slides rename the tracked nodes, the grafts rename nothing. Folded
over as many steps as the interval has leaves, the fold computes the sweep, its events, its endpoints and the renaming
of the tracked nodes (`leafSweepStep_foldl_hub`, `leafSweepStep_foldl_digon`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.ReplayTable

/-- The constants of a sweep of the black leaf petal: whether the hub has degree two, and the constants of a sweep. -/
abbrev LeafSweepCtx := Bool × SweepCtx

/-- An endpoint of degree two as an endpoint of a slide, without bare corner. -/
def GraftSide.toSlide (V : GraftSide) : SlideSide := ⟨V.n, 0, V.ℓ, V.y₁, V.y₂, 0, 0, V.others⟩

/-- The endpoint of degree two of an endpoint of a slide. -/
def SlideSide.toGraft (U : SlideSide) : GraftSide := ⟨U.n, U.ℓ, U.y₁, U.y₂, U.others⟩

/-- Converting a graft side to a slide side and back gives it back. -/
@[simp] theorem GraftSide.toSlide_toGraft (V : GraftSide) : V.toSlide.toGraft = V := rfl

/-- Renaming twice is renaming by the composite. -/
theorem renameNode_swap_comp (σ τ : ℕ → ℕ) (v : MacroVertex) :
    renameNode σ (renameNode τ v) = renameNode (fun x => σ (τ x)) v := by
  simp [renameNode, List.map_map, Function.comp_def]

/-- Renaming by the identity leaves a node unchanged. -/
theorem renameNode_self (v : MacroVertex) : renameNode (fun x => x) v = v := by
  simp [renameNode]

/-- The end of the sweep of the black leaf petal over no leaves is the two sides and the input. -/
theorem sweepEnd2_nil (s : Bool) (base : ℕ) : ∀ (n k : ℕ) (U : SlideSide) (V : GraftSide) (vIn : ℕ),
    sweepEnd2 s base n k [] U V vIn = (U, V, vIn)
  | 0, _, _, _, _ => rfl
  | _ + 1, _, _, _, _ => rfl

/-- The end of the sweep of the digon over no leaves is the two sides and the input. -/
theorem sweepEndT_nil (s : Bool) (base : ℕ) : ∀ (n k : ℕ) (U V : GraftSide) (uOut vIn : ℕ),
    sweepEndT s base n k [] U V uOut vIn = (U, V, vIn)
  | 0, _, _, _, _, _ => rfl
  | _ + 1, _, _, _, _, _ => rfl

/-- The tracked name of the sweep over no leaves is the identity. -/
theorem sweepTrackName2_nil (s : Bool) (base : ℕ) : ∀ (n k : ℕ) (U : SlideSide) (V : GraftSide),
    sweepTrackName2 s base n k [] U V = fun x => x
  | 0, _, _, _ => rfl
  | _ + 1, _, _, _ => rfl

/-- The tracked name of the sweep after zero steps is the identity. -/
theorem sweepTrackName2_zero (s : Bool) (base k : ℕ) (fs : List FringeLeaf) (U : SlideSide) (V : GraftSide) :
    sweepTrackName2 s base 0 k fs U V = fun x => x := rfl

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- The sweep of the black leaf petal over no leaves leaves the drawing unchanged. -/
theorem sweep2_nil (s : Bool) (base e₀ : ℕ) : ∀ (n k : ℕ) (m : Macro) (U : SlideSide) (V : GraftSide) (uIn vIn : ℕ),
    T.sweep2 s base e₀ n k [] m U V uIn vIn = m
  | 0, _, _, _, _, _, _ => rfl
  | _ + 1, _, _, _, _, _, _ => rfl

/-- The sweep of the digon over no leaves leaves the drawing unchanged. -/
theorem sweepT_nil (s : Bool) (base e₀ : ℕ) : ∀ (n k : ℕ) (m : Macro) (U V : GraftSide) (uIn vIn : ℕ),
    T.sweepT s base e₀ n k [] m U V uIn vIn = m
  | 0, _, _, _, _, _, _ => rfl
  | _ + 1, _, _, _, _, _, _ => rfl

/-- **One step of the sweep of the black leaf petal** on the state of a sweep: a leaf of the shore of the hub slides
after the corner of `U` (a hub of degree at least three) or is grafted after it (a hub of degree two); a leaf of the
other shore passes the rest of the interval and is grafted before the corner of `V`. The endpoint `V`, and `U` at a hub
of degree two, are kept as endpoints of a slide (`GraftSide.toSlide`); the slides rename the tracked nodes. -/
def leafSweepStep (c : LeafSweepCtx) (st : SweepSt) : SweepSt :=
  match st.2.2.1 with
  | [] => st
  | f :: rest =>
    let s := c.2.1
    let base := c.2.2.1
    let e₀ := c.2.2.2.1
    let uIn := c.2.2.2.2
    let m := st.1.1
    let k := st.2.1
    let U := st.2.2.2.1
    let V := st.2.2.2.2.1.toGraft
    let vIn := st.2.2.2.2.2.1
    if f.shore = s then
      if c.1 then
        let Ug := U.toGraft
        ((T.graftAfter m s f Ug.ℓ Ug.n Ug.y₁ Ug.y₂ (sweepName base k 0) uIn f.hostIn f.hostOut (sweepName base k 1)
            Ug.others, (st.1.2.1 ++ slideEvents (fun e => (macroWord m e).length) Ug.y₁ (sweepName base k 0),
              st.1.2.2)),
          (k + 1, (rest, (({ Ug with y₁ := sweepName base k 0, others := sweepName base k 1 :: Ug.others } :
            GraftSide).toSlide, (st.2.2.2.2.1, (vIn, st.2.2.2.2.2.2))))))
      else
        let m' := T.slideAfterPlane m s f U.ℓ U.n U.r U.y₁ U.y₂ (sweepName base k 0) uIn f.hostIn f.hostOut U.bin
          U.bout (sweepName base k 1) (sweepName base k 2) U.others
        ((T.slideAfterJ m s f U uIn base k e₀, (st.1.2.1 ++ (slideEvents (fun e => (macroWord m e).length) U.y₁
            (sweepName base k 0) ++ slideEvents (fun e => (macroWord m' e).length) (sweepName base k 0)
              (sweepName base k 3)), st.1.2.2)),
          (k + 1, (rest, ({ U with y₁ := sweepName base k 0 }, (st.2.2.2.2.1, (vIn,
            (renameNode (Equiv.swap (sweepName base k 1) U.bin) st.2.2.2.2.2.2.1,
              renameNode (Equiv.swap (sweepName base k 1) U.bin) st.2.2.2.2.2.2.2)))))))
    else
      let σ := sweepPassName base k rest
      let m₁ := T.passOpt m (!s) σ rest (linkEnd f.leg f.links) f.hostIn vIn f.hostOut (sweepName base k 3)
        (sweepName base k 4) (sweepName base k 5) e₀
      let f' := passedLeaf rest f (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) vIn
      ((T.graftBefore m₁ (!s) f' V.ℓ V.n V.y₁ V.y₂ (sweepName base (k+1) 0) f'.hostIn vIn uIn
          (sweepName base (k+1) 1) V.others, (st.1.2.1 ++ ((if rest = [] then [] else
            passEvents (fun e => (macroWord m e).length) (fun j => sweepName base (k+1) (3 + j)) σ rest
              (sweepName base k 4) (sweepName base k 5)) ++
            slideEvents (fun e => (macroWord m₁ e).length) V.y₂ (sweepName base (k+1) 0)), st.1.2.2)),
        (k + 2, (shiftPath f.hostIn f.hostOut (rest.map (renameLeaf σ)), (U,
          (({ V with y₂ := sweepName base (k+1) 0, others := V.others ++ [sweepName base (k+1) 1] } :
            GraftSide).toSlide, (f'.hostIn, st.2.2.2.2.2.2))))))

/-- **The fold of the steps of the sweep at a hub of degree at least three** computes the sweep, its events, its
endpoints and the renaming of the tracked nodes. -/
theorem leafSweepStep_foldl_hub (c : SweepCtx) : ∀ (n : ℕ) (m : Macro) (ev : List WiringEvent)
    (tail : List StrandStart × (List Expr × List NestingEntry)) (k : ℕ) (fs : List FringeLeaf) (U : SlideSide)
    (V : GraftSide) (vIn : ℕ) (vx vy : MacroVertex),
    let st' := (List.replicate n (false, c)).foldl (fun st c => T.leafSweepStep c st)
      ((m, (ev, tail)), (k, (fs, (U, (V.toSlide, (vIn, (vx, vy)))))))
    st'.1.1 = T.sweep2 c.1 c.2.1 c.2.2.1 n k fs m U V c.2.2.2 vIn ∧
      st'.1.2.1 = ev ++ T.sweepEvents2 c.1 c.2.1 c.2.2.1 n k fs m U V c.2.2.2 vIn ∧
      (st'.2.2.2.1, st'.2.2.2.2.1.toGraft, st'.2.2.2.2.2.1) = sweepEnd2 c.1 c.2.1 n k fs U V vIn ∧
      st'.2.2.2.2.2.2.1 = renameNode (sweepTrackName2 c.1 c.2.1 n k fs U V) vx ∧
      st'.2.2.2.2.2.2.2 = renameNode (sweepTrackName2 c.1 c.2.1 n k fs U V) vy := by
  intro n
  induction n with
  | zero =>
      intro m ev tail k fs U V vIn vx vy
      simp only [List.replicate_zero, List.foldl_nil, sweep2, sweepEvents2, sweepEnd2, sweepTrackName2_zero,
        renameNode_self, List.append_nil, GraftSide.toSlide_toGraft, and_self]
  | succ n ih =>
      intro m ev tail k fs U V vIn vx vy
      rw [List.replicate_succ, List.foldl_cons]
      rcases fs with _ | ⟨f, rest⟩
      · have hst : T.leafSweepStep (false, c) ((m, (ev, tail)), (k, ([], (U, (V.toSlide, (vIn, (vx, vy))))))) =
            ((m, (ev, tail)), (k, ([], (U, (V.toSlide, (vIn, (vx, vy))))))) := rfl
        rw [hst]
        obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := ih m ev tail k [] U V vIn vx vy
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [h₁, sweep2_nil, sweep2_nil]
        · rw [h₂, sweepEvents2_nil, sweepEvents2_nil]
        · rw [h₃, sweepEnd2_nil, sweepEnd2_nil]
        · rw [h₄, sweepTrackName2_nil, sweepTrackName2_nil]
        · rw [h₅, sweepTrackName2_nil, sweepTrackName2_nil]
      · by_cases hf : f.shore = c.1
        · obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := ih _ _ tail (k + 1) rest { U with y₁ := sweepName c.2.1 k 0 } V vIn
            (renameNode (Equiv.swap (sweepName c.2.1 k 1) U.bin) vx)
            (renameNode (Equiv.swap (sweepName c.2.1 k 1) U.bin) vy)
          simp only [leafSweepStep, hf, ↓reduceIte, Bool.false_eq_true] at h₁ h₂ h₃ h₄ h₅ ⊢
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · rw [h₁]
            simp only [sweep2, hf, ↓reduceIte]
          · rw [h₂]
            simp only [sweepEvents2, hf, ↓reduceIte, List.append_assoc]
          · rw [h₃]
            simp only [sweepEnd2, hf, ↓reduceIte]
          · rw [h₄, renameNode_swap_comp]
            simp only [sweepTrackName2, hf, ↓reduceIte]
          · rw [h₅, renameNode_swap_comp]
            simp only [sweepTrackName2, hf, ↓reduceIte]
        · obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := ih _ _ tail (k + 2)
            (shiftPath f.hostIn f.hostOut (rest.map (renameLeaf (sweepPassName c.2.1 k rest)))) U
            { V with y₂ := sweepName c.2.1 (k+1) 0, others := V.others ++ [sweepName c.2.1 (k+1) 1] }
            (passedLeaf rest f (sweepName c.2.1 k 3) (sweepName c.2.1 k 4) (sweepName c.2.1 k 5) vIn).hostIn vx vy
          simp only [leafSweepStep, hf, ↓reduceIte, GraftSide.toSlide_toGraft] at h₁ h₂ h₃ h₄ h₅ ⊢
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · rw [h₁]
            simp only [sweep2, hf, ↓reduceIte]
          · rw [h₂]
            simp only [sweepEvents2, hf, ↓reduceIte, List.append_assoc]
          · rw [h₃]
            simp only [sweepEnd2, hf, ↓reduceIte]
          · rw [h₄]
            simp only [sweepTrackName2, hf, ↓reduceIte]
          · rw [h₅]
            simp only [sweepTrackName2, hf, ↓reduceIte]

/-- **The fold of the steps of the sweep at a hub of degree two** computes the sweep of the digon, its events and its
endpoints, and keeps the tracked nodes. -/
theorem leafSweepStep_foldl_digon (c : SweepCtx) : ∀ (n : ℕ) (m : Macro) (ev : List WiringEvent)
    (tail : List StrandStart × (List Expr × List NestingEntry)) (k : ℕ) (fs : List FringeLeaf) (U V : GraftSide)
    (uOut vIn : ℕ) (vx vy : MacroVertex),
    let st' := (List.replicate n (true, c)).foldl (fun st c => T.leafSweepStep c st)
      ((m, (ev, tail)), (k, (fs, (U.toSlide, (V.toSlide, (vIn, (vx, vy)))))))
    st'.1.1 = T.sweepT c.1 c.2.1 c.2.2.1 n k fs m U V c.2.2.2 vIn ∧
      st'.1.2.1 = ev ++ T.sweepEventsT c.1 c.2.1 c.2.2.1 n k fs m U V c.2.2.2 vIn ∧
      (st'.2.2.2.1.toGraft, st'.2.2.2.2.1.toGraft, st'.2.2.2.2.2.1) = sweepEndT c.1 c.2.1 n k fs U V uOut vIn ∧
      st'.2.2.2.2.2.2 = (vx, vy) := by
  intro n
  induction n with
  | zero =>
      intro m ev tail k fs U V uOut vIn vx vy
      simp only [List.replicate_zero, List.foldl_nil, sweepT, sweepEventsT, sweepEndT, List.append_nil,
        GraftSide.toSlide_toGraft, and_self]
  | succ n ih =>
      intro m ev tail k fs U V uOut vIn vx vy
      rw [List.replicate_succ, List.foldl_cons]
      rcases fs with _ | ⟨f, rest⟩
      · have hst : T.leafSweepStep (true, c) ((m, (ev, tail)), (k, ([], (U.toSlide, (V.toSlide, (vIn, (vx, vy))))))) =
            ((m, (ev, tail)), (k, ([], (U.toSlide, (V.toSlide, (vIn, (vx, vy))))))) := rfl
        rw [hst]
        obtain ⟨h₁, h₂, h₃, h₄⟩ := ih m ev tail k [] U V uOut vIn vx vy
        refine ⟨?_, ?_, ?_, h₄⟩
        · rw [h₁, sweepT_nil, sweepT_nil]
        · rw [h₂, sweepEventsT_nil, sweepEventsT_nil]
        · rw [h₃, sweepEndT_nil, sweepEndT_nil]
      · by_cases hf : f.shore = c.1
        · obtain ⟨h₁, h₂, h₃, h₄⟩ := ih _ _ tail (k + 1) rest
            { U with y₁ := sweepName c.2.1 k 0, others := sweepName c.2.1 k 1 :: U.others } V f.hostOut vIn vx vy
          simp only [leafSweepStep, hf, ↓reduceIte, GraftSide.toSlide_toGraft] at h₁ h₂ h₃ h₄ ⊢
          refine ⟨?_, ?_, ?_, h₄⟩
          · rw [h₁]
            simp only [sweepT, hf, ↓reduceIte]
          · rw [h₂]
            simp only [sweepEventsT, hf, ↓reduceIte, List.append_assoc]
          · rw [h₃]
            simp only [sweepEndT, hf, ↓reduceIte]
        · obtain ⟨h₁, h₂, h₃, h₄⟩ := ih _ _ tail (k + 2)
            (shiftPath f.hostIn f.hostOut (rest.map (renameLeaf (sweepPassName c.2.1 k rest)))) U
            { V with y₂ := sweepName c.2.1 (k+1) 0, others := V.others ++ [sweepName c.2.1 (k+1) 1] } uOut
            (passedLeaf rest f (sweepName c.2.1 k 3) (sweepName c.2.1 k 4) (sweepName c.2.1 k 5) vIn).hostIn vx vy
          simp only [leafSweepStep, hf, ↓reduceIte, GraftSide.toSlide_toGraft] at h₁ h₂ h₃ h₄ ⊢
          refine ⟨?_, ?_, ?_, h₄⟩
          · rw [h₁]
            simp only [sweepT, hf, ↓reduceIte]
          · rw [h₂]
            simp only [sweepEventsT, hf, ↓reduceIte, List.append_assoc]
          · rw [h₃]
            simp only [sweepEndT, hf, ↓reduceIte]

end ReplayTable

end SymPlGH.Record.Direct
