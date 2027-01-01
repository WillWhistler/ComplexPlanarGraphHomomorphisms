module

public import SymPlGH.Even.Direct.StepReplay
public import SymPlGH.Even.Direct.Bigon.BigonSlidWords
public import SymPlGH.Even.Direct.OppositeSteps

/-!
# The replay of the sweep

Lemmas 14.9 and 14.23. The words after a plane slide and after the
junction of its visit (`slideAfterPlane_words`, `slideBeforePlane_words`, `junctionAfter_words`); the replay of a slide
to `U` and of a slide to `V` with their junctions (`replaysOn_slideAfterJ`, `replaysOn_slideBeforeJ`); and by induction
along the interval the replay of the sweep (`sweep_replays`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The words after a plane slide of a leaf after the corner of `A`** (Lemma 14.9): the region is readdressed by
`slideFresh` (the cut piece `ym` at the address of `y₁`, the fresh host ribbon `b₀` at that of `hmid`, the new leg `g`
at that of the leg of the leaf, the other ribbons of the region at their own), then `b₀` and `bin` are exchanged. -/
theorem slideAfterPlane_words (m : Macro) (s : Bool) (f : FringeLeaf)
    (ℓA nA rB y₁ y₂ ym hin hmid hout bin bout b₀ g : ℕ) (others : List ℕ)
    (nd : ((slideFresh m f nA rB ℓA ym y₁ b₀ hmid g).map Prod.fst).Nodup)
    (hf : ∀ x ∈ (slideFresh m f nA rB ℓA ym y₁ b₀ hmid g).map Prod.fst, x ∈ m.2.1.map Prod.fst →
      x ∈ nA :: rB :: ℓA :: hmid :: linkLegs f.leg f.links) :
    WordsVia m (T.slideAfterPlane m s f ℓA nA rB y₁ y₂ ym hin hmid hout bin bout b₀ g others)
      (fun e w => (∃ a, (e,a) ∈ slideFresh m f nA rB ℓA ym y₁ b₀ hmid g ∧ w = m.1.word a) ∨
        ((Equiv.swap b₀ bin).symm e ≠ e ∧
          (Equiv.swap b₀ bin).symm e ∈ (m.replaceRegion (T.slideAfterOld s f ℓA nA rB y₁ y₂ hin hmid bin bout others)
            (T.slideNewNodesAfterPlane s f ℓA nA rB y₁ y₂ ym hin hout bin bout b₀ g others)
            (nA :: rB :: ℓA :: hmid :: linkLegs f.leg f.links)
            (slideFresh m f nA rB ℓA ym y₁ b₀ hmid g)).2.1.map Prod.fst ∧
          w = macroWord (m.replaceRegion (T.slideAfterOld s f ℓA nA rB y₁ y₂ hin hmid bin bout others)
            (T.slideNewNodesAfterPlane s f ℓA nA rB y₁ y₂ ym hin hout bin bout b₀ g others)
            (nA :: rB :: ℓA :: hmid :: linkLegs f.leg f.links)
            (slideFresh m f nA rB ℓA ym y₁ b₀ hmid g)) ((Equiv.swap b₀ bin).symm e))) :=
  (wordsVia_replaceRegion m _ _ _ _ nd hf).trans (wordsVia_rename _ (Equiv.swap b₀ bin))

/-- **The words after a plane slide of a leaf before the corner of `A`** (Lemma 14.9): as `slideAfterPlane_words`, the
cut piece `ym` at the address of `y₂`, then `b₀` and `bout` exchanged. -/
theorem slideBeforePlane_words (m : Macro) (s : Bool) (f : FringeLeaf)
    (ℓA nA rB y₁ y₂ ym hin hmid hout bin bout b₀ g : ℕ) (others : List ℕ)
    (nd : ((slideFresh m f nA rB ℓA ym y₂ b₀ hmid g).map Prod.fst).Nodup)
    (hf : ∀ x ∈ (slideFresh m f nA rB ℓA ym y₂ b₀ hmid g).map Prod.fst, x ∈ m.2.1.map Prod.fst →
      x ∈ nA :: rB :: ℓA :: hmid :: linkLegs f.leg f.links) :
    WordsVia m (T.slideBeforePlane m s f ℓA nA rB y₁ y₂ ym hin hmid hout bin bout b₀ g others)
      (fun e w => (∃ a, (e,a) ∈ slideFresh m f nA rB ℓA ym y₂ b₀ hmid g ∧ w = m.1.word a) ∨
        ((Equiv.swap b₀ bout).symm e ≠ e ∧
          (Equiv.swap b₀ bout).symm e ∈ (m.replaceRegion (T.slideBeforeOldPlane s f ℓA nA rB y₁ y₂ hmid hout bin bout
            others) (T.slideNewNodesPlane s f ℓA nA rB y₁ y₂ ym hin hout bin bout b₀ g others)
            (nA :: rB :: ℓA :: hmid :: linkLegs f.leg f.links)
            (slideFresh m f nA rB ℓA ym y₂ b₀ hmid g)).2.1.map Prod.fst ∧
          w = macroWord (m.replaceRegion (T.slideBeforeOldPlane s f ℓA nA rB y₁ y₂ hmid hout bin bout others)
            (T.slideNewNodesPlane s f ℓA nA rB y₁ y₂ ym hin hout bin bout b₀ g others)
            (nA :: rB :: ℓA :: hmid :: linkLegs f.leg f.links)
            (slideFresh m f nA rB ℓA ym y₂ b₀ hmid g)) ((Equiv.swap b₀ bout).symm e))) :=
  (wordsVia_replaceRegion m _ _ _ _ nd hf).trans (wordsVia_rename _ (Equiv.swap b₀ bout))

/-- **The words after a junction**: only the fresh ribbon `yo` is new, with the word of `y`. -/
theorem junctionAfter_words (m : Macro) (label legIn yIn y legOut yo e₀ : ℕ) (new : yo ∉ m.2.1.map Prod.fst) :
    WordsVia m (m.junctionAfter label legIn yIn y legOut yo e₀) (fun e w => e = yo ∧ w = macroWord m y) := by
  intro e he
  by_cases hy : e = yo
  · subst hy
    exact Or.inr ⟨rfl,Macro.junctionAfter_word_yo m label legIn yIn y legOut e e₀ new⟩
  · left
    refine ⟨?_,Macro.junctionAfter_word m label legIn yIn y legOut yo e₀ e hy⟩
    unfold Macro.junctionAfter at he
    rcases (mem_names_replaceRegion m _ _ [] [(yo,m.address y)] e).mp he with ⟨hm,-⟩ | hF
    · exact hm
    · simp only [List.map_cons,List.map_nil,List.mem_singleton] at hF
      exact absurd hF hy

/-- **The replay of a junction after a strip** (Section 14): the fresh ribbon `yo` receives the labels of `y`; no
other label changes. -/
theorem replaysOn_junctionAfter (m : Macro) (label legIn yIn y legOut yo e₀ : ℕ) (L : ℕ → LabelledWord)
    (rep : ReplaysOn T.oldLetters m L) (repY : (L y).map Prod.fst = macroWord m y)
    (new : yo ∉ m.2.1.map Prod.fst) (empty : L yo = []) (ne : y ≠ yo) :
    ReplaysOn T.oldLetters (m.junctionAfter label legIn yIn y legOut yo e₀)
      (replayRecord L (slideEvents (fun e => (macroWord m e).length) y yo)) ∧
    replayRecord L (slideEvents (fun e => (macroWord m e).length) y yo) yo = L y ∧
    ∀ x, x ≠ yo → replayRecord L (slideEvents (fun e => (macroWord m e).length) y yo) x = L x := by
  have len : (L y).length ≤ (macroWord m y).length := by rw [← repY, List.length_map]
  obtain ⟨w, o⟩ := replay_slideEvents (fun e => (macroWord m e).length) y yo L len ne empty
  refine ⟨rep.step (junctionAfter_words m label legIn yIn y legOut yo e₀ new) (fun e he => o e (fun h => new (h ▸ he)))
    (fun e _ hF _ => ?_), w, o⟩
  obtain ⟨rfl, hw⟩ := hF
  rw [hw, w]
  exact repY


/-- **The replay of a plane slide to `U`** (Section 14): the cut piece `S_k,0` receives the labels and the word
of the wire `U.y₁`; the other new ribbons carry a physical letter; no other label changes. -/
theorem replaysOn_slideAfterPlane (m : Macro) (s : Bool) (f : FringeLeaf) (U : SlideSide) (uIn base k : ℕ)
    (nd : (U.n :: U.r :: U.ℓ :: U.y₁ :: U.y₂ :: sweepName base k 0 :: f.hostOut :: U.bin :: U.bout ::
      sweepName base k 1 :: sweepName base k 2 :: uIn :: f.hostIn :: f.input ::
      (linkLegs f.leg f.links ++ chainYs f.links)).Nodup)
    (inM : ∀ x ∈ U.n :: U.r :: U.ℓ :: U.y₁ :: U.bin :: f.hostIn :: linkLegs f.leg f.links, x ∈ m.2.1.map Prod.fst)
    (new : ∀ j, sweepName base k j ∉ m.2.1.map Prod.fst)
    (oldY : ∀ a ∈ macroWord m U.y₁, a.1 ∈ T.oldLetters)
    (notOld : ∀ x ∈ [f.hostIn,U.bin,f.leg], ∃ a ∈ macroWord m x, a.1 ∉ T.oldLetters)
    (L : ℕ → LabelledWord) (rep : ReplaysOn T.oldLetters m L) (empty0 : L (sweepName base k 0) = []) :
    ReplaysOn T.oldLetters (T.slideAfterPlane m s f U.ℓ U.n U.r U.y₁ U.y₂ (sweepName base k 0) uIn f.hostIn f.hostOut
        U.bin U.bout (sweepName base k 1) (sweepName base k 2) U.others)
      (replayRecord L (slideEvents (fun e => (macroWord m e).length) U.y₁ (sweepName base k 0))) ∧
    replayRecord L (slideEvents (fun e => (macroWord m e).length) U.y₁ (sweepName base k 0)) (sweepName base k 0) =
      L U.y₁ ∧
    (∀ x, x ≠ sweepName base k 0 →
      replayRecord L (slideEvents (fun e => (macroWord m e).length) U.y₁ (sweepName base k 0)) x = L x) ∧
    macroWord (T.slideAfterPlane m s f U.ℓ U.n U.r U.y₁ U.y₂ (sweepName base k 0) uIn f.hostIn f.hostOut U.bin U.bout
      (sweepName base k 1) (sweepName base k 2) U.others) (sweepName base k 0) = macroWord m U.y₁ := by
  set m₁ := T.slideAfterPlane m s f U.ℓ U.n U.r U.y₁ U.y₂ (sweepName base k 0) uIn f.hostIn f.hostOut U.bin U.bout
    (sweepName base k 1) (sweepName base k 2) U.others with hm₁
  have inY : U.y₁ ∈ m.2.1.map Prod.fst := inM _ (by simp)
  have inBin : U.bin ∈ m.2.1.map Prod.fst := inM _ (by simp)
  have y0 : U.y₁ ≠ sweepName base k 0 := fun e => new 0 (e ▸ inY)
  have notS : ∀ {x : ℕ} (j : ℕ), x ∈ m.2.1.map Prod.fst → x ≠ sweepName base k j := fun j hx e => new j (e ▸ hx)
  -- the continuation onto the cut piece
  have lenY : (L U.y₁).length ≤ (macroWord m U.y₁).length := by
    rw [← rep U.y₁ inY oldY,List.length_map]
  obtain ⟨w₁,o₁⟩ := replay_slideEvents (fun e => (macroWord m e).length) U.y₁ (sweepName base k 0) L lenY y0 empty0
  set L₁ := replayRecord L (slideEvents (fun e => (macroWord m e).length) U.y₁ (sweepName base k 0)) with hL₁
  -- the words after the slide
  have ndF : ((slideFresh m f U.n U.r U.ℓ (sweepName base k 0) U.y₁ (sweepName base k 1) f.hostIn
      (sweepName base k 2)).map Prod.fst).Nodup := by
    rw [slideFresh_names,linkLegs_append_single]
    exact nodup_of_count_le nd fun x => by simp only [List.count_cons,List.count_append,List.count_nil]; omega
  have hfF : ∀ x ∈ (slideFresh m f U.n U.r U.ℓ (sweepName base k 0) U.y₁ (sweepName base k 1) f.hostIn
      (sweepName base k 2)).map Prod.fst, x ∈ m.2.1.map Prod.fst →
      x ∈ U.n :: U.r :: U.ℓ :: f.hostIn :: linkLegs f.leg f.links := by
    intro x hx hm
    rw [slideFresh_names,linkLegs_append_single] at hx
    simp only [List.mem_cons,List.mem_append,List.mem_singleton,List.not_mem_nil,or_false] at hx ⊢
    rcases hx with h | h | h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact absurd h (notS 0 hm)
    · exact absurd h (notS 1 hm)
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    · exact absurd h (notS 2 hm)
  have words₁ := T.slideAfterPlane_words m s f U.ℓ U.n U.r U.y₁ U.y₂ (sweepName base k 0) uIn f.hostIn f.hostOut
    U.bin U.bout (sweepName base k 1) (sweepName base k 2) U.others ndF hfF
  have binOut : U.bin ∉ U.n :: U.r :: U.ℓ :: f.hostIn :: linkLegs f.leg f.links := by
    have h := nodup_of_count_le nd (l' := U.bin :: U.n :: U.r :: U.ℓ :: f.hostIn :: linkLegs f.leg f.links)
      fun x => by simp only [List.count_cons,List.count_append,List.count_nil]; omega
    exact (List.nodup_cons.mp h).1
  have binFresh : U.bin ∉ (slideFresh m f U.n U.r U.ℓ (sweepName base k 0) U.y₁ (sweepName base k 1) f.hostIn
      (sweepName base k 2)).map Prod.fst := by
    rw [slideFresh_names,linkLegs_append_single]
    simp only [List.mem_cons,List.mem_append,List.mem_singleton,List.not_mem_nil,or_false] at binOut ⊢
    rintro (h | h | h | h | h | h | h)
    · exact binOut (Or.inl h)
    · exact binOut (Or.inr (Or.inl h))
    · exact binOut (Or.inr (Or.inr (Or.inl h)))
    · exact notS 0 inBin h
    · exact notS 1 inBin h
    · exact binOut (Or.inr (Or.inr (Or.inr (Or.inr h))))
    · exact notS 2 inBin h
  have notAll : ∀ x ∈ [f.hostIn,U.bin,f.leg], ¬ ∀ a ∈ macroWord m x, a.1 ∈ T.oldLetters := fun x hx hall => by
    obtain ⟨a,ha,hna⟩ := notOld x hx
    exact hna (hall a ha)
  have rep₁ : ReplaysOn T.oldLetters m₁ L₁ := by
    refine rep.step words₁ (fun e he => o₁ e (notS 0 he)) (fun e _ hF hold => ?_)
    rcases hF with ⟨a,ha,hw⟩ | ⟨hne,-,hw⟩
    · -- a ribbon written by the slide
      rw [hw] at hold ⊢
      unfold slideFresh at ha
      simp only [List.mem_append,List.mem_cons,List.mem_map,Prod.mk.injEq,List.not_mem_nil,or_false] at ha
      rcases ha with ((⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) | ⟨x,hx,rfl,rfl⟩) | ⟨rfl,rfl⟩
      · rw [o₁ _ (notS 0 (inM _ (by simp)))]; exact rep _ (inM _ (by simp)) hold
      · rw [o₁ _ (notS 0 (inM _ (by simp)))]; exact rep _ (inM _ (by simp)) hold
      · rw [o₁ _ (notS 0 (inM _ (by simp)))]; exact rep _ (inM _ (by simp)) hold
      · rw [w₁]; exact rep _ inY hold
      · exact absurd hold (notAll _ (by simp))
      · have hxM : x ∈ m.2.1.map Prod.fst := inM _ (by simp [hx])
        rw [o₁ _ (notS 0 hxM)]; exact rep _ hxM hold
      · exact absurd hold (notAll _ (by simp))
    · -- a host ribbon exchanged by the renaming
      exfalso
      rw [Equiv.symm_swap] at hne hw
      by_cases e₁ : e = sweepName base k 1
      · subst e₁
        rw [Equiv.swap_apply_left] at hw
        rw [hw,macroWord_replaceRegion m _ _ _ _ U.bin binOut binFresh] at hold
        exact notAll _ (by simp) hold
      by_cases e₂ : e = U.bin
      · subst e₂
        rw [Equiv.swap_apply_right] at hw
        rw [hw,macroWord_replaceRegion_fresh m _ _ _ _ ndF (sweepName base k 1) (m.address f.hostIn)
          (by simp [slideFresh]) (fun h => absurd h (new 1))] at hold
        exact notAll _ (by simp) hold
      exact hne (Equiv.swap_apply_of_ne_of_ne e₁ e₂)
  -- the continuation onto the fresh ribbon of the junction
  have new0₁ : macroWord m₁ (sweepName base k 0) = macroWord m U.y₁ := by
    rw [hm₁,slideAfterPlane,macroWord_rename_swap,Equiv.swap_apply_of_ne_of_ne (by
        intro h; have := (sweepName_injective base h).2; omega) (fun h => notS 0 inBin h.symm),
      macroWord_replaceRegion_fresh m _ _ _ _ ndF (sweepName base k 0) (m.address U.y₁) (by simp [slideFresh])
        (fun h => absurd h (new 0))]
    rfl
  exact ⟨rep₁, w₁, o₁, new0₁⟩

/-- **The replay of a slide to `U` with its junction** (Section 14): the cut piece `S_k,0` receives the labels of
the wire `U.y₁` and the fresh ribbon `S_k,3` of the junction those of the cut piece; the other new ribbons carry a
physical letter; no other label changes. -/
theorem replaysOn_slideAfterJ (m : Macro) (s : Bool) (f : FringeLeaf) (U : SlideSide) (uIn base k e₀ : ℕ)
    (nd : (U.n :: U.r :: U.ℓ :: U.y₁ :: U.y₂ :: sweepName base k 0 :: f.hostOut :: U.bin :: U.bout ::
      sweepName base k 1 :: sweepName base k 2 :: uIn :: f.hostIn :: f.input ::
      (linkLegs f.leg f.links ++ chainYs f.links)).Nodup)
    (inM : ∀ x ∈ U.n :: U.r :: U.ℓ :: U.y₁ :: U.bin :: f.hostIn :: linkLegs f.leg f.links, x ∈ m.2.1.map Prod.fst)
    (new : ∀ j, sweepName base k j ∉ m.2.1.map Prod.fst)
    (new3 : sweepName base k 3 ∉ (T.slideAfterPlane m s f U.ℓ U.n U.r U.y₁ U.y₂ (sweepName base k 0) uIn f.hostIn
      f.hostOut U.bin U.bout (sweepName base k 1) (sweepName base k 2) U.others).2.1.map Prod.fst)
    (oldY : ∀ a ∈ macroWord m U.y₁, a.1 ∈ T.oldLetters)
    (notOld : ∀ x ∈ [f.hostIn,U.bin,f.leg], ∃ a ∈ macroWord m x, a.1 ∉ T.oldLetters)
    (L : ℕ → LabelledWord) (rep : ReplaysOn T.oldLetters m L)
    (empty0 : L (sweepName base k 0) = []) (empty3 : L (sweepName base k 3) = []) :
    ReplaysOn T.oldLetters (T.slideAfterJ m s f U uIn base k e₀)
      (replayRecord L (slideEvents (fun e => (macroWord m e).length) U.y₁ (sweepName base k 0) ++
        slideEvents (fun e => (macroWord (T.slideAfterPlane m s f U.ℓ U.n U.r U.y₁ U.y₂ (sweepName base k 0) uIn
          f.hostIn f.hostOut U.bin U.bout (sweepName base k 1) (sweepName base k 2) U.others) e).length)
          (sweepName base k 0) (sweepName base k 3))) ∧
      ∀ x, x ≠ sweepName base k 0 → x ≠ sweepName base k 3 →
        replayRecord L (slideEvents (fun e => (macroWord m e).length) U.y₁ (sweepName base k 0) ++
          slideEvents (fun e => (macroWord (T.slideAfterPlane m s f U.ℓ U.n U.r U.y₁ U.y₂ (sweepName base k 0) uIn
            f.hostIn f.hostOut U.bin U.bout (sweepName base k 1) (sweepName base k 2) U.others) e).length)
            (sweepName base k 0) (sweepName base k 3)) x = L x := by
  obtain ⟨rep₁, w₁, o₁, new0₁⟩ := T.replaysOn_slideAfterPlane m s f U uIn base k nd inM new oldY notOld L rep empty0
  have inY : U.y₁ ∈ m.2.1.map Prod.fst := inM _ (by simp)
  have ne03 : sweepName base k 0 ≠ sweepName base k 3 := fun h => by
    have := (sweepName_injective base h).2; omega
  obtain ⟨rep₂, -, o₂⟩ := T.replaysOn_junctionAfter _ (T.strip f.shore) (linkEnd f.leg f.links) U.y₁
    (sweepName base k 0) (sweepName base k 2) (sweepName base k 3) e₀ _ rep₁
    (by rw [w₁, new0₁]; exact rep U.y₁ inY oldY) new3 (by rw [o₁ _ ne03.symm]; exact empty3) ne03
  rw [replayRecord_append]
  exact ⟨rep₂, fun x h0 h3 => by rw [o₂ x h3, o₁ x h0]⟩

/-- **The replay of a plane slide to `V`** (Section 14): the cut piece `S_{k+1},0` receives the labels of the
wire `V.y₂`, which keeps its word; the other new ribbons carry a physical letter; no other label changes. -/
theorem replaysOn_slideBeforePlane (m : Macro) (s : Bool) (f : FringeLeaf) (V : SlideSide) (uIn vIn base k : ℕ)
    (nd : (V.n :: V.r :: V.ℓ :: V.y₁ :: V.y₂ :: sweepName base (k+1) 0 :: uIn :: V.bin :: V.bout ::
      sweepName base (k+1) 1 :: sweepName base (k+1) 2 :: f.hostIn :: vIn :: f.input ::
      (linkLegs f.leg f.links ++ chainYs f.links)).Nodup)
    (inM : ∀ x ∈ V.n :: V.r :: V.ℓ :: V.y₂ :: V.bout :: vIn :: linkLegs f.leg f.links, x ∈ m.2.1.map Prod.fst)
    (new : ∀ j, sweepName base (k+1) j ∉ m.2.1.map Prod.fst)
    (oldY : ∀ a ∈ macroWord m V.y₂, a.1 ∈ T.oldLetters)
    (notOld : ∀ x ∈ [vIn,V.bout,f.leg], ∃ a ∈ macroWord m x, a.1 ∉ T.oldLetters)
    (L : ℕ → LabelledWord) (rep : ReplaysOn T.oldLetters m L) (empty0 : L (sweepName base (k+1) 0) = []) :
    ReplaysOn T.oldLetters (T.slideBeforePlane m (!s) f V.ℓ V.n V.r V.y₁ V.y₂ (sweepName base (k+1) 0) f.hostIn vIn uIn
        V.bin V.bout (sweepName base (k+1) 1) (sweepName base (k+1) 2) V.others)
      (replayRecord L (slideEvents (fun e => (macroWord m e).length) V.y₂ (sweepName base (k+1) 0))) ∧
    replayRecord L (slideEvents (fun e => (macroWord m e).length) V.y₂ (sweepName base (k+1) 0))
      (sweepName base (k+1) 0) = L V.y₂ ∧
    (∀ x, x ≠ sweepName base (k+1) 0 →
      replayRecord L (slideEvents (fun e => (macroWord m e).length) V.y₂ (sweepName base (k+1) 0)) x = L x) ∧
    macroWord (T.slideBeforePlane m (!s) f V.ℓ V.n V.r V.y₁ V.y₂ (sweepName base (k+1) 0) f.hostIn vIn uIn V.bin V.bout
      (sweepName base (k+1) 1) (sweepName base (k+1) 2) V.others) V.y₂ = macroWord m V.y₂ := by
  set m₁ := T.slideBeforePlane m (!s) f V.ℓ V.n V.r V.y₁ V.y₂ (sweepName base (k+1) 0) f.hostIn vIn uIn V.bin V.bout
    (sweepName base (k+1) 1) (sweepName base (k+1) 2) V.others with hm₁
  have inY : V.y₂ ∈ m.2.1.map Prod.fst := inM _ (by simp)
  have inBout : V.bout ∈ m.2.1.map Prod.fst := inM _ (by simp)
  have notS : ∀ {x : ℕ} (j : ℕ), x ∈ m.2.1.map Prod.fst → x ≠ sweepName base (k+1) j := fun j hx e =>
    new j (e ▸ hx)
  have y0 : V.y₂ ≠ sweepName base (k+1) 0 := notS 0 inY
  -- the continuation onto the cut piece
  have lenY : (L V.y₂).length ≤ (macroWord m V.y₂).length := by
    rw [← rep V.y₂ inY oldY,List.length_map]
  obtain ⟨w₁,o₁⟩ := replay_slideEvents (fun e => (macroWord m e).length) V.y₂ (sweepName base (k+1) 0) L lenY y0
    empty0
  set L₁ := replayRecord L (slideEvents (fun e => (macroWord m e).length) V.y₂ (sweepName base (k+1) 0)) with hL₁
  -- the words after the slide
  have ndF : ((slideFresh m f V.n V.r V.ℓ (sweepName base (k+1) 0) V.y₂ (sweepName base (k+1) 1) vIn
      (sweepName base (k+1) 2)).map Prod.fst).Nodup := by
    rw [slideFresh_names,linkLegs_append_single]
    exact nodup_of_count_le nd fun x => by simp only [List.count_cons,List.count_append,List.count_nil]; omega
  have hfF : ∀ x ∈ (slideFresh m f V.n V.r V.ℓ (sweepName base (k+1) 0) V.y₂ (sweepName base (k+1) 1) vIn
      (sweepName base (k+1) 2)).map Prod.fst, x ∈ m.2.1.map Prod.fst →
      x ∈ V.n :: V.r :: V.ℓ :: vIn :: linkLegs f.leg f.links := by
    intro x hx hm
    rw [slideFresh_names,linkLegs_append_single] at hx
    simp only [List.mem_cons,List.mem_append,List.mem_singleton,List.not_mem_nil,or_false] at hx ⊢
    rcases hx with h | h | h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact absurd h (notS 0 hm)
    · exact absurd h (notS 1 hm)
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    · exact absurd h (notS 2 hm)
  have words₁ := T.slideBeforePlane_words m (!s) f V.ℓ V.n V.r V.y₁ V.y₂ (sweepName base (k+1) 0) f.hostIn vIn uIn
    V.bin V.bout (sweepName base (k+1) 1) (sweepName base (k+1) 2) V.others ndF hfF
  have keepOut : ∀ x ∈ [V.bout,V.y₂], x ∉ V.n :: V.r :: V.ℓ :: vIn :: linkLegs f.leg f.links := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl
    · have h := nodup_of_count_le nd (l' := V.bout :: V.n :: V.r :: V.ℓ :: vIn :: linkLegs f.leg f.links)
        fun x => by simp only [List.count_cons,List.count_append,List.count_nil]; omega
      exact (List.nodup_cons.mp h).1
    · have h := nodup_of_count_le nd (l' := V.y₂ :: V.n :: V.r :: V.ℓ :: vIn :: linkLegs f.leg f.links)
        fun x => by simp only [List.count_cons,List.count_append,List.count_nil]; omega
      exact (List.nodup_cons.mp h).1
  have keepFresh : ∀ x ∈ [V.bout,V.y₂], x ∈ m.2.1.map Prod.fst → x ∉ (slideFresh m f V.n V.r V.ℓ
      (sweepName base (k+1) 0) V.y₂ (sweepName base (k+1) 1) vIn (sweepName base (k+1) 2)).map Prod.fst := by
    intro x hx hxm
    have out := keepOut x hx
    rw [slideFresh_names,linkLegs_append_single]
    simp only [List.mem_cons,List.mem_append,List.mem_singleton,List.not_mem_nil,or_false] at out ⊢
    rintro (h | h | h | h | h | h | h)
    · exact out (Or.inl h)
    · exact out (Or.inr (Or.inl h))
    · exact out (Or.inr (Or.inr (Or.inl h)))
    · exact notS 0 hxm h
    · exact notS 1 hxm h
    · exact out (Or.inr (Or.inr (Or.inr (Or.inr h))))
    · exact notS 2 hxm h
  have notAll : ∀ x ∈ [vIn,V.bout,f.leg], ¬ ∀ a ∈ macroWord m x, a.1 ∈ T.oldLetters := fun x hx hall => by
    obtain ⟨a,ha,hna⟩ := notOld x hx
    exact hna (hall a ha)
  have rep₁ : ReplaysOn T.oldLetters m₁ L₁ := by
    refine rep.step words₁ (fun e he => o₁ e (notS 0 he)) (fun e _ hF hold => ?_)
    rcases hF with ⟨a,ha,hw⟩ | ⟨hne,-,hw⟩
    · rw [hw] at hold ⊢
      unfold slideFresh at ha
      simp only [List.mem_append,List.mem_cons,List.mem_map,Prod.mk.injEq,List.not_mem_nil,or_false] at ha
      rcases ha with ((⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) | ⟨x,hx,rfl,rfl⟩) | ⟨rfl,rfl⟩
      · rw [o₁ _ (notS 0 (inM _ (by simp)))]; exact rep _ (inM _ (by simp)) hold
      · rw [o₁ _ (notS 0 (inM _ (by simp)))]; exact rep _ (inM _ (by simp)) hold
      · rw [o₁ _ (notS 0 (inM _ (by simp)))]; exact rep _ (inM _ (by simp)) hold
      · rw [w₁]; exact rep _ inY hold
      · exact absurd hold (notAll _ (by simp))
      · have hxM : x ∈ m.2.1.map Prod.fst := inM _ (by simp [hx])
        rw [o₁ _ (notS 0 hxM)]; exact rep _ hxM hold
      · exact absurd hold (notAll _ (by simp))
    · exfalso
      rw [Equiv.symm_swap] at hne hw
      by_cases e₁ : e = sweepName base (k+1) 1
      · subst e₁
        rw [Equiv.swap_apply_left] at hw
        rw [hw,macroWord_replaceRegion m _ _ _ _ V.bout (keepOut _ (by simp)) (keepFresh _ (by simp) inBout)] at hold
        exact notAll _ (by simp) hold
      by_cases e₂ : e = V.bout
      · subst e₂
        rw [Equiv.swap_apply_right] at hw
        rw [hw,macroWord_replaceRegion_fresh m _ _ _ _ ndF (sweepName base (k+1) 1) (m.address vIn)
          (by simp [slideFresh]) (fun h => absurd h (new 1))] at hold
        exact notAll _ (by simp) hold
      exact hne (Equiv.swap_apply_of_ne_of_ne e₁ e₂)
  -- the wire `V.y₂` keeps its word through the slide
  have keepY : macroWord m₁ V.y₂ = macroWord m V.y₂ := by
    rw [hm₁,slideBeforePlane,macroWord_rename_swap,Equiv.swap_apply_of_ne_of_ne (notS 1 inY)
        (fun h => by
          have := nodup_of_count_le nd (l' := [V.y₂,V.bout]) fun x => by
            simp only [List.count_cons,List.count_nil]; omega
          simp only [List.nodup_cons,List.mem_singleton,List.not_mem_nil,List.nodup_nil,and_true,
            not_false_eq_true] at this
          exact this h),
      macroWord_replaceRegion m _ _ _ _ V.y₂ (keepOut _ (by simp)) (keepFresh _ (by simp) inY)]
  exact ⟨rep₁, w₁, o₁, keepY⟩

/-- **The replay of a slide to `V` with its junction** (Section 14): the cut piece `S_{k+1},0` and the fresh
ribbon `S_k,0` of the junction receive the labels of the wire `V.y₂`; the other new ribbons carry a physical letter; no
other label changes. -/
theorem replaysOn_slideBeforeJ (m : Macro) (s : Bool) (f : FringeLeaf) (V : SlideSide) (uIn vIn base k e₀ : ℕ)
    (nd : (V.n :: V.r :: V.ℓ :: V.y₁ :: V.y₂ :: sweepName base (k+1) 0 :: uIn :: V.bin :: V.bout ::
      sweepName base (k+1) 1 :: sweepName base (k+1) 2 :: f.hostIn :: vIn :: f.input ::
      (linkLegs f.leg f.links ++ chainYs f.links)).Nodup)
    (inM : ∀ x ∈ V.n :: V.r :: V.ℓ :: V.y₂ :: V.bout :: vIn :: linkLegs f.leg f.links, x ∈ m.2.1.map Prod.fst)
    (new : ∀ j, sweepName base (k+1) j ∉ m.2.1.map Prod.fst) (newJ : sweepName base k 0 ∉ m.2.1.map Prod.fst)
    (new0 : sweepName base k 0 ∉ (T.slideBeforePlane m (!s) f V.ℓ V.n V.r V.y₁ V.y₂ (sweepName base (k+1) 0)
      f.hostIn vIn uIn V.bin V.bout (sweepName base (k+1) 1) (sweepName base (k+1) 2) V.others).2.1.map Prod.fst)
    (oldY : ∀ a ∈ macroWord m V.y₂, a.1 ∈ T.oldLetters)
    (notOld : ∀ x ∈ [vIn,V.bout,f.leg], ∃ a ∈ macroWord m x, a.1 ∉ T.oldLetters)
    (L : ℕ → LabelledWord) (rep : ReplaysOn T.oldLetters m L)
    (empty0 : L (sweepName base (k+1) 0) = []) (emptyJ : L (sweepName base k 0) = []) :
    ReplaysOn T.oldLetters (T.slideBeforeJ m s f V uIn vIn base k e₀)
      (replayRecord L (slideEvents (fun e => (macroWord m e).length) V.y₂ (sweepName base (k+1) 0) ++
        slideEvents (fun e => (macroWord (T.slideBeforePlane m (!s) f V.ℓ V.n V.r V.y₁ V.y₂ (sweepName base (k+1) 0)
          f.hostIn vIn uIn V.bin V.bout (sweepName base (k+1) 1) (sweepName base (k+1) 2) V.others) e).length)
          V.y₂ (sweepName base k 0))) ∧
      ∀ x, x ≠ sweepName base (k+1) 0 → x ≠ sweepName base k 0 →
        replayRecord L (slideEvents (fun e => (macroWord m e).length) V.y₂ (sweepName base (k+1) 0) ++
          slideEvents (fun e => (macroWord (T.slideBeforePlane m (!s) f V.ℓ V.n V.r V.y₁ V.y₂
            (sweepName base (k+1) 0) f.hostIn vIn uIn V.bin V.bout (sweepName base (k+1) 1) (sweepName base (k+1) 2)
            V.others) e).length) V.y₂ (sweepName base k 0)) x = L x := by
  obtain ⟨rep₁, -, o₁, keepY⟩ := T.replaysOn_slideBeforePlane m s f V uIn vIn base k nd inM new oldY notOld L rep
    empty0
  have inY : V.y₂ ∈ m.2.1.map Prod.fst := inM _ (by simp)
  have y0 : V.y₂ ≠ sweepName base (k+1) 0 := fun e => new 0 (e ▸ inY)
  have yJ : V.y₂ ≠ sweepName base k 0 := fun h => newJ (h ▸ inY)
  obtain ⟨rep₂, -, o₂⟩ := T.replaysOn_junctionAfter _ (T.strip f.shore) (linkEnd f.leg f.links)
    (sweepName base (k+1) 0) V.y₂ (sweepName base (k+1) 2) (sweepName base k 0) e₀ _ rep₁
    (by rw [o₁ _ y0, keepY]; exact rep V.y₂ inY oldY) new0
    (by rw [o₁ _ (fun h => by have := (sweepName_injective base h).1; omega)]; exact emptyJ) yJ
  rw [replayRecord_append]
  exact ⟨rep₂, fun x h0 hJ => by rw [o₂ x hJ, o₁ x h0]⟩

/-- **The inputs of the replay of the slide of the first leaf of a state to `U`**: the ribbons the slide reads are
ribbons of the drawing, and the host ribbons and the leg it writes again carry a letter that is not old. -/
theorem sweepCore_after_inputs (m : Macro) (s : Bool) (U : SlideSide) (VN : List MacroVertex) (VNames VOthers : List ℕ)
    (uIn vIn : ℕ) (f : FringeLeaf) (rest : List FringeLeaf) (base e₀ k : ℕ) (X : List MacroVertex)
    (St : T.SweepCore m s U VN VNames VOthers uIn f.hostIn vIn (f :: rest) base e₀ k X) :
    (∀ x ∈ U.n :: U.r :: U.ℓ :: U.y₁ :: U.bin :: f.hostIn :: linkLegs f.leg f.links, x ∈ m.2.1.map Prod.fst) ∧
    ∀ x ∈ [f.hostIn,U.bin,f.leg], ∃ a ∈ macroWord m x, a.1 ∉ T.oldLetters := by
  have names := St.namesIn T
  refine ⟨fun x hx => ?_,fun x hx => ?_⟩
  · simp only [List.mem_cons] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | hx
    · exact names _ (by simp [coreNames])
    · exact names _ (by simp [coreNames])
    · exact names _ (by simp [coreNames])
    · exact names _ (by simp [coreNames])
    · exact names _ (by simp [coreNames])
    · exact names _ (List.mem_append_right _ List.mem_cons_self)
    · exact names x (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr
        ⟨f,List.mem_cons_self,by simp [leafRibbons,hx]⟩)))
  · refine T.sweepCore_after_notOld m s U VN VNames VOthers uIn vIn f rest base e₀ k X St x ?_
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · simp
    · simp
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (head_mem_linkLegs _ _)))))

/-- **The inputs of the replay of the slide of the last leaf of a state to `V`**: the ribbons the slide reads are
ribbons of the drawing, the wire `V.y₂` carries old letters, and the host ribbons and the leg the slide writes again
carry a letter that is not old. -/
theorem sweepState_before_inputs (m : Macro) (s : Bool) (U V : SlideSide) (uIn uOut vIn : ℕ) (fs : List FringeLeaf)
    (f : FringeLeaf) (base e₀ k : ℕ) (X : List MacroVertex)
    (St : T.SweepState m s U V uIn uOut vIn (fs ++ [f]) base e₀ k X) :
    (∀ x ∈ V.n :: V.r :: V.ℓ :: V.y₂ :: V.bout :: vIn :: linkLegs f.leg f.links, x ∈ m.2.1.map Prod.fst) ∧
    (∀ a ∈ macroWord m V.y₂, a.1 ∈ T.oldLetters) ∧
    ∀ x ∈ [vIn,V.bout,f.leg], ∃ a ∈ macroWord m x, a.1 ∉ T.oldLetters := by
  have names := St.namesIn T
  have inF : ∀ x ∈ leafRibbons f, x ∈ m.2.1.map Prod.fst := fun x hx =>
    names x (List.mem_append_right _ (List.mem_cons_of_mem _ (by
      rw [List.flatMap_append]; exact List.mem_append_right _ (by simpa using hx))))
  have hv : vIn = f.hostOut := ((hostPath_append_single fs f uOut vIn).mp St.path).2
  refine ⟨fun x hx => ?_,by rw [St.wordsV.2.2.2.1]; exact St.wordsV.2.2.2.2.1,fun x hx => ?_⟩
  · simp only [List.mem_cons] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | hx
    · exact names _ (List.mem_append_left _ (by simp [sideNames]))
    · exact names _ (List.mem_append_left _ (by simp [sideNames]))
    · exact names _ (List.mem_append_left _ (by simp [sideNames]))
    · exact names _ (List.mem_append_left _ (by simp [sideNames]))
    · exact names _ (List.mem_append_left _ (by simp [sideNames]))
    · exact inF _ (by simp [leafRibbons,hv])
    · exact inF _ (by simp [leafRibbons,hx])
  · refine T.sweepState_before_notOld m s U V uIn uOut vIn fs f base e₀ k X St x ?_
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · simp
    · simp
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (head_mem_linkLegs _ _)))))

/-- **The inputs of the replay of the pass of the first leaf of a state**: the host ribbons of the path, the old
ribbons of the rest of the interval and the leg of the leaf are ribbons of the drawing; the old ribbons carry old
letters and the leg does not; the auxiliary names of the pass, at the step `k + 1`, are new and apart from its other
names. -/
theorem sweepCore_pass_inputs (m : Macro) (s : Bool) (U : SlideSide) (VN : List MacroVertex) (VNames VOthers : List ℕ)
    (uIn vIn : ℕ) (f : FringeLeaf) (rest : List FringeLeaf) (base e₀ k : ℕ) (X : List MacroVertex)
    (St : T.SweepCore m s U VN VNames VOthers uIn f.hostIn vIn (f :: rest) base e₀ k X) :
    (∀ e ∈ f.hostOut :: pathInternal rest, e ∈ m.2.1.map Prod.fst) ∧
    (∀ e ∈ rest.flatMap leafOld, e ∈ m.2.1.map Prod.fst) ∧
    (∀ e ∈ rest.flatMap leafOld, ∀ a ∈ macroWord m e, a.1 ∈ T.oldLetters) ∧
    linkEnd f.leg f.links ∈ m.2.1.map Prod.fst ∧ (∃ a ∈ macroWord m (linkEnd f.leg f.links), a.1 ∉ T.oldLetters) ∧
    Function.Injective (fun j => sweepName base (k+1) (3 + j)) ∧
    ∀ j, sweepName base (k+1) (3 + j) ∉ m.2.1.map Prod.fst ∧ (sweepName base (k+1) (3 + j) ≠ sweepName base k 4 ∧
      sweepName base (k+1) (3 + j) ≠ sweepName base k 5 ∧ sweepName base (k+1) (3 + j) ≠ sweepName base k 3 ∧
      ∀ e ∈ rest.flatMap leafOld, sweepName base (k+1) (3 + j) ≠ sweepPassName base k rest e) := by
  have names := St.namesIn T
  have inF : ∀ x ∈ leafRibbons f, x ∈ m.2.1.map Prod.fst := fun x hx =>
    names x (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨f,List.mem_cons_self,hx⟩)))
  have inRest : ∀ x ∈ rest.flatMap leafRibbons, x ∈ m.2.1.map Prod.fst := fun x hx =>
    names x (List.mem_append_right _ (List.mem_cons_of_mem _ (by
      rw [List.flatMap_cons]; exact List.mem_append_right _ hx)))
  have ne₁ : ∀ j j', sweepName base (k+1) j ≠ sweepName base k j' := fun j j' h => by
    have := (sweepName_injective base h).1; omega
  refine ⟨fun e he => ?_,fun e he => ?_,
    T.leafOld_old (macroWord m) rest fun g hg => (St.leaves g (List.mem_cons_of_mem _ hg)).1,
    inF _ (by simp [leafRibbons,linkEnd_mem]),
    T.single_not_old (T.strand_notOld f.shore) ((St.leaves f List.mem_cons_self).1.chain.1 _ (linkEnd_mem _ _)),
    fun a c h => by have := (sweepName_injective base h).2; omega,
    fun j => ⟨fun h => ?_,ne₁ _ _,ne₁ _ _,ne₁ _ _,fun e _ => ne₁ _ _⟩⟩
  · rcases List.mem_cons.mp he with rfl | he
    · exact inF _ (by simp [leafRibbons])
    · exact inRest e ((pathInternal_sublist rest).subset he)
  · obtain ⟨g,hg,he⟩ := List.mem_flatMap.mp he
    exact inRest e (List.mem_flatMap.mpr ⟨g,hg,leafOld_mem_ribbons g e he⟩)
  · rcases St.fresh _ h with h' | ⟨k',j',hk',h'⟩
    · have := sweepName_ge base (k+1) (3 + j); omega
    · have := (sweepName_injective base h').1; omega

/-- **The replay of the pass of the first leaf of a state** (Section 14): `replaysOn_passOpt` with its inputs
from the state. The labelled letters change only on the slots from `3` on of the steps `k` and `k + 1`; they stay empty
on the cut piece `sweepName base (k+1) 0` and the fresh ribbon `sweepName base k 0` of the slide to `V` and on the names
of the later steps. -/
theorem sweepCore_pass_replays (m : Macro) (s : Bool) (U : SlideSide) (VN : List MacroVertex) (VNames VOthers : List ℕ)
    (uIn vIn : ℕ) (f : FringeLeaf) (rest : List FringeLeaf) (base e₀ k : ℕ) (X : List MacroVertex)
    (St : T.SweepCore m s U VN VNames VOthers uIn f.hostIn vIn (f :: rest) base e₀ k X) (hf : f.shore = !s)
    (L : ℕ → LabelledWord) (rep : ReplaysOn T.oldLetters m L)
    (empty : ∀ k' j, k ≤ k' → L (sweepName base k' j) = []) :
    ReplaysOn T.oldLetters (T.passOpt m (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn
        f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀)
      (replayRecord L (if rest = [] then [] else passEvents (fun e => (macroWord m e).length)
        (fun j => sweepName base (k+1) (3 + j)) (sweepPassName base k rest) rest (sweepName base k 4)
        (sweepName base k 5))) ∧
    (∀ x, (∀ j, x ≠ sweepName base k (3 + j)) → (∀ j, x ≠ sweepName base (k+1) (3 + j)) →
      replayRecord L (if rest = [] then [] else passEvents (fun e => (macroWord m e).length)
        (fun j => sweepName base (k+1) (3 + j)) (sweepPassName base k rest) rest (sweepName base k 4)
        (sweepName base k 5)) x = L x) ∧
    replayRecord L (if rest = [] then [] else passEvents (fun e => (macroWord m e).length)
        (fun j => sweepName base (k+1) (3 + j)) (sweepPassName base k rest) rest (sweepName base k 4)
        (sweepName base k 5)) (sweepName base (k+1) 0) = [] ∧
    replayRecord L (if rest = [] then [] else passEvents (fun e => (macroWord m e).length)
        (fun j => sweepName base (k+1) (3 + j)) (sweepPassName base k rest) rest (sweepName base k 4)
        (sweepName base k 5)) (sweepName base k 0) = [] ∧
    ∀ k' j, k + 2 ≤ k' → replayRecord L (if rest = [] then [] else passEvents (fun e => (macroWord m e).length)
        (fun j => sweepName base (k+1) (3 + j)) (sweepPassName base k rest) rest (sweepName base k 4)
        (sweepName base k 5)) (sweepName base k' j) = [] := by
  obtain ⟨-,-,-,-,freshNew,ndP⟩ := T.sweepCore_pass_data m s U VN VNames VOthers uIn vIn f rest base e₀ k X St hf
  obtain ⟨inI,oldsIn,oldsOld,inℓ,ℓWord,inj,tmpOut⟩ :=
    T.sweepCore_pass_inputs m s U VN VNames VOthers uIn vIn f rest base e₀ k X St
  obtain ⟨rep₁,off₁⟩ := T.replaysOn_passOpt m (NamesOK.of_wellFormed St.wf) (!s) (sweepPassName base k rest) rest
    (linkEnd f.leg f.links) f.hostIn vIn f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀
    freshNew ndP inI oldsIn inℓ ℓWord oldsOld (fun j => sweepName base (k+1) (3 + j)) inj L rep
    (fun j => empty (k+1) (3 + j) (by omega)) (empty k 4 le_rfl) (empty k 5 le_rfl) (fun e _ => empty k _ le_rfl)
    (fun j => ⟨(tmpOut j).1,(tmpOut j).2.1,(tmpOut j).2.2.1,(tmpOut j).2.2.2.2⟩)
  have off : ∀ x, (∀ j, x ≠ sweepName base k (3 + j)) → (∀ j, x ≠ sweepName base (k+1) (3 + j)) →
      replayRecord L (if rest = [] then [] else passEvents (fun e => (macroWord m e).length)
        (fun j => sweepName base (k+1) (3 + j)) (sweepPassName base k rest) rest (sweepName base k 4)
        (sweepName base k 5)) x = L x := fun x h₁ h₂ => off₁ x (h₁ 1) (h₁ 2) (fun h => by
    obtain ⟨e,-,he⟩ := List.mem_map.mp h
    exact h₁ (3 + (rest.flatMap leafOld).idxOf e) (he.symm.trans (congrArg (sweepName base k) (by omega)))) h₂
  refine ⟨rep₁,off,?_,?_,fun k' j hk => ?_⟩
  · rw [off _ (fun j h => by have := (sweepName_injective base h).1; omega)
      (fun j h => by have := (sweepName_injective base h).2; omega)]
    exact empty (k+1) 0 (by omega)
  · rw [off _ (fun j h => by have := (sweepName_injective base h).2; omega)
      (fun j h => by have := (sweepName_injective base h).1; omega)]
    exact empty k 0 le_rfl
  · rw [off _ (fun j' h => by have := (sweepName_injective base h).1; omega)
      (fun j' h => by have := (sweepName_injective base h).1; omega)]
    exact empty k' j (by omega)

/-- **The replay of the sweep** (for Lemma 14.13): labelled words that reproduce the ribbons of old letters of a state
of the sweep at the step `k`, and are empty on the names of the steps from `k` on, reproduce those of the drawing at the
end of the sweep after its events; the events change no label off the names of the steps from `k` to `k + 2n`. -/
theorem sweep_replays (s : Bool) (base e₀ : ℕ) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) :
    ∀ (n k : ℕ) (fs : List FringeLeaf) (m : Macro) (U V : SlideSide) (uIn uOut vIn : ℕ) (X : List MacroVertex),
      fs.length ≤ n → T.SweepState m s U V uIn uOut vIn fs base e₀ k X →
      ∀ L : ℕ → LabelledWord, ReplaysOn T.oldLetters m L → (∀ k' j, k ≤ k' → L (sweepName base k' j) = []) →
        ReplaysOn T.oldLetters (T.sweep s base e₀ n k fs m U V uIn vIn)
          (replayRecord L (T.sweepEvents s base e₀ n k fs m U V uIn vIn)) ∧
        ∀ x, (∀ k' j, k ≤ k' → k' < k + 2 * n → x ≠ sweepName base k' j) →
          replayRecord L (T.sweepEvents s base e₀ n k fs m U V uIn vIn) x = L x := by
  intro n
  induction n with
  | zero => intro k fs m U V uIn uOut vIn X _ _ L rep _; exact ⟨rep,fun _ _ => rfl⟩
  | succ n ih =>
      intro k fs m U V uIn uOut vIn X len St L rep empty
      rcases fs with _ | ⟨f,rest⟩
      · exact ⟨rep,fun _ _ => rfl⟩
      have lenRest : rest.length ≤ n := by simpa using len
      by_cases hf : f.shore = s
      · -- a slide to `U`
        have es := T.sweep_after s base e₀ n k f rest m U V uIn vIn hf
        have ee := T.sweepEvents_after s base e₀ n k f rest m U V uIn vIn hf
        have St' := T.sweepState_afterJ_next m s U V uIn uOut vIn f rest base e₀ k X St hf
        obtain ⟨fin,-⟩ := St.path
        subst fin
        obtain ⟨nd,-,-⟩ := T.sweepCore_after_data m s U _ _ _ uIn vIn f rest base e₀ k X (St.toCore T)
        obtain ⟨inM,notOld⟩ := T.sweepCore_after_inputs m s U _ _ _ uIn vIn f rest base e₀ k X (St.toCore T)
        obtain ⟨rep₁,off₁⟩ := T.replaysOn_slideAfterJ m s f U uIn base k e₀ nd inM
          (sweepName_not_mem m base k St.fresh)
          (T.sweepCore_afterJ_new m s U _ _ _ uIn f.hostIn vIn f rest base e₀ k X (St.toCore T))
          St.wordsU.2.2.2.2.1 notOld L rep (empty k 0 le_rfl) (empty k 3 le_rfl)
        obtain ⟨repN,offN⟩ := ih (k+1) rest _ _ V uIn f.hostOut vIn _ lenRest St' _ rep₁ (fun k' j hk => by
          rw [off₁ _ (fun h => by have := (sweepName_injective base h).1; omega)
            (fun h => by have := (sweepName_injective base h).1; omega)]
          exact empty k' j (by omega))
        rw [es,ee,replayRecord_append]
        refine ⟨repN,fun x hx => ?_⟩
        rw [offN x (fun k' j h₁ h₂ => hx k' j (by omega) (by omega)),
          off₁ x (hx k 0 le_rfl (by omega)) (hx k 3 le_rfl (by omega))]
      · -- a pass and a slide to `V`
        have hf' : f.shore = !s := by cases hs : f.shore <;> cases s <;> simp_all
        have es := T.sweep_pass s base e₀ n k f rest m U V uIn vIn hf
        have ee := T.sweepEvents_pass s base e₀ n k f rest m U V uIn vIn hf
        obtain ⟨fin,-⟩ := St.path
        subst fin
        -- the pass
        obtain ⟨rep₁,off₁,empty10,emptyJ,later⟩ :=
          T.sweepCore_pass_replays m s U _ _ _ uIn vIn f rest base e₀ k X (St.toCore T) hf' L rep empty
        obtain ⟨X₁,St₁⟩ := T.sweepState_passOpt_next m s U V uIn vIn f rest base e₀ k X St hf' mates
        have yoNew := T.sweepState_pass_yoNew m s U V uIn f.hostIn vIn f rest base e₀ k X St
        rw [es,ee]
        set σ := sweepPassName base k rest with hσ
        set m₁ := T.passOpt m (!s) σ rest (linkEnd f.leg f.links) f.hostIn vIn f.hostOut (sweepName base k 3)
          (sweepName base k 4) (sweepName base k 5) e₀ with hm₁
        set f' := passedLeaf rest f (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) vIn with hf'd
        set Ep := (if rest = [] then [] else passEvents (fun e => (macroWord m e).length)
          (fun j => sweepName base (k+1) (3 + j)) σ rest (sweepName base k 4) (sweepName base k 5)) with hEp
        set L₁ := replayRecord L Ep with hL₁
        -- the slide of the passed leaf
        obtain ⟨nd₁,-,-⟩ := T.sweepState_before_data m₁ s U V uIn f.hostIn _ f' base e₀ (k+1) _ St₁
        obtain ⟨inM₁,oldY,notOld⟩ := T.sweepState_before_inputs m₁ s U V uIn f.hostIn vIn _ f' base e₀ (k+1) _ St₁
        obtain ⟨rep₂,off₂⟩ := T.replaysOn_slideBeforeJ m₁ s f' V uIn vIn base k e₀ nd₁ inM₁
          (sweepName_not_mem m₁ base (k+1) St₁.fresh) yoNew
          (T.sweepState_beforeJ_new m₁ s U V uIn f.hostIn vIn _ f' base e₀ k _ St₁ yoNew) oldY notOld L₁ rep₁
          empty10 emptyJ
        -- the rest of the sweep
        have St₂ := T.sweepState_beforeJ_next m₁ s U V uIn f.hostIn vIn _ f' base e₀ k _ St₁ hf' yoNew
        obtain ⟨repN,offN⟩ := ih (k+2) _ _ U _ uIn f.hostIn _ _ (by
          rw [shiftPath_length,List.length_map]; exact lenRest) St₂ _ rep₂ (fun k' j hk => by
            rw [off₂ _ (fun h => by have := (sweepName_injective base h).1; omega)
              (fun h => by have := (sweepName_injective base h).1; omega)]
            exact later k' j (by omega))
        rw [replayRecord_append,replayRecord_append,← hL₁]
        refine ⟨repN,fun x hx => ?_⟩
        rw [offN x (fun k' j h₁ h₂ => hx k' j (by omega) (by omega)),
          off₂ x (hx (k+1) 0 (by omega) (by omega)) (hx k 0 le_rfl (by omega)),
          off₁ x (fun j => hx k (3 + j) le_rfl (by omega)) (fun j => hx (k+1) (3 + j) (by omega) (by omega))]

end ReplayTable

end SymPlGH.Record.Direct
