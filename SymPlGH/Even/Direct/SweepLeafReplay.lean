module

public import SymPlGH.Even.Direct.Leaf.LeafSteps
public import SymPlGH.Even.Direct.Leaf.LeafStepOld

/-!
# The leaf-labelled replay through the slides, the junctions, the grafts and the deletions

See Lemmas 14.9 and 14.23. A step that
rewrites a region keeps the leaf-labelled replay when every new ribbon of old letters receives the leaf-labelled word
at its address (`LeafReplaysOn.replaceRegion_of`), in particular when it takes the address of a ribbon whose labels
the replay copies onto it (`LeafReplaysOn.replaceRegion_copies`). So the junction after a strip (`leafReplaysOn_junctionAfter`), the plane slides and the slides
with their junctions (`leafReplaysOn_slideAfterPlane`, `leafReplaysOn_slideAfterJ`, `leafReplaysOn_slideBeforePlane`,
`leafReplaysOn_slideBeforeJ`), the grafts (`leafReplaysOn_graftAfter`, `leafReplaysOn_graftBefore`), the contraction
of a chain and the deletions of a corner (`LeafReplaysOn.dropChain`, `LeafReplaysOn.deleteLoop`,
`LeafReplaysOn.deleteLoneCorner`) keep it, as they keep the replay of the words.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-- **A rewritten region keeps the leaf-labelled replay** when a kept ribbon keeps its labels and every new ribbon whose
word is of old letters receives the leaf-labelled word at its address. -/
theorem LeafReplaysOn.replaceRegion_of {oldLetters : List ℕ} {m : Macro} {L L' : ℕ → LabelledWord}
    (rep : LeafReplaysOn oldLetters m L) (R R' : List MacroVertex) (I : List ℕ) (fresh : List (ℕ × ℕ))
    (nd : (fresh.map Prod.fst).Nodup) (hf : ∀ x ∈ fresh.map Prod.fst, x ∈ m.2.1.map Prod.fst → x ∈ I)
    (keep : ∀ e ∈ m.2.1.map Prod.fst, e ∉ I → e ∉ fresh.map Prod.fst → L' e = L e)
    (new : ∀ p ∈ fresh, (∀ a ∈ m.1.word p.2, a.1 ∈ oldLetters) → L' p.1 = m.1.leafWord p.2) :
    LeafReplaysOn oldLetters (m.replaceRegion R R' I fresh) L' := by
  intro e he hold
  rcases (mem_names_replaceRegion m R R' I fresh e).mp he with ⟨hm, hI⟩ | hF
  · by_cases hfr : e ∈ fresh.map Prod.fst
    · exact absurd (hf e hfr hm) hI
    · rw [macroWord_replaceRegion m R R' I fresh e hI hfr] at hold
      rw [Macro.leafWord_replaceRegion m R R' I fresh e hI hfr, keep e hm hI hfr]
      exact rep e hm hold
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hF
    rw [macroWord_replaceRegion_fresh m R R' I fresh nd p.1 p.2 hp (hf _ hF)] at hold
    rw [Macro.leafWord_replaceRegion_fresh m R R' I fresh nd p.1 p.2 hp (hf _ hF)]
    exact new p hp hold

/-- **A rewritten region whose new ribbons of old letters copy addresses keeps the leaf-labelled replay**: a kept
ribbon keeps its labels, and every new ribbon whose word is of old letters stands at the address of a ribbon whose
labels it receives. -/
theorem LeafReplaysOn.replaceRegion_copies {oldLetters : List ℕ} {m : Macro} {L L' : ℕ → LabelledWord}
    (rep : LeafReplaysOn oldLetters m L) (R R' : List MacroVertex) (I : List ℕ) (fresh : List (ℕ × ℕ))
    (nd : (fresh.map Prod.fst).Nodup) (hf : ∀ x ∈ fresh.map Prod.fst, x ∈ m.2.1.map Prod.fst → x ∈ I)
    (keep : ∀ e ∈ m.2.1.map Prod.fst, e ∉ I → e ∉ fresh.map Prod.fst → L' e = L e)
    (copies : ∀ p ∈ fresh, (∀ a ∈ m.1.word p.2, a.1 ∈ oldLetters) →
      ∃ x ∈ m.2.1.map Prod.fst, p.2 = m.address x ∧ L' p.1 = L x) :
    LeafReplaysOn oldLetters (m.replaceRegion R R' I fresh) L' := by
  refine rep.replaceRegion_of R R' I fresh nd hf keep fun p hp hold => ?_
  obtain ⟨x, hx, ha, hL⟩ := copies p hp hold
  rw [hL, ha]
  exact rep x hx (by rw [macroWord_eq_address, ← ha]; exact hold)

/-- The leaf-labelled word of a ribbon has the length of its word. -/
theorem Macro.length_leafWord (m : Macro) (e : ℕ) : (m.leafWord e).length = (macroWord m e).length := by
  rw [← Macro.map_fst_leafWord, List.length_map]

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The leaf-labelled replay of a junction after a strip** (Section 14): the fresh ribbon `yo` receives the
labels of `y`; no other label changes. -/
theorem leafReplaysOn_junctionAfter (m : Macro) (label legIn yIn y legOut yo e₀ : ℕ) (L : ℕ → LabelledWord)
    (rep : LeafReplaysOn T.oldLetters m L) (repY : L y = m.leafWord y)
    (new : yo ∉ m.2.1.map Prod.fst) (empty : L yo = []) (ne : y ≠ yo) :
    LeafReplaysOn T.oldLetters (m.junctionAfter label legIn yIn y legOut yo e₀)
      (replayRecord L (slideEvents (fun e => (macroWord m e).length) y yo)) ∧
    replayRecord L (slideEvents (fun e => (macroWord m e).length) y yo) yo = L y ∧
    ∀ x, x ≠ yo → replayRecord L (slideEvents (fun e => (macroWord m e).length) y yo) x = L x := by
  have len : (L y).length ≤ (macroWord m y).length := by rw [repY, Macro.length_leafWord]
  obtain ⟨w, o⟩ := replay_slideEvents (fun e => (macroWord m e).length) y yo L len ne empty
  refine ⟨?_, w, o⟩
  unfold Macro.junctionAfter
  intro e he hold
  rcases (mem_names_replaceRegion m _ _ [] [(yo, m.address y)] e).mp he with ⟨hm, -⟩ | hF
  · have hne : e ≠ yo := fun h => new (h ▸ hm)
    have hfr : e ∉ [(yo, m.address y)].map Prod.fst := by simpa using hne
    rw [macroWord_replaceRegion m _ _ [] _ e (by simp) hfr] at hold
    rw [Macro.leafWord_replaceRegion m _ _ [] _ e (by simp) hfr, o e hne]
    exact rep e hm hold
  · simp only [List.map_cons, List.map_nil, List.mem_singleton] at hF
    rw [hF, Macro.leafWord_replaceRegion_fresh m _ _ [] _ (by simp) yo (m.address y) (by simp)
      (fun h => absurd h new), w, repY]
    rfl

/-- **The leaf-labelled replay of a plane slide to `U`** (Section 14): the cut piece `S_k,0` receives the labels
and the leaf-labelled word of the wire `U.y₁`; the other new ribbons carry a physical letter or copy the labels of the
ribbons whose addresses they take; no other label changes. -/
theorem leafReplaysOn_slideAfterPlane (m : Macro) (s : Bool) (f : FringeLeaf) (U : SlideSide) (uIn base k : ℕ)
    (nd : (U.n :: U.r :: U.ℓ :: U.y₁ :: U.y₂ :: sweepName base k 0 :: f.hostOut :: U.bin :: U.bout ::
      sweepName base k 1 :: sweepName base k 2 :: uIn :: f.hostIn :: f.input ::
      (linkLegs f.leg f.links ++ chainYs f.links)).Nodup)
    (inM : ∀ x ∈ U.n :: U.r :: U.ℓ :: U.y₁ :: U.bin :: f.hostIn :: linkLegs f.leg f.links, x ∈ m.2.1.map Prod.fst)
    (new : ∀ j, sweepName base k j ∉ m.2.1.map Prod.fst)
    (oldY : ∀ a ∈ macroWord m U.y₁, a.1 ∈ T.oldLetters)
    (notOld : ∀ x ∈ [f.hostIn,U.bin,f.leg], ∃ a ∈ macroWord m x, a.1 ∉ T.oldLetters)
    (L : ℕ → LabelledWord) (rep : LeafReplaysOn T.oldLetters m L) (empty0 : L (sweepName base k 0) = []) :
    LeafReplaysOn T.oldLetters (T.slideAfterPlane m s f U.ℓ U.n U.r U.y₁ U.y₂ (sweepName base k 0) uIn f.hostIn
        f.hostOut U.bin U.bout (sweepName base k 1) (sweepName base k 2) U.others)
      (replayRecord L (slideEvents (fun e => (macroWord m e).length) U.y₁ (sweepName base k 0))) ∧
    replayRecord L (slideEvents (fun e => (macroWord m e).length) U.y₁ (sweepName base k 0)) (sweepName base k 0) =
      L U.y₁ ∧
    (∀ x, x ≠ sweepName base k 0 →
      replayRecord L (slideEvents (fun e => (macroWord m e).length) U.y₁ (sweepName base k 0)) x = L x) ∧
    (T.slideAfterPlane m s f U.ℓ U.n U.r U.y₁ U.y₂ (sweepName base k 0) uIn f.hostIn f.hostOut U.bin U.bout
      (sweepName base k 1) (sweepName base k 2) U.others).leafWord (sweepName base k 0) = m.leafWord U.y₁ := by
  have inY : U.y₁ ∈ m.2.1.map Prod.fst := inM _ (by simp)
  have inBin : U.bin ∈ m.2.1.map Prod.fst := inM _ (by simp)
  have y0 : U.y₁ ≠ sweepName base k 0 := fun e => new 0 (e ▸ inY)
  have notS : ∀ {x : ℕ} (j : ℕ), x ∈ m.2.1.map Prod.fst → x ≠ sweepName base k j := fun j hx e => new j (e ▸ hx)
  -- the continuation onto the cut piece
  have lenY : (L U.y₁).length ≤ (macroWord m U.y₁).length := by
    rw [rep U.y₁ inY oldY, Macro.length_leafWord]
  obtain ⟨w₁,o₁⟩ := replay_slideEvents (fun e => (macroWord m e).length) U.y₁ (sweepName base k 0) L lenY y0 empty0
  set L₁ := replayRecord L (slideEvents (fun e => (macroWord m e).length) U.y₁ (sweepName base k 0)) with hL₁
  -- the rewritten region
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
  set m₀ := m.replaceRegion (T.slideAfterOld s f U.ℓ U.n U.r U.y₁ U.y₂ uIn f.hostIn U.bin U.bout U.others)
    (T.slideNewNodesAfterPlane s f U.ℓ U.n U.r U.y₁ U.y₂ (sweepName base k 0) uIn f.hostOut U.bin U.bout
      (sweepName base k 1) (sweepName base k 2) U.others)
    (U.n :: U.r :: U.ℓ :: f.hostIn :: linkLegs f.leg f.links)
    (slideFresh m f U.n U.r U.ℓ (sweepName base k 0) U.y₁ (sweepName base k 1) f.hostIn (sweepName base k 2))
    with hm₀
  have rep₀ : LeafReplaysOn T.oldLetters m₀ L₁ := by
    refine rep.replaceRegion_copies _ _ _ _ ndF hfF (fun e he _ _ => o₁ e (notS 0 he)) (fun p hp hold => ?_)
    unfold slideFresh at hp
    simp only [List.mem_append,List.mem_cons,List.mem_map,List.not_mem_nil,or_false] at hp
    rcases hp with ((rfl | rfl | rfl | rfl | rfl) | ⟨x,hx,rfl⟩) | rfl
    · exact ⟨_, inM _ (by simp), rfl, o₁ _ (notS 0 (inM _ (by simp)))⟩
    · exact ⟨_, inM _ (by simp), rfl, o₁ _ (notS 0 (inM _ (by simp)))⟩
    · exact ⟨_, inM _ (by simp), rfl, o₁ _ (notS 0 (inM _ (by simp)))⟩
    · exact ⟨_, inY, rfl, w₁⟩
    · exact absurd hold (notAll _ (by simp))
    · have hxM : x ∈ m.2.1.map Prod.fst := inM _ (by simp [hx])
      exact ⟨x, hxM, rfl, o₁ _ (notS 0 hxM)⟩
    · exact absurd hold (notAll _ (by simp))
  -- the exchange of the two host ribbons
  have fix : ∀ e ∈ m₀.2.1.map Prod.fst, (∀ x ∈ macroWord m₀ e, x.1 ∈ T.oldLetters) →
      Equiv.swap (sweepName base k 1) U.bin e = e := by
    intro e _ hold
    by_cases e₁ : e = sweepName base k 1
    · subst e₁
      rw [hm₀, macroWord_replaceRegion_fresh m _ _ _ _ ndF (sweepName base k 1) (m.address f.hostIn)
        (by simp [slideFresh]) (fun h => absurd h (new 1))] at hold
      exact absurd hold (notAll _ (by simp))
    by_cases e₂ : e = U.bin
    · subst e₂
      rw [hm₀, macroWord_replaceRegion m _ _ _ _ U.bin binOut binFresh] at hold
      exact absurd hold (notAll _ (by simp))
    exact Equiv.swap_apply_of_ne_of_ne e₁ e₂
  have rep₁ := rep₀.rename _ (Equiv.swap (sweepName base k 1) U.bin).injective fix
  -- the cut piece reads the leaf-labelled word of `U.y₁`
  have new0₁ : (T.slideAfterPlane m s f U.ℓ U.n U.r U.y₁ U.y₂ (sweepName base k 0) uIn f.hostIn f.hostOut U.bin
      U.bout (sweepName base k 1) (sweepName base k 2) U.others).leafWord (sweepName base k 0) = m.leafWord U.y₁ := by
    rw [slideAfterPlane, Macro.leafWord_rename_swap, Equiv.swap_apply_of_ne_of_ne (by
        intro h; have := (sweepName_injective base h).2; omega) (fun h => notS 0 inBin h.symm),
      Macro.leafWord_replaceRegion_fresh m _ _ _ _ ndF (sweepName base k 0) (m.address U.y₁) (by simp [slideFresh])
        (fun h => absurd h (new 0))]
    rfl
  exact ⟨rep₁, w₁, o₁, new0₁⟩

/-- **The leaf-labelled replay of a slide to `U` with its junction** (Section 14): the cut piece `S_k,0` receives
the labels of the wire `U.y₁` and the fresh ribbon `S_k,3` of the junction those of the cut piece; no other label
changes. -/
theorem leafReplaysOn_slideAfterJ (m : Macro) (s : Bool) (f : FringeLeaf) (U : SlideSide) (uIn base k e₀ : ℕ)
    (nd : (U.n :: U.r :: U.ℓ :: U.y₁ :: U.y₂ :: sweepName base k 0 :: f.hostOut :: U.bin :: U.bout ::
      sweepName base k 1 :: sweepName base k 2 :: uIn :: f.hostIn :: f.input ::
      (linkLegs f.leg f.links ++ chainYs f.links)).Nodup)
    (inM : ∀ x ∈ U.n :: U.r :: U.ℓ :: U.y₁ :: U.bin :: f.hostIn :: linkLegs f.leg f.links, x ∈ m.2.1.map Prod.fst)
    (new : ∀ j, sweepName base k j ∉ m.2.1.map Prod.fst)
    (new3 : sweepName base k 3 ∉ (T.slideAfterPlane m s f U.ℓ U.n U.r U.y₁ U.y₂ (sweepName base k 0) uIn f.hostIn
      f.hostOut U.bin U.bout (sweepName base k 1) (sweepName base k 2) U.others).2.1.map Prod.fst)
    (oldY : ∀ a ∈ macroWord m U.y₁, a.1 ∈ T.oldLetters)
    (notOld : ∀ x ∈ [f.hostIn,U.bin,f.leg], ∃ a ∈ macroWord m x, a.1 ∉ T.oldLetters)
    (L : ℕ → LabelledWord) (rep : LeafReplaysOn T.oldLetters m L)
    (empty0 : L (sweepName base k 0) = []) (empty3 : L (sweepName base k 3) = []) :
    LeafReplaysOn T.oldLetters (T.slideAfterJ m s f U uIn base k e₀)
      (replayRecord L (slideEvents (fun e => (macroWord m e).length) U.y₁ (sweepName base k 0) ++
        slideEvents (fun e => (macroWord (T.slideAfterPlane m s f U.ℓ U.n U.r U.y₁ U.y₂ (sweepName base k 0) uIn
          f.hostIn f.hostOut U.bin U.bout (sweepName base k 1) (sweepName base k 2) U.others) e).length)
          (sweepName base k 0) (sweepName base k 3))) ∧
      ∀ x, x ≠ sweepName base k 0 → x ≠ sweepName base k 3 →
        replayRecord L (slideEvents (fun e => (macroWord m e).length) U.y₁ (sweepName base k 0) ++
          slideEvents (fun e => (macroWord (T.slideAfterPlane m s f U.ℓ U.n U.r U.y₁ U.y₂ (sweepName base k 0) uIn
            f.hostIn f.hostOut U.bin U.bout (sweepName base k 1) (sweepName base k 2) U.others) e).length)
            (sweepName base k 0) (sweepName base k 3)) x = L x := by
  obtain ⟨rep₁, w₁, o₁, new0₁⟩ := T.leafReplaysOn_slideAfterPlane m s f U uIn base k nd inM new oldY notOld L rep
    empty0
  have inY : U.y₁ ∈ m.2.1.map Prod.fst := inM _ (by simp)
  have ne03 : sweepName base k 0 ≠ sweepName base k 3 := fun h => by
    have := (sweepName_injective base h).2; omega
  obtain ⟨rep₂, -, o₂⟩ := T.leafReplaysOn_junctionAfter _ (T.strip f.shore) (linkEnd f.leg f.links) U.y₁
    (sweepName base k 0) (sweepName base k 2) (sweepName base k 3) e₀ _ rep₁
    (by rw [w₁, new0₁]; exact rep U.y₁ inY oldY) new3 (by rw [o₁ _ ne03.symm]; exact empty3) ne03
  rw [replayRecord_append]
  exact ⟨rep₂, fun x h0 h3 => by rw [o₂ x h3, o₁ x h0]⟩

/-- **The leaf-labelled replay of a plane slide to `V`** (Section 14): the cut piece `S_{k+1},0` receives the
labels of the wire `V.y₂`, which keeps its leaf-labelled word; no other label changes. -/
theorem leafReplaysOn_slideBeforePlane (m : Macro) (s : Bool) (f : FringeLeaf) (V : SlideSide) (uIn vIn base k : ℕ)
    (nd : (V.n :: V.r :: V.ℓ :: V.y₁ :: V.y₂ :: sweepName base (k+1) 0 :: uIn :: V.bin :: V.bout ::
      sweepName base (k+1) 1 :: sweepName base (k+1) 2 :: f.hostIn :: vIn :: f.input ::
      (linkLegs f.leg f.links ++ chainYs f.links)).Nodup)
    (inM : ∀ x ∈ V.n :: V.r :: V.ℓ :: V.y₂ :: V.bout :: vIn :: linkLegs f.leg f.links, x ∈ m.2.1.map Prod.fst)
    (new : ∀ j, sweepName base (k+1) j ∉ m.2.1.map Prod.fst)
    (oldY : ∀ a ∈ macroWord m V.y₂, a.1 ∈ T.oldLetters)
    (notOld : ∀ x ∈ [vIn,V.bout,f.leg], ∃ a ∈ macroWord m x, a.1 ∉ T.oldLetters)
    (L : ℕ → LabelledWord) (rep : LeafReplaysOn T.oldLetters m L) (empty0 : L (sweepName base (k+1) 0) = []) :
    LeafReplaysOn T.oldLetters (T.slideBeforePlane m (!s) f V.ℓ V.n V.r V.y₁ V.y₂ (sweepName base (k+1) 0) f.hostIn
        vIn uIn V.bin V.bout (sweepName base (k+1) 1) (sweepName base (k+1) 2) V.others)
      (replayRecord L (slideEvents (fun e => (macroWord m e).length) V.y₂ (sweepName base (k+1) 0))) ∧
    replayRecord L (slideEvents (fun e => (macroWord m e).length) V.y₂ (sweepName base (k+1) 0))
      (sweepName base (k+1) 0) = L V.y₂ ∧
    (∀ x, x ≠ sweepName base (k+1) 0 →
      replayRecord L (slideEvents (fun e => (macroWord m e).length) V.y₂ (sweepName base (k+1) 0)) x = L x) ∧
    (T.slideBeforePlane m (!s) f V.ℓ V.n V.r V.y₁ V.y₂ (sweepName base (k+1) 0) f.hostIn vIn uIn V.bin V.bout
      (sweepName base (k+1) 1) (sweepName base (k+1) 2) V.others).leafWord V.y₂ = m.leafWord V.y₂ := by
  have inY : V.y₂ ∈ m.2.1.map Prod.fst := inM _ (by simp)
  have notS : ∀ {x : ℕ} (j : ℕ), x ∈ m.2.1.map Prod.fst → x ≠ sweepName base (k+1) j := fun j hx e =>
    new j (e ▸ hx)
  have y0 : V.y₂ ≠ sweepName base (k+1) 0 := notS 0 inY
  -- the continuation onto the cut piece
  have lenY : (L V.y₂).length ≤ (macroWord m V.y₂).length := by
    rw [rep V.y₂ inY oldY, Macro.length_leafWord]
  obtain ⟨w₁,o₁⟩ := replay_slideEvents (fun e => (macroWord m e).length) V.y₂ (sweepName base (k+1) 0) L lenY y0
    empty0
  set L₁ := replayRecord L (slideEvents (fun e => (macroWord m e).length) V.y₂ (sweepName base (k+1) 0)) with hL₁
  -- the rewritten region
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
  set m₀ := m.replaceRegion (T.slideBeforeOldPlane (!s) f V.ℓ V.n V.r V.y₁ V.y₂ vIn uIn V.bin V.bout V.others)
    (T.slideNewNodesPlane (!s) f V.ℓ V.n V.r V.y₁ V.y₂ (sweepName base (k+1) 0) f.hostIn uIn V.bin V.bout
      (sweepName base (k+1) 1) (sweepName base (k+1) 2) V.others)
    (V.n :: V.r :: V.ℓ :: vIn :: linkLegs f.leg f.links)
    (slideFresh m f V.n V.r V.ℓ (sweepName base (k+1) 0) V.y₂ (sweepName base (k+1) 1) vIn
      (sweepName base (k+1) 2)) with hm₀
  have rep₀ : LeafReplaysOn T.oldLetters m₀ L₁ := by
    refine rep.replaceRegion_copies _ _ _ _ ndF hfF (fun e he _ _ => o₁ e (notS 0 he)) (fun p hp hold => ?_)
    unfold slideFresh at hp
    simp only [List.mem_append,List.mem_cons,List.mem_map,List.not_mem_nil,or_false] at hp
    rcases hp with ((rfl | rfl | rfl | rfl | rfl) | ⟨x,hx,rfl⟩) | rfl
    · exact ⟨_, inM _ (by simp), rfl, o₁ _ (notS 0 (inM _ (by simp)))⟩
    · exact ⟨_, inM _ (by simp), rfl, o₁ _ (notS 0 (inM _ (by simp)))⟩
    · exact ⟨_, inM _ (by simp), rfl, o₁ _ (notS 0 (inM _ (by simp)))⟩
    · exact ⟨_, inY, rfl, w₁⟩
    · exact absurd hold (notAll _ (by simp))
    · have hxM : x ∈ m.2.1.map Prod.fst := inM _ (by simp [hx])
      exact ⟨x, hxM, rfl, o₁ _ (notS 0 hxM)⟩
    · exact absurd hold (notAll _ (by simp))
  -- the exchange of the two host ribbons
  have fix : ∀ e ∈ m₀.2.1.map Prod.fst, (∀ x ∈ macroWord m₀ e, x.1 ∈ T.oldLetters) →
      Equiv.swap (sweepName base (k+1) 1) V.bout e = e := by
    intro e _ hold
    by_cases e₁ : e = sweepName base (k+1) 1
    · subst e₁
      rw [hm₀, macroWord_replaceRegion_fresh m _ _ _ _ ndF (sweepName base (k+1) 1) (m.address vIn)
        (by simp [slideFresh]) (fun h => absurd h (new 1))] at hold
      exact absurd hold (notAll _ (by simp))
    by_cases e₂ : e = V.bout
    · subst e₂
      rw [hm₀, macroWord_replaceRegion m _ _ _ _ V.bout (keepOut _ (by simp))
        (keepFresh _ (by simp) (inM _ (by simp)))] at hold
      exact absurd hold (notAll _ (by simp))
    exact Equiv.swap_apply_of_ne_of_ne e₁ e₂
  have rep₁ := rep₀.rename _ (Equiv.swap (sweepName base (k+1) 1) V.bout).injective fix
  -- the wire `V.y₂` keeps its leaf-labelled word through the slide
  have keepY : (T.slideBeforePlane m (!s) f V.ℓ V.n V.r V.y₁ V.y₂ (sweepName base (k+1) 0) f.hostIn vIn uIn V.bin
      V.bout (sweepName base (k+1) 1) (sweepName base (k+1) 2) V.others).leafWord V.y₂ = m.leafWord V.y₂ := by
    rw [slideBeforePlane, Macro.leafWord_rename_swap, Equiv.swap_apply_of_ne_of_ne (notS 1 inY)
        (fun h => by
          have := nodup_of_count_le nd (l' := [V.y₂,V.bout]) fun x => by
            simp only [List.count_cons,List.count_nil]; omega
          simp only [List.nodup_cons,List.mem_singleton,List.not_mem_nil,List.nodup_nil,and_true,
            not_false_eq_true] at this
          exact this h),
      Macro.leafWord_replaceRegion m _ _ _ _ V.y₂ (keepOut _ (by simp)) (keepFresh _ (by simp) inY)]
  exact ⟨rep₁, w₁, o₁, keepY⟩

/-- **The leaf-labelled replay of a slide to `V` with its junction** (Section 14): the cut piece `S_{k+1},0`
and the fresh ribbon `S_k,0` of the junction receive the labels of the wire `V.y₂`; no other label changes. -/
theorem leafReplaysOn_slideBeforeJ (m : Macro) (s : Bool) (f : FringeLeaf) (V : SlideSide) (uIn vIn base k e₀ : ℕ)
    (nd : (V.n :: V.r :: V.ℓ :: V.y₁ :: V.y₂ :: sweepName base (k+1) 0 :: uIn :: V.bin :: V.bout ::
      sweepName base (k+1) 1 :: sweepName base (k+1) 2 :: f.hostIn :: vIn :: f.input ::
      (linkLegs f.leg f.links ++ chainYs f.links)).Nodup)
    (inM : ∀ x ∈ V.n :: V.r :: V.ℓ :: V.y₂ :: V.bout :: vIn :: linkLegs f.leg f.links, x ∈ m.2.1.map Prod.fst)
    (new : ∀ j, sweepName base (k+1) j ∉ m.2.1.map Prod.fst) (newJ : sweepName base k 0 ∉ m.2.1.map Prod.fst)
    (new0 : sweepName base k 0 ∉ (T.slideBeforePlane m (!s) f V.ℓ V.n V.r V.y₁ V.y₂ (sweepName base (k+1) 0)
      f.hostIn vIn uIn V.bin V.bout (sweepName base (k+1) 1) (sweepName base (k+1) 2) V.others).2.1.map Prod.fst)
    (oldY : ∀ a ∈ macroWord m V.y₂, a.1 ∈ T.oldLetters)
    (notOld : ∀ x ∈ [vIn,V.bout,f.leg], ∃ a ∈ macroWord m x, a.1 ∉ T.oldLetters)
    (L : ℕ → LabelledWord) (rep : LeafReplaysOn T.oldLetters m L)
    (empty0 : L (sweepName base (k+1) 0) = []) (emptyJ : L (sweepName base k 0) = []) :
    LeafReplaysOn T.oldLetters (T.slideBeforeJ m s f V uIn vIn base k e₀)
      (replayRecord L (slideEvents (fun e => (macroWord m e).length) V.y₂ (sweepName base (k+1) 0) ++
        slideEvents (fun e => (macroWord (T.slideBeforePlane m (!s) f V.ℓ V.n V.r V.y₁ V.y₂ (sweepName base (k+1) 0)
          f.hostIn vIn uIn V.bin V.bout (sweepName base (k+1) 1) (sweepName base (k+1) 2) V.others) e).length)
          V.y₂ (sweepName base k 0))) ∧
      ∀ x, x ≠ sweepName base (k+1) 0 → x ≠ sweepName base k 0 →
        replayRecord L (slideEvents (fun e => (macroWord m e).length) V.y₂ (sweepName base (k+1) 0) ++
          slideEvents (fun e => (macroWord (T.slideBeforePlane m (!s) f V.ℓ V.n V.r V.y₁ V.y₂
            (sweepName base (k+1) 0) f.hostIn vIn uIn V.bin V.bout (sweepName base (k+1) 1) (sweepName base (k+1) 2)
            V.others) e).length) V.y₂ (sweepName base k 0)) x = L x := by
  obtain ⟨rep₁, -, o₁, keepY⟩ := T.leafReplaysOn_slideBeforePlane m s f V uIn vIn base k nd inM new oldY notOld L rep
    empty0
  have inY : V.y₂ ∈ m.2.1.map Prod.fst := inM _ (by simp)
  have y0 : V.y₂ ≠ sweepName base (k+1) 0 := fun e => new 0 (e ▸ inY)
  have yJ : V.y₂ ≠ sweepName base k 0 := fun h => newJ (h ▸ inY)
  obtain ⟨rep₂, -, o₂⟩ := T.leafReplaysOn_junctionAfter _ (T.strip f.shore) (linkEnd f.leg f.links)
    (sweepName base (k+1) 0) V.y₂ (sweepName base (k+1) 2) (sweepName base k 0) e₀ _ rep₁
    (by rw [o₁ _ y0, keepY]; exact rep V.y₂ inY oldY) new0
    (by rw [o₁ _ (fun h => by have := (sweepName_injective base h).1; omega)]; exact emptyJ) yJ
  rw [replayRecord_append]
  exact ⟨rep₂, fun x h0 hJ => by rw [o₂ x hJ, o₁ x h0]⟩

/-! ## The grafts, the contraction of a chain and the deletions -/

/-- **The leaf-labelled replay of a graft after the corner of `A`** (Section 14): the cut piece `y_m` receives
the labels and the leaf-labelled word of the wire `y₁`; the other fresh ribbons copy the labels of the ribbons whose
addresses they take, the new leg carrying a letter that is not old; no other label changes. -/
theorem leafReplaysOn_graftAfter (m : Macro) (s : Bool) (f : FringeLeaf) (ℓA nA y₁ y₂ ym hin hmid hout g : ℕ)
    (others : List ℕ) (nd : (nA :: ℓA :: ym :: (linkLegs f.leg f.links ++ [g])).Nodup)
    (inM : ∀ x ∈ nA :: ℓA :: y₁ :: linkLegs f.leg f.links, x ∈ m.2.1.map Prod.fst)
    (ymNew : ym ∉ m.2.1.map Prod.fst) (gNew : g ∉ m.2.1.map Prod.fst)
    (oldY : ∀ a ∈ macroWord m y₁, a.1 ∈ T.oldLetters) (legNotOld : ∃ a ∈ macroWord m f.leg, a.1 ∉ T.oldLetters)
    (L : ℕ → LabelledWord) (rep : LeafReplaysOn T.oldLetters m L) (empty : L ym = []) :
    LeafReplaysOn T.oldLetters (T.graftAfter m s f ℓA nA y₁ y₂ ym hin hmid hout g others)
      (replayRecord L (slideEvents (fun e => (macroWord m e).length) y₁ ym)) ∧
    replayRecord L (slideEvents (fun e => (macroWord m e).length) y₁ ym) ym = L y₁ ∧
    (∀ x, x ≠ ym → replayRecord L (slideEvents (fun e => (macroWord m e).length) y₁ ym) x = L x) ∧
    (T.graftAfter m s f ℓA nA y₁ y₂ ym hin hmid hout g others).leafWord ym = m.leafWord y₁ := by
  have inY : y₁ ∈ m.2.1.map Prod.fst := inM _ (by simp)
  have notYm : ∀ {x : ℕ}, x ∈ m.2.1.map Prod.fst → x ≠ ym := fun hx e => ymNew (e ▸ hx)
  have lenY : (L y₁).length ≤ (macroWord m y₁).length := by rw [rep y₁ inY oldY, Macro.length_leafWord]
  obtain ⟨w₁,o₁⟩ := replay_slideEvents (fun e => (macroWord m e).length) y₁ ym L lenY (notYm inY) empty
  have ndF : ((graftFresh m f nA ℓA ym y₁ g).map Prod.fst).Nodup := by rw [graftFresh_names]; exact nd
  have hfF : ∀ x ∈ (graftFresh m f nA ℓA ym y₁ g).map Prod.fst, x ∈ m.2.1.map Prod.fst →
      x ∈ nA :: ℓA :: hmid :: linkLegs f.leg f.links := by
    intro x hx hm
    rw [graftFresh_names] at hx
    simp only [List.mem_cons,List.mem_append,List.mem_singleton,List.not_mem_nil,or_false] at hx ⊢
    rcases hx with h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact absurd h (notYm hm)
    · exact Or.inr (Or.inr (Or.inr h))
    · exact absurd (h ▸ hm) gNew
  refine ⟨?_, w₁, o₁, ?_⟩
  · refine rep.replaceRegion_copies _ _ _ _ ndF hfF (fun e he _ _ => o₁ e (notYm he)) (fun p hp hold => ?_)
    unfold graftFresh at hp
    simp only [List.mem_append,List.mem_cons,List.mem_map,List.not_mem_nil,or_false] at hp
    rcases hp with ((rfl | rfl | rfl) | ⟨x,hx,rfl⟩) | rfl
    · exact ⟨_, inM _ (by simp), rfl, o₁ _ (notYm (inM _ (by simp)))⟩
    · exact ⟨_, inM _ (by simp), rfl, o₁ _ (notYm (inM _ (by simp)))⟩
    · exact ⟨_, inY, rfl, w₁⟩
    · have hxM : x ∈ m.2.1.map Prod.fst := inM _ (by simp [hx])
      exact ⟨x, hxM, rfl, o₁ _ (notYm hxM)⟩
    · obtain ⟨a,ha,hna⟩ := legNotOld
      exact absurd (hold a ha) hna
  · exact Macro.leafWord_replaceRegion_fresh m _ _ _ _ ndF ym (m.address y₁) (by simp [graftFresh])
      (fun h => absurd h ymNew)

/-- **The leaf-labelled replay of a graft before the corner of `A`** (Section 14): the cut piece `y_m` receives
the labels and the leaf-labelled word of the wire `y₂`; the other fresh ribbons copy the labels of the ribbons whose
addresses they take; no other label changes. -/
theorem leafReplaysOn_graftBefore (m : Macro) (s : Bool) (f : FringeLeaf) (ℓA nA y₁ y₂ ym hin hmid hout g : ℕ)
    (others : List ℕ) (nd : (nA :: ℓA :: ym :: (linkLegs f.leg f.links ++ [g])).Nodup)
    (inM : ∀ x ∈ nA :: ℓA :: y₂ :: linkLegs f.leg f.links, x ∈ m.2.1.map Prod.fst)
    (ymNew : ym ∉ m.2.1.map Prod.fst) (gNew : g ∉ m.2.1.map Prod.fst)
    (oldY : ∀ a ∈ macroWord m y₂, a.1 ∈ T.oldLetters) (legNotOld : ∃ a ∈ macroWord m f.leg, a.1 ∉ T.oldLetters)
    (L : ℕ → LabelledWord) (rep : LeafReplaysOn T.oldLetters m L) (empty : L ym = []) :
    LeafReplaysOn T.oldLetters (T.graftBefore m s f ℓA nA y₁ y₂ ym hin hmid hout g others)
      (replayRecord L (slideEvents (fun e => (macroWord m e).length) y₂ ym)) ∧
    replayRecord L (slideEvents (fun e => (macroWord m e).length) y₂ ym) ym = L y₂ ∧
    (∀ x, x ≠ ym → replayRecord L (slideEvents (fun e => (macroWord m e).length) y₂ ym) x = L x) ∧
    (T.graftBefore m s f ℓA nA y₁ y₂ ym hin hmid hout g others).leafWord ym = m.leafWord y₂ := by
  have inY : y₂ ∈ m.2.1.map Prod.fst := inM _ (by simp)
  have notYm : ∀ {x : ℕ}, x ∈ m.2.1.map Prod.fst → x ≠ ym := fun hx e => ymNew (e ▸ hx)
  have lenY : (L y₂).length ≤ (macroWord m y₂).length := by rw [rep y₂ inY oldY, Macro.length_leafWord]
  obtain ⟨w₁,o₁⟩ := replay_slideEvents (fun e => (macroWord m e).length) y₂ ym L lenY (notYm inY) empty
  have ndF : ((graftFresh m f nA ℓA ym y₂ g).map Prod.fst).Nodup := by rw [graftFresh_names]; exact nd
  have hfF : ∀ x ∈ (graftFresh m f nA ℓA ym y₂ g).map Prod.fst, x ∈ m.2.1.map Prod.fst →
      x ∈ nA :: ℓA :: hmid :: linkLegs f.leg f.links := by
    intro x hx hm
    rw [graftFresh_names] at hx
    simp only [List.mem_cons,List.mem_append,List.mem_singleton,List.not_mem_nil,or_false] at hx ⊢
    rcases hx with h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact absurd h (notYm hm)
    · exact Or.inr (Or.inr (Or.inr h))
    · exact absurd (h ▸ hm) gNew
  refine ⟨?_, w₁, o₁, ?_⟩
  · refine rep.replaceRegion_copies _ _ _ _ ndF hfF (fun e he _ _ => o₁ e (notYm he)) (fun p hp hold => ?_)
    unfold graftFresh at hp
    simp only [List.mem_append,List.mem_cons,List.mem_map,List.not_mem_nil,or_false] at hp
    rcases hp with ((rfl | rfl | rfl) | ⟨x,hx,rfl⟩) | rfl
    · exact ⟨_, inM _ (by simp), rfl, o₁ _ (notYm (inM _ (by simp)))⟩
    · exact ⟨_, inM _ (by simp), rfl, o₁ _ (notYm (inM _ (by simp)))⟩
    · exact ⟨_, inY, rfl, w₁⟩
    · have hxM : x ∈ m.2.1.map Prod.fst := inM _ (by simp [hx])
      exact ⟨x, hxM, rfl, o₁ _ (notYm hxM)⟩
    · obtain ⟨a,ha,hna⟩ := legNotOld
      exact absurd (hold a ha) hna
  · exact Macro.leafWord_replaceRegion_fresh m _ _ _ _ ndF ym (m.address y₂) (by simp [graftFresh])
      (fun h => absurd h ymNew)

variable {T}

/-- **The contraction of a chain keeps the leaf-labelled replay**: it keeps every remaining name with its
leaf-labelled word. -/
theorem LeafReplaysOn.dropChain {m : Macro} {L : ℕ → LabelledWord} (rep : LeafReplaysOn T.oldLetters m L) (s : Bool)
    (r₀ : ℕ) (links : List StripLink) : LeafReplaysOn T.oldLetters (T.dropChain m s r₀ links) L := fun e he old =>
  rep.mergeRegion (copyNode T.L [r₀] :: linkNodes (T.strip s) r₀ links) (linkLegs r₀ links).dropLast
    (chainPairs links) e he old

/-- Deleting a loop keeps the leaf replay on old letters. -/
theorem LeafReplaysOn.deleteLoop {m : Macro} {L : ℕ → LabelledWord} (rep : LeafReplaysOn T.oldLetters m L) (s : Bool)
    (ℓA h : ℕ) (ox : List ℕ) : LeafReplaysOn T.oldLetters (T.deleteLoop m s ℓA h ox) L :=
  rep.replaceRegion_nil _ _ _

/-- Deleting a lone corner keeps the leaf replay on old letters. -/
theorem LeafReplaysOn.deleteLoneCorner {m : Macro} {L : ℕ → LabelledWord} (rep : LeafReplaysOn T.oldLetters m L)
    (s : Bool) (ℓA h : ℕ) : LeafReplaysOn T.oldLetters (T.deleteLoneCorner m s ℓA h) L :=
  rep.replaceRegion_nil _ _ _

end ReplayTable

end SymPlGH.Record.Direct
