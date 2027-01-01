module

public import SymPlGH.Even.Direct.Bigon.BigonClose
public import SymPlGH.Even.Direct.Bigon.BigonTrack
public import SymPlGH.Even.Direct.ClearWires
public import SymPlGH.Even.Direct.StepWords
public import SymPlGH.Even.Direct.Bigon.BigonOldSteps
public import SymPlGH.Even.Direct.OppositeSweep
public import SymPlGH.Even.Direct.Bigon.BigonSideReplay
public import SymPlGH.Even.Direct.Bigon.BigonSidePlanar
public import SymPlGH.Even.Direct.Bigon.BigonSideBased

/-!
# The nodes and words kept by the closing of the face

See Lemma 14.9. The closing of the black face after the sweep (`closeFace`: the two
clearings and the deletion of the face) keeps the other nodes of the state of the sweep and the two bare corners, and
every ribbon other than the two cleared COPY legs, the two legs of the corners of the face and the two host ribbons of
the face keeps its name and its word (`closeFace_keep`). The new legs of the two clearings carry the strand letters of
their shores, and the wires of each read the crossed word of the cleared strip; labelled words that reproduce the
ribbons of old letters before the closing do so after it, with the events of the two clearings (Section 14).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-- The wires of a nonempty chain of strips are its input, its output and its middles. -/
theorem chainWires_mem (ts : List (ℕ × ℕ × ℕ)) (B : ℕ) (ne : ts ≠ []) :
    ∀ y ∈ B :: ts.map (·.2.2), y ∈ B :: chainOut B ts :: (ts.map (·.2.1) ++ chainMiddles ts) := by
  intro y hy
  rw [← chainMiddles_last' ts B ne] at hy
  simp only [List.mem_cons,List.mem_append,List.mem_singleton] at hy ⊢
  tauto

/-- The wires of a clearing chain, its bundle included, are named at its step. -/
theorem clearChain_wiresNamed (base K : ℕ) (os : List ℕ) :
    ∀ y ∈ sweepName base K 0 :: (clearChain base K os 0).map (·.2.2), ∃ j, y = sweepName base K j := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl | hy
  · exact ⟨0,rfl⟩
  · obtain ⟨j,-,e⟩ := (clearChain_fresh base K os 0).2 y (List.mem_append_right _ hy)
    exact ⟨j,e⟩

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The closing keeps the other nodes and the words of the other ribbons** (Lemma 14.9): from a state of the sweep
with an empty interval, the closed drawing holds the two bare corners, the other nodes `X`, the nodes `J` written by
the two clearings and the two COPY nodes on the new legs; a ribbon other than `U.n`, `V.n`, `V.ℓ`, `U.ℓ` and the two
host ribbons of the face keeps its name and its word. The new legs of each clearing carry the strand letter of its
shore, and its wires, the bundle included, read the crossed word of the cleared strip. -/
theorem closeFace_keep (m : Macro) (s : Bool) (U V : SlideSide) (uIn w base e₀ k : ℕ) (X : List MacroVertex)
    (St : T.SweepState m s U V uIn w w [] base e₀ k X)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (ndOU : (U.r :: U.others).Nodup) (ndOV : (V.r :: V.others).Nodup)
    (wOU : ∀ o ∈ U.others, macroWord m o = [(T.L.strand s,false)])
    (wOV : ∀ o ∈ V.others, macroWord m o = [(T.L.strand (!s),false)]) :
    (∃ J, (T.closeFace m s U V uIn w base k e₀).2.2.Perm ([cornerNode (T.L.corner s) U.r U.bin U.bout,
      cornerNode (T.L.corner (!s)) V.r V.bin V.bout] ++ X ++ J ++
      [copyNode T.L ((clearChain base k (V.others ++ [V.r]) 0).map (·.2.1)),
        copyNode T.L ((clearChain base (k+1) (U.r :: U.others) 0).map (·.2.1))])) ∧
    (∀ x ∈ m.2.1.map Prod.fst, x ∉ [U.n,V.n,V.ℓ,U.ℓ,uIn,w] →
      x ∈ (T.closeFace m s U V uIn w base k e₀).2.1.map Prod.fst ∧
        macroWord (T.closeFace m s U V uIn w base k e₀) x = macroWord m x) ∧
    (∀ x ∈ (clearChain base k (V.others ++ [V.r]) 0).map (·.2.1),
      x ∈ (T.closeFace m s U V uIn w base k e₀).2.1.map Prod.fst ∧
        macroWord (T.closeFace m s U V uIn w base k e₀) x = [(T.L.strand (!s),false)]) ∧
    (∀ y ∈ sweepName base k 0 :: (clearChain base k (V.others ++ [V.r]) 0).map (·.2.2),
      y ∈ (T.closeFace m s U V uIn w base k e₀).2.1.map Prod.fst ∧
        macroWord (T.closeFace m s U V uIn w base k e₀) y =
          crossWord (macroWord m) (chainCross [(V.y₁,V.y₂,V.ℓ,false)])) ∧
    (∀ x ∈ (clearChain base (k+1) (U.r :: U.others) 0).map (·.2.1),
      x ∈ (T.closeFace m s U V uIn w base k e₀).2.1.map Prod.fst ∧
        macroWord (T.closeFace m s U V uIn w base k e₀) x = [(T.L.strand s,false)]) ∧
    (∀ y ∈ sweepName base (k+1) 0 :: (clearChain base (k+1) (U.r :: U.others) 0).map (·.2.2),
      y ∈ (T.closeFace m s U V uIn w base k e₀).2.1.map Prod.fst ∧
        macroWord (T.closeFace m s U V uIn w base k e₀) y =
          crossWord (macroWord m) (chainCross [(U.y₁,U.y₂,U.ℓ,false)])) ∧
    (∀ ws : WordProgram, (∃ more, m.1 = ws ++ more) →
      T.OldSteps ws e₀ (fun x => x) m (T.closeFace m s U V uIn w base k e₀)) ∧
    (OldOpposite T.oldLetters m → OldOpposite T.oldLetters (T.closeFace m s U V uIn w base k e₀)) ∧
    (∀ L : ℕ → LabelledWord, ReplaysOn T.oldLetters m L → (∀ k' j, k ≤ k' → L (sweepName base k' j) = []) →
      ReplaysOn T.oldLetters (T.closeFace m s U V uIn w base k e₀)
        (replayRecord L (clearStepEvents m base k (V.others ++ [V.r]) [(V.y₁,V.y₂,V.ℓ,false)] ++
          clearStepEvents (T.clearOpt m (!s) V.n [(V.y₁,V.y₂,V.ℓ,false)] (clearChain base k (V.others ++ [V.r]) 0)
            (sweepName base k 0) (chainOut (sweepName base k 0) (clearChain base k (V.others ++ [V.r]) 0)) e₀)
            base (k+1) (U.r :: U.others) [(U.y₁,U.y₂,U.ℓ,false)]))) ∧
    (m.toMap.IsPlanar → (T.closeFace m s U V uIn w base k e₀).toMap.IsPlanar) ∧
    (T.OldBased m → T.OldBased (T.closeFace m s U V uIn w base k e₀)) := by
  obtain ⟨vℓ,vn,-,vy,vold,vbased,-,-⟩ := St.wordsV
  have names : ∀ x ∈ sideNames U V uIn ++ [w], x ∈ m.2.1.map Prod.fst := fun x hx =>
    St.namesIn T x (by simpa using hx)
  have ndAll : (sideNames U V uIn ++ [w]).Nodup := by simpa using St.nd
  have sub : ∀ l : List ℕ, (∀ x, l.count x ≤ (sideNames U V uIn ++ [w]).count x) → l.Nodup := fun l h =>
    nodup_of_count_le ndAll h
  obtain ⟨hnV,ndV,wOV',-,-,ndU,uℓ₁,un₁,wOU₁,uy₁,uold₁,ubased₁,-⟩ :=
    T.closeFace_steps m s U V uIn w base e₀ k X St mates ndOU ndOV wOU wOV
  -- the clearing of the stem of `V`
  obtain ⟨-,wf₁,⟨J₁,n₁⟩,keep₁,fresh₁,legs₁,legsJ₁,-,legsNe₁,emp₁,len₁⟩ :=
    T.clearSide_spec m St.wf (!s) V (V.others ++ [V.r]) _ base k e₀ (by simp) hnV ndV vℓ vn wOV' vy vold vbased
      St.fresh St.empty.1 St.empty.2 mates
  -- the wires of the clearing of `V`
  have newV : ∀ j, sweepName base k j ∉ m.2.1.map Prod.fst := sweepName_not_mem m base k St.fresh
  have newV' : ∀ j, sweepName base (k+1) j ∉ m.2.1.map Prod.fst := sweepName_not_mem m base (k+1) fun e he =>
    (St.fresh e he).imp_right fun ⟨k',j,hk,h⟩ => ⟨k',j,by omega,h⟩
  have vnIn : V.n ∈ m.2.1.map Prod.fst := names V.n (by simp [sideNames])
  have unIn : U.n ∈ m.2.1.map Prod.fst := names U.n (by simp [sideNames])
  obtain ⟨tsneV,-,BB'V,tsNeV,ndtsV,tsJV,outJV⟩ := clearChain_props base k (V.others ++ [V.r]) (by simp)
  have B'NewV : chainOut (sweepName base k 0) (clearChain base k (V.others ++ [V.r]) 0) ∉ m.2.1.map Prod.fst := by
    obtain ⟨j,e⟩ := outJV; rw [e]; exact newV j
  have wiresV := T.clearOpt_wires m St.wf (!s) V.n [(V.y₁,V.y₂,V.ℓ,false)] (List.cons_ne_nil _ _) _
    (sweepName base k 0) _ e₀ tsneV rfl (newV 0) B'NewV BB'V.symm vnIn
    (by simpa [chainCross,linkOuter] using names V.y₁ (by simp [sideNames]))
    (fun x hx => ⟨by obtain ⟨j,e⟩ := tsJV x hx; rw [e]; exact newV j,(tsNeV x hx).1,(tsNeV x hx).2⟩) ndtsV
  have namesV := (T.clearOpt_names m (!s) V.n [(V.y₁,V.y₂,V.ℓ,false)] (clearChain base k (V.others ++ [V.r]) 0)
    (sweepName base k 0) (chainOut (sweepName base k 0) (clearChain base k (V.others ++ [V.r]) 0)) e₀
    (fun h => newV 0 (by rw [h]; exact vnIn)) (fun h => B'NewV (by rw [h]; exact vnIn))).2 (List.cons_ne_nil _ _)
  obtain ⟨m₁,hm₁⟩ : ∃ m₁, m₁ = T.clearOpt m (!s) V.n [(V.y₁,V.y₂,V.ℓ,false)] (clearChain base k (V.others ++ [V.r]) 0)
      (sweepName base k 0) (chainOut (sweepName base k 0) (clearChain base k (V.others ++ [V.r]) 0)) e₀ := ⟨_,rfl⟩
  rw [← hm₁] at wf₁ n₁ keep₁ fresh₁ legs₁ emp₁ len₁ wiresV namesV uℓ₁ un₁ wOU₁ uy₁ uold₁ ubased₁
  obtain ⟨ox,hox⟩ : ∃ ox, ox = (clearChain base k (V.others ++ [V.r]) 0).map (·.2.1) := ⟨_,rfl⟩
  rw [← hox] at n₁ legs₁ legsJ₁ legsNe₁
  have vnOut : ∀ x ∈ [U.n,U.r,U.ℓ,U.y₁,U.y₂,V.ℓ,uIn,w], x ≠ V.n := by
    have h₁ := sub [V.n,U.n,U.r,U.ℓ,U.y₁,U.y₂,V.ℓ,uIn,w] fun x => by
      simp only [sideNames,List.count_cons,List.count_append,List.count_nil]; omega
    exact fun x hx e => (List.nodup_cons.mp h₁).1 (e ▸ hx)
  have k₁ : ∀ x ∈ [U.n,U.r,U.ℓ,U.y₁,U.y₂,V.ℓ,uIn,w], x ∈ m₁.2.1.map Prod.fst ∧ macroWord m₁ x = macroWord m x :=
    fun x hx => keep₁ x (names x (by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [sideNames])) (vnOut x hx)
  -- the clearing of the stem of `U`
  have hnU : m₁.2.2.Perm ([copyNode T.L (U.n :: U.r :: U.others),stripNode (T.strip s) U.ℓ U.y₁ U.y₂ U.n] ++
      ([cornerNode (T.L.corner s) U.r U.bin U.bout,cornerNode (T.L.corner s) U.ℓ uIn w,
        cornerNode (T.L.corner (!s)) V.r V.bin V.bout,cornerNode (T.L.corner (!s)) V.ℓ w uIn] ++ X ++
        (J₁ ++ [copyNode T.L (V.ℓ :: ox)]))) := by
    refine n₁.trans ?_
    simp only [sideNodes,List.cons_append,List.nil_append,List.append_assoc]
    rw [List.perm_iff_count]; intro v
    simp only [List.count_append,List.count_cons,List.count_nil]
  have w₁ := fun x hx => (k₁ x hx).2
  obtain ⟨-,wf₂,⟨J₂,n₂⟩,keep₂,-,legs₂,legsJ₂,-,legsNe₂,-,-⟩ :=
    T.clearSide_spec m₁ wf₁ s U (U.r :: U.others) _ base (k+1) e₀ (List.cons_ne_nil _ _) hnU ndU
      uℓ₁ un₁ wOU₁ uy₁ uold₁ ubased₁ fresh₁ emp₁ len₁ mates
  -- the wires of the clearing of `U`
  have newU : ∀ j, sweepName base (k+1) j ∉ m₁.2.1.map Prod.fst := sweepName_not_mem m₁ base (k+1) fresh₁
  have unIn₁ : U.n ∈ m₁.2.1.map Prod.fst := (k₁ U.n (by simp)).1
  obtain ⟨tsneU,-,BB'U,tsNeU,ndtsU,tsJU,outJU⟩ := clearChain_props base (k+1) (U.r :: U.others) (List.cons_ne_nil _ _)
  have B'NewU : chainOut (sweepName base (k+1) 0) (clearChain base (k+1) (U.r :: U.others) 0) ∉
      m₁.2.1.map Prod.fst := by
    obtain ⟨j,e⟩ := outJU; rw [e]; exact newU j
  have wiresU := T.clearOpt_wires m₁ wf₁ s U.n [(U.y₁,U.y₂,U.ℓ,false)] (List.cons_ne_nil _ _) _
    (sweepName base (k+1) 0) _ e₀ tsneU rfl (newU 0) B'NewU BB'U.symm unIn₁
    (by simpa [chainCross,linkOuter] using (k₁ U.y₁ (by simp)).1)
    (fun x hx => ⟨by obtain ⟨j,e⟩ := tsJU x hx; rw [e]; exact newU j,(tsNeU x hx).1,(tsNeU x hx).2⟩) ndtsU
  have namesU := (T.clearOpt_names m₁ s U.n [(U.y₁,U.y₂,U.ℓ,false)] (clearChain base (k+1) (U.r :: U.others) 0)
    (sweepName base (k+1) 0) (chainOut (sweepName base (k+1) 0) (clearChain base (k+1) (U.r :: U.others) 0)) e₀
    (fun h => newU 0 (by rw [h]; exact unIn₁)) (fun h => B'NewU (by rw [h]; exact unIn₁))).2 (List.cons_ne_nil _ _)
  obtain ⟨m₂,hm₂⟩ : ∃ m₂, m₂ = T.clearOpt m₁ s U.n [(U.y₁,U.y₂,U.ℓ,false)] (clearChain base (k+1) (U.r :: U.others) 0)
      (sweepName base (k+1) 0) (chainOut (sweepName base (k+1) 0) (clearChain base (k+1) (U.r :: U.others) 0)) e₀ :=
    ⟨_,rfl⟩
  rw [← hm₂] at wf₂ n₂ keep₂ legs₂ wiresU namesU
  obtain ⟨oy,hoy⟩ : ∃ oy, oy = (clearChain base (k+1) (U.r :: U.others) 0).map (·.2.1) := ⟨_,rfl⟩
  rw [← hoy] at n₂ legs₂ legsJ₂ legsNe₂
  -- the deletion of the face
  have p : m₂.2.2.Perm (T.deleteFaceNodes (!s) V.ℓ U.ℓ uIn w ox oy ++
      ([cornerNode (T.L.corner s) U.r U.bin U.bout,cornerNode (T.L.corner (!s)) V.r V.bin V.bout] ++ X ++
        J₁ ++ J₂)) := by
    refine n₂.trans ?_
    simp only [deleteFaceNodes,Bool.not_not,List.cons_append,List.nil_append,List.append_assoc]
    rw [List.perm_iff_count]; intro v
    simp only [List.count_append,List.count_cons,List.count_nil] ; omega
  have e : T.closeFace m s U V uIn w base k e₀ = T.deleteFace m₂ (!s) V.ℓ U.ℓ uIn w ox oy := by
    rw [hm₂,hm₁,hox,hoy]; rfl
  rw [e,← hox,← hoy]
  have del : ∀ x ∈ m₂.2.1.map Prod.fst, x ∉ [V.ℓ,U.ℓ,uIn,w] →
      x ∈ (T.deleteFace m₂ (!s) V.ℓ U.ℓ uIn w ox oy).2.1.map Prod.fst ∧
        macroWord (T.deleteFace m₂ (!s) V.ℓ U.ℓ uIn w ox oy) x = macroWord m₂ x := fun x hx xI =>
    ⟨(mem_names_replaceRegion m₂ _ _ _ _ x).mpr (Or.inl ⟨hx,xI⟩),by
      rw [show T.deleteFace m₂ (!s) V.ℓ U.ℓ uIn w ox oy = m₂.replaceRegion (T.deleteFaceNodes (!s) V.ℓ U.ℓ uIn w ox oy)
        [copyNode T.L ox,copyNode T.L oy] [V.ℓ,U.ℓ,uIn,w] [] from rfl,
        macroWord_replaceRegion m₂ _ _ _ [] x xI (by simp)]⟩
  -- the names written by the clearings are none of the old names
  have faceIn : ∀ x ∈ [V.ℓ,U.ℓ,uIn,w], x ∈ m.2.1.map Prod.fst := fun x hx => names x (by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp [sideNames])
  have outV : ∀ j, sweepName base k j ∉ [V.ℓ,U.ℓ,uIn,w] := fun j h => newV j (faceIn _ h)
  have outU : ∀ j, sweepName base (k+1) j ∉ [V.ℓ,U.ℓ,uIn,w] := fun j h => newV' j (faceIn _ h)
  have neU : ∀ j, sweepName base k j ≠ U.n := fun j h => newV j (by rw [h]; exact unIn)
  refine ⟨⟨J₁ ++ J₂,?_⟩,fun x hx hI => ?_,fun x hx => ?_,fun y hy => ?_,fun x hx => ?_,fun y hy => ?_,
    fun ws pre => ?_,fun opp => ?_,fun L rep emptyL => ?_,fun planar => ?_,fun based => ?_⟩
  · have er := eraseAll_perm (T.deleteFaceNodes (!s) V.ℓ U.ℓ uIn w ox oy) p
    rw [eraseAll_append_left] at er
    show (eraseAll m₂.2.2 (T.deleteFaceNodes (!s) V.ℓ U.ℓ uIn w ox oy) ++ [copyNode T.L ox,copyNode T.L oy]).Perm _
    refine (er.append_right _).trans ?_
    simp only [List.append_assoc]
    exact List.Perm.refl _
  · have hn : x ≠ U.n := fun h => hI (by simp [h])
    have hv : x ≠ V.n := fun h => hI (by simp [h])
    have a₁ := keep₁ x hx hv
    have a₂ := keep₂ x a₁.1 hn
    have xI : x ∉ [V.ℓ,U.ℓ,uIn,w] := fun h => hI (by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h ⊢; tauto)
    have dd := del x a₂.1 xI
    exact ⟨dd.1,dd.2.trans (a₂.2.trans a₁.2)⟩
  · obtain ⟨j,rfl⟩ := legsJ₁ x hx
    have x₁ := namesV _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_append_left _ (by rw [← hox]; exact hx))))
    have a₂ := keep₂ _ x₁ (neU j)
    have dd := del _ a₂.1 (outV j)
    exact ⟨dd.1,dd.2.trans (a₂.2.trans (legs₁ _ hx))⟩
  · obtain ⟨j,rfl⟩ := clearChain_wiresNamed base k _ y hy
    have y₁ := namesV _ (chainWires_mem _ _ tsneV _ hy)
    have a₂ := keep₂ _ y₁ (neU j)
    have dd := del _ a₂.1 (outV j)
    exact ⟨dd.1,dd.2.trans (a₂.2.trans (wiresV _ hy))⟩
  · obtain ⟨j,rfl⟩ := legsJ₂ x hx
    have dd := del _ (namesU _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_append_left _ (by rw [← hoy]; exact hx))))) (outU j)
    exact ⟨dd.1,dd.2.trans (legs₂ _ hx)⟩
  · obtain ⟨j,rfl⟩ := clearChain_wiresNamed base (k+1) _ y hy
    have dd := del _ (namesU _ (chainWires_mem _ _ tsneU _ hy)) (outU j)
    refine ⟨dd.1,dd.2.trans ((wiresU _ hy).trans (crossWord_congr _ _ _ fun e he => ?_))⟩
    have he' : e = U.y₁ := by simpa [chainCross,linkOuter] using he
    rw [he']; exact w₁ U.y₁ (by simp)
  · -- the junctions of the two clearings read old words
    have o₁ : T.OldSteps ws e₀ (fun x => x) m m₁ := by
      rw [hm₁]
      exact T.oldSteps_clearOpt ws m pre (NamesOK.of_wellFormed St.wf) (by have := St.empty.2; omega) (!s) V.n _ _ _
        _ e₀ fun e he => by
          simp only [chainCross,List.map_cons,List.map_nil,List.mem_singleton,linkOuter,Bool.false_eq_true,
            ↓reduceIte] at he
          rw [he]; exact vold
    have o₂ : T.OldSteps ws e₀ (fun x => x) m₁ m₂ := by
      rw [hm₂]
      exact T.oldSteps_clearOpt ws m₁ (o₁.pre T pre) (NamesOK.of_wellFormed wf₁) (by omega) s U.n _ _ _ _ e₀
        fun e he => by
          simp only [chainCross,List.map_cons,List.map_nil,List.mem_singleton,linkOuter,Bool.false_eq_true,
            ↓reduceIte] at he
          rw [he]; exact uold₁
    exact (o₁.trans T o₂).trans T (T.oldSteps_deleteFace ws e₀ m₂ (!s) V.ℓ U.ℓ uIn w ox oy)
  · -- the two ends of the old ribbons
    have o₁ : OldOpposite T.oldLetters m₁ := by
      rw [hm₁]
      exact T.clearSide_opposite m St.wf (!s) V (V.others ++ [V.r]) _ base k e₀ (by simp) hnV ndV vℓ vn wOV' vy vold
        vbased St.fresh St.empty.1 St.empty.2 opp
    have o₂ : OldOpposite T.oldLetters m₂ := by
      rw [hm₂]
      exact T.clearSide_opposite m₁ wf₁ s U (U.r :: U.others) _ base (k+1) e₀ (List.cons_ne_nil _ _) hnU ndU
        uℓ₁ un₁ wOU₁ uy₁ uold₁ ubased₁ fresh₁ emp₁ len₁ o₁
    exact T.oldOpposite_deleteFace m₂ o₂ (!s) V.ℓ U.ℓ uIn w ox oy
      ((List.sublist_append_left _ _).subperm.trans p.symm.subperm)
  · -- the replay of the two clearings
    obtain ⟨r₁,off₁⟩ := T.clearSide_replays m St.wf (!s) V (V.others ++ [V.r]) _ base k e₀ (by simp) hnV ndV vℓ vn vy
      vold vbased St.fresh L rep fun j => emptyL k j le_rfl
    rw [← hm₁] at r₁
    obtain ⟨r₂,-⟩ := T.clearSide_replays m₁ wf₁ s U (U.r :: U.others) _ base (k+1) e₀ (List.cons_ne_nil _ _) hnU ndU
      uℓ₁ un₁ uy₁ uold₁ ubased₁ fresh₁ _ r₁ fun j => by
        rw [off₁ _ fun j' h => by have := (sweepName_injective base h).1; omega]
        exact emptyL (k+1) j (by omega)
    rw [← hm₂] at r₂
    rw [← hm₁,replayRecord_append]
    exact ReplaysOn.replaceRegion_nil r₂ _ _ _
  · -- the drawing stays plane
    have p₁ : m₁.toMap.IsPlanar := by
      rw [hm₁]
      exact T.clearSide_isPlanar m St.wf (!s) V (V.others ++ [V.r]) _ base k e₀ (by simp) hnV ndV vℓ vn wOV' vy vold
        vbased St.fresh St.empty.1 St.empty.2 mates planar
    have p₂ : m₂.toMap.IsPlanar := by
      rw [hm₂]
      exact T.clearSide_isPlanar m₁ wf₁ s U (U.r :: U.others) _ base (k+1) e₀ (List.cons_ne_nil _ _) hnU ndU
        uℓ₁ un₁ wOU₁ uy₁ uold₁ ubased₁ fresh₁ emp₁ len₁ mates p₁
    refine T.deleteFace_isPlanar m₂ wf₂ (!s) V.ℓ U.ℓ uIn w ox oy _ p ?_ ?_ p₂
    · rw [hox]; simpa using clearChain_ne base k (V.others ++ [V.r]) 0 (by simp)
    · rw [hoy]; simpa using clearChain_ne base (k+1) (U.r :: U.others) 0 (List.cons_ne_nil _ _)
  · -- the based words of the old ribbons
    have b₁ : T.OldBased m₁ := by
      rw [hm₁]
      exact T.clearSide_based m St.wf (!s) V (V.others ++ [V.r]) _ base k e₀ hnV ndV based
    have b₂ : T.OldBased m₂ := by
      rw [hm₂]
      exact T.clearSide_based m₁ wf₁ s U (U.r :: U.others) _ base (k+1) e₀ hnU ndU b₁
    exact b₂.deleteFace _ _ _ _ _ _ _

end ReplayTable

end SymPlGH.Record.Direct
