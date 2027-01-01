module

public import SymPlGH.Even.Direct.CopyPassage
public import SymPlGH.Even.Direct.PassageAlgebra
public import SymPlGH.Even.Direct.DrawingStep

/-!
# Moving one strip through a COPY node of the drawing

See Section 14. A strip on a leg of a COPY node is
moved through the node onto its other legs (`copyPassage_region`, `copyPassageColumn_region`); on
the whole drawing this is one step of a writer (`macroDenote_replaceRegion`): the COPY node and the
strip are replaced by the COPY node on the new legs and the chain of strips, the new leg ribbons
taking the word of the removed leg and the new `Y` ribbons the word of the strip.

* `moveStripFresh`: the new ribbons with their word addresses.
* `ReplayTable.macroDenote_moveStrip`: the strip read from the COPY side.
* `ReplayTable.macroDenote_moveStripColumn`: the strip read towards the COPY node.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

/-- The new ribbons of a strip moved through a COPY node: the new legs with the word address of the
removed leg `e₀`, the middle `Y` ribbons with the word address of the strip input `y`. -/
def moveStripFresh (m : Macro) (e₀ y : ℕ) (ts : List (ℕ × ℕ × ℕ)) : List (ℕ × ℕ) :=
  ts.map (fun t => (t.2.1,(m.2.1.lookup e₀).getD 0)) ++ (chainMiddles ts).map fun w => (w,(m.2.1.lookup y).getD 0)

/-- The fresh ribbons of a strip move are named by the new chain names followed by the middles of
    the chain. -/
theorem moveStripFresh_names (m : Macro) (e₀ y : ℕ) (ts : List (ℕ × ℕ × ℕ)) :
    (moveStripFresh m e₀ y ts).map Prod.fst = ts.map (·.2.1) ++ chainMiddles ts := by
  simp [moveStripFresh,Function.comp_def]

/-- Every port of a strip chain node is the input or a chain name. -/
theorem stripChain_ports (label : ℕ) : ∀ (ts : List (ℕ × ℕ × ℕ)) (yIn : ℕ),
    ∀ v ∈ stripChain label yIn ts, ∀ p ∈ v.2, p.1 ∈ yIn :: chainNames ts
  | [], _, v, hv => absurd hv List.not_mem_nil
  | (o,f,w) :: rest, yIn, v, hv => by
      intro p hp
      rw [chainNames_cons]
      simp only [stripChain,List.mem_cons] at hv
      rcases hv with rfl | hv
      · simp only [stripNode,List.mem_cons,List.not_mem_nil,or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl <;> simp
      · have := stripChain_ports label rest w v hv p hp
        rcases List.mem_cons.mp this with h | h
        · rw [h]; simp
        · simp [h]

/-- The output of every triple is a middle or the output of the chain. -/
theorem mid_or_out : ∀ (ts : List (ℕ × ℕ × ℕ)) (yIn : ℕ), ∀ t ∈ ts, t.2.2 ∈ chainMiddles ts ∨ t.2.2 = chainOut yIn ts
  | [], _, t, ht => absurd ht List.not_mem_nil
  | [(o,f,w)], _, t, ht => by
      simp only [List.mem_singleton] at ht
      subst ht
      right; rfl
  | (o,f,w) :: t₂ :: rest, yIn, t, ht => by
      rcases List.mem_cons.mp ht with rfl | ht
      · left; simp [chainMiddles]
      · rcases mid_or_out (t₂ :: rest) w t ht with h | h
        · left; simp only [chainMiddles]; exact List.mem_cons_of_mem _ h
        · right; rw [h]; rfl

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- A fresh ribbon of a strip move carries the word at its address. -/
theorem macroWord_moveStripFresh (m : Macro) (R R' : List MacroVertex) (I : List ℕ) (e₀ y : ℕ)
    (ts : List (ℕ × ℕ × ℕ)) (nd : ((moveStripFresh m e₀ y ts).map Prod.fst).Nodup) (e a : ℕ)
    (mem : (e,a) ∈ moveStripFresh m e₀ y ts) (notOld : e ∉ m.2.1.map Prod.fst) :
    macroWord (m.replaceRegion R R' I (moveStripFresh m e₀ y ts)) e = m.1.word a := by
  unfold macroWord Macro.replaceRegion
  simp only
  have none : (m.2.1.filter fun r => decide (r.1 ∉ I)).lookup e = none :=
    lookup_eq_none_of_not_mem _ e fun h => notOld (by
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
      exact List.mem_map.mpr ⟨r,(List.mem_filter.mp hr).1,rfl⟩)
  rw [lookup_append_of_none _ _ e none,lookup_of_mem_nodup _ nd e a mem]
  rfl

/-- **A strip read from the COPY side moved through the COPY node, on the drawing** (Section 14): in a
well-formed drawing with the COPY node on `e₀ :: ts.map (·.1)` and the strip of the shore `s` from
`e₀` to `e` (reading `y`, writing the last `Y` ribbon of `ts`), the drawing equals the drawing with
the COPY node on `e :: ts.map (·.2.1)` and the chain of strips of `ts`. -/
theorem macroDenote_moveStrip (m : Macro) (wf : m.WellFormed) (s : Bool) (Y : Word)
    (oldY : ∀ x ∈ Y, x.1 ∈ T.oldLetters) (e₀ e y : ℕ) (ts : List (ℕ × ℕ × ℕ)) (nonempty : ts ≠ [])
    (sub : [copyNode T.L (e₀ :: ts.map (·.1)),stripNode (T.strip s) e₀ y (chainOut y ts) e].Subperm m.2.2)
    (distinct : (e₀ :: e :: y :: chainNames ts).Nodup)
    (freshOut : ∀ x ∈ ts.map (·.2.1) ++ chainMiddles ts, x ∉ m.2.1.map Prod.fst)
    (ndFresh : (ts.map (·.2.1) ++ chainMiddles ts).Nodup)
    (outOld : chainOut y ts ∈ m.2.1.map Prod.fst)
    (we₀ : macroWord m e₀ = [(T.L.strand s,false)]) (we : macroWord m e = [(T.L.strand s,false)])
    (wy : macroWord m y = Y) (wOut : macroWord m (chainOut y ts) = Y)
    (wOthers : ∀ t ∈ ts, macroWord m t.1 = [(T.L.strand s,false)]) :
    macroDenote T.alphabet m = macroDenote T.alphabet (m.replaceRegion
      [copyNode T.L (e₀ :: ts.map (·.1)),stripNode (T.strip s) e₀ y (chainOut y ts) e]
      (copyNode T.L (e :: ts.map (·.2.1)) :: stripChain (T.strip s) y ts) [e₀] (moveStripFresh m e₀ y ts)) := by
  set R := [copyNode T.L (e₀ :: ts.map (·.1)),stripNode (T.strip s) e₀ y (chainOut y ts) e] with hR
  set R' := copyNode T.L (e :: ts.map (·.2.1)) :: stripChain (T.strip s) y ts with hR'
  set m' := m.replaceRegion R R' [e₀] (moveStripFresh m e₀ y ts) with hm'
  have names := moveStripFresh_names m e₀ y ts
  have inM : ∀ v ∈ m.2.2, ∀ p ∈ v.2, p.1 ∈ m.2.1.map Prod.fst := fun v hv p hp => wf.ports v hv p hp
  have regionPorts : ∀ x ∈ portList R, x ∈ m.2.1.map Prod.fst := by
    intro x hx
    obtain ⟨v,hv,hp⟩ := List.mem_flatMap.mp hx
    obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hp
    exact inM v (sub.subset hv) p hp'
  have distinct₀ := distinct
  simp only [List.nodup_cons,List.mem_cons,not_or] at distinct
  obtain ⟨⟨e₀e,e₀y,e₀N⟩,⟨ey,eN⟩,yN,ndN⟩ := distinct
  have e₀Others : e₀ ∉ ts.map (·.1) := fun h => by
    obtain ⟨t,ht,eq⟩ := List.mem_map.mp h
    exact e₀N (eq ▸ (mem_chainNames ht).1)
  obtain ⟨tOut,hOut,outEq⟩ := chainOut_out y ts nonempty
  have outN : chainOut y ts ∈ chainNames ts := outEq ▸ (mem_chainNames hOut).2.2
  have outE₀ : chainOut y ts ≠ e₀ := fun h => e₀N (h ▸ outN)
  have two : (portList R).count e₀ = 2 := by
    simp only [hR,portList,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.count_append,ports_copyNode,
      stripNode,List.map_cons,List.map_nil,List.count_cons,List.count_nil,beq_self_eq_true,↓reduceIte,
      List.count_eq_zero_of_not_mem e₀Others]
    simp [Ne.symm e₀y,outE₀,Ne.symm e₀e]
  have freshE₀ : ∀ x ∈ ts.map (·.2.1) ++ chainMiddles ts, x ≠ e₀ := fun x hx h =>
    freshOut x hx (h ▸ regionPorts e₀ (by simp [hR,portList,copyNode]))
  -- words of the rewritten drawing
  have oldWord : ∀ x ∈ m.2.1.map Prod.fst, x ≠ e₀ → macroWord m' x = macroWord m x := fun x hx h =>
    macroWord_replaceRegion m R R' [e₀] _ x (by simpa using h) (by rw [names]; exact fun hf => freshOut x hf hx)
  have ndFresh' : ((moveStripFresh m e₀ y ts).map Prod.fst).Nodup := names ▸ ndFresh
  have legWord : ∀ t ∈ ts, macroWord m' t.2.1 = [(T.L.strand s,false)] := by
    intro t ht
    have notOld : t.2.1 ∉ m.2.1.map Prod.fst := freshOut _ (List.mem_append_left _ (List.mem_map_of_mem ht))
    rw [hm',macroWord_moveStripFresh m R R' [e₀] e₀ y ts ndFresh' t.2.1 _ (List.mem_append_left _
      (List.mem_map.mpr ⟨t,ht,rfl⟩)) notOld]
    exact we₀
  have midWord : ∀ w ∈ chainMiddles ts, macroWord m' w = Y := by
    intro w hw
    have notOld : w ∉ m.2.1.map Prod.fst := freshOut _ (List.mem_append_right _ hw)
    rw [hm',macroWord_moveStripFresh m R R' [e₀] e₀ y ts ndFresh' w _ (List.mem_append_right _
      (List.mem_map.mpr ⟨w,hw,rfl⟩)) notOld]
    exact wy
  rw [← one_mul (macroDenote T.alphabet m')]
  refine macroDenote_replaceRegion T.alphabet m R R' [e₀] _ 1 sub wf.names
    (fun x hx => by simp at hx; rw [hx]; exact regionPorts e₀ (by simp [hR,portList,copyNode]))
    (List.nodup_singleton _) (by rw [names]; exact fun x hx hm => absurd hm (freshOut x hx)) ndFresh'
    (fun v hv p hp => ⟨inM v ((eraseAll_append_perm m.2.2 R sub).subset (List.mem_append_left _ hv)) p hp,
      fun h => eraseAll_away m wf R sub e₀ two v hv (by rw [List.mem_singleton] at h; rw [← h]; exact List.mem_map_of_mem hp)⟩)
    (fun v hv recipe hr => wf.recipes v ((eraseAll_append_perm m.2.2 R sub).subset (List.mem_append_left _ hv)) recipe hr)
    ?_
  intro c valid
  rw [one_mul,names]
  set W' : ℕ → Word := fun x => if x = e₀ then macroWord m e₀ else macroWord m' x with hW'
  have validB : ∀ x ∈ m.2.1.map Prod.fst, x ≠ e₀ → Valid T.alphabet.dim (macroWord m x) (c x) := fun x hx h =>
    valid x (List.mem_filter.mpr ⟨hx,by simpa using h⟩)
  have W'old : ∀ x ∈ m.2.1.map Prod.fst, x ≠ e₀ → W' x = macroWord m x := fun x hx h => by
    simp only [hW',h,↓reduceIte]; exact oldWord x hx h
  have left : regionValue T.alphabet m.1 (macroWord m) [e₀] R c = regionValue T.alphabet m.1 W' [e₀] R c := by
    refine (regionValue_congr_word T.alphabet m.1 _ _ [e₀] R (fun x hx => ?_) c).symm
    by_cases h : x = e₀
    · subst h; simp [hW']
    · rcases hx with hx | hx
      · simp at hx; exact absurd hx h
      · exact W'old x (regionPorts x hx) h
  have right : regionValue T.alphabet m.1 (macroWord m') (ts.map (·.2.1) ++ chainMiddles ts) R' c =
      regionValue T.alphabet m.1 W' (ts.map (·.2.1) ++ chainMiddles ts) R' c := by
    refine (regionValue_congr_word T.alphabet m.1 _ _ _ R' (fun x hx => ?_) c).symm
    have h : x ≠ e₀ := by
      rcases hx with hx | hx
      · exact freshE₀ x hx
      · obtain ⟨v,hv,hp⟩ := List.mem_flatMap.mp hx
        obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hp
        rcases List.mem_cons.mp hv with rfl | hv
        · rw [ports_copyNode] at hp
          rcases List.mem_cons.mp hp with h | h
          · rw [h]; exact Ne.symm e₀e
          · obtain ⟨t,ht,eq⟩ := List.mem_map.mp h
            rw [← eq]; intro h'; exact e₀N (h' ▸ (mem_chainNames ht).2.1)
        · have := stripChain_ports (T.strip s) ts y v hv p hp'
          rcases List.mem_cons.mp this with h | h
          · rw [h]; exact Ne.symm e₀y
          · intro h'; exact e₀N (h' ▸ h)
    simp [hW',h]
  rw [left,right]
  have eOld : e ∈ m.2.1.map Prod.fst := regionPorts e (by simp [hR,portList,stripNode])
  have y_old : y ∈ m.2.1.map Prod.fst := regionPorts y (by simp [hR,portList,stripNode])
  have othersOld : ∀ t ∈ ts, t.1 ∈ m.2.1.map Prod.fst := fun t ht =>
    regionPorts t.1 (List.mem_flatMap.mpr ⟨copyNode T.L (e₀ :: ts.map (·.1)),by simp [hR],
      by rw [ports_copyNode]; exact List.mem_cons_of_mem _ (List.mem_map_of_mem ht)⟩)
  have othersE₀ : ∀ t ∈ ts, t.1 ≠ e₀ := fun t ht h => e₀N (h ▸ (mem_chainNames ht).1)
  obtain ⟨j,cj,hjd⟩ := valid_single T.alphabet.dim (we ▸ validB e eOld (Ne.symm e₀e))
  rw [T.dim_strand] at hjd
  refine T.copyPassage_region s m.1 W' Y oldY e₀ e y ts nonempty distinct₀ (by simp [hW',we₀])
    (by rw [W'old e eOld (Ne.symm e₀e)]; exact we) (by rw [W'old y y_old (Ne.symm e₀y)]; exact wy)
    (fun t ht => ⟨by rw [W'old t.1 (othersOld t ht) (othersE₀ t ht)]; exact wOthers t ht,
      by
        have hf : t.2.1 ≠ e₀ := fun h => e₀N (h ▸ (mem_chainNames ht).2.1)
        simp only [hW',hf,↓reduceIte]; exact legWord t ht,
      by
        have hw : t.2.2 ≠ e₀ := fun h => e₀N (h ▸ (mem_chainNames ht).2.2)
        rcases mid_or_out ts y t ht with h | h
        · simp only [hW',hw,↓reduceIte]; exact midWord _ h
        · rw [h,W'old _ outOld outE₀]; exact wOut⟩)
    c j cj hjd
    (fun t ht => by
      obtain ⟨col,hc,hcl⟩ := valid_single T.alphabet.dim (wOthers t ht ▸ validB t.1 (othersOld t ht) (othersE₀ t ht))
      rw [T.dim_strand] at hcl
      exact ⟨col,hc,hcl⟩)
    (wy ▸ validB y y_old (Ne.symm e₀y)) (wOut ▸ validB _ outOld outE₀)

end ReplayTable

end SymPlGH.Record.Direct
