module

public import SymPlGH.Paper.Section14RecordMoveShadedReadingWords

/-!
# The strings of the grafts of the shaded bigon (proof of Lemma 14.23, `Boxes`)

The items of the two grafts of the shaded bigon read, on the program of the move, the strings of the pieces of the
merged content that they stand for, merged (`Coarsens`): the graft at `P_x` the string of `I`, the contour of the trees
of the left side and the dual of the string of `I` (`Record.sb_xg_coarse`); the graft at `Q_y` the contour of the trees
of `J I`, the strings of the trees of the left side merged, and their duals (`Record.sb_yg_coarse`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

/-! ## Merging neighbouring words -/

/-- **The words `coarse` are the words `fine` merged in neighbouring blocks.** -/
def Coarsens (fine coarse : List Word) : Prop :=
  ∃ B : List (List Word), fine = B.flatten ∧ coarse = B.map List.flatten

theorem Coarsens.nil : Coarsens [] [] := ⟨[], rfl, rfl⟩

theorem Coarsens.append {a b c e : List Word} (h₁ : Coarsens a b) (h₂ : Coarsens c e) : Coarsens (a ++ c) (b ++ e) := by
  obtain ⟨B₁, rfl, rfl⟩ := h₁
  obtain ⟨B₂, rfl, rfl⟩ := h₂
  exact ⟨B₁ ++ B₂, by simp, by simp⟩

theorem Coarsens.single (l : List Word) : Coarsens l [l.flatten] := ⟨[l], by simp, rfl⟩

theorem Coarsens.refl (l : List Word) : Coarsens l l :=
  ⟨singleGroups l, (flatten_singleGroups l).symm, by
    induction l with
    | nil => rfl
    | cons w l ih => simp only [singleGroups, List.map_cons, List.map_map] at ih ⊢; simp [← ih]⟩

theorem Coarsens.of_eq {a b c e : List Word} (h : Coarsens a b) (ha : a = c) (hb : b = e) : Coarsens c e := by
  subst ha hb; exact h

/-! ## The nodes of the strings of the trees of the left side -/

/-- **Every tree of the left side has the node of its string**, reading the string of its contour on `W`, or no node
when its contour is empty. -/
def LeftNodesOK (W ws₀ : WordProgram) : List (Bool × RTree) → List (Option ℕ) → Prop
  | [], _ => True
  | f :: fs, nodes =>
    if f.1 then LeftNodesOK W ws₀ fs nodes
    else (match nodes.headD none with
      | none => f.2.contour = []
      | some p => p < W.length ∧ W.word p = itemsString ws₀ f.2.contour) ∧ LeftNodesOK W ws₀ fs nodes.tail

theorem leftNodes_ok {W ws₀ : WordProgram} : ∀ (ws : WordProgram) (fs : List (Bool × RTree)), Backward ws →
    (∀ f ∈ fs, f.2.NodesBelow ws₀.length) → (∃ m, ws = ws₀ ++ m) → (∃ more, W = (leftNodes ws fs).2 ++ more) →
    LeftNodesOK W ws₀ fs (leftNodes ws fs).1
  | _, [], _, _, _, _ => trivial
  | ws, f :: fs, hB, hl, ⟨m, hm⟩, ⟨more, hW⟩ => by
    have hlen : ws₀.length ≤ ws.length := by rw [hm]; simp
    have hl' : ∀ g ∈ f :: fs, g.2.NodesBelow ws.length := fun g hg => RTree.nodesBelow_le hlen g.2 (hl g hg)
    by_cases hf : f.1 = true
    · have e : leftNodes ws (f :: fs) = leftNodes ws fs := by simp [leftNodes, hf]
      rw [e] at hW ⊢
      simp only [LeftNodesOK, hf, ite_true]
      exact leftNodes_ok ws fs hB (fun g hg => hl g (List.mem_cons_of_mem _ hg)) ⟨m, hm⟩ ⟨more, hW⟩
    · have hc := RTree.contour_below f.2 (hl' f List.mem_cons_self)
      obtain ⟨⟨m₀, hm₀⟩, hB₀, hP₀, hw₀, -⟩ := pushAll_spec hB f.2.contour hc
      have hl₁ : ∀ g ∈ fs, g.2.NodesBelow (pushAll ws f.2.contour).2.length := fun g hg =>
        RTree.nodesBelow_le (by rw [hm₀]; simp) g.2 (hl' g (List.mem_cons_of_mem _ hg))
      obtain ⟨⟨m₁, hm₁⟩, -, -⟩ := leftNodes_spec (pushAll ws f.2.contour).2 fs hB₀ hl₁
      have e : leftNodes ws (f :: fs) = ((pushAll ws f.2.contour).1 :: (leftNodes (pushAll ws f.2.contour).2 fs).1,
          (leftNodes (pushAll ws f.2.contour).2 fs).2) := by simp [leftNodes, hf, stringNode]
      rw [e] at hW ⊢
      simp only [LeftNodesOK, hf, Bool.false_eq_true, ite_false, List.headD_cons, List.tail_cons]
      refine ⟨?_, leftNodes_ok _ fs hB₀ (fun g hg => hl g (List.mem_cons_of_mem _ hg)) ⟨m ++ m₀, by
        rw [hm₀, hm, List.append_assoc]⟩ ⟨more, hW⟩⟩
      cases ho : (pushAll ws f.2.contour).1 with
      | none => exact pushAll_none_iff ws f.2.contour ho
      | some P =>
        have hP := hP₀ P ho
        refine ⟨by rw [hW, hm₁]; simp; omega, ?_⟩
        rw [hW, hm₁, List.append_assoc, WordProgram.word_append _ _ hP]
        have := hw₀
        rw [ho] at this
        rw [show (pushAll ws f.2.contour).2.word P = itemsString ws f.2.contour from this, hm,
          itemsString_grow _ _ _ (RTree.contour_below f.2 (hl f List.mem_cons_self))]

/-- No node of the string of the left side means no contour on the left side. -/
theorem leftNodes_none : ∀ (ws : WordProgram) (fs : List (Bool × RTree)),
    (leftNodes ws fs).1.filterMap id = [] → stretchContour (fs.filter fun f => !f.1) = []
  | _, [], _ => rfl
  | ws, f :: fs, h => by
    by_cases hf : f.1 = true
    · have e : leftNodes ws (f :: fs) = leftNodes ws fs := by simp [leftNodes, hf]
      rw [e] at h
      simp only [List.filter_cons, hf, Bool.not_true, Bool.false_eq_true, ite_false]
      exact leftNodes_none ws fs h
    · have hf' : f.1 = false := by simpa using hf
      have e : leftNodes ws (f :: fs) = ((pushAll ws f.2.contour).1 :: (leftNodes (pushAll ws f.2.contour).2 fs).1,
          (leftNodes (pushAll ws f.2.contour).2 fs).2) := by simp [leftNodes, hf, stringNode]
      rw [e] at h
      rw [stretchContour_lefts_cons f fs hf']
      cases ho : (pushAll ws f.2.contour).1 with
      | none =>
        rw [ho] at h
        simp only [List.filterMap_cons, id] at h
        rw [pushAll_none_iff ws f.2.contour ho, leftNodes_none _ fs h]; rfl
      | some P =>
        rw [ho] at h
        simp at h

namespace Record

variable {K : RecordKit} {r : Record} (hI : RunInv K r) (d : ℕ)
include hI

/-- No node of the string of `I` means no contour of `I`. -/
theorem sb_sI_none (h : (r.sbParts d).sI.1 = none) : r.sbIc d = [] :=
  pushAll_none_iff r.program _ h

/-- No node of the string of the left side means no contour on the left side. -/
theorem sb_sLL_none (h : (r.sbParts d).sLL.1 = none) : r.sbLc d = [] := by
  have h₁ := pushAll_none_iff (r.sbParts d).sL.2 _ h
  have h₂ : (r.sbParts d).sL.1.filterMap id = [] := List.map_eq_nil_iff.mp h₁
  exact leftNodes_none _ _ h₂

/-- The nodes of the strings of the trees of the left side, on the program of the move. -/
theorem sb_leftNodes_ok :
    LeftNodesOK (r.sb d).program r.program ((r.sbParts d).J ++ (r.sbParts d).I) (r.sbParts d).sL.1 := by
  obtain ⟨⟨m₁, e₁⟩, hB₁, -⟩ := Record.sb_sI_spec hI d
  obtain ⟨m, em⟩ := sb_program_grow_sLL hI d
  obtain ⟨-, -, -, ⟨m', em'⟩⟩ := Record.sb_sLL_spec hI d
  refine leftNodes_ok _ _ hB₁ (fun f hf => (Record.sb_JI_fine hI d f hf).1) ⟨m₁, e₁⟩ ⟨m' ++ m, ?_⟩
  rw [em, em', List.append_assoc]; rfl

end Record


theorem dualCupWords_append (ws : WordProgram) (a b : List (ℕ × Bool)) :
    dualCupWords ws (a ++ b) = dualCupWords ws b ++ dualCupWords ws a := by
  simp [dualCupWords]

theorem cupWords_append (ws : WordProgram) (a b : List (ℕ × Bool)) :
    cupWords ws (a ++ b) = cupWords ws a ++ cupWords ws b := by
  simp [cupWords]

theorem flatten_dualCupWords (ws : WordProgram) (l : List (ℕ × Bool)) :
    (dualCupWords ws l).flatten = WordNode.dualWord (cupWords ws l).flatten := by
  rw [dualWord_flatten]; simp [dualCupWords, cupWords, List.map_map, Function.comp_def]

theorem RForest.ritems_ofListS' : ∀ ts : List RTree, (RForest.ofListS ts).ritems = ts.flatMap RTree.ritems
  | [] => rfl
  | t :: ts => by simp [RForest.ofListS, RForest.ritems, RForest.ritems_ofListS' ts]

namespace Record

variable {K : RecordKit} {r : Record} (hI : RunInv K r) (d : ℕ)
include hI

theorem sbV_trees : ∀ fs : List (Bool × RTree), (∀ f ∈ fs, f.2 ∈ r.rtrees) →
    (fs.flatMap fun f => f.2.ritems).map (r.sbV d) = cupWords (r.sb d).program (stretchContour fs)
  | [], _ => rfl
  | f :: fs, h => by
    simp only [List.flatMap_cons, List.map_append, stretchContour] at *
    rw [Record.sbV_tree hI d (h f List.mem_cons_self), sbV_trees fs fun g hg => h g (List.mem_cons_of_mem _ hg),
      cupWords_append]
    rfl

theorem itemsString_sb {l : List (ℕ × Bool)} (hl : ∀ x ∈ l, x.1 < r.program.length) :
    itemsString r.program l = (cupWords (r.sb d).program l).flatten := by
  obtain ⟨more, hmore⟩ := (Record.sb_extends hI d).program
  rw [hmore, cupWords_grow hl, itemsString_eq_cupWords]

/-- **The graft at `Q_y` reads the contours of the trees of `J I` and the duals of those of the left side, merged.** -/
theorem sb_ygR_coarse : ∀ (fs : List (Bool × RTree)) (keys : List ℕ) (nodes : List (Option ℕ)),
    (∀ f ∈ fs, f.2 ∈ r.rtrees) → LeftNodesOK (r.sb d).program r.program fs nodes →
    (∀ k ∈ keys, 2 * r.sbKeyBound ≤ k) → (fs.filter fun f => !f.1).length ≤ keys.length →
    Coarsens (cupWords (r.sb d).program (stretchContour fs) ++
        dualCupWords (r.sb d).program (stretchContour (fs.filter fun f => !f.1)))
      ((ygR fs keys nodes).ritems.map (r.sbV d))
  | [], _, _, _, _, _, _ => Coarsens.nil
  | f :: fs, keys, nodes, hfs, hok, hk, hlen => by
    have ht := hfs f List.mem_cons_self
    have hfs' : ∀ g ∈ fs, g.2 ∈ r.rtrees := fun g hg => hfs g (List.mem_cons_of_mem _ hg)
    have hcb : ∀ x ∈ f.2.contour, x.1 < r.program.length := RTree.contour_below f.2 (hI.treesBelow _ ht)
    by_cases hf : f.1 = true
    · simp only [LeftNodesOK, hf, ite_true] at hok
      have e : ygR (f :: fs) keys nodes = .equality (.cons f.2 (.cons (ygR fs keys nodes) .nil)) := by
        simp [ygR, hf]
      rw [e]
      simp only [RTree.ritems, RForest.ritems, List.append_nil, List.map_append, stretchContour, List.flatMap_cons,
        List.filter_cons, hf, Bool.not_true, Bool.false_eq_true, ite_false, cupWords_append, List.append_assoc]
      refine (Coarsens.refl _).of_eq rfl (Record.sbV_tree hI d ht).symm |>.append ?_
      exact sb_ygR_coarse fs keys nodes hfs' hok hk (by simpa [List.filter_cons, hf] using hlen)
    · have hf' : f.1 = false := by simpa using hf
      simp only [LeftNodesOK, hf, Bool.false_eq_true, ite_false] at hok
      obtain ⟨hnode, hok'⟩ := hok
      have hlen' : (fs.filter fun f => !f.1).length ≤ keys.tail.length := by
        simp [List.filter_cons, hf'] at hlen; simp; omega
      have hk' : ∀ k ∈ keys.tail, 2 * r.sbKeyBound ≤ k := fun k h => hk k (List.mem_of_mem_tail h)
      have ih := sb_ygR_coarse fs keys.tail nodes.tail hfs' hok' hk' hlen'
      have hSC : stretchContour (f :: fs) = f.2.contour ++ stretchContour fs := by simp [stretchContour]
      rw [hSC, stretchContour_lefts_cons f fs hf', cupWords_append, dualCupWords_append]
      revert hnode
      cases hn : nodes.headD none with
      | none =>
        intro hc
        have e : ygR (f :: fs) keys nodes = ygR fs keys.tail nodes.tail := by
          simp only [ygR, hf', Bool.false_eq_true, ite_false]; rw [hn]
        rw [e, hc]
        simpa [cupWords, dualCupWords] using ih
      | some p =>
        rintro ⟨hp, hw⟩
        have e : ygR (f :: fs) keys nodes = .crossing (keys.headD 0) p true (ygR fs keys.tail nodes.tail) := by
          simp only [ygR, hf', Bool.false_eq_true, ite_false]; rw [hn]
        rw [e]
        have hkey : 2 * r.sbKeyBound ≤ keys.headD 0 := by
          cases keys with
          | nil => simp [List.filter_cons, hf'] at hlen
          | cons k ks => exact hk k List.mem_cons_self
        have hinv : r.sbInv (keys.headD 0) = true := by
          unfold Record.sbInv; rw [if_neg (by omega), if_neg (by omega)]
        have hW : (r.sb d).program.word p = (cupWords (r.sb d).program f.2.contour).flatten := by
          rw [hw, itemsString_sb hI d hcb]
        simp only [RTree.ritems, List.map_cons, List.map_append, List.map_nil]
        have hnear : r.sbV d ⟨keys.headD 0, some false, p⟩ = (cupWords (r.sb d).program f.2.contour).flatten := by
          simp only [Record.sbV, itemWordBy, hinv, crossWord, ite_true]
          rw [dualWord_dualWord_sb, hW]
        have hfar : r.sbV d ⟨keys.headD 0, some true, p⟩ = (dualCupWords (r.sb d).program f.2.contour).flatten := by
          simp only [Record.sbV, itemWordBy, hinv, crossWord, ite_true]
          rw [hW, flatten_dualCupWords]
        rw [hnear, hfar]
        have := ((Coarsens.single (cupWords (r.sb d).program f.2.contour)).append ih).append
          (Coarsens.single (dualCupWords (r.sb d).program f.2.contour))
        simpa [List.append_assoc] using this

/-- **The graft at `P_x` reads the string of `I`, the contour of the trees of the left side and the dual of the string
of `I`, merged.** -/
theorem sb_xg_coarse :
    Coarsens (cupWords (r.sb d).program (r.sbIc d) ++ cupWords (r.sb d).program (r.sbLc d) ++
        dualCupWords (r.sb d).program (r.sbIc d))
      ((r.sbParts d).xg.ritems.map (r.sbV d)) := by
  have hJI : ∀ f ∈ (r.sbParts d).J ++ (r.sbParts d).I, f.2 ∈ r.rtrees := by
    intro f hf
    rcases List.mem_append.mp hf with h | h
    · exact r.mem_rtrees_of_lookup _ f h
    · exact r.mem_rtrees_of_lookup _ f h
  have hL : ∀ f ∈ ((r.sbParts d).J ++ (r.sbParts d).I).filter (fun f => !f.1), f.2 ∈ r.rtrees := fun f hf =>
    hJI f (List.mem_filter.mp hf).1
  have hleft : (RTree.equality (RForest.ofListS ((((r.sbParts d).J ++ (r.sbParts d).I).filter fun f => !f.1).map
      Prod.snd))).ritems.map (r.sbV d) = cupWords (r.sb d).program (r.sbLc d) := by
    simp only [RTree.ritems, RForest.ritems_ofListS', List.flatMap_map]
    exact sbV_trees hI d _ hL
  have hx : (r.sbParts d).xg = xgR (2 * r.sbKeyBound) (r.sbParts d).sI.1 ((r.sbParts d).J ++ (r.sbParts d).I) := rfl
  rw [hx]
  cases hs : (r.sbParts d).sI.1 with
  | none =>
    rw [sb_sI_none hI d hs]
    simp only [xgR]
    rw [hleft]
    simpa [cupWords, dualCupWords] using Coarsens.refl (cupWords (r.sb d).program (r.sbLc d))
  | some p =>
    have hcI : ∀ x ∈ r.sbIc d, x.1 < r.program.length := by
      intro x hx
      obtain ⟨f, hf, hx⟩ := List.mem_flatMap.mp hx
      exact RTree.contour_below f.2 (Record.sb_JI_fine hI d f (List.mem_append_right _ hf)).1 x hx
    have hW : (r.sb d).program.word p = (cupWords (r.sb d).program (r.sbIc d)).flatten := by
      obtain ⟨-, -, hwI, -⟩ := Record.sb_cupsHyps hI d
      rw [hwI p hs, itemsString_eq_cupWords]
    have hinv : r.sbInv (2 * r.sbKeyBound) = true := by
      unfold Record.sbInv; rw [if_neg (by omega), if_neg (by omega)]
    simp only [xgR, RTree.ritems, List.map_cons, List.map_append, List.map_nil]
    rw [show RForest.ritems (RForest.ofListS ((((r.sbParts d).J ++ (r.sbParts d).I).filter fun f => !f.1).map
      Prod.snd)) = (RTree.equality (RForest.ofListS ((((r.sbParts d).J ++ (r.sbParts d).I).filter fun f => !f.1).map
      Prod.snd))).ritems from rfl, hleft]
    have hnear : r.sbV d ⟨2 * r.sbKeyBound, some false, p⟩ = (cupWords (r.sb d).program (r.sbIc d)).flatten := by
      simp only [Record.sbV, itemWordBy, hinv, crossWord, ite_true]
      rw [dualWord_dualWord_sb, hW]
    have hfar : r.sbV d ⟨2 * r.sbKeyBound, some true, p⟩ = (dualCupWords (r.sb d).program (r.sbIc d)).flatten := by
      simp only [Record.sbV, itemWordBy, hinv, crossWord, ite_true]
      rw [hW, flatten_dualCupWords]
    rw [hnear, hfar]
    have := ((Coarsens.single (cupWords (r.sb d).program (r.sbIc d))).append
      (Coarsens.refl (cupWords (r.sb d).program (r.sbLc d)))).append
      (Coarsens.single (dualCupWords (r.sb d).program (r.sbIc d)))
    simpa [List.append_assoc] using this

end Record

end SymPlGH.Paper.Section14Record
