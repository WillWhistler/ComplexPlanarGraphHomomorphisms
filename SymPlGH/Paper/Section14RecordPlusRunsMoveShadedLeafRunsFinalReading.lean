module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsFinalHub
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedRecord

/-!
# The final digon: the reading of `W` after the first retirement (proof of Lemma 14.23)

In the final digon, read at its tip on the shore `R`, the face `W` reads after the first retirement `S_h M' C_r`:
the white corner of the hub, the near side of the crossing `2b`, the items of the trees of the left side and the far
side of `2b`, all through the re-rooting. The tree of the hub is not re-rooted (its root is the corner `P_x`), and the
re-rooting of the tree of the leaf renames no key of these items; the white corner of the hub reads the items of the
tree of the hub. So `W` reads exactly the items of the closed tree of the hub, in order (`sl_final_reading`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Paper.Section14OpenUnmarked

theorem ofListS_ritems_sl : ∀ ts : List RTree, (RTree.equality (RForest.ofListS ts)).ritems = ts.flatMap RTree.ritems
  | [] => rfl
  | t :: ts => by
    have ih := ofListS_ritems_sl ts
    simp only [RForest.ofListS, RTree.ritems, RForest.ritems, List.flatMap_cons] at ih ⊢
    rw [ih]

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R}
  {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}

/-- **In the final digon `W` reads after the first retirement the items of the closed tree of the hub** (see the head
of the file). -/
theorem sl_final_reading {x : Input D} {r : Record} {d : ℕ} (hH : Holds D K Kt letters decs PM x r)
    (ha : Applies r .shadedLeaf d) (hfin : r.graph.slFinal d = true) (hside : r.graph.slSide d = true) :
    r.slBoxSg d ++ r.slBoxM d ++ r.slBoxCr d = (r.slTh₀ d).ritems := by
  obtain ⟨hrho, -, hseg⟩ := sl_final_segR hH ha hfin hside
  have hI := hH.1
  have hH₀ := hH
  obtain ⟨-, -, -, -, -, -, -, -, -, nm, Dt, _, _, st, hden, hu, -, -, -, -⟩ := hH₀
  obtain ⟨e, hde⟩ := hden.exists_e
  have h := slShape_of_denotes hde hu hI ha
  have hcx : r.graph.slClosedX d = true := by simp [DartCode.slClosedX, hfin]
  have hvx : (r.sbParts d).vx = (r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil), []) := by
    rw [Record.sbParts_vx]; unfold sbRerootAt; rw [if_pos (h.closedX hcx).1]
  have hvx' : (r.slParts d).vx = (r.sbParts d).vx := rfl
  have hrl : ∀ it : RItem, it.key ∉ sbPath r d → r.slRl d it = it := by
    intro it hk
    show relabel r.sbKeyBound (r.sbRrKeys d) it = it
    unfold relabel
    rw [if_neg (fun hm => hk ((Record.sbRrKeys_iff r d it.key).mp hm))]
  have hpath : ∀ κ ∈ sbPath r d, κ < r.sbKeyBound := by
    intro κ hκ
    rcases List.mem_append.mp hκ with hκ | hκ
    · rw [hvx] at hκ; cases hκ
    · have := sl_vy_path_keys h κ hκ
      refine lt_foldr_max_succ _ κ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨_, ?_, this⟩))
      show _ ∈ r.vertexTrees.map Prod.snd ++ _
      refine List.mem_append_left _ (List.mem_map_of_mem ?_)
      rw [List.getD_eq_getElem _ _ h.iy_lt]; exact List.getElem_mem _
  -- the items keep their keys
  have hX : ∀ it ∈ r.slSegR d, r.slRl d it = it := by
    intro it hit
    refine hrl it fun hk => ?_
    rw [hseg, hvx', hvx] at hit
    have hk' := RTree.ritems_key_mem _ it hit
    rcases List.mem_append.mp hk with hk | hk
    · rw [hvx] at hk; cases hk
    · exact sl_X_off_vy hI h _ hk' hk
  have h2b : ∀ c, ∀ it ∈ r.sbSide2b d c, r.slRl d it = it := by
    intro c it hit
    refine hrl it fun hk => ?_
    unfold Record.sbSide2b at hit
    split at hit
    · simp only [List.mem_singleton] at hit
      subst hit
      have := hpath _ hk
      simp only at this; omega
    · cases hit
  have hL : ∀ it ∈ r.sbLeftItems d, r.slRl d it = it := by
    intro it hit
    refine hrl it fun hk => ?_
    unfold Record.sbLeftItems at hit
    obtain ⟨f, hf, hitf⟩ := List.mem_flatMap.mp hit
    have hf' := (List.mem_filter.mp hf).1
    have hmem : f.2 ∈ r.stretches.flatMap fun s => s.2.map Prod.snd := by
      have hJI : r.sbJI d = (r.sbParts d).J ++ (r.sbParts d).I := rfl
      rw [hJI] at hf'
      have hlk : ∀ E, f ∈ (r.stretches.lookup E).getD [] → f.2 ∈ r.stretches.flatMap fun s => s.2.map Prod.snd := by
        intro E hE
        cases hl : r.stretches.lookup E with
        | none => rw [hl] at hE; cases hE
        | some l =>
          rw [hl] at hE
          exact List.mem_flatMap.mpr ⟨(E, l), mem_of_lookup' hl, List.mem_map_of_mem hE⟩
      rcases List.mem_append.mp hf' with h1 | h1
      · exact hlk _ h1
      · exact hlk _ h1
    exact sl_stretch_off hI h hmem _ (RTree.ritems_key_mem _ it hitf) hk
  have hmap : ∀ l : List RItem, (∀ it ∈ l, r.slRl d it = it) → l.map (r.slRl d) = l := fun l hl => by
    conv_rhs => rw [← List.map_id l]
    exact List.map_congr_left hl
  have hside' : (r.graph.slSide d = true) := hside
  unfold Record.slBoxSg Record.slBoxM Record.slBoxCr
  simp only [hside', if_true, hrho, List.nil_append]
  rw [hmap _ hX, hmap _ (h2b false), hmap _ fun it hit => by
    rcases List.mem_append.mp hit with h1 | h1
    · exact hL it h1
    · exact h2b true it h1]
  have hth : r.slTh₀ d = closedWith (r.sbParts d).vx.1.2 (xgR (2 * r.sbKeyBound) (r.sbParts d).sI.1 (r.sbJI d)) := by
    unfold Record.slTh₀; rw [hside]; rfl
  rw [hth, hseg, hvx']
  simp only [closedWith, RTree.ritems, RForest.ritems, List.append_nil]
  unfold Record.sbSide2b Record.sbLeftItems xgR
  cases (r.sbParts d).sI.1 with
  | none =>
    simp only [List.nil_append, List.append_nil]
    rw [ofListS_ritems_sl, List.flatMap_map]
  | some p =>
    simp only [RTree.ritems, List.cons_append, List.singleton_append, List.append_assoc]
    rw [show (RForest.ofListS _).ritems = (RTree.equality (RForest.ofListS _)).ritems from rfl, ofListS_ritems_sl,
      List.flatMap_map]
    rfl

end SymPlGH.Paper.Section14Record
