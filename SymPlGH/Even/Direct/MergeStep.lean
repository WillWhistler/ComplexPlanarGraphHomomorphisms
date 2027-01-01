module

public import SymPlGH.Even.Direct.DrawingStep
public import SymPlGH.Even.Direct.Merge

/-!
# Identifying ribbons on the drawing

Lemma 14.8: the stem of a degree-two vertex contracts to deltas,
which identify ribbons (`merge_region`). On the whole drawing this is one step of a writer: the region
is removed with its internal ribbons, every ribbon `b_k` is merged into `a_k`, and the other nodes are
renamed accordingly.

* `Macro.mergeRegion`, `macroDenote_mergeRegion`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

/-- The drawing with the region `R` and its internal ribbons `I` removed and each ribbon `b_k`
merged into `a_k` (`pairs` lists the `(a_k, b_k)`). -/
def Macro.mergeRegion (m : Macro) (R : List MacroVertex) (I : List ℕ) (pairs : List (ℕ × ℕ)) : Macro :=
  (m.1,(m.2.1.filter (fun r => decide (r.1 ∉ I ∧ r.1 ∉ pairs.map Prod.snd)),
    (eraseAll m.2.2 R).map (renameNode (mergeRename pairs))))

/-- The merge renaming fixes a name or sends a merged name to its partner. -/
theorem mergeRename_mem (pairs : List (ℕ × ℕ)) (e : ℕ) :
    mergeRename pairs e = e ∨ ∃ p ∈ pairs, p.2 = e ∧ mergeRename pairs e = p.1 := by
  unfold mergeRename
  cases hfind : pairs.find? (fun p => p.2 = e) with
  | none => left; rfl
  | some p =>
      right
      exact ⟨p,List.mem_of_find?_eq_some hfind,by simpa using List.find?_some hfind,rfl⟩

/-- The merge renaming never gives a merged name. -/
theorem mergeRename_not_snd (pairs : List (ℕ × ℕ)) (apart : ∀ p ∈ pairs, p.1 ∉ pairs.map Prod.snd) (e : ℕ) :
    mergeRename pairs e ∉ pairs.map Prod.snd := by
  unfold mergeRename
  cases hfind : pairs.find? (fun p => p.2 = e) with
  | none =>
      simp only
      intro h
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
      have := List.find?_eq_none.mp hfind p hp
      simp at this
  | some p =>
      simp only
      exact apart p (List.mem_of_find?_eq_some hfind)

/-- **A region contracting to deltas identifies ribbons, on the drawing** (Section 14). -/
theorem macroDenote_mergeRegion {K : Type} [CommRing K] (A : Alphabet K) (m : Macro) (R : List MacroVertex)
    (I : List ℕ) (pairs : List (ℕ × ℕ)) (sub : R.Subperm m.2.2) (names : (m.2.1.map Prod.fst).Nodup)
    (inI : ∀ e ∈ I, e ∈ m.2.1.map Prod.fst) (inSnd : ∀ e ∈ pairs.map Prod.snd, e ∈ m.2.1.map Prod.fst)
    (ndI : I.Nodup) (ndSnd : (pairs.map Prod.snd).Nodup) (sndI : ∀ e ∈ pairs.map Prod.snd, e ∉ I)
    (apart : ∀ p ∈ pairs, p.1 ∉ pairs.map Prod.snd) (fstOld : ∀ p ∈ pairs, p.1 ∈ m.2.1.map Prod.fst ∧ p.1 ∉ I)
    (words : ∀ p ∈ pairs, macroWord m p.2 = macroWord m p.1)
    (restPorts : ∀ v ∈ eraseAll m.2.2 R, ∀ p ∈ v.2, p.1 ∈ m.2.1.map Prod.fst ∧ p.1 ∉ I)
    (hR : ∀ c : ℕ → List ℕ, (∀ e, e ∈ (m.2.1.map Prod.fst).filter (fun e => decide (e ∉ I ∧ e ∉ pairs.map Prod.snd)) ∨
        e ∈ pairs.map Prod.snd → Valid A.dim (macroWord m e) (c e)) →
      regionValue A m.1 (macroWord m) I R c = deltaProd pairs c) :
    macroDenote A m = macroDenote A (m.mergeRegion R I pairs) := by
  set B := (m.2.1.map Prod.fst).filter (fun e => decide (e ∉ I ∧ e ∉ pairs.map Prod.snd)) with hB
  set S := pairs.map Prod.snd with hS
  set rest := eraseAll m.2.2 R with hrest
  have permRest : (rest ++ R).Perm m.2.2 := eraseAll_append_perm m.2.2 R sub
  have permNames : (m.2.1.map Prod.fst).Perm (B ++ (S ++ I)) := by
    refine (List.perm_ext_iff_of_nodup names ?_).mpr fun e => ?_
    · refine List.nodup_append.mpr ⟨names.filter _,List.nodup_append.mpr ⟨ndSnd,ndI,fun x hx y hy e => sndI x hx (e ▸ hy)⟩,?_⟩
      intro x hx y hy e
      subst e
      have := (List.mem_filter.mp hx).2
      simp only [decide_eq_true_eq] at this
      rcases List.mem_append.mp hy with h | h
      · exact this.2 h
      · exact this.1 h
    · constructor
      · intro he
        by_cases hI : e ∈ I
        · exact List.mem_append_right _ (List.mem_append_right _ hI)
        · by_cases hs : e ∈ S
          · exact List.mem_append_right _ (List.mem_append_left _ hs)
          · exact List.mem_append_left _ (List.mem_filter.mpr ⟨he,by simp only [decide_eq_true_eq]; exact ⟨hI,hs⟩⟩)
      · intro he
        rcases List.mem_append.mp he with h | h
        · exact (List.mem_filter.mp h).1
        · rcases List.mem_append.mp h with h | h
          · exact inSnd e h
          · exact inI e h
  have newNames : (m.mergeRegion R I pairs).2.1.map Prod.fst = B := by
    simp only [Macro.mergeRegion,hB,List.filter_map]
    rfl
  have wordB : ∀ e ∈ B, macroWord (m.mergeRegion R I pairs) e = macroWord m e := by
    intro e he
    have keep := (List.mem_filter.mp he).2
    unfold macroWord Macro.mergeRegion
    simp only
    rw [lookup_filter_of_keep _ _ e fun v => by simpa using keep]
  have renamedPorts : ∀ v ∈ rest, ∀ p ∈ (renameNode (mergeRename pairs) v).2, p.1 ∈ B := by
    intro v hv p hp
    simp only [renameNode,List.mem_map] at hp
    obtain ⟨q,hq,rfl⟩ := hp
    obtain ⟨qOld,qI⟩ := restPorts v hv q hq
    have notS := mergeRename_not_snd pairs apart q.1
    rcases mergeRename_mem pairs q.1 with h | ⟨r,hr,_,h⟩
    · rw [h] at notS ⊢
      exact List.mem_filter.mpr ⟨qOld,by simp only [decide_eq_true_eq]; exact ⟨qI,notS⟩⟩
    · rw [h] at notS ⊢
      exact List.mem_filter.mpr ⟨(fstOld r hr).1,by simp only [decide_eq_true_eq]; exact ⟨(fstOld r hr).2,notS⟩⟩
  unfold macroDenote netValue
  rw [newNames,sumCol_perm A.dim (macroWord m) permNames names,sumCol_append,
    sumCol_congr_word A.dim (macroWord m) _ B wordB]
  have ndB : B.Nodup := names.filter _
  refine sumCol_congr A.dim (macroWord m) B ndB _ _ _ fun c validB _ => ?_
  have inner : sumCol A.dim (macroWord m) (S ++ I) (fun c' => (m.2.2.map (vertexTensor A m.1 (macroWord m) c')).prod) c =
      regionValue A m.1 (macroWord m) (S ++ I) (rest ++ R) c := by
    unfold regionValue
    congr 1
    funext c'
    exact ((permRest.symm).map _).prod_eq
  rw [inner,merge_region A m.1 (macroWord m) pairs I B rest R apart ndSnd words
    (fun p hp => List.mem_filter.mpr ⟨(fstOld p hp).1,by simp only [decide_eq_true_eq]; exact ⟨(fstOld p hp).2,apart p hp⟩⟩)
    (fun p hp h => by
      have := (List.mem_filter.mp h).2
      simp only [decide_eq_true_eq] at this
      exact this.2 (List.mem_map_of_mem hp))
    (fun v hv e he hp => by
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
      exact (restPorts v hv q hq).2 he)
    hR c validB]
  unfold regionValue
  simp only [sumCol]
  congr 1
  refine List.map_congr_left fun v hv => ?_
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
  exact (vertexTensor_congr_word A m.1 (macroWord m) _ c _ fun p hp => wordB p.1 (renamedPorts w hw p hp)).symm

end SymPlGH.Record.Direct
