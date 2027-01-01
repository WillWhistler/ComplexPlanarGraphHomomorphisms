module

public import SymPlGH.Even.Direct.White.WhiteBigonCut
public import SymPlGH.Even.Direct.Cut.CutFaces
public import SymPlGH.Even.Direct.FaceRep

/-!
# The white faces after the cut of a white bigon

See Section 14. The cut of a white bigon at `d` deletes the white face
`{d, face d}` and the two edges around it; every other white face keeps its darts and their order
(`bigon_cut_face_white`, `bigon_cut_face_iterate`). A dart is read after the cut at the first white survivor of its
face (`LiveMap.bigonRep`), the white darts of the deleted face at a chosen white survivor `w`; darts on one face before
the cut are then read on one face after it (`bigonRep_sameFace`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.Record.Direct.LiveMap

/-- The first white dart of the face of `a` (from `a` on) that survives the cut of the white bigon at `d`, or `w` if
there is none. -/
def LiveMap.bigonRep (M : LiveMap) (d w a : ℕ) : ℕ :=
  M.firstOnFace (fun t => t < M.count ∧ M.black t = false ∧ t ∉ M.bigonErased d) w a

section BigonFaces

variable {M M' : LiveMap} {d : ℕ}

/-- **A white survivor is followed in its face by a white survivor, read after the cut** (Theorem 14.10): the cut of a
white bigon changes no white face but the bigon. -/
theorem bigon_cut_face_white (col : M.Coloured) (b : M.WhiteBigonAt d)
    (step : M.CutStep M' (dartCrosswalk M.count (M.bigonErased d)) (fun o => M.bigonSplice d (M.rot o)) M.pair)
    {o : ℕ} (ho : o ∈ dartCrosswalk M.count (M.bigonErased d)) (wo : M.black o = false) :
    M.face o ∈ dartCrosswalk M.count (M.bigonErased d) ∧ M.black (M.face o) = false ∧
      M'.face ((dartCrosswalk M.count (M.bigonErased d)).idxOf o) =
        (dartCrosswalk M.count (M.bigonErased d)).idxOf (M.face o) := by
  obtain ⟨olt,oE⟩ := mem_dartCrosswalk.mp ho
  have flt := col.face_lt o olt
  have wf : M.black (M.face o) = false := by rw [col.blackFace o olt,wo]
  have elt := col.face_lt d b.lt
  have bp : M.black (M.pair d) = true := by simp [col.blackPair d b.lt,b.white]
  have bpe : M.black (M.pair (M.face d)) = true := by simp [col.blackPair _ elt,col.blackFace d b.lt,b.white]
  have fS : M.face o ∈ dartCrosswalk M.count (M.bigonErased d) := by
    refine mem_dartCrosswalk.mpr ⟨flt,fun h => oE ?_⟩
    rcases (M.mem_bigonErased d _).mp h with h | h | h | h
    · have : o = M.face d := col.face_inj _ olt _ elt (by rw [h,b.two])
      rw [this,M.mem_bigonErased]; simp
    · have : o = d := col.face_inj _ olt _ b.lt h
      rw [this,M.mem_bigonErased]; simp
    · exfalso; rw [h,bp] at wf; cases wf
    · exfalso; rw [h,bpe] at wf; cases wf
  refine ⟨fS,wf,?_⟩
  rw [bigon_cut_face col b step ho]
  congr 1
  refine M.bigonSplice_of_ne d _ (fun h => ?_) (fun h => ?_)
  · rw [h,bp] at wf; cases wf
  · rw [h,bpe] at wf; cases wf

/-- The white face of a white survivor, read after the cut, step by step. -/
theorem bigon_cut_face_iterate (col : M.Coloured) (b : M.WhiteBigonAt d)
    (step : M.CutStep M' (dartCrosswalk M.count (M.bigonErased d)) (fun o => M.bigonSplice d (M.rot o)) M.pair)
    {o : ℕ} (ho : o ∈ dartCrosswalk M.count (M.bigonErased d)) (wo : M.black o = false) :
    ∀ n, M.face^[n] o ∈ dartCrosswalk M.count (M.bigonErased d) ∧ M.black (M.face^[n] o) = false ∧
      M'.face^[n] ((dartCrosswalk M.count (M.bigonErased d)).idxOf o) =
        (dartCrosswalk M.count (M.bigonErased d)).idxOf (M.face^[n] o)
  | 0 => ⟨ho,wo,rfl⟩
  | n + 1 => by
      obtain ⟨h₁,h₂,h₃⟩ := bigon_cut_face_iterate col b step ho wo n
      obtain ⟨g₁,g₂,g₃⟩ := bigon_cut_face_white col b step h₁ h₂
      refine ⟨?_,?_,?_⟩
      · rw [Function.iterate_succ_apply']; exact g₁
      · rw [Function.iterate_succ_apply']; exact g₂
      · rw [Function.iterate_succ_apply',Function.iterate_succ_apply',h₃,g₃]

/-- The white survivors of the cut. -/
abbrev WhiteSurvivor (M : LiveMap) (d t : ℕ) : Prop := t < M.count ∧ M.black t = false ∧ t ∉ M.bigonErased d

/-- When some face iterate survives, the representative is the first surviving iterate. -/
theorem bigonRep_good {w a : ℕ} (h : ∃ j, WhiteSurvivor M d (M.face^[j] a)) :
    ∃ j, M.face^[j] a = M.bigonRep d w a ∧ WhiteSurvivor M d (M.bigonRep d w a) ∧
      ∀ i < j, ¬ WhiteSurvivor M d (M.face^[i] a) :=
  firstOnFace_good (P := WhiteSurvivor M d) h

/-- When no face iterate survives, the representative is the default. -/
theorem bigonRep_none {w a : ℕ} (h : ¬ ∃ j, WhiteSurvivor M d (M.face^[j] a)) : M.bigonRep d w a = w :=
  firstOnFace_none (P := WhiteSurvivor M d) h

/-- A surviving dart is its own representative. -/
theorem bigonRep_self {w a : ℕ} (ha : WhiteSurvivor M d a) : M.bigonRep d w a = a :=
  firstOnFace_self (P := WhiteSurvivor M d) ha

/-- The representative is a white survivor, when the chosen dart `w` is. -/
theorem bigonRep_survivor {w a : ℕ} (hw : WhiteSurvivor M d w) : WhiteSurvivor M d (M.bigonRep d w a) := by
  by_cases h : ∃ j, WhiteSurvivor M d (M.face^[j] a)
  · obtain ⟨_,_,g,_⟩ := bigonRep_good (w := w) h
    exact g
  · rw [bigonRep_none h]; exact hw

/-- **Darts on one face before the cut are read on one face after it** (Theorem 14.10). -/
theorem bigonRep_sameFace (col : M.Coloured) (col' : M'.Coloured) (b : M.WhiteBigonAt d)
    (step : M.CutStep M' (dartCrosswalk M.count (M.bigonErased d)) (fun o => M.bigonSplice d (M.rot o)) M.pair)
    {w a a' : ℕ} (h : M.SameFace a a') :
    M'.SameFace ((dartCrosswalk M.count (M.bigonErased d)).idxOf (M.bigonRep d w a))
        ((dartCrosswalk M.count (M.bigonErased d)).idxOf (M.bigonRep d w a')) ∧
      M'.SameFace ((dartCrosswalk M.count (M.bigonErased d)).idxOf (M.bigonRep d w a'))
        ((dartCrosswalk M.count (M.bigonErased d)).idxOf (M.bigonRep d w a)) := by
  have memS : ∀ t, WhiteSurvivor M d t → t ∈ dartCrosswalk M.count (M.bigonErased d) := fun t ht =>
    mem_dartCrosswalk.mpr ⟨ht.1,ht.2.2⟩
  have idxLt : ∀ t, WhiteSurvivor M d t → (dartCrosswalk M.count (M.bigonErased d)).idxOf t < M'.count := fun t ht => by
    rw [step.count]; exact List.idxOf_lt_length_of_mem (memS t ht)
  obtain ⟨n,hn⟩ := h
  by_cases ex : ∃ j, WhiteSurvivor M d (M.face^[j] a)
  · obtain ⟨j,hj,gj,min⟩ := bigonRep_good (w := w) ex
    by_cases le : n ≤ j
    · -- the first white survivor of `a'` is that of `a`
      have ex' : ∃ i, WhiteSurvivor M d (M.face^[i] a') :=
        ⟨j - n,by rw [← hn,← Function.iterate_add_apply,Nat.sub_add_cancel le,hj]; exact gj⟩
      obtain ⟨j',hj',gj',min'⟩ := bigonRep_good (w := w) ex'
      have eq : M.bigonRep d w a' = M.bigonRep d w a := by
        rcases Nat.lt_trichotomy j' (j - n) with lt | rfl | gt
        · exfalso
          refine min (j' + n) (by omega) ?_
          rw [Function.iterate_add_apply,hn,hj']; exact gj'
        · rw [← hj',← hn,← Function.iterate_add_apply,Nat.sub_add_cancel le,hj]
        · exfalso
          refine min' (j - n) gt ?_
          rw [← hn,← Function.iterate_add_apply,Nat.sub_add_cancel le,hj]; exact gj
      rw [eq]
      exact ⟨M'.sameFace_refl _,M'.sameFace_refl _⟩
    · -- `a'` is itself a white survivor on the face of the representative of `a`
      have wa : M.black (M.bigonRep d w a) = false := gj.2.1
      have sa : M.bigonRep d w a ∈ dartCrosswalk M.count (M.bigonErased d) := memS _ gj
      have key := bigon_cut_face_iterate col b step sa wa (n - j)
      have ha' : M.face^[n - j] (M.bigonRep d w a) = a' := by
        rw [← hj,← Function.iterate_add_apply,Nat.sub_add_cancel (by omega),hn]
      rw [ha'] at key
      have sa' : WhiteSurvivor M d a' := ⟨(mem_dartCrosswalk.mp key.1).1,key.2.1,(mem_dartCrosswalk.mp key.1).2⟩
      rw [bigonRep_self sa']
      have one : M'.SameFace ((dartCrosswalk M.count (M.bigonErased d)).idxOf (M.bigonRep d w a))
          ((dartCrosswalk M.count (M.bigonErased d)).idxOf a') := ⟨n - j,key.2.2⟩
      exact ⟨one,one.symm col' (idxLt _ gj)⟩
  · have ex' : ¬ ∃ i, WhiteSurvivor M d (M.face^[i] a') := fun ⟨i,hi⟩ =>
      ex ⟨i + n,by rw [Function.iterate_add_apply,hn]; exact hi⟩
    rw [bigonRep_none ex,bigonRep_none ex']
    exact ⟨M'.sameFace_refl _,M'.sameFace_refl _⟩

end BigonFaces

end SymPlGH.Record.Direct
