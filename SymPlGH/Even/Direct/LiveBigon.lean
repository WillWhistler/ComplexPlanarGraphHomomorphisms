module

public import SymPlGH.Even.Direct.LiveVertex

/-!
# The live map after a bigon cut

See Lemma 14.9, Theorem 14.10 and Lemma 14.22 (for the bigon moves:
the moves BB and WB delete the two edges, and every deletion skips the erased darts in the surviving
cyclic stars). The schedule cuts a bigon in the face dual: the face successor table plays the rotation, the
degree-two update erases the bigon face `{d, face d}` with the two mates, and the rotation is read back
as the face successor of the dual. So the live map at `clock+1` keeps the darts outside `d`, `face d`,
`pair d`, `pair (face d)` under their original names, with the same pairing, and a rotation target that
was one of the two deleted mates continues to the face successor of the other (`LiveMap.bigonSplice`):
at each endpoint the two deleted darts leave the star and their neighbours become consecutive.

* `LiveMap.bigonErased`, `LiveMap.bigonSplice`, `liveMapAt_succ_bigon`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.TwoSorted SymPlGH.Record SymPlGH.Algorithm.Pfaffian

/-- The four darts of a bigon cut at the dart `d` of the bigon face: `d`, its face successor and their
mates. -/
def LiveMap.bigonErased (M : LiveMap) (d : ℕ) : List ℕ := [d,M.face d,M.pair d,M.pair (M.face d)]

/-- The splice at a bigon cut: a rotation target that was the mate of `d` continues to the face successor
of the mate of `face d`, and conversely. -/
def LiveMap.bigonSplice (M : LiveMap) (d t : ℕ) : ℕ :=
  if t = M.pair d then M.face (M.pair (M.face d))
  else if t = M.pair (M.face d) then M.face (M.pair d) else t

variable {q d : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R}

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram

/-- The darts erased by a numeric degree-two cut, written out. -/
theorem numericDegreeTwoErased_eq (map : NumericCheckerboardMap) (d : ℕ) :
    numericDegreeTwoErased map d = [d,map.1[d]?.getD 0,map.2[d]?.getD 0,map.2[map.1[d]?.getD 0]?.getD 0] := rfl

/-- The numeric target of a degree-two cut, written out. -/
theorem numericDegreeTwoTarget_eq (rot : List ℕ) (l r t : ℕ) :
    numericDegreeTwoTarget rot l r t = if t = l then rot[r]?.getD 0 else if t = r then rot[l]?.getD 0 else t := rfl

/-- The numeric update of a degree-two cut, written out. -/
theorem numericDegreeTwoUpdate_eq (map : NumericCheckerboardMap) (d root : ℕ) :
    numericDegreeTwoUpdate map d root =
      let origins := dartCrosswalk map.1.length (numericDegreeTwoErased map d)
      let splice := numericDegreeTwoTarget map.1 (map.2[d]?.getD 0) (map.2[map.1[d]?.getD 0]?.getD 0)
      (origins,((origins.map (fun x => origins.idxOf (splice (map.1[x]?.getD 0))),
        origins.map (fun x => origins.idxOf (map.2[x]?.getD 0))),origins.idxOf (splice root))) := rfl

/-- **The live map after a bigon cut** (Lemma 14.9 and Theorems 14.10 and 42.1): the live map at `clock+1` keeps
the darts outside the four darts of the bigon cut, under their original names, with the same pairing and
the rotation spliced at the two endpoints. -/
theorem liveMapAt_succ_bigon (shoreBit : Input D → ℕ → Bool) (x : Input D) (clock : ℕ)
    (active : clock < (trace D x).length) (cut : CutAt D x clock active) (bigon : cut.kind = 1) :
    (liveMapAt shoreBit x clock).CutStep (liveMapAt shoreBit x (clock+1))
      (dartCrosswalk (liveMapAt shoreBit x clock).count ((liveMapAt shoreBit x clock).bigonErased cut.dart.val))
      (fun o => (liveMapAt shoreBit x clock).bigonSplice cut.dart.val ((liveMapAt shoreBit x clock).rot o))
      (liveMapAt shoreBit x clock).pair := by
  have col := liveMapAt_coloured shoreBit x clock active cut
  have dlt : cut.dart.val < (liveMapAt shoreBit x clock).count := by
    rw [(liveMapAt_current shoreBit x clock active cut).1]; exact cut.dart.isLt
  obtain ⟨old,new⟩ := fieldedEvenCheckerboardTraceProgram_prefixes D.residuePalette x.val.val x.val.property.1 clock active
  have adv : fieldedEvenCheckerboardSchedulePrefix D.residuePalette x.val.val (List.replicate (clock+1) ()) =
      numericCheckerboardScheduleAdvance
        (fieldedEvenCheckerboardSchedulePrefix D.residuePalette x.val.val (List.replicate clock ()))
        (cut.kind,cut.dart.val) := by
    have a := cut.advance
    rw [old,new] at a
    exact a
  revert col dlt
  unfold liveMapAt
  rw [adv]
  intro col dlt
  set s := fieldedEvenCheckerboardSchedulePrefix D.residuePalette x.val.val (List.replicate clock ()) with hs
  set M := LiveMap.ofSchedule s (originalFaceBit x) (shoreBit x) with hM
  set dd := cut.dart.val with hdd
  -- the face table of the current map reads the face successor
  set F := numericMapFaceTable s.1.2.1 with hF
  have Flen : F.length = M.count := by simp [hF,hM,LiveMap.ofSchedule]
  have Fat : ∀ y < M.count, F[y]?.getD 0 = M.face y := by
    intro y hy
    have hy' : y < s.1.2.1.1.length := hy
    simp only [hF,numericMapFaceTable,List.getElem?_mapIdx,List.getElem?_eq_getElem hy',Option.map_some,
      Option.getD_some,numericMapFaceStep,hM,LiveMap.face,LiveMap.ofSchedule,List.getD_eq_getElem?_getD]
  have local_ : numericCheckerboardLocalCut s.1.2.1 s.1.2.2 (cut.kind,dd) =
      let out := numericDegreeTwoUpdate (F,s.1.2.1.2) dd s.1.2.2
      (out.1,((numericMapFaceTable out.2.1,out.2.1.2),out.2.2)) := by
    simp [numericCheckerboardLocalCut,bigon,hF]
  have pairAt : ∀ y, s.1.2.1.2[y]?.getD 0 = M.pair y := fun y => by
    simp [hM,LiveMap.ofSchedule,List.getD_eq_getElem?_getD]
  have erasedEq : numericDegreeTwoErased (F,s.1.2.1.2) dd = M.bigonErased dd := by
    rw [numericDegreeTwoErased_eq]
    simp only [LiveMap.bigonErased]
    rw [Fat dd dlt,pairAt,pairAt]
  set S := dartCrosswalk M.count (M.bigonErased dd) with hS
  have Sorig : dartCrosswalk F.length (numericDegreeTwoErased (F,s.1.2.1.2) dd) = S := by
    rw [erasedEq,Flen]
  have countEq : M.count = s.1.2.1.1.length := rfl
  -- the survivors are closed under the pairing
  have fdlt : M.face dd < M.count := col.rotLt _ (col.pairLt dd dlt)
  have memS : ∀ y, y ∈ S ↔ y < M.count ∧ y ∉ M.bigonErased dd := fun y => mem_dartCrosswalk
  have pairS : ∀ y ∈ S, M.pair y ∈ S := by
    intro y hy
    obtain ⟨ylt,yout⟩ := (memS y).mp hy
    refine (memS _).mpr ⟨col.pairLt y ylt,fun hin => yout ?_⟩
    simp only [LiveMap.bigonErased,List.mem_cons,List.not_mem_nil,or_false] at hin ⊢
    rcases hin with e | e | e | e
    · right; right; left; rw [← e,col.pairPair y ylt]
    · right; right; right; rw [← e,col.pairPair y ylt]
    · left; rw [← col.pairPair y ylt,e,col.pairPair dd dlt]
    · right; left; rw [← col.pairPair y ylt,e,col.pairPair _ fdlt]
  have Snd : S.Nodup := dartCrosswalk_nodup _ _
  unfold numericCheckerboardScheduleAdvance
  simp only [local_]
  simp only [numericDegreeTwoUpdate_eq,Sorig]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simp [LiveMap.ofSchedule,hS,numericMapFaceTable]
  all_goals
    intro k hk
    simp only [LiveMap.ofSchedule,List.length_map,numericMapFaceTable,List.length_mapIdx] at hk
  · simp only [LiveMap.ofSchedule,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hk,
      Option.map_some,Option.getD_some]
    rfl
  · simp only [LiveMap.ofSchedule,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hk,
      Option.map_some,Option.getD_some]
    rfl
  · simp only [LiveMap.ofSchedule,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hk,
      Option.map_some,Option.getD_some]
    rfl
  · -- the rotation, read as the face successor of the dual map
    have kS : S[k] ∈ S := List.getElem_mem hk
    have pk := pairS _ kS
    have jlt : S.idxOf (M.pair S[k]) < S.length := List.idxOf_lt_length_of_mem pk
    have back : S[S.idxOf (M.pair S[k])]'jlt = M.pair S[k] := List.getElem_idxOf jlt
    have Spk : (M.pair S[k]) < M.count := ((memS _).mp pk).1
    have Sk : S[k] < M.count := ((memS _).mp kS).1
    have fp : M.face (M.pair S[k]) = M.rot S[k] := by
      simp only [LiveMap.face,col.pairPair _ Sk]
    have hk' : k < (S.map fun x => S.idxOf (M.pair x)).length := by simpa using hk
    simp only [LiveMap.ofSchedule,List.getD_eq_getElem?_getD,numericMapFaceTable,List.getElem?_mapIdx,
      List.length_map]
    rw [List.getElem?_map,List.getElem?_eq_getElem hk]
    simp only [Option.map_some,Option.getD_some,numericMapFaceStep,pairAt,List.getElem?_map,
      List.getElem?_eq_getElem hk]
    rw [List.getElem?_eq_getElem jlt]
    simp only [Option.map_some,Option.getD_some,back,numericDegreeTwoTarget_eq,pairAt,Fat dd dlt]
    rw [Fat _ Spk,fp,Fat _ (col.pairLt _ fdlt),Fat _ (col.pairLt _ dlt)]
    simp only [LiveMap.bigonSplice]
  · simp only [LiveMap.ofSchedule,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hk,
      Option.map_some,Option.getD_some,pairAt]

end SymPlGH.Record.Direct
