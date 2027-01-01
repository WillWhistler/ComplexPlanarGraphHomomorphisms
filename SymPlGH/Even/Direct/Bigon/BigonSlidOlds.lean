module

public import SymPlGH.Even.Direct.Bigon.BigonSlidEnd

/-!
# The old ribbons of the slid leaves

See Section 14. The old ribbons of the leaves slid by the sweep are distinct,
and each is an old ribbon of the interval, the wire `U.y₁` of the strip of `U`, or named at a step of the sweep
(`sweep_slidOlds`): a slide to `U` adds the wire of the strip of `U` and the fresh ribbon of its junction, a slide to
`V` two fresh ribbons of its step and the pass before it two more; the grouping junction after each slide keeps
consecutive slid leaves apart, and the renamings along the sweep move host ribbons only.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

/-- The old ribbons of a renamed leaf are the renamed old ribbons. -/
theorem leafOld_renameAll (ρ : ℕ → ℕ) (f : FringeLeaf) : leafOld (f.renameAll ρ) = (leafOld f).map ρ := by
  simp [leafOld,FringeLeaf.renameAll,List.flatMap_map,List.map_flatMap]

/-- Passing a leaf over a nonempty rest adds the two bundle ribbons to its old ribbons. -/
theorem leafOld_passedLeaf_ne (rest : List FringeLeaf) (f : FringeLeaf) (g B B' b : ℕ) (h : rest ≠ []) :
    leafOld (passedLeaf rest f g B B' b) = leafOld f ++ [B,B'] := by
  simp [leafOld,passedLeaf,ReplayTable.passLinks,h,List.flatMap_append]

/-- Shifting a path does not change the old ribbons of its leaves. -/
theorem shiftPath_olds (a h : ℕ) : ∀ fs : List FringeLeaf, (shiftPath a h fs).flatMap leafOld = fs.flatMap leafOld
  | [] => rfl
  | [f] => by simp [shiftPath,leafOld]
  | f :: g :: rest => by
      rw [shiftPath,List.flatMap_cons,shiftPath_olds g.hostIn h (g :: rest),List.flatMap_cons]
      rfl

/-- Renaming leaves renames their old ribbons. -/
alias renameLeaf_olds := SymPlGH.Record.Direct.leafOld_rename

/-- The old ribbons of the interval are among its ribbons. -/
theorem leafOld_sublist_ribbons : ∀ fs : List FringeLeaf, (fs.flatMap leafOld).Sublist (fs.flatMap leafRibbons)
  | [] => List.Sublist.slnil
  | f :: fs => by
      rw [List.flatMap_cons,List.flatMap_cons]
      refine List.Sublist.append ?_ (leafOld_sublist_ribbons fs)
      exact List.Sublist.cons _ (List.Sublist.cons_cons _ (List.sublist_append_right _ _))

/-- A renaming that fixes the old ribbons of a leaf keeps them. -/
theorem leafOld_renameAll_fix (ρ : ℕ → ℕ) (f : FringeLeaf) (h : ∀ x ∈ leafOld f, ρ x = x) :
    leafOld (f.renameAll ρ) = leafOld f := by
  rw [leafOld_renameAll]
  conv_rhs => rw [← List.map_id (leafOld f)]
  exact List.map_congr_left h

/-- Two lists of distinct elements whose elements differ are distinct together. -/
theorem nodup_append_of_ne {A B : List ℕ} (hA : A.Nodup) (hB : B.Nodup) (h : ∀ a ∈ A, ∀ c ∈ B, a ≠ c) :
    (A ++ B).Nodup := List.nodup_append.mpr ⟨hA,hB,fun a ha c hc => h a ha c hc⟩

/-- A rotation of three concatenated lists is a permutation. -/
theorem perm_append_three (A B F : List ℕ) : (A ++ (B ++ F)).Perm (F ++ (A ++ B)) := by
  rw [← List.append_assoc]; exact List.perm_append_comm

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

set_option maxHeartbeats 400000 in
/-- **The old ribbons of the slid leaves** (Section 14): they are distinct, and each is an old ribbon of the
interval, the wire `U.y₁` of the strip of `U`, or named at a step of the sweep. -/
theorem sweep_slidOlds (s : Bool) (base e₀ : ℕ) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) :
    ∀ (n k : ℕ) (fs : List FringeLeaf) (m : Macro) (U V : SlideSide) (uIn uOut vIn : ℕ) (X : List MacroVertex),
      fs.length ≤ n → T.SweepState m s U V uIn uOut vIn fs base e₀ k X →
      ((sweepSlidU s base n k fs U V ++ sweepSlidV s base n k fs U V vIn).flatMap leafOld).Nodup ∧
      ∀ y ∈ (sweepSlidU s base n k fs U V ++ sweepSlidV s base n k fs U V vIn).flatMap leafOld,
        y ∈ U.y₁ :: fs.flatMap leafOld ∨ ∃ k' j, k ≤ k' ∧ k' < k + 2 * n ∧ j ≠ 1 ∧ y = sweepName base k' j := by
  intro n
  induction n with
  | zero => intro k fs m U V uIn uOut vIn X _ _; simp [sweepSlidU,sweepSlidV]
  | succ n ih =>
      intro k fs m U V uIn uOut vIn X len St
      rcases fs with _ | ⟨f,rest⟩
      · simp [sweepSlidU,sweepSlidV]
      have lenRest : rest.length ≤ n := by simpa using len
      have names := St.namesIn T
      have newK := sweepName_not_mem m base k St.fresh
      have ndAll := St.nd
      -- the old ribbons of the interval: distinct, named, and none of the side ribbons
      have oldsNd : (leafOld f ++ rest.flatMap leafOld).Nodup := by
        have h := (leafOld_sublist_ribbons (f :: rest)).nodup (List.nodup_cons.mp (List.nodup_append.mp ndAll).2.1).2
        simpa using h
      have fNd : (leafOld f).Nodup := (List.nodup_append.mp oldsNd).1
      have oldsIn : ∀ x ∈ leafOld f ++ rest.flatMap leafOld, x ∈ m.2.1.map Prod.fst := fun x hx =>
        names x (List.mem_append_right _ (List.mem_cons_of_mem _ ((leafOld_sublist_ribbons (f :: rest)).subset
          (by simpa using hx))))
      have oldsOut : ∀ x ∈ leafOld f ++ rest.flatMap leafOld, x ∉ sideNames U V uIn := fun x hx hs =>
        List.disjoint_of_nodup_append ndAll hs (List.mem_cons_of_mem _ ((leafOld_sublist_ribbons (f :: rest)).subset
          (by simpa using hx)))
      have sideIn : ∀ x ∈ sideNames U V uIn, x ∈ m.2.1.map Prod.fst := fun x hx => names x (List.mem_append_left _ hx)
      have later : ∀ x ∈ m.2.1.map Prod.fst, ∀ k' j, k ≤ k' → x ≠ sweepName base k' j := fun x hx k' j hk e => by
        rcases St.fresh x hx with h | ⟨k'',j',hk'',h⟩
        · have := sweepName_ge base k' j; omega
        · have := (sweepName_injective base (h.symm.trans e)).1; omega
      have notSide : ∀ x ∈ leafOld f ++ rest.flatMap leafOld, x ≠ U.bin ∧ x ≠ V.bout := fun x hx =>
        ⟨fun e => oldsOut x hx (by rw [e]; simp [sideNames]),fun e => oldsOut x hx (by rw [e]; simp [sideNames])⟩
      have binIn : U.bin ∈ m.2.1.map Prod.fst := sideIn _ (by simp [sideNames])
      have boutIn : V.bout ∈ m.2.1.map Prod.fst := sideIn _ (by simp [sideNames])
      have y₁In : U.y₁ ∈ m.2.1.map Prod.fst := sideIn _ (by simp [sideNames])
      have y₁Out : U.y₁ ∉ leafOld f ++ rest.flatMap leafOld := fun h => oldsOut _ h (by simp [sideNames])
      -- a fresh ribbon of a step is fixed by the renamings of the later steps
      have freshFix : ∀ (n' k₁ : ℕ) (fs' : List FringeLeaf) (U' V' : SlideSide) (k₀ j : ℕ), k ≤ k₀ → k₀ < k₁ →
          U'.bin = U.bin → V'.bout = V.bout →
          sweepTrackName s base n' k₁ fs' U' V' (sweepName base k₀ j) = sweepName base k₀ j :=
        fun n' k₁ fs' U' V' k₀ j h₀ h₁ hU hV =>
          sweepTrackName_fix _ base _ _ _ _ _ _ (fun k' hk' e => by have := (sweepName_injective base e).1; omega)
            (fun e => later _ binIn k₀ j h₀ (by rw [← hU]; exact e.symm))
            (fun e => later _ boutIn k₀ j h₀ (by rw [← hV]; exact e.symm))
      have oldFix : ∀ (n' k₁ : ℕ) (fs' : List FringeLeaf) (U' V' : SlideSide) (x : ℕ),
          x ∈ leafOld f ++ rest.flatMap leafOld → k ≤ k₁ → U'.bin = U.bin → V'.bout = V.bout →
          sweepTrackName s base n' k₁ fs' U' V' x = x := fun n' k₁ fs' U' V' x hx h₁ hU hV =>
        sweepTrackName_fix _ base _ _ _ _ _ x (fun k' hk' => later x (oldsIn x hx) k' 1 (by omega))
          (by rw [hU]; exact (notSide x hx).1) (by rw [hV]; exact (notSide x hx).2)
      by_cases hf : f.shore = s
      · -- a slide to `U`: its leaf gains the wire `U.y₁` and the fresh ribbon of its junction
        simp only [sweepSlidU,sweepSlidV,hf,↓reduceIte,List.cons_append,List.flatMap_cons]
        have St' := T.sweepState_afterJ_next m s U V uIn uOut vIn f rest base e₀ k X St hf
        obtain ⟨ndR,mem_r⟩ := ih (k+1) rest _ _ V uIn f.hostOut vIn _ lenRest St'
        have memR' : ∀ y ∈ (sweepSlidU s base n (k+1) rest { U with y₁ := sweepName base k 0 } V ++
            sweepSlidV s base n (k+1) rest { U with y₁ := sweepName base k 0 } V vIn).flatMap leafOld,
            y = sweepName base k 0 ∨ y ∈ rest.flatMap leafOld ∨
              ∃ k' j, k + 1 ≤ k' ∧ k' < k + 1 + 2 * n ∧ j ≠ 1 ∧ y = sweepName base k' j := by
          intro y hy
          rcases mem_r y hy with h | h
          · rcases List.mem_cons.mp h with h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)
        have y₁b : U.y₁ ≠ U.bin ∧ U.y₁ ≠ V.bout := by
          have h := nodup_of_count_le (List.nodup_append.mp ndAll).1 (l' := [U.y₁,U.bin,V.bout]) fun z => by
            simp only [sideNames,List.count_cons,List.count_nil]; omega
          simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at h
          exact h.1
        have fix : ∀ x ∈ leafOld (slideLeafBefore f U.y₁ (sweepName base k 3) (sweepName base k 2)
            (sweepName base k 1) U.bin), sweepTrackName s base n (k+1) rest { U with y₁ := sweepName base k 0 } V x =
                x := by
          intro x hx
          rw [leafOld_slideLeafBefore] at hx
          rcases List.mem_append.mp hx with hx | hx
          · exact oldFix _ _ _ _ _ x (List.mem_append_left _ hx) (by omega) rfl rfl
          · simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
            rcases hx with rfl | rfl
            · exact sweepTrackName_fix _ base _ _ _ _ _ _ (fun k' hk' => later _ y₁In k' 1 (by omega)) y₁b.1 y₁b.2
            · exact freshFix _ _ _ _ _ k 3 le_rfl (by omega) rfl rfl
        rw [leafOld_renameAll_fix _ _ fix,leafOld_slideLeafBefore]
        have firstNd : (leafOld f ++ [U.y₁,sweepName base k 3]).Nodup := by
          refine nodup_append_of_ne fNd ?_ fun a ha c hc e => ?_
          · simp only [List.nodup_cons,List.mem_singleton,List.not_mem_nil,List.nodup_nil,and_true,not_false_eq_true]
            exact fun e => newK 3 (by rw [← e]; exact y₁In)
          · rw [← e] at hc
            simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
            rcases hc with h | h
            · exact y₁Out (by rw [← h]; exact List.mem_append_left _ ha)
            · exact newK 3 (by rw [← h]; exact oldsIn _ (List.mem_append_left _ ha))
        have firstIn : ∀ a ∈ leafOld f ++ [U.y₁,sweepName base k 3],
            a ∈ leafOld f ∨ a = U.y₁ ∨ a = sweepName base k 3 := by
          intro a ha
          simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at ha
          tauto
        refine ⟨nodup_append_of_ne firstNd ndR fun a ha c hc e => ?_,fun y hy => ?_⟩
        · rw [← e] at hc
          rcases memR' a hc with h | h | ⟨k',j,hk,-,-,h⟩ <;> rcases firstIn a ha with h' | h' | h'
          · exact newK 0 (by rw [← h]; exact oldsIn a (List.mem_append_left _ h'))
          · exact newK 0 (by rw [← h,h']; exact y₁In)
          · have := (sweepName_injective base (h.symm.trans h')).2; omega
          · exact List.disjoint_of_nodup_append oldsNd h' h
          · exact y₁Out (by rw [← h']; exact List.mem_append_right _ h)
          · exact newK 3 (by rw [← h']; exact oldsIn a (List.mem_append_right _ h))
          · exact later a (oldsIn a (List.mem_append_left _ h')) k' j (by omega) h
          · exact later a (by rw [h']; exact y₁In) k' j (by omega) h
          · have := (sweepName_injective base (h'.symm.trans h)).1; omega
        · rcases List.mem_append.mp hy with hy | hy
          · rcases firstIn y hy with h | h | h
            · exact Or.inl (List.mem_cons_of_mem _ (List.mem_append_left _ h))
            · exact Or.inl (by rw [h]; exact List.mem_cons_self)
            · exact Or.inr ⟨k,3,le_rfl,by omega,by omega,h⟩
          · rcases memR' y hy with h | h | ⟨k',j,hk,hk',hj1,h⟩
            · exact Or.inr ⟨k,0,le_rfl,by omega,by omega,h⟩
            · exact Or.inl (List.mem_cons_of_mem _ (List.mem_append_right _ h))
            · exact Or.inr ⟨k',j,by omega,by omega,hj1,h⟩
      · -- a pass and a slide to `V`: the slid leaf gains the strip of the pass and two fresh ribbons of the slide
        have hf' : f.shore = !s := by cases hs : f.shore <;> cases s <;> simp_all
        simp only [sweepSlidU,sweepSlidV,hf,↓reduceIte]
        have inHead : ∀ x ∈ leafOld f, x ∈ U.y₁ :: (f :: rest).flatMap leafOld := fun x hx =>
          List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨f,List.mem_cons_self,hx⟩)
        by_cases ne : rest = []
        · subst ne
          have hv : vIn = f.hostOut := St.path.2
          subst hv
          simp only [passedLeaf_nil,shiftPath,List.map_nil]
          have e₁ : sweepSlidU s base n (k+2) [] U { V with y₂ := sweepName base (k+1) 0 } = [] := by
            cases n <;> rfl
          have e₂ : sweepSlidV s base n (k+2) [] U { V with y₂ := sweepName base (k+1) 0 } f.hostIn = [] := by
            cases n <;> rfl
          have fix : ∀ x ∈ leafOld (slideLeaf f (sweepName base (k+1) 0) (sweepName base k 0) (sweepName base (k+1) 2)
              V.bout (sweepName base (k+1) 1)), sweepTrackName s base n (k+2) [] U
                { V with y₂ := sweepName base (k+1) 0 } x = x := fun x _ => by cases n <;> rfl
          rw [e₁,e₂,List.nil_append,List.nil_append,List.flatMap_singleton,leafOld_renameAll_fix _ _ fix,
            leafOld_slideLeaf]
          refine ⟨nodup_append_of_ne fNd ?_ fun a ha c hc e => ?_,fun y hy => ?_⟩
          · simp only [List.nodup_cons,List.mem_singleton,List.not_mem_nil,List.nodup_nil,and_true,not_false_eq_true]
            intro h; have := (sweepName_injective base h).1; omega
          · rw [← e] at hc
            simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
            rcases hc with h | h
            · exact later _ (oldsIn _ (List.mem_append_left _ ha)) (k+1) 0 (by omega) h
            · exact newK 0 (by rw [← h]; exact oldsIn _ (List.mem_append_left _ ha))
          · rcases List.mem_append.mp hy with hy | hy
            · exact Or.inl (inHead y hy)
            · simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
              rcases hy with rfl | rfl
              · exact Or.inr ⟨k+1,0,by omega,by omega,by omega,rfl⟩
              · exact Or.inr ⟨k,0,le_rfl,by omega,by omega,rfl⟩
        · have St₁ := T.sweepState_pass_next m s U V uIn uOut vIn f rest base e₀ k X St hf' ne mates
          have yoNew := T.sweepState_pass_yoNew m s U V uIn uOut vIn f rest base e₀ k X St
          have p0 : T.passOpt m (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn
              f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀ =
              T.passStep m (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn
              f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀ := by
            simp only [passOpt,ne,↓reduceIte]
          rw [p0] at yoNew
          have St₂ := T.sweepState_beforeJ_next _ s U V uIn f.hostIn vIn _ _ base e₀ k _ St₁ hf' yoNew
          obtain ⟨ndR,mem_r⟩ := ih (k+2) _ _ U _ uIn f.hostIn _ _
            (by rw [shiftPath_length,List.length_map]; exact lenRest) St₂
          -- the old ribbons of the rest after the pass are named at this step
          have restOlds : ∀ y ∈ (shiftPath f.hostIn f.hostOut
              (rest.map (renameLeaf (sweepPassName base k rest)))).flatMap
              leafOld, ∃ j, 6 ≤ j ∧ y = sweepName base k j := by
            intro y hy
            rw [shiftPath_olds,renameLeaf_olds] at hy
            obtain ⟨x,-,rfl⟩ := List.mem_map.mp hy
            exact ⟨6 + (rest.flatMap leafOld).idxOf x,by omega,rfl⟩
          have memR' : ∀ y ∈ (sweepSlidU s base n (k+2) (shiftPath f.hostIn f.hostOut
              (rest.map (renameLeaf (sweepPassName base k rest)))) U { V with y₂ := sweepName base (k+1) 0 } ++
              sweepSlidV s base n (k+2) (shiftPath f.hostIn f.hostOut
                  (rest.map (renameLeaf (sweepPassName base k rest))))
                U { V with y₂ := sweepName base (k+1) 0 }
                (passedLeaf rest f (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) vIn).hostIn).flatMap
              leafOld,
              y = U.y₁ ∨ (∃ j, 6 ≤ j ∧ y = sweepName base k j) ∨ ∃ k' j, k + 2 ≤ k' ∧ k' < k + 2 + 2 * n ∧ j ≠ 1 ∧ y =
                  sweepName base k' j := by
            intro y hy
            rcases mem_r y hy with h | h
            · rcases List.mem_cons.mp h with h | h
              · exact Or.inl h
              · exact Or.inr (Or.inl (restOlds y h))
            · exact Or.inr (Or.inr h)
          have fix : ∀ x ∈ leafOld (slideLeaf (passedLeaf rest f (sweepName base k 3) (sweepName base k 4)
              (sweepName base k 5) vIn) (sweepName base (k+1) 0) (sweepName base k 0) (sweepName base (k+1) 2) V.bout
              (sweepName base (k+1) 1)), sweepTrackName s base n (k+2)
                (shiftPath f.hostIn f.hostOut (rest.map (renameLeaf (sweepPassName base k rest)))) U
                { V with y₂ := sweepName base (k+1) 0 } x = x := by
            intro x hx
            rw [leafOld_slideLeaf,leafOld_passedLeaf_ne _ _ _ _ _ _ ne] at hx
            rcases List.mem_append.mp hx with hx | hx
            · rcases List.mem_append.mp hx with hx | hx
              · exact oldFix _ _ _ _ _ x (List.mem_append_left _ hx) (by omega) rfl rfl
              · simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
                rcases hx with rfl | rfl
                · exact freshFix _ _ _ _ _ k 4 le_rfl (by omega) rfl rfl
                · exact freshFix _ _ _ _ _ k 5 le_rfl (by omega) rfl rfl
            · simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
              rcases hx with rfl | rfl
              · exact freshFix _ _ _ _ _ (k+1) 0 (by omega) (by omega) rfl rfl
              · exact freshFix _ _ _ _ _ k 0 le_rfl (by omega) rfl rfl
          rw [List.flatMap_append,List.flatMap_append,List.flatMap_singleton,leafOld_renameAll_fix _ _ fix,
            leafOld_slideLeaf,leafOld_passedLeaf_ne _ _ _ _ _ _ ne]
          rw [List.flatMap_append] at ndR
          -- the old ribbons of the slid leaf
          have firstIn : ∀ a ∈ (leafOld f ++ [sweepName base k 4,sweepName base k 5]) ++
              [sweepName base (k+1) 0,sweepName base k 0],
              a ∈ leafOld f ∨ a = sweepName base k 4 ∨ a = sweepName base k 5 ∨ a = sweepName base (k+1) 0 ∨
                a = sweepName base k 0 := by
            intro a ha
            simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at ha
            tauto
          have firstNd : ((leafOld f ++ [sweepName base k 4,sweepName base k 5]) ++
              [sweepName base (k+1) 0,sweepName base k 0]).Nodup := by
            refine nodup_append_of_ne (nodup_append_of_ne fNd ?_ fun a ha c hc e => ?_) ?_ fun a ha c hc e => ?_
            · simp only [List.nodup_cons,List.mem_singleton,List.not_mem_nil,List.nodup_nil,and_true,
                not_false_eq_true]
              intro h; have := (sweepName_injective base h).2; omega
            · rw [← e] at hc
              simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
              rcases hc with h | h
              · exact newK 4 (by rw [← h]; exact oldsIn _ (List.mem_append_left _ ha))
              · exact newK 5 (by rw [← h]; exact oldsIn _ (List.mem_append_left _ ha))
            · simp only [List.nodup_cons,List.mem_singleton,List.not_mem_nil,List.nodup_nil,and_true,
                not_false_eq_true]
              intro h; have := (sweepName_injective base h).1; omega
            · rw [← e] at hc
              simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
              rcases List.mem_append.mp ha with ha | ha
              · rcases hc with h | h
                · exact later _ (oldsIn _ (List.mem_append_left _ ha)) (k+1) 0 (by omega) h
                · exact newK 0 (by rw [← h]; exact oldsIn _ (List.mem_append_left _ ha))
              · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
                rcases hc with h | h <;> rcases ha with h' | h' <;> rw [h'] at h <;>
                  have := sweepName_injective base h <;> omega
          have memR'' : ∀ y ∈ (sweepSlidU s base n (k+2) (shiftPath f.hostIn f.hostOut
              (rest.map (renameLeaf (sweepPassName base k rest)))) U { V with y₂ := sweepName base (k+1) 0 }).flatMap
              leafOld ++ (sweepSlidV s base n (k+2) (shiftPath f.hostIn f.hostOut
                (rest.map (renameLeaf (sweepPassName base k rest)))) U { V with y₂ := sweepName base (k+1) 0 }
                (passedLeaf rest f (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) vIn).hostIn).flatMap
              leafOld,
              y = U.y₁ ∨ (∃ j, 6 ≤ j ∧ y = sweepName base k j) ∨ ∃ k' j, k + 2 ≤ k' ∧ k' < k + 2 + 2 * n ∧ j ≠ 1 ∧ y =
                  sweepName base k' j :=
            fun y hy => memR' y (by rw [List.flatMap_append]; exact hy)
          refine ⟨(perm_append_three _ _ _).nodup_iff.mpr (nodup_append_of_ne firstNd ndR fun a ha c hc e => ?_),
            fun y hy => ?_⟩
          · rw [← e] at hc
            rcases memR'' a hc with h | ⟨j,hj,h⟩ | ⟨k',j,hk,-,-,h⟩ <;> rcases firstIn a ha with h' | h' | h' | h' | h'
            · exact oldsOut a (List.mem_append_left _ h') (by rw [h]; simp [sideNames])
            · exact newK 4 (by rw [← h',h]; exact y₁In)
            · exact newK 5 (by rw [← h',h]; exact y₁In)
            · exact later _ y₁In (k+1) 0 (by omega) (by rw [← h,h'])
            · exact newK 0 (by rw [← h',h]; exact y₁In)
            · exact later a (oldsIn a (List.mem_append_left _ h')) k j le_rfl h
            · have := (sweepName_injective base (h'.symm.trans h)).2; omega
            · have := (sweepName_injective base (h'.symm.trans h)).2; omega
            · have := (sweepName_injective base (h'.symm.trans h)).1; omega
            · have := (sweepName_injective base (h'.symm.trans h)).2; omega
            · exact later a (oldsIn a (List.mem_append_left _ h')) k' j (by omega) h
            · have := (sweepName_injective base (h'.symm.trans h)).1; omega
            · have := (sweepName_injective base (h'.symm.trans h)).1; omega
            · have := (sweepName_injective base (h'.symm.trans h)).1; omega
            · have := (sweepName_injective base (h'.symm.trans h)).1; omega
          · rcases List.mem_append.mp ((perm_append_three _ _ _).subset hy) with hy | hy
            · rcases firstIn y hy with h | h | h | h | h
              · exact Or.inl (inHead y h)
              · exact Or.inr ⟨k,4,le_rfl,by omega,by omega,h⟩
              · exact Or.inr ⟨k,5,le_rfl,by omega,by omega,h⟩
              · exact Or.inr ⟨k+1,0,by omega,by omega,by omega,h⟩
              · exact Or.inr ⟨k,0,le_rfl,by omega,by omega,h⟩
            · rcases memR'' y hy with h | ⟨j,hj6,h⟩ | ⟨k',j,hk,hk',hj1,h⟩
              · exact Or.inl (by rw [h]; exact List.mem_cons_self)
              · exact Or.inr ⟨k,j,le_rfl,by omega,by omega,h⟩
              · exact Or.inr ⟨k',j,by omega,by omega,hj1,h⟩

end ReplayTable

end SymPlGH.Record.Direct
