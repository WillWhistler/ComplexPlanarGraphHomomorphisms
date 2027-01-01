module

public import SymPlGH.Even.Direct.Leaf.LeafNextPaths
public import SymPlGH.Even.Direct.Bigon.BigonSlidOlds

/-!
# The old ribbons of the leaves slid to the hub

See Section 14. The old ribbons of the leaves slid to the bare corner of
the hub by the sweep of the black leaf petal are distinct, and each is an old ribbon of the interval, the wire `U.y₁`
of the strip of the hub, or a ribbon named at a step of the sweep other than the fresh host ribbon `1` there
(`sweep2_slidOlds`): a slide adds the wire it cuts and the fresh ribbon of its junction, which the later renamings fix;
a leaf of the other shore is grafted and its passage renames the old ribbons of the rest of the interval to ribbons of
its step.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The old ribbons of the leaves slid to the hub** (Section 14): they are distinct, and each is an old ribbon
of the interval, the wire `U.y₁` of the strip of the hub, or named at a step of the sweep other than `1` there. -/
theorem sweep2_slidOlds (s : Bool) (base e₀ : ℕ) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) :
    ∀ (n k : ℕ) (fs : List FringeLeaf) (m : Macro) (U : SlideSide) (V : GraftSide) (uIn uOut vIn : ℕ)
      (X : List MacroVertex), fs.length ≤ n → T.SweepState2 m s U V uIn uOut vIn fs base e₀ k X →
      ((sweepSlidU2 s base n k fs U V).flatMap leafOld).Nodup ∧
      ∀ y ∈ (sweepSlidU2 s base n k fs U V).flatMap leafOld,
        y ∈ U.y₁ :: fs.flatMap leafOld ∨ ∃ k' j, k ≤ k' ∧ k' < k + 2 * n ∧ j ≠ 1 ∧ y = sweepName base k' j := by
  intro n
  induction n with
  | zero => intro k fs m U V uIn uOut vIn X _ _; simp [sweepSlidU2]
  | succ n ih =>
      intro k fs m U V uIn uOut vIn X len St
      rcases fs with _ | ⟨f,rest⟩
      · simp [sweepSlidU2]
      have lenRest : rest.length ≤ n := by simpa using len
      have C := St.core
      have names := C.namesIn T
      have newK := sweepName_not_mem m base k C.fresh
      have ndAll := C.nd
      -- the old ribbons of the interval: distinct, named, and none of the side ribbons
      have oldsNd : (leafOld f ++ rest.flatMap leafOld).Nodup := by
        have h := (leafOld_sublist_ribbons (f :: rest)).nodup (List.nodup_cons.mp (List.nodup_append.mp ndAll).2.1).2
        simpa using h
      have fNd : (leafOld f).Nodup := (List.nodup_append.mp oldsNd).1
      have oldsIn : ∀ x ∈ leafOld f ++ rest.flatMap leafOld, x ∈ m.2.1.map Prod.fst := fun x hx =>
        names x (List.mem_append_right _ (List.mem_cons_of_mem _ ((leafOld_sublist_ribbons (f :: rest)).subset
          (by simpa using hx))))
      have oldsOut : ∀ x ∈ leafOld f ++ rest.flatMap leafOld, x ∉ coreNames U (graftNames V) uIn := fun x hx hs =>
        List.disjoint_of_nodup_append ndAll hs (List.mem_cons_of_mem _ ((leafOld_sublist_ribbons (f :: rest)).subset
          (by simpa using hx)))
      have sideIn : ∀ x ∈ coreNames U (graftNames V) uIn, x ∈ m.2.1.map Prod.fst := fun x hx =>
        names x (List.mem_append_left _ hx)
      have later : ∀ x ∈ m.2.1.map Prod.fst, ∀ k' j, k ≤ k' → x ≠ sweepName base k' j := fun x hx k' j hk e => by
        rcases C.fresh x hx with h | ⟨k'',j',hk'',h⟩
        · have := sweepName_ge base k' j; omega
        · have := (sweepName_injective base (h.symm.trans e)).1; omega
      have notBin : ∀ x ∈ leafOld f ++ rest.flatMap leafOld, x ≠ U.bin := fun x hx e =>
        oldsOut x hx (by rw [e]; simp [coreNames])
      have binIn : U.bin ∈ m.2.1.map Prod.fst := sideIn _ (by simp [coreNames])
      have y₁In : U.y₁ ∈ m.2.1.map Prod.fst := sideIn _ (by simp [coreNames])
      have y₁Out : U.y₁ ∉ leafOld f ++ rest.flatMap leafOld := fun h => oldsOut _ h (by simp [coreNames])
      -- a fresh ribbon of a step and an old ribbon of the interval are fixed by the renamings of the later steps
      have freshFix : ∀ (n' k₁ : ℕ) (fs' : List FringeLeaf) (U' : SlideSide) (V' : GraftSide) (k₀ j : ℕ), k ≤ k₀ →
          k₀ < k₁ → U'.bin = U.bin →
          sweepTrackName2 s base n' k₁ fs' U' V' (sweepName base k₀ j) = sweepName base k₀ j :=
        fun n' k₁ fs' U' V' k₀ j h₀ h₁ hU =>
          sweepTrackName2_fix _ base _ _ _ _ _ _ (fun k' hk' e => by have := (sweepName_injective base e).1; omega)
            (fun e => later _ binIn k₀ j h₀ (by rw [← hU]; exact e.symm))
      have oldFix : ∀ (n' k₁ : ℕ) (fs' : List FringeLeaf) (U' : SlideSide) (V' : GraftSide) (x : ℕ),
          x ∈ leafOld f ++ rest.flatMap leafOld → k ≤ k₁ → U'.bin = U.bin →
          sweepTrackName2 s base n' k₁ fs' U' V' x = x := fun n' k₁ fs' U' V' x hx h₁ hU =>
        sweepTrackName2_fix _ base _ _ _ _ _ x (fun k' hk' => later x (oldsIn x hx) k' 1 (by omega))
          (by rw [hU]; exact notBin x hx)
      by_cases hf : f.shore = s
      · -- a slide to the hub: its leaf gains the wire `U.y₁` and the fresh ribbon of its junction
        simp only [sweepSlidU2,hf,↓reduceIte,List.flatMap_cons]
        have St' := T.sweepState2_afterJ_next m s U V uIn uOut vIn f rest base e₀ k X St hf
        obtain ⟨ndR,mem_r⟩ := ih (k+1) rest _ _ V uIn f.hostOut vIn _ lenRest St'
        have memR' : ∀ y ∈ (sweepSlidU2 s base n (k+1) rest { U with y₁ := sweepName base k 0 } V).flatMap leafOld,
            y = sweepName base k 0 ∨ y ∈ rest.flatMap leafOld ∨
              ∃ k' j, k + 1 ≤ k' ∧ k' < k + 1 + 2 * n ∧ j ≠ 1 ∧ y = sweepName base k' j := by
          intro y hy
          rcases mem_r y hy with h | h
          · rcases List.mem_cons.mp h with h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)
        have y₁b : U.y₁ ≠ U.bin := by
          have h := nodup_of_count_le (List.nodup_append.mp ndAll).1 (l' := [U.y₁,U.bin]) fun z => by
            simp only [coreNames,List.count_cons,List.count_append,List.count_nil]; omega
          simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at h
          exact h.1
        have fix : ∀ x ∈ leafOld (slideLeafBefore f U.y₁ (sweepName base k 3) (sweepName base k 2)
            (sweepName base k 1) U.bin),
            sweepTrackName2 s base n (k+1) rest { U with y₁ := sweepName base k 0 } V x = x := by
          intro x hx
          rw [leafOld_slideLeafBefore] at hx
          rcases List.mem_append.mp hx with hx | hx
          · exact oldFix _ _ _ _ _ x (List.mem_append_left _ hx) (by omega) rfl
          · simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
            rcases hx with rfl | rfl
            · exact sweepTrackName2_fix _ base _ _ _ _ _ _ (fun k' hk' => later _ y₁In k' 1 (by omega)) y₁b
            · exact freshFix _ _ _ _ _ k 3 le_rfl (by omega) rfl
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
          rcases ha with ha | ha | ha
          · exact Or.inl ha
          · exact Or.inr (Or.inl ha)
          · exact Or.inr (Or.inr ha)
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
      · -- a graft at the leaf: the rest of the interval is renamed by its passage
        have hf' : f.shore = !s := Bool.eq_not_iff.mpr hf
        simp only [sweepSlidU2,hf,↓reduceIte]
        by_cases ne : rest = []
        · subst ne
          cases n <;> simp [sweepSlidU2,shiftPath]
        · have St₁ := T.sweepState2_pass_next m s U V uIn uOut vIn f rest base e₀ k X St hf' ne mates
          have St₂ := T.sweepState2_graft_next _ s U V uIn f.hostIn vIn _ _ base e₀ (k+1) _ St₁ hf'
          obtain ⟨ndR,mem_r⟩ := ih (k+2) _ _ U _ uIn f.hostIn _ _
            (by rw [shiftPath_length,List.length_map]; exact lenRest) St₂
          have restOlds : ∀ y ∈ (shiftPath f.hostIn f.hostOut
              (rest.map (renameLeaf (sweepPassName base k rest)))).flatMap leafOld,
              ∃ j, 6 ≤ j ∧ y = sweepName base k j := by
            intro y hy
            rw [shiftPath_olds,renameLeaf_olds] at hy
            obtain ⟨x,-,rfl⟩ := List.mem_map.mp hy
            exact ⟨6 + (rest.flatMap leafOld).idxOf x,by omega,rfl⟩
          refine ⟨ndR,fun y hy => ?_⟩
          rcases mem_r y hy with h | ⟨k',j,hk,hk',hj1,h⟩
          · rcases List.mem_cons.mp h with h | h
            · exact Or.inl (by rw [h]; exact List.mem_cons_self)
            · obtain ⟨j,hj,e⟩ := restOlds y h
              exact Or.inr ⟨k,j,le_rfl,by omega,by omega,e⟩
          · exact Or.inr ⟨k',j,by omega,by omega,hj1,h⟩

end ReplayTable

end SymPlGH.Record.Direct
