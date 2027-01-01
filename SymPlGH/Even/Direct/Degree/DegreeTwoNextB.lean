module

public import SymPlGH.Even.Direct.Cut.CutReps
public import SymPlGH.Even.Direct.Degree.DegreeTwoWritten

/-!
# The written state after a degree-two move whose neighbour `x` has degree two

See Section 14. When the neighbour `x` before `z` in the black face has
degree two, the move contracts the stems of `z` and `x`: their corners, COPY nodes and strips disappear, the
host ribbon written by the corner of `z` is renamed to the one it read, and likewise at `x`. The drawing then
writes the live map after the cut (`tag0WriteB_written`): the surviving black darts keep their stems and
fringe leaves, the dart `p` before `dx` in the black face receives the fringe leaves of `dx` and `dz` after its
own, every host ribbon read by a corner is renamed by the two contractions, the merged vertex keeps the COPY
node of `x'`, and the old nodes are renamed.

* `cut_face`, `renameNode_comp`, `macroWord_degreeTwoWriteLeaf`.
* `ReplayTable.tag0WriteB_written`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

/-- A surviving dart whose face successor is not a mate of the cut keeps it. -/
theorem cut_face {M M' : LiveMap} (col : M.Coloured) {d : ℕ} (z : M.DegreeTwoAt d)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair)
    {o : ℕ} (ho : o ∈ dartCrosswalk M.count (M.vertexErased d)) (fa : M.face o ≠ M.pair d)
    (fb : M.face o ≠ M.pair (M.rot d)) :
    M'.face ((dartCrosswalk M.count (M.vertexErased d)).idxOf o) =
      (dartCrosswalk M.count (M.vertexErased d)).idxOf (M.face o) := by
  set S := dartCrosswalk M.count (M.vertexErased d) with hS
  obtain ⟨olt,oe⟩ := mem_dartCrosswalk.mp ho
  have rlt := col.rotLt d z.lt
  have pairOut : M.pair o ∉ M.vertexErased d := by
    intro e
    simp only [LiveMap.vertexErased,List.mem_cons,List.not_mem_nil,or_false] at e oe
    rcases e with e | e | e | e
    · exact oe (Or.inr (Or.inr (Or.inl (by rw [← e,col.pairPair o olt]))))
    · exact oe (Or.inr (Or.inr (Or.inr (by rw [← e,col.pairPair o olt]))))
    · exact oe (Or.inl (by rw [← col.pairPair o olt,e,col.pairPair d z.lt]))
    · exact oe (Or.inr (Or.inl (by rw [← col.pairPair o olt,e,col.pairPair _ rlt])))
  have qS : M.pair o ∈ S := mem_dartCrosswalk.mpr ⟨col.pairLt o olt,pairOut⟩
  have klt : S.idxOf o < M'.count := by rw [step.count]; exact List.idxOf_lt_length_of_mem ho
  have qlt : S.idxOf (M.pair o) < M'.count := by rw [step.count]; exact List.idxOf_lt_length_of_mem qS
  unfold LiveMap.face
  rw [step.pair _ klt,getD_idxOf ho,step.rot _ qlt,getD_idxOf qS]
  show S.idxOf (M.vertexSplice d (M.face o)) = _
  rw [vertexSplice_of_ne M d _ fa fb]
  rfl

/-- Renaming twice is renaming by the composite. -/
theorem renameNode_comp (σ τ : ℕ → ℕ) (v : MacroVertex) :
    renameNode τ (renameNode σ v) = renameNode (τ ∘ σ) v := by
  simp [renameNode,List.map_map,Function.comp_def]

/-- Writing the leaf of the degree-two move keeps the ribbon words. -/
theorem macroWord_degreeTwoWriteLeaf {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (m : Macro) (s : Bool)
    (rz : ℕ) (Lz : List StripLink) (az bz ry : ℕ) (Ly : List StripLink) (ay hy e : ℕ)
    (k₁ : e ∉ linkLegs rz Lz) (k₂ : e ∉ (stemPairs az bz Lz).map Prod.snd)
    (k₃ : e ∉ linkLegs ry Ly) (k₄ : e ∉ (stemPairs ay hy Ly).map Prod.snd) :
    macroWord (T.degreeTwoWriteLeaf m s rz Lz az bz ry Ly ay hy) e = macroWord m e := by
  unfold degreeTwoWriteLeaf
  rw [Macro.macroWord_mergeRegion _ _ _ _ e k₃ k₄,Macro.macroWord_mergeRegion _ _ _ _ e k₁ k₂]

/-- The merge renaming of a list headed by `(a, b)` sends `b` to `a`. -/
theorem mergeRename_head (a b : ℕ) (rest : List (ℕ × ℕ)) : mergeRename ((a,b) :: rest) b = a := by
  simp [mergeRename]

/-- A flat map of a conditional true at exactly one member of a list with no repeats is the value
there. -/
theorem flatMap_ite_single {β : Type} (P : ℕ → Prop) [DecidablePred P] (E : List β) (p : ℕ) :
    ∀ l : List ℕ, p ∈ l → l.Nodup → (∀ o ∈ l, P o → o = p) → P p →
      l.flatMap (fun o => if P o then E else []) = E
  | [], hp, _, _, _ => absurd hp List.not_mem_nil
  | a :: l, hp, nd, uniq, hP => by
      rw [List.flatMap_cons]
      by_cases ap : a = p
      · subst ap
        simp only [hP,↓reduceIte]
        have none : l.flatMap (fun o => if P o then E else []) = [] := by
          refine List.flatMap_eq_nil_iff.mpr fun o ho => ?_
          have : ¬P o := fun h => (List.nodup_cons.mp nd).1 (uniq o (List.mem_cons_of_mem _ ho) h ▸ ho)
          simp [this]
        rw [none,List.append_nil]
      · have : ¬P a := fun h => ap (uniq a List.mem_cons_self h)
        simp only [this,↓reduceIte,List.nil_append]
        exact flatMap_ite_single P E p l ((List.mem_cons.mp hp).resolve_left (Ne.symm ap))
          (List.nodup_cons.mp nd).2 (fun o ho => uniq o (List.mem_cons_of_mem _ ho)) hP

/-- The physical material of the black survivors after the degree-two move, split into the material of `dx'`,
of the other survivors and the fringe leaves moved to `p`. -/
theorem ite_split_perm {α β : Type} (Bk Bo : List ℕ) (dx' p : ℕ) (L : ℕ → List α) (fr : ℕ → List β)
    (N : β → List α) (P : ℕ → Prop) [DecidablePred P] (E : List β) (BkPerm : Bk.Perm (dx' :: Bo)) (pBk : p ∈ Bk)
    (nd : Bk.Nodup) (uniq : ∀ o ∈ Bk, P o → o = p) (hp : P p) :
    (Bk.flatMap fun o => L o ++ (fr o ++ (if P o then E else [])).flatMap N).Perm
      ((L dx' ++ (fr dx').flatMap N) ++ Bo.flatMap (fun i => L i ++ (fr i).flatMap N) ++ E.flatMap N) := by
  have e : (Bk.flatMap fun o => L o ++ (fr o ++ (if P o then E else [])).flatMap N) =
      Bk.flatMap fun o => (L o ++ (fr o).flatMap N) ++ (if P o then E.flatMap N else []) := by
    refine List.flatMap_congr fun o _ => ?_
    rw [List.flatMap_append,List.append_assoc]
    split_ifs <;> rfl
  rw [e]
  refine (List.flatMap_append_perm Bk _ _).symm.trans ?_
  rw [flatMap_ite_single P (E.flatMap N) p Bk pBk nd uniq hp]
  refine List.Perm.append_right _ ?_
  have := BkPerm.flatMap_right (fun i => L i ++ (fr i).flatMap N)
  rwa [List.flatMap_cons] at this

/-- The nodes of the region of the degree-two move, rearranged. -/
theorem degreeTwo_rearrange {α : Type} [DecidableEq α] (Bk Bo : List ℕ) (c : ℕ → α) (dx' : ℕ) (cpy : α)
    (Vo Ldx Fdx BoPhys E old PB : List α) (BkPerm : Bk.Perm (dx' :: Bo))
    (phys : PB.Perm ((Ldx ++ Fdx) ++ BoPhys ++ E)) :
    (Bk.map c ++ (cpy :: Vo) ++ PB ++ old).Perm
      (E ++ ((cpy :: Ldx) ++ ([c dx'] ++ (Fdx ++ (Bo.map c ++ Vo ++ BoPhys ++ old))))) := by
  rw [List.perm_iff_count]; intro v
  have c₁ := (BkPerm.map c).count_eq v
  have c₂ := phys.count_eq v
  simp only [List.map_cons,List.count_append,List.count_cons,List.count_nil,List.cons_append,
    List.nil_append] at c₁ c₂ ⊢
  omega

end SymPlGH.Record.Direct
