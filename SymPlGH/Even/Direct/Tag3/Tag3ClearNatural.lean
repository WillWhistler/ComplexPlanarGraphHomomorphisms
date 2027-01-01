module

public import SymPlGH.Even.Direct.White.WhitePetalInteriorNatural
public import SymPlGH.Even.Direct.White.WhiteBigonChordFlags
public import SymPlGH.Even.Direct.ChordAtDisks

/-!
# The value of the interior of a white bigon read as one chord is natural

Theorem 14.10 and Lemma 14.23. In a plane written drawing in
which a white bigon is read as one chord (`ChordAt`) with its interior attached to the inner sides `u` and `w`, the
interior is one disk on `u, w` or two disks, one on each (`chordAt_disks`), and closed by its boundary row it is plane
(`rowsPlanar_of_diskOn_two`, `rowsPlanar_of_disks`). When every node of the interior is natural for the passage of
`A_L`, the value of the interior is a natural map from the word of `w` to the word of `u`, pointwise in the colours of
the other ribbons (`chordAt_natural`, from `ReplayTable.regionValue_natural`): the input of the move on the chord
(`tag3WriteChord_value_written`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap

/-- The boundary rows of two disks, on `u` and on `w`, and the row of their closing node reduce to one empty row. -/
theorem closeSteps_disks (u w : ℕ) :
    LabelSteps flipEnd' [[(w,true)],[(u,false)],[(w,false),(u,true)]] [[]] := by
  refine LabelSteps.perm _ [[(u,false)],[(w,false),(u,true)],[(w,true)]] _
    (List.perm_append_comm (l₁ := [[(w,true)]]) (l₂ := [[(u,false)],[(w,false),(u,true)]])) ?_
  refine LabelSteps.rotate_second (row' := [(u,true),(w,false)]) ⟨1,rfl⟩ ?_
  refine LabelSteps.contract (u,false) [] [(w,false)] [[(w,true)]] [[]] ?_
  exact LabelSteps.contract (w,false) [] [] [] [[]] (LabelSteps.refl _)

/-- **Two disks, one on `u` and one on `w`, closed by their boundary row, are plane.** -/
theorem rowsPlanar_of_disks {O Ou Ow : List MacroVertex} {IO : List ℕ} {u w : ℕ} (nd : (u :: w :: IO).Nodup)
    (ports : (O.flatMap Prod.snd).Perm (IO.map (·,false) ++ IO.map (·,true) ++ [(u,false),(w,true)]))
    (split : O.Perm (Ou ++ Ow)) (du : DiskOn Ou [u]) (dw : DiskOn Ow [w]) :
    RowsPlanar flipEnd' (O.map Prod.snd ++ [[(w,false),(u,true)]]) := by
  have nd' : ([(w,false),(u,true)].map Prod.fst ++ IO).Nodup := by
    have : ([(w,false),(u,true)].map Prod.fst ++ IO) = w :: u :: IO := rfl
    rw [this]
    exact (List.Perm.swap u w IO).nodup_iff.mpr nd
  have ends := regionEnds_two ports
  have ndAll : (O.flatMap Prod.snd ++ [(w,false),(u,true)]).Nodup := ends.nodup_iff.mpr (ribbonEnds_nodup nd')
  have ndO : (O.flatMap Prod.snd).Nodup := List.Nodup.of_append_left ndAll
  have psplit : (O.flatMap Prod.snd).Perm (Ou.flatMap Prod.snd ++ Ow.flatMap Prod.snd) := by
    rw [← List.flatMap_append]
    exact split.flatMap_right _
  have ndUW : (Ou.flatMap Prod.snd ++ Ow.flatMap Prod.snd).Nodup := psplit.nodup_iff.mp ndO
  have ndU : (Ou.map Prod.snd).flatten.Nodup := by
    rw [flatten_map_snd]; exact List.Nodup.of_append_left ndUW
  have ndW : (Ow.map Prod.snd).flatten.Nodup := by
    rw [flatten_map_snd]; exact List.Nodup.of_append_right ndUW
  obtain ⟨BU, hBU, memU, stepsU⟩ := du (Ou.map Prod.snd) (by simp [List.map_map, Function.comp_def]) ndU
  obtain ⟨BW, hBW, memW, stepsW⟩ := dw (Ow.map Prod.snd) (by simp [List.map_map, Function.comp_def]) ndW
  have uIO : u ∉ IO := fun h => by simp [h] at nd
  have wIO : w ∉ IO := fun h => by simp [h] at nd
  have uw : u ≠ w := fun e => by simp [e] at nd
  have port : ∀ x ∈ O.flatMap Prod.snd, x ∈ IO.map (·,false) ++ IO.map (·,true) ++ [(u,false),(w,true)] :=
    fun x hx => ports.subset hx
  have inU : ∀ x ∈ BU, x ∈ O.flatMap Prod.snd := fun x hx =>
    psplit.symm.subset (List.mem_append_left _ (by rw [← flatten_map_snd]; exact memU x hx))
  have inW : ∀ x ∈ BW, x ∈ O.flatMap Prod.snd := fun x hx =>
    psplit.symm.subset (List.mem_append_right _ (by rw [← flatten_map_snd]; exact memW x hx))
  obtain ⟨x₁,rfl⟩ : ∃ x₁, BU = [x₁] := by
    rcases BU with _ | ⟨x₁,_ | ⟨x₂,rest⟩⟩ <;> simp at hBU
    exact ⟨x₁,rfl⟩
  obtain ⟨x₂,rfl⟩ : ∃ x₂, BW = [x₂] := by
    rcases BW with _ | ⟨x₂,_ | ⟨x₃,rest⟩⟩ <;> simp at hBW
    exact ⟨x₂,rfl⟩
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hBU hBW
  have e₁ : x₁ = (u,false) := by
    have := port x₁ (inU x₁ (by simp))
    simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with (⟨a,ha,rfl⟩ | ⟨a,ha,rfl⟩) | rfl | rfl
    · exact absurd (hBU ▸ ha) uIO
    · exact absurd (hBU ▸ ha) uIO
    · rfl
    · exact absurd hBU.symm uw
  have e₂ : x₂ = (w,true) := by
    have := port x₂ (inW x₂ (by simp))
    simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with (⟨a,ha,rfl⟩ | ⟨a,ha,rfl⟩) | rfl | rfl
    · exact absurd (hBW ▸ ha) wIO
    · exact absurd (hBW ▸ ha) wIO
    · exact absurd hBW uw
    · rfl
  subst e₁
  subst e₂
  set cl : List (ℕ × Bool) := [(w,false),(u,true)] with hcl
  have hp₁ : (O.map Prod.snd ++ [cl]).Perm (Ou.map Prod.snd ++ (Ow.map Prod.snd ++ [cl])) := by
    rw [← List.append_assoc, ← List.map_append]
    exact (split.map Prod.snd).append_right _
  have hp₂ : ([[(u,false)]] ++ (Ow.map Prod.snd ++ [cl])).Perm (Ow.map Prod.snd ++ [[(u,false)], cl]) := by
    rw [← List.append_assoc, show Ow.map Prod.snd ++ [[(u,false)], cl] = Ow.map Prod.snd ++ [[(u,false)]] ++ [cl] by
      simp]
    exact List.perm_append_comm.append_right [cl]
  have all : LabelSteps flipEnd' (O.map Prod.snd ++ [cl]) [[]] :=
    LabelSteps.perm _ _ _ hp₁ <| (stepsU.append_rows _).trans <| LabelSteps.perm _ _ _ hp₂ <|
      (stepsW.append_rows _).trans (closeSteps_disks u w)
  have flat : (O.map Prod.snd ++ [cl]).flatten = O.flatMap Prod.snd ++ cl := by
    simp [List.flatMap]
  refine rowsPlanar_of_labelSteps all (by rw [flat]; exact ndAll) (fun r b h => ?_) rowsPlanar_empty
  rw [flat] at h ⊢
  exact ends.symm.subset (ribbonEnds_mate (ends.subset h))

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

section Chord

variable {M : LiveMap} {m : Macro} {hostIn : ℕ → ℕ} {legs : ℕ → List ℕ} {physical old : List MacroVertex}
  {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf}
  (W : WrittenData T M m hostIn legs physical old root stem fringe) {d : ℕ} (b : M.WhiteBigonAt d)

include W b in
/-- **The value of the interior of a chord is natural** (Section 14): in a plane written drawing in
which every old ribbon has ends with opposite flags and every old node reads old letters, when every node of the
interior is natural for the passage of `A_L`, the value of the interior is a natural map from the word of `w` to the
word of `u`, pointwise in the colours of the other ribbons. -/
theorem chordAt_natural [CharZero K] {e₁ u w e₃ : ℕ} {IO : List ℕ} {Oold : List MacroVertex}
    (C : ChordAt M old stem fringe d e₁ u w e₃ IO Oold)
    (attached : ∀ v ∈ Oold, ∃ q ∈ v.2, NamesLinked Oold u q.1 ∨ NamesLinked Oold w q.1)
    (planar : m.toMap.IsPlanar) (opp : OldOpposite T.oldLetters m)
    (oldP : ∀ v ∈ old, ∀ p ∈ v.2, ∀ a ∈ macroWord m p.1, a.1 ∈ T.oldLetters)
    (nodes : ∀ v ∈ Oold, IsNaturalState T.alphabet.dim T.q (T.pass false) (v.2.flatMap (portWord (macroWord m)))
      (nodeState T.alphabet m.1 (macroWord m) v)) :
    ∀ c : ℕ → List ℕ, IsNaturalMap T.old.dim T.q (T.pass false) (macroWord m w) (macroWord m u)
      (fun n' w' => regionValue T.alphabet m.1 (macroWord m) IO Oold
        (Function.update (Function.update c u n') w w')) := by
  intro c
  have nd := chordAt_names_nodup T W b C
  obtain ⟨fu,fw,fIO⟩ := chordOold_flags T W b C opp oldP
  have ports : (Oold.flatMap Prod.snd).Perm (IO.map (·,false) ++ IO.map (·,true) ++ [(u,false),(w,true)]) :=
    regionPorts_of_names (Bd := [(u,false),(w,true)]) C.ports fIO (fun p hp => by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl | rfl
      · exact fu
      · exact fw) nd
  have sub : Oold.Subperm m.2.2 :=
    C.interior.trans ((List.sublist_append_right _ old).subperm.trans W.nodes.symm.subperm)
  have plane : RowsPlanar flipEnd' (Oold.map Prod.snd ++ [[(w,false),(u,true)]]) := by
    rcases chordAt_disks T W b C attached planar with disk | ⟨Ou,Ow,split,du,dw⟩
    · exact rowsPlanar_of_diskOn_two nd ports disk
    · exact rowsPlanar_of_disks nd ports split du dw
  exact T.regionValue_natural m W.wf false Oold sub IO u w _ _ rfl rfl nd ports plane nodes
    (fun v hv => oldP v (C.interior.subset hv)) c

end Chord

end SymPlGH.Record.Direct
