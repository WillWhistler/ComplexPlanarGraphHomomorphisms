module

public import SymPlGH.Even.Direct.ReplacePlanar
public import SymPlGH.Even.Direct.StemLabels
public import SymPlGH.Even.Direct.CrossStep

/-!
# A writer step that refills a region keeps a drawing plane

Lemmas 14.8 and 14.23 (every writer replaces a region of the drawing by a
plane gadget with the same boundary). A drawing whose nodes are a region `R` and the rest `X`, rewritten to nodes `R'`
and the same `X`, stays plane when every labelling of the ports of `R` and `X` extends to a labelling of `R'` such that
both regions reduce by label steps to one boundary row (`Macro.isPlanar_of_regionSteps`). The labels of `R'` are those
ports of `R` whose mates lie outside the region, and fresh pairs (`regionLabels_ok`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode

/-- Port labels whose two ends of every ribbon are present. -/
def LabelsMated (lab : List (List (ℕ × Bool))) : Prop := ∀ r b, (r, b) ∈ lab.flatten → (r, !b) ∈ lab.flatten

/-- **A writer step that refills a region keeps a drawing plane** (Section 14). -/
theorem Macro.isPlanar_of_regionSteps (m m' : Macro) (wf : m.WellFormed) (R R' X : List MacroVertex)
    (hn : m.2.2.Perm (R ++ X)) (hn' : m'.2.2.Perm (R' ++ X))
    (key : ∀ labR labX : List (List (ℕ × Bool)),
      labR.map (List.map Prod.fst) = R.map (fun v => v.2.map Prod.fst) →
      labX.map (List.map Prod.fst) = X.map (fun v => v.2.map Prod.fst) →
      (labR ++ labX).flatten.Nodup → LabelsMated (labR ++ labX) →
      ∃ (labR' : List (List (ℕ × Bool))) (B : List (ℕ × Bool)),
        labR'.map (List.map Prod.fst) = R'.map (fun v => v.2.map Prod.fst) ∧
        (labR' ++ labX).flatten.Nodup ∧ LabelsMated (labR' ++ labX) ∧
        LabelSteps flipEnd' labR [B] ∧ LabelSteps flipEnd' labR' [B])
    (planar : m.toMap.IsPlanar) : m'.toMap.IsPlanar := by
  set m₀ : Macro := (m.1, (m.2.1, R ++ X)) with hm₀
  obtain ⟨lab, -, pl₀, planar₀⟩ := Macro.isPlanar_of_perm (m.portLabels_canon wf)
    (show m₀.2.2.Perm m.2.2 from hn.symm) planar
  have names := pl₀.names
  simp only [hm₀, List.map_append] at names
  obtain ⟨labR, labX, rfl, hR, hX⟩ := List.map_eq_append_iff.mp names
  obtain ⟨labR', B, nR', nd', mate', sR, sR'⟩ := key labR labX hR hX pl₀.nodup pl₀.mate
  set m₀' : Macro := (m'.1, (m'.2.1, R' ++ X)) with hm₀'
  have pl₀' : m₀'.PortLabels (labR' ++ labX) := ⟨by simp [hm₀', List.map_append, nR', hX], nd', mate'⟩
  have planar₀' : m₀'.toMap.IsPlanar :=
    (Macro.isPlanar_iff_of_regions m₀ m₀' labR labR' labX B pl₀ pl₀' sR sR').mp planar₀
  obtain ⟨-, -, -, done⟩ := Macro.isPlanar_of_perm pl₀' (show m'.2.2.Perm m₀'.2.2 from hn') planar₀'
  exact done

/-- **A writer step that refills a region by two pieces keeps a drawing plane** (Theorem 14.10 and
Lemma 14.23): when every
labelling of `R` and `X` extends to `R'` so that `R` reduces to one row `L ++ R₂` and `R'` to its two blocks `L`
and `R₂`, the split of that row (`RowsPlanar.split`) carries planarity from `m` to `m'`. -/
theorem Macro.isPlanar_of_regionSplit (m m' : Macro) (wf : m.WellFormed) (R R' X : List MacroVertex)
    (hn : m.2.2.Perm (R ++ X)) (hn' : m'.2.2.Perm (R' ++ X))
    (key : ∀ labR labX : List (List (ℕ × Bool)),
      labR.map (List.map Prod.fst) = R.map (fun v => v.2.map Prod.fst) →
      labX.map (List.map Prod.fst) = X.map (fun v => v.2.map Prod.fst) →
      (labR ++ labX).flatten.Nodup → LabelsMated (labR ++ labX) →
      ∃ (labR' : List (List (ℕ × Bool))) (L R₂ : List (ℕ × Bool)),
        labR'.map (List.map Prod.fst) = R'.map (fun v => v.2.map Prod.fst) ∧
        (labR' ++ labX).flatten.Nodup ∧ LabelsMated (labR' ++ labX) ∧ L ≠ [] ∧ R₂ ≠ [] ∧
        LabelSteps flipEnd' labR [L ++ R₂] ∧ LabelSteps flipEnd' labR' [L, R₂])
    (planar : m.toMap.IsPlanar) : m'.toMap.IsPlanar := by
  set m₀ : Macro := (m.1, (m.2.1, R ++ X)) with hm₀
  obtain ⟨lab, -, pl₀, planar₀⟩ := Macro.isPlanar_of_perm (m.portLabels_canon wf)
    (show m₀.2.2.Perm m.2.2 from hn.symm) planar
  have names := pl₀.names
  simp only [hm₀, List.map_append] at names
  obtain ⟨labR, labX, rfl, hR, hX⟩ := List.map_eq_append_iff.mp names
  obtain ⟨labR', L, R₂, nR', nd', mate', hL, hR₂, sR, sR'⟩ := key labR labX hR hX pl₀.nodup pl₀.mate
  set m₀' : Macro := (m'.1, (m'.2.1, R' ++ X)) with hm₀'
  have pl₀' : m₀'.PortLabels (labR' ++ labX) := ⟨by simp [hm₀', List.map_append, nR', hX], nd', mate'⟩
  have rows₀ := (m₀.isPlanar_iff_rowsPlanar pl₀).mp planar₀
  have h₁ : RowsPlanar flipEnd' ((L ++ R₂) :: labX) := rows₀.steps (sR.append_rows labX)
  have h₂ : RowsPlanar flipEnd' ([L, R₂] ++ labX) := RowsPlanar.split h₁ hL hR₂
  have h₃ := rowsPlanar_of_labelSteps (sR'.append_rows labX) pl₀'.nodup pl₀'.mate h₂
  obtain ⟨-, -, -, done⟩ := Macro.isPlanar_of_perm pl₀' (show m'.2.2.Perm m₀'.2.2 from hn')
    ((m₀'.isPlanar_iff_rowsPlanar pl₀').mpr h₃)
  exact done

/-- **The labels of a refilled region** (Lemma 14.23): the labels of `R'` are the boundary labels `Bnd` of `R` and a
mate-closed list `Int'` of labels on fresh names; then the labels of `R'` and of the rest are distinct and closed
under mates, when those of `R` (the boundary labels and a mate-closed `Int`) and of the rest are. -/
theorem regionLabels_ok (labR labR' labX : List (List (ℕ × Bool))) (Bnd Int Int' : List (ℕ × Bool))
    (hR : labR.flatten.Perm (Bnd ++ Int)) (hR' : labR'.flatten.Perm (Bnd ++ Int'))
    (nd : (labR ++ labX).flatten.Nodup) (mate : LabelsMated (labR ++ labX))
    (cInt : ∀ x ∈ Int, flipEnd' x ∈ Int) (cInt' : ∀ x ∈ Int', flipEnd' x ∈ Int') (ndInt' : Int'.Nodup)
    (fresh : ∀ x ∈ Int', ∀ y ∈ (labR ++ labX).flatten, x.1 ≠ y.1) :
    (labR' ++ labX).flatten.Nodup ∧ LabelsMated (labR' ++ labX) := by
  have eq : (labR ++ labX).flatten.Perm ((Bnd ++ Int) ++ labX.flatten) := by
    rw [List.flatten_append]; exact hR.append_right _
  have eq' : (labR' ++ labX).flatten.Perm ((Bnd ++ Int') ++ labX.flatten) := by
    rw [List.flatten_append]; exact hR'.append_right _
  have nd₀ : ((Bnd ++ Int) ++ labX.flatten).Nodup := eq.nodup_iff.mp nd
  have ndBX : (Bnd ++ labX.flatten).Nodup := by
    refine nd₀.sublist ?_
    exact (List.sublist_append_left Bnd Int).append_right _
  have inOld : ∀ y, y ∈ Bnd ++ labX.flatten → y ∈ (labR ++ labX).flatten := fun y hy =>
    eq.symm.subset (by
      rcases List.mem_append.mp hy with h | h
      · exact List.mem_append_left _ (List.mem_append_left _ h)
      · exact List.mem_append_right _ h)
  -- a mate of a boundary or outer label is not internal
  have notInt : ∀ y, y ∈ Bnd ++ labX.flatten → flipEnd' y ∉ Int := by
    intro y hy hi
    have hy' : y ∈ Int := by simpa [flipEnd'] using cInt _ hi
    have dis := (List.nodup_append.mp nd₀)
    rcases List.mem_append.mp hy with h | h
    · exact (List.nodup_append.mp dis.1).2.2 y h y hy' rfl
    · exact dis.2.2 y (List.mem_append_right _ hy') y h rfl
  refine ⟨eq'.nodup_iff.mpr ?_, fun r b hrb => ?_⟩
  · rw [List.append_assoc]
    refine List.nodup_append.mpr ⟨?_, ?_, ?_⟩
    · exact (List.nodup_append.mp ndBX).1
    · refine List.nodup_append.mpr ⟨ndInt', (List.nodup_append.mp ndBX).2.1, fun x hx y hy e => ?_⟩
      exact fresh x hx y (inOld y (List.mem_append_right _ hy)) (by rw [e])
    · intro x hx y hy e
      rcases List.mem_append.mp hy with h | h
      · exact fresh y h x (inOld x (List.mem_append_left _ hx)) (by rw [e])
      · exact (List.nodup_append.mp ndBX).2.2 x hx y h e
  · have hm := eq'.subset hrb
    refine eq'.symm.subset ?_
    rcases List.mem_append.mp hm with h | h
    · rcases List.mem_append.mp h with h | h
      · -- a boundary label: its mate is not internal
        have m₀ := eq.subset (mate r b (inOld _ (List.mem_append_left _ h)))
        rcases List.mem_append.mp m₀ with h' | h'
        · rcases List.mem_append.mp h' with h' | h'
          · exact List.mem_append_left _ (List.mem_append_left _ h')
          · exact absurd h' (notInt _ (List.mem_append_left _ h))
        · exact List.mem_append_right _ h'
      · exact List.mem_append_left _ (List.mem_append_right _ (cInt' _ h))
    · have m₀ := eq.subset (mate r b (inOld _ (List.mem_append_right _ h)))
      rcases List.mem_append.mp m₀ with h' | h'
      · rcases List.mem_append.mp h' with h' | h'
        · exact List.mem_append_left _ (List.mem_append_left _ h')
        · exact absurd h' (notInt _ (List.mem_append_right _ h))
      · exact List.mem_append_right _ h'

/-- **Reordering a node by a rotation keeps a drawing plane** (Lemma 14.8: a COPY node read from another of its
legs). -/
theorem Macro.isPlanar_rotateNode (m : Macro) (wf : m.WellFormed) (v v' : MacroVertex) (X : List MacroVertex)
    (hn : m.2.2.Perm (v :: X)) (rot : v.2.IsRotated v'.2) (planar : m.toMap.IsPlanar) :
    (m.replaceRegion [v] [v'] [] []).toMap.IsPlanar := by
  refine Macro.isPlanar_of_regionSteps m _ wf [v] [v'] X hn
    ((Macro.replaceRegion_nodes m [v] [v'] [] [] X hn).trans List.perm_append_comm) ?_ planar
  intro labR labX hR hX nd mate
  obtain ⟨row, rfl⟩ : ∃ row, labR = [row] := by
    match labR, hR with
    | [row], _ => exact ⟨row, rfl⟩
    | [], h => simp at h
    | _ :: _ :: _, h => simp at h
  obtain ⟨k, hk⟩ := rot
  have hrow : row.map Prod.fst = v.2.map Prod.fst := by simpa using hR
  have pr : ([row.rotate k] ++ labX).flatten.Perm ([row] ++ labX).flatten := by
    simpa using (List.rotate_perm row k).append_right labX.flatten
  refine ⟨[row.rotate k], row, ?_, pr.nodup_iff.mpr nd, fun r b h => pr.symm.subset (mate r b (pr.subset h)),
    .refl _, .rotate _ row _ _ (List.IsRotated.symm ⟨k, rfl⟩) (.refl _)⟩
  simp [List.map_rotate, hrow, ← hk]

/-- **Renaming the ribbons injectively keeps the drawing plane.** -/
theorem Macro.rename_isPlanar (m : Macro) (wf : m.WellFormed) (σ : ℕ → ℕ) (inj : Function.Injective σ)
    (planar : m.toMap.IsPlanar) : (m.rename σ).toMap.IsPlanar := by
  have pl := m.portLabels_canon wf
  set f : ℕ × Bool → ℕ × Bool := fun x => (σ x.1,x.2) with hf
  have finj : Function.Injective f := fun x y e => by
    simp only [hf,Prod.mk.injEq] at e
    exact Prod.ext (inj e.1) e.2
  have pl' : (m.rename σ).PortLabels ((labelRows [] m.2.2).map (List.map f)) := by
    refine ⟨?_,by rw [← List.map_flatten]; exact pl.nodup.map finj,fun r b hrb => ?_⟩
    · have := pl.names
      calc ((labelRows [] m.2.2).map (List.map f)).map (List.map Prod.fst)
          = ((labelRows [] m.2.2).map (List.map Prod.fst)).map (List.map σ) := by
            simp [List.map_map,hf,Function.comp_def]
        _ = (m.2.2.map fun v => v.2.map Prod.fst).map (List.map σ) := by rw [this]
        _ = (m.rename σ).2.2.map fun v => v.2.map Prod.fst := by
            simp [Macro.rename,List.map_map,renameNode,Function.comp_def]
    · rw [← List.map_flatten] at hrb ⊢
      obtain ⟨⟨n,c⟩,hm,e⟩ := List.mem_map.mp hrb
      simp only [hf,Prod.mk.injEq] at e
      obtain ⟨rfl,rfl⟩ := e
      exact List.mem_map.mpr ⟨(n,!c),pl.mate n c hm,rfl⟩
  have rows := (m.isPlanar_iff_rowsPlanar pl).mp planar
  refine ((m.rename σ).isPlanar_iff_rowsPlanar pl').mpr ?_
  exact rows.map f (fun x _ y _ e => finj e) (fun x _ => rfl)

end SymPlGH.Record.Direct
