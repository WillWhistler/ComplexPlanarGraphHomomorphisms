module

public import SymPlGH.Even.Direct.Degree.DegreeTwoNextBWritten
public import SymPlGH.Even.Direct.Degree.DegreeTwoTag
public import SymPlGH.Even.Direct.FreshBase
public import SymPlGH.Even.Direct.Strands
public import SymPlGH.Even.Direct.RecordHistory
public import SymPlGH.Even.Direct.PlaneNesting

/-!
# The degree-two move on the replay state when a neighbour of `z` has degree two

Lemmas 14.8 and 14.23. The moves of cases B and C contract two
stems; in case C the surviving corner of `x` takes the names of the corner of `x'`, whose leg and host ribbons
carry the same words. In both cases every ribbon of the new drawing is a ribbon of the old drawing with the same
word (`tag0WriteB_sub`, `tag0WriteC_sub`). So the move appends no event to the wiring record (the history replay
reproduces every surviving ribbon) and keeps the strand starts, those of the entrance (Section 14)
(`MacroState.withSubdrawing`, `tag0StateB`, `tag0StateC`); the record clauses carry over
(`MacroState.withSubdrawing_record`): the wiring record is well formed and the replay reproduces the words.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The drawing after the move of case B is a subdrawing** (for Lemma 14.13): every ribbon of the drawing written by
`tag0WriteB` is a ribbon of the old drawing with the same word. -/
theorem tag0WriteB_sub (M : LiveMap) (hostIn root : ℕ → ℕ) (stem : ℕ → List StripLink) (d : ℕ) (m : Macro)
    (wf : m.WellFormed) (e : ℕ) (he : e ∈ (T.tag0WriteB M hostIn root stem d m).2.1.map Prod.fst) :
    e ∈ m.2.1.map Prod.fst ∧ macroWord (T.tag0WriteB M hostIn root stem d m) e = macroWord m e := by
  unfold ReplayTable.tag0WriteB ReplayTable.degreeTwoWriteLeaf at *
  dsimp only at he ⊢
  obtain ⟨he₁,hx₁,hx₂⟩ := (Macro.mem_names_mergeRegion _ _ _ _ e).mp he
  obtain ⟨he₂,hz₁,hz₂⟩ := (Macro.mem_names_mergeRegion _ _ _ _ e).mp he₁
  refine ⟨?_,?_⟩
  · simpa [Macro.extendWords] using he₂
  · rw [Macro.macroWord_mergeRegion _ _ _ _ e hx₁ hx₂,Macro.macroWord_mergeRegion _ _ _ _ e hz₁ hz₂,
      macroWord_extendEmpty m wf e]

/-- A replay state with a new drawing all of whose ribbons are ribbons of the old drawing with the same words:
the same wiring record, strand starts and probes, and the nesting record of the new drawing (`Macro.nestingOf`,
Lemma 14.23). -/
def MacroState.withSubdrawing (s : MacroState) (d : Macro) : MacroState :=
  (d,(s.wiring,(s.strands,(s.probes,d.nestingOf))))

/-- A move to a subdrawing keeps the strand starts (Lemma 14.34). -/
@[simp] theorem MacroState.withSubdrawing_strands (s : MacroState) (d : Macro) :
    (s.withSubdrawing d).strands = s.strands := rfl

/-- A move to a subdrawing keeps the wiring record. -/
@[simp] theorem MacroState.withSubdrawing_wiring (s : MacroState) (d : Macro) :
    (s.withSubdrawing d).wiring = s.wiring := rfl

/-- **The record clauses after a move to a subdrawing** (Lemma 14.23): if every ribbon of the new drawing
is a ribbon of the old drawing with the same word, the wiring record is unchanged and well formed, and the replay
from the entrance reproduces every ribbon word. -/
theorem MacroState.withSubdrawing_record (s : MacroState) (d : Macro) (oldLetters : List ℕ) (L : ℕ → LabelledWord)
    (sub : ∀ e ∈ d.2.1.map Prod.fst, e ∈ s.1.2.1.map Prod.fst ∧ macroWord d e = macroWord s.1 e)
    (wiring : WiringWellFormed s.wiring) (history : s.ReplaysOld oldLetters L) :
    (s.withSubdrawing d).wiring = s.wiring ∧ WiringWellFormed (s.withSubdrawing d).wiring ∧
      (s.withSubdrawing d).ReplaysOld oldLetters L := by
  refine ⟨rfl,wiring,fun e he ho => ?_⟩
  have hw : macroWord d e = macroWord s.1 e := (sub e he).2
  show (L e).map Prod.fst = macroWord d e
  rw [hw]
  exact history e (sub e he).1 (by rw [← hw]; exact ho)

/-- **The move of case B on the replay state** (for Lemma 14.13). -/
def ReplayTable.tag0StateB (M : LiveMap) (hostIn root : ℕ → ℕ) (stem : ℕ → List StripLink) (d : ℕ)
    (s : MacroState) : MacroState :=
  s.withSubdrawing (T.tag0WriteB M hostIn root stem d s.1)

/-- **The drawing after the move of case C is a subdrawing** (for Lemma 14.13): the stems of `x'` and `z` contract,
and the corner of `x` takes the names of the corner of `x'`. Since the leg and host ribbons of `x` and `x'`
carry the same words, every ribbon of the new drawing is a ribbon of the old drawing with the same word. -/
theorem tag0WriteC_sub (M : LiveMap) (hostIn root : ℕ → ℕ) (stem : ℕ → List StripLink) (d : ℕ) (m : Macro)
    (wf : m.WellFormed)
    (hLeg : macroWord m (legName (M.name (M.pair (M.rot (M.degreeTwoBlack d))))) =
      macroWord m (legName (M.name (M.face (M.degreeTwoBlack d)))))
    (hHost : macroWord m (hostName (M.name (M.pair (M.rot (M.degreeTwoBlack d))))) =
      macroWord m (hostName (M.name (M.face (M.degreeTwoBlack d)))))
    (aIn : legName (M.name (M.face (M.degreeTwoBlack d))) ∈
      linkLegs (root (M.face (M.degreeTwoBlack d))) (stem (M.face (M.degreeTwoBlack d))))
    (aMem : legName (M.name (M.face (M.degreeTwoBlack d))) ∈ m.2.1.map Prod.fst)
    (hMem : hostName (M.name (M.face (M.degreeTwoBlack d))) ∈ m.2.1.map Prod.fst)
    (e' : ℕ) (he : e' ∈ (T.tag0WriteC M hostIn root stem d m).2.1.map Prod.fst) :
    e' ∈ m.2.1.map Prod.fst ∧ macroWord (T.tag0WriteC M hostIn root stem d m) e' = macroWord m e' := by
  set dz := M.degreeTwoBlack d with hdz
  set dx := M.pair (M.rot dz) with hdx
  set dx' := M.face dz with hdx'
  set σ := (Equiv.swap (legName (M.name dx)) (legName (M.name dx'))).trans
    (Equiv.swap (hostName (M.name dx)) (hostName (M.name dx'))) with hσ
  set m₁ := T.degreeTwoWriteLeaf (m.extendWords [.empty]) (M.shore dz) (root dx') (stem dx') (hostIn dx')
    (hostName (M.name dx')) (root dz) (stem dz) (hostIn dz) (hostName (M.name dz)) with hm₁
  have eq : T.tag0WriteC M hostIn root stem d m = m₁.rename σ := rfl
  rw [eq] at he ⊢
  simp only [Macro.rename,List.map_map,List.mem_map,Function.comp_def] at he
  obtain ⟨r,hr,rfl⟩ := he
  have hr' : r.1 ∈ m₁.2.1.map Prod.fst := List.mem_map_of_mem hr
  have w₁ : macroWord (m₁.rename σ) (σ r.1) = macroWord m₁ r.1 := macroWord_rename σ.injective m₁ r.1
  rw [hm₁] at hr'
  unfold ReplayTable.degreeTwoWriteLeaf at hr'
  obtain ⟨he₁,hz₁,hz₂⟩ := (Macro.mem_names_mergeRegion _ _ _ _ _).mp hr'
  obtain ⟨he₂,hx₁,hx₂⟩ := (Macro.mem_names_mergeRegion _ _ _ _ _).mp he₁
  have inM : r.1 ∈ m.2.1.map Prod.fst := by simpa [Macro.extendWords] using he₂
  have wm : macroWord m₁ r.1 = macroWord m r.1 := by
    rw [hm₁]; unfold ReplayTable.degreeTwoWriteLeaf
    rw [Macro.macroWord_mergeRegion _ _ _ _ _ hz₁ hz₂,Macro.macroWord_mergeRegion _ _ _ _ _ hx₁ hx₂,
      macroWord_extendEmpty m wf]
  have na : r.1 ≠ legName (M.name dx') := fun h => hx₁ (h ▸ aIn)
  have nh : r.1 ≠ hostName (M.name dx') := fun h => hx₂ (by rw [h]; exact List.mem_cons_self)
  show σ r.1 ∈ _ ∧ macroWord (m₁.rename σ) (σ r.1) = _
  rw [w₁,wm]
  by_cases ea : r.1 = legName (M.name dx)
  · have : σ r.1 = legName (M.name dx') := by
      rw [hσ,Equiv.trans_apply,ea,Equiv.swap_apply_left]
      exact Equiv.swap_apply_of_ne_of_ne (by unfold legName hostName; omega) (by unfold legName hostName; omega)
    rw [this,ea]; exact ⟨aMem,hLeg⟩
  · by_cases eh : r.1 = hostName (M.name dx)
    · have : σ r.1 = hostName (M.name dx') := by
        have n₁ : hostName (M.name dx) ≠ legName (M.name dx) := by unfold legName hostName; omega
        have n₂ : hostName (M.name dx) ≠ legName (M.name dx') := by unfold legName hostName; omega
        rw [hσ,Equiv.trans_apply,eh,Equiv.swap_apply_of_ne_of_ne n₁ n₂,Equiv.swap_apply_left]
      rw [this,eh]; exact ⟨hMem,hHost⟩
    · have : σ r.1 = r.1 := by
        rw [hσ,Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne ea na,Equiv.swap_apply_of_ne_of_ne eh nh]
      rw [this]; exact ⟨inM,rfl⟩

/-- The leg and host ribbons of a black dart are ribbons of a written drawing (ports of its corner). -/
theorem WrittenData.names_of_black {M : LiveMap} {m : Macro} {hostIn : ℕ → ℕ} {legs : ℕ → List ℕ}
    {physical old : List MacroVertex} {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf}
    (W : WrittenData T M m hostIn legs physical old root stem fringe) {i : ℕ} (hi : i ∈ M.blackDarts) :
    legName (M.name i) ∈ m.2.1.map Prod.fst ∧ hostName (M.name i) ∈ m.2.1.map Prod.fst := by
  have mem : M.cornerOf T.L hostIn i ∈ m.2.2 := W.nodes.symm.subset (by
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (List.mem_map_of_mem hi)))))
  have p := W.wf.ports _ mem
  refine ⟨?_,?_⟩
  · simpa [Macro.ribbonNames] using p (legName (M.name i),false) (by simp [LiveMap.cornerOf,cornerNode])
  · simpa [Macro.ribbonNames] using p (hostName (M.name i),false) (by simp [LiveMap.cornerOf,cornerNode])

/-- The leg ribbon of a black dart of a written state carries the strand letter of its shore. -/
theorem WrittenData.legWord {M : LiveMap} {m : Macro} {hostIn : ℕ → ℕ} {legs : ℕ → List ℕ}
    {physical old : List MacroVertex} {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf}
    (W : WrittenData T M m hostIn legs physical old root stem fringe) {i : ℕ} (hi : i ∈ M.blackDarts) :
    macroWord m (legName (M.name i)) = [(T.L.strand (M.shore i),false)] := by
  rw [← W.ends i hi]
  exact (W.chains i hi).1 _ (linkEnd_mem _ _)

/-- **The move of case C on the replay state** (for Lemma 14.13). -/
def ReplayTable.tag0StateC (M : LiveMap) (hostIn root : ℕ → ℕ) (stem : ℕ → List StripLink) (d : ℕ)
    (s : MacroState) : MacroState :=
  s.withSubdrawing (T.tag0WriteC M hostIn root stem d s.1)

/-- **The record clauses after the move of case C on a written state** (Section 14): the leg and host
ribbons of `x` and `x'` carry the same words, since `x` and `x'` lie on one shore. -/
theorem tag0StateC_record (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (physical old : List MacroVertex)
    (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d : ℕ) (z : M.DegreeTwoAt d)
    (s : MacroState) (W : WrittenData T M s.1 hostIn legs physical old root stem fringe)
    (oldLetters : List ℕ) (L : ℕ → LabelledWord)
    (wiring : WiringWellFormed s.wiring) (history : s.ReplaysOld oldLetters L) :
    let s' := T.tag0StateC M hostIn root stem d s
    s'.wiring = s.wiring ∧ WiringWellFormed s'.wiring ∧ s'.ReplaysOld oldLetters L := by
  have D := tagB_darts W.coloured z
  dsimp only at D
  obtain ⟨-,dxB,dx'B,-⟩ := D
  obtain ⟨-,shX',-⟩ := z.shores W.coloured W.shored
  refine s.withSubdrawing_record _ oldLetters L (tag0WriteC_sub T M hostIn root stem d s.1 W.wf ?_ ?_ ?_
    (W.names_of_black T dx'B).1 (W.names_of_black T dx'B).2) wiring history
  · rw [W.legWord T dxB,W.legWord T dx'B,shX']
  · rw [W.hostWord _ dxB,W.hostWord _ dx'B]
  · rw [← W.ends _ dx'B]; exact linkEnd_mem _ _

end SymPlGH.Record.Direct
