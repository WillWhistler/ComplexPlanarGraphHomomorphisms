module

public import SymPlGH.Even.Direct.Core.CoreSoundB

/-!
# The programs of tag 0 in the cases B and C write the moves of the state

See Section 14. The writers of tag 0 in the cases B and C read the live map at the
dart of the move, at the black dart `dz` of the degree-two vertex, at the dart `dx` of the corner before it and, in
the case C, at the dart `dx'` of the corner after it, and the stems and incoming host ribbons of these black darts
(`tag0WriteB_congr`, `tag0WriteC_congr`). On a written state, at a row whose map is the live map, the readers agree
with the data of the state there, so the moves computed by the programs are the moves of the state
(`tag0BCore_eq`, `tag0CCore_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct.CoreProg

open SymPlGH SymPlGH.NativeOwner
open SymPlGH.Record SymPlGH.Record.Direct

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The writer of the case B reads the data at the darts of the move only.** -/
theorem tag0WriteB_congr (M M' : LiveMap) (hI hI' r r' : ℕ → ℕ) (st st' : ℕ → List StripLink) (d : ℕ) (m : Macro)
    (hrot : M'.rot = M.rot) (hpair : M'.pair = M.pair) (hname : M'.name = M.name) (hb : M'.black d = M.black d)
    (hs : M'.shore (M.pair (M.rot (M.degreeTwoBlack d))) = M.shore (M.pair (M.rot (M.degreeTwoBlack d))))
    (h1 : hI' (M.degreeTwoBlack d) = hI (M.degreeTwoBlack d) ∧ r' (M.degreeTwoBlack d) = r (M.degreeTwoBlack d) ∧
      st' (M.degreeTwoBlack d) = st (M.degreeTwoBlack d))
    (h2 : hI' (M.pair (M.rot (M.degreeTwoBlack d))) = hI (M.pair (M.rot (M.degreeTwoBlack d))) ∧
      r' (M.pair (M.rot (M.degreeTwoBlack d))) = r (M.pair (M.rot (M.degreeTwoBlack d))) ∧
      st' (M.pair (M.rot (M.degreeTwoBlack d))) = st (M.pair (M.rot (M.degreeTwoBlack d)))) :
    T.tag0WriteB M' hI' r' st' d m = T.tag0WriteB M hI r st d m := by
  have hdz : M'.degreeTwoBlack d = M.degreeTwoBlack d := by
    simp only [LiveMap.degreeTwoBlack, hb, hrot]
  unfold ReplayTable.tag0WriteB
  dsimp only
  rw [hdz, hrot, hpair, hname, hs, h1.1, h1.2.1, h1.2.2, h2.1, h2.2.1, h2.2.2]

/-- **The writer of the case C reads the data at the darts of the move only.** -/
theorem tag0WriteC_congr (M M' : LiveMap) (hI hI' r r' : ℕ → ℕ) (st st' : ℕ → List StripLink) (d : ℕ) (m : Macro)
    (hrot : M'.rot = M.rot) (hpair : M'.pair = M.pair) (hname : M'.name = M.name) (hb : M'.black d = M.black d)
    (hs : M'.shore (M.degreeTwoBlack d) = M.shore (M.degreeTwoBlack d))
    (h1 : hI' (M.degreeTwoBlack d) = hI (M.degreeTwoBlack d) ∧ r' (M.degreeTwoBlack d) = r (M.degreeTwoBlack d) ∧
      st' (M.degreeTwoBlack d) = st (M.degreeTwoBlack d))
    (h3 : hI' (M.face (M.degreeTwoBlack d)) = hI (M.face (M.degreeTwoBlack d)) ∧
      r' (M.face (M.degreeTwoBlack d)) = r (M.face (M.degreeTwoBlack d)) ∧
      st' (M.face (M.degreeTwoBlack d)) = st (M.face (M.degreeTwoBlack d))) :
    T.tag0WriteC M' hI' r' st' d m = T.tag0WriteC M hI r st d m := by
  have hdz : M'.degreeTwoBlack d = M.degreeTwoBlack d := by
    simp only [LiveMap.degreeTwoBlack, hb, hrot]
  have hface : ∀ i, M'.face i = M.face i := fun i => by simp only [LiveMap.face, hrot, hpair]
  unfold ReplayTable.tag0WriteC
  dsimp only
  rw [hdz, hface, hrot, hpair, hname, hs, h1.1, h1.2.1, h1.2.2, h3.1, h3.2.1, h3.2.2]

variable {T} {G : Type} [CommGroup G] {k : ℕ}

section States

variable {M : LiveMap} {hostIn : ℕ → ℕ} {legs : ℕ → List ℕ} {physical old : List MacroVertex}
  {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf} {step : FieldedCheckerboardStep}
  {fb sb : ℕ → Bool}

/-- The data read at a black dart are those of the state. -/
theorem read_black {m : Macro} (hM : M = LiveMap.ofSchedule step.1.1 fb sb)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (hcn : CornerNodes T M m hostIn) {i : ℕ}
    (hi : i ∈ M.blackDarts) :
    hostInOf (ofTable T) m.2.2 step i = hostIn i ∧ rootOf (ofTable T) m.2.2 step i = root i ∧
      stemOf (ofTable T) m.2.2 step i = stem i := by
  have hn : (readMap (ofTable T) m.2.2 step).name i = M.name i := by rw [readMap_name hM]
  obtain ⟨h1, h2⟩ := stem_black W hcn hi
  refine ⟨?_, ?_, ?_⟩
  · rw [hostInOf, hn]; exact readHostIn_black hcn (corners_mem W) hi
  · rw [rootOf, hn]; exact h1
  · rw [stemOf, hn]; exact h2

/-- **The legs read at a vertex are the COPY legs of the vertex.** -/
theorem legsAt_vertex {m : Macro} (hM : M = LiveMap.ofSchedule step.1.1 fb sb)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (hcn : CornerNodes T M m hostIn) {j : ℕ}
    (hj : j ∈ M.blackDarts) : legsAt (ofTable T) m.2.2 step (M.vertex j) = legs (M.vertex j) := by
  have col := W.coloured
  obtain ⟨hjlt, -⟩ := (M.mem_blackDarts j).mp hj
  have hvlt := col.vertex_lt j hjlt
  have hb := readMap_black hM hcn (corners_mem W) hvlt
  unfold legsAt
  simp only
  rw [hb, readMap_rot hM, readMap_name hM]
  cases hbv : M.black (M.vertex j)
  · have hw : M.rot (M.vertex j) ∈ M.blackDarts :=
      (M.mem_blackDarts _).mpr ⟨col.rotLt _ hvlt, by rw [col.black_rot _ hvlt, hbv]; rfl⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [legs_black W hcn hw, col.vertex_rot _ hvlt, col.vertex_vertex _ hjlt]
  · have hw : M.vertex j ∈ M.blackDarts := (M.mem_blackDarts _).mpr ⟨hvlt, hbv⟩
    simp only [↓reduceIte]
    rw [legs_black W hcn hw, col.vertex_vertex _ hjlt]

/-- **The program of the case B writes the move of the state** at a row whose map is the live map. -/
theorem tag0BCore_eq (s : DirectState MacroState G k) (hM : M = LiveMap.ofSchedule step.1.1 fb sb)
    (W : WrittenData T M s.1.1 hostIn legs physical old root stem fringe) (hcn : CornerNodes T M s.1.1 hostIn)
    (z : M.DegreeTwoAt (stepDart step)) :
    tag0BCore T s step = (T.tag0StateB M hostIn root stem (stepDart step) s.1, s.2) := by
  have col := W.coloured
  obtain ⟨dzlt, dzb, -, -, dxb, -, -, -, -⟩ := z.facts col
  set d := stepDart step
  set dz := M.degreeTwoBlack d
  have dxlt : M.pair (M.rot dz) < M.count := col.pairLt _ (col.rotLt dz dzlt)
  have dzB : dz ∈ M.blackDarts := (M.mem_blackDarts dz).mpr ⟨dzlt, dzb⟩
  have dxB : M.pair (M.rot dz) ∈ M.blackDarts := (M.mem_blackDarts _).mpr ⟨dxlt, dxb⟩
  have hs : (readMap (ofTable T) s.1.1.2.2 step).shore (M.pair (M.rot dz)) = M.shore (M.pair (M.rot dz)) := by
    show readShore (ofTable T) s.1.1.2.2 ((readMap (ofTable T) s.1.1.2.2 step).name _) = _
    rw [readMap_name hM]
    exact readShore_black hcn (corners_mem W) dxB
  unfold tag0BCore ReplayTable.tag0StateB
  rw [tag0WriteB_congr T M (readMap (ofTable T) s.1.1.2.2 step) hostIn _ root _ stem _ d s.1.1
    (readMap_rot hM _) (readMap_pair hM _) (readMap_name hM _)
    (readMap_black hM hcn (corners_mem W) z.lt) hs (read_black hM W hcn dzB) (read_black hM W hcn dxB)]

/-- **The program of the case C writes the move of the state** at a row whose map is the live map. -/
theorem tag0CCore_eq (s : DirectState MacroState G k) (hM : M = LiveMap.ofSchedule step.1.1 fb sb)
    (W : WrittenData T M s.1.1 hostIn legs physical old root stem fringe) (hcn : CornerNodes T M s.1.1 hostIn)
    (z : M.DegreeTwoAt (stepDart step)) :
    tag0CCore T s step = (T.tag0StateC M hostIn root stem (stepDart step) s.1, s.2) := by
  have col := W.coloured
  obtain ⟨dzlt, dzb, -, -, -, dx'b, -, -, dx'lt⟩ := z.facts col
  set d := stepDart step
  set dz := M.degreeTwoBlack d
  have dzB : dz ∈ M.blackDarts := (M.mem_blackDarts dz).mpr ⟨dzlt, dzb⟩
  have dx'B : M.face dz ∈ M.blackDarts := (M.mem_blackDarts _).mpr ⟨dx'lt, dx'b⟩
  have hs : (readMap (ofTable T) s.1.1.2.2 step).shore dz = M.shore dz := by
    show readShore (ofTable T) s.1.1.2.2 ((readMap (ofTable T) s.1.1.2.2 step).name _) = _
    rw [readMap_name hM]
    exact readShore_black hcn (corners_mem W) dzB
  unfold tag0CCore ReplayTable.tag0StateC
  rw [tag0WriteC_congr T M (readMap (ofTable T) s.1.1.2.2 step) hostIn _ root _ stem _ d s.1.1
    (readMap_rot hM _) (readMap_pair hM _) (readMap_name hM _)
    (readMap_black hM hcn (corners_mem W) z.lt) hs (read_black hM W hcn dzB) (read_black hM W hcn dx'B)]

end States

end SymPlGH.Record.Direct.CoreProg
