module

public import SymPlGH.Paper.Section14OpenUnmarkedSubdivideReading
public import SymPlGH.Paper.Section14OpenUnmarkedLiftInv
public import SymPlGH.Paper.Section14OpenUnmarkedLiftOpen
public import SymPlGH.Paper.Section14RecordMoveCleanTransfer

/-!
# The unmarked invariant of the subdivided state

Subdividing the edge of a dart `a` of the outer face of an unmarked state keeps the unmarked invariant
(`OState.subdivide_uinv`), given the selector data of the new map: the record invariant (`Subdivide.recInv`), fresh
corner names at the two new black corners, the two new corners in the list of corners, empty trees and white corners
at the new vertices, the same fringes, legs and contents, and readings that do not change
(`OState.subdivide_reading`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Paper.Section14OpenUnmarked

variable {D : Type} [Fintype D] [DecidableEq D]

namespace OState

variable (st : OState D) (a : D) (c : ℕ)

theorem subdivide_black_inl (x : D) : (st.subdivide a c).black (.inl x) = st.black x := rfl

theorem subdivide_black_inr (hwa : st.C.faceColour a = false) (i : Fin 4) :
    (st.subdivide a c).black (.inr i) = (i = 1 ∨ i = 3 : Bool) := by
  show (Subdivide.colouring st.C a).faceColour ((Subdivide.map st.C a).left (.inr i)) = _
  fin_cases i <;> simp [Subdivide.colouring, Subdivide.colour, Subdivide.map, Subdivide.left, Subdivide.newLeft,
    Subdivide.newLeftFun, hwa]

theorem freshName_gt {x : D} : st.cname x < st.freshName := by
  unfold freshName
  have := Finset.le_sup (f := st.cname) (Finset.mem_univ x)
  omega

theorem freshName_fresh : (∀ x, st.black x = true → st.cname x < st.freshName) ∧
    markOne < st.freshName ∧ markTwo < st.freshName := by
  refine ⟨fun x _ => st.freshName_gt, ?_, ?_⟩ <;> unfold freshName <;> omega

theorem subdivide_cornerItems_inl (x : D) : (st.subdivide a c).cornerItems (.inl x) = st.cornerItems x := rfl

theorem subdivide_fringes_sub (e : D ⊕ Fin 4) : ∀ f ∈ (st.subdivide a c).fringes e, ∃ y, f ∈ st.fringes y := by
  intro f hf
  rcases e with x | i
  · simp only [OState.subdivide, subFringes] at hf
    split at hf
    · simp at hf
    · exact ⟨x, hf⟩
  · simp only [OState.subdivide, subFringes] at hf
    split at hf
    · exact ⟨_, hf⟩
    · simp at hf

/-! ## The invariant -/

section Inv

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}
  {st : OState D} (hu : UInv Kt letters decs PM st) {ds : List D} (hp : st.pieces = [.face ds]) {a : D}
  (ha : a ∈ ds) (c : ℕ)

include hu hp ha

theorem subdivide_white_a : st.C.faceColour a = false := uinv_outer_white hu hp ha

theorem subdivide_right_inj : ∀ x, st.S.right x = st.S.right a → x = a := fun x e => by
  have := congrArg st.S.right e
  rwa [st.C.pairInvolutive, st.C.pairInvolutive] at this

/-- The new pieces: the outer face with `q₁`, `q₂` after `a`. -/
theorem subdivide_pieces :
    (st.subdivide a c).pieces = [.face (Subdivide.insAfter (.inl a) [.inr 1, .inr 3] (ds.map .inl))] := by
  show st.pieces.map (OState.subPiece a) = _
  rw [hp]; rfl

/-- The old black faces avoid `a`, the white faces and the outer face avoid `b`. -/
theorem subdivide_b_not_white : ∀ L ∈ st.whites.map (·.ds) ++ facePieces st.pieces, st.S.right a ∉ L := by
  intro L hL hb
  have hcb : st.C.faceColour (st.S.right a) = true := by
    rw [st.C.colourAcrossEdge, subdivide_white_a hu hp ha]; rfl
  rcases List.mem_append.mp hL with hL | hL
  · rw [(hu.records.whiteCycle L hL).2 _ hb] at hcb; cases hcb
  · rw [(hu.records.outerCycle L hL).2 _ hb] at hcb; cases hcb

/-- **The reading of every face listed in the subdivided state is the old reading.** -/
theorem subdivide_reading_of_mem {L : List D} (hL : L ∈ st.whites.map (·.ds) ++ facePieces st.pieces) :
    (st.subdivide a c).deco.reading (Subdivide.insAfter (.inl a) [.inr 1, .inr 3] (L.map .inl)) =
      st.deco.reading L := by
  have hnd : L.Nodup := by
    rcases List.mem_append.mp hL with h | h
    · exact (hu.records.whiteCycle L h).1.nodup
    · exact (hu.records.outerCycle L h).1.nodup
  exact st.subdivide_reading a c (subdivide_right_inj hu hp ha) hnd (subdivide_b_not_white hu hp ha L hL)

theorem subdivide_outerReading :
    (st.subdivide a c).frame.outerReading = st.frame.outerReading := by
  rw [OState.outerReading_face (subdivide_pieces hu hp ha c), OState.outerReading_face hp,
    subdivide_reading_of_mem hu hp ha c (List.mem_append_right _ (by rw [hp]; exact List.mem_singleton_self _))]


theorem subdivide_blacks_flatten :
    (st.subdivide a c).blacks.flatten =
      Subdivide.insAfter (.inl (st.S.right a)) [.inr 2, .inr 0] (st.blacks.flatten.map .inl) := by
  show (st.blacks.map fun L => Subdivide.insAfter (Sum.inl (st.S.right a) : D ⊕ Fin 4)
    [(Sum.inr 2 : D ⊕ Fin 4), Sum.inr 0] (L.map Sum.inl)).flatten = _
  induction st.blacks with
  | nil => rfl
  | cons L Ls ih => simp only [List.map_cons, List.flatten_cons, List.map_append, Subdivide.insAfter_append, ih]

/-- The black darts split at `b`. -/
theorem subdivide_blacks_split : ∃ P Q, st.blacks.flatten = P ++ st.S.right a :: Q ∧
    (P ++ st.S.right a :: Q).Nodup ∧ (∀ z ∈ P ++ Q, z ≠ a) := by
  have hcb : st.C.faceColour (st.S.right a) = true := by
    rw [st.C.colourAcrossEdge, subdivide_white_a hu hp ha]; rfl
  have hmem : st.S.right a ∈ st.blacks.flatten := by
    have := hu.records.face_cover (st.S.right a)
    simp only [List.flatten_append, List.mem_append] at this
    rcases this with (h | h) | h
    · exact h
    · obtain ⟨L, hL, h⟩ := List.mem_flatten.mp h
      rw [(hu.records.whiteCycle L hL).2 _ h] at hcb; cases hcb
    · obtain ⟨L, hL, h⟩ := List.mem_flatten.mp h
      rw [(hu.records.outerCycle L hL).2 _ h] at hcb; cases hcb
  obtain ⟨P, Q, e⟩ := List.append_of_mem hmem
  have hnd : st.blacks.flatten.Nodup := by
    have := hu.records.faceNodup
    simp only [List.flatten_append] at this
    exact (List.nodup_append.mp (List.nodup_append.mp this).1).1
  refine ⟨P, Q, e, e ▸ hnd, fun z hz hza => ?_⟩
  have hzb : z ∈ st.blacks.flatten := by
    rw [e]; rcases List.mem_append.mp hz with h | h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
  obtain ⟨L, hL, hzL⟩ := List.mem_flatten.mp hzb
  have := (hu.records.blackCycle L hL).2 z hzL
  rw [hza, subdivide_white_a hu hp ha] at this; cases this

/-- **The unmarked invariant of the subdivided state**, given the selector data of its map. -/
theorem subdivide_uinv (hcf : ∀ x, st.black x = true → st.cname x < c) (hcm : markOne < c ∧ markTwo < c)
    (hsel : OpenSelectorData (st.subdivide a c).S (st.subdivide a c).C (st.subdivide a c).OuterP (fun _ => False)) :
    UInv Kt letters decs PM (st.subdivide a c) := by
  have hwa := subdivide_white_a hu hp ha
  have hpS := subdivide_pieces hu hp ha c
  have hm := hcm
  obtain ⟨P, Q, hB, hBnd, hPQ⟩ := subdivide_blacks_split hu hp ha
  have hPQb : ∀ z ∈ P ++ Q, z ≠ st.S.right a := fun z hz e => by
    have := (List.nodup_cons.mp (List.nodup_middle.mp hBnd)).1
    exact this (e ▸ hz)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, .inl ⟨_, hpS⟩, ?_, hsel, hu.supply⟩
  · -- records
    have R := Subdivide.recInv hu.records hwa (a := a)
    have e₁ : (st.subdivide a c).verts.map (fun v => (v.root, v.ds)) =
        (st.verts.map fun v => (v.root, v.ds)).map (fun v => ((Sum.inl v.1 : D ⊕ Fin 4), v.2.map Sum.inl)) ++
          [((Sum.inr 1 : D ⊕ Fin 4), [Sum.inr 0]), (Sum.inr 3, [Sum.inr 2])] := by
      simp [OState.subdivide, List.map_append, List.map_map, Function.comp_def]
    have e₂ : (st.subdivide a c).whites.map (·.ds) =
        (st.whites.map (·.ds)).map fun L => Subdivide.insAfter (Sum.inl a : D ⊕ Fin 4)
          [(Sum.inr 1 : D ⊕ Fin 4), Sum.inr 3] (L.map Sum.inl) := by
      simp [OState.subdivide, List.map_map, Function.comp_def]
    have e₃ : facePieces (st.subdivide a c).pieces = (facePieces st.pieces).map fun L =>
        Subdivide.insAfter (Sum.inl a : D ⊕ Fin 4) [(Sum.inr 1 : D ⊕ Fin 4), Sum.inr 3] (L.map Sum.inl) := by
      rw [hpS, hp]; rfl
    rw [e₁, e₂, e₃]
    exact R
  · -- the corner names
    intro d d' hd hd' he
    rcases d with x | i <;> rcases d' with y | j
    · exact congrArg Sum.inl (hu.cname_inj x y hd hd' he)
    · exfalso
      rw [subdivide_black_inr st a c hwa] at hd'
      have := hcf x hd
      fin_cases j <;> simp at hd' <;> simp [OState.subdivide, subCname] at he <;> omega
    · exfalso
      rw [subdivide_black_inr st a c hwa] at hd
      have := hcf y hd'
      fin_cases i <;> simp at hd <;> simp [OState.subdivide, subCname] at he <;> omega
    · rw [subdivide_black_inr st a c hwa] at hd hd'
      fin_cases i <;> fin_cases j <;> simp at hd hd' <;> simp [OState.subdivide, subCname] at he ⊢
  · intro d hd
    rcases d with x | i
    · exact hu.cname_mark x hd
    · rw [subdivide_black_inr st a c hwa] at hd
      fin_cases i <;> simp at hd <;> simp [OState.subdivide, subCname] <;> omega
  · -- the corners
    rw [subdivide_blacks_flatten hu hp ha c, hB, insAfter_split Sum.inl Subdivide.inl_injective hBnd]
    have hb₁ : (st.subdivide a c).cname ((st.subdivide a c).S.right (.inl (st.S.right a))) = c + 1 := by
      rw [show (st.subdivide a c).S.right (.inl (st.S.right a)) = .inr 3 from Subdivide.right_b st.C a]; rfl
    have hb₂ : (st.subdivide a c).cname ((st.subdivide a c).S.right (.inr 2)) = c := rfl
    have hb₃ : (st.subdivide a c).cname ((st.subdivide a c).S.right (.inr 0)) = st.cname a := rfl
    have hold : ∀ L : List D, (∀ z ∈ L, z ≠ a ∧ z ≠ st.S.right a) →
        (L.map Sum.inl).map (fun e => (st.subdivide a c).cname ((st.subdivide a c).S.right e)) =
          L.map fun e => st.cname (st.S.right e) := by
      intro L hL
      rw [List.map_map]
      refine List.map_congr_left fun z hz => ?_
      show (st.subdivide a c).cname ((st.subdivide a c).S.right (.inl z)) = _
      rw [show (st.subdivide a c).S.right (.inl z) = .inl (st.S.right z) from
        Subdivide.right_inl st.C a (hL z hz).1 (hL z hz).2]; rfl
    have hP := hold P fun z hz => ⟨hPQ z (List.mem_append_left _ hz), hPQb z (List.mem_append_left _ hz)⟩
    have hQ := hold Q fun z hz => ⟨hPQ z (List.mem_append_right _ hz), hPQb z (List.mem_append_right _ hz)⟩
    simp only [List.map_append, List.map_cons, List.cons_append, List.nil_append, hP, hQ, hb₁, hb₂, hb₃]
    have hc := hu.corners
    rw [hB] at hc
    simp only [List.map_append, List.map_cons] at hc
    rw [st.C.pairInvolutive a] at hc
    show (st.corners ++ [c, c + 1]).Perm _
    refine (hc.append_right _).trans ?_
    simp only [List.append_assoc, List.cons_append]
    refine List.Perm.append_left _ ?_
    exact (List.perm_append_comm (l₁ := st.cname a :: _) (l₂ := [_, _])).trans (List.Perm.swap _ _ _)
  · -- the items
    intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
      rw [hu.items w hw, List.map_map]
      rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · show [] = ((st.subdivide a c).cornerItems (.inr 0)) ++ []
        unfold OState.cornerItems
        rw [subdivide_black_inr st a c hwa]; rfl
      · show [] = ((st.subdivide a c).cornerItems (.inr 2)) ++ []
        unfold OState.cornerItems
        rw [subdivide_black_inr st a c hwa]; rfl
  · intro d hd x hx
    rcases d with y | i
    · exact hu.seg_legs y hd x hx
    · simp [OState.subdivide] at hx
  · -- the trees
    intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
      exact hu.tree_ok w hw
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl <;> exact ⟨trivial, rfl, trivial⟩
  · have e : ((st.subdivide a c).verts.flatMap fun v => v.tree.leaves) = st.verts.flatMap fun v => v.tree.leaves := by
      simp [OState.subdivide, List.flatMap_append, CTree.leaves, CForest.leaves, List.flatMap_map]
    rw [e]; exact hu.leaves_nodup
  · intro e f hf
    obtain ⟨y, hy⟩ := st.subdivide_fringes_sub a c e f hf
    exact hu.fringe_ok y f hy
  · exact hu.legs_nodup
  · -- the legs of the objects
    have hfl : (st.subdivide a c).blacks.flatten.flatMap (fun e => (st.subdivide a c).deco.fringeLegs e) =
        st.blacks.flatten.flatMap fun e => st.deco.fringeLegs e := by
      rw [subdivide_blacks_flatten hu hp ha c, hB, insAfter_split Sum.inl Subdivide.inl_injective hBnd]
      have hold : ∀ L : List D, (∀ z ∈ L, z ≠ st.S.right a) →
          (L.map Sum.inl).flatMap (fun e => (st.subdivide a c).deco.fringeLegs e) = L.flatMap fun e => st.deco.fringeLegs e := by
        intro L hL
        rw [List.flatMap_map]
        exact List.flatMap_congr fun z hz => st.subdivide_fringeLegs_inl a c (hL z hz)
      rw [List.flatMap_append, List.flatMap_append, hold P fun z hz => hPQb z (List.mem_append_left _ hz)]
      simp only [List.flatMap_cons, List.cons_append, List.nil_append]
      rw [hold Q fun z hz => hPQb z (List.mem_append_right _ hz)]
      have f₁ : (st.subdivide a c).deco.fringeLegs (.inl (st.S.right a)) = [] := by
        simp [Deco.fringeLegs, OState.deco, OState.subdivide, OState.subFringes]
      have f₂ : (st.subdivide a c).deco.fringeLegs (.inr 2) = [] := by
        simp [Deco.fringeLegs, OState.deco, OState.subdivide, OState.subFringes]
      have f₃ : (st.subdivide a c).deco.fringeLegs (.inr 0) = st.deco.fringeLegs (st.S.right a) := by
        simp [Deco.fringeLegs, OState.deco, OState.subdivide, OState.subFringes]
      rw [f₁, f₂, f₃]
      simp
    have e : (st.subdivide a c).objLegs = st.objLegs := by
      unfold OState.objLegs
      rw [hfl, hpS, hp]
      simp [OState.subdivide, List.flatMap_append, CTree.legs, CForest.legs, List.flatMap_map, treePieces]
    rw [e]; exact hu.legs_obj
  · -- the region maps
    intro w hw
    obtain ⟨w₀, hw₀, rfl⟩ := List.mem_map.mp hw
    show PM.mem (st.legWord (itemLegs ((st.subdivide a c).deco.reading _))) w₀.R
    rw [subdivide_reading_of_mem hu hp ha c (List.mem_append_left _ (List.mem_map_of_mem hw₀))]
    exact hu.region_mem w₀ hw₀
  · intro _
    show PM.mem (st.legWord (itemLegs (st.subdivide a c).frame.outerReading)) st.outerMap
    rw [subdivide_outerReading hu hp ha c]
    exact hu.outer_plane (by rw [hp]; simp)

/-- **The subdivided state of a clean state is clean.** -/
theorem subdivide_clean (hc : st.Clean) : (st.subdivide a c).Clean := by
  refine ⟨⟨fun v hv => ?_, fun e he => ?_⟩, fun v hv => ?_⟩
  · rcases List.mem_append.mp hv with hv | hv
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
      exact hc.1.1 w hw
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl <;> rfl
  · rw [subdivide_blacks_flatten hu hp ha c] at he
    rcases Subdivide.mem_insAfter.mp he with he | ⟨hb, he⟩
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
      show (subFringes st a (.inl x)).any fringeHasGhost = false
      simp only [subFringes]
      split
      · rfl
      · exact hc.1.2 x hx
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      have hbm : st.S.right a ∈ st.blacks.flatten := by simpa using hb
      rcases he with rfl | rfl
      · rfl
      · show (subFringes st a (.inr 0)).any fringeHasGhost = false
        exact hc.1.2 _ hbm
  · rcases List.mem_append.mp hv with hv | hv
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
      exact hc.2 w hw
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl <;> trivial

end Inv

end OState

end SymPlGH.Decision.Even.Open
