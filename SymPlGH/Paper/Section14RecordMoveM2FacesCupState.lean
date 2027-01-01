module

public import SymPlGH.Paper.Section14OpenUnmarkedM2

/-!
# The region maps of the state after the contraction (Lemma 14.8)

The contraction on the unmarked state (`m2_unmarked`) puts the marks at a corner `c` of the outer face, takes the
normal form for M2 of the lift (its white faces listed from other darts, `WRec.rotate`), applies M2 with the names
`yf`, `ys` (the region maps gain the cup where the dart `ra` is read, `insertCup`), and strips the marks. Its inner
white faces are those of the state, each listed anew with the cup inserted (`m2WhiteImage`, `m2_whites_strip`); at
every labelling of the legs, the map of the image of a white face is the old map times the cup joining `yf` to `ys`
exactly when the face holds `ra` (`m2_white_region`). The outer map, through the map of the lift (`liftMap`), the
cup of M2 and the map of the strip (`stripMap`), is the old outer map times that cup exactly when the outer face holds
`ra` (`m2_outer_region`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked
open SymPlGH.Decision.Even (PlaneMaps)

variable {D : Type} [Fintype D] [DecidableEq D]

/-- **The image of an inner white face after the contraction** at `d` on the lift at `c`: listed from the dart of the
normal form, without the darts of `z`, on the surviving darts, with the cup inserted in its map where `ra` is read. -/
def m2WhiteImage (st : OState D) (c d : D)
    (move₁ : M2At ((st.liftAt c).m2Norm d).S ((st.liftAt c).m2Norm d).markedP d) (yf ys : List ℕ) (w : WRec D) :
    WRec (move₁.cut ((st.liftAt c).m2Norm d).C).Dart :=
  ⟨pullList (move₁.cut ((st.liftAt c).m2Norm d).C).flag
      (OState.m2Tr d (w.rotate (st.liftAt c).deco (m2Turn st.S d w.ds)).ds),
    insertCup yf.head? yf.length (itemLegs ((((st.liftAt c).m2Norm d).m2Deco d yf ys).reading
      (OState.m2Tr d (w.rotate (st.liftAt c).deco (m2Turn st.S d w.ds)).ds)))
      (w.rotate (st.liftAt c).deco (m2Turn st.S d w.ds)).R⟩

/-- **The inner white faces after the contraction** are the images of those of the state. -/
theorem m2_whites_strip (Kt : OpenKit) (st : OState D) (c d : D)
    (move₁ : M2At ((st.liftAt c).m2Norm d).S ((st.liftAt c).m2Norm d).markedP d) (yf ys : List ℕ) :
    (((st.liftAt c).m2Norm d).m2Next Kt d move₁ yf ys).strip.whites =
      st.whites.map (m2WhiteImage st c d move₁ yf ys) := by
  show ((((st.liftAt c).m2Norm d).m2WhitesD d yf ys).map fun w => (⟨pullList _ w.ds, w.R⟩ : WRec _)) = _
  have e : ((st.liftAt c).m2Norm d).whites = st.whites.map fun w => w.rotate (st.liftAt c).deco (m2Turn st.S d w.ds) :=
    rfl
  simp only [OState.m2WhitesD, e, List.map_map]
  exact List.map_congr_left fun w _ => rfl

section M2

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ} {st : OState D}
  (hu : UInv Kt letters decs PM st) {ds : List D} (hp : st.pieces = [.face ds]) {c : D}
  (spot : LiftSpot st ds c)

include hu hp spot in
/-- **The map of the image of an inner white face after the contraction**: at every labelling of the legs, the old
map times the cup joining `yf` to `ys` when the face holds `ra`. -/
theorem m2_white_region {d : D} (hd : st.black d = true)
    (move₁ : M2At ((st.liftAt c).m2Norm d).S ((st.liftAt c).m2Norm d).markedP d)
    (move : M2At st.S (fun _ => False) d) (hcd : ¬ st.S.left.SameCycle c d) {yf ys : List ℕ}
    (fresh : M2Fresh Kt ((st.liftAt c).m2Norm d) d yf ys) {w : WRec D} (hw : w ∈ st.whites) (ℓ : ℕ → ℕ) :
    (m2WhiteImage st c d move₁ yf ys w).R
      ((itemLegs ((((st.liftAt c).m2Norm d).m2Next Kt d move₁ yf ys).strip.frame.dc.reading
        (m2WhiteImage st c d move₁ yf ys w).ds)).map ℓ) =
      w.R ((itemLegs (st.frame.dc.reading w.ds)).map ℓ) *
        (if st.S.left⁻¹ (st.S.right d) ∈ w.ds then joinVal yf ys ℓ else 1) := by
  have hst := OState.openInv_liftAt hu hp spot
  have mv := spot.m2At hu move hcd
  have hd' : (st.liftAt c).black d = true := hd
  have inv₁ := hst.inv.m2Norm mv hd'
  have normal₁ := M2Normal.of_m2Norm hst.inv mv hd'
  have hd₁ : ((st.liftAt c).m2Norm d).black d = true := hd
  have hren := m2_rename inv₁ move₁ hd₁ normal₁ yf ys fresh
  have hlen : yf.length = ys.length := by
    have h1 := congrArg List.length fresh.letters_f
    have h2 := congrArg List.length fresh.letters_s
    simp only [List.length_map] at h1 h2
    rw [h1, h2]
  set L := (st.liftAt c).m2Norm d with hL
  set w₁ := w.rotate (st.liftAt c).deco (m2Turn st.S d w.ds) with hw₁def
  have hw₁ : w₁ ∈ L.whites := by
    show w₁ ∈ (st.whites.map fun w => w.rotate (st.liftAt c).deco (m2Turn st.S d w.ds))
    exact List.mem_map_of_mem hw
  have hmem : w₁.ds ∈ L.whites.map (·.ds) ++ facePieces L.pieces :=
    List.mem_append_left _ (List.mem_map_of_mem hw₁)
  -- the reading of the image
  have all := (m2_white_list inv₁ move₁ hd₁ normal₁ hmem).1
  have hread : (L.m2Next Kt d move₁ yf ys).strip.frame.dc.reading (m2WhiteImage st c d move₁ yf ys w).ds =
      ((L.m2Deco d yf ys).reading (OState.m2Tr d w₁.ds)).filter notMark := by
    show ((L.m2Next Kt d move₁ yf ys).deco.stripSeg).reading _ = _
    rw [Deco.stripSeg_reading]
    congr 1
    show (L.onCut (move₁.cut L.C) (L.m2Data Kt d move₁ yf ys)).deco.reading
      (pullList (move₁.cut L.C).flag (OState.m2Tr d w₁.ds)) = _
    rw [OState.onCut_reading _ _ _ rfl,
      pullList_map_of_surv _ fun x hx => (move₁.cut_flag_iff L.C x).mpr (all x hx)]
    rfl
  rw [hread, itemLegs_filter_notMark]
  -- the cup of M2
  have hch := m2_readChange inv₁ move₁ hd₁ normal₁ yf ys hren hmem
  have hfresh : ∀ n ∈ itemLegs (L.deco.reading w₁.ds), n ∉ yf ∧ n ∉ ys :=
    fun n hn => fresh.fresh n (inv₁.reading_legs hmem n hn)
  have hreg := region_factor yf ys hlen w₁ hch hfresh ℓ ℓ (fun _ _ => rfl)
  have hra : (st.S.left⁻¹ (st.S.right d) ∈ w₁.ds) ↔ st.S.left⁻¹ (st.S.right d) ∈ w.ds :=
    (WRec.rotate_ds_perm _ w _).mem_iff
  refine (hreg.trans ?_)
  have hra' : (L.S.left⁻¹ (L.S.right d) ∈ w₁.ds) ↔ st.S.left⁻¹ (st.S.right d) ∈ w.ds := hra
  simp only [hra']
  congr 1
  -- the rotation of the normal form, then the lift
  have hrot := WRec.rotate_region (st.liftAt c).deco w (m2Turn st.S d w.ds) ℓ
  rw [show L.deco = (st.liftAt c).deco from rfl, hrot, spot.inner_reading hu hp hw]
  rfl

/-- The content of an outer region of one face. -/
theorem outerVal_of_face {E : Type} (Kt : OpenKit) {fr : Frame E} {L : List E} (h : fr.pieces = [.face L])
    (κ ℓ : ℕ → ℕ) : fr.outerVal Kt κ ℓ = fr.outerMap ((itemLegs fr.outerReading).map ℓ) := by
  simp [Frame.outerVal, h, pieceVal]

include hu hp spot in
/-- **The outer map after the contraction**: at every labelling of the legs, the old outer map times the cup joining
`yf` to `ys` when the outer face holds `ra`. -/
theorem m2_outer_region {d : D} (hd : st.black d = true)
    (move₁ : M2At ((st.liftAt c).m2Norm d).S ((st.liftAt c).m2Norm d).markedP d)
    (move : M2At st.S (fun _ => False) d) (hcd : ¬ st.S.left.SameCycle c d) {yf ys : List ℕ}
    (fresh : M2Fresh Kt ((st.liftAt c).m2Norm d) d yf ys) (ℓ : ℕ → ℕ) :
    (((st.liftAt c).m2Norm d).m2Next Kt d move₁ yf ys).strip.outerMap
        ((itemLegs (((st.liftAt c).m2Norm d).m2Next Kt d move₁ yf ys).strip.frame.outerReading).map ℓ) =
      st.outerMap ((itemLegs st.frame.outerReading).map ℓ) *
        (if st.S.left⁻¹ (st.S.right d) ∈ ds then joinVal yf ys ℓ else 1) := by
  have hst := OState.openInv_liftAt hu hp spot
  have mv := spot.m2At hu move hcd
  have hd' : (st.liftAt c).black d = true := hd
  have inv₁ := hst.inv.m2Norm mv hd'
  have normal₁ := M2Normal.of_m2Norm hst.inv mv hd'
  have hd₁ : ((st.liftAt c).m2Norm d).black d = true := hd
  have hren := m2_rename inv₁ move₁ hd₁ normal₁ yf ys fresh
  have hlen : yf.length = ys.length := by
    have h1 := congrArg List.length fresh.letters_f
    have h2 := congrArg List.length fresh.letters_s
    simp only [List.length_map] at h1 h2
    rw [h1, h2]
  set L := (st.liftAt c).m2Norm d with hL
  have hpL : L.pieces = [.face (ds.drop (m2Turn st.S d ds) ++ ds.take (m2Turn st.S d ds))] := by
    show (st.liftAt c).pieces.map (Piece.rotateBy (m2Turn st.S d)) = _
    rw [show (st.liftAt c).pieces = st.pieces from rfl, hp]
    rfl
  obtain ⟨ds₂, hp₂⟩ := m2Next_pieces (Kt := Kt) move₁ yf ys hpL
  -- the strip
  have e₁ := outerVal_of_face Kt (fr := (L.m2Next Kt d move₁ yf ys).strip.frame) hp₂ (fun _ => 0) ℓ
  have e₂ := outerVal_of_face Kt (fr := (L.m2Next Kt d move₁ yf ys).frame) hp₂ (fun _ => 0) ℓ
  have hs := outerVal_strip (Kt := Kt) (st := L.m2Next Kt d move₁ yf ys) hp₂ (fun _ => 0) (fun _ => 0) ℓ
  rw [e₁, e₂] at hs
  change (L.m2Next Kt d move₁ yf ys).strip.outerMap _ = _ at hs
  rw [hs]
  -- the cup of M2
  have hOR : (L.m2Next Kt d move₁ yf ys).frame.outerReading = L.m2OuterReading d yf ys := by
    have h₁ := Frame.outerReading_withDarts (L.m2Next Kt d move₁ yf ys).frame (L.m2Deco d yf ys)
      (move₁.cut L.C).flag (L.onCut_deco (move₁.cut L.C) (L.m2Data Kt d move₁ yf ys))
      (L.onCut_mate (move₁.cut L.C) (L.m2Data Kt d move₁ yf ys) rfl)
    rw [← h₁]
    exact Frame.outerReading_congr rfl (m2_frameD_pieces inv₁ move₁ hd₁ normal₁ yf ys Kt)
  have hmap : (L.m2Next Kt d move₁ yf ys).frame.outerMap =
      insertCup yf.head? yf.length (itemLegs (L.m2OuterReading d yf ys)) L.outerMap := rfl
  rw [hmap, hOR]
  have hyf : ∀ y, yf.head? = some y → y ∈ yf := fun y hy => by
    cases yf with
    | nil => simp at hy
    | cons y' r => simp only [List.head?_cons, Option.some.injEq] at hy; subst hy; exact List.mem_cons_self
  have hfresh : ∀ n ∈ itemLegs L.frame.outerReading, n ∉ yf ∧ n ∉ ys := fun n hn => fresh.fresh n (inv₁.outer_legs n hn)
  have hch := m2_outer_change inv₁ move₁ hd₁ normal₁ yf ys hren
  have hfp : (facePieces L.pieces).flatten.Perm ds := by
    rw [hpL]
    simp only [facePieces, List.flatten_cons, List.flatten_nil, List.append_nil]
    exact (List.perm_append_comm).trans (by rw [List.take_append_drop])
  have hra : (L.S.left⁻¹ (L.S.right d) ∈ (facePieces L.pieces).flatten) ↔ st.S.left⁻¹ (st.S.right d) ∈ ds :=
    hfp.mem_iff
  -- the outer map of the normal form is that of the lift, on the same outer reading
  have inv₂ : StateInv Kt letters decs PM ((st.liftAt c).m2Mid d) :=
    (hst.inv.m2Rerooted hd').withRecords (hst.inv.m2_vertsPerm mv hd') (m2BlackTurn st.S d)
      (hst.inv.m2_blacksPerm hd') (fun w => m2Turn st.S d w.ds) (List.Perm.refl _)
  have hNorm : L.frame.outerReading = (st.liftAt c).frame.outerReading :=
    inv₂.outerReading_rotateBy (m2Turn st.S d)
  have hLift : L.outerMap ((itemLegs L.frame.outerReading).map ℓ) =
      st.outerMap ((itemLegs st.frame.outerReading).map ℓ) := by
    rw [hNorm]
    obtain ⟨A, B, hl, hrd, hrdL, -⟩ := spot.outerReading_lift hu hp
    have hfil : ((st.liftAt c).deco.reading ds).filter notMark = st.deco.reading ds := by
      rw [hrdL, hrd]
      have : A ++ (Sum.inr markOne :: Sum.inr markTwo :: st.seg c) ++ B =
          A ++ [Sum.inr markOne, Sum.inr markTwo] ++ (st.seg c ++ B) := by simp
      rw [this, List.filter_append, List.filter_append]
      have hA : A.filter notMark = A := filter_notMark_of_legs fun x hx => hl x (by simp [hx])
      have hB : (st.seg c ++ B).filter notMark = st.seg c ++ B := filter_notMark_of_legs fun x hx => hl x (by
        rcases List.mem_append.mp hx with h | h <;> simp [h])
      rw [hA, hB]
      simp [notMark]
    have hleq : itemLegs ((st.liftAt c).deco.reading ds) = itemLegs (st.deco.reading ds) := by
      rw [← hfil, itemLegs_filter_notMark]
    have hpl : (st.liftAt c).pieces = [.face ds] := hp
    rw [OState.outerReading_legs (st := st.liftAt c) hpl, OState.outerReading_legs (st := st) hp]
    have hlm : L.outerMap = rotMap st.outerMap
        (legShift ((st.liftAt c).deco.reading ds)
          (((st.liftAt c).deco.reading ds).idxOf (Sum.inr markOne) + 1))
        (legShift (st.deco.reading ds) ((st.deco.reading ds).idxOf (Sum.inr markOne) + 1)) := by
      show st.liftMap c = _
      unfold OState.liftMap
      rw [hp]
      rfl
    have ha := legShift_le ((st.liftAt c).deco.reading ds)
      (((st.liftAt c).deco.reading ds).idxOf (Sum.inr markOne) + 1)
    rw [hlm, rotMap_apply _ _ ha, hleq]
  by_cases hin : L.S.left⁻¹ (L.S.right d) ∈ (facePieces L.pieces).flatten
  · obtain ⟨A, B, h₁, h₂⟩ := hch.2 hin
    rw [h₂, insertCup_value yf ys hlen A B L.outerMap (fun y hy hyA => (hfresh y (by
      rw [h₁, Decision.Even.Open.itemLegs_append]; exact List.mem_append_left _ hyA)).1 (hyf y hy)) ℓ, ← h₁, hLift]
    simp only [show st.S.left⁻¹ (st.S.right d) ∈ ds from hra.mp hin, ↓reduceIte]
  · rw [hch.1 hin, insertCup_keep _ _ _ _ (fun y hy hmem => (hfresh y hmem).1 (hyf y hy)), hLift]
    simp only [show st.S.left⁻¹ (st.S.right d) ∉ ds from fun h => hin (hra.mpr h), ↓reduceIte, mul_one]

end M2

end SymPlGH.Paper.Section14Record
