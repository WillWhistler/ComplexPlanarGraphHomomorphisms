module

public import SymPlGH.Paper.Section14RecordMoveWBClearCanonPass

/-!
# The canonical cleaned state across the pass of a corner: the maps (proof of Theorem 14.10, `Clearing`)

The capping of every region map at the ghosts, by names, commutes with the cup of the pass: the capped map of a white
face after the pass, read on its canonical reading, is the capped map of the face before it times the cup joining
`yf` to `ys` exactly when the face holds `k` (`pass_canon_white`); the same holds for the outer face
(`pass_canon_outer`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Paper.Section14OpenUnmarked
open SymPlGH.Decision.Even (PlaneMaps)

variable {D : Type} [Fintype D] [DecidableEq D]

/-- The cups of the pass on a face: the cup joining `yf` to `ys` when the face holds `k`. -/
def passCups (k : D) (L : List D) (yf ys : List ℕ) : List (List ℕ × List ℕ) := if k ∈ L then [(yf, ys)] else []

omit [Fintype D] in
theorem joinsVal_passCups (k : D) (L : List D) (yf ys : List ℕ) (ℓ : ℕ → ℕ) :
    joinsVal (passCups k L yf ys) ℓ = if k ∈ L then joinVal yf ys ℓ else 1 := by
  unfold passCups
  split <;> simp [joinsVal]

omit [Fintype D] in
theorem mem_cupNames_passCups {k : D} {L : List D} {yf ys : List ℕ} {n : ℕ} :
    n ∈ cupNames (passCups k L yf ys) ↔ k ∈ L ∧ (n ∈ yf ∨ n ∈ ys) := by
  unfold passCups
  split <;> simp [cupNames, *]

section Pass

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {s : OState D} (inv : StateInv Kt letters decs PM s) {pre post : List (VRec D)} {r₀ : D} {ds : List D}
  {T : CTree} {k : D} {yf ys : List ℕ}
  (dat : PassData Kt (s.passNorm k) pre post r₀ ds T k yf ys)
  (hfr : ∀ e ∈ s.blacks.flatten, (s.fringes e).any fringeHasGhost = false)
  (laws : KitLaws Kt letters decs)

include inv dat in
/-- **The names read by a face after the pass**: the old names, and the names of the pass when the face holds `k`. -/
theorem pass_reading_mem {L : List D}
    (hL : L ∈ (s.passNorm k).whites.map (·.ds) ++ facePieces (s.passNorm k).pieces) (n : ℕ) :
    n ∈ itemLegs (((s.passNorm k).passNext Kt pre post r₀ ds T k yf ys).deco.reading L) ↔
      n ∈ itemLegs ((s.passNorm k).deco.reading L) ∨ n ∈ cupNames (passCups k L yf ys) := by
  have h := dat.read_change' (inv.passNorm k) hL
  have e : ((s.passNorm k).passNext Kt pre post r₀ ds T k yf ys).deco =
      ((s.passNorm k).passNext₁ Kt pre post r₀ ds T k yf ys).deco := rfl
  rw [e, mem_cupNames_passCups]
  by_cases hk : k ∈ L
  · obtain ⟨A, B, e₁, e₂⟩ := h.2 hk
    rw [e₁, e₂]
    simp only [itemLegs_append, itemLegs_map_inl, List.mem_append, List.mem_reverse]
    tauto
  · rw [h.1 hk]
    tauto

include inv dat hfr laws in
/-- **The names read by a face of the canonical state after the pass**: the names read after the pass, without the
ghost legs. -/
theorem canon_pass_reading_legs {L : List D}
    (hL : L ∈ (s.passNorm k).whites.map (·.ds) ++ facePieces (s.passNorm k).pieces) :
    itemLegs ((((s.passNorm k).passNext Kt pre post r₀ ds T k yf ys).canon Kt).deco.reading L) =
      (itemLegs (((s.passNorm k).passNext Kt pre post r₀ ds T k yf ys).deco.reading L)).filter
        fun n => !decide (n ∈ s.strip.ghostLegsAll) := by
  have inv' := (inv.passNorm k).passNext dat laws
  have hL' : L ∈ ((s.passNorm k).passNext Kt pre post r₀ ds T k yf ys).whites.map (·.ds) ++
      facePieces ((s.passNorm k).passNext Kt pre post r₀ ds T k yf ys).pieces := by
    have e : ((s.passNorm k).passNext Kt pre post r₀ ds T k yf ys).whites.map (·.ds) =
        (s.passNorm k).whites.map (·.ds) := by
      simp only [OState.passNext, List.map_map, Function.comp_def]
    rw [e]; exact hL
  rw [canon_reading_legs inv' (pass_fringes_noGhost dat hfr) hL', pass_ghostLegsAll inv dat hfr]

include inv dat in
theorem pass_legs_fresh {L : List D}
    (hL : L ∈ (s.passNorm k).whites.map (·.ds) ++ facePieces (s.passNorm k).pieces) :
    ∀ n ∈ itemLegs ((s.passNorm k).deco.reading L), n ∉ yf ∧ n ∉ ys := fun n hn =>
  dat.fresh n ((inv.passNorm k).reading_legs hL n hn)

include inv dat hfr laws in
/-- **A white face across the pass**: its capped map after the pass, on the canonical reading, is its capped map
before the pass times the cup of the pass when the face holds `k`. -/
theorem pass_canon_white {w : WRec D} (hw : w ∈ s.whites) (ℓ : ℕ → ℕ) :
    ghostCapMap (fun n => Kt.dim (s.ltr n).1) ((s.passNorm k).passNext Kt pre post r₀ ds T k yf ys).strip.ghostList
        (itemLegs (((s.passNorm k).passNext Kt pre post r₀ ds T k yf ys).strip.deco.reading
          (w.rotate s.deco (turnTo (s.S.right (s.S.left k)) w.ds)).ds))
        (itemLegs (((s.passNorm k).passNext Kt pre post r₀ ds T k yf ys).strip.canonBase.deco.reading
          (w.rotate s.deco (turnTo (s.S.right (s.S.left k)) w.ds)).ds))
        (insertCup yf.head? yf.length
          (itemLegs (((s.passNorm k).passNext₁ Kt pre post r₀ ds T k yf ys).deco.reading
            (w.rotate s.deco (turnTo (s.S.right (s.S.left k)) w.ds)).ds))
          (w.rotate s.deco (turnTo (s.S.right (s.S.left k)) w.ds)).R)
        ((itemLegs ((((s.passNorm k).passNext Kt pre post r₀ ds T k yf ys).canon Kt).deco.reading
          (w.rotate s.deco (turnTo (s.S.right (s.S.left k)) w.ds)).ds)).map ℓ) =
      ghostCapMap (fun n => Kt.dim (s.ltr n).1) s.strip.ghostList (itemLegs (s.strip.deco.reading w.ds))
          (itemLegs (s.strip.canonBase.deco.reading w.ds)) w.R
          ((itemLegs ((s.canon Kt).deco.reading w.ds)).map ℓ) *
        (if k ∈ w.ds then joinVal yf ys ℓ else 1) := by
  set j := turnTo (s.S.right (s.S.left k)) w.ds with hj
  set w₁ := w.rotate s.deco j with hw₁
  have hw₁m : w₁ ∈ (s.passNorm k).whites := List.mem_map.mpr ⟨w, hw, rfl⟩
  have hL : w.ds ∈ s.whites.map (·.ds) ++ facePieces s.pieces := List.mem_append_left _ (List.mem_map_of_mem hw)
  have hL₁ : w₁.ds ∈ (s.passNorm k).whites.map (·.ds) ++ facePieces (s.passNorm k).pieces :=
    List.mem_append_left _ (List.mem_map_of_mem hw₁m)
  have hperm : w₁.ds.Perm w.ds := WRec.rotate_ds_perm s.deco w j
  have hkw : k ∈ w₁.ds ↔ k ∈ w.ds := hperm.mem_iff
  -- the names of the rotated face are those of the face
  have hrot : ∀ n, n ∈ itemLegs (s.deco.reading w₁.ds) ↔ n ∈ itemLegs (s.deco.reading w.ds) := by
    intro n
    obtain ⟨e₁, e₂⟩ := w.reading_rotate s.deco j
    rw [e₂, e₁]
    simp only [itemLegs_append, List.mem_append]
    tauto
  have ed : (s.passNorm k).deco = s.deco := rfl
  rw [pass_ghostList inv dat hfr, itemLegs_strip_reading, itemLegs_strip_reading]
  have hcs : joinsVal (passCups k w₁.ds yf ys) ℓ = if k ∈ w.ds then joinVal yf ys ℓ else 1 := by
    rw [joinsVal_passCups]; simp only [hkw]
  rw [← hcs]
  unfold ghostCapMap
  refine ghostCapV_visit _ _ (passCups k w₁.ds yf ys) w.R (fun n => ?_) (fun n hn => ?_) (fun n hn hng => ?_)
    (fun n hn hng => ?_) (fun ℓ' => ?_) ℓ
  · rw [pass_reading_mem inv dat hL₁ n, ed, hrot]
  · obtain ⟨-, hn'⟩ := mem_cupNames_passCups.mp hn
    exact pass_names_not_ghostLegs inv dat hfr hn'
  · show n ∈ itemLegs ((s.canon Kt).deco.reading w.ds)
    rw [canon_reading_legs inv hfr hL]
    exact List.mem_filter.mpr ⟨hn, by have h : n ∉ s.strip.ghostLegsAll := hng; simpa using h⟩
  · show n ∈ itemLegs ((((s.passNorm k).passNext Kt pre post r₀ ds T k yf ys).canon Kt).deco.reading w₁.ds)
    rw [canon_pass_reading_legs inv dat hfr laws hL₁]
    exact List.mem_filter.mpr ⟨hn, by have h : n ∉ s.strip.ghostLegsAll := hng; simpa using h⟩
  · have hch : ReadChange (s.passNorm k).deco ((s.passNorm k).passNext₁ Kt pre post r₀ ds T k yf ys).deco id k
        ((yf ++ ys.reverse).map Sum.inl) w₁.ds := dat.readChange (inv.passNorm k) hL₁
    have hlen : yf.length = ys.length := (dat.len_f (inv.passNorm k)).trans (dat.len_s (inv.passNorm k)).symm
    have h := region_factor yf ys hlen w₁ hch (pass_legs_fresh inv dat hL₁) ℓ' ℓ' fun _ _ => rfl
    have e : ((s.passNorm k).passNext Kt pre post r₀ ds T k yf ys).deco =
        ((s.passNorm k).passNext₁ Kt pre post r₀ ds T k yf ys).deco := rfl
    rw [e]
    simp only [id] at h
    rw [h, ed, WRec.rotate_region, joinsVal_passCups]

include inv in
/-- The outer reading of the normal form for the pass is the outer reading of the state. -/
theorem passNorm_outerReading (k : D) : (s.passNorm k).frame.outerReading = s.frame.outerReading :=
  (inv.passMid k).outerReading_rotateBy _

include inv dat hfr laws in
/-- **The outer face across the pass**: the capped outer map after the pass, on the canonical reading, is the capped
outer map before the pass times the cup of the pass when the outer face holds `k`. -/
theorem pass_canon_outer {ds₀ : List D} (hp : s.pieces = [.face ds₀]) (ℓ : ℕ → ℕ) :
    ghostCapMap (fun n => Kt.dim (s.ltr n).1) ((s.passNorm k).passNext Kt pre post r₀ ds T k yf ys).strip.ghostList
        (itemLegs ((s.passNorm k).passNext Kt pre post r₀ ds T k yf ys).strip.frame.outerReading)
        (itemLegs ((s.passNorm k).passNext Kt pre post r₀ ds T k yf ys).strip.canonBase.frame.outerReading)
        ((s.passNorm k).passNext Kt pre post r₀ ds T k yf ys).stripMap
        ((itemLegs (((s.passNorm k).passNext Kt pre post r₀ ds T k yf ys).canon Kt).frame.outerReading).map ℓ) =
      ghostCapMap (fun n => Kt.dim (s.ltr n).1) s.strip.ghostList (itemLegs s.strip.frame.outerReading)
          (itemLegs s.strip.canonBase.frame.outerReading) s.stripMap
          ((itemLegs (s.canon Kt).frame.outerReading).map ℓ) *
        (if k ∈ ds₀ then joinVal yf ys ℓ else 1) := by
  set j := turnTo (s.S.right (s.S.left k)) ds₀ with hj
  set ds₁ := ds₀.drop j ++ ds₀.take j with hds₁
  have hp₁ : (s.passNorm k).pieces = [.face ds₁] := by
    show s.pieces.map (Piece.rotateBy (turnTo (s.S.right (s.S.left k)))) = _
    rw [hp]; rfl
  have hp' : ((s.passNorm k).passNext Kt pre post r₀ ds T k yf ys).pieces = [.face ds₁] := hp₁
  have hds : ds₀ ∈ s.whites.map (·.ds) ++ facePieces s.pieces :=
    List.mem_append_right _ (by rw [hp]; exact List.mem_singleton_self _)
  have hds₁ : ds₁ ∈ (s.passNorm k).whites.map (·.ds) ++ facePieces (s.passNorm k).pieces :=
    List.mem_append_right _ (by rw [hp₁]; exact List.mem_singleton_self _)
  have hkd : k ∈ ds₁ ↔ k ∈ ds₀ := mem_drop_append_take j
  have hrot : ∀ n, n ∈ itemLegs (s.deco.reading ds₁) ↔ n ∈ itemLegs (s.deco.reading ds₀) := by
    intro n
    obtain ⟨e₁, e₂⟩ := WRec.reading_rotate s.deco ⟨ds₀, fun _ => 0⟩ j
    change s.deco.reading ds₀ = _ at e₁
    change s.deco.reading ds₁ = _ at e₂
    rw [e₂, e₁]
    simp only [itemLegs_append, List.mem_append]
    tauto
  have ed : (s.passNorm k).deco = s.deco := rfl
  have mN' : ∀ n, n ∈ itemLegs ((s.passNorm k).passNext Kt pre post r₀ ds T k yf ys).strip.frame.outerReading ↔
      n ∈ itemLegs (((s.passNorm k).passNext Kt pre post r₀ ds T k yf ys).deco.reading ds₁) := fun n => by
    rw [OState.strip_outerReading_legs (st := (s.passNorm k).passNext Kt pre post r₀ ds T k yf ys) hp',
      List.mem_rotate]
  have mN : ∀ n, n ∈ itemLegs s.strip.frame.outerReading ↔ n ∈ itemLegs (s.deco.reading ds₀) := fun n => by
    rw [OState.strip_outerReading_legs hp, List.mem_rotate]
  have mC' : ∀ n, n ∈ itemLegs ((s.passNorm k).passNext Kt pre post r₀ ds T k yf ys).strip.canonBase.frame.outerReading ↔
      n ∈ itemLegs ((((s.passNorm k).passNext Kt pre post r₀ ds T k yf ys).canon Kt).deco.reading ds₁) := fun n => by
    rw [OState.outerReading_face (st := ((s.passNorm k).passNext Kt pre post r₀ ds T k yf ys).strip.canonBase) hp',
      mem_itemLegs_afterMark]
    rfl
  have mC : ∀ n, n ∈ itemLegs s.strip.canonBase.frame.outerReading ↔
      n ∈ itemLegs ((s.canon Kt).deco.reading ds₀) := fun n => by
    rw [OState.outerReading_face (st := s.strip.canonBase) hp, mem_itemLegs_afterMark]
    rfl
  have hcs : joinsVal (passCups k ds₁ yf ys) ℓ = if k ∈ ds₀ then joinVal yf ys ℓ else 1 := by
    rw [joinsVal_passCups]; simp only [hkd]
  rw [pass_ghostList inv dat hfr, ← hcs]
  unfold ghostCapMap
  refine ghostCapV_visit _ _ (passCups k ds₁ yf ys) s.stripMap (fun n => ?_) (fun n hn => ?_) (fun n hn hng => ?_)
    (fun n hn hng => ?_) (fun ℓ' => ?_) ℓ
  · rw [mN', mN, pass_reading_mem inv dat hds₁ n, ed, hrot]
  · obtain ⟨-, hn'⟩ := mem_cupNames_passCups.mp hn
    exact pass_names_not_ghostLegs inv dat hfr hn'
  · rw [mC, canon_reading_legs inv hfr hds]
    exact List.mem_filter.mpr ⟨(mN n).mp hn, by have h : n ∉ s.strip.ghostLegsAll := hng; simpa using h⟩
  · rw [mC', canon_pass_reading_legs inv dat hfr laws hds₁]
    exact List.mem_filter.mpr ⟨(mN' n).mp hn, by have h : n ∉ s.strip.ghostLegsAll := hng; simpa using h⟩
  · rw [stripMap_names ((s.passNorm k).passNext Kt pre post r₀ ds T k yf ys) hp' ℓ', stripMap_names s hp ℓ',
      joinsVal_passCups]
    have hlen : yf.length = ys.length := (dat.len_f (inv.passNorm k)).trans (dat.len_s (inv.passNorm k)).symm
    have hor := passNorm_outerReading inv k
    have hfresh : ∀ n ∈ itemLegs (s.passNorm k).frame.outerReading, n ∉ yf ∧ n ∉ ys := by
      intro n hn
      rw [OState.outerReading_face hp₁, mem_itemLegs_afterMark] at hn
      exact pass_legs_fresh inv dat hds₁ n hn
    have hflat : k ∈ (facePieces (s.passNorm k).pieces).flatten ↔ k ∈ ds₁ := by
      rw [hp₁]; simp [facePieces]
    have e₁ : ((s.passNorm k).passNext Kt pre post r₀ ds T k yf ys).outerMap = insertCup yf.head? yf.length
        (itemLegs ((s.passNorm k).passNext₁ Kt pre post r₀ ds T k yf ys).frame.outerReading) s.outerMap := rfl
    have e₂ : ((s.passNorm k).passNext Kt pre post r₀ ds T k yf ys).frame.outerReading =
        ((s.passNorm k).passNext₁ Kt pre post r₀ ds T k yf ys).frame.outerReading := rfl
    rw [e₁, e₂]
    have hoc := dat.outer_change (inv.passNorm k)
    by_cases hk : k ∈ ds₁
    · obtain ⟨A, B, h₁, h₂⟩ := hoc.2 (hflat.mpr hk)
      rw [h₂, insertCup_value yf ys hlen A B s.outerMap (fun y hy hyA => ?_) ℓ', ← hor, h₁, if_pos hk]
      have hyA' : y ∈ itemLegs (s.passNorm k).frame.outerReading := by
        rw [h₁, itemLegs_append]; exact List.mem_append_left _ hyA
      exact (hfresh y hyA').1 (List.mem_of_mem_head? hy)
    · rw [hoc.1 (fun h => hk (hflat.mp h)), insertCup_keep _ _ _ _ (fun y hy hyA => ?_), ← hor, if_neg hk, mul_one]
      exact (hfresh y hyA).1 (List.mem_of_mem_head? hy)

end Pass

end SymPlGH.Decision.Even.Open
