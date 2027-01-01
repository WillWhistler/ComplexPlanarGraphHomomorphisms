module

public import SymPlGH.Paper.Section14RecordMoveShadedLeafSetup
public import SymPlGH.Paper.Section14RecordMoveShadedLeaf
public import SymPlGH.Paper.Section14RecordMoveWLPDarts

/-!
# The darts after the shaded doubled leaf (Lemma 14.9(b), proof of Lemma 14.23)

The darts that survive the deletion of a doubled leaf at the tip `y` (`LeafAt.cut`) are enumerated by the dart code
`ubCode` of the record after the move, each at the rank of its old number among the survivors (`ubCode_leaf_cut`):
the code keeps the darts that the cut keeps, and its rotation, the first kept dart along the rotation, is the rotation
after the cut, which bridges the gap of the leaf at the hub.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Source SymPlGH.Decision.Even.Open

section Enum

variable {Dt : Type} [Fintype Dt] [DecidableEq Dt] {S : SymPlGH.Source.PermutationSystem Dt}
  {C : S.CheckerboardColouring} {c : DartCode} (e : Dt ≃ Fin c.count)
  (hL : ∀ x, (e (S.left x)).val = c.left.getD (e x) 0) (hR : ∀ x, (e (S.right x)).val = c.right.getD (e x) 0)

include hL hR in
/-- **The darts the code keeps at a doubled leaf are those the cut keeps.** -/
theorem ubKeep_leaf_iff {outer marked : Dt → Prop} {y : Dt} (move : LeafAt S outer marked y) (x : Dt) :
    (∃ z, (move.cut C).flag z = x) ↔ ubKeep c (e y) (e x) = true := by
  rw [leafKeep_iff e hL hR move]
  have hl : ∀ z, c.L (e z) = (e (S.left z)).val := fun z => (hL z).symm
  have hr : ∀ z, c.R (e z) = (e (S.right z)).val := fun z => (hR z).symm
  have hF : c.F (e y) = (e (S.right (S.left y))).val := by
    show c.L (c.R (e y)) = _
    rw [hr, hl, move.2.2.1]
  have hRF : c.R (c.F (e y)) = (e (S.left y)).val := by
    rw [hF, hr, C.pairInvolutive]
  have hLd : c.L (e y) = (e (S.left y)).val := hl y
  have hRLd : c.R (c.L (e y)) = (e (S.right (S.left y))).val := by rw [hLd, hr]
  unfold ubKeep DartCode.leafKeep DartCode.leafGone
  rw [hRF, hF, hRLd, hLd]
  simp only [Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not]
  tauto

include hL hR in
/-- **The rotation of the code after a doubled leaf** at a surviving dart is the rotation after the cut. -/
theorem firstKept_leaf {outer marked : Dt → Prop} {y : Dt} (move : LeafAt S outer marked y) (z : (move.cut C).Dart) :
    firstKept (ubKeep c (e y)) c.L c.count (e ((move.cut C).flag z)) = (e ((move.cut C).flag ((move.cut C).map.left z))).val := by
  have hl : ∀ w, c.L (e w) = (e (S.left w)).val := fun w => (hL w).symm
  have keepI := ubKeep_leaf_iff e hL hR move (C := C)
  have hkz : ∀ w : (move.cut C).Dart, ubKeep c (e y) (e ((move.cut C).flag w)) = true := fun w =>
    (keepI _).1 ⟨w, rfl⟩
  have hcut := fun w => LeafAt.cut_flag_iff C move w
  set x := (move.cut C).flag z with hx
  have hxk := (hcut x).1 ⟨z, rfl⟩
  have hnk : ∀ w, (w = y ∨ w = S.left y ∨ w = S.right y ∨ w = S.right (S.left y)) →
      ubKeep c (e y) (e w) = false := by
    intro w hw
    by_contra h
    have h' : ubKeep c (e y) (e w) = true := by simpa using h
    obtain ⟨h₁, h₂, h₃, h₄⟩ := (hcut w).1 ((keepI w).2 h')
    rcases hw with rfl | rfl | rfl | rfl <;> tauto
  have sh : ∀ w, C.shore (S.right w) = !C.shore w := C.shoreAcrossEdge
  have sv : ∀ w, C.shore (S.left w) = C.shore w := C.shoreAtVertex
  have neS : ∀ a b : Dt, C.shore a ≠ C.shore b → a ≠ b := fun a b h h' => h (h' ▸ rfl)
  have hyL : S.left (S.left y) = y := move.1.second_to_first
  have hLR : S.left (S.right y) = S.right (S.left y) := move.2.2.1
  have hyne : y ≠ S.left y := move.1.distinct
  have nb : ∀ b : Bool, b ≠ !b := fun b => by cases b <;> decide
  have d4 : 3 ≤ c.count + 1 := by
    have h1 : (e y).val ≠ (e (S.left y)).val := fun h => hyne (e.injective (Fin.ext h))
    have := (e y).isLt
    have := (e (S.left y)).isLt
    omega
  have hkeep : ∀ w, w ≠ y → w ≠ S.left y → w ≠ S.right y → w ≠ S.right (S.left y) → ubKeep c (e y) (e w) = true :=
    fun w h₁ h₂ h₃ h₄ => (keepI w).1 ((hcut w).2 ⟨h₁, h₂, h₃, h₄⟩)
  rw [LeafAt.cut_left C move]
  obtain ⟨hx₁, hx₂, hx₃, hx₄⟩ := hxk
  by_cases hc : S.left x = S.right y
  · rw [if_pos hc]
    set w := S.left (S.right (S.left y)) with hw
    have hw₁ : w ≠ y := neS _ _ (by simp only [hw, sv, sh]; cases C.shore y <;> decide)
    have hw₂ : w ≠ S.left y := neS _ _ (by simp only [hw, sv, sh]; cases C.shore y <;> decide)
    have hw₄ : w ≠ S.right (S.left y) := by
      intro h
      have h' : S.left (S.right (S.left y)) = S.left (S.right y) := by rw [← hw, h, hLR]
      exact hyne (C.pairInvolutive.injective (S.left.injective h')).symm
    have hw₃ : w ≠ S.right y := by
      intro h
      apply hx₄
      apply S.left.injective
      rw [hc, ← h]
    rw [firstKept_eq (ubKeep c (e y)) c.L c.count (e x) 3 (by norm_num) d4 ?_ ?_]
    · show c.L (c.L (c.L (e x))) = _
      rw [hl, hl, hl, hc, hLR]
    · show ubKeep c (e y) (c.L (c.L (c.L (e x)))) = true
      rw [hl, hl, hl, hc, hLR]
      exact hkeep w hw₁ hw₂ hw₃ hw₄
    · intro m hm0 hm3
      interval_cases m
      · show ubKeep c (e y) (c.L (e x)) = false
        rw [hl, hc]
        exact hnk _ (by tauto)
      · show ubKeep c (e y) (c.L (c.L (e x))) = false
        rw [hl, hl, hc, hLR]
        exact hnk _ (by tauto)
  · rw [if_neg hc]
    rw [firstKept_eq (ubKeep c (e y)) c.L c.count (e x) 1 (by norm_num) (by omega) ?_ ?_]
    · show c.L (e x) = _
      rw [hl]
    · show ubKeep c (e y) (c.L (e x)) = true
      rw [hl]
      refine hkeep _ ?_ ?_ hc ?_
      · intro h; apply hx₂; apply S.left.injective; rw [h, hyL]
      · intro h; exact hx₁ (S.left.injective h)
      · intro h; apply hx₃; apply S.left.injective; rw [h, hLR]
    · intro m hm0 hm1; omega

include hL hR in
/-- **The survivors of a doubled leaf are enumerated by `ubCode`**, each at the rank of its old number. -/
theorem ubCode_leaf_cut (hs : ∀ x, C.shore x = c.shore.getD (e x) false)
    (hf : ∀ x, C.faceColour x = c.shaded.getD (e x) false) {outer marked : Dt → Prop} {y : Dt}
    (move : LeafAt S outer marked y) :
    ∃ e' : (move.cut C).Dart ≃ Fin (ubCode c (e y)).count,
      (∀ z, (e' z).val = rankBelow (ubKeep c (e y)) (e ((move.cut C).flag z))) ∧
      (∀ z, (e' ((move.cut C).map.left z)).val = (ubCode c (e y)).left.getD (e' z) 0) ∧
      (∀ z, (e' ((move.cut C).map.right z)).val = (ubCode c (e y)).right.getD (e' z) 0) ∧
      (∀ z, (move.cut C).colouring.shore z = (ubCode c (e y)).shore.getD (e' z) false) ∧
      (∀ z, (move.cut C).colouring.faceColour z = (ubCode c (e y)).shaded.getD (e' z) false) := by
  set K := move.cut C
  obtain ⟨e₀, he₀⟩ := DartCode.restrict_enum c e K.flag (ubKeep c (e y)) (firstKept (ubKeep c (e y)) c.L c.count)
    c.R (ubKeep_leaf_iff e hL hR move)
  let e' : K.Dart ≃ Fin (ubCode c (e y)).count := e₀
  have he' : ∀ z, (e' z).val = rankBelow (ubKeep c (e y)) (e (K.flag z)) := he₀
  have keep : ∀ z, ubKeep c (e y) (e (K.flag z)) = true := fun z => (ubKeep_leaf_iff e hL hR move _).1 ⟨z, rfl⟩
  have hr : ∀ z, c.R (e z) = (e (S.right z)).val := fun z => (hR z).symm
  have gd := fun z => DartCode.restrict_getD c (ubKeep c (e y)) (firstKept (ubKeep c (e y)) c.L c.count) c.R
    (e (K.flag z)).isLt (keep z)
  refine ⟨e', he', fun z => ?_, fun z => ?_, fun z => ?_, fun z => ?_⟩
  · rw [he', he', show (ubCode c (e y)).left = (c.restrict (ubKeep c (e y))
      (firstKept (ubKeep c (e y)) c.L c.count) c.R).left from rfl, (gd z).1, firstKept_leaf e hL hR move z]
  · rw [he', he', show (ubCode c (e y)).right = (c.restrict (ubKeep c (e y))
      (firstKept (ubKeep c (e y)) c.L c.count) c.R).right from rfl, (gd z).2.1, K.mate, hr]
  · rw [he', show (ubCode c (e y)).shore = (c.restrict (ubKeep c (e y))
      (firstKept (ubKeep c (e y)) c.L c.count) c.R).shore from rfl, (gd z).2.2.1, K.shore, hs]
  · rw [he', show (ubCode c (e y)).shaded = (c.restrict (ubKeep c (e y))
      (firstKept (ubKeep c (e y)) c.L c.count) c.R).shaded from rfl, (gd z).2.2.2, K.faceColour, hf]

include hL hR in
/-- `ubCode_leaf_cut` at a number of the tip. -/
theorem ubCode_leaf_cut' (hs : ∀ x, C.shore x = c.shore.getD (e x) false)
    (hf : ∀ x, C.faceColour x = c.shaded.getD (e x) false) {outer marked : Dt → Prop} {y : Dt}
    (move : LeafAt S outer marked y) {n : ℕ} (hn : (e y).val = n) :
    ∃ e' : (move.cut C).Dart ≃ Fin (ubCode c n).count,
      (∀ z, (e' z).val = rankBelow (ubKeep c n) (e ((move.cut C).flag z))) ∧
      (∀ z, (e' ((move.cut C).map.left z)).val = (ubCode c n).left.getD (e' z) 0) ∧
      (∀ z, (e' ((move.cut C).map.right z)).val = (ubCode c n).right.getD (e' z) 0) ∧
      (∀ z, (move.cut C).colouring.shore z = (ubCode c n).shore.getD (e' z) false) ∧
      (∀ z, (move.cut C).colouring.faceColour z = (ubCode c n).shaded.getD (e' z) false) ∧
      (∀ x : Dt, (∃ z, (move.cut C).flag z = x) ↔ ubKeep c n (e x) = true) := by
  subst hn
  obtain ⟨e', h1, h2, h3, h4, h5⟩ := ubCode_leaf_cut e hL hR hs hf move
  exact ⟨e', h1, h2, h3, h4, h5, ubKeep_leaf_iff e hL hR move⟩

end Enum

section Case

open SymPlGH.NativeOwner SymPlGH.Record.Direct

variable {Kt : OpenKit} {D : Type} [Fintype D] [DecidableEq D] {st : OState D} {c y : D}

/-- **The normalized lifted state keeps the map, the colouring and the corner names**, and the tip of its doubled
leaf is the tip of the state. -/
theorem SLCase.Valid.base {k : SLCase D} (h : SLCase.Valid Kt st c y k) :
    k.S₀.S = st.S ∧ (∀ x, k.S₀.C.shore x = st.C.shore x) ∧ (∀ x, k.S₀.C.faceColour x = st.C.faceColour x) ∧
      k.S₀.cname = st.cname ∧ k.S₀.blU k.pl k.s = y := by
  cases h <;> exact ⟨rfl, fun _ => rfl, fun _ => rfl, rfl, by assumption⟩

/-- **The state after the shaded doubled leaf keeps the map, the colouring and the corner names of the library's
state.** -/
theorem SLCase.final_kept (k : SLCase D) :
    (k.final Kt).S = (k.next Kt).S ∧ (∀ z, (k.final Kt).C.shore z = (k.next Kt).C.shore z) ∧
      (∀ z, (k.final Kt).C.faceColour z = (k.next Kt).C.faceColour z) ∧ (k.final Kt).cname = (k.next Kt).cname := by
  obtain ⟨hS, -, -, hc, -, -, hsh, hco⟩ := clean₃_kept Kt (k.next Kt).strip
  exact ⟨hS, hsh, hco, hc⟩

/-- **The darts after the shaded doubled leaf are enumerated by `ubCode`**, each numbered by the rank of its old
number. -/
theorem SLCase.Valid.darts {K : RecordKit} {r : Record} {nm : Naming} {e : D ≃ Fin r.graph.count}
    {k : SLCase D} (h : SLCase.Valid Kt st c y k) (hde : DenotesE Kt K r nm e st) :
    ∃ e' : k.Dart ≃ Fin (ubCode r.graph (e y)).count,
      (∀ z, (e' z).val = rankBelow (ubKeep r.graph (e y)) (e ((k.move₁.cut k.S₀.C).flag z))) ∧
      (∀ z, (e' ((k.final Kt).S.left z)).val = (ubCode r.graph (e y)).left.getD (e' z) 0) ∧
      (∀ z, (e' ((k.final Kt).S.right z)).val = (ubCode r.graph (e y)).right.getD (e' z) 0) ∧
      (∀ z, (k.final Kt).C.shore z = (ubCode r.graph (e y)).shore.getD (e' z) false) ∧
      (∀ z, (k.final Kt).C.faceColour z = (ubCode r.graph (e y)).shaded.getD (e' z) false) ∧
      (∀ z, (k.final Kt).black z = true →
        (k.final Kt).cname z = (ubCode r.graph (e y)).cornerNames.getD (e' z) 0) := by
  obtain ⟨hSf, hshf, hcof, hcnf⟩ := SLCase.final_kept (Kt := Kt) k
  obtain ⟨hS₀, hsh₀, hco₀, hcn₀, hu₀⟩ := SLCase.Valid.base h
  obtain ⟨-, ⟨hL, hR, hS, hC, hN, -⟩, -⟩ := hde
  cases h with
  | lx pl he fresh move₁ dat => ?_
  | lxo pl he fresh move₁ dat w L hWo => ?_
  | ly pl he fresh move₁ dat => ?_
  | lyo pl he fresh move₁ dat w L hWo => ?_
  | lyd pl he fresh move₁ dat => ?_
  all_goals
    obtain ⟨e', h1, h2, h3, h4, h5, h6⟩ := ubCode_leaf_cut' (C := ((st.liftAt c).blNorm y _).C) e hL hR hS hC move₁
      (n := (e y).val) (by rw [he])
    refine ⟨e', h1, fun z => ?_, fun z => ?_, fun z => ?_, fun z => ?_, fun z hb => ?_⟩
    · rw [hSf]; exact h2 z
    · rw [hSf]; exact h3 z
    · rw [hshf]; exact h4 z
    · rw [hcof]; exact h5 z
    · have hb' : st.black ((move₁.cut _).flag z) = true := by
        have e1 : (SLCase.final Kt _).black z = (SLCase.next Kt _).black z := by
          unfold OState.black; rw [hcof, hSf]
        rw [e1] at hb
        exact (OState.onCut_black _ (move₁.cut _) _ z).symm.trans hb
      rw [hcnf]
      exact DartCode.restrict_cut_cornerNames (move₁.cut _) r.graph e (ubKeep r.graph (e y))
        h6 _ e' h1 (fun x => st.black x = true) st.cname hN z hb'

end Case

end SymPlGH.Paper.Section14Record
