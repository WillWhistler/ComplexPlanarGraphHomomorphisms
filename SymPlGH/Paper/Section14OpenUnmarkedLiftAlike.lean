module

public import SymPlGH.Paper.Section14OpenUnmarkedLiftValue
public import SymPlGH.Paper.Section14RecordCleanLeglessDenotes
public import SymPlGH.Paper.Section14RecordMoveM2Picks
public import SymPlGH.Paper.Section14OpenUnmarkedCleanDrop

/-!
# The lift of an unmarked state with its marks made trivial is alike to the state (Lemma 14.23)

The lift of an unmarked state at a spot of its outer face, with its marks made trivial (`OState.strip`), reads the
outer map of the state on its outer reading (`LiftSpot.strip_outerMap_legs`); its root trees clean to the root trees
of the state and its white corners hold the contents of the state's, when these hold no marks. So it is alike to the
state up to cleaning (`cleanAlike_strip_liftAt`), and a record describes the state exactly when it describes the
lift with its marks made trivial (`denotesE_strip_liftAt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Paper.Section14OpenUnmarked
open SymPlGH.Decision.Even (PlaneMaps)

variable {D : Type} [Fintype D] [DecidableEq D]

section Lift

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ} {st : OState D}
  (hu : UInv Kt letters decs PM st) {ds : List D} (hp : st.pieces = [.face ds]) {c : D}
  (spot : LiftSpot st ds c)

include hu hp spot in
/-- **The lift with its marks made trivial reads the outer map** of the state on its outer reading. -/
theorem LiftSpot.strip_outerMap_legs (ℓ : ℕ → ℕ) :
    (st.liftAt c).strip.outerMap ((itemLegs (st.liftAt c).strip.frame.outerReading).map ℓ) =
      st.outerMap ((itemLegs st.frame.outerReading).map ℓ) := by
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
  have e₁ := OState.strip_outerReading_legs (st := st.liftAt c) hp
  have e₂ := OState.outerReading_legs (st := st) hp
  change (st.liftAt c).stripMap _ = st.outerMap _
  rw [e₁, e₂]
  have hsm : (st.liftAt c).stripMap = rotMap (st.liftAt c).outerMap
      (legShift (((st.liftAt c).deco.reading ds).filter notMark)
        ((((st.liftAt c).deco.reading ds).filter notMark).idxOf (Sum.inr markOne) + 1))
      (legShift ((st.liftAt c).deco.reading ds)
        (((st.liftAt c).deco.reading ds).idxOf (Sum.inr markOne) + 1)) := by
    unfold OState.stripMap
    rw [show (st.liftAt c).pieces = [.face ds] from hp]
  have hlm : (st.liftAt c).outerMap = rotMap st.outerMap
      (legShift ((st.liftAt c).deco.reading ds)
        (((st.liftAt c).deco.reading ds).idxOf (Sum.inr markOne) + 1))
      (legShift (st.deco.reading ds) ((st.deco.reading ds).idxOf (Sum.inr markOne) + 1)) := by
    show st.liftMap c = _
    unfold OState.liftMap
    rw [hp]
    rfl
  rw [hsm, hfil, hleq]
  have hb := legShift_le (st.deco.reading ds) ((st.deco.reading ds).idxOf (Sum.inr markOne) + 1)
  have ha := legShift_le ((st.liftAt c).deco.reading ds)
    (((st.liftAt c).deco.reading ds).idxOf (Sum.inr markOne) + 1)
  rw [hleq] at ha
  rw [rotMap_apply _ _ hb, hlm, rotMap_apply _ _ ha]

end Lift

end SymPlGH.Decision.Even.Open

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Paper.Section14OpenUnmarked

variable {D : Type} [Fintype D] [DecidableEq D]
  {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}
  {st : OState D} {ds : List D} {c : D}

/-- **The lift of an unmarked state with its marks made trivial is alike to the state** up to cleaning, when the
white corners of the state hold no marks. -/
theorem cleanAlike_strip_liftAt (hu : UInv Kt letters decs PM st) (hp : st.pieces = [.face ds])
    (spot : LiftSpot st ds c) (hseg : ∀ y, ∀ x ∈ st.seg y, notMark x = true) :
    CleanAlike st (st.liftAt c).strip := by
  have hsg : (st.liftAt c).strip.seg = st.seg := by
    funext y
    show ((st.liftSeg c) y).filter notMark = st.seg y
    unfold OState.liftSeg
    by_cases hy : y = c
    · subst hy
      rw [Function.update_self, List.filter_cons_of_neg (by simp [notMark]),
        List.filter_cons_of_neg (by simp [notMark]), List.filter_eq_self.mpr (hseg y)]
    · rw [Function.update_of_ne hy, List.filter_eq_self.mpr (hseg y)]
  have hdeco : (st.liftAt c).strip.deco = st.deco := by
    simp only [OState.deco, Deco.mk.injEq]
    exact ⟨rfl, rfl, rfl, hsg, rfl⟩
  have hout : (st.liftAt c).strip.frame.outerReading = st.frame.outerReading := by
    show Frame.outerReading ⟨(st.liftAt c).strip.deco, _, _, _, st.pieces, _, _, _, _⟩ =
      Frame.outerReading ⟨st.deco, _, _, _, st.pieces, _, _, _, _⟩
    rw [hdeco]
    rfl
  have hnd : (itemLegs st.frame.outerReading).Nodup := by
    rw [OState.outerReading_legs hp]
    exact (uinv_reading_legs_nodup hu (L := ds) (List.mem_append_right _ (by rw [hp]; simp [facePieces]))) |> List.nodup_rotate.mpr
  have hbl : st.black (st.S.left c) = true := by
    have h₁ := st.C.colour_at_next_vertex (st.S.left c)
    have h₂ := spot.white
    unfold OState.black at h₂ ⊢
    rw [h₁, h₂]; rfl
  obtain ⟨hc₁, hc₂⟩ := hu.cname_mark (st.S.left c) hbl
  refine ⟨rfl, fun _ => rfl, fun _ => rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, hsg, rfl, hout, fun l hl => ?_⟩
  · show List.Forall₂ _ st.verts ((st.verts.map fun v => if c ∈ v.ds then (⟨v.root, v.ds, st.liftTree v c⟩ : VRec D)
      else v).map fun v => (⟨v.root, v.ds, CTree.stripMarks v.tree⟩ : VRec D))
    rw [List.map_map]
    refine List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr fun v hv => ?_)
    have n₁ : markOne ∉ v.tree.leaves := fun h => uinv_leaf_ne_mark hu hv h (Or.inl rfl) rfl
    have n₂ : markTwo ∉ v.tree.leaves := fun h => uinv_leaf_ne_mark hu hv h (Or.inr rfl) rfl
    by_cases hcv : c ∈ v.ds
    · refine ⟨by simp [hcv], by simp [hcv], ?_⟩
      simpa [hcv] using OState.lifted_clean st v c n₁ n₂ hc₁ hc₂ true
    · refine ⟨by simp [hcv], by simp [hcv], ?_⟩
      simpa [hcv] using OState.lifted_clean st v c n₁ n₂ hc₁ hc₂ false
  · have h₁ := spot.strip_outerMap_legs hu hp fun n => l.getD ((itemLegs st.frame.outerReading).idxOf n) 0
    rw [hout, map_getD_idxOf_legs hnd hl] at h₁
    exact h₁

/-- **A record describes an unmarked state exactly when it describes its lift with the marks made trivial**, when
the white corners of the state hold no marks. -/
theorem denotesE_strip_liftAt {K : RecordKit} {r : Record} {nm : Naming} {e : D ≃ Fin r.graph.count}
    (hu : UInv Kt letters decs PM st) (hp : st.pieces = [.face ds]) (spot : LiftSpot st ds c)
    (hseg : ∀ y, ∀ x ∈ st.seg y, notMark x = true) :
    DenotesE Kt K r nm e st ↔ DenotesE Kt K r nm e (st.liftAt c).strip :=
  ⟨fun h => h.of_cleanAlike (cleanAlike_strip_liftAt hu hp spot hseg),
    fun h => h.of_cleanAlike (cleanAlike_strip_liftAt hu hp spot hseg).symm⟩

end SymPlGH.Paper.Section14Record
