module

public import SymPlGH.Paper.Section14RecordMoveWLPClearAt
public import SymPlGH.Paper.Section14RecordLiftCanonDenotes
public import SymPlGH.Paper.Section14OpenUnmarkedCleanIter

/-!
# The record cleared at an unshaded doubled leaf describes the cleaned cleared lift (proof of Lemma 14.11)

The record of a clean unmarked state describes the canonical cleaned state of its lift; the clearing at the doubled
leaf is a clearing at the vertex of the corner `P_x` (`lift_clearAt`), so the record cleared at `P_x` describes the
canonical cleaned state of the cleared lift (`clearVertex_canon`); its roots are safe, so its cleaning after a move is
the removal of its ghosts, which is similar to the canonical cleaned state (`wlpClear_denotesE`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked
open SymPlGH.Decision.Even (PlaneMaps)

variable {Dt : Type} [Fintype Dt] [DecidableEq Dt]
  {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ} {st : OState Dt}
  {ds : List Dt} {c d : Dt}

/-- **The record cleared at the corner `P_x` describes the cleaned cleared lift.** -/
theorem wlpClear_denotesE (laws : KitLaws Kt letters decs) (hu : UInv Kt letters decs PM st) (hcl : st.Clean)
    (hp : st.pieces = [.face ds]) (spot : LiftSpot st ds c) (hoi : OpenInv Kt letters decs PM (st.liftAt c))
    (h : WLPAt (st.liftAt c) d) {K : RecordKit} {r : Record} {nm : Naming} {e : Dt ≃ Fin r.graph.count}
    (hD : DenotesE Kt K r nm e st) (hI : StageInv K letters r) (hK : K.DetachedLocal)
    (hitm : ∀ it ∈ r.allItems, it ∈ r.rtrees.flatMap RTree.ritems) :
    ∃ nm' : Naming, DenotesE Kt K (r.clearVertex (e ((st.liftAt c).S.right ((st.liftAt c).S.left d))).val) nm'
      (clearEnum r (e ((st.liftAt c).S.right ((st.liftAt c).S.left d))).val e)
      ((((st.liftAt c).wlpClear d).strip).clean₃ Kt) := by
  set Xl := st.liftAt c with hXl
  have hD' : DenotesE Kt K r nm e (Xl.canon Kt) := denotesE_canon_liftAt hu hcl hp spot hD
  have P := lift_clearAt laws hu hcl spot hoi h
  have hp' : Xl.pieces = [.face ds] := hp
  obtain ⟨nm', hDc⟩ := clearVertex_canon P hoi.inv hp' hoi.supply hD' hI hK hitm
  have eY : (((Xl.reroot (rootAt (Xl.S.right (Xl.S.left d)))).bigonRootNext (Xl.S.right (Xl.S.left d))
      (Xl.wlpDsH d) (Xl.wlpRecH d).2 (freshBlock (Xl.reroot (rootAt (Xl.S.right (Xl.S.left d)))).ltr
        (Xl.reroot (rootAt (Xl.S.right (Xl.S.left d)))).rootBareAvoid)).graftOutNext (Xl.S.right (Xl.S.left d))
      (Xl.wlpDsH d) (Xl.wlpParts d).1 ((Xl.wlpParts d).2.1 :: (Xl.wlpParts d).2.2)) = Xl.wlpClear d := by
    unfold OState.wlpClear OState.wlpStage₂
    rw [wlpRooted_eq]
  rw [eY] at hDc
  obtain ⟨hY, -, hbase, -⟩ := h.wlpClear_spec laws hoi
  have hpY : (Xl.wlpClear d).pieces = [.face ds] := by
    rw [← eY]; exact hp'
  have huY : UInv Kt letters decs PM (Xl.wlpClear d).strip := OState.uinv_strip hY.inv hY.supply hpY
  have hsafe := wlpClear_strip_rootSafe laws hoi h (liftAt_rootSafe hu hcl spot)
  rw [clean₃_eq_dropGhosts Kt hsafe]
  exact ⟨nm', hDc.of_similar (clean_similar_canon huY hpY).symm⟩

end SymPlGH.Paper.Section14Record
