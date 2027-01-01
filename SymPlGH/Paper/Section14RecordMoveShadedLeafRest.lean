module

public import SymPlGH.Paper.Section14RecordMoveShadedLeafFringes
public import SymPlGH.Paper.Section14RecordMoveM2DenotesTrees

/-!
# The other vertices after the shaded doubled leaf (Lemma 14.9(b), proof of Lemma 14.23)

The normal form of the lift for the doubled leaf re-roots only the records of the two ends of the bigon: the records
of the other vertices are the old records, lifted (`sl_rest_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt] {st : OState Dt}

/-- **The records of the normal form of the lift other than those of the two ends of the bigon at `e`**: the old
records off the two ends, lifted. -/
theorem sl_rest_eq (hu : UInv Kt letters decs PM st) (c e : Dt) :
    (st.liftAt c).bbVRest₂ e =
      (st.verts.filter fun v => !recordHas e v && !recordHas (facePerm st.S e) v).map
        fun v => if c ∈ v.ds then (⟨v.root, v.ds, st.liftTree v c⟩ : VRec Dt) else v := by
  let lv : VRec Dt → VRec Dt := fun v => if c ∈ v.ds then ⟨v.root, v.ds, st.liftTree v c⟩ else v
  let rr : VRec Dt → VRec Dt := fun v => v.reroot st.cname (bbRoots st.S e v)
  have e0 : (st.liftAt c).bbVRest₂ e =
      (((st.verts.map lv).map rr).filter fun v => !recordHas e v).filter
        fun v => !recordHas (facePerm st.S e) v := rfl
  have hlift : ∀ v : VRec Dt, ∀ y, recordHas y (lv v) = recordHas y v := by
    intro v y; simp only [lv]; split_ifs <;> rfl
  have hrr : ∀ v : VRec Dt, ∀ y, recordHas y (rr (lv v)) = recordHas y v := by
    intro v y; simp only [rr]; rw [VRec.reroot_has, hlift]
  have hfix : ∀ v ∈ st.verts, recordHas e v = false → recordHas (facePerm st.S e) v = false → rr (lv v) = lv v := by
    intro v hv hb hc
    have hb' := hlift v e
    have hc' := hlift v (facePerm st.S e)
    rw [hb] at hb'
    rw [hc] at hc'
    have nb : e ∉ (lv v).root :: (lv v).ds := by simpa [recordHas] using hb'
    have nc : facePerm st.S e ∉ (lv v).root :: (lv v).ds := by simpa [recordHas] using hc'
    have hnd : (v.root :: v.ds).Nodup := (hu.records.vertCycle (v.root, v.ds) (List.mem_map_of_mem hv)).2.1
    simp only [rr]
    unfold bbRoots
    simp only [nb, nc, ↓reduceIte]
    apply VRec.reroot_of_not_mem
    simp only [lv]
    split_ifs <;> exact (List.nodup_cons.mp hnd).1
  have key : ∀ l : List (VRec Dt), (∀ v ∈ l, v ∈ st.verts) →
      (((l.map lv).map rr).filter fun v => !recordHas e v).filter (fun v => !recordHas (facePerm st.S e) v) =
      (l.filter fun v => !recordHas e v && !recordHas (facePerm st.S e) v).map lv := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons v l ih =>
      intro hl
      have ih' := ih fun w hw => hl w (List.mem_cons_of_mem _ hw)
      have hv := hl v List.mem_cons_self
      cases hb : recordHas e v <;> cases hc : recordHas (facePerm st.S e) v <;>
        simp only [List.map_cons, List.filter_cons, hrr, hb, hc, Bool.not_true, Bool.not_false,
          Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte, ih']
      rw [hfix v hv hb hc]
  rw [e0, key st.verts fun v hv => hv]

/-- **The records of the other vertices in a case of the shaded doubled leaf** are the old records off the two ends
of the bigon, lifted. -/
theorem SLCase.Valid.restV {c y : Dt} {k : SLCase Dt} (hu : UInv Kt letters decs PM st)
    (h : SLCase.Valid Kt st c y k) :
    k.pl.restV = (st.verts.filter fun v => !recordHas (blE st.S y k.s) v &&
        !recordHas (facePerm st.S (blE st.S y k.s)) v).map
      fun v => if c ∈ v.ds then (⟨v.root, v.ds, st.liftTree v c⟩ : VRec Dt) else v := by
  rw [← sl_rest_eq hu c]
  have hv : ∀ (s : Bool) (A B : VRec Dt) (l : List (VRec Dt)), ((st.liftAt c).blNorm y s).verts = A :: B :: l →
      l = (st.liftAt c).bbVRest₂ (blE st.S y s) := by
    intro s A B l he
    have : ((st.liftAt c).blNorm y s).verts = (st.liftAt c).bbVX (blE st.S y s) :: (st.liftAt c).bbVY (blE st.S y s) ::
        (st.liftAt c).bbVRest₂ (blE st.S y s) := rfl
    rw [this] at he
    exact (List.cons.inj (List.cons.inj he).2).2.symm
  cases h with
  | lx pl he fresh move₁ dat => exact hv false _ _ _ dat.verts
  | lxo pl he fresh move₁ dat w L hWo => exact hv false _ _ _ dat.verts
  | ly pl he fresh move₁ dat => exact hv true _ _ _ dat.verts
  | lyo pl he fresh move₁ dat w L hWo => exact hv true _ _ _ dat.verts
  | lyd pl he fresh move₁ dat => exact hv true _ _ _ dat.verts

end SymPlGH.Paper.Section14Record
