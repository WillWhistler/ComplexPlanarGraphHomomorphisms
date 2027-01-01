module

public import SymPlGH.Paper.Section14RecordReadoutDepthsBase
public import SymPlGH.Paper.Section14RecordMoveWLPClear
public import SymPlGH.Paper.Section14RecordMoveWLPHubNoEq
public import SymPlGH.Paper.Section14RecordMoveWLPClearShape
public import SymPlGH.Paper.Section14RecordMoveWLPDeadLeaf
public import SymPlGH.Paper.Section14RecordMoveWLPResidual
public import SymPlGH.Paper.Section14RecordMoveWBOneTerm
public import SymPlGH.Paper.Section14RecordMoveShadedLeafApplies
public import SymPlGH.Paper.Section14OpenUnmarkedWLPWith
public import SymPlGH.Paper.Section14OpenUnmarkedBL
public import SymPlGH.Paper.Section14OpenUnmarkedPlace

/-!
# The unshaded doubled leaf on records: the assembly (Lemma 14.11, Lemma 14.23)

The record operation `wlpOp` of the unshaded doubled leaf at a dart `d` clears the vertex of the hub (`wlpClear`),
makes the move for the term the record determines (`wlpStep`), drops the stretches of a leaf with no tree left
(`wlpDead`), and brings the trees to normal form.

* `wlpLeafAt_of_applies`: the configuration of the unshaded doubled leaf on the dart code of a record is a doubled
  leaf of the state it describes, in a white face, whose hub has a further dart;
* `wlpOneTermWith`: for one term of the expansion of the petal and a datum of the term, the cleaned state after the
  term keeps the invariant and the value;
* `wlpOp_moveSpec`: from the clearing (`WLPClearSpec`), the term on records (`WLPTermSpec`) and the normal form of
  the trees (`NormRecSpec`), `wlpOp` is a move of the run at an unshaded doubled leaf.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

/-- **The unshaded doubled leaf on records**: the clearing of the hub, the move for the term with the stretches of a
leaf with no tree left dropped, and the normal form. -/
def wlpOp {K : RecordKit} {Kt' : OpenKit} {letters' : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
    (ops : KitFormOps K Kt' letters' bank Gen) (lk : LeafEmission) (normRec : Record → Record) (r : Record) (d : ℕ) :
    Option Record :=
  if (wlpClear r d).wlpResidual d then (wlpResidualOp ops lk normRec (wlpClear r d) d).map normRec
  else ((wlpStep ops lk (wlpClear r d) d).map (wlpDead (wlpClear r d) d)).map normRec

/-! ## The configuration on the state -/

section Translate

variable {Kt : OpenKit} {K : RecordKit} {r : Record} {nm : Naming} {Dt : Type} [Fintype Dt] [DecidableEq Dt]
  {e : Dt ≃ Fin r.graph.count} {st : OState Dt}

/-- The iterates of an involution at a point are the point and its image. -/
theorem iterate_of_invol (f : ℕ → ℕ) (a : ℕ) (h : f (f a) = a) : ∀ k, f^[k] a = a ∨ f^[k] a = f a
  | 0 => .inl rfl
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    rcases iterate_of_invol f a h k with e | e <;> rw [e]
    · exact .inr rfl
    · exact .inl h

/-- A vertex of degree at most two has at most two darts on its cycle. -/
theorem cycle_two_le (c : DartCode) (a : ℕ) (h : c.L (c.L a) = a) :
    ((List.range c.count).filter fun i => decide (c.SameCycle c.L a i)).length ≤ 2 := by
  have hsub : ∀ i ∈ (List.range c.count).filter (fun i => decide (c.SameCycle c.L a i)), i ∈ ({a, c.L a} : Finset ℕ) := by
    intro i hi
    simp only [List.mem_filter, decide_eq_true_eq] at hi
    obtain ⟨-, hs⟩ := hi
    unfold DartCode.SameCycle at hs
    obtain ⟨k, -, hk⟩ := List.any_eq_true.mp hs
    have hk' : c.L^[k] a = i := by simpa using hk
    rcases iterate_of_invol c.L a h k with e | e <;> rw [e] at hk' <;> simp [← hk']
  have hnd : ((List.range c.count).filter fun i => decide (c.SameCycle c.L a i)).Nodup := List.nodup_range.filter _
  rw [← List.toFinset_card_of_nodup hnd]
  calc _ ≤ ({a, c.L a} : Finset ℕ).card := Finset.card_le_card fun i hi => hsub i (List.mem_toFinset.mp hi)
    _ ≤ 2 := Finset.card_le_two

/-- **The configuration of the unshaded doubled leaf on the record is a doubled leaf of the state** it describes, at
the dart numbered `d`, in a white face, with a hub of degree more than two. -/
theorem wlpLeafAt_of_applies (hd : DenotesE Kt K r nm e st) {d : ℕ} (ha : Applies r .unshadedLeaf d) :
    ∃ y, LeafAt st.S st.OuterP (fun _ => False) y ∧ st.C.faceColour y = false ∧ (e y).val = d ∧
      st.S.left (st.S.left (st.S.right y)) ≠ st.S.right y := by
  have hout' := outerP_iff hd
  obtain ⟨hlt, hLL, hLne, hLR, hout, hsh, hfour⟩ := ha
  obtain ⟨-, ⟨hL, hR, -, hC, -⟩, -⟩ := hd
  have hinj : ∀ a b : Dt, (e a).val = (e b).val → a = b := fun a b h => e.injective (Fin.ext h)
  let y := e.symm ⟨d, hlt⟩
  have hy : (e y).val = d := by simp [y]
  have eL : ∀ z, (e (st.S.left z)).val = r.graph.L (e z) := hL
  have eR : ∀ z, (e (st.S.right z)).val = r.graph.R (e z) := hR
  have h₁ : st.S.left y ≠ y := fun h => hLne (by rw [← hy, ← eL, h])
  have h₂ : st.S.left (st.S.left y) = y := hinj _ _ (by rw [eL, eL, hy, hLL])
  refine ⟨y, ⟨⟨h₁.symm, rfl, h₂⟩, id, hinj _ _ (by rw [eL, eR, eR, eL, hy, hLR]), fun h => hout ?_⟩, ?_, hy, ?_⟩
  · rw [← hy]; exact (hout' y).1 h
  · rw [hC, hy]; exact hsh
  · intro h
    have h' : r.graph.L (r.graph.L (r.graph.R d)) = r.graph.R d := by
      rw [← hy, ← eR, ← eL, ← eL, h]
    have := cycle_two_le r.graph (r.graph.R d) h'
    omega

end Translate

/-! ## One term on the state -/

section OneTerm

variable (Kt : OpenKit) (letters : List ℕ) (decs : Bool → List ℕ)
  (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ) (vac : Letter → ℕ → ℂ)

/-- **The unshaded doubled leaf for one term with a given datum, with the cleaned state** (Lemma 14.11): for a
one-term expansion of the map of the petal of the lift, read from the cut just before the stack of `P_i`, and a datum
`x` of the term, the state after the term, stripped and cleaned, keeps the invariant and the value. -/
theorem wlpOneTermWith (laws : KitLaws Kt letters decs) {bank : Bool → Letter → Prop}
    {GenMap : Word → Word → (List ℕ → List ℕ → ℂ) → Prop} (wl : WhiteLaws Kt decs PM bank vac GenMap)
    {Dt : Type} [Fintype Dt] [DecidableEq Dt] (st : OState Dt) (ds : List Dt) (c d : Dt) (τ : NFTerm)
    (hu : UInv Kt letters decs PM st) (hp : st.pieces = [.face ds]) (spot : LiftSpot st ds c)
    (h : WLPAt (st.liftAt c) d)
    (hτ : NFExpansion Kt.dim Kt.q Kt.pass bank vac GenMap
      (WordNode.dualWord (SymPlGH.Decision.Even.Open.stackWord ((st.liftAt c).wlpPs d)) ++
        intervalWord Kt ((st.liftAt c).wlpInterval d))
      (fun l => ((st.liftAt c).wlpPetal d).R
        (l.drop (WordNode.dualWord (SymPlGH.Decision.Even.Open.stackWord ((st.liftAt c).wlpPs d))).length ++
        l.take (WordNode.dualWord (SymPlGH.Decision.Even.Open.stackWord ((st.liftAt c).wlpPs d))).length)) [τ])
    (x : (List ℕ → List ℕ → ℂ) × (List ℕ → ℂ) × Word × ℂ × (ℕ → List ℕ → ℂ) × List CTree × List ℕ)
    (hx : LeafTermOK Kt decs PM vac (((st.liftAt c).wlpNorm d).lpS ((st.liftAt c).wlpPlan d Kt))
      ((st.liftAt c).wlpNorm d).ltr ((st.liftAt c).wlpNorm d).legs ((st.liftAt c).wlpPlan d Kt).y'
      (WordNode.dualWord (SymPlGH.Decision.Even.Open.stackWord ((st.liftAt c).wlpPlan d Kt).ps) ++
        intervalWord Kt (((st.liftAt c).wlpNorm d).lpInterval ((st.liftAt c).wlpPlan d Kt))) τ x) :
    UInv Kt letters decs PM ((((st.liftAt c).wlpUNextWith d Kt vac h τ x).strip).clean₃ Kt) ∧
      uvalue Kt st = uvalue Kt ((((st.liftAt c).wlpUNextWith d Kt vac h τ x).strip).clean₃ Kt) := by
  obtain ⟨hX, -, hv⟩ := wlpOneTermWith_clean laws wl st ds c d τ hu hp spot h hτ x hx
  obtain ⟨hU, hV⟩ := uinv_clean₃_of_dropGhosts laws hX
  refine ⟨hU, ?_⟩
  unfold uvalue
  rw [hV 0 0]
  exact hv

end OneTerm

/-! ## The move -/

section Move

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} (D : FramedProductData P R)
  (K : RecordKit) (Kt : OpenKit) (letters : List ℕ) (decs : Bool → List ℕ)
  (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ) (vac : Letter → ℕ → ℂ)

/-- **The unshaded doubled leaf for one term on records** (Lemma 14.11, Lemma 14.23). Let the record `r₁` (after the
clearing) describe, with the enumeration `e`, the cleaned cleared state of the lift, keep the invariants between the
stages with its forms sound, have the cleared shape at `i = e d` (`LeafShape`) with the cleared tree of the hub split
and its further legs without equality tensors at their roots, each carrying a leaf, and let `λ` bound its tree leaves and
readout leaves, and `4λ` its crossings. Then the move `wlpStep` applies, and the record after it describes, with some naming and enumeration,
a clean state with the unmarked invariant and the value of `st` (the state after the term of the emission of the
record); it keeps the invariants between the stages and the sound forms, and writes at most `termProgramBound λ`
program nodes (three for each crossing it adds counted in) with five more for every dart, and `termExprBound λ`
expression nodes with six more for every dart. -/
def WLPTermSpec (clean : ∀ {E : Type} [Fintype E] [DecidableEq E], OState E → OState E)
    {Kt' : OpenKit} {bk : Bool → ℕ → Prop} {Gen : NVal → Prop}
    (ops : KitFormOps K Kt' letters bk Gen) (lk : LeafEmission) : Prop :=
  ∀ {Dt : Type} [Fintype Dt] [DecidableEq Dt] (st : OState Dt) (r₁ : Record) (nm : Naming)
    (e : Dt ≃ Fin r₁.graph.count) (ds : List Dt) (c d : Dt) (lam : ℕ),
    KitLaws Kt letters decs →
    UInv Kt letters decs PM st → st.Clean → st.pieces = [.face ds] → LiftSpot st ds c →
    OpenInv Kt letters decs PM (st.liftAt c) →
    WLPAt (st.liftAt c) d →
    DenotesE Kt K r₁ nm e (clean ((st.liftAt c).wlpClear d)) → StageInv K letters r₁ → r₁.FormsSound K Kt →
    LeafShape r₁ (e d).val → r₁.wlpResidual (e d).val = false →
    (∃ U cz th, hubSplit (r₁.vertexTreeAt (r₁.graph.leafR₂ (e d).val)) = some (U, cz, th)) →
    (∀ U cz th, hubSplit (r₁.vertexTreeAt (r₁.graph.leafR₂ (e d).val)) = some (U, cz, th) →
      th.NoEquality ∧ (0 < th.leaves ∨ th = .nil)) →
    r₁.treeLeaves ≤ lam → r₁.treeReadouts ≤ lam → r₁.treeCrossings ≤ 4 * lam →
    ∃ r', (wlpStep ops lk r₁ (e d).val).map (wlpDead r₁ (e d).val) = some r' ∧
      ∃ (E : Type) (_ : Fintype E) (_ : DecidableEq E) (Z : OState E) (nm' : Naming)
        (e' : E ≃ Fin r'.graph.count),
        DenotesE Kt K r' nm' e' Z ∧ UInv Kt letters decs PM Z ∧ Z.Clean ∧ uvalue Kt st = uvalue Kt Z ∧
        StageInv K letters r' ∧ r'.FormsSound K Kt ∧
        r'.programNodes + 3 * r'.treeCrossings ≤
          r₁.programNodes + 3 * r₁.treeCrossings + termProgramBound lam + 5 * r₁.graph.count ∧
        r'.exprNodes ≤ r₁.exprNodes + termExprBound lam + 6 * r₁.graph.count

/-- **The unshaded doubled leaf on records in the residual configuration** (Lemma 14.11 with Lemma 14.23): when the
face beyond the leg of `P_z` is the outer face with two darts, the subdivision, the move and the contraction
(`wlpResidualOp`) followed by the normal form of the trees are a move of the run at an unshaded doubled leaf. -/
def WLPResidualSpec {Kt' : OpenKit} {bk : Bool → ℕ → Prop} {Gen : NVal → Prop}
    (ops : KitFormOps K Kt' letters bk Gen) (lk : LeafEmission) (normRec : Record → Record) : Prop :=
  ∀ (x : Input D) (r : Record) (d : ℕ), Holds D K Kt letters decs PM x r → Applies r .unshadedLeaf d →
    (wlpClear r d).wlpResidual d = true →
    match (wlpResidualOp ops lk normRec (wlpClear r d) d).map normRec with
    | none => value D x = 0
    | some r' => Holds D K Kt letters decs PM x r' ∧ r'.q + MoveKind.unshadedLeaf.delta = r.q ∧
        r'.graph.count + 4 = r.graph.count ∧
        r'.programNodes ≤ r.programNodes + 83 * gsize D x + 32 ∧
        r'.exprNodes ≤ r.exprNodes + 7 * (36 * gsize D x + 20) ∧
        r'.treeReadouts ≤ r.treeReadouts + 1 ∧ 2 * (r'.treeCorners + r'.vertexTrees.length) = r'.graph.count

/-- **The unshaded doubled leaf on records** (Lemma 14.11 with Lemma 14.23): from the clearing, the term on records
and the normal form of the trees, the record operation `wlpOp` is a move of the run at an unshaded doubled leaf. -/
theorem wlpOp_moveSpec {Kt' : OpenKit} {bk : Bool → ℕ → Prop} {Gen : NVal → Prop}
    (ops : KitFormOps K Kt' letters bk Gen) (lk : LeafEmission) (normRec : Record → Record)
    (hclear : WLPClearSpec Kt K letters decs PM (fun s => (s.strip).clean₃ Kt))
    (hterm : WLPTermSpec K Kt letters decs PM (fun s => (s.strip).clean₃ Kt) ops lk)
    (hnorm : NormRecSpec Kt K letters decs PM normRec)
    (hres : WLPResidualSpec D K Kt letters decs PM ops lk normRec)
    (laws : KitLaws Kt letters decs)
    (hdep : MoveSpecDepths D K Kt letters decs PM .unshadedLeaf (wlpOp ops lk normRec)) :
    MoveSpec D K Kt letters decs PM .unshadedLeaf (wlpOp ops lk normRec) := by
  intro x r d hH hA
  have hD' := hdep x r d hH hA
  by_cases hR : (wlpClear r d).wlpResidual d = true
  · have h₀ := hres x r d hH hA hR
    simp only [wlpOp, hR, ite_true]
    exact h₀
  have hR' : (wlpClear r d).wlpResidual d = false := by simpa using hR
  obtain ⟨hrun, -, hleaves, hcnt, hcnt4, hkq, hn, hcr, hrd, nm, Dt, _, _, st, hden, hu, hcl, hon, hfs, hval⟩ := hH
  obtain ⟨e, hde⟩ := hden.exists_e
  obtain ⟨y, hmove, hwhite, hy, hhub⟩ := wlpLeafAt_of_applies hde hA
  obtain ⟨ds, hp⟩ : ∃ ds, st.pieces = [.face ds] :=
    hu.pieces_face.resolve_right fun ⟨_, hE⟩ => IsEmpty.false y
  obtain ⟨c, spot, hcy⟩ := exists_spot_leaf hu hp hmove (.inr hhub)
  have hoi := OState.openInv_liftAt hu hp spot
  have hwl : WLPAt (st.liftAt c) y := ⟨spot.leafAt hu hmove hcy, hwhite⟩
  -- the clearing
  obtain ⟨nm₁, e₁, hd₁, he₁, hs₁, hfs₁, hg₁, hq₁, hc₁, hr₁, hv₁, hl₁, hsh₁, hsp₁, hp₁, hx₁, hX₁⟩ :=
    hclear st r nm e ds c y laws hde hu hcl hrun hon hfs hp spot hoi hwl
  have he₁y : (e₁ y).val = (e y).val := he₁ y
  -- the term
  have hsh₁' : LeafShape (wlpClear r (e y).val) (e₁ y).val := by rw [he₁y]; exact hsh₁
  have hsp₁' : ∃ U cz th, hubSplit ((wlpClear r (e y).val).vertexTreeAt
      ((wlpClear r (e y).val).graph.leafR₂ (e₁ y).val)) = some (U, cz, th) := by rw [he₁y]; exact hsp₁
  have htail₁ : ∀ U cz th, hubSplit ((wlpClear r (e y).val).vertexTreeAt
      ((wlpClear r (e y).val).graph.leafR₂ (e₁ y).val)) = some (U, cz, th) →
      th.NoEquality ∧ (0 < th.leaves ∨ th = .nil) := by
    rw [he₁y]
    intro U cz th hs
    exact ⟨wlpClear_hubSplit_noEquality hrun.normal _ _ hs, wlpClear_hubRest hrun.normal.1 U cz th hs⟩
  have hl₁' : (wlpClear r (e y).val).treeLeaves ≤ r.treeLeaves := le_of_eq hl₁
  have hr₁' : (wlpClear r (e y).val).treeReadouts ≤ r.treeLeaves := by rw [hr₁]; have := Record.treeLeaves_eq r; omega
  have hX₁' : (wlpClear r (e y).val).treeCrossings ≤ 4 * r.treeLeaves := by
    have := Record.treeCrossings_le hrun.normal; omega
  obtain ⟨r', hstep, E₂, _, _, Z, nm₂, e₂, hd₂, hu₂, hZc, hval₂, hs₂, hfs₂, hp₂, hx₂⟩ :=
    hterm st (wlpClear r (e y).val) nm₁ e₁ ds c y r.treeLeaves laws hu hcl hp spot hoi hwl hd₁ hs₁ hfs₁ hsh₁'
      (by rw [he₁y, hy]; exact hR') hsp₁' htail₁ hl₁' hr₁' hX₁'
  rw [he₁y] at hstep
  obtain ⟨hl₂, hcnt₂, hq₂, hcv₂⟩ := wlpDeadStep_counts hs₁ hstep hsh₁
  have hro₂ := wlpDeadStep_treeReadouts_le hs₁ hstep hsh₁
  -- the normal form
  obtain ⟨nm₃, e₃, hd₃, hrun₃, hon₃, hfs₃, hg₃, hq₃, hc₃, hr₃, hv₃, hl₃, hp₃, hx₃⟩ :=
    hnorm _ _ nm₂ e₂ hd₂ hu₂ hZc.1 hs₂ hfs₂
  have hcount : (wlpClear r (e y).val).graph.count = r.graph.count := by rw [hg₁]
  have hD₃ := hD' (normRec r') (by
    simp only [wlpOp, ← hy, (show (wlpClear r (e y).val).wlpResidual (e y).val = false by rw [hy]; exact hR'),
      Bool.false_eq_true, ite_false, hstep, Option.map_some])
  simp only [wlpOp, ← hy, (show (wlpClear r (e y).val).wlpResidual (e y).val = false by rw [hy]; exact hR'),
    Bool.false_eq_true, ite_false, hstep, Option.map_some]
  refine ⟨⟨hrun₃, hD₃, ?_, ?_, ?_, hkq, hn, ?_, ?_, nm₃, _, inferInstance, inferInstance, _, hd₃.denotes, hu₂,
    hZc, hon₃, hfs₃, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := Record.treeLeaves_eq r; omega
  · rw [hg₃]; omega
  · rw [hg₃, hq₃, hq₂, hq₁]; omega
  · rw [hg₃, hc₃, hv₃]
    exact hcv₂ (by rw [hc₁, hv₁, hg₁]; exact hcr)
  · rw [hg₃, hr₃]
    have := Record.treeLeaves_eq r
    omega
  · rw [hval, hval₂, hq₃, hq₂, hq₁]
  · simp only [MoveKind.delta]; rw [hq₃, hq₂, hq₁]; rfl
  · rw [hg₃]; omega
  · have hlg := Record.treeLeaves_le_gsize hcr hcnt hrd
    have hsb := stage_bounds r.treeLeaves r.graph.count (gsize D x) (by unfold gsize; omega) (by unfold gsize; omega)
      (by unfold gsize; omega)
    have := Record.treeCrossings_le hrun.normal
    rw [hcount] at hp₂
    simp only [clearProgramBound] at hsb
    omega
  · have hlg := Record.treeLeaves_le_gsize hcr hcnt hrd
    have hsb := stage_bounds r.treeLeaves r.graph.count (gsize D x) (by unfold gsize; omega) (by unfold gsize; omega)
      (by unfold gsize; omega)
    rw [hcount] at hx₂
    have h₂ : normExprBound r'.treeLeaves ≤ normExprBound r.treeLeaves := by
      unfold normExprBound; omega
    simp only [clearExprBound] at hsb
    simp only [clearVertexExprBound] at hx₁
    omega
  · omega
  · rw [hg₃, hc₃, hv₃]
    exact hcv₂ (by rw [hc₁, hv₁, hg₁]; exact hcr)

end Move

end SymPlGH.Paper.Section14Record
