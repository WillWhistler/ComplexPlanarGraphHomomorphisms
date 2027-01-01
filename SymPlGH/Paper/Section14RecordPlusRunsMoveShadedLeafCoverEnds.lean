module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafCoverFaces
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafExpSteps
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafExpBox
public import SymPlGH.Paper.Section14RecordPlusRunsFormStepsAt
public import SymPlGH.Paper.Section14RecordMoveShadedLeafPipeline

/-!
# Contents of the shaded doubled leaf that end in a rotation or a closing (proof of Lemma 14.23)

A rotation ends on identities on its ports, and so does a closing on the ports left after it; so the expansion of a
rotated or closed node reads the ports of its target items by identity leaves (`Record.portsOut_of_rotate`,
`Record.portsOut_of_close`), and so does a regrouped box (`Record.portsOut_of_regroup`). A node with its form whose
node has this property in every well-typed record extending it (`SLPortsEnd`) arises from any node by one rotation
by the letters of an item, by one closing, and so by a nonempty list of rotations, of closings of items against their
duals, or of closings of removed crossings.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-! ## Expansions reading their ports by identity leaves -/

theorem portsOut_capPorts_nil {ws : WordProgram} (ps : List (ℕ × Bool)) : PortsOut Cat ws (Cat.capPorts ws ps) [] := by
  intro o
  refine ⟨?_, fun L w R hW => absurd hW.symm (by simp)⟩
  show ((runTgt (Cat.plusProgram ws) (Cat.capPorts ws ps) o).map Prod.fst).length = _
  rw [runTgt_capPorts]
  rfl

/-- **A rotation reads its ports by identity leaves.** -/
theorem portsOut_rotE {ws : WordProgram} (x : CExpr P.R.signature) (Y C : List (ℕ × Bool)) :
    PortsOut Cat ws (Cat.rotE ws x Y C) (C ++ Y) := by
  have h := (portsOut_capPorts_nil (Cat := Cat) (ws := ws) Y).tensor (portsOut_idPorts (Cat := Cat) (ws := ws) (C ++ Y))
  rw [List.nil_append] at h
  exact (h.comp _).comp _

theorem ports_append_sl (ws : WordProgram) (a b : List Item) : Cat.ports ws (a ++ b) = Cat.ports ws a ++ Cat.ports ws b := by
  simp [PlusCatalogue.ports]

section Nodes

variable {R : Record} (hT : R.WellTyped K)
include hT

/-- **A rotated node reads the ports of its target items by identity leaves.** -/
theorem Record.portsOut_of_rotate {j a n : ℕ} (he : R.exprs[j]? = some (.rotate a n)) {x : CExpr P.R.signature}
    {t : List Item} (hx : Record.ExpAt Cat K R j x t) : PortsOut Cat R.program x (Cat.ports R.program t) := by
  obtain ⟨hj, hej⟩ := List.getElem?_eq_some_iff.mp he
  have hl := hx.2
  rw [exprLegs_eq K R j hj, hej] at hl
  simp only [ENode.legs] at hl
  by_cases ha : a < j
  · rw [ite_eq_left ha] at hl
    obtain ⟨la, hla, hl'⟩ := Option.bind_eq_some_iff.mp hl
    have hs : la.1 = [] := by
      by_contra hne; rw [if_neg hne] at hl'; cases hl'
    have hla' : R.exprLegs K a = some ([], la.2) := by rw [hla, ← hs]
    have hp := hx.1
    unfold Record.plusAt at hp
    rw [PlusCatalogue.plusFrom_rotate Cat R.program (Cat.legTag R.program) K (R.exprLegs K) R.exprs hj hej ha] at hp
    obtain ⟨y, hy, -⟩ := Option.bind_eq_some_iff.mp hp
    obtain ⟨cY, cC, -, hlj, hpj⟩ := plusAt_rotate Cat K hT he ha hy hla'
    rw [hx.1] at hpj
    rw [hx.2] at hlj
    cases hpj
    have et : t = cC ++ cY := by
      have := Option.some.inj hlj; simp only [Prod.mk.injEq] at this; exact this.2
    rw [et, ports_append_sl]
    exact portsOut_rotE _ _ _
  · rw [ite_eq_right ha] at hl; cases hl

/-- **A closed node reads the ports of its target items by identity leaves.** -/
theorem Record.portsOut_of_close {j a n p : ℕ} (he : R.exprs[j]? = some (.close a n p)) {x : CExpr P.R.signature}
    {t : List Item} (hx : Record.ExpAt Cat K R j x t) : PortsOut Cat R.program x (Cat.ports R.program t) := by
  obtain ⟨hj, hej⟩ := List.getElem?_eq_some_iff.mp he
  have hl := hx.2
  rw [exprLegs_eq K R j hj, hej] at hl
  simp only [ENode.legs] at hl
  by_cases ha : a < j
  · rw [ite_eq_left ha] at hl
    obtain ⟨la, hla, hl'⟩ := Option.bind_eq_some_iff.mp hl
    obtain ⟨c, -, hl''⟩ := Option.bind_eq_some_iff.mp hl'
    obtain ⟨dd, -, hl'''⟩ := Option.bind_eq_some_iff.mp hl''
    have hs : la.1 = [] := by
      split at hl''' <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hl'''
      exact hl'''.1
    have hla' : R.exprLegs K a = some ([], la.2) := by rw [hla, ← hs]
    have hp := hx.1
    unfold Record.plusAt at hp
    have hpa : ∃ y, Record.plusAt Cat (Cat.legTag R.program) K R a = some y := by
      cases hya : Record.plusAt Cat (Cat.legTag R.program) K R a with
      | some y => exact ⟨y, rfl⟩
      | none =>
        exfalso
        have hp' := hx.1
        rw [plusAt_eq Cat (Cat.legTag R.program) K R j hj, hej] at hp'
        simp only [PlusCatalogue.nodePlus, ha, ↓reduceIte, hya] at hp'
        simp at hp'
    obtain ⟨y, hy⟩ := hpa
    obtain ⟨c₁, c₂, d₁, d₂, -, -, -, hlj, hpj⟩ := plusAt_close Cat K hT he ha hy hla'
    rw [hx.1] at hpj
    rw [hx.2] at hlj
    cases hpj
    have et : t = c₁ ++ d₂ := by
      have := Option.some.inj hlj; simp only [Prod.mk.injEq] at this; exact this.2
    rw [et, ports_append_sl]
    exact portsOut_close _ _ _ _
  · rw [ite_eq_right ha] at hl; cases hl

end Nodes

/-! ## Nodes with forms ending on identities -/

/-- **A node with its form whose node reads the ports of its target items by identity leaves** in every well-typed
record that extends it. -/
def SLPortsEnd (Cat : PlusCatalogue P) (K : RecordKit) (rf : Record × BVForm) : Prop :=
  ∀ R : Record, rf.1.Extends R → R.WellTyped K → ∀ x t, Record.ExpAt Cat K R rf.2.node x t →
    PortsOut Cat R.program x (Cat.ports R.program t)

section Steps

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

theorem slRotItem_getElem (x : ℕ × Bool) (rf : Record × BVForm) :
    (slRotItem ops x rf).1.exprs[(slRotItem ops x rf).2.node]? =
      some (.rotate rf.2.node ((slNearNode rf.1.program x.1 x.2).2.word (slNearNode rf.1.program x.1 x.2).1).length) := by
  set r₁ : Record := { rf.1 with program := (slNearNode rf.1.program x.1 x.2).2 } with hr₁
  have e₁ : rotateNodes ops r₁ rf.2 (slNearNode rf.1.program x.1 x.2).1
      (r₁.program.word (slNearNode rf.1.program x.1 x.2).1).length =
      [rotSideNode ops true (r₁.program.word (slNearNode rf.1.program x.1 x.2).1) _ rf.2.right,
        rotSideNode ops false (r₁.program.word (slNearNode rf.1.program x.1 x.2).1) _ rf.2.left,
        .rotMap r₁.exprs.length (r₁.exprs.length + 1) rf.2.map _,
        .scalar (ops.rotConst rf.2.right rf.2.left (r₁.program.word (slNearNode rf.1.program x.1 x.2).1))
          (r₁.exprs.length + 2)] ++
        .rotate rf.2.node (r₁.program.word (slNearNode rf.1.program x.1 x.2).1).length :: [] := rfl
  show (r₁.pushExprs (rotateNodes ops r₁ rf.2 (slNearNode rf.1.program x.1 x.2).1
    (r₁.program.word (slNearNode rf.1.program x.1 x.2).1).length)).exprs[r₁.exprs.length + 4]? = _
  rw [e₁]
  exact pushExprs_getElem?_mid r₁ _ _ []

/-- **A rotation by the letters of one item ends on identities.** -/
theorem SLPortsEnd.rotItem (x : ℕ × Bool) (rf : Record × BVForm) : SLPortsEnd Cat K (slRotItem ops x rf) :=
  fun _ hR hT _ _ hx => Record.portsOut_of_rotate hT (hR.getElem?_mg (slRotItem_getElem ops x rf)) hx

/-- **A closing ends on identities.** -/
theorem SLPortsEnd.close (i p : ℕ) (rf : Record × BVForm) : SLPortsEnd Cat K (closeStep i p rf) := by
  have he : (closeStep i p rf).1.exprs[(closeStep i p rf).2.node]? = some (.close rf.2.node i p) :=
    pushExprs_getElem? rf.1 [.close rf.2.map i p, .close rf.2.node i p] 1 _ rfl
  exact fun _ hR hT _ _ hx => Record.portsOut_of_close hT (hR.getElem?_mg he) hx

/-- **A nonempty list of rotations ends on identities.** -/
theorem SLPortsEnd.rotItems : ∀ (l : List (ℕ × Bool)) (rf : Record × BVForm), l ≠ [] →
    SLPortsEnd Cat K (slRotItems ops l rf)
  | [], _, h => absurd rfl h
  | [x], rf, _ => SLPortsEnd.rotItem ops x rf
  | x :: y :: ys, rf, _ => SLPortsEnd.rotItems (y :: ys) (slRotItem ops x rf) (List.cons_ne_nil _ _)

/-- **A nonempty list of closings of items against their duals ends on identities.** -/
theorem SLPortsEnd.closeItems (i₀ : ℕ) : ∀ (l : List (ℕ × Bool)) (rf : Record × BVForm), l ≠ [] →
    SLPortsEnd Cat K (slCloseItems i₀ l rf)
  | [], _, h => absurd rfl h
  | [x], rf, _ => SLPortsEnd.close _ _ _
  | x :: y :: ys, rf, _ => by
    simp only [slCloseItems]
    exact SLPortsEnd.closeItems i₀ (y :: ys) _ (List.cons_ne_nil _ _)

/-- **A nonempty list of closings of removed crossings ends on identities.** -/
theorem SLPortsEnd.stubCloses : ∀ (cs : List (ℕ × ℕ × Bool)) (its : List RItem) (rf : Record × BVForm), cs ≠ [] →
    SLPortsEnd Cat K ((slStubCloses cs its rf).1, (slStubCloses cs its rf).2.1)
  | [], _, _, h => absurd rfl h
  | [(key, p, inv)], its, rf, _ => by
    simp only [slStubCloses]
    exact SLPortsEnd.close _ _ _
  | (key, p, inv) :: c :: cs, its, rf, _ => by
    simp only [slStubCloses]
    exact SLPortsEnd.stubCloses (c :: cs) _ _ (List.cons_ne_nil _ _)

/-- **The retirement of a closed tree with a nonempty block ends on identities.** -/
theorem SLPortsEnd.retire (scale : ℕ → ℕ) (s : Bool) (t t₀ : RTree) (N : ℕ) (stubs : List (ℕ × ℕ × Bool))
    (V : List (ℕ × Bool)) (nX : ℕ) (cf : Option (List (ℕ × Bool))) (rf : Record × BVForm) (hV : V ≠ []) :
    SLPortsEnd Cat K (slRetire ops scale s t t₀ N stubs V nX cf rf) := by
  unfold slRetire
  refine SLPortsEnd.closeItems _ _ _ ?_
  intro h
  apply hV
  have h1 := congrArg List.length h
  rw [List.length_map, slRegroupNodes_fst_length] at h1
  exact List.length_eq_zero_iff.mp h1

end Steps

end SymPlGH.Paper.Section14Record
