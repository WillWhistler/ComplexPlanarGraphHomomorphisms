module

public import SymPlGH.Paper.Section14RecordMoveShadedLeafDetached

/-!
# The record after the shaded doubled leaf, field by field (proof of Lemma 14.23)

Every step of the operation of the shaded doubled leaf extends the program by nodes appended at its end (`ProgOK`).
The record after the move (`shadedLeafOp_some`) has the dart code `ubCode`, the exponent `q - 1`, a program that
extends the program of the normal forms, and: in the final digon no trees and no stretches; otherwise the tree of the
leaf dropped, the tree of the hub replaced by its normal form, and the stretches of the surviving darts renumbered.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-- **The program of `r` extends the program `ws`**, by nodes appended at its end. -/
def ProgOK (ws : WordProgram) (r : Record) : Prop := ∃ more : WordProgram, r.program = ws ++ more

namespace ProgOK

variable {ws : WordProgram} {r : Record}

theorem self (r : Record) : ProgOK r.program r := ⟨[], by simp⟩

theorem prog (h : ProgOK ws r) (more : WordProgram) : ProgOK ws { r with program := r.program ++ more } := by
  obtain ⟨m, hm⟩ := h
  exact ⟨m ++ more, by simp [hm]⟩

theorem prog' (h : ProgOK ws r) {ws' : WordProgram} (he : ∃ more, ws' = r.program ++ more) :
    ProgOK ws { r with program := ws' } := by
  obtain ⟨m, rfl⟩ := he
  exact h.prog m

theorem push (h : ProgOK ws r) (es : List ENode) : ProgOK ws (r.pushExprs es) := by
  obtain ⟨m, hm⟩ := h
  exact ⟨m, by rw [Record.pushExprs_program, hm]⟩

end ProgOK

theorem pushAll_grow (ws : WordProgram) : ∀ l : List (ℕ × Bool), ∃ more, (pushAll ws l).2 = ws ++ more
  | [] => ⟨[], by simp [pushAll]⟩
  | x :: xs => by
    obtain ⟨m, hm⟩ := pushAll_grow ws xs
    simp only [pushAll]
    generalize (pushAll ws xs).1 = acc at hm ⊢
    rw [hm]
    cases acc <;> cases x.2 <;> simp [pushNodeS]

theorem slNearNode_grow (ws : WordProgram) (p : ℕ) (inv : Bool) : ∃ more, (slNearNode ws p inv).2 = ws ++ more := by
  unfold slNearNode; split
  · exact ⟨[], by simp⟩
  · exact ⟨_, rfl⟩

section Steps

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  {ws : WordProgram}

theorem progOK_slRotItem (ops : KitFormOps K Kt letters bank Gen) (x : ℕ × Bool) {rf : Record × BVForm}
    (h : ProgOK ws rf.1) : ProgOK ws (slRotItem ops x rf).1 := by
  unfold slRotItem
  exact (h.prog' (slNearNode_grow _ _ _)).push _

theorem progOK_slRotItems (ops : KitFormOps K Kt letters bank Gen) : ∀ (l : List (ℕ × Bool)) {rf : Record × BVForm},
    ProgOK ws rf.1 → ProgOK ws (slRotItems ops l rf).1
  | [], _, h => h
  | x :: xs, _, h => progOK_slRotItems ops xs (progOK_slRotItem ops x h)

theorem progOK_slJuxtStep (ops : KitFormOps K Kt letters bank Gen) (f₂ : BVForm) {rf : Record × BVForm}
    (h : ProgOK ws rf.1) : ProgOK ws (slJuxtStep ops f₂ rf).1 := (h.prog _).push _

theorem progOK_slBoxStep (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ) (s : Bool) (t : RTree) (N : ℕ)
    {r : Record} (h : ProgOK ws r) : ProgOK ws (slBoxStep ops scale s t N r).1 := (h.prog _).push _

theorem progOK_slBoxOf (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ) (s : Bool) (t : RTree) (N : ℕ)
    {r : Record} (h : ProgOK ws r) : ProgOK ws (slBoxOf ops scale s t N r).1 := by
  unfold slBoxOf; split
  · exact h.push _
  · exact progOK_slBoxStep ops scale s t N h

theorem progOK_closeStep (k p : ℕ) {rf : Record × BVForm} (h : ProgOK ws rf.1) : ProgOK ws (closeStep k p rf).1 :=
  h.push _

theorem progOK_cupAtStep (k p : ℕ) {rf : Record × BVForm} (h : ProgOK ws rf.1) : ProgOK ws (cupAtStep k p rf).1 :=
  h.push _

theorem progOK_slCupChain (ws₀ : WordProgram) : ∀ (cs : List (ℕ × ℕ × ℕ × Bool)) {rf : Record × BVForm},
    ProgOK ws rf.1 → ProgOK ws (slCupChain ws₀ cs rf).1
  | [], _, h => h
  | (_, k, p, inv) :: rest, rf, h => by
    simp only [slCupChain]
    exact progOK_slCupChain ws₀ rest (progOK_cupAtStep _ _ (h.prog' (slNearNode_grow _ _ _)))

theorem progOK_slStubCloses : ∀ (cs : List (ℕ × ℕ × Bool)) (its : List RItem) {rf : Record × BVForm},
    ProgOK ws rf.1 → ProgOK ws (slStubCloses cs its rf).1
  | [], _, _, h => h
  | (key, p, inv) :: rest, its, rf, h => by
    simp only [slStubCloses]
    exact progOK_slStubCloses rest _ (progOK_closeStep _ _ (h.prog' (slNearNode_grow _ _ _)))

theorem progOK_slCloseItems (i₀ : ℕ) : ∀ (l : List (ℕ × Bool)) {rf : Record × BVForm},
    ProgOK ws rf.1 → ProgOK ws (slCloseItems i₀ l rf).1
  | [], _, h => h
  | x :: xs, rf, h => by
    simp only [slCloseItems]
    exact progOK_slCloseItems i₀ xs (progOK_closeStep _ _ (h.prog' (slNearNode_grow _ _ _)))

theorem slRegroupNodes_grow : ∀ (ws₀ : WordProgram) (cs : List (ℕ × Bool)),
    ∃ more, (slRegroupNodes ws₀ cs).2 = ws₀ ++ more
  | ws₀, [] => ⟨[], by simp [slRegroupNodes]⟩
  | ws₀, x :: xs => by
    obtain ⟨m, hm⟩ := slRegroupNodes_grow (slNearNode ws₀ x.1 x.2).2 xs
    obtain ⟨m₀, hm₀⟩ := slNearNode_grow ws₀ x.1 x.2
    exact ⟨m₀ ++ m, by simp only [slRegroupNodes]; rw [hm, hm₀, List.append_assoc]⟩

theorem progOK_slRegroup (cs : List (ℕ × Bool)) {rf : Record × BVForm} (h : ProgOK ws rf.1) :
    ProgOK ws (slRegroup cs rf).1 := by
  unfold slRegroup
  split
  · exact h
  · exact (h.prog' (slRegroupNodes_grow _ _)).push _

theorem progOK_slRegroupOut (V : List (ℕ × Bool)) :
    ∀ (cf : Option (List (ℕ × Bool))) {rf : Record × BVForm}, ProgOK ws rf.1 → ProgOK ws (slRegroupOut V cf rf).1
  | none, _, h => h
  | some _, _, h => progOK_slRegroup _ h

theorem progOK_slRetire (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ) (s : Bool) (t t₀ : RTree) (N : ℕ)
    (stubs : List (ℕ × ℕ × Bool)) (V : List (ℕ × Bool)) (nX : ℕ) (cf : Option (List (ℕ × Bool)))
    {rf : Record × BVForm} (h : ProgOK ws rf.1) :
    ProgOK ws (slRetire ops scale s t t₀ N stubs V nX cf rf).1 := by
  unfold slRetire
  dsimp only
  exact progOK_slCloseItems _ _ (progOK_slRotItems ops _ (progOK_slJuxtStep ops _ (rf := (_, rf.2))
    (ProgOK.prog' (progOK_slRegroupOut V cf (progOK_slCupChain _ _ (progOK_slRegroup _
      (progOK_slBoxOf ops scale s t N h)))) (slRegroupNodes_grow _ _))))

end Steps

section Fields

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- **The record after the shaded doubled leaf.** -/
theorem shadedLeafOp_some (ops : KitFormOps K Kt letters bank Gen) (test : Bool × RTree × WordProgram → Option ℕ)
    (scale : ℕ → ℕ) {r r' : Record} {d : ℕ} (h : shadedLeafOpAt ops test scale r d = some r') :
    (∃ N, test (r.graph.slSide d, r.slLeafTree d, r.slProgram d) = some N) ∧
      r'.graph = ubCode r.graph d ∧ r'.q = r.q - 1 ∧ ProgOK (r.slProgram d) r' ∧
      ((r.graph.slFinal d = true ∧ (∃ N', test (!r.graph.slSide d, r.slHubTree d, r.slProgram d) = some N') ∧
          r'.vertexTrees = [] ∧ r'.stretches = [] ∧ ∃ root, r'.faces = [([], [], root)]) ∨
        (r.graph.slFinal d = false ∧
          r'.vertexTrees = ((r.vertexTrees.set (if r.graph.slSide d then (r.sbParts d).ix else (r.sbParts d).iy)
            ((if r.graph.slSide d then (r.sbParts d).vx else (r.sbParts d).vy).1.1, r.slHubTree d)).eraseIdx
              (if r.graph.slSide d then (r.sbParts d).iy else (r.sbParts d).ix)).map
                (fun v => (rankBelow (ubKeep r.graph d) v.1, v.2)) ∧
          r'.stretches = (r.stretches.filter fun s => ubKeep r.graph d s.1).map
            fun s => (rankBelow (ubKeep r.graph d) s.1, s.2))) := by
  have h₀ : ProgOK (r.slProgram d) ({ r with program := r.slProgram d } : Record) := ⟨[], by simp⟩
  unfold shadedLeafOpAt at h
  dsimp only at h
  split at h
  · cases h
  · rename_i N hN
    split at h
    · rename_i hfin
      split at h
      · cases h
      · rename_i N' hN'
        cases h
        refine ⟨⟨N, hN⟩, rfl, rfl, ?_, .inl ⟨hfin, ⟨N', hN'⟩, rfl, rfl, _, rfl⟩⟩
        unfold ProgOK
        dsimp only
        exact progOK_slRetire ops scale _ _ _ _ _ _ _ _
          (progOK_slRetire ops scale _ _ _ _ _ _ _ _ (progOK_slRotItems ops _ (progOK_slRotItems ops _ h₀)))
    · rename_i hfin
      cases h
      refine ⟨⟨N, hN⟩, rfl, rfl, ?_, .inr ⟨by simpa using hfin, rfl, rfl⟩⟩
      unfold ProgOK
      dsimp only
      exact progOK_slStubCloses _ _ (progOK_slRotItems ops _
        (progOK_slRetire ops scale _ _ _ _ _ _ _ _ (progOK_slRotItems ops _ (progOK_slRotItems ops _ h₀))))

end Fields

end SymPlGH.Paper.Section14Record
