module

public import SymPlGH.Paper.Section14RecordProgramRunSize
public import SymPlGH.Paper.Section14RecordEntranceFormsSound

/-!
# The width and the fixed scalars of the entrance with forms (Lemma 14.21, proof of Lemma 14.23)

The record of `D₀` with the base-vector forms of its contents has width at least `|G|`: its dart code lists the
`2|E|` darts and it has a tree for each of the `|V|` vertices (`entranceWithForms_gsize_le_width`). Its fixed scalars
are the scalars of the weights and of the edges taken out at the entrance and the scalars of the rotations and of the
gather maps of the kit, so they lie below every bound of these (`entranceWithForms_scalars`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Record SymPlGH SymPlGH.Source SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open SymPlGH.Complexity SymPlGH.Complexity.Structured

theorem Record.pushExprs_shape (r : Record) : ∀ es : List ENode,
    (r.pushExprs es).graph = r.graph ∧ (r.pushExprs es).vertexTrees = r.vertexTrees
  | [] => ⟨rfl, rfl⟩
  | e :: es => Record.pushExprs_shape (r.pushExpr e) es

/-! ## Invariants kept by the steps of the entrance with forms -/

/-- **An invariant of records kept by the steps of the entrance with forms**: kept by appending nodes that satisfy
`N`; every node that is not a fixed scalar satisfies `N`, and so does a fixed scalar of an allowed index. -/
structure StepInv (Q : Record → Prop) (N : ENode → Prop) (A : ℕ → Prop) : Prop where
  push : ∀ r es, Q r → (∀ e ∈ es, N e) → Q (r.pushExprs es)
  plain : ∀ e, (∀ c a, e ≠ .scalar c a) → N e
  scalar : ∀ c a, A c → N (.scalar c a)

section Entrance

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R}
variable (C : EntranceCodes) (x : Input D) (wt : PublicExteriorSite (seedGraph x) → ℕ)
variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (B : EntranceBoxData) (banks : List ℕ)

variable {Q : Record → Prop} {N : ENode → Prop} {A : ℕ → Prop} (hI : StepInv Q N A)

include hI

theorem StepInv.plainPush {r : Record} {es : List ENode} (h : Q r) (hes : ∀ e ∈ es, ∀ c a, e ≠ .scalar c a) :
    Q (r.pushExprs es) :=
  hI.push r es h fun e he => hI.plain e (hes e he)

theorem boxStep_inv (base₀ : ℕ) (Rw Lw : Option ℕ) (tag t : ℕ) (g : List ℕ) (r : Record) (h : Q r) :
    Q (boxStep banks base₀ Rw Lw tag t g r).1 :=
  hI.plainPush h (by simp)

theorem cupStep_inv (p : ℕ) (r : Record) (h : Q r) : Q (cupStep p r).1 := hI.plainPush h (by simp)

theorem closeStep_inv (i p : ℕ) (rf : Record × BVForm) (h : Q rf.1) : Q (closeStep i p rf).1 :=
  hI.plainPush h (by simp)

theorem scalarStep_inv (c : ℕ) (hc : A c) (rf : Record × BVForm) (h : Q rf.1) : Q (scalarStep c rf).1 := by
  refine hI.push _ _ h fun e he => ?_
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl <;> exact hI.scalar _ _ hc

theorem rotStep_inv (hr : ∀ R L Q, A (ops.rotConst R L Q)) (p k : ℕ) (rf : Record × BVForm) (h : Q rf.1) :
    Q (rotStep ops p k rf).1 := by
  refine hI.push _ _ h fun e he => ?_
  simp only [rotateNodes, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl
  · exact hI.plain _ (by cases rf.2.right <;> simp [rotSideNode])
  · exact hI.plain _ (by cases rf.2.left <;> simp [rotSideNode])
  · exact hI.plain _ (by simp)
  · exact hI.scalar _ _ (hr _ _ _)
  · exact hI.plain _ (by simp)

theorem juxtStep_inv (hg : ∀ R₁ L₁ R₂ L₂, A (ops.gatherConst R₁ L₁ R₂ L₂)) (base₀ : ℕ) (f₁ : BVForm)
    (rf : Record × BVForm) (h : Q rf.1) : Q (juxtStep banks base₀ ops f₁ rf).1 := by
  unfold juxtStep
  simp only
  refine hI.push _ _ ?_ fun e he => ?_
  · exact hI.push rf.1 [_] h fun e he => hI.plain e (by simp at he; subst he; simp)
  · simp only [juxtNodes, List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact hI.plain _ (by simp)
    · exact hI.plain _ (by simp)
    · exact hI.scalar _ _ (hg _ _ _ _)
    · exact hI.plain _ (by simp)

variable (hr : ∀ R L Q, A (ops.rotConst R L Q)) (hg : ∀ R₁ L₁ R₂ L₂, A (ops.gatherConst R₁ L₁ R₂ L₂))

include hr hg in
theorem sectorStep_inv (s : Bool) (key m' o k : ℕ) (r : Record) (h : Q r) :
    Q (sectorStep C x wt ops B banks s key m' o k r).1 := by
  unfold sectorStep
  split_ifs
  · exact boxStep_inv banks hI _ _ _ _ _ _ r h
  · exact cupStep_inv hI _ r h
  · exact rotStep_inv ops hI hr _ _ _ (boxStep_inv banks hI _ _ _ _ _ _ r h)
  · refine closeStep_inv hI _ _ _ (juxtStep_inv ops banks hI hg _ _ _ ?_)
    refine boxStep_inv banks hI _ _ _ _ _ _ _ ?_
    exact rotStep_inv ops hI hr _ _ _ (boxStep_inv banks hI _ _ _ _ _ _ r h)

include hr hg in
theorem pairStepForms_inv (dR dL : Fin (board D x).dartCount) (r : Record) (h : Q r) :
    Q (pairStep C x wt ops B banks dR dL r).1 := by
  unfold pairStep dartStep
  simp only
  refine closeStep_inv hI _ _ _ (juxtStep_inv ops banks hI hg _ _ _ ?_)
  refine sectorStep_inv C x wt ops B banks hI hr hg _ _ _ _ _ _ ?_
  refine rotStep_inv ops hI hr _ _ _ (closeStep_inv hI _ _ _ (juxtStep_inv ops banks hI hg _ _ _ ?_))
  refine sectorStep_inv C x wt ops B banks hI hr hg _ _ _ _ _ _ ?_
  exact rotStep_inv ops hI hr _ _ _ (boxStep_inv banks hI _ _ _ _ _ _ r h)

include hr hg in
theorem pairsRest_inv : ∀ (l : List (Fin (board D x).dartCount)) (rf : Record × BVForm),
    Q rf.1 → Q (pairsRest C x wt ops B banks l rf).1
  | dR :: dL :: l, rf, h => by
      rw [pairsRest]
      exact pairsRest_inv l _ (juxtStep_inv ops banks hI hg _ _ _
        (pairStepForms_inv C x wt ops B banks hI hr hg dR dL rf.1 h))
  | [], _, h => by simpa [pairsRest] using h
  | [_], _, h => by simpa [pairsRest] using h

include hr hg in
theorem faceStep_inv (d : Fin (board D x).dartCount) (r : Record) (h : Q r) :
    Q (faceStep C x wt ops B banks d r).1 := by
  unfold faceStep
  split
  · exact pairsRest_inv C x wt ops B banks hI hr hg _ _ (pairStepForms_inv C x wt ops B banks hI hr hg _ _ r h)
  · exact boxStep_inv banks hI _ _ _ _ _ _ r h

theorem scalarsStep_inv : ∀ (cs : List ℕ), (∀ c ∈ cs, A c) → ∀ rf : Record × BVForm,
    Q rf.1 → Q (scalarsStep cs rf).1
  | [], _, rf, h => h
  | c :: cs, hc, rf, h => by
      unfold scalarsStep
      rw [List.foldl_cons]
      exact scalarsStep_inv cs (fun c' h' => hc c' (by simp [h'])) _ (scalarStep_inv hI c (hc c (by simp)) rf h)

include hr hg in
theorem facesStep_inv (hsc : ∀ c ∈ entranceScalars C x wt, A c) :
    ∀ (first : Bool) (ds : List (Fin (board D x).dartCount)) (r : Record), Q r →
      Q (facesStep C x wt ops B banks first ds r).1
  | _, [], _, h => h
  | first, d :: ds, r, h => by
      rw [facesStep]
      refine facesStep_inv hsc false ds _ ?_
      split
      · exact scalarsStep_inv hI _ hsc _ (faceStep_inv C x wt ops B banks hI hr hg d r h)
      · exact faceStep_inv C x wt ops B banks hI hr hg d r h

end Entrance

section Results

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R}
variable (C : EntranceCodes) (x : Input D) (wt : PublicExteriorSite (seedGraph x) → ℕ)
variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (B : EntranceBoxData) (banks : List ℕ)

/-- **The width of the entrance with forms is at least `|G|`.** -/
theorem entranceWithForms_gsize_le_width : gsize D x ≤ (entranceWithForms C x wt ops B banks).width := by
  have hI : StepInv (fun r => r.graph = dartCode x ∧ r.vertexTrees = (entranceAt C x wt).vertexTrees)
      (fun _ => True) (fun _ => True) :=
    ⟨fun r es h _ => ⟨(Record.pushExprs_shape r es).1.trans h.1, (Record.pushExprs_shape r es).2.trans h.2⟩,
      fun _ _ => trivial, fun _ _ _ => trivial⟩
  have h := facesStep_inv C x wt ops B banks hI (fun _ _ _ => trivial) (fun _ _ _ _ => trivial)
    (fun _ _ => trivial) true (faceStarts x) (entranceBase C x wt K banks) ⟨rfl, rfl⟩
  have hg : (entranceWithForms C x wt ops B banks).graph = dartCode x := h.1
  have hv : (entranceWithForms C x wt ops B banks).vertexTrees = (entranceAt C x wt).vertexTrees := h.2
  have hl : (entranceWithForms C x wt ops B banks).graph.left.length = 2 * edges D x := by
    rw [hg]
    simp only [dartCode, List.length_ofFn]
    exact dartCount_publicBlockFaceMap (seedGraph x)
  have hvl : (entranceWithForms C x wt ops B banks).vertexTrees.length = vertices D x := by
    rw [hv]; exact length_entrance_vertexTrees C x wt
  simp only [Record.width, DartCode.width] at *
  simp only [gsize]
  omega

/-- **The fixed scalars of the entrance with forms** lie below every bound of the scalars of the weights and of the
edges taken out at the entrance and of the scalars of the rotations and of the gather maps of the kit. -/
theorem entranceWithForms_scalars {m : ℕ} (hr : ∀ R L Q, ops.rotConst R L Q < m)
    (hg : ∀ R₁ L₁ R₂ L₂, ops.gatherConst R₁ L₁ R₂ L₂ < m) (hv : ∀ v, C.vscalar (wt v) < m) (he : C.escalar < m) :
    ∀ e ∈ (entranceWithForms C x wt ops B banks).exprs, ∀ c a, e = .scalar c a → c < m := by
  have hI : StepInv (fun r => ∀ e ∈ r.exprs, ∀ c a, e = .scalar c a → c < m)
      (fun e => ∀ c a, e = .scalar c a → c < m) (fun c => c < m) := by
    refine ⟨fun r es h hes => ?_, fun e he c a hea => absurd hea (he c a), fun c a hc c' a' h => ?_⟩
    · rw [Record.pushExprs_exprs]
      intro e he
      rcases List.mem_append.1 he with he | he
      · exact h e he
      · exact hes e he
    · simp only [ENode.scalar.injEq] at h; rw [← h.1]; exact hc
  have hsc : ∀ c ∈ entranceScalars C x wt, c < m := by
    intro c hc
    simp only [entranceScalars, List.mem_append, List.mem_map, List.mem_replicate] at hc
    rcases hc with ⟨v, -, rfl⟩ | ⟨-, rfl⟩
    · exact hv v
    · exact he
  exact facesStep_inv C x wt ops B banks hI hr hg hsc true _ _ (fun e he => by simp [entranceBase] at he)

end Results


/-! ## The run from the entrance with forms -/

section RunFromEntrance

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R}
  {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Pd : PlusData} {Cat : PlusCatalogue Pd}
  {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (C : EntranceCodes) (wt : (x : Input D) → PublicExteriorSite (seedGraph x) → ℕ)
  (ops : KitFormOps K Kt letters bank Gen) (B : EntranceBoxData) (banks : List ℕ)
  {mops : MoveKind → Record → ℕ → Option Record}

/-- **The records of the run from the entrance with forms have polynomially many bits** (Lemma 14.23), when the
entrance is written by a machine and the moves keep the records small. -/
theorem entranceWithFormsRun_size
    (hent : EntranceSpec D K Kt letters decs PM Cat fun x => entranceWithForms C x (wt x) ops B banks)
    (hm : ∀ kind, MoveSpec D K Kt letters decs PM kind (mops kind))
    (hentT : ∀ x, ExprsTgtShape (entranceWithForms C x (wt x) ops B banks).exprs)
    (hmp : ∀ kind, MoveSpecPlus Cat K D Kt letters decs PM kind (mops kind))
    (hd : ∀ kind, MoveSpecTgtShape D K Kt letters decs PM kind (mops kind))
    (hc : MovesClose D K Kt letters decs PM mops)
    (hs : ∀ kind, ∃ a, MoveSpecSize D K Kt letters decs PM kind (mops kind) a)
    (entProgram : Program (Input D) Record (InputBits D) recordData)
    (entProgram_run : ∀ x, entProgram.run x = entranceWithForms C x (wt x) ops B banks) :
    ∃ c e, ∀ x, ∀ r ∈ (recordRun D (fun x => entranceWithForms C x (wt x) ops B banks) selectMove mops x).records,
      recordData.size r ≤ c * ((InputBits D).size x + 1) ^ e :=
  recordRun_size hent hentT hm hmp hd hc hs entProgram entProgram_run fun x => entranceWithForms_gsize_le_width C x (wt x) ops B banks

/-- **The fixed scalars of the records of the run from the entrance with forms** lie below one bound, when the
moves write no fixed scalar beyond one and the entrance has its scalars below one. -/
theorem entranceWithFormsRun_scalars
    (hent : EntranceSpec D K Kt letters decs PM Cat fun x => entranceWithForms C x (wt x) ops B banks)
    (hm : ∀ kind, MoveSpec D K Kt letters decs PM kind (mops kind))
    (hentT : ∀ x, ExprsTgtShape (entranceWithForms C x (wt x) ops B banks).exprs)
    (hmp : ∀ kind, MoveSpecPlus Cat K D Kt letters decs PM kind (mops kind))
    (hd : ∀ kind, MoveSpecTgtShape D K Kt letters decs PM kind (mops kind))
    (hc : MovesClose D K Kt letters decs PM mops)
    (hs : ∀ kind, ∃ m, MoveSpecScalars D K Kt letters decs PM kind (mops kind) m)
    {m₀ : ℕ} (hr : ∀ R L Q, ops.rotConst R L Q < m₀) (hg : ∀ R₁ L₁ R₂ L₂, ops.gatherConst R₁ L₁ R₂ L₂ < m₀)
    (hv : ∀ k, C.vscalar k < m₀) (he : C.escalar < m₀) :
    ∃ M, ∀ x, ∀ r ∈ (recordRun D (fun x => entranceWithForms C x (wt x) ops B banks) selectMove mops x).records,
      ∀ e ∈ r.exprs, ∀ c a, e = .scalar c a → c < M :=
  recordRun_scalars hent hentT hm hmp hd hc hs
    ⟨m₀, fun x => entranceWithForms_scalars C x (wt x) ops B banks hr hg (fun _ => hv _) he⟩

end RunFromEntrance

end SymPlGH.Paper.Section14Record
