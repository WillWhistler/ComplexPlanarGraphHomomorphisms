module

public import SymPlGH.Evaluation.Odd.Record.Core.CoreSupportClosed
public import SymPlGH.Evaluation.Odd.Record.Core.CoreSegmentPlaced
public import SymPlGH.Evaluation.Odd.Record.Core.CoreSegsPlace
public import SymPlGH.Even.Direct.WordTabRel
public import SymPlGH.Evaluation.Odd.Record.Row.RowPreDefs

/-!
# The segment of an island core has the facts of the fold

Lemma 14.36 at an island coefficient and Lemma 14.37, with the quotient lemma of Section 12.

The definitions of the nested fold of a core (`siteDefs` over its enlarged tree with the blocks `coreBlkL`,
`coreBlkC` and `coreBlkT`) have the facts of the fold at their start (`preFacts_coreSeg`): they denote the relations
of the visits (`denotesAt_coreSeg`, so every piece names earlier definitions and every fibre an earlier definition),
their unions are preserved (`segment_closed`) and their fibres are fibres of label congruences
(`segment_fibresCong`).

Placed in the definitions before the nodes, the segment names earlier definitions only, whatever the relations
(`coreSeg_refs`); its relations are those of the visits when the definitions before it name earlier definitions only
(`relsAt_coreSeg_of_below`, the form of `relsAt_coreSeg_of_placed` asking the references below the segment only); so
it has the facts of the fold at its place (`preFacts_coreSeg_placed`). In definitions `A ++ coreSegs l |A|` whose
first part `A` names earlier definitions only, the segment of every core has the facts of the fold at its index
(`preFacts_coreSegs_at`), the definitions naming earlier ones only (`foldRefsAt_coreSegs`), and the segments of the
cores have the facts of the fold at their start (`preFacts_coreSegs_of`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.Record.Direct (CExpr)
open SymPlGH.Evaluation.Summation (FramePiece FoldDef FoldDefs DenotesAt FibreRef FoldRel)
open SymPlGH.Core (LabelCongruence)


section Refs

variable {r : ℕ}

/-- **Definitions placed at `b` name earlier definitions only**: every piece of the definition `i` names definitions
before `b + i` and no base relation, every fibre a definition before `b + i`. -/
def FoldRefsAt (b : ℕ) (seg : FoldDefs r) : Prop :=
  (∀ i (h : i < seg.length), ∀ pc ∈ seg[i].1, pc.1 = [] ∧ ∀ j ∈ pc.2, j < b + i) ∧
    ∀ i (h : i < seg.length), ∀ ref ∈ seg[i].2, ref.1 < b + i

/-- Fold references are compatible with concatenation. -/
theorem FoldRefsAt.append {b : ℕ} {l₁ l₂ : FoldDefs r} (h₁ : FoldRefsAt b l₁) (h₂ : FoldRefsAt (b + l₁.length) l₂) :
    FoldRefsAt b (l₁ ++ l₂) := by
  refine ⟨fun i h pc hpc => ?_, fun i h ref href => ?_⟩
  · by_cases hi : i < l₁.length
    · rw [List.getElem_append_left hi] at hpc
      exact h₁.1 i hi pc hpc
    · rw [List.getElem_append_right (by omega)] at hpc
      obtain ⟨e, hj⟩ := h₂.1 (i - l₁.length) (by rw [List.length_append] at h; omega) pc hpc
      exact ⟨e, fun j hj' => by have := hj j hj'; omega⟩
  · by_cases hi : i < l₁.length
    · rw [List.getElem_append_left hi] at href
      exact h₁.2 i hi ref href
    · rw [List.getElem_append_right (by omega)] at href
      have := h₂.2 (i - l₁.length) (by rw [List.length_append] at h; omega) ref href
      omega

/-- **Blocks placed one after the other name earlier definitions only** when every block does at its index. -/
theorem foldRefsAt_placeAll {α : Type} {seg : α → ℕ → FoldDefs r} {len : α → ℕ}
    (hlen : ∀ x b, (seg x b).length = len x) :
    ∀ (l : List α) (b : ℕ), (∀ i (hi : i < l.length), FoldRefsAt (placeBase len l b i)
      (seg l[i] (placeBase len l b i))) → FoldRefsAt b (placeAll seg len l b)
  | [], b, _ => ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | x :: l, b, h => by
      rw [placeAll]
      have h₀ := h 0 (by simp)
      have e₀ : placeBase len (x :: l) b 0 = b := by simp [placeBase]
      rw [e₀] at h₀
      refine FoldRefsAt.append (by simpa using h₀) ?_
      rw [hlen]
      refine foldRefsAt_placeAll hlen l (b + len x) fun i hi => ?_
      have e₁ : placeBase len (x :: l) b (i + 1) = placeBase len l (b + len x) i := by
        simp only [placeBase, List.take_succ_cons, List.map_cons, List.sum_cons, Nat.add_assoc]
      have hi' := h (i + 1) (by simp only [List.length_cons]; omega)
      rw [e₁] at hi'
      simpa using hi'

/-- **A part with the facts of the fold at its start names earlier definitions only.** -/
theorem PreFacts.fold_refs_at {n q : ℕ} {op : Fin q → Fin q → Fin q → Fin q} {dom : (Fin n → Fin q) → Prop}
    {lab : ℕ → (Fin n → Fin q) → Fin r} {pre : FoldDefs r} {b : ℕ} {seg : FoldDefs r}
    (h : PreFacts op dom lab pre b seg) : FoldRefsAt b seg :=
  ⟨h.refs, h.fibreEarlier⟩

/-- **The fibres of the readings name earlier definitions only.** -/
theorem foldRefsAt_fibreDefs {A : Type} (code : A → Fin r) (rds : List (ℕ × List A)) :
    FoldRefsAt 0 (fibreDefs code rds) :=
  ⟨fun i h pc hpc => by simpa using SymPlGH.Record.Direct.fibreDefs_refs code rds i h pc hpc,
    fun i h ref href => by simpa using SymPlGH.Record.Direct.fibreDefs_fibreEarlier code rds i h ref href⟩

end Refs

section Segment

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] {readers : Fin n → ℕ} {d : ℕ}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))} {N q r₀ : ℕ}
  (Wk : CoreWalk R S H d mv (Fin N → Fin q)) (Ev : CoreEval Wk M hsize Λ val)
  (ok : H → Fin M.blocks → Prop) (D : (Fin N → Fin q) → Prop)
  (localL stripL leafL : ℕ → Bool) {nC : ℕ}
  (oc : CoreVisit.Of Wk → Fin M.blocks → Fin nC → (Fin N → Fin q) → Prop) (carries : Fin S.coupons → Bool)
  (lab : ℕ → (Fin N → Fin q) → Fin r₀)
  (lSup : CExpr S → ℕ → ℕ → H → H → Fin M.blocks → List (List ℕ))
  (lDir : CExpr S → ℕ → ℕ → H → H → Fin M.blocks → Fin (coreDirN Ev.P) → List (List ℕ))
  (lOut : CExpr S → ℕ → ℕ → H → H → Fin M.blocks → Fin nC → List (List ℕ))
  (idIdx : CExpr S → ℕ → H → H → Fin M.blocks → Fin nC → ℕ)
  (locSup : CExpr S → ℕ → H → H → ℕ → Fin M.blocks → List (ℕ × Fin (coreDirN Ev.P)))
  (locDir : CExpr S → ℕ → H → H → ℕ → Fin M.blocks → Fin (coreDirN Ev.P) → List (ℕ × Fin (coreDirN Ev.P)))
  (wtIdx : CExpr S → ℕ → H → H → Fin M.blocks → Fin nC → ℕ) (repB : Fin nC → Fin M.blocks)
  (sLab : CExpr S → ℕ → H → H → ℕ → Fin M.blocks → ℕ) (dcode : Fin (coreDirN Ev.P) → Fin r₀)
  (tensPairs : CExpr S → ℕ → H → H → List (Fin (coreDirN Ev.P) × Fin (coreDirN Ev.P)))
  (tensDir : CExpr S → ℕ → H → H → Fin (coreDirN Ev.P) → List (Fin (coreDirN Ev.P) × Fin (coreDirN Ev.P)))
  (outLeftB : Fin (coreDirN Ev.P) → Fin M.blocks) (repO : Fin nC → Fin M.blocks)

/-- **The relations of the definitions of the nested fold are preserved** (Lemma 14.36) from the
facts of the pair test and
the preservation of the output classes of the reached visits off the first arms, where the blocks carry no output
classes. -/
theorem segment_closed_of {op : Fin q → Fin q → Fin q → Fin q} {cls : H → Fin M.blocks → Option (Fin nC)}
    {colMap : CoreVisit.Of Wk → (Fin N → Fin q) → Fin M.blocks → Option (Fin M.blocks)}
    {dg : CoreVisit.Of Wk → (Fin N → Fin q) → Prop} {rel : ℕ → (Fin N → Fin q) → Prop} {u₀ : CoreVisit.Of Wk}
    (hmal : IsMalTsev op) (Hn : CoreNative Wk Ev ok D localL stripL leafL carries op cls colMap dg u₀)
    (hoc : ∀ v, CoreReached Wk leafL carries u₀ v → coreKind localL stripL leafL v.row.node ≠ .none → ∀ col K,
      PreservesRelation op (oc v col K))
    (start : ℕ)
    (hrels : RelsAt rel start (walkRels carries (isLeafC leafL) (CoreVisit.armCL Wk) (CoreVisit.armCR Wk)
      (CoreVisit.armTL Wk) (CoreVisit.armTR Wk) M.blocks (coreDirN Ev.P) nC
      (CoreVisit.NzF Wk Ev ok D localL stripL leafL) (CoreVisit.DrF Wk Ev ok D localL stripL leafL)
      (CoreVisit.OcF Wk localL stripL leafL oc) u₀.row.node u₀)) :
    ∀ i < (walkRels carries (isLeafC leafL) (CoreVisit.armCL Wk) (CoreVisit.armCR Wk)
      (CoreVisit.armTL Wk) (CoreVisit.armTR Wk) M.blocks (coreDirN Ev.P) nC
      (CoreVisit.NzF Wk Ev ok D localL stripL leafL) (CoreVisit.DrF Wk Ev ok D localL stripL leafL)
      (CoreVisit.OcF Wk localL stripL leafL oc) u₀.row.node u₀).length, PreservesRelation op (rel (start + i)) :=
  walk_closed carries (isLeafC leafL) (fun v : CoreVisit.Of Wk => v.row.node) (CoreVisit.armCL Wk)
    (CoreVisit.armCR Wk) (CoreVisit.armTL Wk) (CoreVisit.armTR Wk) M.blocks (coreDirN Ev.P) nC
    (CoreVisit.NzF Wk Ev ok D localL stripL leafL) (CoreVisit.DrF Wk Ev ok D localL stripL leafL)
    (CoreVisit.OcF Wk localL stripL leafL oc) u₀ (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ _ => rfl)
    (fun v hv => ⟨(nzF_drF_closed hmal Hn v hv).1, (nzF_drF_closed hmal Hn v hv).2, fun col K => by
      unfold CoreVisit.OcF
      split
      · exact fun z₁ _ _ h₁ => h₁.elim
      · rename_i hk
        exact hoc v hv hk col K⟩) u₀.row.node rfl start hrels

/-- **The segment of an island core has the facts of the fold at its start** (Section 12 and Lemma 14.36):
its definitions, placed at `start` after the index `Lb` of the relations they read, in the definitions `pre` whose
relations are those of the visits there, denote the relations of the visits (the identities `Hs` of the blocks), their
unions are preserved (the facts `Hn` of the pair test and the preserved output classes `hoc`, at a Mal'tsev operation)
and their fibres are fibres of label congruences (the labels of the directions at the word subdivisions read through
an injective code, `hlabS`). -/
theorem preFacts_coreSeg {op : Fin q → Fin q → Fin q → Fin q} {cls : H → Fin M.blocks → Option (Fin nC)}
    {colMap : CoreVisit.Of Wk → (Fin N → Fin q) → Fin M.blocks → Option (Fin M.blocks)}
    {dg : CoreVisit.Of Wk → (Fin N → Fin q) → Prop} (hmal : IsMalTsev op) (pre : FoldDefs r₀) (u₀ : CoreVisit.Of Wk)
    (tq start Lb : ℕ)
    (Hs : CoreSegHyps Wk Ev ok D localL stripL leafL oc carries lab lSup lDir lOut idIdx locSup locDir wtIdx repB sLab
      dcode tensPairs tensDir outLeftB repO Lb (FoldRel D (fun _ _ => False) lab pre) (u₀, tq, start))
    (hL : Lb ≤ start)
    (hrels : RelsAt (FoldRel D (fun _ _ => False) lab pre) start (walkRels carries (isLeafC leafL)
      (CoreVisit.armCL Wk) (CoreVisit.armCR Wk) (CoreVisit.armTL Wk) (CoreVisit.armTR Wk) M.blocks (coreDirN Ev.P) nC
      (CoreVisit.NzF Wk Ev ok D localL stripL leafL) (CoreVisit.DrF Wk Ev ok D localL stripL leafL)
      (CoreVisit.OcF Wk localL stripL leafL oc) u₀.row.node u₀))
    (Hn : CoreNative Wk Ev ok D localL stripL leafL carries op cls colMap dg u₀)
    (hoc : ∀ v, CoreReached Wk leafL carries u₀ v → coreKind localL stripL leafL v.row.node ≠ .none → ∀ col K,
      PreservesRelation op (oc v col K))
    {φ : Fin (coreDirN Ev.P + 1) → Fin r₀} (hφ : Function.Injective φ)
    (hlabS : ∀ v t st f g, CoreReachedAt Wk Ev leafL nC carries (u₀, tq, start) (v, t, st) →
      v.row.node = .comp f g → coreKind localL stripL leafL (.comp f g) = .strip → ∀ col z,
        CoreVisit.entryNZ Wk Ev ok D v col z →
          lab (sLab (.comp f g) v.row.off v.row.ρ v.s (coreArmBlock Wk Ev leafL nC carries st f) col) z =
            φ (dirLabel Wk Ev v col z)) :
    PreFacts op D lab pre start (siteDefs (coreWidth M.blocks (coreDirN Ev.P) nC) Wk.inProgram Wk.outP carries
      (isLeafC leafL) (coreBlkC localL stripL leafL M.blocks (coreDirN Ev.P) nC locSup locDir wtIdx repB sLab dcode)
      (coreBlkT (r₀ := r₀) localL stripL leafL M.blocks (coreDirN Ev.P) nC tensPairs tensDir outLeftB repO)
      (coreBlkL (r₀ := r₀) localL stripL leafL M.blocks (coreDirN Ev.P) nC lSup lDir lOut idIdx) u₀.row.node tq
      u₀.row.off u₀.row.ρ u₀.s start) := by
  have hden := denotesAt_coreSeg Wk Ev ok D localL stripL leafL oc carries lab lSup lDir lOut idIdx locSup locDir wtIdx
    repB sLab dcode tensPairs tensDir outLeftB repO Hs hL hrels
  have hcl := segment_closed_of Wk Ev ok D localL stripL leafL oc carries hmal Hn hoc start hrels
  have hF := segment_fibresCong Wk Ev ok D localL stripL leafL oc carries lab lSup lDir lOut idIdx locSup locDir wtIdx
    repB sLab dcode tensPairs tensDir outLeftB repO Hn hφ tq start hlabS hrels
  have hlen : (siteDefs (coreWidth M.blocks (coreDirN Ev.P) nC) Wk.inProgram Wk.outP carries
      (isLeafC leafL) (coreBlkC localL stripL leafL M.blocks (coreDirN Ev.P) nC locSup locDir wtIdx repB sLab dcode)
      (coreBlkT (r₀ := r₀) localL stripL leafL M.blocks (coreDirN Ev.P) nC tensPairs tensDir outLeftB repO)
      (coreBlkL (r₀ := r₀) localL stripL leafL M.blocks (coreDirN Ev.P) nC lSup lDir lOut idIdx) u₀.row.node tq
      u₀.row.off u₀.row.ρ u₀.s start).length = (walkRels carries (isLeafC leafL)
      (CoreVisit.armCL Wk) (CoreVisit.armCR Wk) (CoreVisit.armTL Wk) (CoreVisit.armTR Wk) M.blocks (coreDirN Ev.P) nC
      (CoreVisit.NzF Wk Ev ok D localL stripL leafL) (CoreVisit.DrF Wk Ev ok D localL stripL leafL)
      (CoreVisit.OcF Wk localL stripL leafL oc) u₀.row.node u₀).length := by
    rw [length_siteDefs (coreWidth M.blocks (coreDirN Ev.P) nC) Wk.inProgram Wk.outP carries (isLeafC leafL) _ _ _
      (length_coreBlkC localL stripL leafL M.blocks (coreDirN Ev.P) nC locSup locDir wtIdx repB sLab dcode)
      (length_coreBlkT localL stripL leafL M.blocks (coreDirN Ev.P) nC tensPairs tensDir outLeftB repO)
      (length_coreBlkL localL stripL leafL M.blocks (coreDirN Ev.P) nC lSup lDir lOut idIdx), length_walkRels]
  exact PreFacts.of_denotesAt hden (fun j hj _ => hcl j (hlen ▸ hj))
    (fun j hj ref href => hF _ (List.getElem_mem hj) ref href)

/-- The relations of the definitions before `β` followed by those of the visits of a core on its segment. -/
def CoreSegRel (pre : FoldDefs r₀) (u₀ : CoreVisit.Of Wk) (β : ℕ) : ℕ → (Fin N → Fin q) → Prop := fun i =>
  if β ≤ i ∧ i < β + (walkRels carries (isLeafC leafL)
      (CoreVisit.armCL Wk) (CoreVisit.armCR Wk) (CoreVisit.armTL Wk) (CoreVisit.armTR Wk) M.blocks (coreDirN Ev.P) nC
      (CoreVisit.NzF Wk Ev ok D localL stripL leafL) (CoreVisit.DrF Wk Ev ok D localL stripL leafL)
      (CoreVisit.OcF Wk localL stripL leafL oc) u₀.row.node u₀).length then
    (walkRels carries (isLeafC leafL)
      (CoreVisit.armCL Wk) (CoreVisit.armCR Wk) (CoreVisit.armTL Wk) (CoreVisit.armTR Wk) M.blocks (coreDirN Ev.P) nC
      (CoreVisit.NzF Wk Ev ok D localL stripL leafL) (CoreVisit.DrF Wk Ev ok D localL stripL leafL)
      (CoreVisit.OcF Wk localL stripL leafL oc) u₀.row.node u₀).getD (i - β) (fun _ => False)
  else FoldRel D (fun _ _ => False) lab pre i

/-- **The segment of a placed core names earlier definitions only** (Section 12), whatever the
relations: its blocks satisfy their identities (`Hs`) for the relations of the definitions before it. -/
theorem coreSeg_refs (pre : FoldDefs r₀) (u₀ : CoreVisit.Of Wk) (tq β Lb : ℕ)
    (Hs : CoreSegHyps Wk Ev ok D localL stripL leafL oc carries lab lSup lDir lOut idIdx locSup locDir wtIdx repB sLab
      dcode tensPairs tensDir outLeftB repO Lb (FoldRel D (fun _ _ => False) lab pre) (u₀, tq, β)) (hL : Lb ≤ β) :
    (∀ i (h : i < (siteDefs (coreWidth M.blocks (coreDirN Ev.P) nC) Wk.inProgram Wk.outP carries
      (isLeafC leafL) (coreBlkC localL stripL leafL M.blocks (coreDirN Ev.P) nC locSup locDir wtIdx repB sLab dcode)
      (coreBlkT (r₀ := r₀) localL stripL leafL M.blocks (coreDirN Ev.P) nC tensPairs tensDir outLeftB repO)
      (coreBlkL (r₀ := r₀) localL stripL leafL M.blocks (coreDirN Ev.P) nC lSup lDir lOut idIdx) u₀.row.node tq
      u₀.row.off u₀.row.ρ u₀.s β).length),
        ∀ pc ∈ (siteDefs (coreWidth M.blocks (coreDirN Ev.P) nC) Wk.inProgram Wk.outP carries
      (isLeafC leafL) (coreBlkC localL stripL leafL M.blocks (coreDirN Ev.P) nC locSup locDir wtIdx repB sLab dcode)
      (coreBlkT (r₀ := r₀) localL stripL leafL M.blocks (coreDirN Ev.P) nC tensPairs tensDir outLeftB repO)
      (coreBlkL (r₀ := r₀) localL stripL leafL M.blocks (coreDirN Ev.P) nC lSup lDir lOut idIdx) u₀.row.node tq
      u₀.row.off u₀.row.ρ u₀.s β)[i].1, pc.1 = [] ∧ ∀ j ∈ pc.2, j < β + i) ∧
      ∀ i (h : i < (siteDefs (coreWidth M.blocks (coreDirN Ev.P) nC) Wk.inProgram Wk.outP carries
      (isLeafC leafL) (coreBlkC localL stripL leafL M.blocks (coreDirN Ev.P) nC locSup locDir wtIdx repB sLab dcode)
      (coreBlkT (r₀ := r₀) localL stripL leafL M.blocks (coreDirN Ev.P) nC tensPairs tensDir outLeftB repO)
      (coreBlkL (r₀ := r₀) localL stripL leafL M.blocks (coreDirN Ev.P) nC lSup lDir lOut idIdx) u₀.row.node tq
      u₀.row.off u₀.row.ρ u₀.s β).length),
        ∀ ref ∈ (siteDefs (coreWidth M.blocks (coreDirN Ev.P) nC) Wk.inProgram Wk.outP carries
      (isLeafC leafL) (coreBlkC localL stripL leafL M.blocks (coreDirN Ev.P) nC locSup locDir wtIdx repB sLab dcode)
      (coreBlkT (r₀ := r₀) localL stripL leafL M.blocks (coreDirN Ev.P) nC tensPairs tensDir outLeftB repO)
      (coreBlkL (r₀ := r₀) localL stripL leafL M.blocks (coreDirN Ev.P) nC lSup lDir lOut idIdx) u₀.row.node tq
      u₀.row.off u₀.row.ρ u₀.s β)[i].2, ref.1 < β + i := by
  have hbelow : ∀ j < β, CoreSegRel Wk Ev ok D localL stripL leafL oc carries lab pre u₀ β j =
      FoldRel D (fun _ _ => False) lab pre j := by
    intro j hj
    unfold CoreSegRel
    rw [ite_eq_right (by omega)]
  have Hs' := Hs.congr fun j hj => (hbelow j (lt_of_lt_of_le hj hL)).symm
  have hrels' : RelsAt (CoreSegRel Wk Ev ok D localL stripL leafL oc carries lab pre u₀ β) β
      (walkRels carries (isLeafC leafL)
      (CoreVisit.armCL Wk) (CoreVisit.armCR Wk) (CoreVisit.armTL Wk) (CoreVisit.armTR Wk) M.blocks (coreDirN Ev.P) nC
      (CoreVisit.NzF Wk Ev ok D localL stripL leafL) (CoreVisit.DrF Wk Ev ok D localL stripL leafL)
      (CoreVisit.OcF Wk localL stripL leafL oc) u₀.row.node u₀) := by
    intro j hj
    unfold CoreSegRel
    rw [ite_eq_left (by omega), Nat.add_sub_cancel_left]
  have hS := denotesAt_coreSeg Wk Ev ok D localL stripL leafL oc carries lab lSup lDir lOut idIdx locSup locDir wtIdx
    repB sLab dcode tensPairs tensDir outLeftB repO Hs' hL hrels'
  exact ⟨hS.refs, hS.fibreEarlier⟩

/-- **The relations of a placed segment are the relations of the visits** (Section 12): the form of
`relsAt_coreSeg_of_placed` asking only the definitions before the segment to name earlier definitions. -/
theorem relsAt_coreSeg_of_below (pre : FoldDefs r₀) (u₀ : CoreVisit.Of Wk) (tq β Lb : ℕ)
    (Hs : CoreSegHyps Wk Ev ok D localL stripL leafL oc carries lab lSup lDir lOut idIdx locSup locDir wtIdx repB sLab
      dcode tensPairs tensDir outLeftB repO Lb (FoldRel D (fun _ _ => False) lab pre) (u₀, tq, β)) (hL : Lb ≤ β)
    (hrefs : ∀ i (h : i < pre.length), i < β → ∀ pc ∈ pre[i].1, pc.1 = [] ∧ ∀ j ∈ pc.2, j < i)
    (hfib : ∀ i (h : i < pre.length), i < β → ∀ ref ∈ pre[i].2, ref.1 < i)
    (hplace : (pre.drop β).take (walkRels carries (isLeafC leafL)
      (CoreVisit.armCL Wk) (CoreVisit.armCR Wk) (CoreVisit.armTL Wk) (CoreVisit.armTR Wk) M.blocks (coreDirN Ev.P) nC
      (CoreVisit.NzF Wk Ev ok D localL stripL leafL) (CoreVisit.DrF Wk Ev ok D localL stripL leafL)
      (CoreVisit.OcF Wk localL stripL leafL oc) u₀.row.node u₀).length =
      siteDefs (coreWidth M.blocks (coreDirN Ev.P) nC) Wk.inProgram Wk.outP carries
      (isLeafC leafL) (coreBlkC localL stripL leafL M.blocks (coreDirN Ev.P) nC locSup locDir wtIdx repB sLab dcode)
      (coreBlkT (r₀ := r₀) localL stripL leafL M.blocks (coreDirN Ev.P) nC tensPairs tensDir outLeftB repO)
      (coreBlkL (r₀ := r₀) localL stripL leafL M.blocks (coreDirN Ev.P) nC lSup lDir lOut idIdx) u₀.row.node tq
      u₀.row.off u₀.row.ρ u₀.s β)
    (hlen : β + (walkRels carries (isLeafC leafL)
      (CoreVisit.armCL Wk) (CoreVisit.armCR Wk) (CoreVisit.armTL Wk) (CoreVisit.armTR Wk) M.blocks (coreDirN Ev.P) nC
      (CoreVisit.NzF Wk Ev ok D localL stripL leafL) (CoreVisit.DrF Wk Ev ok D localL stripL leafL)
      (CoreVisit.OcF Wk localL stripL leafL oc) u₀.row.node u₀).length ≤ pre.length) :
    RelsAt (FoldRel D (fun _ _ => False) lab pre) β (walkRels carries (isLeafC leafL)
      (CoreVisit.armCL Wk) (CoreVisit.armCR Wk) (CoreVisit.armTL Wk) (CoreVisit.armTR Wk) M.blocks (coreDirN Ev.P) nC
      (CoreVisit.NzF Wk Ev ok D localL stripL leafL) (CoreVisit.DrF Wk Ev ok D localL stripL leafL)
      (CoreVisit.OcF Wk localL stripL leafL oc) u₀.row.node u₀) := by
  set wr := walkRels carries (isLeafC leafL)
      (CoreVisit.armCL Wk) (CoreVisit.armCR Wk) (CoreVisit.armTL Wk) (CoreVisit.armTR Wk) M.blocks (coreDirN Ev.P) nC
      (CoreVisit.NzF Wk Ev ok D localL stripL leafL) (CoreVisit.DrF Wk Ev ok D localL stripL leafL)
      (CoreVisit.OcF Wk localL stripL leafL oc) u₀.row.node u₀ with hwr
  set seg := siteDefs (coreWidth M.blocks (coreDirN Ev.P) nC) Wk.inProgram Wk.outP carries
      (isLeafC leafL) (coreBlkC localL stripL leafL M.blocks (coreDirN Ev.P) nC locSup locDir wtIdx repB sLab dcode)
      (coreBlkT (r₀ := r₀) localL stripL leafL M.blocks (coreDirN Ev.P) nC tensPairs tensDir outLeftB repO)
      (coreBlkL (r₀ := r₀) localL stripL leafL M.blocks (coreDirN Ev.P) nC lSup lDir lOut idIdx) u₀.row.node tq
      u₀.row.off u₀.row.ρ u₀.s β with hseg
  have hbelow : ∀ j < β, CoreSegRel Wk Ev ok D localL stripL leafL oc carries lab pre u₀ β j =
      FoldRel D (fun _ _ => False) lab pre j := by
    intro j hj
    unfold CoreSegRel
    rw [ite_eq_right (by omega)]
  have Hs' := Hs.congr fun j hj => (hbelow j (lt_of_lt_of_le hj hL)).symm
  have hrels' : RelsAt (CoreSegRel Wk Ev ok D localL stripL leafL oc carries lab pre u₀ β) β wr := by
    intro j hj
    unfold CoreSegRel
    rw [← hwr, ite_eq_left (by omega), Nat.add_sub_cancel_left]
  have hS := denotesAt_coreSeg Wk Ev ok D localL stripL leafL oc carries lab lSup lDir lOut idIdx locSup locDir wtIdx
    repB sLab dcode tensPairs tensDir outLeftB repO Hs' hL hrels'
  have htake : (pre.take β).length = β := by rw [List.length_take]; omega
  have hpre : DenotesAt D lab 0 (pre.take β) (CoreSegRel Wk Ev ok D localL stripL leafL oc carries lab pre u₀ β) := by
    refine SymPlGH.Evaluation.Summation.denotesAt_foldRel (fun i h pc hpc => ?_) (fun i h ref href => ?_)
      (fun j hj => ?_)
    · rw [List.getElem_take] at hpc
      exact hrefs i _ (by rw [htake] at h; exact h) pc hpc
    · rw [List.getElem_take] at href
      exact hfib i _ (by rw [htake] at h; exact h) ref href
    · rw [htake] at hj
      rw [hbelow j hj, foldRel_take D _ lab pre (by omega) hj]
  have hall : DenotesAt D lab 0 (pre.take (β + wr.length))
      (CoreSegRel Wk Ev ok D localL stripL leafL oc carries lab pre u₀ β) := by
    have e : pre.take (β + wr.length) = pre.take β ++ seg := by
      rw [List.take_add, hplace]
    rw [e]
    refine SymPlGH.Evaluation.Summation.DenotesAt.append hpre ?_
    rw [Nat.zero_add, htake]
    exact hS
  have heq := SymPlGH.Evaluation.Summation.foldRel_eq_of_denote
    (SymPlGH.Evaluation.Summation.denotes_of_denotesAt hall)
  have hlt : (pre.take (β + wr.length)).length = β + wr.length := by rw [List.length_take]; omega
  intro j hj
  have h1 := heq (β + j) (by rw [hlt]; omega)
  rw [foldRel_take D _ lab pre hlen (by omega)] at h1
  rw [h1]
  unfold CoreSegRel
  rw [← hwr, ite_eq_left (by omega), Nat.add_sub_cancel_left]

/-- **A placed segment of an island core has the facts of the fold at its place** (Section 12 and
Lemma 14.36): `preFacts_coreSeg` with the relations of the visits from the placement
(`relsAt_coreSeg_of_below`). -/
theorem preFacts_coreSeg_placed {op : Fin q → Fin q → Fin q → Fin q} {cls : H → Fin M.blocks → Option (Fin nC)}
    {colMap : CoreVisit.Of Wk → (Fin N → Fin q) → Fin M.blocks → Option (Fin M.blocks)}
    {dg : CoreVisit.Of Wk → (Fin N → Fin q) → Prop} (hmal : IsMalTsev op) (pre : FoldDefs r₀) (u₀ : CoreVisit.Of Wk)
    (tq β Lb : ℕ)
    (Hs : CoreSegHyps Wk Ev ok D localL stripL leafL oc carries lab lSup lDir lOut idIdx locSup locDir wtIdx repB sLab
      dcode tensPairs tensDir outLeftB repO Lb (FoldRel D (fun _ _ => False) lab pre) (u₀, tq, β)) (hL : Lb ≤ β)
    (hrefs : ∀ i (h : i < pre.length), i < β → ∀ pc ∈ pre[i].1, pc.1 = [] ∧ ∀ j ∈ pc.2, j < i)
    (hfib : ∀ i (h : i < pre.length), i < β → ∀ ref ∈ pre[i].2, ref.1 < i)
    (hplace : (pre.drop β).take (walkRels carries (isLeafC leafL)
      (CoreVisit.armCL Wk) (CoreVisit.armCR Wk) (CoreVisit.armTL Wk) (CoreVisit.armTR Wk) M.blocks (coreDirN Ev.P) nC
      (CoreVisit.NzF Wk Ev ok D localL stripL leafL) (CoreVisit.DrF Wk Ev ok D localL stripL leafL)
      (CoreVisit.OcF Wk localL stripL leafL oc) u₀.row.node u₀).length =
      siteDefs (coreWidth M.blocks (coreDirN Ev.P) nC) Wk.inProgram Wk.outP carries
      (isLeafC leafL) (coreBlkC localL stripL leafL M.blocks (coreDirN Ev.P) nC locSup locDir wtIdx repB sLab dcode)
      (coreBlkT (r₀ := r₀) localL stripL leafL M.blocks (coreDirN Ev.P) nC tensPairs tensDir outLeftB repO)
      (coreBlkL (r₀ := r₀) localL stripL leafL M.blocks (coreDirN Ev.P) nC lSup lDir lOut idIdx) u₀.row.node tq
      u₀.row.off u₀.row.ρ u₀.s β)
    (hlen : β + (walkRels carries (isLeafC leafL)
      (CoreVisit.armCL Wk) (CoreVisit.armCR Wk) (CoreVisit.armTL Wk) (CoreVisit.armTR Wk) M.blocks (coreDirN Ev.P) nC
      (CoreVisit.NzF Wk Ev ok D localL stripL leafL) (CoreVisit.DrF Wk Ev ok D localL stripL leafL)
      (CoreVisit.OcF Wk localL stripL leafL oc) u₀.row.node u₀).length ≤ pre.length)
    (Hn : CoreNative Wk Ev ok D localL stripL leafL carries op cls colMap dg u₀)
    (hoc : ∀ v, CoreReached Wk leafL carries u₀ v → coreKind localL stripL leafL v.row.node ≠ .none → ∀ col K,
      PreservesRelation op (oc v col K))
    {φ : Fin (coreDirN Ev.P + 1) → Fin r₀} (hφ : Function.Injective φ)
    (hlabS : ∀ v t st f g, CoreReachedAt Wk Ev leafL nC carries (u₀, tq, β) (v, t, st) →
      v.row.node = .comp f g → coreKind localL stripL leafL (.comp f g) = .strip → ∀ col z,
        CoreVisit.entryNZ Wk Ev ok D v col z →
          lab (sLab (.comp f g) v.row.off v.row.ρ v.s (coreArmBlock Wk Ev leafL nC carries st f) col) z =
            φ (dirLabel Wk Ev v col z)) :
    PreFacts op D lab pre β (siteDefs (coreWidth M.blocks (coreDirN Ev.P) nC) Wk.inProgram Wk.outP carries
      (isLeafC leafL) (coreBlkC localL stripL leafL M.blocks (coreDirN Ev.P) nC locSup locDir wtIdx repB sLab dcode)
      (coreBlkT (r₀ := r₀) localL stripL leafL M.blocks (coreDirN Ev.P) nC tensPairs tensDir outLeftB repO)
      (coreBlkL (r₀ := r₀) localL stripL leafL M.blocks (coreDirN Ev.P) nC lSup lDir lOut idIdx) u₀.row.node tq
      u₀.row.off u₀.row.ρ u₀.s β) :=
  preFacts_coreSeg Wk Ev ok D localL stripL leafL oc carries lab lSup lDir lOut idIdx locSup locDir wtIdx repB sLab
    dcode tensPairs tensDir outLeftB repO hmal pre u₀ tq β Lb Hs hL
    (relsAt_coreSeg_of_below Wk Ev ok D localL stripL leafL oc carries lab lSup lDir lOut idIdx locSup locDir wtIdx
      repB sLab dcode tensPairs tensDir outLeftB repO pre u₀ tq β Lb Hs hL hrefs hfib hplace hlen) Hn hoc hφ hlabS

variable (offFn : ℕ → ℕ) (A : FoldDefs r₀) (l : List (ℕ × CExpr S × ℕ × H)) (u₀ : ℕ → CoreVisit.Of Wk) (Lb : ℕ → ℕ)
  (hu : ∀ i (hi : i < l.length), (u₀ i).row.node = l[i].2.1 ∧ (u₀ i).row.off = offFn l[i].2.2.1 ∧
    (u₀ i).row.ρ = l[i].2.2.2 ∧ (u₀ i).s = 1)
  (Hs : ∀ i (hi : i < l.length), CoreSegHyps Wk Ev ok D localL stripL leafL oc carries lab lSup lDir lOut idIdx locSup
    locDir wtIdx repB sLab dcode tensPairs tensDir outLeftB repO (Lb i)
    (FoldRel D (fun _ _ => False) lab (A ++ coreSegs Wk.inProgram Wk.outP carries (coreWidth M.blocks (coreDirN Ev.P) nC)
      (isLeafC leafL)
      (coreBlkC localL stripL leafL M.blocks (coreDirN Ev.P) nC locSup locDir wtIdx repB sLab dcode)
      (coreBlkT (r₀ := r₀) localL stripL leafL M.blocks (coreDirN Ev.P) nC tensPairs tensDir outLeftB repO)
      (coreBlkL (r₀ := r₀) localL stripL leafL M.blocks (coreDirN Ev.P) nC lSup lDir lOut idIdx) offFn l A.length))
        (u₀ i, l[i].2.2.1,
      placeBase (coreSegLen carries (coreWidth M.blocks (coreDirN Ev.P) nC) (isLeafC leafL)) l A.length i))
  (hL : ∀ i, i < l.length → Lb i ≤
    placeBase (coreSegLen carries (coreWidth M.blocks (coreDirN Ev.P) nC) (isLeafC leafL)) l A.length i)

end Segment

end SymPlGH.Evaluation.Odd.Record
