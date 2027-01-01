module

public import SymPlGH.Evaluation.Odd.Record.Core.CoreSupportBlock

/-!
# The segment of the nested fold of an island core placed among the definitions before the nodes

Lemma 14.36 (the support of the enlarged root row `u_c` of Lemma 14.37, and
that of the column of `J`), Section 12 (the relations of the definitions of a fold are those they
denote).

The definitions before the nodes of the fold of the supports hold, from an index `β`, the definitions of the nested
fold of an island core (`siteDefs` over its enlarged tree with the blocks `coreBlkL`, `coreBlkC`, `coreBlkT`), after
the fibres of the readings and the word tables they name (below an index `L ≤ β`). When every definition names
earlier definitions only and the blocks of the visits satisfy their identities (`CoreSegHyps`) for the relations of
the fold, the relations of the definitions of the segment are the relations of the visits
(`relsAt_coreSeg_of_placed`). So the block of the core reading the root block of the segment denotes the support of
the core and the output classes of its root, in the form of the field `leaves` of the fold of the supports
(`denotesAt_coreLeafBlock_of_placed`).

* `CoreSegHyps.congr`: the identities of the blocks read the relations below `L` only.
* `foldRel_take`: the relations of the first definitions of a fold are those of the fold.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.Record.Direct (CExpr)
open SymPlGH.Evaluation.Summation (FramePiece FoldDef FoldDefs DenotesAt FibreRef FoldRel foldRels)

section Prefix

variable {n d r : ℕ} (dom : (Fin n → Fin d) → Prop) (base : ℕ → (Fin n → Fin d) → Prop)
  (lab : ℕ → (Fin n → Fin d) → Fin r)

/-- **The relations of the first definitions of a fold are those of the fold.** -/
theorem foldRel_take (defs : FoldDefs r) {k j : ℕ} (hk : k ≤ defs.length) (hj : j < k) :
    FoldRel dom base lab (defs.take k) j = FoldRel dom base lab defs j :=
  SymPlGH.Evaluation.Summation.getD_foldRels_take dom base lab defs hk hj

end Prefix

section Placed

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

omit [Group H] in
/-- A conjunction over the indices of a list below `L` reads two families agreeing below `L` alike. -/
theorem forall_mem_rel_congr {rel rel' : ℕ → (Fin N → Fin q) → Prop} {L : ℕ} (h : ∀ j < L, rel j = rel' j)
    {js : List ℕ} (hjs : ∀ j ∈ js, j < L) (z : Fin N → Fin q) : (∀ j ∈ js, rel j z) ↔ ∀ j ∈ js, rel' j z :=
  ⟨fun H j hj => by rw [← h j (hjs j hj)]; exact H j hj, fun H j hj => by rw [h j (hjs j hj)]; exact H j hj⟩

variable {Wk Ev ok D localL stripL leafL oc carries lab lSup lDir lOut idIdx locSup locDir wtIdx repB sLab dcode
  tensPairs tensDir outLeftB repO}

/-- **The identities of the blocks of the nested fold read the relations below `L` only.** -/
theorem CoreSegHyps.congr {L : ℕ} {rel rel' : ℕ → (Fin N → Fin q) → Prop} {p₀ : CoreVisit.Of Wk × ℕ × ℕ}
    (Hs : CoreSegHyps Wk Ev ok D localL stripL leafL oc carries lab lSup lDir lOut idIdx locSup locDir wtIdx
      repB sLab dcode tensPairs tensDir outLeftB repO L rel p₀) (h : ∀ j < L, rel j = rel' j) :
    CoreSegHyps Wk Ev ok D localL stripL leafL oc carries lab lSup lDir lOut idIdx locSup locDir wtIdx
      repB sLab dcode tensPairs tensDir outLeftB repO L rel' p₀ where
  leafLt := Hs.leafLt
  leafS v t st hv hk col z := by
    obtain ⟨l1, l2, l3⟩ := Hs.leafLt _ _ _ _ _ hk
    obtain ⟨e1, e2, e3⟩ := Hs.leafS v t st hv hk col z
    refine ⟨e1.trans (and_congr_right fun _ => exists_congr fun js => and_congr_right fun hjs =>
      forall_mem_rel_congr h (l1 col js hjs) z), fun r => (e2 r).trans (and_congr_right fun _ => exists_congr
        fun js => and_congr_right fun hjs => forall_mem_rel_congr h (l2 col r js hjs) z), fun K => (e3 K).trans
          (and_congr_right fun _ => exists_congr fun js => and_congr_right fun hjs =>
            forall_mem_rel_congr h (l3 col K js hjs) z)⟩
  identLt := Hs.identLt
  identO v t st hv hk col K z := by
    rw [Hs.identO v t st hv hk col K z, h _ (Hs.identLt _ _ _ _ col K hk)]
  localLt := Hs.localLt
  localS v t st f g hv hc hk col z := by
    obtain ⟨l1, l2⟩ := Hs.localLt _ _ _ _ _ col hk
    obtain ⟨e1, e2, e3⟩ := Hs.localS v t st f g hv hc hk col z
    refine ⟨e1.trans (and_congr_right fun _ => exists_congr fun x => and_congr_right fun hx => by
      rw [h _ (l1 x hx)]), fun r => (e2 r).trans (and_congr_right fun _ => exists_congr fun x =>
        and_congr_right fun hx => by rw [h _ (l2 r x hx)]), e3⟩
  stripLt := Hs.stripLt
  stripS v t st f g hv hc hk col z := by
    obtain ⟨e1, e2, e3⟩ := Hs.stripS v t st f g hv hc hk col z
    refine ⟨e1.trans (and_congr_right fun _ => exists_congr fun K => by
      rw [h _ (Hs.stripLt _ _ _ _ col K hk)]), e2, e3⟩
  tensS := Hs.tensS
  tensO := Hs.tensO
  innerChild := Hs.innerChild

/-- **The relations of the definitions of a placed segment are the relations of the visits**
(Section 12): when the definitions before the nodes `pre` name earlier definitions only, hold from
the index `β` the definitions
of the nested fold over the enlarged tree of a core from its root visit `v₀` (its tokens starting at `q`), and the
blocks of the visits satisfy their identities for the relations of `pre` below `L ≤ β`. -/
theorem relsAt_coreSeg_of_placed {L : ℕ} {v₀ : CoreVisit.Of Wk} (pre : FoldDefs r₀) (β tq : ℕ) (hL : L ≤ β)
    (Hs : CoreSegHyps Wk Ev ok D localL stripL leafL oc carries lab lSup lDir lOut idIdx locSup locDir wtIdx
      repB sLab dcode tensPairs tensDir outLeftB repO L (FoldRel D (fun _ _ => False) lab pre) (v₀, tq, β))
    (hrefs : ∀ i (h : i < pre.length), ∀ pc ∈ pre[i].1, pc.1 = [] ∧ ∀ j ∈ pc.2, j < i)
    (hfib : ∀ i (h : i < pre.length), ∀ ref ∈ pre[i].2, ref.1 < i)
    (hplace : (pre.drop β).take (walkRels carries (isLeafC leafL) (CoreVisit.armCL Wk) (CoreVisit.armCR Wk)
      (CoreVisit.armTL Wk) (CoreVisit.armTR Wk) M.blocks (coreDirN Ev.P) nC
      (CoreVisit.NzF Wk Ev ok D localL stripL leafL) (CoreVisit.DrF Wk Ev ok D localL stripL leafL)
      (CoreVisit.OcF Wk localL stripL leafL oc) v₀.row.node v₀).length =
        siteDefs (coreWidth M.blocks (coreDirN Ev.P) nC) Wk.inProgram Wk.outP carries (isLeafC leafL)
          (coreBlkC localL stripL leafL M.blocks (coreDirN Ev.P) nC locSup locDir wtIdx repB sLab dcode)
          (coreBlkT (r₀ := r₀) localL stripL leafL M.blocks (coreDirN Ev.P) nC tensPairs tensDir outLeftB repO)
          (coreBlkL (r₀ := r₀) localL stripL leafL M.blocks (coreDirN Ev.P) nC lSup lDir lOut idIdx) v₀.row.node tq
          v₀.row.off v₀.row.ρ v₀.s β)
    (hlen : β + (walkRels carries (isLeafC leafL) (CoreVisit.armCL Wk) (CoreVisit.armCR Wk)
      (CoreVisit.armTL Wk) (CoreVisit.armTR Wk) M.blocks (coreDirN Ev.P) nC
      (CoreVisit.NzF Wk Ev ok D localL stripL leafL) (CoreVisit.DrF Wk Ev ok D localL stripL leafL)
      (CoreVisit.OcF Wk localL stripL leafL oc) v₀.row.node v₀).length ≤ pre.length) :
    RelsAt (FoldRel D (fun _ _ => False) lab pre) β (walkRels carries (isLeafC leafL) (CoreVisit.armCL Wk)
      (CoreVisit.armCR Wk) (CoreVisit.armTL Wk) (CoreVisit.armTR Wk) M.blocks
      (coreDirN Ev.P) nC (CoreVisit.NzF Wk Ev ok D localL stripL leafL)
      (CoreVisit.DrF Wk Ev ok D localL stripL leafL) (CoreVisit.OcF Wk localL stripL leafL oc) v₀.row.node
      v₀) := by
  set wr := walkRels carries (isLeafC leafL) (CoreVisit.armCL Wk) (CoreVisit.armCR Wk)
    (CoreVisit.armTL Wk) (CoreVisit.armTR Wk) M.blocks (coreDirN Ev.P) nC
    (CoreVisit.NzF Wk Ev ok D localL stripL leafL) (CoreVisit.DrF Wk Ev ok D localL stripL leafL)
    (CoreVisit.OcF Wk localL stripL leafL oc) v₀.row.node v₀ with hwr
  set seg := siteDefs (coreWidth M.blocks (coreDirN Ev.P) nC) Wk.inProgram Wk.outP carries (isLeafC leafL)
    (coreBlkC localL stripL leafL M.blocks (coreDirN Ev.P) nC locSup locDir wtIdx repB sLab dcode)
    (coreBlkT (r₀ := r₀) localL stripL leafL M.blocks (coreDirN Ev.P) nC tensPairs tensDir outLeftB repO)
    (coreBlkL (r₀ := r₀) localL stripL leafL M.blocks (coreDirN Ev.P) nC lSup lDir lOut idIdx) v₀.row.node tq
    v₀.row.off v₀.row.ρ v₀.s β with hseg
  -- the family of the relations of `pre` below `β` and of the visits on the segment
  let rel' : ℕ → (Fin N → Fin q) → Prop := fun i =>
    if β ≤ i ∧ i < β + wr.length then wr.getD (i - β) (fun _ => False)
    else FoldRel D (fun _ _ => False) lab pre i
  have hbelow : ∀ j < β, rel' j = FoldRel D (fun _ _ => False) lab pre j := by
    intro j hj
    simp only [rel', show ¬(β ≤ j ∧ j < β + wr.length) by omega, ite_false]
  have Hs' := Hs.congr fun j hj => (hbelow j (lt_of_lt_of_le hj hL)).symm
  have hrels' : RelsAt rel' β wr := by
    intro j hj
    simp only [rel', show β ≤ β + j ∧ β + j < β + wr.length by omega, and_self, ite_true, Nat.add_sub_cancel_left]
  have hS := denotesAt_coreSeg Wk Ev ok D localL stripL leafL oc carries lab lSup lDir lOut idIdx locSup
    locDir wtIdx repB sLab dcode tensPairs tensDir outLeftB repO Hs' hL hrels'
  -- the definitions below `β` denote their own relations, which are those of `rel'`
  have htake : (pre.take β).length = β := by rw [List.length_take]; omega
  have hpre : DenotesAt D lab 0 (pre.take β) rel' := by
    refine SymPlGH.Evaluation.Summation.denotesAt_foldRel (fun i h pc hpc => ?_) (fun i h ref href => ?_)
      (fun j hj => ?_)
    · rw [List.getElem_take] at hpc
      exact hrefs i _ pc hpc
    · rw [List.getElem_take] at href
      exact hfib i _ ref href
    · rw [htake] at hj
      rw [hbelow j hj, foldRel_take D _ lab pre (by omega) hj]
  have hlenS : seg.length = wr.length := by
    rw [hseg, hwr, length_siteDefs _ _ _ _ _ _ _ _
      (length_coreBlkC localL stripL leafL M.blocks (coreDirN Ev.P) nC locSup locDir wtIdx repB sLab dcode)
      (length_coreBlkT localL stripL leafL M.blocks (coreDirN Ev.P) nC tensPairs tensDir outLeftB repO)
      (length_coreBlkL localL stripL leafL M.blocks (coreDirN Ev.P) nC lSup lDir lOut idIdx), length_walkRels]
  have hall : DenotesAt D lab 0 (pre.take (β + wr.length)) rel' := by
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
  simp only [rel', show β ≤ β + j ∧ β + j < β + wr.length by omega, and_self, ite_true, Nat.add_sub_cancel_left]

/-- **The block of an island core placed in the fold of the supports** (Lemmas 14.36 and 14.37), in the form of
the field `leaves`: when the segment of its nested fold is placed in the definitions before the nodes as in
`relsAt_coreSeg_of_placed`, the block of the core reading its root block denotes, at every index after the definitions
before the nodes and for every family agreeing with their relations, the support of the core given by the identity of
Lemma 14.37 and the output classes of its root. -/
theorem denotesAt_coreLeafBlock_of_placed {L : ℕ} {v₀ : CoreVisit.Of Wk} (pre : FoldDefs r₀) (β tq : ℕ)
    (hL : L ≤ β)
    (Hs : CoreSegHyps Wk Ev ok D localL stripL leafL oc carries lab lSup lDir lOut idIdx locSup locDir wtIdx
      repB sLab dcode tensPairs tensDir outLeftB repO L (FoldRel D (fun _ _ => False) lab pre) (v₀, tq, β))
    (hrefs : ∀ i (h : i < pre.length), ∀ pc ∈ pre[i].1, pc.1 = [] ∧ ∀ j ∈ pc.2, j < i)
    (hfib : ∀ i (h : i < pre.length), ∀ ref ∈ pre[i].2, ref.1 < i)
    (hplace : (pre.drop β).take (walkRels carries (isLeafC leafL) (CoreVisit.armCL Wk) (CoreVisit.armCR Wk)
      (CoreVisit.armTL Wk) (CoreVisit.armTR Wk) M.blocks (coreDirN Ev.P) nC
      (CoreVisit.NzF Wk Ev ok D localL stripL leafL) (CoreVisit.DrF Wk Ev ok D localL stripL leafL)
      (CoreVisit.OcF Wk localL stripL leafL oc) v₀.row.node v₀).length =
        siteDefs (coreWidth M.blocks (coreDirN Ev.P) nC) Wk.inProgram Wk.outP carries (isLeafC leafL)
          (coreBlkC localL stripL leafL M.blocks (coreDirN Ev.P) nC locSup locDir wtIdx repB sLab dcode)
          (coreBlkT (r₀ := r₀) localL stripL leafL M.blocks (coreDirN Ev.P) nC tensPairs tensDir outLeftB repO)
          (coreBlkL (r₀ := r₀) localL stripL leafL M.blocks (coreDirN Ev.P) nC lSup lDir lOut idIdx) v₀.row.node tq
          v₀.row.off v₀.row.ρ v₀.s β)
    (hlen : β + (walkRels carries (isLeafC leafL) (CoreVisit.armCL Wk) (CoreVisit.armCR Wk)
      (CoreVisit.armTL Wk) (CoreVisit.armTR Wk) M.blocks (coreDirN Ev.P) nC
      (CoreVisit.NzF Wk Ev ok D localL stripL leafL) (CoreVisit.DrF Wk Ev ok D localL stripL leafL)
      (CoreVisit.OcF Wk localL stripL leafL oc) v₀.row.node v₀).length ≤ pre.length)
    (triples : Fin M.blocks → List (ℕ × ℕ × Fin (coreDirN Ev.P)))
    (hlt : ∀ col, ∀ x ∈ triples col, x.1 < pre.length ∧ x.2.1 < pre.length)
    (sv : Fin M.blocks → (Fin N → Fin q) → Prop) (ov : Fin M.blocks → Fin nC → (Fin N → Fin q) → Prop)
    (hS : ∀ col z, sv col z ↔ D z ∧ ∃ x ∈ triples col, FoldRel D (fun _ _ => False) lab pre x.1 z ∧
      FoldRel D (fun _ _ => False) lab pre x.2.1 z ∧ CoreVisit.DrF Wk Ev ok D localL stripL leafL v₀ col x.2.2 z)
    (hO : ∀ col K z, ov col K z ↔ D z ∧ CoreVisit.OcF Wk localL stripL leafL oc v₀ col K z) :
    ∀ (B : ℕ) (rel : ℕ → (Fin N → Fin q) → Prop),
      (∀ j < pre.length, rel j = FoldRel D (fun _ _ => False) lab pre j) → pre.length ≤ B →
        BlockRel M.blocks nC (rel := rel) B sv ov →
          DenotesAt D lab B (coreLeafBlock (r₀ := r₀) M.blocks (coreDirN Ev.P) nC triples
            (β + (walkRels carries (isLeafC leafL) (CoreVisit.armCL Wk) (CoreVisit.armCR Wk)
              (CoreVisit.armTL Wk) (CoreVisit.armTR Wk) M.blocks (coreDirN Ev.P) nC
              (CoreVisit.NzF Wk Ev ok D localL stripL leafL) (CoreVisit.DrF Wk Ev ok D localL stripL leafL)
              (CoreVisit.OcF Wk localL stripL leafL oc) v₀.row.node v₀).length -
              coreWidth M.blocks (coreDirN Ev.P) nC)) rel :=
  denotesAt_coreLeafBlock_of_segment M.blocks (coreDirN Ev.P) nC carries (isLeafC leafL) (CoreVisit.armCL Wk)
    (CoreVisit.armCR Wk) (CoreVisit.armTL Wk) (CoreVisit.armTR Wk)
    (CoreVisit.NzF Wk Ev ok D localL stripL leafL) (CoreVisit.DrF Wk Ev ok D localL stripL leafL)
    (CoreVisit.OcF Wk localL stripL leafL oc) v₀.row.node v₀ pre β
    (relsAt_coreSeg_of_placed pre β tq hL Hs hrefs hfib hplace hlen) hlen triples hlt sv ov hS hO

end Placed

end SymPlGH.Evaluation.Odd.Record
