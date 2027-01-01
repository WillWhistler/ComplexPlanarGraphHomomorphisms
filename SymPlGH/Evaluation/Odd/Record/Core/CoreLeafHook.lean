module

public import SymPlGH.Evaluation.Odd.Record.Core.CoreSegmentPlaced
public import SymPlGH.Evaluation.Odd.Record.Core.CoreSupportIsland

/-!
# The block of an island core from the entry of its hook

Lemma 14.37 (`J = d_Q^(-1/2) x_(i_0) Λ_N(w)`; the support of the
column of `J` is the union, over the values `l` of the bounded closure data, of the intersections of the fibre
`{closure data = l}` with the classes on which `Λ_N^l(w) ≠ 0`), Lemma 14.36 ( at an island coefficient).

An island core `cl ; U` is visited by the walk of the supports as a leaf. Its nested fold starts at the enlarged root
`U`, the second arm of the core (`CoreVisit.armCR`): read at the lifts at its right lift, at the label and the twist
`1`, after the word nodes and on the variables of the closure `cl` (`islandHPL`, Section 14). When the
evaluator recognises the local maps and the word subdivisions by the tests of the labels, the directions of the root of
the nested fold are those of the entry of the root in the identity of Lemma 14.37, so the support of the core read off
its hook is the union of `coreTriples` of the fibres of the closure reading and of the input letter, read in the datum
at its left lift, and the direction fibres of the root of the nested fold (`coreRoot_support_iff`). With the segment
of the nested fold placed among the definitions before the nodes, the block of the core denotes the support of the
core read off its hook and the output classes of the root, in the form of the field `leaves` of the fold of the
supports (`denotesAt_coreLeafBlock_of_hook`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.Record.Direct (CExpr)
open SymPlGH.Evaluation.Summation (FramePiece FoldDef FoldDefs DenotesAt FibreRef FoldRel)

section Hook

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] {readers : Fin n → ℕ} {d : ℕ}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))} {N q r₀ : ℕ}
  (Wk : CoreWalk R S H d mv (Fin N → Fin q)) (Ev : CoreEval Wk M hsize Λ val)
  (ok : H → Fin M.blocks → Prop) (D : (Fin N → Fin q) → Prop)
  (localL stripL leafL : ℕ → Bool) {Tab : EvenTables M hsize Λ val} (Rd : ReadTables Ev.P Tab) (closeL : ℕ → Bool)
  (lift : Fin n → H) (tySel : List (Σ a : Fin n, Fin (readers a)) → H → SelWord R)

/-- **The support of a core read off its hook is the union over the root of its nested fold**
(Lemmas 14.36 and 14.37; Section 14): when the evaluator at the lifts tests the local maps and the word subdivisions
by the labels, the closure is recognised as local and the enlarged root is a node read by the evaluator, a support
read off the hook at the lifts of the core at the input selection `σ`, whose letter is read in the datum by `tyL`, is
the union over `coreTriples` of the fibres of the two readings and the direction fibres of the second arm of the
core. -/
theorem coreRoot_support_iff (hEvL : Ev.isLocal = isLocalC closeL localL) (hEvS : Ev.isStripP = isStripC stripL)
    (v : CoreVisit.Of Wk) (cl U : CExpr S) (hcl : isLocalC closeL localL cl = true)
    (hkU : IsEntryKind (coreKind localL stripL leafL U))
    (σ : (z : Fin N → Fin q) → (Wk.AL z).Sel) (sv' : Fin M.blocks → (Fin N → Fin q) → Prop)
    (hsv : ∀ col z, sv' col z ↔ ok v.row.ρ col ∧ D z ∧ ∃ g r,
      islandHPL Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws lift (Wk.AL z) Ev.P Rd tySel closeL localL stripL (Ev.LH z)
        (Ev.SH z) (Ev.PH z) (.comp cl U) (v.row.y z) v.row.off v.row.ρ (σ z) (v.sv z) col = some (some (g, r)))
    (rel : ℕ → (Fin N → Fin q) → Prop)
    (inL : (Fin N → Fin q) → Σ a : Fin n, Fin (readers a)) (hσ : ∀ z, D z → (Wk.AL z).den (σ z) = [inL z])
    (tyL : (Σ a : Fin n, Fin (readers a)) → Σ a : Fin R.letters, Fin (R.readerCount a))
    (htyL : ∀ x, tySel [x] (leftLift lift [x.1] v.row.ρ) = [tyL x])
    (selVals : List (Σ a : Fin n, Fin (readers a))) (selIdx : (Σ a : Fin n, Fin (readers a)) → ℕ)
    (hmemS : ∀ z, D z → inL z ∈ selVals) (hfibS : ∀ s ∈ selVals, ∀ z, rel (selIdx s) z ↔ D z ∧ inL z = s)
    {α : Type} (clVals : List α) (clR : (Fin N → Fin q) → α) (clIdx : α → ℕ) (clT : α → Ev.P.LEntry)
    (hclT : ∀ z, D z → Ev.LH z cl ((v.row.y z).take (nVars cl)) v.row.off v.row.ρ 1 1 = clT (clR z))
    (hmemC : ∀ z, D z → clR z ∈ clVals) (hfibC : ∀ a ∈ clVals, ∀ z, rel (clIdx a) z ↔ D z ∧ clR z = a) :
    ∀ col z, sv' col z ↔ D z ∧ ∃ x ∈ coreTriples Ev.P Rd clVals clIdx clT selVals selIdx tyL col, rel x.1 z ∧
      rel x.2.1 z ∧ CoreVisit.DrF Wk Ev ok D localL stripL leafL (CoreVisit.armCR Wk v cl U) col x.2.2 z := by
  have hk₀ : coreKind localL stripL leafL (CoreVisit.armCR Wk v cl U).row.node = .leaf ∨
      coreKind localL stripL leafL (CoreVisit.armCR Wk v cl U).row.node = .local ∨
      coreKind localL stripL leafL (CoreVisit.armCR Wk v cl U).row.node = .strip ∨
      coreKind localL stripL leafL (CoreVisit.armCR Wk v cl U).row.node = .tensor := hkU
  have e := nzF_of_kind_entry Wk Ev ok D localL stripL leafL (CoreVisit.armCR Wk v cl U) hk₀
  refine coreSupport_iff Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws lift Ev.P Rd tySel closeL localL stripL D Wk.AL
    (ok v.row.ρ) cl U hcl Ev.LH Ev.SH Ev.PH v.row.y v.row.off v.row.ρ σ v.sv sv' rel
    (CoreVisit.DrF Wk Ev ok D localL stripL leafL (CoreVisit.armCR Wk v cl U)) hsv inL hσ tyL htyL selVals selIdx
    hmemS hfibS clVals clR clIdx clT hclT hmemC hfibC
    (CoreVisit.topOf Wk (CoreVisit.armCR Wk v cl U)) (fun _ => 1) (fun col i z => ?_)
  rw [e.2]
  unfold CoreVisit.entryDir CoreVisit.entryOf
  simp only [CoreEval.eval, hEvL, hEvS]
  rfl

/-- **The block of an island core read off its hook** (Lemmas 14.36 and 14.37), in the form of the field `leaves`
of the fold of the supports: when the segment of the nested fold from the second arm of the core is placed among the
definitions before the nodes (`relsAt_coreSeg_of_placed`), the support of the core is read off the hook at the lifts
as in `coreRoot_support_iff`, with the readings of the input letter and of the closure fibres of the definitions before
the nodes, and the output classes of the core are those of the root of the nested fold. -/
theorem denotesAt_coreLeafBlock_of_hook {lab : ℕ → (Fin N → Fin q) → Fin r₀} {nC : ℕ}
    {oc : CoreVisit.Of Wk → Fin M.blocks → Fin nC → (Fin N → Fin q) → Prop} {carries : Fin S.coupons → Bool}
    {lSup : CExpr S → ℕ → ℕ → H → H → Fin M.blocks → List (List ℕ)}
    {lDir : CExpr S → ℕ → ℕ → H → H → Fin M.blocks → Fin (coreDirN Ev.P) → List (List ℕ)}
    {lOut : CExpr S → ℕ → ℕ → H → H → Fin M.blocks → Fin nC → List (List ℕ)}
    {idIdx : CExpr S → ℕ → H → H → Fin M.blocks → Fin nC → ℕ}
    {locSup : CExpr S → ℕ → H → H → ℕ → Fin M.blocks → List (ℕ × Fin (coreDirN Ev.P))}
    {locDir : CExpr S → ℕ → H → H → ℕ → Fin M.blocks → Fin (coreDirN Ev.P) → List (ℕ × Fin (coreDirN Ev.P))}
    {wtIdx : CExpr S → ℕ → H → H → Fin M.blocks → Fin nC → ℕ} {repB : Fin nC → Fin M.blocks}
    {sLab : CExpr S → ℕ → H → H → ℕ → Fin M.blocks → ℕ} {dcode : Fin (coreDirN Ev.P) → Fin r₀}
    {tensPairs : CExpr S → ℕ → H → H → List (Fin (coreDirN Ev.P) × Fin (coreDirN Ev.P))}
    {tensDir : CExpr S → ℕ → H → H → Fin (coreDirN Ev.P) → List (Fin (coreDirN Ev.P) × Fin (coreDirN Ev.P))}
    {outLeftB : Fin (coreDirN Ev.P) → Fin M.blocks} {repO : Fin nC → Fin M.blocks}
    (hEvL : Ev.isLocal = isLocalC closeL localL) (hEvS : Ev.isStripP = isStripC stripL)
    (v : CoreVisit.Of Wk) (cl U : CExpr S) (hcl : isLocalC closeL localL cl = true)
    (hkU : IsEntryKind (coreKind localL stripL leafL U)) {Lb : ℕ} (pre : FoldDefs r₀) (β tq : ℕ) (hL : Lb ≤ β)
    (Hs : CoreSegHyps Wk Ev ok D localL stripL leafL oc carries lab lSup lDir lOut idIdx locSup locDir wtIdx
      repB sLab dcode tensPairs tensDir outLeftB repO Lb (FoldRel D (fun _ _ => False) lab pre)
      (CoreVisit.armCR Wk v cl U, tq, β))
    (hrefs : ∀ i (h : i < pre.length), ∀ pc ∈ pre[i].1, pc.1 = [] ∧ ∀ j ∈ pc.2, j < i)
    (hfib : ∀ i (h : i < pre.length), ∀ ref ∈ pre[i].2, ref.1 < i)
    (hplace : (pre.drop β).take (walkRels carries (isLeafC leafL) (CoreVisit.armCL Wk) (CoreVisit.armCR Wk)
      (CoreVisit.armTL Wk) (CoreVisit.armTR Wk) M.blocks (coreDirN Ev.P) nC
      (CoreVisit.NzF Wk Ev ok D localL stripL leafL) (CoreVisit.DrF Wk Ev ok D localL stripL leafL)
      (CoreVisit.OcF Wk localL stripL leafL oc) U (CoreVisit.armCR Wk v cl U)).length =
        siteDefs (coreWidth M.blocks (coreDirN Ev.P) nC) Wk.inProgram Wk.outP carries (isLeafC leafL)
          (coreBlkC localL stripL leafL M.blocks (coreDirN Ev.P) nC locSup locDir wtIdx repB sLab dcode)
          (coreBlkT (r₀ := r₀) localL stripL leafL M.blocks (coreDirN Ev.P) nC tensPairs tensDir outLeftB repO)
          (coreBlkL (r₀ := r₀) localL stripL leafL M.blocks (coreDirN Ev.P) nC lSup lDir lOut idIdx) U tq
          (v.row.off + nWord cl) v.row.ρ 1 β)
    (hlen : β + (walkRels carries (isLeafC leafL) (CoreVisit.armCL Wk) (CoreVisit.armCR Wk)
      (CoreVisit.armTL Wk) (CoreVisit.armTR Wk) M.blocks (coreDirN Ev.P) nC
      (CoreVisit.NzF Wk Ev ok D localL stripL leafL) (CoreVisit.DrF Wk Ev ok D localL stripL leafL)
      (CoreVisit.OcF Wk localL stripL leafL oc) U (CoreVisit.armCR Wk v cl U)).length ≤ pre.length)
    (σ : (z : Fin N → Fin q) → (Wk.AL z).Sel) (sv : Fin M.blocks → (Fin N → Fin q) → Prop)
    (hsv : ∀ col z, sv col z ↔ ok v.row.ρ col ∧ D z ∧ ∃ g r,
      islandHPL Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws lift (Wk.AL z) Ev.P Rd tySel closeL localL stripL (Ev.LH z)
        (Ev.SH z) (Ev.PH z) (.comp cl U) (v.row.y z) v.row.off v.row.ρ (σ z) (v.sv z) col = some (some (g, r)))
    (inL : (Fin N → Fin q) → Σ a : Fin n, Fin (readers a)) (hσ : ∀ z, D z → (Wk.AL z).den (σ z) = [inL z])
    (tyL : (Σ a : Fin n, Fin (readers a)) → Σ a : Fin R.letters, Fin (R.readerCount a))
    (htyL : ∀ x, tySel [x] (leftLift lift [x.1] v.row.ρ) = [tyL x])
    (selVals : List (Σ a : Fin n, Fin (readers a))) (selIdx : (Σ a : Fin n, Fin (readers a)) → ℕ)
    (hmemS : ∀ z, D z → inL z ∈ selVals)
    (hfibS : ∀ s ∈ selVals, ∀ z, FoldRel D (fun _ _ => False) lab pre (selIdx s) z ↔ D z ∧ inL z = s)
    (hS : ∀ s ∈ selVals, selIdx s < pre.length)
    {α : Type} (clVals : List α) (clR : (Fin N → Fin q) → α) (clIdx : α → ℕ) (clT : α → Ev.P.LEntry)
    (hclT : ∀ z, D z → Ev.LH z cl ((v.row.y z).take (nVars cl)) v.row.off v.row.ρ 1 1 = clT (clR z))
    (hmemC : ∀ z, D z → clR z ∈ clVals)
    (hfibC : ∀ a ∈ clVals, ∀ z, FoldRel D (fun _ _ => False) lab pre (clIdx a) z ↔ D z ∧ clR z = a)
    (hC : ∀ a ∈ clVals, clIdx a < pre.length)
    (ov : Fin M.blocks → Fin nC → (Fin N → Fin q) → Prop)
    (hO : ∀ col K z, ov col K z ↔ D z ∧ CoreVisit.OcF Wk localL stripL leafL oc (CoreVisit.armCR Wk v cl U) col K z) :
    ∀ (B : ℕ) (rel : ℕ → (Fin N → Fin q) → Prop),
      (∀ j < pre.length, rel j = FoldRel D (fun _ _ => False) lab pre j) → pre.length ≤ B →
        BlockRel M.blocks nC (rel := rel) B sv ov →
          DenotesAt D lab B (coreLeafBlock (r₀ := r₀) M.blocks (coreDirN Ev.P) nC
            (coreTriples Ev.P Rd clVals clIdx clT selVals selIdx tyL)
            (β + (walkRels carries (isLeafC leafL) (CoreVisit.armCL Wk) (CoreVisit.armCR Wk)
              (CoreVisit.armTL Wk) (CoreVisit.armTR Wk) M.blocks (coreDirN Ev.P) nC
              (CoreVisit.NzF Wk Ev ok D localL stripL leafL) (CoreVisit.DrF Wk Ev ok D localL stripL leafL)
              (CoreVisit.OcF Wk localL stripL leafL oc) U (CoreVisit.armCR Wk v cl U)).length -
              coreWidth M.blocks (coreDirN Ev.P) nC)) rel :=
  denotesAt_coreLeafBlock_of_placed pre β tq hL Hs hrefs hfib hplace hlen
    (coreTriples Ev.P Rd clVals clIdx clT selVals selIdx tyL)
    (fun col x hx => by
      obtain ⟨a, ha, s, hs, h1, h2, -⟩ := (mem_coreTriples Ev.P Rd).mp hx
      exact ⟨by rw [h1]; exact hC a ha, by rw [h2]; exact hS s hs⟩)
    sv ov (coreRoot_support_iff Wk Ev ok D localL stripL leafL Rd closeL lift tySel hEvL hEvS v cl U hcl hkU
      σ sv hsv (FoldRel D (fun _ _ => False) lab pre) inL hσ tyL htyL selVals selIdx hmemS hfibS clVals clR clIdx clT
      hclT hmemC hfibC) hO

end Hook

end SymPlGH.Evaluation.Odd.Record
