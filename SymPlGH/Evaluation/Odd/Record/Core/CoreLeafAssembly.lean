module

public import SymPlGH.Evaluation.Odd.Record.Core.CoreSegAssembly
public import SymPlGH.Evaluation.Odd.Record.Core.CoreLeafHook

/-!
# The block of an island core from its readings

Lemma 14.36 (the support of the enlarged root row `u_c` of Lemma 14.37, and
that of the column of `J`), Lemma 14.37 (the support of the column of `J` is
the union, over the values `l` of the bounded closure data (the readings on `b_N` and on `N`), of the intersections of
the fibre `{closure data = l}` with the classes on which `Λ_N^l(w) ≠ 0`), with the quotient lemma of Lemma 12.4.

The block of an island core `cl ; U` in the fold of the supports is the union (Lemma 14.37) over the triples of a
value of its closure reading, an input letter and a direction of its enlarged root (`coreTriples`).
The two readings of the
core are read through their fibres in the second segment of the labels, as the readings of its nested fold
(`coreRead_fibre`): the input letter at the place `posR tin`, with the values of the shape of the input letters, and the
closure at the place `posR tcl`, with its codes followed by its turn tuple. With the identities of the nested fold of
the core (`CoreSegHyps`, from `coreSegHyps_route`) and its segment placed among the definitions before the nodes, the
block denotes the support of the core read off its hook and its output classes (`denotesAt_coreLeafBlock_route`), in
the form of the field `leaves` of the fold of the supports.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH SymPlGH.Core SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct (CExpr)
open SymPlGH.Evaluation.Summation (FoldDefs DenotesAt FoldRel)
open EvenProg (rootAt)

section Route

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] {readers : Fin n → ℕ} {d : ℕ}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}
  {Context : Type} {bits : BitEncoding Context} {q r : ℕ} {arity : Context → ℕ} {Δ Θ : Type}
  {eΔ : BitEncoding Δ} {eΘ : BitEncoding Θ}

/-- **The block of an island core denotes its support and its output classes** (Lemmas 14.36 and 14.37), in the
form of the field `leaves` of the fold of the supports: the union of `coreTriples` over the values of the closure
reading at the place `posR tcl` (its table read off the table `lhT` of the closure at the label and the twist `1`) and
the input letters at the place `posR tin`, and the directions of the root of the nested fold, whose segment is placed
at `β` among the definitions before the nodes, when the identities of the nested fold hold (`Hs`), the support of the
core is read off its hook at the lifts (`hsv`) and its output classes are those of its enlarged root (`hO`). -/
theorem denotesAt_coreLeafBlock_route (W F : LabelSegment bits q r arity) (Kd : DescLabels bits q r arity eΔ eΘ)
    (D : (x : Context) → (Fin (arity x) → Fin q) → Prop) (x : Context) (pre : FoldDefs r)
    (hpre : fibreDefs id (labelsRds W Kd.segment F x) <+: pre)
    (Wk : CoreWalk R S H d mv (Fin (arity x) → Fin q)) (Ev : CoreEval Wk M hsize Λ val)
    (ok : H → Fin M.blocks → Prop) (closeL localL stripL leafL : ℕ → Bool) {nC : ℕ} {carries : Fin S.coupons → Bool}
    {oc : CoreVisit.Of Wk → Fin M.blocks → Fin nC → (Fin (arity x) → Fin q) → Prop}
    {Tab : EvenTables M hsize Λ val} (Rd : ReadTables Ev.P Tab) (lift : Fin n → H)
    (tySel : List (Σ a : Fin n, Fin (readers a)) → H → SelWord R)
    (v : CoreVisit.Of Wk) (l : ℕ) (s t : ℕ × Bool) (U : CExpr S) (hclose : closeL l = true)
    (hdisj : ∀ l, stripL l = true → closeL l = false ∧ localL l = false) (hU : EnlargedC localL stripL leafL U)
    (tq β : ℕ) {Lb : ℕ} (hL : Lb ≤ β)
    {Kmax Omax : ℕ} (ξ : ℕ → CoreShape Kmax Omax) (posR : ℕ → ℕ) (tin tcl : ℕ)
    (hcount : ∀ ξ' : CoreShape Kmax Omax, shapeCount readers d ξ' ≤ r)
    (turnsL turnsProgram : CExpr S → ℕ → H → (Fin (arity x) → Fin q) → List (Fin d))
    (lhT : CExpr S → ℕ → H → H → CoreValue readers d → Ev.P.LEntry)
    (phT : CExpr S → ℕ → H → H → CoreValue readers d → Fin M.blocks → Ev.P.Entry)
    (HE : CoreEvalTables Wk Ev (D x) closeL localL stripL leafL turnsL turnsProgram lhT phT)
    {lSup : CExpr S → ℕ → ℕ → H → H → Fin M.blocks → List (List ℕ)}
    {lDir : CExpr S → ℕ → ℕ → H → H → Fin M.blocks → Fin (coreDirN Ev.P) → List (List ℕ)}
    {lOut : CExpr S → ℕ → ℕ → H → H → Fin M.blocks → Fin nC → List (List ℕ)}
    {idIdx : CExpr S → ℕ → H → H → Fin M.blocks → Fin nC → ℕ}
    {locSup : CExpr S → ℕ → H → H → ℕ → Fin M.blocks → List (ℕ × Fin (coreDirN Ev.P))}
    {locDir : CExpr S → ℕ → H → H → ℕ → Fin M.blocks → Fin (coreDirN Ev.P) → List (ℕ × Fin (coreDirN Ev.P))}
    {wtIdx : CExpr S → ℕ → H → H → Fin M.blocks → Fin nC → ℕ} {repB : Fin nC → Fin M.blocks}
    {sLab : CExpr S → ℕ → H → H → ℕ → Fin M.blocks → ℕ} {dcode : Fin (coreDirN Ev.P) → Fin r}
    {tensPairs : CExpr S → ℕ → H → H → List (Fin (coreDirN Ev.P) × Fin (coreDirN Ev.P))}
    {tensDir : CExpr S → ℕ → H → H → Fin (coreDirN Ev.P) → List (Fin (coreDirN Ev.P) × Fin (coreDirN Ev.P))}
    {outLeftB : Fin (coreDirN Ev.P) → Fin M.blocks} {repO : Fin nC → Fin M.blocks}
    (Hs : CoreSegHyps Wk Ev ok (D x) localL stripL leafL oc carries (labelsLab W Kd.segment F x) lSup lDir lOut
      idIdx locSup locDir wtIdx repB sLab dcode tensPairs tensDir outLeftB repO Lb
      (FoldRel (D x) (fun _ _ => False) (labelsLab W Kd.segment F x) pre)
      (CoreVisit.armCR Wk v (.table l s t) U, tq, β))
    (hrefs : ∀ i (h : i < pre.length), ∀ pc ∈ pre[i].1, pc.1 = [] ∧ ∀ j ∈ pc.2, j < i)
    (hfib : ∀ i (h : i < pre.length), ∀ ref ∈ pre[i].2, ref.1 < i)
    (hplace : (pre.drop β).take (walkRels carries (isLeafC leafL) (CoreVisit.armCL Wk) (CoreVisit.armCR Wk)
      (CoreVisit.armTL Wk) (CoreVisit.armTR Wk) M.blocks (coreDirN Ev.P) nC
      (CoreVisit.NzF Wk Ev ok (D x) localL stripL leafL) (CoreVisit.DrF Wk Ev ok (D x) localL stripL leafL)
      (CoreVisit.OcF Wk localL stripL leafL oc) U (CoreVisit.armCR Wk v (.table l s t) U)).length =
        siteDefs (coreWidth M.blocks (coreDirN Ev.P) nC) Wk.inProgram Wk.outP carries (isLeafC leafL)
          (coreBlkC localL stripL leafL M.blocks (coreDirN Ev.P) nC locSup locDir wtIdx repB sLab dcode)
          (coreBlkT (r₀ := r) localL stripL leafL M.blocks (coreDirN Ev.P) nC tensPairs tensDir outLeftB repO)
          (coreBlkL (r₀ := r) localL stripL leafL M.blocks (coreDirN Ev.P) nC lSup lDir lOut idIdx) U tq
          (v.row.off + nWord (CExpr.table (S := S) l s t)) v.row.ρ 1 β)
    (hlen : β + (walkRels carries (isLeafC leafL) (CoreVisit.armCL Wk) (CoreVisit.armCR Wk)
      (CoreVisit.armTL Wk) (CoreVisit.armTR Wk) M.blocks (coreDirN Ev.P) nC
      (CoreVisit.NzF Wk Ev ok (D x) localL stripL leafL) (CoreVisit.DrF Wk Ev ok (D x) localL stripL leafL)
      (CoreVisit.OcF Wk localL stripL leafL oc) U (CoreVisit.armCR Wk v (.table l s t) U)).length ≤ pre.length)
    (σ : (z : Fin (arity x) → Fin q) → (Wk.AL z).Sel) (sv : Fin M.blocks → (Fin (arity x) → Fin q) → Prop)
    (hsv : ∀ col z, sv col z ↔ ok v.row.ρ col ∧ D x z ∧ ∃ g r',
      islandHPL Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws lift (Wk.AL z) Ev.P Rd tySel closeL localL stripL (Ev.LH z)
        (Ev.SH z) (Ev.PH z) (.comp (.table l s t) U) (v.row.y z) v.row.off v.row.ρ (σ z) (v.sv z) col =
          some (some (g, r')))
    (inL : (Fin (arity x) → Fin q) → Σ a : Fin n, Fin (readers a)) (hσ : ∀ z, D x z → (Wk.AL z).den (σ z) = [inL z])
    (tyL : (Σ a : Fin n, Fin (readers a)) → Σ a : Fin R.letters, Fin (R.readerCount a))
    (htyL : ∀ x', tySel [x'] (leftLift lift [x'.1] v.row.ρ) = [tyL x'])
    (hξin : ξ tin = .inLetter)
    (hposIn : ∃ dsc, (Kd.readP.run x)[posR tin]? = some dsc ∧ Kd.valsProgram.run dsc = shapeCodes readers d r (ξ tin) ∧
      ∀ z, D x z → (Kd.labR x dsc z : ℕ) = valueCode readers d (ξ tin) (coreInValue (d := d) (inL z)))
    (hposCl : ∃ dsc, (Kd.readP.run x)[posR tcl]? = some dsc ∧ Kd.valsProgram.run dsc = shapeCodes readers d r (ξ tcl) ∧
      ∀ z, D x z → (Kd.labR x dsc z : ℕ) = valueCode readers d (ξ tcl)
        (coreClosureValue v (.table l s t) (turnsL (.table l s t) v.row.off v.row.ρ z) z))
    (hξcl : ∃ k : Fin (Kmax + 1), ξ tcl = .closure k ∧ ∀ z, D x z →
      ((v.row.y z).take (nVars (CExpr.table (S := S) l s t)) ++ turnsL (.table l s t) v.row.off v.row.ρ z).length = k)
    (ov : Fin M.blocks → Fin nC → (Fin (arity x) → Fin q) → Prop)
    (hO : ∀ col K z, ov col K z ↔ D x z ∧
      CoreVisit.OcF Wk localL stripL leafL oc (CoreVisit.armCR Wk v (.table l s t) U) col K z) :
    ∀ (B : ℕ) (rel : ℕ → (Fin (arity x) → Fin q) → Prop),
      (∀ j < pre.length, rel j = FoldRel (D x) (fun _ _ => False) (labelsLab W Kd.segment F x) pre j) →
        pre.length ≤ B → BlockRel M.blocks nC (rel := rel) B sv ov →
          DenotesAt (D x) (labelsLab W Kd.segment F x) B (coreLeafBlock (r₀ := r) M.blocks (coreDirN Ev.P) nC
            (coreTriples Ev.P Rd (shapeValues readers d (ξ tcl))
              (coreReadIdx readers d ((secondFibreBaseProgram W).run x) (Kd.segment.rdsProgram.run x) posR ξ tcl)
              (fun a => lhT (.table l s t) v.row.off v.row.ρ 1 (a.1, (Wk.code 1 : ℕ), [])) (readerSlotList readers)
              (fun s' => coreReadIdx readers d ((secondFibreBaseProgram W).run x) (Kd.segment.rdsProgram.run x) posR ξ tin
                (coreInValue s')) tyL)
            (β + (walkRels carries (isLeafC leafL) (CoreVisit.armCL Wk) (CoreVisit.armCR Wk)
              (CoreVisit.armTL Wk) (CoreVisit.armTR Wk) M.blocks (coreDirN Ev.P) nC
              (CoreVisit.NzF Wk Ev ok (D x) localL stripL leafL)
              (CoreVisit.DrF Wk Ev ok (D x) localL stripL leafL)
              (CoreVisit.OcF Wk localL stripL leafL oc) U (CoreVisit.armCR Wk v (.table l s t) U)).length -
              coreWidth M.blocks (coreDirN Ev.P) nC)) rel := by
  have hdisj' : ∀ l, stripL l = true → localL l = false := fun l h => (hdisj l h).2
  have hloc : isLocalC closeL localL (CExpr.table (S := S) l s t) = true := by simp [isLocalC, hclose]
  have hfibLen : (fibreDefs id (labelsRds W Kd.segment F x)).length ≤ pre.length := hpre.length_le
  have hB : (secondFibreBaseProgram W).run x + valueCount (Kd.segment.rdsProgram.run x) ≤ pre.length :=
    le_trans (secondFibreBase_add_valueCount_le W F x Kd.segment) hfibLen
  obtain ⟨dsI, hdsI, hvalsI, hlabI⟩ := hposIn
  obtain ⟨dsC, hdsC, hvalsC, hlabC⟩ := hposCl
  obtain ⟨kC, hξC, hlenC⟩ := hξcl
  have hlistI := coreReadListed_of Kd x hdsI hvalsI (hcount _)
  have hlistC := coreReadListed_of Kd x hdsC hvalsC (hcount _)
  have hmemI : ∀ z, D x z → coreInValue (d := d) (inL z) ∈ shapeValues readers d (ξ tin) := fun z _ => by
    rw [hξin]
    exact coreInValue_mem _
  have hmemC : ∀ z, D x z →
      coreClosureValue v (.table l s t) (turnsL (.table l s t) v.row.off v.row.ρ z) z ∈
        shapeValues readers d (ξ tcl) :=
    fun z hz => by
      rw [hξC]
      exact coreClosureValue_mem v _ _ z kC (hlenC z hz)
  refine denotesAt_coreLeafBlock_of_hook Wk Ev ok (D x) localL stripL leafL Rd closeL lift tySel HE.hEvL HE.hEvS v
    (.table l s t) U hloc (isEntryKind_of_enlargedC hdisj' hU) pre β tq hL Hs hrefs hfib hplace hlen σ sv hsv inL hσ
    tyL htyL (readerSlotList readers)
    (fun s' => coreReadIdx readers d ((secondFibreBaseProgram W).run x) (Kd.segment.rdsProgram.run x) posR ξ tin (coreInValue s'))
    (fun z _ => mem_readerSlotList readers (inL z)) (fun s' _ z => ?_) (fun s' _ => ?_)
    (shapeValues readers d (ξ tcl))
    (fun z => coreClosureValue v (.table l s t) (turnsL (.table l s t) v.row.off v.row.ρ z) z)
    (coreReadIdx readers d ((secondFibreBaseProgram W).run x) (Kd.segment.rdsProgram.run x) posR ξ tcl)
    (fun a => lhT (.table l s t) v.row.off v.row.ρ 1 (a.1, (Wk.code 1 : ℕ), []))
    (fun z hz => HE.hLH z hz _ _ v.row.off v.row.ρ 1 1 hloc (by simp [nVars_table])) hmemC
    (fun a ha z => coreRead_fibre W F Kd D x hpre (hcount _) hdsC hvalsC _ hlabC hmemC ha z)
    (fun a ha => lt_of_lt_of_le (coreReadIdx_lt readers d _ _ posR ξ hlistC ha) hB) ov hO
  · have hs : coreInValue (d := d) s' ∈ shapeValues readers d (ξ tin) := by
      rw [hξin]
      exact coreInValue_mem _
    refine (coreRead_fibre W F Kd D x hpre (hcount _) hdsI hvalsI _ hlabI hmemI hs z).trans ?_
    constructor
    · rintro ⟨hz, h⟩
      refine ⟨hz, ?_⟩
      simp only [coreInValue, Prod.mk.injEq, List.cons.injEq, and_true, true_and] at h
      exact h
    · rintro ⟨hz, rfl⟩
      exact ⟨hz, rfl⟩
  · have hs : coreInValue (d := d) s' ∈ shapeValues readers d (ξ tin) := by
      rw [hξin]
      exact coreInValue_mem _
    exact lt_of_lt_of_le (coreReadIdx_lt readers d _ _ posR ξ hlistI hs) hB

end Route

end SymPlGH.Evaluation.Odd.Record
