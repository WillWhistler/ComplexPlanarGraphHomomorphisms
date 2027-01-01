module

public import SymPlGH.Evaluation.Odd.Record.UnionLabTops
public import SymPlGH.Evaluation.Odd.Record.Row.RowRootDefs

/-!
# The segment of the labels of the top labels

Lemma 14.36 (the decoration clause: the fibre `{τ = k}` of the top label of the
second arm), Lemma 14.36, in the labelled frame of Lemma 13.25.

The labels of the top labels at the descriptors `tP` form a segment without readings (`topSeg`): the label `j` is the
label `topLab` of the descriptor `j`. Placed at the end of the segment of the terms, after the directions and before
the root, in the third segment of the labels (`labelsLab_topSeg`), it keeps the places and the readings of all other
labels. So when the base of `unionLabProgram` is the place of the segment, the label of the union at every key other than
the closing keys is the label of the top label at the root token of its offset (`unionLabP_topSeg_keys`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct (CExpr liftBits)
open SymPlGH.Record.Direct.CompileProg (NB BB)

section Segment

variable {Context : Type} {bits : BitEncoding Context} {q r : ℕ} {arity : Context → ℕ} {T : Type}
  {eT : BitEncoding T} (tP : Program Context (List T) bits (listBitEncoding eT))
  (topLab : (x : Context) → T → (Fin (arity x) → Fin q) → Fin r)
  (topQ : Program ((Context × T) × List (Fin q)) (Fin r)
    (prodBitEncoding (prodBitEncoding bits eT) (listBitEncoding (finBitEncoding q))) (finBitEncoding r))
  (topRead : ∀ x t (a : Fin (arity x) → Fin q), topQ.run ((x, t), List.ofFn a) = topLab x t a) (tD : T)

/-- **The segment of the labels of the top labels**: one label per descriptor of `tP`, the label `topLab` of the
descriptor, and no readings. -/
def topSeg : LabelSegment bits q r arity where
  lenP := SymPlGH.Record.Direct.CoreProg.lengthProgram tP
  rdsProgram := constant bits _ []
  lab x ℓ a := topLab x ((tP.run x).getD ℓ tD) a
  queryP := topQ.comp ((((projectFirst _ _).comp (projectFirst _ _)).fanout
      (EvenProg.getDP ((projectSecond _ _).comp (projectFirst _ _)) (tP.comp ((projectFirst _ _).comp
        (projectFirst _ _))) tD)).fanout (projectSecond _ _))
  read x ℓ a := by
    simp only [Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, EvenProg.getDP_run]
    exact topRead x _ a
  rds_lt x lv h := by simp at h

/-- The length of the top segment is the number of top tokens. -/
theorem topSeg_lenP_run (x : Context) :
    (topSeg tP topLab topQ topRead tD).lenP.run x = (tP.run x).length :=
  SymPlGH.Record.Direct.CoreProg.lengthProgram_run _ _

/-- The top segment has no readings. -/
theorem topSeg_rdsP_run (x : Context) : (topSeg tP topLab topQ topRead tD).rdsProgram.run x = [] := rfl

/-- The top segment label at `j` is the top label of the `j`-th top token. -/
theorem topSeg_lab (x : Context) (j : ℕ) (a : Fin (arity x) → Fin q) :
    (topSeg tP topLab topQ topRead tD).lab x j a = topLab x ((tP.run x).getD j tD) a := rfl

/-- **A segment without readings is congruent.** -/
theorem topSeg_congruent (op : Fin q → Fin q → Fin q → Fin q) (D : (x : Context) → (Fin (arity x) → Fin q) → Prop) :
    (topSeg tP topLab topQ topRead tD).Congruent op D := by
  intro x lv h
  simp [topSeg_rdsP_run] at h

/-- **The label of the top label `j`** placed at the end of the segment of the terms, after the segments of the legs,
the last letters and the directions and before the root, in the third segment: the label `topLab` of the descriptor
`j`. -/
theorem labelsLab_topSeg (W K Lg Ls Dg TS R : LabelSegment bits q r arity) (x : Context) {j : ℕ}
    (hj : j < (tP.run x).length) (a : Fin (arity x) → Fin q) :
    labelsLab W K ((Lg.append (Ls.append (Dg.append (TS.append (topSeg tP topLab topQ topRead tD))))).append R) x
        (W.lenP.run x + (K.lenP.run x + (Lg.lenP.run x + (Ls.lenP.run x + (Dg.lenP.run x + (TS.lenP.run x + j))))))
        a =
      topLab x (tP.run x)[j] a := by
  rw [← Nat.add_assoc, labelsLab_third]
  have hlt : Lg.lenP.run x + (Ls.lenP.run x + (Dg.lenP.run x + (TS.lenP.run x + j))) <
      (Lg.append (Ls.append (Dg.append (TS.append (topSeg tP topLab topQ topRead tD))))).lenP.run x := by
    simp only [LabelSegment.append_lenP_run, topSeg_lenP_run]
    omega
  rw [LabelSegment.append_lab_first _ _ x hlt, LabelSegment.append_lab_second, LabelSegment.append_lab_second,
    LabelSegment.append_lab_second, LabelSegment.append_lab_second, topSeg_lab, List.getD_eq_getElem _ _ hj]

end Segment

section Keys

variable {H : Type} [Group H] [Fintype H] [DecidableEq H] {E A Ctx : Type} (eE : BitEncoding E) (eA : BitEncoding A)
  {bits : BitEncoding Ctx} (toksP : Program E (List A) eE (listBitEncoding eA))
  (tagP startP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB)
  (inPtP outPtP : Program (E × ℕ) H (prodBitEncoding eE NB) (liftBits H))
  (islCP : Program (E × ℕ) Bool (prodBitEncoding eE NB) BB)
  (kindP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB)
  {G : Type} (eG : BitEncoding G)
  (offAtP mAtP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB) (jbP : Program (E × ℕ) G (prodBitEncoding eE NB) eG)
  (coresP : Program E (List (ℕ × ℕ × ℕ × H)) eE (listBitEncoding (coreDataBits H)))
  (sitesP : Program ((ℕ × ℕ × ℕ × H) × E) (List (ℕ × H × G × ℕ)) (prodBitEncoding (coreDataBits H) eE)
    (listBitEncoding (stripSiteBits eG)))
  (dummy : ℕ × H × G × ℕ) (ctxP : Program E Ctx eE bits) (BaseP : Program Ctx ℕ bits NB)
  (tP : Program Ctx (List (ℕ × ℕ × H)) bits (listBitEncoding (topDescBits H)))
  {q r : ℕ} {arity : Ctx → ℕ}

/-- **The label of the union at every key other than the closing keys is the label of the top label of its root
token** (Lemma 14.36, the decoration clause), with the top labels at the end of the segment of the terms: under the
premises of `unionLabP_withTops_keys`, when the base of `unionLabProgram` is the place of the segment of the top labels. -/
theorem unionLabP_topSeg_keys (topLab : (x : Ctx) → ℕ × ℕ × H → (Fin (arity x) → Fin q) → Fin r)
    (topQ : Program ((Ctx × (ℕ × ℕ × H)) × List (Fin q)) (Fin r)
      (prodBitEncoding (prodBitEncoding bits (topDescBits H)) (listBitEncoding (finBitEncoding q)))
      (finBitEncoding r))
    (topRead : ∀ x t (a : Fin (arity x) → Fin q), topQ.run ((x, t), List.ofFn a) = topLab x t a) (tD : ℕ × ℕ × H)
    (W K Lg Ls Dg TS R : LabelSegment bits q r arity) (e : E)
    (hsites : ∀ y e, sitesP.run (y, e) =
      (coreStripSitesProgram eE eA toksP tagP startP inPtP outPtP islCP kindP eG offAtP mAtP jbP).run (y, e))
    (htP : tP.run (ctxP.run e) = (coresP.run e).flatMap fun y =>
      (coreTopDescsProgram eE eA toksP tagP startP inPtP outPtP islCP kindP).run (y, e))
    (hltD : ∀ d ∈ tP.run (ctxP.run e), d.2.1 < (toksP.run e).length)
    (hinj : ∀ t < (toksP.run e).length, kindP.run (e, t) = 2 →
      ∀ t' < (toksP.run e).length, kindP.run (e, t') = 2 → offAtP.run (e, t') = offAtP.run (e, t) → t' = t)
    (hbase : BaseP.run (ctxP.run e) = W.lenP.run (ctxP.run e) + (K.lenP.run (ctxP.run e) + (Lg.lenP.run (ctxP.run e) +
      (Ls.lenP.run (ctxP.run e) + (Dg.lenP.run (ctxP.run e) + TS.lenP.run (ctxP.run e))))))
    (htop : ∀ d d' : ℕ × ℕ × H, d.2 = d'.2 → topLab (ctxP.run e) d = topLab (ctxP.run e) d')
    {a : ℕ × H × G × ℕ} (ha : a ∈ (coreWtKeysProgram coresP sitesP dummy).run e) (h0 : a.1 ≠ dummy.1)
    (z : Fin (arity (ctxP.run e)) → Fin q) :
    labelsLab W K ((Lg.append (Ls.append (Dg.append (TS.append (topSeg tP topLab topQ topRead tD))))).append R)
        (ctxP.run e) ((unionLabProgram eG toksP kindP offAtP ctxP BaseP tP).run (a, e)) z =
      topLab (ctxP.run e) (0, stripRootOf (toksP.run e).length (fun t => kindP.run (e, t))
        (fun t => offAtP.run (e, t)) a.1, a.2.1) z := by
  obtain ⟨p, t, hk, hoff, hmem⟩ := coreWtKeysProgram_mem_top eE eA toksP tagP startP inPtP outPtP islCP kindP eG offAtP mAtP
    jbP coresP sitesP hsites dummy e ha h0
  rw [← htP] at hmem
  have hlt := hltD _ hmem
  have hinj' : ∀ t' < (toksP.run e).length, kindP.run (e, t') = 2 → offAtP.run (e, t') = offAtP.run (e, t) →
      t' = t := fun t' ht' hk' ho => hinj t hlt hk t' ht' hk' ho
  obtain ⟨o, ρ, jb, m⟩ := a
  simp only at hoff hmem ⊢
  subst hoff
  obtain ⟨hpos, h1, h2⟩ := topPosTR_spec hmem
  rw [unionLabProgram_tok eG toksP kindP offAtP ctxP BaseP tP e hlt hk hinj' ρ jb m, hbase]
  simp only [Nat.add_assoc]
  rw [labelsLab_topSeg tP topLab topQ topRead tD W K Lg Ls Dg TS R (ctxP.run e) hpos z,
    stripRootOf_eq _ _ _ hlt hk hinj']
  exact congrFun (htop _ _ (Prod.ext h1 h2)) z

end Keys

end SymPlGH.Evaluation.Odd.Record
