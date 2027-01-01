module

public import SymPlGH.Paper.Section14CompositeDiscsChecks
public import SymPlGH.Paper.Section14CompositeSourcesRun
public import SymPlGH.Paper.Section14RecordPlusRunsFaceSlots
public import SymPlGH.Paper.Section14RecordMoveSizeForms

/-!
# The discs of the nodes along the run (Section 14.10, Lemma 14.43, the proof)

The nodes are checked in a final record `R` that extends the record in which they were written and has the
properties of a record of the run (`Record.DiscHyps`): its run invariants, covered by the catalogue, the shape of its
expressions for their targets, the hypotheses of the values, no colour among the letters of the items, and split
readout leaves in its detached trees. A move keeps the nodes checked (`MoveSpecDisc`): it appends nodes, checks its
new critical nodes (the maps applied to nodes, the composites and the maps of rotations), and the maps of its stored
forms are not loose (`Record.FormsFirm`), so that a rotation of a form finds the disc of its map. The other nodes are
checked by their shapes (`nodeDisc_of_not_critical`). So along the run every node of every record is checked
(`runMoves_disc`, `recordRun_disc`), and every node that is not loose has its disc (`Record.discAt_isSome`), the
content of every face in particular (`Record.discAt_content`): this is the disc of the root used in
`closedValue_eq_cplus_mul_disc`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14Record SymPlGH.Decision.Even.Exist

section Hyps

variable {P : PlusData} (Cat : PlusCatalogue P) (dimE : ℕ → ℕ) (K : RecordKit) (wk : ℕ → Word) (m : ℕ)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)

/-- **The properties of a final record** in which the discs are read: the invariants of the run, covered by the
catalogue, the shape of the expressions for their targets, the hypotheses of the values, no colour among the letters
of the items, and the readout leaves of the detached trees split. -/
structure Record.DiscHyps (R : Record) : Prop where
  run : RunInv K R
  covered : R.Covered Cat K
  shape : ExprsTgtShape R.exprs
  value : ValueHyps Cat dimE K wk m leg R
  noColour : NoColourLegs Cat K R
  readouts : ∀ e ∈ R.exprs, ∀ t w, e = .detached t w → ∀ o ∈ t.readoutLeaves,
    ReadoutShape R.program o.2.2.2 o.2.2.1

/-- **A node is checked**: in every final record, it is checked. -/
def Record.DiscOK (R : Record) (j : ℕ) : Prop :=
  Record.DiscHyps Cat dimE K wk m leg R → Record.NodeDisc Cat leg K R j

/-- **The stored forms are banked and their maps are not loose, and the first node is not loose**, read in every
final record that extends the record. -/
def Record.FormsFirm (bank : Bool → ℕ → Prop) (r : Record) : Prop :=
  (∀ fm ∈ r.forms, fm.Banked bank ∧ ∀ R, r.Extends R → Record.DiscHyps Cat dimE K wk m leg R → ¬ Record.Loose R fm.map) ∧
    ∀ R, r.Extends R → Record.DiscHyps Cat dimE K wk m leg R → ¬ Record.Loose R 0

variable {Cat dimE K wk m leg}

theorem Record.FormsFirm.extend {bank : Bool → ℕ → Prop} {r r' : Record}
    (h : Record.FormsFirm Cat dimE K wk m leg bank r) (e : r.Extends r') (hf : ∀ fm ∈ r'.forms, fm ∈ r.forms) :
    Record.FormsFirm Cat dimE K wk m leg bank r' :=
  ⟨fun fm hfm => ⟨(h.1 fm (hf fm hfm)).1, fun R hR hH => (h.1 fm (hf fm hfm)).2 R (extends_trans e hR) hH⟩,
    fun R hR hH => h.2 R (extends_trans e hR) hH⟩

/-- **A node that is not loose has its disc** in a final record whose nodes are all checked. -/
theorem Record.disc_of_through {r : Record} (hT : Record.Through (Record.DiscOK Cat dimE K wk m leg) r)
    (hH : Record.DiscHyps Cat dimE K wk m leg r) {j : ℕ} (hj : j < r.exprs.length) (hn : ¬ Record.Loose r j) :
    (Record.partsAt Cat leg K r j).disc.isSome :=
  (hT.self j hj hH).1 hn

/-- **Every node that is not loose has its disc.** -/
theorem Record.discAt_isSome {r : Record} (hT : Record.Through (Record.DiscOK Cat dimE K wk m leg) r)
    (hH : Record.DiscHyps Cat dimE K wk m leg r) {j : ℕ} (hj : j < r.exprs.length) (hn : ¬ Record.Loose r j) :
    (Record.discAt Cat leg K r j).isSome := by
  rw [Record.discAt_eq]; exact Record.disc_of_through hT hH hj hn

/-- **The content of every face has its disc** (the hypothesis `hΔ` of `closedValue_eq_cplus_mul_disc` at the root):
its source is empty, so it is not loose. -/
theorem Record.discAt_content {r : Record} (hT : Record.Through (Record.DiscOK Cat dimE K wk m leg) r)
    (hH : Record.DiscHyps Cat dimE K wk m leg r) {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) :
    ∃ Δ, Record.discAt Cat leg K r f.2.2 = some Δ := by
  obtain ⟨its, hl, -⟩ := hH.run.contentItems f hf
  have hj : f.2.2 < r.exprs.length := Record.exprLegs_lt hl
  exact Option.isSome_iff_exists.mp
    (Record.discAt_isSome hT hH hj (Record.not_loose_of_src_nil hH.shape.noBend hl))

end Hyps

/-! ## The clause of a move and the run -/

section Clauses

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} (D : FramedProductData P R)
  (K : RecordKit) (Kt : OpenKit) (letters : List ℕ) (decs : Bool → List ℕ)
  (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)
  {Pd : PlusData} (Cat : PlusCatalogue Pd) (dimE : ℕ → ℕ) (wk : ℕ → Word) (m : ℕ)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr Pd.R.signature) (bank : Bool → ℕ → Prop)

/-- **The new critical nodes of an extension are checked**: in every final record, when the earlier nodes are. -/
def Record.NewChecked (r r' : Record) : Prop :=
  ∀ Rf, r'.Extends Rf → Record.DiscHyps Cat dimE K wk m leg Rf → ∀ j, r.exprs.length ≤ j → j < r'.exprs.length →
    (∀ i, i < j → Record.NodeDisc Cat leg K Rf i) → ∀ e, Rf.exprs[j]? = some e → ENode.DiscCritical e →
      Record.NodeDisc Cat leg K Rf j

/-- **A move checks the discs of its critical nodes**: from a record of the run where its configuration applies and
whose maps of stored forms are not loose, to a record of the run, the move extends the record, the maps of the new stored forms are not loose,
and every new critical node is checked. -/
def MoveSpecDisc (kind : MoveKind) (op : Record → ℕ → Option Record) : Prop :=
  ∀ (x : Input D) (r r' : Record) (d : ℕ), Holds D K Kt letters decs PM x r → Applies r kind d →
    Record.FormsFirm Cat dimE K wk m leg bank r → op r d = some r' → Holds D K Kt letters decs PM x r' →
      r.Extends r' ∧ Record.FormsFirm Cat dimE K wk m leg bank r' ∧ Record.NewChecked K Cat dimE wk m leg r r'

variable {K Cat dimE wk m leg bank}

/-- **The new nodes of an extension are checked**: the critical ones by the move, the others by their shapes. -/
theorem Record.Through.of_disc {r r' : Record} (hr : Record.Through (Record.DiscOK Cat dimE K wk m leg) r)
    (h : r.Extends r') (hnew : Record.NewChecked K Cat dimE wk m leg r r') :
    Record.Through (Record.DiscOK Cat dimE K wk m leg) r' := by
  refine Record.Through.step hr h fun Rf hRf => ?_
  intro j hj1 hj2 hH
  have hold : ∀ i, i < r.exprs.length → Record.NodeDisc Cat leg K Rf i :=
    fun i hi => hr Rf (extends_trans h hRf) i hi hH
  have main : ∀ j, j < r'.exprs.length → Record.NodeDisc Cat leg K Rf j := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj
      by_cases hjo : j < r.exprs.length
      · exact hold j hjo
      have hlt : ∀ i, i < j → Record.NodeDisc Cat leg K Rf i := fun i hi => ih i hi (by omega)
      obtain ⟨e, he⟩ : ∃ e, Rf.exprs[j]? = some e :=
        ⟨_, (extends_getElem? hRf hj).trans (List.getElem?_eq_getElem hj)⟩
      by_cases hc : ENode.DiscCritical e
      · exact hnew Rf hRf hH j (by omega) hj hlt e he hc
      · exact nodeDisc_of_not_critical hH.run.typed hH.covered hH.shape.noBend he hc hlt
  exact main j hj2

end Clauses

section Run

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R}
  {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Pd : PlusData} {Cat : PlusCatalogue Pd}
  {dimE : ℕ → ℕ} {wk : ℕ → Word} {m : ℕ} {leg : ℕ → ℕ → ℕ → Letter → CExpr Pd.R.signature}
  {bank : Bool → ℕ → Prop} {select : Record → Option (ℕ × ℕ)} {ops : MoveKind → Record → ℕ → Option Record}

/-- **The moves keep every node checked.** -/
theorem runMoves_disc (hsel : SelectSpec D K Kt letters decs PM select)
    (hm : ∀ kind, MoveSpec D K Kt letters decs PM kind (ops kind))
    (hmp : ∀ kind, MoveSpecPlusCoverN Cat K D Kt letters decs PM kind (ops kind))
    (hTg : ∀ kind, MoveSpecTgtShape D K Kt letters decs PM kind (ops kind))
    (hc : MovesClose D K Kt letters decs PM ops)
    (hmr : ∀ kind, MoveSpecRotSides D K Kt letters decs PM kind (ops kind))
    (hs : ∀ kind, MoveSpecDisc D K Kt letters decs PM Cat dimE wk m leg bank kind (ops kind)) (x : Input D) :
    ∀ (f k : ℕ) (r : Record), RunStateCoverN D K Kt letters decs PM Cat x k r →
      Record.FormsFirm Cat dimE K wk m leg bank r → Record.Through (Record.DiscOK Cat dimE K wk m leg) r →
      ∀ r' ∈ (runMoves select ops f r).1,
        Record.Through (Record.DiscOK Cat dimE K wk m leg) r' ∧ Holds D K Kt letters decs PM x r' := by
  intro f
  induction f with
  | zero => intro k r _ _ _; simp [runMoves]
  | succ f ih =>
      intro k r hst hff hdo
      rcases hselr : select r with _ | ⟨c, d⟩
      · simp [runMoves, hselr]
      · obtain ⟨kind, hcode, ha⟩ := hsel.1 r c d hselr
        have hkind : MoveKind.ofCode c = kind := by rw [← hcode, MoveKind.ofCode_code]
        rcases hop : ops kind r d with _ | r'
        · simp [runMoves, hselr, hkind, hop]
        · have hst' := hst.step (hm kind) (hmp kind) (hTg kind) hc (hmr kind) ha hop
          obtain ⟨hext, hff', hnew⟩ := hs kind x r r' d hst.1.1 ha hff hop hst'.1.1
          have hdo' := Record.Through.of_disc hdo hext hnew
          have i1 := ih (k + 1) r' hst' hff' hdo'
          simp only [runMoves, hselr, hkind, hop]
          intro r'' hr''
          rcases List.mem_cons.1 hr'' with rfl | hr''
          · exact ⟨hdo', hst'.1.1⟩
          · exact i1 r'' hr''

/-- **Every node of every record of the run is checked**, and the record holds. -/
theorem recordRun_disc {entrance : Input D → Record}
    (hent : EntranceSpec D K Kt letters decs PM Cat entrance) (hentc : EntranceCoverSpecN D K Cat entrance)
    (hentT : ∀ x, ExprsTgtShape (entrance x).exprs)
    (hm : ∀ kind, MoveSpec D K Kt letters decs PM kind (ops kind))
    (hmp : ∀ kind, MoveSpecPlusCoverN Cat K D Kt letters decs PM kind (ops kind))
    (hTg : ∀ kind, MoveSpecTgtShape D K Kt letters decs PM kind (ops kind))
    (hc : MovesClose D K Kt letters decs PM ops)
    (hmr : ∀ kind, MoveSpecRotSides D K Kt letters decs PM kind (ops kind))
    (hs : ∀ kind, MoveSpecDisc D K Kt letters decs PM Cat dimE wk m leg bank kind (ops kind))
    (hEF : ∀ x, Record.FormsFirm Cat dimE K wk m leg bank (entrance x))
    (hE : ∀ x, Record.Through (Record.DiscOK Cat dimE K wk m leg) (entrance x)) (x : Input D) :
    ∀ r ∈ (recordRun D entrance selectMove ops x).records,
      Record.Through (Record.DiscOK Cat dimE K wk m leg) r ∧ Holds D K Kt letters decs PM x r := by
  intro r hr
  simp only [recordRun] at hr
  rcases List.mem_cons.1 hr with rfl | hr
  · exact ⟨hE x, (hent x).1⟩
  · exact runMoves_disc (selectMove_spec D K Kt letters decs PM) hm hmp hTg hc hmr hs x (edges D x / 2) 0
      (entrance x) (runStateCover_of_entranceSpec hent hentc hentT x) (hEF x) (hE x) r hr

/-- **Every node of every record of the run that is not loose has its disc** (Lemma 14.43), in particular the
content of every face, where the record has the properties of a final record. -/
theorem recordRun_discAt {entrance : Input D → Record}
    (hent : EntranceSpec D K Kt letters decs PM Cat entrance) (hentc : EntranceCoverSpecN D K Cat entrance)
    (hentT : ∀ x, ExprsTgtShape (entrance x).exprs)
    (hm : ∀ kind, MoveSpec D K Kt letters decs PM kind (ops kind))
    (hmp : ∀ kind, MoveSpecPlusCoverN Cat K D Kt letters decs PM kind (ops kind))
    (hTg : ∀ kind, MoveSpecTgtShape D K Kt letters decs PM kind (ops kind))
    (hc : MovesClose D K Kt letters decs PM ops)
    (hmr : ∀ kind, MoveSpecRotSides D K Kt letters decs PM kind (ops kind))
    (hs : ∀ kind, MoveSpecDisc D K Kt letters decs PM Cat dimE wk m leg bank kind (ops kind))
    (hEF : ∀ x, Record.FormsFirm Cat dimE K wk m leg bank (entrance x))
    (hE : ∀ x, Record.Through (Record.DiscOK Cat dimE K wk m leg) (entrance x)) (x : Input D) :
    ∀ r ∈ (recordRun D entrance selectMove ops x).records, Record.DiscHyps Cat dimE K wk m leg r →
      (∀ j, j < r.exprs.length → ¬ Record.Loose r j → (Record.discAt Cat leg K r j).isSome) ∧
        ∀ f ∈ r.faces, ∃ Δ, Record.discAt Cat leg K r f.2.2 = some Δ := by
  intro r hr hH
  obtain ⟨hT, -⟩ := recordRun_disc hent hentc hentT hm hmp hTg hc hmr hs hEF hE x r hr
  exact ⟨fun j hj hn => Record.discAt_isSome hT hH hj hn, fun f hf => Record.discAt_content hT hH hf⟩

end Run

end SymPlGH.Paper.Section14Composite
