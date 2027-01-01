module

public import SymPlGH.Paper.Section14CompositeSourcesGlobal
public import SymPlGH.Paper.Section14RecordRotSidesRun
public import SymPlGH.Paper.Section14RecordProgramRunSizeCover

/-!
# The sources of the nodes along the run (Section 14.10, Lemma 14.43, 'A port is bounded')

The stored forms of a record of the run have the sources the base vectors give them: the map of a form at most the
two displacement wires of its form, the node the empty source (`formW_of_holds`), read in every record that extends
it. A move keeps the sources checked (`MoveSpecSrc`): it appends nodes to the expressions and the program, and every
new node is checked in every record that extends the new one. So along the run every node of every record is checked
(`runMoves_src`), and the sources of the nodes with discs of every record of the run are bounded ports
(`recordRun_sourcesBounded`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14Record

/-! ## The stored forms -/

section Forms

variable {K : RecordKit} {Kt : OpenKit}

/-- **The form of a stored node**: its map has a source of at most two displacement wires and its node the empty
source, read in `R`. -/
def FormW (K : RecordKit) (R : Record) (f : BVForm) : Prop := Record.MapW K R 2 f.map ∧ Record.MapW K R 0 f.node

theorem baseOf_tgt_wires (hbase : ∀ b, (K.base b).tgt = [K.wire b]) (Rw Lw : Option ℕ) :
    (K.baseOf Rw Lw).tgt = (Rw.toList ++ Lw.toList).map K.wire := by
  cases Rw <;> cases Lw <;> simp [RecordKit.baseOf, NVal.tensor, hbase, NVal.unit]

/-- **The stored forms of a record of the run**, read in every record that extends it. -/
theorem formW_of_holds (hK : K.DetachedLocal) (hbase : ∀ b, (K.base b).tgt = [K.wire b]) {r : Record}
    (hI : RunInv K r) (hF : r.FormsSound K Kt) {R : Record} (h : r.Extends R) {fm : BVForm} (hfm : fm ∈ r.forms) :
    FormW K R fm := by
  obtain ⟨hn, hm, hsrc, -, -⟩ := hF.1 fm hfm
  obtain ⟨more, hmore⟩ := h.program
  refine ⟨fun S T hL => ?_, fun S T hL => ?_⟩
  · rw [exprLegs_extend hK h hI.backward hI.exprsBelow (itemsOn_of_wellTyped hI.typed) _ hm] at hL
    obtain ⟨src, tgt, he, hs, -, hon⟩ := hI.typed _ hm
    rw [hL] at he; cases he
    have e : itemsWord R.program S = (fm.right.toList ++ fm.left.toList).map K.wire := by
      rw [hmore, itemsWord_append_prog _ _ _ fun it hit => hon it (List.mem_append_left _ hit), hs, hsrc,
        baseOf_tgt_wires hbase]
    refine wireSrc_of_word e ?_
    cases fm.right <;> cases fm.left <;> simp
  · rw [exprLegs_extend hK h hI.backward hI.exprsBelow (itemsOn_of_wellTyped hI.typed) _ hn] at hL
    obtain ⟨src, tgt, he, he'⟩ := hI.formItems fm hfm
    rw [hL] at he; cases he
    exact wireSrc_nil K _ 0

end Forms

/-! ## The clause of a move and the run -/

section Clauses

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} (D : FramedProductData P R)
  (K : RecordKit) (Kt : OpenKit) (letters : List ℕ) (decs : Bool → List ℕ)
  (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)

/-- **The first node of a record has a source of at most two displacement wires**, read in every record that
extends it (the first node of the entrance is the completed map of a box). -/
def Record.Base0 (K : RecordKit) (r : Record) : Prop := ∀ R, r.Extends R → Record.MapW K R 2 0

theorem Record.Base0.extend {K : RecordKit} {r r' : Record} (h : Record.Base0 K r) (e : r.Extends r') :
    Record.Base0 K r' := fun R hR => h R (extends_trans e hR)

/-- **A move checks the sources of its critical nodes**: from a record of the run where its configuration applies,
whose maps of rotations read sides of rotations and whose first node has its source, and that gives a record whose maps of rotations read sides, the
move appends nodes to the expressions and the program, and every new critical node is checked in every record that
extends the new one, when the earlier nodes are. -/
def MoveSpecSrc (kind : MoveKind) (op : Record → ℕ → Option Record) : Prop :=
  ∀ (x : Input D) (r r' : Record) (d : ℕ), Holds D K Kt letters decs PM x r → Applies r kind d → r.RotSides →
    Record.Base0 K r → op r d = some r' → r'.RotSides → r.Extends r' ∧ ∀ Rf, r'.Extends Rf → ∀ j, r.exprs.length ≤ j → j < r'.exprs.length →
      (∀ i, i < j → Record.SrcOK K Rf i) → ∀ e, Rf.exprs[j]? = some e → ENode.Critical e → Record.SrcOK K Rf j

/-- **The new nodes of a move are checked**: the critical ones by the move, the others by their shapes. -/
theorem Record.Through.of_critical {K : RecordKit} (hrot : ∀ Q w, (K.transport Q w true).src = K.wire w :: Q)
    (hdet : ∀ t ws w, (K.detached t ws w).src = [K.wire w]) {r r' : Record}
    (hr : Record.Through (Record.SrcOK K) r) (h : r.Extends r') (hs : r'.RotSides)
    (hnew : ∀ Rf, r'.Extends Rf → ∀ j, r.exprs.length ≤ j → j < r'.exprs.length →
      (∀ i, i < j → Record.SrcOK K Rf i) → ∀ e, Rf.exprs[j]? = some e → ENode.Critical e → Record.SrcOK K Rf j) :
    Record.Through (Record.SrcOK K) r' := by
  refine Record.Through.step hr h fun Rf hRf => ?_
  have hold : ∀ i, i < r.exprs.length → Record.SrcOK K Rf i := hr Rf (extends_trans h hRf)
  have main : ∀ j, j < r'.exprs.length → Record.SrcOK K Rf j := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj
      by_cases hjo : j < r.exprs.length
      · exact hold j hjo
      have hlt : ∀ i, i < j → Record.SrcOK K Rf i := fun i hi => ih i hi (by omega)
      obtain ⟨e, he⟩ : ∃ e, Rf.exprs[j]? = some e :=
        ⟨_, (extends_getElem? hRf hj).trans (List.getElem?_eq_getElem hj)⟩
      by_cases hc : ENode.Critical e
      · exact hnew Rf hRf j (by omega) hj hlt e he hc
      · refine srcOK_of_not_critical hrot hdet he hc (fun tR tL m k em => ?_) hlt
        subst em
        have he' : r'.exprs[j]? = some (.rotMap tR tL m k) := by rw [← extends_getElem? hRf hj]; exact he
        obtain ⟨h1, h2⟩ := hs j tR tL m k he'
        exact ⟨rSide_of_rotSide hRf h1 hj, rSide_of_rotSide hRf h2 hj⟩
  intro j _ hj
  exact main j hj

end Clauses

section Run

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R}
  {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Pd : PlusData} {Cat : PlusCatalogue Pd}
  {select : Record → Option (ℕ × ℕ)} {ops : MoveKind → Record → ℕ → Option Record}

/-- **The moves keep every node checked.** -/
theorem runMoves_src (hsel : SelectSpec D K Kt letters decs PM select)
    (hm : ∀ kind, MoveSpec D K Kt letters decs PM kind (ops kind))
    (hmp : ∀ kind, MoveSpecPlusCoverN Cat K D Kt letters decs PM kind (ops kind))
    (hTg : ∀ kind, MoveSpecTgtShape D K Kt letters decs PM kind (ops kind))
    (hc : MovesClose D K Kt letters decs PM ops)
    (hd : ∀ kind, MoveSpecRotSides D K Kt letters decs PM kind (ops kind))
    (hs : ∀ kind, MoveSpecSrc D K Kt letters decs PM kind (ops kind))
    (hrot : ∀ Q w, (K.transport Q w true).src = K.wire w :: Q)
    (hdet : ∀ t ws w, (K.detached t ws w).src = [K.wire w]) (x : Input D) :
    ∀ (f k : ℕ) (r : Record), RunStateCoverN D K Kt letters decs PM Cat x k r → r.RotSides →
      Record.Base0 K r → Record.Through (Record.SrcOK K) r →
      ∀ r' ∈ (runMoves select ops f r).1,
        Record.Through (Record.SrcOK K) r' ∧ Holds D K Kt letters decs PM x r' := by
  intro f
  induction f with
  | zero => intro k r _ _ _ _; simp [runMoves]
  | succ f ih =>
      intro k r hst hrs h0 hsrc
      rcases hselr : select r with _ | ⟨c, d⟩
      · simp [runMoves, hselr]
      · obtain ⟨kind, hcode, ha⟩ := hsel.1 r c d hselr
        have hkind : MoveKind.ofCode c = kind := by rw [← hcode, MoveKind.ofCode_code]
        rcases hop : ops kind r d with _ | r'
        · simp [runMoves, hselr, hkind, hop]
        · have hst' := hst.step (hm kind) (hmp kind) (hTg kind) hc (hd kind) ha hop
          have hrs' : r'.RotSides := hd kind x r d hst.1.1 ha hrs r' hop
          obtain ⟨hext, hnew⟩ := hs kind x r r' d hst.1.1 ha hrs h0 hop hrs'
          have hsrc' : Record.Through (Record.SrcOK K) r' := Record.Through.of_critical hrot hdet hsrc hext hrs' hnew
          have i1 := ih (k + 1) r' hst' hrs' (h0.extend hext) hsrc'
          simp only [runMoves, hselr, hkind, hop]
          intro r'' hr''
          rcases List.mem_cons.1 hr'' with rfl | hr''
          · exact ⟨hsrc', hst'.1.1⟩
          · exact i1 r'' hr''

/-- **Every node of every record of the run is checked**, and the record holds. -/
theorem recordRun_srcOK {entrance : Input D → Record}
    (hent : EntranceSpec D K Kt letters decs PM Cat entrance) (hentc : EntranceCoverSpecN D K Cat entrance)
    (hentT : ∀ x, ExprsTgtShape (entrance x).exprs)
    (hm : ∀ kind, MoveSpec D K Kt letters decs PM kind (ops kind))
    (hmp : ∀ kind, MoveSpecPlusCoverN Cat K D Kt letters decs PM kind (ops kind))
    (hTg : ∀ kind, MoveSpecTgtShape D K Kt letters decs PM kind (ops kind))
    (hc : MovesClose D K Kt letters decs PM ops)
    (hd : ∀ kind, MoveSpecRotSides D K Kt letters decs PM kind (ops kind))
    (hs : ∀ kind, MoveSpecSrc D K Kt letters decs PM kind (ops kind))
    (hrot : ∀ Q w, (K.transport Q w true).src = K.wire w :: Q)
    (hdet : ∀ t ws w, (K.detached t ws w).src = [K.wire w])
    (hER : ∀ x, (entrance x).RotSides) (hE0 : ∀ x, Record.Base0 K (entrance x))
    (hE : ∀ x, Record.Through (Record.SrcOK K) (entrance x)) (x : Input D) :
    ∀ r ∈ (recordRun D entrance selectMove ops x).records,
      Record.Through (Record.SrcOK K) r ∧ Holds D K Kt letters decs PM x r := by
  intro r hr
  simp only [recordRun] at hr
  rcases List.mem_cons.1 hr with rfl | hr
  · exact ⟨hE x, (hent x).1⟩
  · exact runMoves_src (selectMove_spec D K Kt letters decs PM) hm hmp hTg hc hd hs hrot hdet x (edges D x / 2) 0
      (entrance x) (runStateCover_of_entranceSpec hent hentc hentT x) (hER x) (hE0 x) (hE x) r hr

/-- **The sources of the nodes with discs are bounded ports** at a well-typed record whose nodes are all checked. -/
theorem sourcesBounded_of_through (leg : ℕ → ℕ → ℕ → Letter → CExpr Pd.R.signature) {r : Record}
    (hT : Record.Through (Record.SrcOK K) r) (hW : r.WellTyped K) : Record.SourcesBounded Cat leg K r := by
  refine Record.sourcesBounded_of_srcOK Cat leg K hT.self (fun j S T hL it hit => ?_)
  have hj : j < r.exprs.length := by
    by_contra hj
    unfold Record.exprLegs at hL
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by
      rw [legsFrom_eq, length_foldApp]; omega)] at hL
    cases hL
  obtain ⟨src, tgt, he, -, -, hon⟩ := hW j hj
  rw [hL] at he; cases he
  exact hon it (List.mem_append_left _ hit)

/-- **The sources of the nodes with discs of every record of the run are bounded ports** (Lemma 14.43, 'A port is
bounded'): the entrance has its nodes checked and every move keeps them checked. -/
theorem recordRun_sourcesBounded {entrance : Input D → Record}
    (hent : EntranceSpec D K Kt letters decs PM Cat entrance) (hentc : EntranceCoverSpecN D K Cat entrance)
    (hentT : ∀ x, ExprsTgtShape (entrance x).exprs)
    (hm : ∀ kind, MoveSpec D K Kt letters decs PM kind (ops kind))
    (hmp : ∀ kind, MoveSpecPlusCoverN Cat K D Kt letters decs PM kind (ops kind))
    (hTg : ∀ kind, MoveSpecTgtShape D K Kt letters decs PM kind (ops kind))
    (hc : MovesClose D K Kt letters decs PM ops)
    (hd : ∀ kind, MoveSpecRotSides D K Kt letters decs PM kind (ops kind))
    (hs : ∀ kind, MoveSpecSrc D K Kt letters decs PM kind (ops kind))
    (hrot : ∀ Q w, (K.transport Q w true).src = K.wire w :: Q)
    (hdet : ∀ t ws w, (K.detached t ws w).src = [K.wire w])
    (hER : ∀ x, (entrance x).RotSides) (hE0 : ∀ x, Record.Base0 K (entrance x))
    (hE : ∀ x, Record.Through (Record.SrcOK K) (entrance x))
    (leg : ℕ → ℕ → ℕ → Letter → CExpr Pd.R.signature) (x : Input D) :
    ∀ r ∈ (recordRun D entrance selectMove ops x).records, Record.SourcesBounded Cat leg K r := by
  intro r hr
  obtain ⟨hT, hH⟩ := recordRun_srcOK hent hentc hentT hm hmp hTg hc hd hs hrot hdet hER hE0 hE x r hr
  exact sourcesBounded_of_through leg hT hH.1.typed

end Run

end SymPlGH.Paper.Section14Composite

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH.Paper.Section14Record

/-- A node at a new address of an extension is a new node. -/
theorem mem_new_of_extends {r r' Rf : Record} {new : List ENode} (hn : r'.exprs = r.exprs ++ new)
    (h : r'.Extends Rf) {j : ℕ} (hj1 : r.exprs.length ≤ j) (hj2 : j < r'.exprs.length) {e : ENode}
    (he : Rf.exprs[j]? = some e) : e ∈ new := by
  rw [extends_getElem? h hj2, hn, List.getElem?_append_right hj1] at he
  exact List.mem_of_getElem? he

/-- **A move without critical nodes** checks its critical nodes. -/
theorem critical_none {K : RecordKit} {r r' : Record} {new : List ENode} (hn : r'.exprs = r.exprs ++ new)
    (hc : ∀ e ∈ new, ¬ ENode.Critical e) :
    ∀ Rf, r'.Extends Rf → ∀ j, r.exprs.length ≤ j → j < r'.exprs.length →
      (∀ i, i < j → Record.SrcOK K Rf i) → ∀ e, Rf.exprs[j]? = some e → ENode.Critical e → Record.SrcOK K Rf j :=
  fun _ h _ hj1 hj2 _ _ he hce => absurd hce (hc _ (mem_new_of_extends hn h hj1 hj2 he))

end SymPlGH.Paper.Section14Composite
