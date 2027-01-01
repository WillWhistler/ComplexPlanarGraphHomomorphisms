module

public import SymPlGH.Paper.Section14CompositeBodiesForms
public import SymPlGH.Paper.Section14CompositeSourcesRun

/-!
# The constructions (C1) of the nodes along the run (Section 14.10, Lemma 14.43, 'A port is bounded')

The maps of the stored forms have the shape of `Record.FormShape`: each puts at most one disc and one string of at most
`c` letters of legs into a construction (C1). A move keeps the nodes checked
(`MoveSpecBodies`): it appends nodes to the expressions and the program, keeps the forms so, and checks its maps
applied to nodes, its composites and its bendings in every record that extends the new one, when the earlier nodes
are checked. So along the run every node of every record is checked (`runMoves_bodies`), and the constructions of the
discs of the nodes of every record of the run are bounded, by bounds that depend on the signature, on `c` and on the
strings of the listed readouts only (`recordRun_bodiesBounded`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14Record

section Clauses

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} (D : FramedProductData P R)
  (K : RecordKit) (Kt : OpenKit) (letters : List ℕ) (decs : Bool → List ℕ)
  (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ) {Pd : PlusData} (Cat : PlusCatalogue Pd)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr Pd.R.signature) (Dc Bc Lc c : ℕ)

/-- **A move checks the constructions of its critical nodes**: from a record of the run where its configuration
applies, the move appends nodes to the expressions and the program; read in every record that extends the new one,
the maps of the stored forms keep their shape, and, read in every record that extends the new one, every new critical node is checked when the
earlier nodes are. -/
def MoveSpecBodies (kind : MoveKind) (op : Record → ℕ → Option Record) : Prop :=
  ∀ (x : Input D) (r r' : Record) (d : ℕ), Holds D K Kt letters decs PM x r → Applies r kind d →
    Record.Node0 r → op r d = some r' → r.Extends r' ∧ (Record.FormShape Cat c r → Record.FormShape Cat c r') ∧
      ∀ Rf, r'.Extends Rf → Record.FormShape Cat c r → ∀ j, r.exprs.length ≤ j → j < r'.exprs.length →
        (∀ i, i < j → Record.BodyOK Cat leg K Dc Bc Lc Rf i) → ∀ e, Rf.exprs[j]? = some e → ENode.BCritical e →
          Record.BodyOK Cat leg K Dc Bc Lc Rf j

variable {K Cat leg Dc Bc Lc}

/-- **The new nodes of a move are checked**: the critical ones by the move, the others by their shapes. -/
theorem Record.Through.of_bcritical (hD : 2 ≤ Dc) (hW : couponWidth Pd ≤ Lc) (hDW : couponWidth Pd ≤ Dc)
    (hBW : couponWidth Pd + 1 ≤ Bc) {r r' : Record}
    (hr : Record.Through (Record.BodyOK Cat leg K Dc Bc Lc) r) (h : r.Extends r')
    (hnew : ∀ Rf, r'.Extends Rf → ∀ j, r.exprs.length ≤ j → j < r'.exprs.length →
      (∀ i, i < j → Record.BodyOK Cat leg K Dc Bc Lc Rf i) → ∀ e, Rf.exprs[j]? = some e → ENode.BCritical e →
        Record.BodyOK Cat leg K Dc Bc Lc Rf j) :
    Record.Through (Record.BodyOK Cat leg K Dc Bc Lc) r' := by
  refine Record.Through.step hr h fun Rf hRf => ?_
  have hold : ∀ i, i < r.exprs.length → Record.BodyOK Cat leg K Dc Bc Lc Rf i := hr Rf (extends_trans h hRf)
  have main : ∀ j, j < r'.exprs.length → Record.BodyOK Cat leg K Dc Bc Lc Rf j := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj
      by_cases hjo : j < r.exprs.length
      · exact hold j hjo
      have hlt : ∀ i, i < j → Record.BodyOK Cat leg K Dc Bc Lc Rf i := fun i hi => ih i hi (by omega)
      obtain ⟨e, he⟩ : ∃ e, Rf.exprs[j]? = some e :=
        ⟨_, (extends_getElem? hRf hj).trans (List.getElem?_eq_getElem hj)⟩
      by_cases hc : ENode.BCritical e
      · exact hnew Rf hRf j (by omega) hj hlt e he hc
      · exact bodyOK_of_not_critical hD hW hDW hBW he hc hlt
  intro j _ hj
  exact main j hj

end Clauses

section Run

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R}
  {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Pd : PlusData} {Cat : PlusCatalogue Pd}
  {leg : ℕ → ℕ → ℕ → Letter → CExpr Pd.R.signature} {Dc Bc Lc c : ℕ}
  {select : Record → Option (ℕ × ℕ)} {ops : MoveKind → Record → ℕ → Option Record}

/-- **The moves keep every node checked** and the maps of the stored forms. -/
theorem runMoves_bodies (hD : 2 ≤ Dc) (hW : couponWidth Pd ≤ Lc) (hDW : couponWidth Pd ≤ Dc)
    (hBW : couponWidth Pd + 1 ≤ Bc) (hsel : SelectSpec D K Kt letters decs PM select)
    (hm : ∀ kind, MoveSpec D K Kt letters decs PM kind (ops kind))
    (hmp : ∀ kind, MoveSpecPlusCoverN Cat K D Kt letters decs PM kind (ops kind))
    (hTg : ∀ kind, MoveSpecTgtShape D K Kt letters decs PM kind (ops kind))
    (hc : MovesClose D K Kt letters decs PM ops)
    (hmr : ∀ kind, MoveSpecRotSides D K Kt letters decs PM kind (ops kind))
    (hb : ∀ kind, MoveSpecBodies D K Kt letters decs PM Cat leg Dc Bc Lc c kind (ops kind)) (x : Input D) :
    ∀ (f k : ℕ) (r : Record), RunStateCoverN D K Kt letters decs PM Cat x k r →
      Record.Through (Record.BodyOK Cat leg K Dc Bc Lc) r → Record.FormShape Cat c r → Record.Node0 r →
      ∀ r' ∈ (runMoves select ops f r).1, Record.Through (Record.BodyOK Cat leg K Dc Bc Lc) r' := by
  intro f
  induction f with
  | zero => intro k r _ _ _ _; simp [runMoves]
  | succ f ih =>
      intro k r hst hok hF hN
      rcases hselr : select r with _ | ⟨c', d⟩
      · simp [runMoves, hselr]
      · obtain ⟨kind, hcode, ha⟩ := hsel.1 r c' d hselr
        have hkind : MoveKind.ofCode c' = kind := by rw [← hcode, MoveKind.ofCode_code]
        rcases hop : ops kind r d with _ | r'
        · simp [runMoves, hselr, hkind, hop]
        · have hst' := hst.step (hm kind) (hmp kind) (hTg kind) hc (hmr kind) ha hop
          obtain ⟨hext, hfs, hnew⟩ := hb kind x r r' d hst.1.1 ha hN hop
          have hok' : Record.Through (Record.BodyOK Cat leg K Dc Bc Lc) r' :=
            Record.Through.of_bcritical hD hW hDW hBW hok hext fun Rf hRf => hnew Rf hRf hF
          have hF' : Record.FormShape Cat c r' := hfs hF
          have i1 := ih (k + 1) r' hst' hok' hF' (hN.extend hext)
          simp only [runMoves, hselr, hkind, hop]
          intro r'' hr''
          rcases List.mem_cons.1 hr'' with rfl | hr''
          · exact hok'
          · exact i1 r'' hr''

/-- **Every node of every record of the run is checked.** -/
theorem recordRun_bodyOK (hD : 2 ≤ Dc) (hW : couponWidth Pd ≤ Lc) (hDW : couponWidth Pd ≤ Dc)
    (hBW : couponWidth Pd + 1 ≤ Bc) {entrance : Input D → Record}
    (hent : EntranceSpec D K Kt letters decs PM Cat entrance) (hentc : EntranceCoverSpecN D K Cat entrance)
    (hentT : ∀ x, ExprsTgtShape (entrance x).exprs)
    (hm : ∀ kind, MoveSpec D K Kt letters decs PM kind (ops kind))
    (hmp : ∀ kind, MoveSpecPlusCoverN Cat K D Kt letters decs PM kind (ops kind))
    (hTg : ∀ kind, MoveSpecTgtShape D K Kt letters decs PM kind (ops kind))
    (hc : MovesClose D K Kt letters decs PM ops)
    (hmr : ∀ kind, MoveSpecRotSides D K Kt letters decs PM kind (ops kind))
    (hb : ∀ kind, MoveSpecBodies D K Kt letters decs PM Cat leg Dc Bc Lc c kind (ops kind))
    (hE : ∀ x, Record.Through (Record.BodyOK Cat leg K Dc Bc Lc) (entrance x))
    (hEF : ∀ x, Record.FormShape Cat c (entrance x)) (hEN : ∀ x, Record.Node0 (entrance x)) (x : Input D) :
    ∀ r ∈ (recordRun D entrance selectMove ops x).records, Record.Through (Record.BodyOK Cat leg K Dc Bc Lc) r := by
  intro r hr
  simp only [recordRun] at hr
  rcases List.mem_cons.1 hr with rfl | hr
  · exact hE x
  · exact runMoves_bodies hD hW hDW hBW (selectMove_spec D K Kt letters decs PM) hm hmp hTg hc hmr hb x (edges D x / 2) 0
      (entrance x) (runStateCover_of_entranceSpec hent hentc hentT x) (hE x) (hEF x) (hEN x) r hr

/-- The bound on the letters of legs: the outputs of a coupon, two maps of stored forms, and a listed readout with its
three colour letters. -/
abbrev legBound (Pd : PlusData) (c cr : ℕ) : ℕ := couponWidth Pd + 2 * c + cr + 3

/-- **The constructions (C1) of the discs of the nodes of every record of the run are bounded** (Lemma 14.43,
'A port is bounded'), by the bounds `d = ℓ + 2`, `ℓ` and `k = ℓ + 2` at `ℓ := legBound Pd c cr`, which depend on the
signature, on the bound `c` of the maps of the stored forms and on the bound `cr` of the strings of the listed readouts
only: at most `ℓ + 2` discs and strings of legs and `ℓ` letters of legs, `ℓ` at least three more than the letters of
the string of every listed readout. -/
theorem recordRun_bodiesBounded_legBound {cr : ℕ} (hcr : ∀ s j, (Cat.wl (Cat.readoutWire s j)).length ≤ cr)
    {entrance : Input D → Record}
    (hent : EntranceSpec D K Kt letters decs PM Cat entrance) (hentc : EntranceCoverSpecN D K Cat entrance)
    (hentT : ∀ x, ExprsTgtShape (entrance x).exprs)
    (hm : ∀ kind, MoveSpec D K Kt letters decs PM kind (ops kind))
    (hmp : ∀ kind, MoveSpecPlusCoverN Cat K D Kt letters decs PM kind (ops kind))
    (hTg : ∀ kind, MoveSpecTgtShape D K Kt letters decs PM kind (ops kind))
    (hc : MovesClose D K Kt letters decs PM ops)
    (hmr : ∀ kind, MoveSpecRotSides D K Kt letters decs PM kind (ops kind))
    (hb : ∀ kind, MoveSpecBodies D K Kt letters decs PM Cat leg (legBound Pd c cr + 2) (legBound Pd c cr + 2)
      (legBound Pd c cr) c kind (ops kind))
    (hE : ∀ x, Record.Through (Record.BodyOK Cat leg K (legBound Pd c cr + 2) (legBound Pd c cr + 2)
      (legBound Pd c cr)) (entrance x))
    (hEF : ∀ x, Record.FormShape Cat c (entrance x)) (hEN : ∀ x, Record.Node0 (entrance x)) :
    2 ≤ legBound Pd c cr + 2 ∧ (∀ s j, (Cat.wl (Cat.readoutWire s j)).length + 3 ≤ legBound Pd c cr) ∧
      ∀ x, ∀ r ∈ (recordRun D entrance selectMove ops x).records,
        Record.BodiesBounded Cat leg K r (legBound Pd c cr + 2) (legBound Pd c cr) (legBound Pd c cr + 2) := by
  refine ⟨by omega, fun s j => by have := hcr s j; unfold legBound; omega, fun x r hr => ?_⟩
  have hT := recordRun_bodyOK (by omega) (by unfold legBound; omega) (by unfold legBound; omega)
    (by unfold legBound; omega) hent hentc hentT hm hmp hTg hc hmr hb hE hEF hEN x r hr
  exact Record.bodiesBounded_of_bodyOK hT.self

/-- **The constructions (C1) of the discs of the nodes of every record of the run are bounded** (Lemma 14.43,
'A port is bounded'), by bounds that depend on the signature, on the bound `c` of the maps of the stored forms and on
the bound `cr` of the strings of the listed readouts only: at most `ℓ + 2` discs and strings of legs and `ℓ` letters
of legs, `ℓ` at least three more than the letters of the string of every listed readout. -/
theorem recordRun_bodiesBounded {cr : ℕ} (hcr : ∀ s j, (Cat.wl (Cat.readoutWire s j)).length ≤ cr)
    {entrance : Input D → Record}
    (hent : EntranceSpec D K Kt letters decs PM Cat entrance) (hentc : EntranceCoverSpecN D K Cat entrance)
    (hentT : ∀ x, ExprsTgtShape (entrance x).exprs)
    (hm : ∀ kind, MoveSpec D K Kt letters decs PM kind (ops kind))
    (hmp : ∀ kind, MoveSpecPlusCoverN Cat K D Kt letters decs PM kind (ops kind))
    (hTg : ∀ kind, MoveSpecTgtShape D K Kt letters decs PM kind (ops kind))
    (hc : MovesClose D K Kt letters decs PM ops)
    (hmr : ∀ kind, MoveSpecRotSides D K Kt letters decs PM kind (ops kind))
    (hb : ∀ kind, MoveSpecBodies D K Kt letters decs PM Cat leg (legBound Pd c cr + 2) (legBound Pd c cr + 2)
      (legBound Pd c cr) c kind (ops kind))
    (hE : ∀ x, Record.Through (Record.BodyOK Cat leg K (legBound Pd c cr + 2) (legBound Pd c cr + 2)
      (legBound Pd c cr)) (entrance x))
    (hEF : ∀ x, Record.FormShape Cat c (entrance x)) (hEN : ∀ x, Record.Node0 (entrance x)) :
    ∃ d ℓ k, 2 ≤ d ∧ (∀ s j, (Cat.wl (Cat.readoutWire s j)).length + 3 ≤ ℓ) ∧
      ∀ x, ∀ r ∈ (recordRun D entrance selectMove ops x).records, Record.BodiesBounded Cat leg K r d ℓ k :=
  ⟨_, _, _, recordRun_bodiesBounded_legBound hcr hent hentc hentT hm hmp hTg hc hmr hb hE hEF hEN⟩

end Run

end SymPlGH.Paper.Section14Composite
