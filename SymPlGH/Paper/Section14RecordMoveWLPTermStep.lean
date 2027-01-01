module

public import SymPlGH.Paper.Section14RecordMoveWLPDenotesMain
public import SymPlGH.Paper.Section14RecordMoveWLPRelift
public import SymPlGH.Paper.Section14OpenUnmarkedWLPTermData

/-!
# The record after the move for a term (Lemma 14.11, Lemma 14.23)

For a state with the data of the move for the bare plan, described by a record with its marks made trivial, a term
of the petal whose state the petal reads on its valid index lists, and a datum of the term: the state after the move
for the term with that datum (`OState.lpTermNextWith`) has the invariant of the open induction, as many black faces
and the value of the state with the petal reading the term, and the record after the move describes it with its marks
made trivial, when the emitted vector of the record reads the map of the datum (`wlp_term_step`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open SymPlGH.Source.Permutation

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]
  {bank : Bool → Letter → Prop} {vac : Letter → ℕ → ℂ} {GenMap : Word → Word → (List ℕ → List ℕ → ℂ) → Prop}

/-- **The record after the move for a term describes the state after the move for the term.** -/
theorem wlp_term_step (laws : KitLaws Kt letters decs) (wl : WhiteLaws Kt decs PM bank vac GenMap)
    {c₀ : OState Dt} (hc₀ : OpenInv Kt letters decs PM c₀) {pl₀ : LeafPlan Dt} (dat₀ : LeafData Kt decs c₀ pl₀)
    (movec : LeafAt c₀.S c₀.OuterP c₀.markedP pl₀.d) {τ : NFTerm}
    (hB : ∀ M ∈ τ.B, bank true M) (hA : ∀ N ∈ τ.A, bank false N)
    (hgen : GenMap τ.word (WordNode.dualWord (Decision.Even.Open.stackWord pl₀.ps) ++ intervalWord Kt (c₀.lpInterval pl₀)) τ.J)
    (x : (List ℕ → List ℕ → ℂ) × (List ℕ → ℂ) × Word × ℂ × (ℕ → List ℕ → ℂ) × List CTree × List ℕ)
    (hx : LeafTermOK Kt decs PM vac (c₀.lpS pl₀) c₀.ltr c₀.legs pl₀.y'
      (WordNode.dualWord (Decision.Even.Open.stackWord pl₀.ps) ++ intervalWord Kt (c₀.lpInterval pl₀)) τ x)
    {K : RecordKit} {r r' : Record} {nm : Naming} {lk : LeafEmission}
    {Kt' : SymPlGH.Decision.Even.Open.OpenKit} {bk : Bool → ℕ → Prop} {Gen : NVal → Prop}
    (ops : KitFormOps K Kt' letters bk Gen)
    (e : Dt ≃ Fin r.graph.count) (hD : DenotesE Kt K r nm e c₀.strip)
    (hpet : ∀ w ∈ c₀.whites, w.ds = [c₀.lpR₂ pl₀, pl₀.d] → ∀ l,
      Valid K.A.dim ((itemLegs (c₀.strip.deco.reading [c₀.lpR₂ pl₀, pl₀.d])).map c₀.ltr) l →
        c₀.lpTermMap Kt vac pl₀ τ l = w.R l)
    (hK : K.DetachedLocal) (hI : StageInv K letters r) (hT : LeafTrees r (e pl₀.d).val)
    (hFc : ∀ U cz th, hubSplit (r.vertexTreeAt (r.graph.leafR₂ (e pl₀.d).val)) = some (U, cz, th) →
      LeafFaces r (e pl₀.d).val U ∧ th.NoEquality)
    (hkp : ∀ f ∈ r.faces, (e pl₀.d).val ∉ f.1 → ∀ i ∈ f.1, r.graph.leafKeep (e pl₀.d).val i = true)
    (hdout : (e pl₀.d).val ∉ r.outerDarts)
    (h : wlpStep ops lk r (e pl₀.d).val = some r')
    (hlkB : Backward (r.program ++ lk.prog r (e pl₀.d).val))
    (hlkE : ∀ y ∈ lk.exprs r (e pl₀.d).val, y.NodesBelow (r.program ++ lk.prog r (e pl₀.d).val).length)
    (hEn : (wlpEForm lk r (e pl₀.d).val).node < (r.exprs ++ lk.exprs r (e pl₀.d).val).length)
    (hro : (lk.readout r (e pl₀.d).val = none ∧ x.2.2.2.2.2.1 = []) ∨ ∃ k p,
      lk.readout r (e pl₀.d).val = some (k, p) ∧
      x.2.2.2.2.2.1 = [.decoder k x.2.2.2.2.2.2] ∧ p < (r.program ++ lk.prog r (e pl₀.d).val).length ∧
      (r.program ++ lk.prog r (e pl₀.d).val).word p = x.2.2.2.2.2.2.map c₀.ltr)
    (hEl : (wlpEVal K lk r (e pl₀.d).val).tgt.length = pl₀.y'.length + x.2.2.2.2.2.2.length +
      (stackSecond pl₀.ps).length)
    (hEf : ∀ a b u, a.length = pl₀.y'.length → b.length = x.2.2.2.2.2.2.length →
      u.length = (stackSecond pl₀.ps).length →
      Valid Kt.dim (pl₀.y'.map c₀.ltr) a → Valid Kt.dim (x.2.2.2.2.2.2.map c₀.ltr) b →
      Valid Kt.dim ((wlpEVal K lk r (e pl₀.d).val).tgt.drop (pl₀.y'.length + x.2.2.2.2.2.2.length)) u →
      (wlpEVal K lk r (e pl₀.d).val).f (a ++ b ++ u) [] = x.2.2.2.1 * x.1 (u ++ a) b)
    (hEw : ((wlpEVal K lk r (e pl₀.d).val).tgt.drop (pl₀.y'.length + x.2.2.2.2.2.2.length)).map Prod.fst =
      (((stackSecond pl₀.ps).map c₀.ltr).map Prod.fst).reverse) :
    OpenInv Kt letters decs PM (c₀.lpTermNextWith Kt vac pl₀ τ x movec) ∧
      (c₀.lpTermNextWith Kt vac pl₀ τ x movec).blacks.length = c₀.blacks.length ∧
      (∀ m₁ m₂, (c₀.withDisk [c₀.lpR₂ pl₀, pl₀.d] (c₀.lpTermMap Kt vac pl₀ τ)).value Kt m₁ m₂ =
        (c₀.lpTermNextWith Kt vac pl₀ τ x movec).value Kt m₁ m₂) ∧
      ∃ e' : (movec.cut c₀.C).Dart ≃ Fin r'.graph.count,
        DenotesE Kt K r' (leafNaming nm r.freshKey x.2.2.2.2.2.2
          (wlpRename (c₀.withDisk [c₀.lpR₂ pl₀, pl₀.d] (c₀.lpTermMap Kt vac pl₀ τ)) (c₀.lpTermPlanWith Kt vac pl₀ τ x)))
          e' (c₀.lpTermNextWith Kt vac pl₀ τ x movec).strip := by
  obtain ⟨h₁, h₂, h₃⟩ := dat₀.lpTermNextWith_spec laws wl hc₀ movec hB hA hgen x hx
  obtain ⟨hs, datτ⟩ := dat₀.termDataWith wl hc₀ hB hA hgen x hx
  have hDτ : DenotesE Kt K r nm e (c₀.withDisk [c₀.lpR₂ pl₀, pl₀.d] (c₀.lpTermMap Kt vac pl₀ τ)).strip :=
    denotesE_withDisk_strip hD hpet
  have move' : LeafAt (c₀.withDisk [c₀.lpR₂ pl₀, pl₀.d] (c₀.lpTermMap Kt vac pl₀ τ)).S
      (c₀.withDisk [c₀.lpR₂ pl₀, pl₀.d] (c₀.lpTermMap Kt vac pl₀ τ)).OuterP
      (c₀.withDisk [c₀.lpR₂ pl₀, pl₀.d] (c₀.lpTermMap Kt vac pl₀ τ)).markedP
      (c₀.lpTermPlanWith Kt vac pl₀ τ x).d := movec
  refine ⟨h₁, h₂, h₃, ?_⟩
  exact wlp_denotesE hs.inv datτ move' ops e hDτ hK hI hT hFc hkp hdout h hlkB hlkE hEn hro hEl hEf hEw

end SymPlGH.Paper.Section14Record
