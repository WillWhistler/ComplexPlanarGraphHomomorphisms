module

public import SymPlGH.Paper.Section14RecordMoveShadedLeafPipeBox
public import SymPlGH.Paper.Section14RecordMoveShadedLeafFinalPipe
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsFinalHubStage

/-!
# The final digon: the box of the hub in the pipeline (proof of Lemma 14.23)

In the final digon, read at its tip on the shore `R`, the content left by the leaf (`Record.slRf₃`) and the regrouped
box of the closed tree of the hub (`Record.slBoxH`) are in the pipeline, the record of the box extends that of the
content, and the nodes of the contour of the closed tree of the hub lie in the program of the box
(`SlAt.hub_pipe`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

namespace SlAt

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {r : Record} {d : ℕ} {nm : Naming} {D : Type} [Fintype D]
  [DecidableEq D] {e : D ≃ Fin r.graph.count} {st : OState D} {ds : List D} {c y : D} {k : SLCase D}

/-- **The content left by the leaf and the box of the hub in the pipeline** (see the head of the file). -/
theorem hub_pipe (laws : KitLaws Kt letters decs) (hK : K.DetachedLocal) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters (kbank K) (kgen K)) (M : MapClosure K.A.dim letters (kgen K))
    (hbl : ∀ σ b, kbank K σ b → (K.wire b).1 ∈ letters) {test : Bool × RTree × WordProgram → Option ℕ}
    {scale : ℕ → ℕ} (hBF : DetachedBoxForm K Kt letters decs test scale)
    (h : SlAt Kt K letters decs PM r d nm e st ds c y k) (hfin : r.graph.slFinal d = true)
    (hside : r.graph.slSide d = true) {N N' : ℕ}
    (hN : test (r.graph.slSide d, r.slLeafTree d, r.slProgram d) = some N)
    (hN' : test (!r.graph.slSide d, r.slHubTree d, r.slProgram d) = some N') :
    PipeOK K Kt letters (kbank K) (kgen K) (r.slRf₃ ops scale d N) ∧
      PipeOK K Kt letters (kbank K) (kgen K) (r.slBoxH ops scale d N N') ∧
      (r.slRf₃ ops scale d N).1.Extends (r.slBoxH ops scale d N N').1 ∧
      ∀ x ∈ (r.slTh₀ d).contour, x.1 < (r.slBoxH ops scale d N N').1.program.length := by
  have hdim : K.A.dim = Kt.dim := h.den.1
  have hrun := h.run
  obtain ⟨-, -, -, hok, hext, -, -⟩ := h.rf₃_value_final laws hK PL ops M hbl hBF hfin hside hN
  obtain ⟨hth, hbank', hsrc', hnat', hgen', -, htgt', -, hDet', hU'⟩ := h.hub_box laws hBF hfin hside hN'
  obtain ⟨-, hh₀, hh₀', -, -⟩ := h.th₀_facts hfin hside
  obtain ⟨hfit, hTb⟩ := h.hub_cups hfin hside
  set ws := r.slProgram d with hwsd
  have htgtD : (K.detached (r.slHubTree d) ws N').tgt =
      WordNode.dualWord (itemsString ws (r.slHubTree d).contour) := by
    rw [htgt', itemsWord_dual_contour]
  have hDet'' : (K.detached (r.slHubTree d) ws N').tgt =
      WordNode.dualWord (itemsString ws (r.slTh₀ d).clearStubs.contour) := htgt'.trans hDet'
  have hU'' : (r.slHubTree d).isEmptyEquality = true → (K.detached (r.slHubTree d) ws N').tgt = [] :=
    fun hu => by rw [hDet'', hU' hu]; rfl
  obtain ⟨⟨more, hm⟩, -⟩ := hext
  have hB : Backward ws := (Record.sl_norm_y hrun d shadedKit₀ false).backward
  obtain ⟨hbox, hbe⟩ := slRetBox_pipeOK_closed hK hdim PL ops M hbl scale (!r.graph.slSide d) (r.slHubTree d)
    (r.slTh₀ d) N' (r.slStubs d) (r.slTh₀ d).contour hok (ws := ws) hm hB hth hbank' hsrc' hnat' hgen'
    (by rw [htgtD]; exact hfit) hh₀ hh₀ (by rw [htgtD]; exact hTb) hh₀' hDet'' hU''
  refine ⟨hok, hbox, hbe, fun x hx => ?_⟩
  obtain ⟨m', hm'⟩ := hbe.program
  have := hh₀ x hx
  have e0 : (r.slRf₀ d).1.program = ws := rfl
  rw [hm', hm, e0, List.length_append, List.length_append]; omega

end SlAt

end SymPlGH.Paper.Section14Record
