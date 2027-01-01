module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsRetire
public import SymPlGH.Paper.Section14RecordMoveShadedLeafPipelineFinal
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteEmitSwap
public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexReach

/-!
# The runs of the shaded doubled leaf in the final digon: the last retirement (Lemma 14.9(b), proof of Lemma 14.23)

In the final digon the record after the move has one face, with no reading, holding the closed tree of the hub
retired against its whole contour (`Record.slRf₄F`), and no trees. It is reached from a record `s` with two faces, `W`
holding the content left by the leaf (`Record.slRf₃`) and reading the far sides of a list of crossings `ps` whose nodes
are those of the contour of the closed tree of the hub, and the box of that tree reading their near sides backwards,
whose only items are those crossings: the two faces merge into the one face through the retirement
(`Record.slRetire_plusRunInvW`), and the record after the move keeps the runs of the diagram
(`Record.slFinal_lastMerge`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}
  {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

theorem lookup_none_of_keys {l : List (ℕ × Bool)} {κ : ℕ} (h : ∀ v, (κ, v) ∉ l) : l.lookup κ = none := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨k, v⟩ := a
    have hk : κ ≠ k := fun e => h v (by rw [e]; exact List.mem_cons_self)
    simp only [List.lookup_cons]
    rw [show (κ == k) = false from by simpa using hk]
    exact ih fun v' hv => h v' (List.mem_cons_of_mem _ hv)

theorem sideDual_of_none {s : Record} {κ : ℕ} (h : (Record.crossingInvs s).lookup κ = none) (c : ℕ) :
    Record.sideDual s κ c = false := by
  unfold Record.sideDual; rw [h]; rcases c with _ | _ | c <;> rfl

set_option hygiene false in
local notation "BOX" => slRetBox ops scale (!r.graph.slSide d) (r.slHubTree d) (r.slTh₀ d) N' (r.slStubs d)
  (r.slTh₀ d).contour none (r.slRf₃ ops scale d N)
set_option hygiene false in
local notation "NV" => slRetNV ops scale (!r.graph.slSide d) (r.slHubTree d) (r.slTh₀ d) N' (r.slStubs d)
  (r.slTh₀ d).contour none (r.slRf₃ ops scale d N)

set_option maxHeartbeats 800000 in
/-- **The last retirement of the final digon keeps the runs of the diagram** (see the head of the file). -/
theorem Record.slFinal_lastMerge (ops : KitFormOps K Kt letters bank Gen) (test : Bool × RTree × WordProgram → Option ℕ)
    (scale : ℕ → ℕ) {r r' : Record} {d N N' : ℕ} (hop : shadedLeafOpAt ops test scale r d = some r')
    (hf : r.graph.slFinal d = true) (hN : test (r.graph.slSide d, r.slLeafTree d, r.slProgram d) = some N)
    (hN' : test (!r.graph.slSide d, r.slHubTree d, r.slProgram d) = some N')
    {s : Record} (htr : Cat.TransColour) (hp : s.program = r'.program) (he : s.exprs = r'.exprs)
    (hflen : s.faces.length = 2)
    (hWL : Cat.WordsListed s.program) (hOW : Cat.OldWords s.program) (hwt : s.WellTyped K)
    (hcov : s.Covered Cat K) (hF : Cat.FlatCat) (hB : Backward s.program)
    (hcB : Record.faceContent s 0 = (r.slRf₃ ops scale d N).2.node) (hcD : Record.faceContent s 1 = (BOX).2.node)
    (hn₂ : (r.slRf₃ ops scale d N).2.node < (r.slRf₃ ops scale d N).1.exprs.length)
    (hnD : (BOX).2.node < (BOX).1.exprs.length)
    {ps : List (ℕ × ℕ)} (hps : ps.map Prod.snd = (NV).1)
    (hnVp : ∀ x ∈ ps, x.2 < (NV).2.length) (hcr : ∀ x ∈ ps, (x.1, x.2) ∈ Record.crossingItems s)
    {tB tD : List Item} (htB : Record.FaceTrack K s 0 (slFarIts ps) tB)
    (htD : Record.FaceTrack K s 1 (slNearIts ps).reverse tD)
    (hcu : ∀ κ p p', (κ, p) ∈ Record.crossingItems s → (κ, p') ∈ Record.crossingItems s → p = p')
    (hinv : ∀ κ p, (κ, p) ∈ Record.crossingItems s → ∃ v, (Record.crossingInvs s).lookup κ = some v)
    (hcrl : ∀ κ p, (κ, p) ∈ Record.crossingItems s → p < s.program.length)
    (hkeys : (ps.map Prod.fst).Nodup)
    (hinvC : ∀ x ∈ ps, (Record.crossingInvs s).lookup x.1 = some true)
    (hnd : ((slFarIts ps ++ (slNearIts ps).reverse).map RItem.vacPair).Nodup)
    (hfc : FaceCover Cat K s)
    (keyed : ∀ fx, (fx = 0 ∨ fx = 1) → ∀ κ c : ℕ, ∃ b : ℕ, ∀ j k : ℕ,
      (Record.readingSlots Cat s fx)[j]? = some (κ, c, k) → j = b + k)
    (tgtCov : ∀ fx, (fx = 0 ∨ fx = 1) → ∀ q < s.program.length,
      TgtCover Cat s.program (Record.nodeTagged Cat K s (Record.faceContent s fx))
        (if fx = 0 then Cat.ports s.program tB else Cat.ports s.program tD) (Cat.flatAddr s.program q))
    (hcrK : ∀ κ p, (κ, p) ∈ Record.crossingItems s → κ ∈ ps.map Prod.fst)
    (hinvK : ∀ κ v, (κ, v) ∈ Record.crossingInvs s → κ ∈ ps.map Prod.fst)
    (hrd : Record.readoutItems s = [])
    (hcodes : ∀ fx fx', (fx = 0 ∨ fx = 1) → (fx' = 0 ∨ fx' = 1) →
      ∀ e ∈ markers (Record.nodeTagged Cat K s (Record.faceContent s fx)),
      ∀ e' ∈ markers (Record.nodeTagged Cat K s (Record.faceContent s fx')), e.2.1 = e'.2.1 → fx = fx' ∧ e = e')
    (hroots : ∀ p ∈ Record.itemNodes s, ∃ p₀ ∈ s.exprs.flatMap ENode.portRoots, ProgReach s.program p₀ p)
    (hr : PlusRunInvW Cat K s) : PlusRunInvW Cat K r' := by
  obtain ⟨N₁, N₁', h₁, h₁', hp', he', -, hfa⟩ := shadedLeafOpAt_final_pipeline ops test scale hop hf
  rw [hN] at h₁; cases h₁
  rw [hN'] at h₁'; cases h₁'
  obtain ⟨-, -, -, -, hcase⟩ := shadedLeafOp_some ops test scale hop
  obtain ⟨hvt, hst⟩ : r'.vertexTrees = [] ∧ r'.stretches = [] := by
    rcases hcase with ⟨-, -, hv, hs, -⟩ | ⟨hf', -⟩
    · exact ⟨hv, hs⟩
    · rw [hf] at hf'; cases hf'
  have htrees : r'.trees = [] := by
    show r'.vertexTrees.map Prod.snd ++ r'.stretches.flatMap (fun s => s.2.map Prod.snd) = []
    rw [hvt, hst]; rfl
  have hcr' : Record.crossingItems r' = [] := by unfold Record.crossingItems; rw [htrees]; rfl
  have hrd' : Record.readoutItems r' = [] := by unfold Record.readoutItems; rw [htrees]; rfl
  have hinv' : Record.crossingInvs r' = [] := by unfold Record.crossingInvs; rw [htrees]; rfl
  have hall' : r'.allItems = [] := by unfold Record.allItems; rw [hfa]; rfl
  have hRp : r'.program = s.program := hp.symm
  have hRe : r'.exprs = s.exprs := he.symm
  have hext : (r.slRf₄F ops scale d N N').1.Extends s :=
    ⟨⟨[], by rw [hp, hp', List.append_nil]⟩, ⟨[], by rw [he, he', List.append_nil]⟩⟩
  have hi₀ : sbItemsLen (r.slRf₃ ops scale d N).1.program ([] ++ []) =
      slRetI₀ (r.slTh₀ d) (r.slTh₀ d).contour 0 (r.slRf₃ ops scale d N) := by
    simp [sbItemsLen, slRetI₀]
  refine Record.slRetire_plusRunInvW (fB := 0) (fD := 1) (ZW := []) (ZD := []) (mF := 0) (φ := id) ops scale
    (!r.graph.slSide d) (r.slHubTree d) (r.slTh₀ d) N' (r.slStubs d) (r.slTh₀ d).contour 0 none
    (r.slRf₃ ops scale d N) htr hext hWL hOW hwt hcov hF hB hcB hcD hn₂ hnD hps hnVp hcr
    (fun x hx => by simp at hx) (fun x hx => by simp at hx) hi₀
    (by simpa using htB) (by simpa using htD) (by decide) hcu hinv hcrl
    (fun κ p p' d' _ h => by rw [hrd] at h; simp at h) hkeys hinvC (by simpa using hnd) hfc keyed
    (fun fx hfx q hq => by simpa using tgtCov fx hfx q hq) hRp hRe
    (by rw [hfa]; simp) (by unfold Record.faceContent; rw [hfa]; rfl) (by rw [hfa]; rfl) ?kept
    (fun f hf₁ => by rw [hfa] at hf₁; simp at hf₁; subst hf₁; rw [hflen]; decide) rfl
    (fun f _ f' _ h => h) (fun f hf₁ => by rw [hfa] at hf₁; simp at hf₁; subst hf₁; decide)
    (fun g hg hg1 => ⟨0, by rw [hfa]; simp, by rw [hflen] at hg; show 0 = g; omega⟩)
    (fun f hf₁ hf0 => by rw [hfa] at hf₁; simp at hf₁; exact absurd hf₁ hf0)
    (fun f hf₁ hf0 => by rw [hfa] at hf₁; simp at hf₁; exact absurd hf₁ hf0)
    (fun κ _ => ⟨fun p => by rw [hcr']; simp, fun p d' => by rw [hrd']; simp⟩)
    (fun κ _ p d' => by rw [hrd]; simp)
    (fun f hf₁ j κ c k _ _ => by rw [hflen] at hf₁; omega) hcodes
    (fun f _ e _ => ⟨congrFun (markerLeaf_congr_sw (Cat := Cat) hRp hRe) e,
      congrFun (markerAux_congr_sw (Cat := Cat) (K := K) hRp hRe) e,
      by rw [runStarts_congr_sw (Cat := Cat) (K := K) hRp hRe]⟩)
    ?shared hr
  case kept =>
    intro κ hκ
    have hn : ∀ v, (κ, v) ∉ Record.crossingInvs s := fun v h => hκ (hinvK κ v h)
    refine ⟨hRp, fun p => ?_, fun p d' => ?_, fun c => ?_⟩
    · rw [hcr']; simp only [List.not_mem_nil, false_iff]; exact fun h => hκ (hcrK κ p h)
    · rw [hrd', hrd]
    · rw [sideDual_of_none (lookup_none_of_keys hn) c]
      exact sideDual_of_none (by rw [hinv']; rfl) c
  case shared =>
    intro q _ _
    refine sharedLeaf_congr_roots (by rw [hRp]) fun _ => ?_
    have hroots' : Record.roots r' = r'.exprs.flatMap ENode.portRoots := by
      unfold Record.roots Record.itemNodes; rw [hall', hcr', hrd']; rfl
    rw [hroots', hRp, hRe]
    constructor
    · rintro ⟨p, hp₀, hr₀⟩
      exact ⟨p, List.mem_append_right _ hp₀, hr₀⟩
    · rintro ⟨p, hp₀, hr₀⟩
      rcases List.mem_append.mp hp₀ with hi | hi
      · obtain ⟨p₀, hp₀', hr₁⟩ := hroots p hi
        exact ⟨p₀, hp₀', ProgReach.trans hr₁ hr₀⟩
      · exact ⟨p, hi, hr₀⟩

end SymPlGH.Paper.Section14Record
