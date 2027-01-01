module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleBlocksBoxCodes
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleBlocksBoxNames
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsFinalHubRow
public import SymPlGH.Paper.Section14RecordPlusPositions

/-!
# The final digon: the codes of the markers along the box of the hub (Lemma
14.39(d))

The record with the closed tree of the hub as one tree (`Record.slHubRec`) has one face, whose content is the rotated
content of `W` after the first retirement, a node before the box of the hub. So the fixed tensor and the detached tree
of the box lie below no content, and the closed tree of the hub put into its box keeps markers of distinct codes
(`Record.slHubBoxed_codes`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

namespace Record

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit}
  {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ)

/-- **The closed tree of the hub put into its box keeps markers of distinct codes**, given the facts of the box that
`coarseBox_treeBoxed_inputs` asks at the record with the closed tree of the hub as one tree. -/
theorem slHubBoxed_codes (htr : Cat.TransColour) {r R : Record} {d N N' : ℕ}
    (hSext : (r.slBoxH ops scale d N N').1.Extends R)
    (hn₂ : (r.slRf₃ ops scale d N).2.node < (r.slRf₃ ops scale d N).1.exprs.length)
    (hR3 : (r.slRf₃ ops scale d N).1.Extends (r.slBoxH ops scale d N N').1)
    (hEB : R.ExprsBackward) (hcov : R.Covered Cat K)
    (hnodes : ∀ x ∈ (r.slTh₀ d).contour, x.1 < (r.slRf₃ ops scale d N).1.program.length)
    (hk : (r.slTh₀ d).keys.Nodup)
    (hmine : (r.slStubs d).filter (fun x => decide (x.1 ∈ (r.slTh₀ d).keys)) = (r.slTh₀ d).deadCross)
    (hT : (r.slHubRec ops scale R d N).WellTyped K)
    (hsome : ∀ j, j < (r.slHubRec ops scale R d N).exprs.length →
      ∃ x, Record.plusAt Cat (Cat.legTag (r.slHubRec ops scale R d N).program) K (r.slHubRec ops scale R d N) j =
        some x)
    (hbox : (r.slHubTree d).isEmptyEquality = false →
      (r.slTh₀ d).clearStubs.contour ≠ [] ∧
      (∀ c, Cat.colourLetter (Cat.side (K.wire N')) c ∈ Cat.letters) ∧
      TreeOK Cat (r.slHubRec ops scale R d N).program (Cat.side (K.wire N')) (r.slHubTree d) ∧
      WidthOK Cat (r.slHubRec ops scale R d N).program (r.slHubTree d)) :
    PlusRunInvW Cat K (r.slHubRec ops scale R d N) → ∀ f f' e e', e ∈ markers (Record.nodeTagged Cat K
        (r.slHubBoxed ops scale R d N N') (Record.faceContent (r.slHubBoxed ops scale R d N N') f)) →
      e' ∈ markers (Record.nodeTagged Cat K (r.slHubBoxed ops scale R d N N')
        (Record.faceContent (r.slHubBoxed ops scale R d N N') f')) →
      f < (r.slHubBoxed ops scale R d N N').faces.length → f' < (r.slHubBoxed ops scale R d N N').faces.length →
      e.2.1 = e'.2.1 → f = f' ∧ e = e' := by
  intro hW
  set T := r.slHubRec ops scale R d N with hTd
  set n := (r.slRf₃ ops scale d N).1.exprs.length with hn
  have hTp : T.program = R.program := rfl
  have hTe : T.exprs = R.exprs := rfl
  have hext : (r.slBoxH ops scale d N N').1.Extends T := ⟨hSext.program, hSext.exprs⟩
  have hcovT : Record.Covered Cat K T := hcov
  have hback : T.ExprsBackward := fun i h c hc => hEB i h c hc
  have hwlt : (r.slRf₃ ops scale d N).2.node < T.exprs.length :=
    lt_of_lt_of_le hn₂ (slExt_trans hR3 hext).length_le
  -- the codes of the box
  have hcodes : (codesAt (Record.nodeTagged Cat K T (r.slBoxH ops scale d N N').2.node) 0).Nodup ∧
      ∀ x ∈ codesAt (Record.nodeTagged Cat K T (r.slBoxH ops scale d N N').2.node) 0,
        (legOfCode x).1 = n ∨ (legOfCode x).1 = n + 1 := by
    cases hl : (r.slHubTree d).isEmptyEquality
    · obtain ⟨hne, hcol, hok, hw⟩ := hbox hl
      have hext' := hext
      rw [slBoxH_eq ops scale r d N N' hl] at hext' ⊢
      exact coarseBox_codes ops scale _ _ _ N' _ _ hne hnodes hk hmine hext' hT hsome hcol hok hw
    · have hext' := hext
      rw [slBoxH_eq_unit ops scale r d N N' hl] at hext' ⊢
      rw [unitCoarse_codes ops _ _ _ hnodes hk hmine hext' hT hsome]
      exact ⟨List.nodup_nil, fun x hx => by simp at hx⟩
  show ∀ f f' e e', e ∈ markers (Record.nodeTagged Cat K (T.treeBoxed (r.sbParts d).ix (r.slTh₀ d)
        (r.slHubKf ops scale R d N) (r.slBoxH ops scale d N N').2.node) (Record.faceContent (T.treeBoxed
          (r.sbParts d).ix (r.slTh₀ d) (r.slHubKf ops scale R d N) (r.slBoxH ops scale d N N').2.node) f)) → _
  refine Record.treeBoxed_codes_of_nodes htr hcovT hW (fun j => j = n ∨ j = n + 1) hcodes.1 hcodes.2 ?_
  intro f hf j hj hjb
  have hf0 : f = 0 := by
    have : T.faces.length = 1 := rfl
    omega
  subst hf0
  have hc : Record.faceContent T 0 = (r.slRf₃ ops scale d N).2.node := rfl
  rw [hc] at hjb
  have := below_le_pos hback _ _ hwlt j hjb
  rcases hj with rfl | rfl <;> omega

end Record

end SymPlGH.Paper.Section14Record
