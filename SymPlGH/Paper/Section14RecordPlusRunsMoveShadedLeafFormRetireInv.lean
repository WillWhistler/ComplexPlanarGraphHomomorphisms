module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafFormInv
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafCovered

/-!
# The invariant of the form of the content through the retirement of a closed tree (Lemma 14.22, Lemma 14.23)

The retirement of a closed tree into the content (`slRetire`: the box, regrouped, with the cups of the removed
crossings, regrouped along an output list, juxtaposed with the content, rotated and closed item by item) keeps the
invariant of the form of the content (`FormStepJ.slRetire`): the codes of the content name nodes before the box, those
of the box its detached node, those of the gathering map its own node.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}

theorem optBank_wires_sl {R L : Option ℕ} (hR : OptBank (fun s b => K.bank s (K.wire b)) true R)
    (hL : OptBank (fun s b => K.bank s (K.wire b)) false L) : ∀ b ∈ slOptWires R L, ∃ s, K.bank s (K.wire b) := by
  intro b hb
  simp only [slOptWires, List.mem_append, Option.mem_toList] at hb
  rcases hb with hb | hb
  · exact ⟨true, hR b hb⟩
  · exact ⟨false, hL b hb⟩

section Retire

variable (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
  (hCat : Cat.FlatRename) (hK : K.DetachedLocal) (hinj : Cat.LettersApart) (htr : Cat.TransColour)
  (hcolW : ∀ ws : List ℕ, (∀ b ∈ ws, ∃ s, K.bank s (K.wire b)) →
    ∀ a ∈ Cat.flatW (ws.map K.wire), Cat.isColour a = false)
include hCat hK hinj htr hcolW

/-- **The retirement of a closed tree keeps the invariant of the form of the content.** -/
theorem FormStepJ.slRetire (hFC : Cat.FormsCovered K ops)
    (hbl : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters) (scale : ℕ → ℕ) (s : Bool) (t t₀ : RTree) (N : ℕ)
    (stubs : List (ℕ × ℕ × Bool)) (V : List (ℕ × Bool)) (nX : ℕ) (cf : Option (List (ℕ × Bool)))
    {rf : Record × BVForm} (h : SLCovOK Cat K letters rf) (hb : FormBelow rf)
    (hdet : t.isEmptyEquality = false → K.bank s (K.wire N) ∧ t.NodesBelow rf.1.program.length ∧
      Cat.NodeCovered rf.1.program K (.detached t N)) (hst : ∀ c ∈ stubs, c.2.1 < rf.1.program.length)
    (hcon : ∀ x ∈ t₀.clearStubs.contour, x.1 < rf.1.program.length)
    (hV : ∀ x ∈ V, x.1 < rf.1.program.length) (hcf : ∀ C, cf = some C → ∀ x ∈ C, x.1 < rf.1.program.length) :
    FormStepJ Cat K rf (Section14Record.slRetire ops scale s t t₀ N stubs V nX cf rf) ∧
      FormBelow (Section14Record.slRetire ops scale s t t₀ N stubs V nX cf rf) := by
  have h₀ : SLCovOK Cat K letters (rf.1, rf.2) := h
  have hbk := slCovOK_slBoxOf ops hCat hK hFC hbl scale s t N h₀ hdet
  have S₀ := formStartI_slBoxOf (Cat := Cat) (K := K) ops scale s t N rf.1
  obtain ⟨-, B₀, E₀⟩ := formStartX_slBoxOf (Cat := Cat) (K := K) ops scale s t N rf.1
  have hbo : ProgOK rf.1.program (slBoxOf ops scale s t N rf.1).1 := by
    unfold slBoxOf; split
    · exact (ProgOK.self rf.1).push _
    · exact progOK_slBoxStep ops scale s t N (ProgOK.self rf.1)
  set rb := slBoxOf ops scale s t N rf.1 with hrb
  have hcs : ∀ x ∈ t₀.clearStubs.contour.reverse, x.1 < rb.1.program.length := fun x hx =>
    lt_of_lt_of_le (hcon x (List.mem_reverse.mp hx)) hbo.length_le
  set rbg := Section14Record.slRegroup t₀.clearStubs.contour.reverse rb with hrbg
  have hg : SLCovOK Cat K letters rbg := slCovOK_slRegroup hCat hK _ hbk hcs
  have S₁ := FormStepI.slRegroup (Cat := Cat) (K := K) t₀.clearStubs.contour.reverse B₀
  have B₁ := (FormStepX.slRegroup (Cat := Cat) (K := K) t₀.clearStubs.contour.reverse B₀).2
  have hgo : ProgOK rf.1.program rbg.1 := progOK_slRegroup _ hbo
  have hcups : ∀ c ∈ slStubCups rf.1.program t₀ stubs, c.2.2.1 < rbg.1.program.length := by
    intro c hc
    unfold slStubCups at hc
    simp only [List.mem_map] at hc
    obtain ⟨x, hx, rfl⟩ := hc
    have hx' := (List.mem_filter.mp ((List.mem_mergeSort).mp hx)).1
    exact lt_of_lt_of_le (hst x hx') hgo.length_le
  set rbc := Section14Record.slCupChain rf.1.program (slStubCups rf.1.program t₀ stubs) rbg with hrbc
  have hc : SLCovOK Cat K letters rbc := slCovOK_slCupChain hCat hK rf.1.program _ hg hcups
  obtain ⟨S₂, B₂⟩ := FormStepI.slCupChain (Cat := Cat) (K := K) rf.1.program (slStubCups rf.1.program t₀ stubs) B₁
  have hco : ProgOK rf.1.program rbc.1 := progOK_slCupChain rf.1.program (slStubCups rf.1.program t₀ stubs) hgo
  have hoc : SLCovOK Cat K letters (Section14Record.slRegroupOut V cf rbc) ∧
      ProgOK rf.1.program (Section14Record.slRegroupOut V cf rbc).1 := by
    cases cf with
    | none => exact ⟨hc, hco⟩
    | some C =>
      refine ⟨slCovOK_slRegroup hCat hK _ hc fun x hx => ?_, progOK_slRegroup _ hco⟩
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        exact lt_of_lt_of_le (hcf C rfl y hy) hco.length_le
      · exact lt_of_lt_of_le (hV x (List.mem_reverse.mp hx)) hco.length_le
  obtain ⟨S₃, B₃⟩ : FormStepI Cat K rbc (Section14Record.slRegroupOut V cf rbc) ∧
      FormBelow (Section14Record.slRegroupOut V cf rbc) := by
    cases cf with
    | none => exact ⟨FormStepI.refl _, B₂⟩
    | some C => exact ⟨FormStepI.slRegroup (Cat := Cat) (K := K) _ B₂,
        (FormStepX.slRegroup (Cat := Cat) (K := K) _ B₂).2⟩
  set rbo := Section14Record.slRegroupOut V cf rbc with hrbo
  have hc' : SLCovOK Cat K letters rbo := hoc.1
  have hco' : ProgOK rf.1.program rbo.1 := hoc.2
  have Sbox : FormStartI Cat K rbo rf.1.exprs.length (rf.1.exprs.length + 2) := ((S₀.then S₁).then S₂).then S₃
  have hVc : ∀ x ∈ V, x.1 < rbo.1.program.length := fun x hx => lt_of_lt_of_le (hV x hx) hco'.length_le
  obtain ⟨B', on', ne', lt', hm⟩ := slRegroupNodes_props V hc'.backward hc'.on hc'.ne hVc
  set rf₁ : Record × BVForm := ({ rbo.1 with program := (slRegroupNodes rbo.1.program V).2 }, rf.2) with hrf₁
  have hEx : rbo.1.Extends rf₁.1 := by
    obtain ⟨more, hmore⟩ := hm
    exact ⟨⟨more, hmore⟩, ⟨[], (List.append_nil _).symm⟩⟩
  have Erbo : rf.1.Extends rbo.1 := slExt_trans E₀ (slExt_trans S₁.ext (slExt_trans S₂.ext S₃.ext))
  have Erf₁ : rf.1.Extends rf₁.1 := slExt_trans Erbo hEx
  have hb₁ : FormBelow rf₁ := ⟨lt_of_lt_of_le hb.1 Erf₁.length_le, lt_of_lt_of_le hb.2 Erf₁.length_le⟩
  have hb₂ : FormBelow (rf₁.1, rbo.2) := ⟨lt_of_lt_of_le B₃.1 hEx.length_le, lt_of_lt_of_le B₃.2 hEx.length_le⟩
  have hbox_len : rf.1.exprs.length + 2 ≤ rf₁.1.exprs.length := by
    have h1 : rf.1.exprs.length + 4 ≤ rb.1.exprs.length := by
      rw [hrb]; unfold slBoxOf; split
      · unfold slUnitBox; simp [Record.pushExprs_exprs]
      · unfold slBoxStep; simp [Record.pushExprs_exprs]
    have h2 := (slExt_trans S₁.ext (slExt_trans S₂.ext S₃.ext)).length_le
    have h3 := hEx.length_le
    omega
  have Jext : rf₁.1.Extends (Section14Record.slJuxtStep ops rbo.2 rf₁).1 := by
    unfold Section14Record.slJuxtStep; exact slExt_trans (program_extends rf₁.1 _) (pushExprs_extends_sl _ _)
  obtain ⟨-, BJ, J⟩ := slJuxtStep_inv hinj htr hcolW ops rbo.2 hb₁ hb₂
    (fun b hb' => by
      rcases List.mem_append.mp hb' with hb' | hb'
      · exact optBank_wires_sl h.right h.left b hb'
      · exact optBank_wires_sl hc'.right hc'.left b hb')
    rf.1.exprs.length (by omega)
    (fun R hR hE hsh => (Sbox R (slExt_trans hEx (slExt_trans Jext hR)) hE hsh).mono le_rfl (by omega))
  set V' := (slRegroupNodes rbo.1.program V).1.map fun q => (q, true) with hV'
  obtain ⟨Rr, BR⟩ := FormStepI.slRotItems (Cat := Cat) (K := K) ops V' BJ
  obtain ⟨C, BC⟩ := FormStepI.slCloseItems (Cat := Cat) (K := K) (nX + (slLetters rf.1.program t₀.contour -
    slLetters rf.1.program V)) V' BR
  have hlast := Rr.trans C
  refine ⟨⟨slExt_trans Erf₁ (slExt_trans Jext hlast.ext), fun R hR hE hsh => ?_⟩, BC⟩
  obtain ⟨hshJ, hL⟩ := hlast.runs R hR hE hsh
  obtain ⟨hsh₁, hJ⟩ := J R (slExt_trans hlast.ext hR) hE hshJ
  refine ⟨hsh₁, fun lo hlo H => ?_⟩
  have hlenJ := hlast.ext.length_le
  have hlenJ' : rf₁.1.exprs.length + 1 ≤ (Section14Record.slJuxtStep ops rbo.2 rf₁).1.exprs.length := by
    unfold Section14Record.slJuxtStep
    simp [Record.pushExprs_exprs, juxtNodes]
  have H' : Record.FormInvAt Cat K R rf₁.2 lo rf.1.exprs.length := H
  have := hJ lo hlo H'
  exact (hL lo _ this).mono le_rfl (le_trans hlenJ' hlenJ)

end Retire

end SymPlGH.Paper.Section14Record
