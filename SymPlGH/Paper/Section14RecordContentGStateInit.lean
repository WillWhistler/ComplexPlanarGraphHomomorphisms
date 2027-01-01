module

public import SymPlGH.Paper.Section14RecordContentJuxtStep
public import SymPlGH.Paper.Section14RecordMoveShadedFormsPipe
public import SymPlGH.Paper.Section14RecordMoveShadedInvFaces
public import SymPlGH.Paper.Section14RecordMoveShadedWords

/-!
# The invariants of the expressions before the merged content (proof of Lemma 14.23, `Boxes`)

A record of the run with sound forms keeps the invariants of the expressions and forms through the contents
(`Record.GState.of_runInv`); they survive a longer program writing nonempty words of the listed letters, with the faces
reordered and their entries changed, the contents being the same (`Record.GState.of_contents`). The record on which the
merged content of the shaded bigon is written keeps them (`Record.sbScratch_gstate`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}

theorem below_eq_of_exprs_eq {s s' : Record} (h : s'.exprs = s.exprs) : s'.below = s.below := by
  funext F
  induction F with
  | zero => funext i; rfl
  | succ F ih => funext i; rw [below_succ', below_succ', h, ih]

/-- **A record of the run with sound forms keeps the invariants of the expressions through the contents.** -/
theorem Record.GState.of_runInv {r : Record} (hI : RunInv K r) (hF : r.FormsSound K Kt) (hK : K.DetachedLocal)
    (hon : ∀ p < r.program.length, MagicBlocks.OnWord letters (r.program.word p)) :
    r.GState K Kt letters (kbank K) (kgen K) := by
  refine ⟨⟨hI.backward, hI.exprsBelow, hI.typed, hK⟩, hI.exprTyped, hI.exprBackward, hI.wordsNonempty, hon,
    hI.exprLinear, hI.contentsFree, hI.mapsFree, hI.formsNodup,
    ⟨fun h hh => ⟨(hF.1 h hh).1, (hF.1 h hh).2.1⟩, fun f hf => ?_⟩, hI.formItems, fun fm hfm => hF.1 fm hfm,
    fun fm hfm => ⟨fun N hN => (hI.formsInBanks fm hfm).1 N hN, fun N hN => (hI.formsInBanks fm hfm).2 N hN⟩,
    hI.formsGen, hF.2, hI.belowSep, hI.fixedArity⟩
  obtain ⟨h, hh, hn⟩ := hF.2 f hf
  rw [← hn]; exact (hF.1 h hh).1

/-- **The invariants survive a longer program and faces with the same contents.** -/
theorem Record.GState.of_contents {bank : Bool → ℕ → Prop} {Gen : NVal → Prop} {r s : Record}
    (hg : r.GState K Kt letters bank Gen) (hp : ∃ more, s.program = r.program ++ more) (hB : Backward s.program)
    (he : s.exprs = r.exprs) (hfo : s.forms = r.forms)
    (hfa : (s.faces.map fun f => f.2.2).Perm (r.faces.map fun f => f.2.2))
    (hne : ∀ p < s.program.length, s.program.word p ≠ [])
    (hon : ∀ p < s.program.length, MagicBlocks.OnWord letters (s.program.word p)) :
    s.GState K Kt letters bank Gen := by
  have hext : r.Extends s := ⟨hp, ⟨[], by rw [he, List.append_nil]⟩⟩
  have hO := hg.old
  have hv : ∀ i < r.exprs.length, nodeValue K s i = nodeValue K r i := fun i hi =>
    nodeValue_extend hO.detached hext hO.backward hO.below i hi
  have hl : ∀ i < r.exprs.length, s.exprLegs K i = r.exprLegs K i := fun i hi =>
    exprLegs_extend hO.detached hext hO.backward hO.below (itemsOn_of_wellTyped hO.typed) i hi
  have hcon : ∀ f ∈ s.faces, ∃ f₀ ∈ r.faces, f₀.2.2 = f.2.2 := fun f hf => by
    have := hfa.subset (List.mem_map_of_mem hf)
    exact List.mem_map.mp this
  have hbe : s.below = r.below := below_eq_of_exprs_eq he
  have hlen : s.exprs.length = r.exprs.length := by rw [he]
  have hplen : r.program.length ≤ s.program.length := by obtain ⟨m, hm⟩ := hp; rw [hm]; simp
  have hT : s.WellTyped K := wellTyped_extend hO hext fun i h₁ h₂ => by omega
  have hTy : s.ExprTyped K := exprTyped_extend_of hO hext hg.exprTyped hg.exprBackward fun i hi hge => by omega
  refine ⟨⟨hB, fun e hes => ENode.nodesBelow_mono hplen e (hO.below e (by rw [← he]; exact hes)), hT, hO.detached⟩,
    hTy, fun i hi c hc => ?_, hne, hon, fun j => by rw [he]; exact hg.linear j, ⟨?_, fun f hf => ?_⟩,
    fun fm hfm => ?_, by rw [hfo]; exact hg.formsNodup, ⟨fun h hh => ?_, fun f hf => ?_⟩, fun fm hfm => ?_,
    fun fm hfm => ?_, fun fm hfm => by rw [hfo] at hfm; exact hg.banks fm hfm, fun fm hfm => ?_, fun f hf => ?_, ?_,
    fixedArity_extend hext hO.below hg.fixedArity (new := []) (by rw [he, List.append_nil]) (by simp)⟩
  · have hi' : i < r.exprs.length := by omega
    rw [List.getElem_of_eq he hi] at hc
    exact hg.exprBackward i hi' c hc
  · exact (List.Perm.nodup_iff hfa).mpr hg.contentsFree.1
  · obtain ⟨f₀, hf₀, e⟩ := hcon f hf
    rw [he, ← e]; exact hg.contentsFree.2 f₀ hf₀
  · rw [hfo] at hfm
    obtain ⟨a, b, c⟩ := hg.mapsFree fm hfm
    refine ⟨by rw [he]; exact a, fun h => by rw [he] at h ⊢; exact b h, fun f hf => ?_⟩
    obtain ⟨f₀, hf₀, e⟩ := hcon f hf
    rw [← e]; exact c f₀ hf₀
  · rw [hfo] at hh; rw [hlen]; exact hg.below.forms h hh
  · obtain ⟨f₀, hf₀, e⟩ := hcon f hf
    rw [hlen, ← e]; exact hg.below.faces f₀ hf₀
  · rw [hfo] at hfm
    obtain ⟨a, b, h1, h2⟩ := hg.formItems fm hfm
    exact ⟨a, b, by rw [hl _ (hg.below.forms fm hfm).1, h1], by rw [hl _ (hg.below.forms fm hfm).2, h2]⟩
  · rw [hfo] at hfm
    exact (hg.sound fm hfm).of_values (by omega) fun i hi => hv i hi
  · rw [hfo] at hfm
    rw [hv _ (hg.below.forms fm hfm).2]; exact hg.gen fm hfm
  · obtain ⟨f₀, hf₀, e⟩ := hcon f hf
    obtain ⟨h, hh, hn⟩ := hg.hasForm f₀ hf₀
    exact ⟨h, by rw [hfo]; exact hh, by rw [hn, e]⟩
  · unfold Record.BelowSep
    rw [hbe, hlen, hfo]
    obtain ⟨b1, b2, b3⟩ := hg.belowSep
    refine ⟨((hfa.flatMap_right _).nodup_iff).mpr b1, b2, fun f hf fm hfm hne x hx hx' => ?_⟩
    obtain ⟨f₀, hf₀, e⟩ := hcon f hf
    exact b3 f₀ hf₀ fm hfm (by rw [e]; exact hne) x (by rw [e]; exact hx) hx'

/-- **The record on which the merged content is written keeps the invariants of the expressions**: the program of
the move, the two faces across the bigon first. -/
theorem Record.sbScratch_gstate {r : Record} (hI : RunInv K r) (hF : r.FormsSound K Kt) (hK : K.DetachedLocal)
    (hon : ∀ p < r.program.length, MagicBlocks.OnWord letters (r.program.word p)) {d : ℕ} (hFS : SBFaceShape r d) :
    (r.sbScratch d).GState K Kt letters (kbank K) (kgen K) := by
  have hg := Record.GState.of_runInv hI hF hK hon
  have hperm : ((r.sbScratch d).faces.map fun f => f.2.2).Perm (r.faces.map fun f => f.2.2) := by
    have := flatMap_perm_two r.faces (fun f => [f.2.2]) ([], [], 0) hFS.i₁_lt hFS.i₂_lt hFS.ne
    rw [List.map_eq_flatMap, List.map_eq_flatMap]
    refine List.Perm.trans ?_ this.symm
    have e : (r.sbScratch d).faces.flatMap (fun f => [f.2.2]) =
        ([(r.sbF₁ d).2.2] ++ [(r.sbF₂ d).2.2]) ++ (r.sbRestFaces d).flatMap (fun f => [f.2.2]) := by
      show (r.sbF₁ d :: r.sbF₂ d :: r.sbRestFaces d).flatMap _ = _
      simp
    rw [e]
    exact List.perm_append_comm
  exact hg.of_contents (Record.sb_extends hI d).program (Record.sb_backward hI d) rfl rfl hperm
    (Record.sb_progOn hI d wordClosed_ne hI.wordsNonempty) (Record.sb_progOn hI d (wordClosed_onWord letters) hon)

end SymPlGH.Paper.Section14Record
