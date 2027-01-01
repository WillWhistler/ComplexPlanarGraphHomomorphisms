module

public import SymPlGH.Paper.Section14RecordMoveShadedDenotesVerts
public import SymPlGH.Paper.Section14RecordMoveShadedLeafReadouts

/-!
# The readout leaves after the shaded bigon (Lemma 14.9(a), proof of Lemma 14.23)

A hanging tree on a dart that survives the shaded bigon stands for the same tree after the move
(`SbAt.stretch_keep`). The readout leaves of the trees of `x` and `y` before their normal forms are readout leaves of
the old trees of `x` and `y` and of the hanging trees of the bigon on their sides (`Record.sbTx_readouts`,
`Record.sbTy_readouts`), so they read the strings of their nodes, and so do those of the normal forms
(`SbAt.nx_readoutOk`, `SbAt.ny_readoutOk`). Hence every readout leaf of a tree of the record after the move reads the
string of its node on its legs (`SbAt.after_readouts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

/-- **The readout leaves of the tree of `x` before its normal form**: those of the old tree of `x` and of the hanging
trees of the left side. -/
theorem Record.sbTx_readouts (r : Record) (d : ℕ) : ∀ o ∈ (r.sbTx d).readoutLeaves,
    o ∈ (r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil)).2.readoutLeaves ∨
      ∃ f ∈ (r.sbParts d).J ++ (r.sbParts d).I, f.1 = false ∧ o ∈ f.2.readoutLeaves := by
  intro o ho
  rcases RTree.readoutLeaves_sbSubstCorner_sub _ _ _ o ho with ho | ho
  · exact .inl (readoutLeaves_sbRerootAt_sub _ _ _ _ o ho)
  · exact .inr (readoutLeaves_xgR_sub _ _ _ o ho)

/-- **The readout leaves of the tree of `y` before its normal form**: those of the old tree of `y` and of the hanging
trees of the right side. -/
theorem Record.sbTy_readouts (r : Record) (d : ℕ) : ∀ o ∈ (r.sbTy d).readoutLeaves,
    o ∈ (r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil)).2.readoutLeaves ∨
      ∃ f ∈ (r.sbParts d).J ++ (r.sbParts d).I, f.1 = true ∧ o ∈ f.2.readoutLeaves := by
  intro o ho
  rcases RTree.readoutLeaves_sbSubstCorner_sub _ _ _ o ho with ho | ho
  · exact .inl (readoutLeaves_sbRerootAt_sub _ _ _ _ o ho)
  · exact .inr (readoutLeaves_ygR_sub _ _ _ o ho)

section Parts

variable {K : RecordKit} {r : Record} (hI : RunInv K r) (d : ℕ) (Ks : StrandKit)
include hI

/-- **The readout leaves of the new tree of `x` read the strings of their nodes** on the program of the normal forms,
when those of its tree before the normal form are on nodes of the program of the record and read their strings
there. -/
theorem Record.sb_readoutOk_x
    (h : ∀ o ∈ (r.sbTx d).readoutLeaves, o.2.2.1 < r.program.length ∧ ReadoutOk Ks r.program o) :
    ∀ o ∈ (r.sbParts d).nx.1.readoutLeaves, ReadoutOk Ks (r.sb d).program o := by
  have hpx := Record.sb_pre_x hI d
  obtain ⟨⟨c, ec⟩, hB, -, -⟩ := Record.sb_sLL_spec hI d
  have h₀ : ∀ o ∈ (r.sbTx d).readoutLeaves, ReadoutOk Ks (r.sbParts d).sLL.2 o := by
    intro o ho
    rw [ec]
    exact (h o ho).2.append c hI.backward (h o ho).1
  have sx := RTree.norm_spec shadedKit₀ false (r.sbTx d)
    ((r.sbParts d).sLL.2, 2 * r.sbKeyBound + 1 + (r.sbParts d).sL.1.length) hB hpx.1 hpx.2.1 hpx.2.2
  have hn := RTree.norm_readoutOk Ks (r.sbTx d)
    ((r.sbParts d).sLL.2, 2 * r.sbKeyBound + 1 + (r.sbParts d).sL.1.length) hB hpx.1 hpx.2.1 hpx.2.2 h₀
  obtain ⟨m, hm⟩ := (Record.sb_norm_y hI d shadedKit₀ false).grow
  intro o ho
  rw [Record.sb_program]
  show ReadoutOk Ks (r.sbParts d).ny.2.1.1 o
  rw [hm]
  exact (hn o ho).append m sx.1.backward (RTree.readoutLeaves_spec_m2d _ sx.2.1 o ho).2

/-- **The readout leaves of the new tree of `y` read the strings of their nodes** on the program of the normal forms,
when those of its tree before the normal form are on nodes of the program of the record and read their strings
there. -/
theorem Record.sb_readoutOk_y
    (h : ∀ o ∈ (r.sbTy d).readoutLeaves, o.2.2.1 < r.program.length ∧ ReadoutOk Ks r.program o) :
    ∀ o ∈ (r.sbParts d).ny.1.readoutLeaves, ReadoutOk Ks (r.sb d).program o := by
  have hpy := Record.sb_pre_y hI d
  have hox := Record.sb_norm_x hI d shadedKit₀ false
  obtain ⟨⟨c, ec⟩, -, -, -⟩ := Record.sb_sLL_spec hI d
  obtain ⟨a, ea⟩ := hox.grow
  have h₀ : ∀ o ∈ (r.sbTy d).readoutLeaves, ReadoutOk Ks (r.sbParts d).nx.2.1.1 o := by
    intro o ho
    rw [ea, ec, List.append_assoc]
    exact (h o ho).2.append (c ++ a) hI.backward (h o ho).1
  have hn := RTree.norm_readoutOk Ks (r.sbTy d) (r.sbParts d).nx.2.1 hox.backward hpy.1 hpy.2.1 hpy.2.2 h₀
  rw [Record.sb_program]
  exact hn

end Parts

namespace SbAt

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {r : Record} {d : ℕ} {nm : Naming} {D : Type} [Fintype D]
  [DecidableEq D] {e : D ≃ Fin r.graph.count} {st : OState D} {ds : List D} {c e₀ : D}

/-- **A hanging tree on a dart that survives the shaded bigon stands for the same tree after the move**, on the
program of the move with its forms and the naming after the move. -/
theorem stretch_keep (h : SbAt Kt K letters decs PM r d nm e st ds c e₀) {s₀ : ℕ × List (Bool × RTree)}
    (hs₀ : s₀ ∈ r.stretches) (hk : ubKeep r.graph d s₀.1 = true) {g : Bool × RTree} (hg : g ∈ s₀.2)
    {bank : Bool → ℕ → Prop} {Gen : NVal → Prop} (ops : KitFormOps K Kt letters bank Gen) (zpx zpy zLx zLy : List ℕ) :
    g.2.toCTree (r.sbF d ops).program (sbNaming r d nm zpx zpy zLx zLy) = g.2.toCTree r.program nm := by
  set w := e.symm ⟨s₀.1, h.run.stretchesKeyed.2 s₀ hs₀⟩ with hw
  have hew : (e w).val = s₀.1 := by rw [hw, Equiv.apply_symm_apply]
  have hl : r.stretches.lookup (e w).val = some s₀.2 := by
    rw [hew]; exact lookup_of_mem_nodup h.run.stretchesKeyed.1 (by simpa using hs₀)
  have hd' := h.den
  obtain ⟨-, ⟨hL, hR, -, hC, -, -, hFr, -⟩, -⟩ := hd'
  have hF : ∀ v, (e (SymPlGH.Decision.Even.Open.facePerm st.S v)).val = r.graph.F (e v) := sb_enum_face hL hR
  have hJ : (r.sbParts d).J = (r.stretches.lookup (e (SymPlGH.Decision.Even.Open.facePerm st.S e₀)).val).getD [] := by
    show (r.stretches.lookup (r.graph.sbE₂ d)).getD [] = _
    rw [hF, h.dart]; rfl
  have hI' : (r.sbParts d).I = (r.stretches.lookup (e e₀).val).getD [] := by
    show (r.stretches.lookup (r.graph.sbE₁ d)).getD [] = _
    rw [h.dart]
  have hJI : stretchLegs r.program nm ((r.sbParts d).J ++ (r.sbParts d).I) =
      st.deco.fringeLegs (SymPlGH.Decision.Even.Open.facePerm st.S e₀) ++ st.deco.fringeLegs e₀ := by
    rw [stretchLegs_append, hJ, hI', stretchLegs_lookup h.den, stretchLegs_lookup h.den]
  have hk' := (ubKeep_iff r.graph d _).mp hk
  have hFF := h.faceShape.FF
  have hz₁ : w ≠ e₀ ∧ w ≠ SymPlGH.Decision.Even.Open.facePerm st.S e₀ := by
    have he₀ := h.dart
    have hfe : (e (SymPlGH.Decision.Even.Open.facePerm st.S e₀)).val = r.graph.F (r.graph.sbE₁ d) := by
      rw [hF, he₀]
    unfold DartCode.sbE₁ at he₀ hfe
    by_cases hs : r.graph.shore.getD d false = true
    · simp only [hs, ↓reduceIte] at he₀ hfe
      rw [hFF] at hfe
      exact ⟨fun h' => hk'.2.1 (by rw [← hew, h', he₀]), fun h' => hk'.1 (by rw [← hew, h', hfe])⟩
    · simp only [hs, Bool.false_eq_true, ↓reduceIte] at he₀ hfe
      exact ⟨fun h' => hk'.1 (by rw [← hew, h', he₀]), fun h' => hk'.2.1 (by rw [← hew, h', hfe])⟩
  have hgt : g.2 ∈ r.trees := by
    unfold Record.trees
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, mem_of_lookup' hl, List.mem_map_of_mem hg⟩)
  rw [Record.sbF_toCTree_old h.run ops _ hgt]
  refine sb_toCTree_keep h.run d nm zpx zpy zLx zLy hgt fun n hn hnJI => ?_
  have hzl : n ∈ st.deco.fringeLegs w := by
    rw [← stretchLegs_lookup h.den w, hl, Option.getD_some]
    exact List.mem_flatMap.mpr ⟨g, hg, hn⟩
  have hzb : w ∈ st.blacks.flatten := by
    refine (mem_blacks_iff_m2d h.uinv w).mpr ?_
    rw [hC]
    exact h.run.stretchesShaded _ (mem_of_lookup' hl)
  rw [hJI] at hnJI
  have side : ∀ z : D, z ≠ w → n ∈ st.deco.fringeLegs z → False := by
    intro z hzw hz
    by_cases hb : z ∈ st.blacks.flatten
    · exact fringeLegs_disjoint h.uinv hzb hb (Ne.symm hzw) hzl hz
    · have hw' : st.C.faceColour z = false := by
        cases hcol : st.C.faceColour z
        · rfl
        · exact absurd ((mem_blacks_iff_m2d h.uinv _).mpr hcol) hb
      rw [deco_fringeLegs_m2d, show st.fringes z = [] from fringes_nil_of_white h.den h.run hw'] at hz
      simp at hz
  rcases List.mem_append.mp hnJI with h₁ | h₁
  · exact side _ (Ne.symm hz₁.2) h₁
  · exact side _ (Ne.symm hz₁.1) h₁

/-- **The readout leaves of the trees of the ends of the bigon before their normal forms**, on the side of each end:
on nodes of the program of the record, reading the strings of their nodes. -/
theorem end_readoutOk (h : SbAt Kt K letters decs PM r d nm e st ds c e₀) :
    (∀ o ∈ (r.sbTx d).readoutLeaves, o.2.2.1 < r.program.length ∧ ReadoutOk (Kt.strand false) r.program o) ∧
    ∀ o ∈ (r.sbTy d).readoutLeaves, o.2.2.1 < r.program.length ∧ ReadoutOk (Kt.strand true) r.program o := by
  have hd' := h.den
  obtain ⟨-, ⟨hL, hR, -, -, -, -, hFr, -⟩, -⟩ := hd'
  have hF : ∀ v, (e (SymPlGH.Decision.Even.Open.facePerm st.S v)).val = r.graph.F (e v) := sb_enum_face hL hR
  have he₂ : (e (SymPlGH.Decision.Even.Open.facePerm st.S e₀)).val = r.graph.sbE₂ d := by rw [hF, h.dart]; rfl
  have hsh₂ : st.C.shore (SymPlGH.Decision.Even.Open.facePerm st.S e₀) = true := by
    rw [st.C.shore_at_next_face, h.shore]; rfl
  have vert : ∀ (z : D) (sd : Bool), st.C.shore z = sd →
      ∀ o ∈ (r.vertexTrees.getD (r.vertexTrees.findIdx fun v => decide (r.graph.SameCycle r.graph.L v.1 (e z)))
        (0, .equality .nil)).2.readoutLeaves, o.2.2.1 < r.program.length ∧ ReadoutOk (Kt.strand sd) r.program o := by
    intro z sd hz
    obtain ⟨hlt, v, hv, hzv, -, hM⟩ := sb_findIdx_spec h.den h.uinv z
    have hsv : st.C.shore v.root = sd := by
      rw [← hz]
      have hcyc : IsCycleList st.S.left⁻¹ (v.root :: v.ds) :=
        h.uinv.records.vertCycle (v.root, v.ds) (List.mem_map.mpr ⟨v, hv, rfl⟩)
      exact shore_of_sameCycle_left (Equiv.Perm.sameCycle_inv.mp (hcyc.sameCycle_of_mem List.mem_cons_self hzv))
    rw [hsv] at hM
    have ht := vertex_mem_trees r (getD_mem_vertexTrees hlt)
    have hok := h.uinv.tree_ok v hv
    rw [hsv] at hok
    exact old_readoutOk h.den h.run hM hok.1 hok.2.1 ht.1 ht.2
  have hang : ∀ g ∈ (r.sbParts d).J ++ (r.sbParts d).I, ∀ o ∈ g.2.readoutLeaves,
      o.2.2.1 < r.program.length ∧ ReadoutOk (Kt.strand g.1) r.program o := by
    have hJ : (r.sbParts d).J = (r.stretches.lookup (e (SymPlGH.Decision.Even.Open.facePerm st.S e₀)).val).getD [] := by
      show (r.stretches.lookup (r.graph.sbE₂ d)).getD [] = _
      rw [he₂]
    have hI : (r.sbParts d).I = (r.stretches.lookup (e e₀).val).getD [] := by
      show (r.stretches.lookup (r.graph.sbE₁ d)).getD [] = _
      rw [h.dart]
    have one : ∀ z : D, ∀ g ∈ (r.stretches.lookup (e z).val).getD [], ∀ o ∈ g.2.readoutLeaves,
        o.2.2.1 < r.program.length ∧ ReadoutOk (Kt.strand g.1) r.program o := by
      intro z g hg
      obtain ⟨f, hf, hfg⟩ := forall₂_mem_right_m2d (hFr z) g hg
      have hok := h.uinv.fringe_ok z f hf
      rw [hfg.1] at hok
      have hm := hfg.2
      rw [hfg.1] at hm
      have ht := stretch_mem_trees r hg
      exact old_readoutOk h.den h.run hm hok.2.1 hok.2.2.1 ht.1 ht.2
    intro g hg
    rcases List.mem_append.mp hg with hg | hg
    · rw [hJ] at hg; exact one _ g hg
    · rw [hI] at hg; exact one _ g hg
  constructor
  · intro o ho
    rcases Record.sbTx_readouts r d o ho with ho | ⟨g, hg, hg₁, ho⟩
    · have := vert e₀ false h.shore o
      rw [h.dart] at this
      exact this ho
    · have := hang g hg o ho
      rw [hg₁] at this
      exact this
  · intro o ho
    rcases Record.sbTy_readouts r d o ho with ho | ⟨g, hg, hg₁, ho⟩
    · have := vert (SymPlGH.Decision.Even.Open.facePerm st.S e₀) true hsh₂ o
      rw [he₂] at this
      exact this ho
    · have := hang g hg o ho
      rw [hg₁] at this
      exact this

end SbAt

end SymPlGH.Paper.Section14Record
