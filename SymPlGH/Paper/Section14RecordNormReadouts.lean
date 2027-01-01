module

public import SymPlGH.Paper.Section14RecordMoveClearVertexCoreReadouts
public import SymPlGH.Paper.Section14RecordNormSpec
public import SymPlGH.Paper.Section14RecordMoveShadedExtends

/-!
# The readout leaves of a normal form read the strings of their nodes (proof of Lemma 14.23, `Trees`)

The normal form of a tree whose readout leaves read the strings of their nodes (`ReadoutOk`) has the same property
on the program after it (`RTree.norm_readoutOk`): merged and kept crossings only append nodes, and a crossing absorbed
into a readout leaf writes the node `X^∨ Z X` of the new leaf, whose tree reads one more absorbed string
(`ReadoutOk.absorbAt`). With the letters of the tree read on its legs, every readout leaf then reads the string of its
node on its legs (`RTree.norm_readoutWords`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-- **An absorbed crossing of either passage keeps the readout leaf reading the string of its node.** -/
theorem ReadoutOk.absorbAt {K : StrandKit} {ws : WordProgram} (hB : Backward ws) {p z : ℕ} (inv : Bool)
    (hp : p < ws.length) (hz : z < ws.length) {key k d : ℕ} (h : ReadoutOk K ws (key, k, z, d)) (key' : ℕ) :
    ReadoutOk K (ws ++ absorbNodes ws p z inv) (key', k, ws.length + 2, d + 1) := by
  unfold ReadoutOk at h ⊢
  simp only at h ⊢
  rw [peel_absorbNodes ws hB p z d inv hp hz, word_absorbNodes ws p z inv hp hz]
  simp only [rdWord, h, List.append_assoc]

/-- **A crossing over a tree in normal form keeps its readout leaves reading the strings of their nodes.** -/
theorem RTree.crossOn_readoutOk (K : StrandKit) (key p : ℕ) (inv : Bool) (c' : RTree) (s : WordProgram × ℕ)
    (hB : Backward s.1) (hp : p < s.1.length) (hb : c'.NodesBelow s.1.length)
    (hr : ∀ o ∈ c'.readoutLeaves, ReadoutOk K s.1 o) :
    ∀ o ∈ (RTree.crossOn key p inv c' s).1.readoutLeaves, ReadoutOk K (RTree.crossOn key p inv c' s).2.1.1 o := by
  intro o ho
  match c', hb, hr, ho with
  | .equality .nil, _, _, ho => simp [RTree.crossOn, RTree.readoutLeaves, RForest.readoutLeaves] at ho
  | .crossing k₂ p₂ inv₂ c₂, hb, hr, ho =>
    simp only [RTree.crossOn, RTree.readoutLeaves] at ho ⊢
    obtain ⟨more, hm⟩ := mergeNodes_grow s.1 p inv p₂ inv₂
    rw [hm]
    exact (hr o (by simpa [RTree.readoutLeaves] using ho)).append more hB
      (RTree.readoutLeaves_spec_m2d c₂ hb.2 o ho).2
  | .readout kr k z d, hb, hr, ho =>
    simp only [RTree.crossOn, RTree.readoutLeaves, List.mem_singleton] at ho ⊢
    subst ho
    exact (hr (kr, k, z, d) (by simp [RTree.readoutLeaves])).absorbAt hB inv hp hb s.2
  | .equality (.cons t rest), _, hr, ho =>
    simp only [RTree.crossOn, RTree.readoutLeaves] at ho ⊢
    exact hr o ho
  | .corner _, _, _, ho => simp [RTree.crossOn, RTree.readoutLeaves] at ho

mutual
/-- **The normal form keeps the readout leaves reading the strings of their nodes.** -/
theorem RTree.norm_readoutOk (K : StrandKit) : ∀ (t : RTree) (s : WordProgram × ℕ), Backward s.1 →
    t.NodesBelow s.1.length → (∀ κ ∈ t.keys, κ < s.2) → t.ReadoutsFit s.1 →
    (∀ o ∈ t.readoutLeaves, ReadoutOk K s.1 o) →
    ∀ o ∈ (t.norm s).1.readoutLeaves, ReadoutOk K (t.norm s).2.1.1 o
  | .equality cs, s, hB, hb, hk, hf, hr => by
    intro o ho
    simp only [RTree.norm, RTree.readoutLeaves_collapse_m2d, List.mem_flatMap] at ho
    obtain ⟨u, hu, ho⟩ := ho
    exact RForest.norm_readoutOk K cs s hB hb hk hf hr u hu o ho
  | .crossing key p inv c, s, hB, hb, hk, hf, hr => by
    simp only [RTree.NodesBelow, RTree.keys, List.mem_cons, forall_eq_or_imp, RTree.ReadoutsFit] at hb hk hf
    obtain ⟨hok, hb', hk', hf', -⟩ := RTree.norm_spec shadedKit₀ false c s hB hb.2 hk.2 hf
    have ih := RTree.norm_readoutOk K c s hB hb.2 hk.2 hf hr
    obtain ⟨m, hm⟩ := hok.grow
    have hp : p < (c.norm s).2.1.1.length := by rw [hm]; simp; omega
    exact RTree.crossOn_readoutOk K key p inv (c.norm s).1 (c.norm s).2.1 hok.backward hp hb' ih
  | .readout key k p d, s, _, _, _, _, hr => hr
  | .corner _, s, _, _, _, _, _ => by intro o ho; simp [RTree.norm, RTree.readoutLeaves] at ho

theorem RForest.norm_readoutOk (K : StrandKit) : ∀ (cs : RForest) (s : WordProgram × ℕ), Backward s.1 →
    cs.NodesBelow s.1.length → (∀ κ ∈ cs.keys, κ < s.2) → RTree.ReadoutsFit s.1 (.equality cs) →
    (∀ o ∈ cs.readoutLeaves, ReadoutOk K s.1 o) →
    ∀ u ∈ (cs.norm s).1, ∀ o ∈ u.readoutLeaves, ReadoutOk K (cs.norm s).2.1.1 o
  | .nil, _, _, _, _, _, _ => by intro u hu; simp [RForest.norm] at hu
  | .cons t rest, s, hB, hb, hk, hf, hr => by
    simp only [RForest.NodesBelow, RForest.keys, List.mem_append, RTree.ReadoutsFit,
      RTree.ReadoutsFit.RForest.ReadoutsFit] at hb hk hf
    obtain ⟨hok, hb', hk', hf', -⟩ := RTree.norm_spec shadedKit₀ false t s hB hb.1 (fun κ h => hk κ (.inl h)) hf.1
    obtain ⟨m₁, hm₁⟩ := hok.grow
    have hl₁ : s.1.length ≤ (t.norm s).2.1.1.length := by rw [hm₁]; simp
    have hbr := RForest.nodesBelow_mono hl₁ rest hb.2
    have hkr : ∀ κ ∈ rest.keys, κ < (t.norm s).2.1.2 := fun κ h => by have := hk κ (.inr h); have := hok.keys; omega
    have hfr : RTree.ReadoutsFit (t.norm s).2.1.1 (.equality rest) := by
      rw [hm₁]; exact RTree.readoutsFit_of_append s.1 m₁ hB (.equality rest) hb.2 hf.2
    obtain ⟨hok₂, -, -, -, -⟩ := RForest.norm_spec shadedKit₀ false rest (t.norm s).2.1 hok.backward hbr hkr hfr
    obtain ⟨m₂, hm₂⟩ := hok₂.grow
    have ih₁ := RTree.norm_readoutOk K t s hB hb.1 (fun κ h => hk κ (.inl h)) hf.1
      (fun o ho => hr o (by simp [RForest.readoutLeaves, ho]))
    have hr₂ : ∀ o ∈ rest.readoutLeaves, ReadoutOk K (t.norm s).2.1.1 o := by
      intro o ho
      rw [hm₁]
      exact (hr o (by simp [RForest.readoutLeaves, ho])).append m₁ hB (RForest.readoutLeaves_spec_m2d rest hb.2 o ho).2
    have ih₂ := RForest.norm_readoutOk K rest (t.norm s).2.1 hok.backward hbr hkr hfr hr₂
    intro u hu o ho
    simp only [RForest.norm, List.mem_append] at hu
    rcases hu with hu | hu
    · have hot : o ∈ (t.norm s).1.readoutLeaves := by
        rw [← RTree.readoutLeaves_spliceOne]; exact List.mem_flatMap.mpr ⟨u, hu, ho⟩
      show ReadoutOk K (rest.norm (t.norm s).2.1).2.1.1 o
      rw [hm₂]
      exact (ih₁ o hot).append m₂ hok.backward (RTree.readoutLeaves_spec_m2d _ hb' o hot).2
    · exact ih₂ u hu o ho
end

end SymPlGH.Paper.Section14Record
