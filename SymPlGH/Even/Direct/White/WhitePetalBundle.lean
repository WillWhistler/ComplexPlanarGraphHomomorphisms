module

public import SymPlGH.Even.Direct.ClearStem
public import SymPlGH.Even.Direct.Degree.DegreeTwoWrite
public import SymPlGH.Even.Direct.CrossStep
public import SymPlGH.Even.Direct.ChainStep

/-!
# The loop of the petal as one bundled strip

See Section 14. After the loop passage the
strand of the loop is a chain of strips from a leg of the hub to the leg of the fused corner; its crossings are one word,
the loop word `Y'`, and the chain is one strip on that word between the two grouping junctions (`bundleChainStep`, the
bundling of a stem as a writer step): `petalBundle_spec` gives its value, well-formedness, nodes, ribbons and words.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **A chain of strips becomes one bundled strip, as a writer step** (Lemmas 14.11 and 14.23 and
Theorem 14.1): the value, the
well-formedness, the nodes (the chain replaced by the bundling junction, one strip from `root` to the end of the chain
with `Y in` on `B` and `Y out` on `B'`, and the unbundling junction), the ribbons (the inner legs of the chain leave, `B`
and `B'` enter) and the words of the kept ribbons. -/
theorem petalBundle_spec (m : Macro) (wf : m.WellFormed) (s : Bool) (root : ℕ) (links : List StripLink)
    (ne : links ≠ []) (B B' e₀ : ℕ) (X : List MacroVertex)
    (hn : m.2.2.Perm (linkNodes (T.strip s) root links ++ X))
    (nd : (linkLegs root links ++ chainYs links).Nodup)
    (cw : ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand s) root links)
    (BNew : B ∉ m.2.1.map Prod.fst) (B'New : B' ∉ m.2.1.map Prod.fst) (BB' : B ≠ B')
    (empty : m.1.word e₀ = []) (helen : e₀ < m.1.length)
    (mates : ∀ l ∈ links, T.MatesOn (macroWord m l.1)) :
    macroDenote T.alphabet m = macroDenote T.alphabet (T.bundleChainStep m s root links B B' e₀) ∧
      (T.bundleChainStep m s root links B B' e₀).WellFormed ∧
      (T.bundleChainStep m s root links B B' e₀).2.2.Perm
        (X ++ [bundleNode e₀ (m.crossAt (chainCross links)) B' (chainCross links),
          stripNode (T.strip s) root B B' (linkEnd root links),
          unbundleNode e₀ (m.crossAt (chainCross links)) B (chainPartner links) (chainCross links)]) ∧
      (∃ more : WordProgram, (T.bundleChainStep m s root links B B' e₀).1 = m.1 ++ more) ∧
      (∀ e, e ∈ (T.bundleChainStep m s root links B B' e₀).2.1.map Prod.fst ↔
        (e ∈ m.2.1.map Prod.fst ∧ e ∉ (linkLegs root links).tail.dropLast) ∨ e = B ∨ e = B') ∧
      (∀ e ∈ m.2.1.map Prod.fst, e ∉ (linkLegs root links).tail.dropLast →
        macroWord (T.bundleChainStep m s root links B B' e₀) e = macroWord m e) ∧
      macroWord (T.bundleChainStep m s root links B B' e₀) B = crossWord (macroWord m) (chainCross links) ∧
      macroWord (T.bundleChainStep m s root links B B' e₀) B' = crossWord (macroWord m) (chainCross links) := by
  set m₀ := m.withCross (chainCross links) with hm₀
  set w := m.crossAt (chainCross links) with hw
  have wf₀ : m₀.WellFormed := m.wellFormed_extendWords wf _
  have subR : (linkNodes (T.strip s) root links).Subperm m₀.2.2 :=
    (List.sublist_append_left _ _).subperm.trans hn.symm.subperm
  have ysIn : ∀ x ∈ chainYs links, x ∈ m.2.1.map Prod.fst := fun x hx =>
    m₀.portList_mem wf₀ subR ((linkNodes_portList (T.strip s) root links).symm.subset
      (List.mem_append_right _ (List.mem_append_right _ hx)))
  have chainIn : ∀ x ∈ linkLegs root links, x ∈ m.2.1.map Prod.fst := fun x hx =>
    m₀.portList_mem wf₀ subR (linkLegs_mem_portList _ _ _ ne x hx)
  have same : ∀ x ∈ m.2.1.map Prod.fst, macroWord m₀ x = macroWord m x := fun x hx =>
    m.macroWord_withCross wf _ x hx
  have lY : ∀ l ∈ links, l.1 ∈ chainYs links ∧ l.2.1 ∈ chainYs links := fun l hl =>
    ⟨List.mem_flatMap.mpr ⟨l,hl,by simp⟩,List.mem_flatMap.mpr ⟨l,hl,by simp⟩⟩
  have crossIn : ∀ e ∈ (chainCross links).map Prod.fst, e ∈ m.2.1.map Prod.fst := by
    intro e he
    simp only [chainCross,List.map_map,Function.comp_def,List.mem_map] at he
    obtain ⟨l,hl,rfl⟩ := he
    rcases linkOuter_mem l with h | h <;> rw [h]
    · exact ysIn _ (lY l hl).1
    · exact ysIn _ (lY l hl).2
  have crossEq : crossWord (macroWord m₀) (chainCross links) = crossWord (macroWord m) (chainCross links) :=
    crossWord_congr _ _ _ fun e he => same e (crossIn e he)
  have hwWord : m₀.1.word w = crossWord (macroWord m₀) (chainCross links) := by
    rw [m.word_crossAt wf _ crossIn,crossEq]
  have cw₀ : ChainWords (macroWord m₀) T.oldLetters T.letterPath (T.L.strand s) root links :=
    ⟨fun e he => by rw [same e (chainIn e he)]; exact cw.1 e he,fun l hl => by
      rw [same _ (ysIn _ (lY l hl).1),same _ (ysIn _ (lY l hl).2)]; exact cw.2 l hl⟩
  have empty₀ : m₀.1.word e₀ = [] := by rw [m.word_withCross_lt _ e₀ helen]; exact empty
  have helen₀ : e₀ < m₀.1.length := lt_of_lt_of_le helen (m.length_le_withCross _)
  have value := T.macroDenote_chainBundle m₀ wf₀ s root B B' e₀ w links ne subR nd cw₀ BNew B'New BB' hwWord
    empty₀ (fun l hl => by rw [same _ (ysIn _ (lY l hl).1)]; exact mates l hl)
  have wf' := T.wellFormed_chainBundle m₀ wf₀ s root B B' e₀ w links ne subR nd BNew B'New BB' (m.crossAt_lt _)
    helen₀
  set I := (linkLegs root links).tail.dropLast with hI
  have fresh : ∀ e ∈ [B,B'], e ∉ m.2.1.map Prod.fst := by
    intro e he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl
    · exact BNew
    · exact B'New
  have ndFresh : ([(B,w),(B',w)].map Prod.fst).Nodup := by simp [BB']
  refine ⟨(macroDenote_extendWords T.alphabet m wf _).symm.trans value,wf',
    Macro.replaceRegion_nodes m₀ _ _ _ _ X hn,⟨_,rfl⟩,fun e => ?_,fun e he hI' => ?_,?_,?_⟩
  · show e ∈ (m₀.replaceRegion _ _ I [(B,w),(B',w)]).2.1.map Prod.fst ↔ _
    rw [mem_names_replaceRegion]
    simp [hm₀,Macro.withCross,Macro.extendWords]
  · show macroWord (m₀.replaceRegion _ _ I [(B,w),(B',w)]) e = _
    rw [macroWord_replaceRegion m₀ _ _ I _ e hI' (by
      intro h'
      simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at h'
      rcases h' with rfl | rfl
      · exact BNew he
      · exact B'New he),same e he]
  · show macroWord (m₀.replaceRegion _ _ I [(B,w),(B',w)]) B = _
    rw [macroWord_replaceRegion_fresh m₀ _ _ I _ ndFresh B w (by simp) (fun h' => absurd h' BNew),hwWord,crossEq]
  · show macroWord (m₀.replaceRegion _ _ I [(B,w),(B',w)]) B' = _
    rw [macroWord_replaceRegion_fresh m₀ _ _ I _ ndFresh B' w (by simp) (fun h' => absurd h' B'New),hwWord,crossEq]

end ReplayTable

end SymPlGH.Record.Direct
