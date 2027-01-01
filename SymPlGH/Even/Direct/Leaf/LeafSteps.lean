module

public import SymPlGH.Even.Direct.Leaf.LeafDrawing
public import SymPlGH.Even.Direct.StepReplay
public import SymPlGH.Even.Direct.JunctionReplayLabels

/-!
# The leaf-labelled words of the ribbons through the steps of a writer

Lemmas 14.23, 14.34 and 14.37 (each segment
references a ribbon interval forward or in reversed dual order, or starts a fresh letter).

The steps of a writer move the leaf-labelled words of the ribbons as they move their words: a kept ribbon keeps its
leaf-labelled word, a fresh ribbon reads the leaf-labelled word at its address, and the concatenated word of crossings
reads the leaf-labelled words of the crossed ribbons at their ports (`crossLabelled`), each in reversed dual order
when it is read as its dual (`leafWord_crossNodes`, `Macro.leafWord_crossAt`). The classification of the ribbons of a
drawing after a step (`LeafWordsVia`) refines that of their words (`LeafWordsVia.wordsVia`).

Labelled words reproduce the leaf-labelled ribbons of old letters of a drawing (`LeafReplaysOn`) after a step whose
events write its new ribbons of old letters with their leaf-labelled words and leave the kept ribbons alone
(`LeafReplaysOn.step`); they then reproduce the ribbons (`LeafReplaysOn.replays_on`). The events of a bundled wire, a
clearing and a corner pass write the labelled words of the crossed ribbons at their ports
(`replay_bundleEvents_labels`, `replay_clearEvents_labels`, `replay_passEvents_labels`), which are their leaf-labelled
words when the labelled words of the crossed ribbons are (`flatMap_crossLabelled_congr`).

* `map_fst_crossLabelled`, `map_fst_flatMap_crossLabelled`, `flatMap_crossLabelled_congr`, `leafWord_crossNodes`,
  `Macro.leafWord_crossAt`.
* `Macro.leafWord_extendWords'`, `ReplayTable.permCopy_leafWord` (the other steps: `Macro.leafWord_replaceRegion`,
  `Macro.leafWord_replaceRegion_fresh`, `Macro.leafWord_mergeRegion`, `Macro.leafWord_rename`).
* `LeafWordsVia`, `LeafWordsVia.trans`, `LeafWordsVia.mono`, `LeafWordsVia.wordsVia`, `leafWordsVia_refl`,
  `leafWordsVia_extendWords`, `leafWordsVia_replaceRegion`, `leafWordsVia_mergeRegion`, `leafWordsVia_rename`.
* `LeafReplaysOn`, `LeafReplaysOn.step`, `LeafReplaysOn.replays_on`, `LeafReplaysOn.extendWords`,
  `LeafReplaysOn.mergeRegion`, `LeafReplaysOn.rename`, `LeafReplaysOn.replaceRegion_nil`,
  `ReplayTable.leafReplaysOn_permCopy`, `ReplayTable.leafReplaysOn_of_permCopy`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-! ## The concatenated leaf-labelled word of crossings -/

/-- The concatenated labelled word of crossings reads only the crossed ribbons. -/
theorem flatMap_crossLabelled_congr {lw lw' : ℕ → LabelledWord} {ξ : List (ℕ × Bool)}
    (h : ∀ p ∈ ξ, lw p.1 = lw' p.1) : ξ.flatMap (crossLabelled lw) = ξ.flatMap (crossLabelled lw') := by
  refine List.flatMap_congr fun p hp => ?_
  unfold crossLabelled
  rw [h p hp]

/-- **The written leaf-labelled word is the concatenated leaf-labelled word of the crossings**
(Lemmas 14.23, 14.34 and 14.37). -/
theorem leafWord_crossNodes (lw : ℕ → LabelledWord) (addr : ℕ → ℕ) :
    ∀ (ξ : List (ℕ × Bool)) (ws : WordProgram),
      (∀ e ∈ ξ.map Prod.fst, addr e < ws.length ∧ ws.leafWord (addr e) = lw e) →
      (ws ++ crossNodes addr ws.length ξ).leafWord (crossAddress addr ws.length ξ) = ξ.flatMap (crossLabelled lw)
  | [], ws, _ => by
      simp only [crossAddress, crossNodes, List.length_singleton, Nat.add_sub_cancel]
      exact WordProgram.leafWord_empty _ (by simp)
  | (e,b) :: ξ, ws, good => by
      have ge := good e (by simp)
      have rest : ∀ e' ∈ ξ.map Prod.fst, addr e' < ws.length ∧ ws.leafWord (addr e') = lw e' :=
        fun e' he' => good e' (by simp [he'])
      cases b
      · -- a crossing `(e, false)`: the leaf-labelled word of `e`
        have ih := leafWord_crossNodes lw addr ξ ws rest
        have nz := crossNodes_ne_nil addr ws.length ξ
        set N := crossNodes addr ws.length ξ with hN
        have eq : ws ++ crossNodes addr ws.length ((e,false) :: ξ) =
            (ws ++ N) ++ [.cat (addr e) (ws.length + N.length - 1)] := by
          simp [crossNodes, hN]
        have addrEq : crossAddress addr ws.length ((e,false) :: ξ) = (ws ++ N).length := by
          simp [crossAddress, crossNodes, ← hN]
        have hlen : (ws ++ N).length = ws.length + N.length := List.length_append
        rw [addrEq, eq]
        have node : ((ws ++ N) ++ [WordNode.cat (addr e) (ws.length + N.length - 1)]).getD (ws ++ N).length .empty =
            .cat (addr e) (ws.length + N.length - 1) := by simp
        rw [WordProgram.leafWord_cat _ node (by omega) (by omega),
          WordProgram.leafWord_append _ _ (show addr e < (ws ++ N).length by omega),
          WordProgram.leafWord_append _ _ ge.1, ge.2,
          WordProgram.leafWord_append _ _ (show ws.length + N.length - 1 < (ws ++ N).length by omega)]
        rw [crossAddress] at ih
        rw [ih]
        simp [crossLabelled]
      · -- a crossing `(e, true)`: the reversed dual of the leaf-labelled word of `e`
        set ws₁ := ws ++ [WordNode.dual (addr e)] with h₁
        have len₁ : ws₁.length = ws.length + 1 := by simp [h₁]
        have rest₁ : ∀ e' ∈ ξ.map Prod.fst, addr e' < ws₁.length ∧ ws₁.leafWord (addr e') = lw e' := fun e' he' =>
          ⟨by rw [len₁]; exact Nat.lt_succ_of_lt (rest e' he').1,
            by rw [h₁, WordProgram.leafWord_append _ _ (rest e' he').1]; exact (rest e' he').2⟩
        have ih := leafWord_crossNodes lw addr ξ ws₁ rest₁
        rw [len₁] at ih
        have nz := crossNodes_ne_nil addr (ws.length + 1) ξ
        set N := crossNodes addr (ws.length + 1) ξ with hN
        have eq : ws ++ crossNodes addr ws.length ((e,true) :: ξ) =
            (ws₁ ++ N) ++ [.cat ws.length (ws.length + 1 + N.length - 1)] := by
          simp [crossNodes, h₁, hN]
        have addrEq : crossAddress addr ws.length ((e,true) :: ξ) = (ws₁ ++ N).length := by
          simp [crossAddress, crossNodes, len₁, ← hN]; omega
        have hlen : (ws₁ ++ N).length = ws.length + 1 + N.length := by rw [List.length_append, len₁]
        rw [addrEq, eq]
        have node : ((ws₁ ++ N) ++ [WordNode.cat ws.length (ws.length + 1 + N.length - 1)]).getD (ws₁ ++ N).length
            .empty = .cat ws.length (ws.length + 1 + N.length - 1) := by simp
        rw [WordProgram.leafWord_cat _ node (by omega) (by omega),
          WordProgram.leafWord_append _ _ (show ws.length < (ws₁ ++ N).length by omega),
          WordProgram.leafWord_append _ _ (show ws.length < ws₁.length by omega),
          WordProgram.leafWord_append _ _ (show ws.length + 1 + N.length - 1 < (ws₁ ++ N).length by omega)]
        have dualNode : ws₁.getD ws.length .empty = .dual (addr e) := by simp [h₁]
        rw [WordProgram.leafWord_dual _ dualNode ge.1, h₁, WordProgram.leafWord_append _ _ ge.1, ge.2]
        rw [crossAddress] at ih
        rw [ih]
        simp [crossLabelled]

/-- **The concatenated word of crossings written after a drawing reads the leaf-labelled words of the crossed
ribbons.** -/
theorem Macro.leafWord_crossAt (m : Macro) (h : NamesOK m) (ξ : List (ℕ × Bool))
    (inM : ∀ e ∈ ξ.map Prod.fst, e ∈ m.2.1.map Prod.fst) :
    (m.withCross ξ).1.leafWord (m.crossAt ξ) = ξ.flatMap (crossLabelled m.leafWord) :=
  leafWord_crossNodes m.leafWord m.address ξ m.1 fun e he => ⟨h.address_lt (inM e he), rfl⟩

/-! ## The leaf-labelled words through the steps -/

/-- Extending the word program keeps the leaf-labelled word of every ribbon (with its names once and its addresses
inside the program). -/
theorem Macro.leafWord_extendWords' (m : Macro) (h : NamesOK m) (more : WordProgram) (e : ℕ)
    (he : e ∈ m.2.1.map Prod.fst) : (m.extendWords more).leafWord e = m.leafWord e :=
  WordProgram.leafWord_append m.1 more (h.address_lt he)

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- A reordered COPY node keeps the leaf-labelled word of every ribbon. -/
theorem permCopy_leafWord (m : Macro) (l l' : List ℕ) (e : ℕ) : (T.permCopy m l l').leafWord e = m.leafWord e :=
  Macro.leafWord_replaceRegion m _ _ [] [] e (by simp) (by simp)

end ReplayTable

/-! ## The classification of the ribbons after a step -/

/-- Every ribbon of `m'` is a ribbon of `m` with the same leaf-labelled word, or satisfies `F` with its leaf-labelled
word in `m'`. -/
def LeafWordsVia (m m' : Macro) (F : ℕ → LabelledWord → Prop) : Prop :=
  ∀ e ∈ m'.2.1.map Prod.fst, (e ∈ m.2.1.map Prod.fst ∧ m'.leafWord e = m.leafWord e) ∨ F e (m'.leafWord e)

/-- Leaf words carried by two steps are carried by the composite, with either condition. -/
theorem LeafWordsVia.trans {m₀ m₁ m₂ : Macro} {F G : ℕ → LabelledWord → Prop} (h₁ : LeafWordsVia m₀ m₁ F)
    (h₂ : LeafWordsVia m₁ m₂ G) : LeafWordsVia m₀ m₂ (fun e w => F e w ∨ G e w) := by
  intro e he
  rcases h₂ e he with ⟨h1,hw⟩ | hG
  · rcases h₁ e h1 with ⟨h0,hw'⟩ | hF
    · exact Or.inl ⟨h0, hw.trans hw'⟩
    · exact Or.inr (Or.inl (by rw [hw]; exact hF))
  · exact Or.inr (Or.inr hG)

/-- Leaf words carried under `F` are carried under any weaker condition. -/
theorem LeafWordsVia.mono {m m' : Macro} {F G : ℕ → LabelledWord → Prop} (h : LeafWordsVia m m' F)
    (hFG : ∀ e w, F e w → G e w) : LeafWordsVia m m' G := fun e he => (h e he).imp_right (hFG e _)

/-- Every drawing carries its own leaf words. -/
theorem leafWordsVia_refl (m : Macro) (F : ℕ → LabelledWord → Prop) : LeafWordsVia m m F :=
  fun _ he => Or.inl ⟨he, rfl⟩

/-- Extending the words carries the leaf words. -/
theorem leafWordsVia_extendWords (m : Macro) (h : NamesOK m) (more : WordProgram) (F : ℕ → LabelledWord → Prop) :
    LeafWordsVia m (m.extendWords more) F := fun e he =>
  Or.inl ⟨he, Macro.leafWord_extendWords' m h more e he⟩

/-- **The leaf-labelled words after a rewritten region**: a kept ribbon keeps its leaf-labelled word, a fresh ribbon
reads the one at its address. -/
theorem leafWordsVia_replaceRegion (m : Macro) (R R' : List MacroVertex) (I : List ℕ) (fresh : List (ℕ × ℕ))
    (nd : (fresh.map Prod.fst).Nodup) (hf : ∀ x ∈ fresh.map Prod.fst, x ∈ m.2.1.map Prod.fst → x ∈ I) :
    LeafWordsVia m (m.replaceRegion R R' I fresh) (fun e w => ∃ a, (e,a) ∈ fresh ∧ w = m.1.leafWord a) := by
  intro e he
  rcases (mem_names_replaceRegion m R R' I fresh e).mp he with ⟨hm,hI⟩ | hF
  · by_cases hF : e ∈ fresh.map Prod.fst
    · exact absurd (hf e hF hm) hI
    · exact Or.inl ⟨hm, Macro.leafWord_replaceRegion m R R' I fresh e hI hF⟩
  · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hF
    exact Or.inr ⟨p.2, hp, Macro.leafWord_replaceRegion_fresh m R R' I fresh nd p.1 p.2 hp (hf _ hF)⟩

/-- Merging a region carries the leaf words. -/
theorem leafWordsVia_mergeRegion (m : Macro) (R : List MacroVertex) (I : List ℕ) (pairs : List (ℕ × ℕ))
    (F : ℕ → LabelledWord → Prop) : LeafWordsVia m (m.mergeRegion R I pairs) F := fun e he => by
  obtain ⟨hm,hI,hS⟩ := (Macro.mem_names_mergeRegion m R I pairs e).mp he
  exact Or.inl ⟨hm, Macro.leafWord_mergeRegion m R I pairs e hI hS⟩

/-- **The leaf-labelled words after a renaming**: a ribbon moved by the permutation carries the leaf-labelled word of
its original. -/
theorem leafWordsVia_rename (m : Macro) (σ : Equiv.Perm ℕ) :
    LeafWordsVia m (m.rename σ)
      (fun e w => σ.symm e ≠ e ∧ σ.symm e ∈ m.2.1.map Prod.fst ∧ w = m.leafWord (σ.symm e)) := by
  intro e he
  simp only [Macro.rename, List.map_map, List.mem_map, Function.comp_def] at he
  obtain ⟨r,hr,rfl⟩ := he
  have w : (m.rename σ).leafWord (σ r.1) = m.leafWord r.1 := Macro.leafWord_rename σ.injective m r.1
  have back : σ.symm (σ r.1) = r.1 := σ.symm_apply_apply r.1
  by_cases hfix : σ r.1 = r.1
  · left
    refine ⟨by rw [hfix]; exact List.mem_map_of_mem hr, ?_⟩
    rw [w, hfix]
  · right
    refine ⟨by rw [back]; exact fun h => hfix h.symm, by rw [back]; exact List.mem_map_of_mem hr, ?_⟩
    rw [w, back]

/-! ## Labelled words reproducing the leaf-labelled ribbons -/

/-- **The labelled words `L` reproduce every leaf-labelled ribbon of old letters of the drawing `m`.** -/
def LeafReplaysOn (oldLetters : List ℕ) (m : Macro) (L : ℕ → LabelledWord) : Prop :=
  ∀ e ∈ m.2.1.map Prod.fst, (∀ a ∈ macroWord m e, a.1 ∈ oldLetters) → L e = m.leafWord e

/-- Labelled words reproducing the leaf-labelled ribbons reproduce the ribbons. -/
theorem LeafReplaysOn.replays_on {oldLetters : List ℕ} {m : Macro} {L : ℕ → LabelledWord}
    (h : LeafReplaysOn oldLetters m L) : ReplaysOn oldLetters m L :=
  fun e he ho => by rw [h e he ho]; exact Macro.map_fst_leafWord m e

/-- **A step keeps the leaf-labelled replay** when the labels of the kept ribbons stay and every new ribbon of old
letters receives its leaf-labelled word. -/
theorem LeafReplaysOn.step {oldLetters : List ℕ} {m m' : Macro} {L L' : ℕ → LabelledWord}
    {F : ℕ → LabelledWord → Prop} (h : LeafReplaysOn oldLetters m L) (words : LeafWordsVia m m' F)
    (keep : ∀ e ∈ m.2.1.map Prod.fst, L' e = L e)
    (new : ∀ e ∈ m'.2.1.map Prod.fst, F e (m'.leafWord e) → (∀ a ∈ macroWord m' e, a.1 ∈ oldLetters) →
      L' e = m'.leafWord e) :
    LeafReplaysOn oldLetters m' L' := by
  intro e he hold
  rcases words e he with ⟨hm,hw⟩ | hF
  · have hword : macroWord m' e = macroWord m e := by
      rw [← Macro.map_fst_leafWord, hw, Macro.map_fst_leafWord]
    rw [keep e hm, hw]
    exact h e hm (by rw [← hword]; exact hold)
  · exact new e he hF hold

/-- Extending the words keeps the leaf replay on old letters. -/
theorem LeafReplaysOn.extendWords {oldLetters : List ℕ} {m : Macro} {L : ℕ → LabelledWord}
    (rep : LeafReplaysOn oldLetters m L) (h : NamesOK m) (more : WordProgram) :
    LeafReplaysOn oldLetters (m.extendWords more) L := by
  intro e he old
  rw [macroWord_extendWords' m h more e he] at old
  rw [Macro.leafWord_extendWords' m h more e he]
  exact rep e he old

/-- **A merge keeps the leaf-labelled replay**: it keeps every remaining name with its leaf-labelled word. -/
theorem LeafReplaysOn.mergeRegion {oldLetters : List ℕ} {m : Macro} {L : ℕ → LabelledWord}
    (rep : LeafReplaysOn oldLetters m L) (R : List MacroVertex) (I : List ℕ) (pairs : List (ℕ × ℕ)) :
    LeafReplaysOn oldLetters (m.mergeRegion R I pairs) L := by
  intro e he old
  obtain ⟨hm,hI,hS⟩ := (Macro.mem_names_mergeRegion m R I pairs e).mp he
  rw [Macro.macroWord_mergeRegion m R I pairs e hI hS] at old
  rw [Macro.leafWord_mergeRegion m R I pairs e hI hS]
  exact rep e hm old

/-- A renaming fixing the ribbons of old letters keeps the leaf-labelled replay. -/
theorem LeafReplaysOn.rename {oldLetters : List ℕ} {m : Macro} {L : ℕ → LabelledWord}
    (rep : LeafReplaysOn oldLetters m L) (ρ : ℕ → ℕ) (inj : Function.Injective ρ)
    (fix : ∀ e ∈ m.2.1.map Prod.fst, (∀ x ∈ macroWord m e, x.1 ∈ oldLetters) → ρ e = e) :
    LeafReplaysOn oldLetters (m.rename ρ) L := by
  intro e he hold
  have hn : (m.rename ρ).2.1.map Prod.fst = (m.2.1.map Prod.fst).map ρ := by
    simp [Macro.rename, Function.comp_def]
  rw [hn] at he
  obtain ⟨e₁, he₁, rfl⟩ := List.mem_map.mp he
  rw [macroWord_rename inj m e₁] at hold
  rw [Macro.leafWord_rename inj m e₁, fix e₁ he₁ hold]
  exact rep e₁ he₁ hold

/-- Replacing a region without fresh ribbons keeps the leaf replay on old letters. -/
theorem LeafReplaysOn.replaceRegion_nil {oldLetters : List ℕ} {m : Macro} {L : ℕ → LabelledWord}
    (rep : LeafReplaysOn oldLetters m L) (R R' : List MacroVertex) (I : List ℕ) :
    LeafReplaysOn oldLetters (m.replaceRegion R R' I []) L := by
  intro e he old
  rcases (mem_names_replaceRegion m R R' I [] e).mp he with ⟨hm,hI⟩ | h
  · rw [macroWord_replaceRegion m R R' I [] e hI (by simp)] at old
    rw [Macro.leafWord_replaceRegion m R R' I [] e hI (by simp)]
    exact rep e hm old
  · exact absurd h (by simp)

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **A reordered COPY node keeps the leaf-labelled replay.** -/
theorem leafReplaysOn_permCopy (m : Macro) (l l' : List ℕ) {L : ℕ → LabelledWord}
    (rep : LeafReplaysOn T.oldLetters m L) : LeafReplaysOn T.oldLetters (T.permCopy m l l') L := by
  intro e he old
  rw [T.permCopy_word] at old
  rw [T.permCopy_leafWord]
  exact rep e (T.permCopy_names' m l l' e he) old

end ReplayTable

end SymPlGH.Record.Direct
