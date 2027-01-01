module

public import SymPlGH.Paper.Section14RecordPlusRunsEntranceOccTrace
public import SymPlGH.Paper.Section14RecordEntranceRunInvNodes

/-!
# The labels of the occurrences of the diagram of the entrance

With the leaf letters as labels, an occurrence of the letter `p` of a node `q` of the program of the entrance with
forms is a letter of the diagram carrying the leaf letter of `p` traced down from `q` (`entrance_occLabels`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Record SymPlGH SymPlGH.Source SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

section Trace

variable {ws : WordProgram} (hP : ProgramOfLeaves ws)
include hP

/-- **Every letter of a node of a program of leaves and duals traces to a leaf.** -/
theorem traceLeaf_ne_none : ∀ n k, k < Cat.flatLen ws n → Cat.traceLeaf ws (n + 1) n k ≠ none := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro k hk
    have hn : n < ws.length := lt_of_word_ne (by
      intro h; simp [PlusCatalogue.flatLen, h, PlusCatalogue.flatW] at hk)
    rcases hP n hn with ⟨c, o, hc⟩ | ⟨a, ha, hd⟩
    · have hg : ws.getD n .empty = .letter c o := by rw [List.getD_eq_getElem _ _ hn, hc]
      rw [PlusCatalogue.traceLeaf, hg]; simp
    · have hg : ws.getD n .empty = .dual a := by rw [List.getD_eq_getElem _ _ hn, hd]
      have hw : ws.word n = WordNode.dualWord (ws.word a) := efWord_dual ws n hn a ha hd
      have hla : Cat.flatLen ws n = Cat.flatLen ws a := by
        simp only [PlusCatalogue.flatLen]; rw [hw, length_flatW_dualWord]
      rw [PlusCatalogue.traceLeaf, hg]
      simp only [if_pos ha]
      rw [traceLeaf_fuel Cat ws a n (by omega)]
      exact ih a ha _ (by omega)

/-- **Every letter of a list of nodes of a program of leaves and duals traces to a leaf.** -/
theorem traceList_ne_none : ∀ (l : List ℕ) (k : ℕ), k < (Cat.flatW (legWord ws l)).length → Cat.traceList ws l k ≠ none
  | [], k, hk => by simp [legWord, PlusCatalogue.flatW] at hk
  | n :: l, k, hk => by
    have e : (Cat.flatW (legWord ws (n :: l))).length = Cat.flatLen ws n + (Cat.flatW (legWord ws l)).length := by
      simp [legWord, PlusCatalogue.flatW, PlusCatalogue.flatLen]
    rw [e] at hk
    simp only [PlusCatalogue.traceList]
    split_ifs with h
    · exact traceLeaf_ne_none hP n k h
    · exact traceList_ne_none l _ (by omega)

end Trace

section Instance

variable {n : ℕ} {Pr : Presentation n n} {R : ResiduePalette Pr} {D : FramedProductData Pr R}
variable (C : EntranceCodes) (x : Input D) (wt : PublicExteriorSite (seedGraph x) → ℕ)
variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (B : EntranceBoxData) (banks : List ℕ)

attribute [local irreducible] rotP pairP halfDegree siteBlacks starts faceStarts

variable (hC : EntranceClassWires C) (hcov : Record.Covered Cat K (entranceWithForms C x wt ops B banks))
  (hF : Cat.FlatCat)
include hC hcov hF

/-- **The content of a face of the entrance with its leaf letters.** -/
theorem face_lab_trace {f : ℕ} (hf : f < (entranceWithForms C x wt ops B banks).faces.length) :
    ∃ d₀ ∈ faceStarts x, ((entranceWithForms C x wt ops B banks).faces.getD f ([], [], 0)).2.1 =
        (faceWalk x d₀).map (dartItems x) ∧
      LabOf Cat (tracePL Cat (entranceWithForms C x wt ops B banks).program)
        (legMk Cat (entranceWithForms C x wt ops B banks)) none (entranceWithForms C x wt ops B banks).program
        (Record.nodeTagged Cat K (entranceWithForms C x wt ops B banks)
          (Record.faceContent (entranceWithForms C x wt ops B banks) f)) (faceContentItems x d₀) := by
  have hP := entranceWithForms_programOfLeaves C x wt K ops B banks
  have hb : Backward (entranceWithForms C x wt ops B banks).program := backward_of_leaves _ hP
  have hinj := flatAddr_inj hF hb
  have hws : (entranceWithForms C x wt ops B banks).program = (entranceBase C x wt K banks).program :=
    ewf_program C x wt ops B banks (K := K)
  refine face_lab C x wt ops B banks hC (by rw [← hws]; exact dualSymm_trace _) (fun q qd h => ?_) hcov
    (mkBox_trace hinj) hf
  rw [← hws] at h ⊢
  obtain ⟨hq, hqd⟩ := dual_lt_of_leaves hP h
  exact capLabels_dual hinj hq hqd h

variable (hR : Cat.FlatReach)
include hR

/-- **The labels of the occurrences of the diagram of the entrance.** -/
theorem entrance_occLabels :
    OccLabels Cat K (entranceWithForms C x wt ops B banks) (ewfLab C x wt ops B banks Cat K)
      (fun q p => Cat.traceLeaf (entranceWithForms C x wt ops B banks).program (q + 1) q p) some := by
  set rF := entranceWithForms C x wt ops B banks
  have hP := entranceWithForms_programOfLeaves C x wt K ops B banks
  have hb : Backward rF.program := backward_of_leaves _ hP
  have hinj := flatAddr_inj hF hb
  have hlenB : (entranceAt C x wt).program.length ≤ rF.program.length := by
    rw [ewf_program C x wt ops B banks (K := K)]; simp [entranceBase]
  -- the node of an item of a tree is its key
  have hkey : ∀ κ p', ((κ, p') ∈ Record.crossingItems rF ∨ ∃ d, (κ, p', d) ∈ Record.readoutItems rF) →
      p' = κ ∧ p' < rF.program.length := by
    intro κ p' h
    rcases h with h | ⟨d, h⟩
    · obtain ⟨v, j, h1, h2, rfl, rfl⟩ := entranceWithForms_crossing C x wt ops B banks h
      exact ⟨rfl, lt_of_lt_of_le (siteNode_lt (C := C) (wt := wt) v (by unfold nodesPerSite; omega)) hlenB⟩
    · obtain ⟨v, rfl, rfl, -⟩ := entranceWithForms_readout C x wt ops B banks h
      have := siteNode_lt (C := C) (wt := wt) v (j := 0) (by unfold nodesPerSite; have := halfDegree_pos x v; omega)
      exact ⟨rfl, lt_of_lt_of_le (by simpa using this) hlenB⟩
  have hlenq : ∀ q, q < rF.program.length → Record.itemLen Cat rF q = Cat.flatLen rF.program q := fun q _ => rfl
  -- the occurrences at a side
  have side : ∀ q < rF.program.length, ∀ p κ c k, Record.WOcc Cat K rF q p (.side κ c k) →
      Record.WLetter Cat K rF (.side κ c k) ∧ ewfLab C x wt ops B banks Cat K (.side κ c k) =
        Cat.traceLeaf rF.program (q + 1) q p := by
    intro q hq p κ c k ⟨hp, hcr, p', hp', kd, hkd, hk⟩
    obtain ⟨rfl, hp'l⟩ := hkey κ p' hp'
    have hlq := length_word_flatAddr (Cat := Cat) hq
    have hbd := portOccs_bound _ _ _ kd hkd
    rw [hlq, length_portWordAt_flatAddr hp'l] at hbd
    have hk' : k = occPos (Cat.flatLen rF.program q) kd p := by rw [hk]; rfl
    have hklt : k < Record.itemLen Cat rF p' := by rw [hk']; exact occPos_lt_entrance hbd hp
    refine ⟨?_, ?_⟩
    · rcases hcr with ⟨p'', hp'', hc⟩ | ⟨p'', d, hp'', hc⟩
      · obtain ⟨rfl, -⟩ := hkey p' p'' (Or.inl hp'')
        exact Or.inl ⟨_, hp'', hc, hklt⟩
      · obtain ⟨rfl, -⟩ := hkey p' p'' (Or.inr ⟨d, hp''⟩)
        exact Or.inr ⟨_, d, hp'', hc, hklt⟩
    · show tracePL Cat rF.program (Cat.flatAddr rF.program p', Record.sideDual rF p' c) k = _
      rw [hk']
      exact trace_occ hb hP hF hR hq hp hp'l _ hkd
  refine ⟨fun q hq _ p y hy => ?_, fun q hq _ p y hy => ?_, fun q hq hl _ p => ?_, Option.some_injective _⟩
  · cases y with
    | content f z =>
      obtain ⟨hf, hz⟩ := hy
      obtain ⟨d₀, -, -, hl⟩ := face_lab_trace C x wt ops B banks hC hcov hF hf
      exact ⟨hf, (leafLab_occ (mk := legMk Cat rF) (none₀ := none) hb hP hF hR hl.1 hq hz).2⟩
    | side κ c k => exact (side q hq p κ c k hy).1
  · cases y with
    | content f z =>
      obtain ⟨hf, hz⟩ := hy
      obtain ⟨d₀, -, -, hl⟩ := face_lab_trace C x wt ops B banks hC hcov hF hf
      exact (leafLab_occ (mk := legMk Cat rF) (none₀ := none) hb hP hF hR hl.1 hq hz).1
    | side κ c k => exact (side q hq p κ c k hy).2
  · obtain ⟨c, o, hco⟩ := hl
    rw [PlusCatalogue.traceLeaf, hco]

end Instance

end SymPlGH.Paper.Section14Record
