module

public import SymPlGH.Paper.Section14PlusDiscNodeStepJuxtBody
public import SymPlGH.Paper.Section14PlusDiscNodeStepJuxtAt
public import SymPlGH.Paper.Section14PlusDiscBodyAppendIns
public import SymPlGH.Paper.Section14PlusDiscC1Body

/-!
# The step of a juxtaposition and of a tensor product of maps at their constructions (C1), at the disc of the root
(Section 14.10, Lemma 14.47)

The entries of the construction (C1) of a node do not run past its discs and legs (`Record.letterEs'_body_noPre`,
where the entries of the construction of a node whose parts are a disc alone are its disc entries in the first place of
the construction, `Record.letterEs'_body_c1`). So a history of the construction of a juxtaposition or of a tensor
product of maps is a history of the constructions of its two nodes (`BodyInsE.append`), each at its place as a segment
(`Record.dLinkBody_tensor`), and the step at the construction needs only the invariants of the two nodes and the
regrouping of the arms of a tensor on the side of the disc (`Record.nodeInvBody_juxt_at`,
`Record.nodeInvBody_mtensor_at`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (cands : Bool → List Letter) (ext : ExtLetterEs)

theorem noPre_append_left {ba bb : Body Letter (Piece P)} {Q : List Step} (h : ba.NoPre Q) :
    (ba.append bb).NoPre Q :=
  h.mono (by rw [Body.items_append, List.length_append]; omega)

theorem noPre_append_right {ba bb : Body Letter (Piece P)} {Q : List Step} (h : bb.NoPre Q) :
    (ba.append bb).NoPre (tensRs ba.items.length ++ Q) := by
  intro h'
  rw [Body.items_append, List.length_append, tensRs_add', List.prefix_append_right_inj] at h'
  exact h h'

/-- **The entries of the construction (C1) of a node do not run past its discs and legs**, where the construction
entries of a node whose parts are a disc alone are its disc entries in the first place (`hc1`). -/
theorem Record.letterEs'_body_noPre
    (hc1 : ∀ i o (Δ : Disc Letter (Piece P)), Record.partsAt' Cat leg cands K r i = discParts Δ →
      (Record.letterEs' Cat K r leg cands ext i o).2.1 = prefL [Step.tens_l] (Record.letterEs' Cat K r leg cands ext i o).1) :
    ∀ (i o : ℕ) (b : Body Letter (Piece P)), (Record.partsAt' Cat leg cands K r i).body = some b →
      ∀ e ∈ (Record.letterEs' Cat K r leg cands ext i o).2.1, b.NoPre (e.1 ++ e.2.2.1) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro o b hb e he
  have hne := Record.partsAt'_body_ne_nil Cat K r leg cands i b hb
  -- entries under the first place
  have hhead : ∀ R, e.1 ++ e.2.2.1 = Step.tens_l :: R → b.NoPre (e.1 ++ e.2.2.1) := fun R h => by
    rw [h]; exact noPre_of_head hne (by decide) R
  have hdiscs : ∀ Δ, Record.partsAt' Cat leg cands K r i = discParts Δ → b.NoPre (e.1 ++ e.2.2.1) := by
    intro Δ hP
    rw [hc1 i o Δ hP] at he
    obtain ⟨e', -, rfl⟩ := List.mem_map.mp he
    exact hhead (e'.1 ++ e'.2.2.1) (by simp)
  by_cases hi : i < r.exprs.length
  swap
  · rw [partsAt'_of_ge Cat leg cands K r (Nat.le_of_not_lt hi)] at hb; cases hb
  have hpe := partsAt'_eq_env Cat leg cands K r i hi
  rw [Record.letterEs', dite_eq_left_of_eq_true (eq_true hi)] at he
  cases heq : r.exprs[i] with
  | fixed t s g =>
      simp only [heq, partL, List.mem_singleton] at he; subst he; exact hhead _ rfl
  | fixedMap t s g =>
      simp only [heq, partL, List.mem_singleton] at he; subst he; exact hhead _ rfl
  | cup p => simp only [heq, partL, List.mem_singleton] at he; subst he; exact hhead _ rfl
  | ident p => simp only [heq, partL, List.mem_singleton] at he; subst he; exact hhead _ rfl
  | juxt a c =>
      rw [heq, nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)] at hpe
      rw [hpe] at hb
      simp only [nodeParts, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hb
      obtain ⟨ba, hba, bb, hbb, rfl⟩ := hb
      unfold Record.envParts' at hba hbb
      split_ifs at hba hbb with ha hc
      simp only [heq, ha, hc, dite_true, Record.envParts', ite_true, hba, Option.map_some, Option.getD_some,
        List.mem_append, prefL, List.mem_map] at he
      rcases he with he | ⟨e', he', rfl⟩
      · exact noPre_append_left (ih a ha _ _ hba e he)
      · simpa [List.append_assoc] using noPre_append_right (ih c hc _ _ hbb e' he')
  | mtensor a c =>
      rw [heq, nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)] at hpe
      rw [hpe] at hb
      simp only [nodeParts, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hb
      obtain ⟨ba, hba, bb, hbb, rfl⟩ := hb
      unfold Record.envParts' at hba hbb
      split_ifs at hba hbb with ha hc
      simp only [heq, ha, hc, dite_true, Record.envParts', ite_true, hba, Option.map_some, Option.getD_some,
        List.mem_append, prefL, List.mem_map] at he
      rcases he with he | ⟨e', he', rfl⟩
      · exact noPre_append_left (ih a ha _ _ hba e he)
      · simpa [List.append_assoc] using noPre_append_right (ih c hc _ _ hbb e' he')
  | placeCup p a n =>
      simp only [heq, prefL, List.mem_map] at he
      obtain ⟨e', -, rfl⟩ := he
      exact hhead (e'.1 ++ e'.2.2.1) (by simp)
  | bend a k =>
      simp only [heq] at he
      split at he
      all_goals
        simp only [prefL, List.mem_map, List.mem_cons] at he
        obtain ⟨e', -, rfl⟩ := he
        exact hhead (e'.1 ++ e'.2.2.1) (by simp)
  | apply m a =>
      simp only [heq, prefL, List.mem_map] at he
      obtain ⟨e', -, rfl⟩ := he
      exact hhead (e'.1 ++ e'.2.2.1) (by simp)
  | mcomp a c =>
      simp only [heq, prefL, List.mem_map] at he
      obtain ⟨e', -, rfl⟩ := he
      exact hhead (e'.1 ++ e'.2.2.1) (by simp)
  | scalar s a =>
      rw [heq, nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)] at hpe
      rw [hpe] at hb
      simp only [nodeParts] at hb
      unfold Record.envParts' at hb
      split_ifs at hb with ha
      simp only [heq, ha, dite_true] at he
      exact ih a ha _ _ hb e he
  | rotate a k =>
      rw [heq, nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)] at hpe
      have hpe' := hpe
      simp only [nodeParts] at hpe'
      split at hpe'
      · exact hdiscs _ hpe'
      · rw [hpe'] at hb; cases hb
  | close a n p =>
      rw [heq, nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)] at hpe
      have hpe' := hpe
      simp only [nodeParts] at hpe'
      split at hpe'
      · exact hdiscs _ hpe'
      · rw [hpe'] at hb; cases hb
  | detached t w =>
      rw [heq, nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)] at hpe
      have hpe' := hpe
      simp only [nodeParts] at hpe'
      repeat' split at hpe'
      all_goals first | exact hdiscs _ hpe' | (rw [hpe'] at hb; cases hb)
  | rotMap tR tL j k =>
      rw [heq, nodePartsWith_rotMap] at hpe
      have hpe' := hpe
      split at hpe'
      · exact hdiscs _ hpe'
      · rw [hpe'] at hb; cases hb
  | transport p w inv =>
      rw [heq, nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)] at hpe
      rw [hpe] at hb; simp [nodeParts] at hb

/-- **The constructions of the two nodes of a tensor product, as segments**: a history of the construction
`ba.append bb` of the node, at its place, is a history of the construction of each node at its own place, the first
followed by the second and the rest, the second after the discs and legs of the first. -/
theorem Record.dLinkBody_append_exact {i o a b oa ob : ℕ} {Δr : Disc Letter (Piece P)}
    {ba bb : Body Letter (Piece P)} (hbi : (Record.partsAt' Cat leg cands K r i).body = some (ba.append bb))
    (hba : (Record.partsAt' Cat leg cands K r a).body = some ba)
    (hbb : (Record.partsAt' Cat leg cands K r b).body = some bb)
    (hL : (Record.letterEs' Cat K r leg cands ext i o).2.1 =
      (Record.letterEs' Cat K r leg cands ext a oa).2.1 ++
        prefL (tensRs ba.items.length) (Record.letterEs' Cat K r leg cands ext b ob).2.1)
    (hNo : ∀ e ∈ (Record.letterEs' Cat K r leg cands ext a oa).2.1, ba.NoPre (e.1 ++ e.2.2.1))
    {Pth : List Step} {Bimg Bpost : Body Letter (Piece P)} {σ : ℕ → ℕ} {E' : List LetterEntry}
    (hlink : Record.DLinkBody Cat K r leg cands ext Δr i o Pth Bimg Bpost σ E') :
    ∃ (Ba Bb : Body Letter (Piece P)) (σa σb : ℕ → ℕ) (Ea Eb : List LetterEntry),
      Bimg = Ba.append Bb ∧ Ba ≠ .nil ∧
      (∀ j, σ j = tensorσ (ba.front (plusKinds Cat r.program)).length (Ba.front (plusKinds Cat r.program)).length
        σa σb j) ∧
      Record.DLinkBody Cat K r leg cands ext Δr a oa Pth Ba (Bb.append Bpost) σa Ea ∧
      Record.DLinkBody Cat K r leg cands ext Δr b ob (Pth ++ tensRs Ba.items.length) Bb Bpost σb Eb := by
  obtain ⟨b0, hb0, ⟨Pd, q, lam, Bpre, hfam, hPth⟩, hh, hroot⟩ := hlink
  rw [hbi, Option.some.injEq] at hb0
  subst hb0
  rw [hL] at hh
  have hne := Record.partsAt'_body_ne_nil Cat K r leg cands a ba hba
  obtain ⟨Ba, Bb, σa, σb, Ea, Eb, rfl, hneA, hA, hB, hτ, hEa, hEb⟩ := BodyInsE.append hne
    (E := (Record.letterEs' Cat K r leg cands ext a oa).2.1 ++
      prefL (tensRs ba.items.length) (Record.letterEs' Cat K r leg cands ext b ob).2.1)
    (fun e he => ⟨hNo e he, underE_of_mem (List.mem_append_left _ he)⟩)
    (fun e he => underE_pref (List.mem_append_right _ (List.mem_map.mpr ⟨e, he, rfl⟩))) hh
  refine ⟨Ba, Bb, σa, σb, Ea, Eb, rfl, hneA, hτ, ⟨ba, hba, ⟨Pd, q, lam, Bpre, ?_, hPth⟩, hA, fun e he => ?_⟩,
    ⟨bb, hbb, ⟨Pd, q, lam, Bpre.append Ba, ?_, ?_⟩, hB, fun e he => ?_⟩⟩
  · rw [Body.append_assoc'] at hfam; exact hfam
  · obtain ⟨e0, he0, h1, h2, h3⟩ := (hEa e he).2
    obtain ⟨e00, he00, k1, k2, k3⟩ := hroot e0 he0
    exact ⟨e00, he00, by rw [k1, h1, List.nil_append], k2.trans h2, k3.trans h3⟩
  · rw [Body.append_assoc'] at hfam; rw [Body.append_assoc']; exact hfam
  · rw [hPth, Body.items_append, List.length_append, tensRs_add']; simp [List.append_assoc]
  · obtain ⟨e0, he0, h1, h2, h3⟩ := hEb e he
    obtain ⟨e00, he00, k1, k2, k3⟩ := hroot e0 he0
    exact ⟨e00, he00, by rw [k1, h1, List.append_assoc], k2.trans h2, k3.trans h3⟩

/-- **The constructions of the two nodes of a juxtaposition, as segments** (`Record.dLinkBody_append_exact`). -/
theorem Record.dLink_child_juxtBody_exact
    (hc1 : ∀ i o (Δ : Disc Letter (Piece P)), Record.partsAt' Cat leg cands K r i = discParts Δ →
      (Record.letterEs' Cat K r leg cands ext i o).2.1 = prefL [Step.tens_l] (Record.letterEs' Cat K r leg cands ext i o).1)
    {i o a b : ℕ} (he : r.exprs[i]? = some (.juxt a b)) {Δr : Disc Letter (Piece P)}
    {Pth : List Step} {Bimg Bpost : Body Letter (Piece P)} {σ : ℕ → ℕ} {E' : List LetterEntry}
    (hlink : Record.DLinkBody Cat K r leg cands ext Δr i o Pth Bimg Bpost σ E') :
    ∃ (ba : Body Letter (Piece P)) (Ba Bb : Body Letter (Piece P)) (σa σb : ℕ → ℕ) (Ea Eb : List LetterEntry),
      (Record.partsAt' Cat leg cands K r a).body = some ba ∧
      Bimg = Ba.append Bb ∧ Ba ≠ .nil ∧
      (∀ j, σ j = tensorσ (ba.front (plusKinds Cat r.program)).length (Ba.front (plusKinds Cat r.program)).length
        σa σb j) ∧
      Record.DLinkBody Cat K r leg cands ext Δr a (Record.childOff Cat K r i [Step.tens_l] o) Pth Ba
        (Bb.append Bpost) σa Ea ∧
      Record.DLinkBody Cat K r leg cands ext Δr b (Record.childOff Cat K r i [Step.tens_r] o)
        (Pth ++ tensRs Ba.items.length) Bb Bpost σb Eb := by
  obtain ⟨hi, he'⟩ := List.getElem?_eq_some_iff.mp he
  have hbi := hlink
  obtain ⟨b0, hb0, -⟩ := hbi
  have hP := Record.partsAt'_of_ne Cat K r leg cands he (fun _ _ _ _ h => by cases h)
  rw [hP] at hb0
  simp only [nodeParts, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hb0
  obtain ⟨ba, hba, bb, hbb, rfl⟩ := hb0
  unfold Record.envParts' at hba hbb
  split_ifs at hba hbb with ha hb
  have hL : (Record.letterEs' Cat K r leg cands ext i o).2.1 =
      (Record.letterEs' Cat K r leg cands ext a (Record.childOff Cat K r i [Step.tens_l] o)).2.1 ++
        prefL (tensRs ba.items.length)
          (Record.letterEs' Cat K r leg cands ext b (Record.childOff Cat K r i [Step.tens_r] o)).2.1 := by
    rw [Record.letterEs', dite_eq_left_of_eq_true (eq_true hi)]
    simp [he', ha, hb, Record.envParts', hba]
  obtain ⟨Ba, Bb, σa, σb, Ea, Eb, h1, h2, h3, h4, h5⟩ := Record.dLinkBody_append_exact Cat K r leg cands ext
    (by rw [hP]; simp [nodeParts, Record.envParts', ha, hb, hba, hbb]) hba hbb hL
    (Record.letterEs'_body_noPre Cat K r leg cands ext hc1 a _ ba hba) hlink
  exact ⟨ba, Ba, Bb, σa, σb, Ea, Eb, hba, h1, h2, h3, h4, h5⟩

/-- **The constructions of the two nodes of a tensor product of maps, as segments** (`Record.dLinkBody_append_exact`). -/
theorem Record.dLink_child_mtensorBody_exact
    (hc1 : ∀ i o (Δ : Disc Letter (Piece P)), Record.partsAt' Cat leg cands K r i = discParts Δ →
      (Record.letterEs' Cat K r leg cands ext i o).2.1 = prefL [Step.tens_l] (Record.letterEs' Cat K r leg cands ext i o).1)
    {i o a b : ℕ} (he : r.exprs[i]? = some (.mtensor a b)) {Δr : Disc Letter (Piece P)}
    {Pth : List Step} {Bimg Bpost : Body Letter (Piece P)} {σ : ℕ → ℕ} {E' : List LetterEntry}
    (hlink : Record.DLinkBody Cat K r leg cands ext Δr i o Pth Bimg Bpost σ E') :
    ∃ (ba : Body Letter (Piece P)) (Ba Bb : Body Letter (Piece P)) (σa σb : ℕ → ℕ) (Ea Eb : List LetterEntry),
      (Record.partsAt' Cat leg cands K r a).body = some ba ∧
      Bimg = Ba.append Bb ∧ Ba ≠ .nil ∧
      (∀ j, σ j = tensorσ (ba.front (plusKinds Cat r.program)).length (Ba.front (plusKinds Cat r.program)).length
        σa σb j) ∧
      Record.DLinkBody Cat K r leg cands ext Δr a (Record.childOff Cat K r i [Step.tens_l] o) Pth Ba
        (Bb.append Bpost) σa Ea ∧
      Record.DLinkBody Cat K r leg cands ext Δr b (Record.childOff Cat K r i [Step.tens_r] o)
        (Pth ++ tensRs Ba.items.length) Bb Bpost σb Eb := by
  obtain ⟨hi, he'⟩ := List.getElem?_eq_some_iff.mp he
  have hbi := hlink
  obtain ⟨b0, hb0, -⟩ := hbi
  have hP := Record.partsAt'_of_ne Cat K r leg cands he (fun _ _ _ _ h => by cases h)
  rw [hP] at hb0
  simp only [nodeParts, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hb0
  obtain ⟨ba, hba, bb, hbb, rfl⟩ := hb0
  unfold Record.envParts' at hba hbb
  split_ifs at hba hbb with ha hb
  have hL : (Record.letterEs' Cat K r leg cands ext i o).2.1 =
      (Record.letterEs' Cat K r leg cands ext a (Record.childOff Cat K r i [Step.tens_l] o)).2.1 ++
        prefL (tensRs ba.items.length)
          (Record.letterEs' Cat K r leg cands ext b (Record.childOff Cat K r i [Step.tens_r] o)).2.1 := by
    rw [Record.letterEs', dite_eq_left_of_eq_true (eq_true hi)]
    simp [he', ha, hb, Record.envParts', hba]
  obtain ⟨Ba, Bb, σa, σb, Ea, Eb, h1, h2, h3, h4, h5⟩ := Record.dLinkBody_append_exact Cat K r leg cands ext
    (by rw [hP]; simp [nodeParts, Record.envParts', ha, hb, hba, hbb]) hba hbb hL
    (Record.letterEs'_body_noPre Cat K r leg cands ext hc1 a _ ba hba) hlink
  exact ⟨ba, Ba, Bb, σa, σb, Ea, Eb, hba, h1, h2, h3, h4, h5⟩

end SymPlGH.Paper.Section14Composite

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}
  {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {cands : Bool → List Letter}
  {ext : ExtLetterEs} {extMap : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ)}
  {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H} {d : ℕ}
  {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {U : ℕ × ℕ → Prop}
  {yT yD : List (Fin d)} {Δr : Disc Letter (Section14Composite.Piece P)}
  {dimE : ℕ → ℕ} {wk : ℕ → Word} {m : ℕ}

set_option quotPrecheck false
set_option hygiene false

local notation "X" => P.X
local notation "𝐖" => Cat.plusProgram r.program
local notation "𝐊" => plusKinds Cat r.program
local notation "𝐜𝐃" => flatten Cat r.program (Δr.term (𝐊))
local notation "𝐈" => inPC T P.X (𝐖)
local notation "𝐎" => outPC T P.X (𝐖)
local notation "𝐌" => Record.letterMapD' Cat K r leg cands ext extMap 𝐜𝐃
local notation "𝐒" => NodeSimS T code act 𝐈 𝐎 P.X (𝐖) passes 𝐌 U (Record.plusD Cat K r) 𝐜𝐃 yT yD

/-- **The step of a juxtaposition at its construction (C1), at the disc of the root**: from the invariants of the
constructions of its two nodes and the regrouping of the arms of a tensor on the side of the disc. -/
theorem Record.nodeInvBody_juxt_at {i o a b : ℕ} (he : r.exprs[i]? = some (.juxt a b)) (hw : WrapNodeAt Cat K r i o)
    (hact : ∀ t, act t 1 = 1)
    (hassoc : ∀ (σ : ℕ → ℕ) (tT A B C : CExpr P.R.signature) (oT oD vbT vbD : ℕ) (lT lD : H),
      𝐒 σ tT (.tensor (.tensor A B) C) oT oD vbT vbD lT lD ↔ 𝐒 σ tT (.tensor A (.tensor B C)) oT oD vbT vbD lT lD)
    (hvR : Δr.Valid 𝐊) (hdR : PartsDen Cat r.program (Δr.term 𝐊))
    (HD : ValueHyps Cat dimE K wk m leg r) (hnc : NoColourLegs Cat K r) (hrot : RotLaws Cat dimE K)
    (hS : SeamWiresExist Cat r.program cands)
    (hc1 : ∀ i o (Δ : Disc Letter (Section14Composite.Piece P)), Record.partsAt' Cat leg cands K r i = discParts Δ →
      (Record.letterEs' Cat K r leg cands ext i o).2.1 = prefL [Step.tens_l] (Record.letterEs' Cat K r leg cands ext i o).1)
    (hIa : Record.NodeInvBody Cat K r leg cands ext extMap T code act 𝐈 𝐎 X passes U yT yD Δr a
      (Record.childOff Cat K r i [Step.tens_l] o))
    (hIb : Record.NodeInvBody Cat K r leg cands ext extMap T code act 𝐈 𝐎 X passes U yT yD Δr b
      (Record.childOff Cat K r i [Step.tens_r] o)) :
    Record.NodeInvBody Cat K r leg cands ext extMap T code act 𝐈 𝐎 X passes U yT yD Δr i o := by
  obtain ⟨hia, ⟨ca, hca, -⟩⟩ := Record.childAt Cat K r hw he WrapChild.juxtL
  have hi := (List.getElem?_eq_some_iff.mp he).1
  refine Record.nodeInvBody_tensor (Record.xAt_juxt hw he) hact hassoc (blank_emptyId Cat r.program T) hvR hdR
    (fun Pth Bimg Bpost σ E' hlink => ?_) hIa hIb
  obtain ⟨ba, Ba, Bb, σa, σb, Ea, Eb, hba, h1, h2, h3, h4, h5⟩ :=
    Record.dLink_child_juxtBody_exact Cat K r leg cands ext hc1 he hlink
  have hl := (Record.nodeLetters_body HD hnc hrot hS (by omega) hca hba).2.2 o
  exact ⟨Ba, Bb, σa, σb, Ea, Eb, h1, h2, fun k _ => by rw [h3 k, hl], h4, h5⟩

/-- **The step of a tensor product of maps at its construction (C1), at the disc of the root.** -/
theorem Record.nodeInvBody_mtensor_at {i o a b : ℕ} (he : r.exprs[i]? = some (.mtensor a b))
    (hw : WrapNodeAt Cat K r i o) (hact : ∀ t, act t 1 = 1)
    (hassoc : ∀ (σ : ℕ → ℕ) (tT A B C : CExpr P.R.signature) (oT oD vbT vbD : ℕ) (lT lD : H),
      𝐒 σ tT (.tensor (.tensor A B) C) oT oD vbT vbD lT lD ↔ 𝐒 σ tT (.tensor A (.tensor B C)) oT oD vbT vbD lT lD)
    (hvR : Δr.Valid 𝐊) (hdR : PartsDen Cat r.program (Δr.term 𝐊))
    (HD : ValueHyps Cat dimE K wk m leg r) (hnc : NoColourLegs Cat K r) (hrot : RotLaws Cat dimE K)
    (hS : SeamWiresExist Cat r.program cands)
    (hc1 : ∀ i o (Δ : Disc Letter (Section14Composite.Piece P)), Record.partsAt' Cat leg cands K r i = discParts Δ →
      (Record.letterEs' Cat K r leg cands ext i o).2.1 = prefL [Step.tens_l] (Record.letterEs' Cat K r leg cands ext i o).1)
    (hIa : Record.NodeInvBody Cat K r leg cands ext extMap T code act 𝐈 𝐎 X passes U yT yD Δr a
      (Record.childOff Cat K r i [Step.tens_l] o))
    (hIb : Record.NodeInvBody Cat K r leg cands ext extMap T code act 𝐈 𝐎 X passes U yT yD Δr b
      (Record.childOff Cat K r i [Step.tens_r] o)) :
    Record.NodeInvBody Cat K r leg cands ext extMap T code act 𝐈 𝐎 X passes U yT yD Δr i o := by
  obtain ⟨hia, ⟨ca, hca, -⟩⟩ := Record.childAt Cat K r hw he WrapChild.mtensorL
  have hi := (List.getElem?_eq_some_iff.mp he).1
  refine Record.nodeInvBody_tensor (Record.xAt_mtensor hw he) hact hassoc (blank_emptyId Cat r.program T) hvR hdR
    (fun Pth Bimg Bpost σ E' hlink => ?_) hIa hIb
  obtain ⟨ba, Ba, Bb, σa, σb, Ea, Eb, hba, h1, h2, h3, h4, h5⟩ :=
    Record.dLink_child_mtensorBody_exact Cat K r leg cands ext hc1 he hlink
  have hl := (Record.nodeLetters_body HD hnc hrot hS (by omega) hca hba).2.2 o
  exact ⟨Ba, Bb, σa, σb, Ea, Eb, h1, h2, fun k _ => by rw [h3 k, hl], h4, h5⟩

end SymPlGH.Paper.Section14Record
