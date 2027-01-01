module

public import SymPlGH.Paper.Section14PlusDiscRotateEntries
public import SymPlGH.Paper.Section14PlusDiscRotPlaced
public import SymPlGH.Paper.Section14PlusDiscFamilyRotPlaced

/-!
# The entries of the rotations and the closings read their parts (Section 14.10, Lemma 14.47)

The wraps of a disc by a list of items stand at the steps into the wrapped disc, the outermost first
(`wrapItems_famDisc`), and an entry of the wrapped disc reads its part in the wraps (`entPlaced_wrapItems`). With this
every entry of a rotation and of a closing reads its part in the disc of the node (`Record.rotateLetterEs_placed`,
`Record.closeLetterEs_placed`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

set_option quotPrecheck false
set_option hygiene false

local notation "𝔻" => Disc Letter (Piece P)

/-! ## The wraps by a list of items -/

/-- **The wrap number `t` from the outside** of the wraps of a disc by a list of items stands at `p36WrapSteps t`. -/
theorem wrapItems_famDisc (Δ : 𝔻) (c : List Item) {t : ℕ} (ht : t < c.length) :
    ∃ X δ, FamDiscAt (wrapItems Cat ws Δ c) (p36WrapSteps t) (.wrap [] X (.ident X) δ) := by
  induction c using List.reverseRecOn generalizing t with
  | nil => simp at ht
  | append_singleton l it ih =>
    rw [p36_wrapItems_append]
    cases t with
    | zero => exact ⟨_, _, .self⟩
    | succ s =>
      simp only [List.length_append, List.length_singleton] at ht
      obtain ⟨X, δ, h⟩ := ih (t := s) (by omega)
      exact ⟨X, δ, .wrap h⟩

/-- **An entry of a disc reads its part in the wraps of the disc by a list of items.** -/
theorem entPlaced_wrapItems {isDisc : LetterPart → Bool} {ok : ℕ → LetterPart → Term Letter (Piece P) → Prop}
    (Δ : 𝔻) (c : List Item) {e : LetterEntry} (he : EntPlaced (plusKinds Cat ws) isDisc ok Δ e) :
    EntPlaced (plusKinds Cat ws) isDisc ok (wrapItems Cat ws Δ c) (p36WrapSteps c.length ++ e.1, e.2) := by
  induction c using List.reverseRecOn with
  | nil => simpa [wrapItems, p36WrapSteps] using he
  | append_singleton l it ih =>
    rw [p36_wrapItems_append]
    have h := entPlaced_wrapIn (p := []) (Y := WordNode.dualWord (discLetters Cat ws [it]))
      (chi := .ident (WordNode.dualWord (discLetters Cat ws [it]))) ih
    simpa [wrapItems, p36WrapSteps, List.length_append] using h

variable (K : RecordKit) (r : Record) (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (cands : Bool → List Letter)

local notation "𝐊" => plusKinds Cat r.program

/-! ## The parts of a rotation and of a closing -/

/-- **The parts of a rotation**: the pairing of the wraps of the disc of its node. -/
theorem Record.partsAt'_rotate {i a k : ℕ} (he : r.exprs[i]? = some (.rotate a k)) :
    Record.partsAt' Cat leg cands K r i =
      match (Record.envParts' Cat leg cands K r i a).disc,
          (r.exprLegs K a).bind fun la => splitItems r.program k la.2 with
      | some da, some c =>
          discParts (.pairing (wrapItems Cat r.program da c.1) [] (WordNode.dualWord (discLetters Cat r.program c.1))
            (discLetters Cat r.program c.2 ++ discLetters Cat r.program c.1)
            ⟨.pairing, Cat.capPorts r.program (leafPorts Cat r.program (discLetters Cat r.program c.1)),
              WordNode.dualWord (discLetters Cat r.program c.1) ++ discLetters Cat r.program c.1, []⟩)
      | _, _ => ⟨none, none, none⟩ := by
  obtain ⟨hi, he'⟩ := List.getElem?_eq_some_iff.mp he
  rw [partsAt'_eq_env Cat leg cands K r i hi, he']
  rfl

/-- **The parts of a closing**: the pairing of the disc of its node. -/
theorem Record.partsAt'_close {i a n p : ℕ} (he : r.exprs[i]? = some (.close a n p)) :
    Record.partsAt' Cat leg cands K r i =
      match (Record.envParts' Cat leg cands K r i a).disc,
          (r.exprLegs K a).bind fun la => (splitItems r.program n la.2).bind fun c =>
            (splitItems r.program (2 * (r.program.word p).length) c.2).map fun d => (c, d) with
      | some da, some cd =>
          discParts (.pairing da (discLetters Cat r.program cd.1.1) (Cat.flatW (r.program.word p))
            (discLetters Cat r.program cd.2.2)
            ⟨.pairing, .cap (Cat.flatAddr r.program p, true),
              Cat.flatW (r.program.word p) ++ WordNode.dualWord (Cat.flatW (r.program.word p)), []⟩)
      | _, _ => ⟨none, none, none⟩ := by
  obtain ⟨hi, he'⟩ := List.getElem?_eq_some_iff.mp he
  rw [partsAt'_eq_env Cat leg cands K r i hi, he']
  rfl

/-! ## Placement -/

variable {extOK : ℕ → ℕ → List ℕ → Term Letter (Piece P) → Prop}
  (hext : ∀ o p dl dp a, extOK o rotOneTag [p, dl, dp] (.atom a))

local notation "𝐎" => okD Cat K r extOK

include hext in
/-- An entry of one letter at an atom reads its part. -/
theorem entPlaced_atomOne {d : 𝔻} {u : Piece P} {path : List Step} (ha : (d.term (𝐊)).sub path = some (.atom u))
    (o p dl dp : ℕ) : EntPlaced (𝐊) isDiscL (𝐎) d (partL path o (.ext rotOneTag [p, dl, dp])) :=
  ⟨.atom u, by simpa [partL] using ha, ⟨hext o p dl dp u, fun _ h => by cases h⟩, Or.inl (Or.inl ⟨u, rfl⟩)⟩

include hext in
/-- **Every entry of the ports of a rotation reads its part** in the pairing of the wraps. -/
theorem rotateEntries_placed (da : 𝔻) (c₁ c₂ : List Item) (L Yd R : List Letter) (pp : Piece P)
    (oCq oQ oP oD oR' : ℕ) :
    ∀ e ∈ rotateEntries Cat r.program c₁ c₂ oCq oQ oP oD oR',
      EntPlaced (𝐊) isDiscL (𝐎) (.pairing (wrapItems Cat r.program da c₁) L Yd R pp) e := by
  have hlen : (rotateLens Cat r.program c₁).length = c₁.length := by simp [rotateLens]
  have hwrap : ∀ t, t < c₁.length → ∃ X δ,
      FamDiscAt (.pairing (wrapItems Cat r.program da c₁) L Yd R pp) (rotatePath t) (.wrap [] X (.ident X) δ) := by
    intro t ht
    obtain ⟨X, δ, h⟩ := wrapItems_famDisc Cat r.program da c₁ ht
    exact ⟨X, δ, .pairing h⟩
  have hcup : ∀ j, j < (rotateLens Cat r.program c₁).sum → ∀ o p dl dp,
      EntPlaced (𝐊) isDiscL (𝐎) (.pairing (wrapItems Cat r.program da c₁) L Yd R pp)
        (partL (rotateCupKey (rotateLens Cat r.program c₁) j).1 o (.ext rotOneTag [p, dl, dp])) := by
    intro j hj o p dl dp
    have ht := (lensSplit_active hj).1
    rw [hlen] at ht
    obtain ⟨X, δ, h⟩ := hwrap _ ht
    apply entPlaced_atomOne Cat K r hext (u := (𝐊).cup X)
    rw [rotateCupKey, Term.sub_append _ _ _ _ (FamDiscAt.sub (K := 𝐊) h)]
    rfl
  intro e he
  simp only [rotateEntries, List.append_assoc, List.mem_append, List.mem_singleton] at he
  rcases he with he | he | he | he | rfl
  · obtain ⟨x, j, hx, rfl⟩ := idxEntries_one he
    have hj := (Option.filter_eq_some_iff.mp hx).2
    simp only [decide_eq_true_eq] at hj
    exact hcup j hj _ _ _ _
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp he
    obtain ⟨X, δ, h⟩ := hwrap t (List.mem_range.mp ht)
    have hk : KeptAt (𝐊) (.pairing (wrapItems Cat r.program da c₁) L Yd R pp)
        (rotatePath t ++ [.compR, .compR, .tens_l]) (.ident X) := h.kept .wrapL
    exact ⟨_, by simpa [partL] using hk.sub, ⟨_, rfl⟩, Or.inr (by simpa [partL] using hk)⟩
  · obtain ⟨x, j, hx, rfl⟩ := idxEntries_one he
    have hj := (Option.filter_eq_some_iff.mp hx).2
    simp only [decide_eq_true_eq] at hj
    exact hcup _ (by omega) _ _ _ _
  · obtain ⟨x, j, -, rfl⟩ := idxEntries_one he
    apply entPlaced_atomOne Cat K r hext
    rfl
  · exact entPlaced_disc (K := 𝐊) (isDisc := isDiscL) (ok := 𝐎) (p := .front _ 0 0 none) rfl .self trivial

include hext in
/-- **Every entry of the ports of a closing reads its part** in the pairing. -/
theorem closePortEntries_placed (da : 𝔻) (c₁ d₂ : List Item) (L Y R : List Letter) (pp : Piece P) (p oL oC oR' : ℕ) :
    ∀ e ∈ closePortEntries Cat r.program c₁ d₂ p oL oC oR', EntPlaced (𝐊) isDiscL (𝐎) (.pairing da L Y R pp) e := by
  intro e he
  simp only [closePortEntries, List.mem_cons, List.mem_append, List.mem_singleton] at he
  rcases he with (rfl | he) | rfl | he
  rotate_right
  · simp at he
  · exact entPlaced_disc (K := 𝐊) (isDisc := isDiscL) (ok := 𝐎) (p := .front _ 0 0 none) rfl .self trivial
  · obtain ⟨x, j, -, rfl⟩ := idxEntries_one he
    apply entPlaced_atomOne Cat K r hext
    rfl
  · exact entPlaced_disc (K := 𝐊) (isDisc := isDiscL) (ok := 𝐎) (p := .front _ _ 0 none) rfl .self trivial

include hext in
/-- **The entries of a rotation read their parts**, where the entries of the disc of its node given to it read theirs. -/
theorem Record.rotateLetterEs_placed {i a k : ℕ} (o : ℕ) (he : r.exprs[i]? = some (.rotate a k))
    (sub : ℕ → List Step → List LetterEntry × List LetterEntry × List LetterEntry)
    (hsub : ∀ Δa, (Record.envParts' Cat leg cands K r i a).disc = some Δa →
      ∀ e ∈ (sub a [Step.compR, Step.compL, Step.tens_r, Step.tens_l]).1, EntPlaced (𝐊) isDiscL (𝐎) Δa e) :
    (∀ Δ, (Record.partsAt' Cat leg cands K r i).disc = some Δ →
      ∀ e ∈ (Record.rotateLetterEs Cat K r i o sub).1, EntPlaced (𝐊) isDiscL (𝐎) Δ e) ∧
    (∀ b, (Record.partsAt' Cat leg cands K r i).body = some b →
      ∀ e ∈ (Record.rotateLetterEs Cat K r i o sub).2, BEntPlaced (𝐊) isDiscL (𝐎) b e) := by
  rw [Record.partsAt'_rotate Cat K r leg cands he]
  unfold Record.rotateLetterEs
  rw [he]
  dsimp only
  rcases hd : (Record.envParts' Cat leg cands K r i a).disc with _ | da <;>
    rcases hc : (r.exprLegs K a).bind (fun la => splitItems r.program k la.2) with _ | c
  · exact ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩
  · exact ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩
  · exact ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩
  have hD : ∀ e ∈ rotateEntries Cat r.program c.1 c.2 (Record.childOff Cat K r i [Step.compL] o)
        (Record.childOff Cat K r i [Step.compR, Step.compL, Step.tens_l] o)
        (Record.childOff Cat K r i [Step.compR, Step.compL, Step.tens_r, Step.tens_r] o)
        (Record.childOff Cat K r i [Step.compR, Step.compR, Step.tens_l] o)
        (Record.childOff Cat K r i [Step.compR, Step.compR, Step.tens_r] o) ++
      prefL (rotatePath c.1.length) (sub a [Step.compR, Step.compL, Step.tens_r, Step.tens_l]).1,
      EntPlaced (𝐊) isDiscL (𝐎) (.pairing (wrapItems Cat r.program da c.1) []
        (WordNode.dualWord (discLetters Cat r.program c.1))
        (discLetters Cat r.program c.2 ++ discLetters Cat r.program c.1)
        ⟨.pairing, Cat.capPorts r.program (leafPorts Cat r.program (discLetters Cat r.program c.1)),
          WordNode.dualWord (discLetters Cat r.program c.1) ++ discLetters Cat r.program c.1, []⟩) e := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact rotateEntries_placed Cat K r hext da c.1 c.2 _ _ _ _ _ _ _ _ _ e he
    · obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
      have h := entPlaced_pairingIn (L := []) (Y := WordNode.dualWord (discLetters Cat r.program c.1))
        (R := discLetters Cat r.program c.2 ++ discLetters Cat r.program c.1)
        (pp := ⟨.pairing, Cat.capPorts r.program (leafPorts Cat r.program (discLetters Cat r.program c.1)),
          WordNode.dualWord (discLetters Cat r.program c.1) ++ discLetters Cat r.program c.1, []⟩)
        (entPlaced_wrapItems Cat r.program da c.1 (hsub da hd e0 he0))
      simpa [rotatePath, List.append_assoc] using h
  refine ⟨fun Δ hΔ => ?_, fun b hb => ?_⟩
  · simp only [discParts, Option.some.injEq] at hΔ
    subst hΔ
    exact hD
  · simp only [discParts, Option.some.injEq] at hb
    subst hb
    exact disc_placed hD

include hext in
/-- **The entries of a closing read their parts**, where the entries of the disc of its node given to it read theirs. -/
theorem Record.closeLetterEs_placed {i a n p : ℕ} (o : ℕ) (he : r.exprs[i]? = some (.close a n p))
    (sub : ℕ → List Step → List LetterEntry × List LetterEntry × List LetterEntry)
    (hsub : ∀ Δa, (Record.envParts' Cat leg cands K r i a).disc = some Δa →
      ∀ e ∈ (sub a [Step.compL]).1, EntPlaced (𝐊) isDiscL (𝐎) Δa e) :
    (∀ Δ, (Record.partsAt' Cat leg cands K r i).disc = some Δ →
      ∀ e ∈ (Record.closeLetterEs Cat K r i o sub).1, EntPlaced (𝐊) isDiscL (𝐎) Δ e) ∧
    (∀ b, (Record.partsAt' Cat leg cands K r i).body = some b →
      ∀ e ∈ (Record.closeLetterEs Cat K r i o sub).2, BEntPlaced (𝐊) isDiscL (𝐎) b e) := by
  rw [Record.partsAt'_close Cat K r leg cands he]
  unfold Record.closeLetterEs
  rw [he]
  dsimp only
  rcases hd : (Record.envParts' Cat leg cands K r i a).disc with _ | da <;>
    rcases hc : (r.exprLegs K a).bind (fun la => (splitItems r.program n la.2).bind fun c =>
      (splitItems r.program (2 * (r.program.word p).length) c.2).map fun d => (c, d)) with _ | cd
  · exact ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩
  · exact ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩
  · exact ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩
  have hD : ∀ e ∈ prefL [Step.compL] (sub a [Step.compL]).1 ++
      closePortEntries Cat r.program cd.1.1 cd.2.2 p (Record.childOff Cat K r i [Step.compR, Step.tens_l] o)
        (Record.childOff Cat K r i [Step.compR, Step.tens_r, Step.tens_l] o)
        (Record.childOff Cat K r i [Step.compR, Step.tens_r, Step.tens_r] o),
      EntPlaced (𝐊) isDiscL (𝐎) (.pairing da (discLetters Cat r.program cd.1.1) (Cat.flatW (r.program.word p))
        (discLetters Cat r.program cd.2.2)
        ⟨.pairing, .cap (Cat.flatAddr r.program p, true),
          Cat.flatW (r.program.word p) ++ WordNode.dualWord (Cat.flatW (r.program.word p)), []⟩) e := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
      exact entPlaced_pairingIn (hsub da hd e0 he0)
    · exact closePortEntries_placed Cat K r hext da cd.1.1 cd.2.2 _ _ _ _ p _ _ _ e he
  refine ⟨fun Δ hΔ => ?_, fun b hb => ?_⟩
  · simp only [discParts, Option.some.injEq] at hΔ
    subst hΔ
    exact hD
  · simp only [discParts, Option.some.injEq] at hb
    subst hb
    exact disc_placed hD

/-! ## In the form of the premise of `Record.letterEs'_placed` -/

/-- The combined entries at a rotation are those of `Record.rotateLetterEs`. -/
theorem Record.rotExtLetterEs_rotate (sidesE : RotSidesEs P) (detachedE : ExtLetterEs) {i a k : ℕ}
    (he : r.exprs[i]? = some (.rotate a k)) (o : ℕ)
    (sub : ℕ → List Step → List LetterEntry × List LetterEntry × List LetterEntry) :
    Record.rotExtLetterEs Cat K r leg cands sidesE (Record.rotateLetterEs Cat K r) (Record.closeLetterEs Cat K r)
      detachedE i o sub = Record.rotateLetterEs Cat K r i o sub := by
  simp only [Record.rotExtLetterEs, he]

/-- The combined entries at a closing are those of `Record.closeLetterEs`. -/
theorem Record.rotExtLetterEs_close (sidesE : RotSidesEs P) (detachedE : ExtLetterEs) {i a n p : ℕ}
    (he : r.exprs[i]? = some (.close a n p)) (o : ℕ)
    (sub : ℕ → List Step → List LetterEntry × List LetterEntry × List LetterEntry) :
    Record.rotExtLetterEs Cat K r leg cands sidesE (Record.rotateLetterEs Cat K r) (Record.closeLetterEs Cat K r)
      detachedE i o sub = Record.closeLetterEs Cat K r i o sub := by
  simp only [Record.rotExtLetterEs, he]

include hext in
/-- **The premise of `Record.letterEs'_placed` at a rotation**, for any `ext` giving `Record.rotateLetterEs` there. -/
theorem Record.rotate_placed_ext (ext : ExtLetterEs)
    (hE : ∀ i o sub a k, r.exprs[i]? = some (.rotate a k) → ext i o sub = Record.rotateLetterEs Cat K r i o sub)
    {i o a k : ℕ} (hw : WrapNodeAt Cat K r i o) (he : r.exprs[i]? = some (.rotate a k))
    (hch : ∀ a' p, a' < i → WrapNodeAt Cat K r a' (Record.childOff Cat K r i p o) →
      Record.LetterPlacedAt Cat K r leg cands ext extOK a' (Record.childOff Cat K r i p o)) :
    (∀ Δ, (Record.partsAt' Cat leg cands K r i).disc = some Δ →
      ∀ e ∈ (ext i o (Record.letterSub Cat K r leg cands ext i o)).1, EntPlaced (𝐊) isDiscL (𝐎) Δ e) ∧
    (∀ b, (Record.partsAt' Cat leg cands K r i).body = some b →
      ∀ e ∈ (ext i o (Record.letterSub Cat K r leg cands ext i o)).2, BEntPlaced (𝐊) isDiscL (𝐎) b e) := by
  rw [hE i o _ a k he]
  obtain ⟨hai, hwa⟩ := Record.childAt Cat K r hw he WrapChild.rotate
  refine Record.rotateLetterEs_placed Cat K r leg cands hext o he _ fun Δa hΔa e he' => ?_
  have hp := (hch a _ hai hwa).1 Δa (by simpa [Record.envParts', hai] using hΔa)
  simp only [Record.letterSub, if_pos hai] at he'
  exact hp e he'

include hext in
/-- **The premise of `Record.letterEs'_placed` at a closing**, for any `ext` giving `Record.closeLetterEs` there. -/
theorem Record.close_placed_ext (ext : ExtLetterEs)
    (hE : ∀ i o sub a n p, r.exprs[i]? = some (.close a n p) → ext i o sub = Record.closeLetterEs Cat K r i o sub)
    {i o a n p : ℕ} (hw : WrapNodeAt Cat K r i o) (he : r.exprs[i]? = some (.close a n p))
    (hch : ∀ a' q, a' < i → WrapNodeAt Cat K r a' (Record.childOff Cat K r i q o) →
      Record.LetterPlacedAt Cat K r leg cands ext extOK a' (Record.childOff Cat K r i q o)) :
    (∀ Δ, (Record.partsAt' Cat leg cands K r i).disc = some Δ →
      ∀ e ∈ (ext i o (Record.letterSub Cat K r leg cands ext i o)).1, EntPlaced (𝐊) isDiscL (𝐎) Δ e) ∧
    (∀ b, (Record.partsAt' Cat leg cands K r i).body = some b →
      ∀ e ∈ (ext i o (Record.letterSub Cat K r leg cands ext i o)).2, BEntPlaced (𝐊) isDiscL (𝐎) b e) := by
  rw [hE i o _ a n p he]
  obtain ⟨hai, hwa⟩ := Record.childAt Cat K r hw he WrapChild.close
  refine Record.closeLetterEs_placed Cat K r leg cands hext o he _ fun Δa hΔa e he' => ?_
  have hp := (hch a _ hai hwa).1 Δa (by simpa [Record.envParts', hai] using hΔa)
  simp only [Record.letterSub, if_pos hai] at he'
  exact hp e he'

end SymPlGH.Paper.Section14Composite
