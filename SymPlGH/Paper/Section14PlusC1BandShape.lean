module

public import SymPlGH.Paper.Section14PlusC1BandCup
public import SymPlGH.Paper.Section14PlusC1CupShapeExt

/-!
# The cups of the bends and of the wraps by one band in the discs of the nodes (Lemma 14.36)

For the discs of the nodes: the cups of a juxtaposition of constructions (C1) (`BCupB.append_left`,
`BCupB.append_right`, `BCupB.of_append`); of the wraps by the duals of items, each wrap by one band with its own cup
(`BCup.into_wrapItems`, `BCup.wrapItems_own`, `BCup.from_wrapItems`); of the disc of the map of a rotated form with the
seams, whose wraps are not by one band (`BCup.into_rotDisc'`, `BCup.from_rotDisc'`); the disc of a detached tree has
none (`BCup.detachedDisc_none`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations

section Generic

variable {W A : Type}

theorem BCupB.append_left {bb : Body W A} :
    ∀ {ba : Body W A} {P : List Step} {S : List W}, BCupB ba P S → BCupB (ba.append bb) P S
  | _, _, _, .disc h => .disc h
  | _, _, _, .discR h => .discR (BCupB.append_left h)
  | _, _, _, .legR h => .legR (BCupB.append_left h)

theorem BCupB.append_right : ∀ {ba bb : Body W A} {P : List Step} {S : List W},
    BCupB bb P S → BCupB (ba.append bb) (tensRs ba.items.length ++ P) S
  | .nil, _, _, _, h => by simpa [Body.append, Body.items, tensRs] using h
  | .disc d r, _, _, _, h => by
      simp only [Body.append, Body.items, List.length_cons, tensRs, List.cons_append]
      exact .discR (BCupB.append_right h)
  | .leg w r, _, _, _, h => by
      simp only [Body.append, Body.items, List.length_cons, tensRs, List.cons_append]
      exact .legR (BCupB.append_right h)

theorem BCupB.of_append : ∀ {ba bb : Body W A} {P : List Step} {S : List W},
    BCupB (ba.append bb) P S → BCupB ba P S ∨ ∃ P', P = tensRs ba.items.length ++ P' ∧ BCupB bb P' S
  | .nil, _, P, _, h => Or.inr ⟨P, by simp [Body.items, tensRs], by simpa [Body.append] using h⟩
  | .disc d r, bb, _, _, h => by
      simp only [Body.append] at h
      rcases h with ⟨hd⟩ | ⟨hr⟩
      · exact Or.inl (.disc hd)
      · rcases BCupB.of_append hr with h | ⟨P', rfl, h⟩
        · exact Or.inl (.discR h)
        · exact Or.inr ⟨P', by simp [Body.items, tensRs], h⟩
  | .leg w r, bb, _, _, h => by
      simp only [Body.append] at h
      rcases h with _ | _ | ⟨hr⟩
      rcases BCupB.of_append hr with h | ⟨P', rfl, h⟩
      · exact Or.inl (.legR h)
      · exact Or.inr ⟨P', by simp [Body.items, tensRs], h⟩

/-- **The cups of a wrap**: its own cup, where it is by one band, or those of the disc inside. -/
theorem BCup.of_wrap {p Y : List W} {chi : Term W A} {d : Disc W A} {Q : List Step} {S : List W}
    (h : BCup (.wrap p Y chi d) Q S) :
    (p = [] ∧ chi = .ident Y ∧ Q = [Step.compL, Step.tens_r] ∧ S = Y) ∨
      ∃ Q', Q = [Step.compR, Step.compR, Step.tens_r, Step.tens_l] ++ Q' ∧ BCup d Q' S := by
  cases h with
  | band => exact Or.inl ⟨rfl, rfl, rfl, rfl⟩
  | wrap h => exact Or.inr ⟨_, rfl, h⟩

/-- **A layer**: a construction (C1) with a local tensor over one disc has the cups of that disc only. -/
theorem BCup.from_layer {U : List W} {lam : Term W A} {Δ : Disc W A} {Q : List Step} {S : List W}
    (h : BCup (.local U (some lam) (.disc Δ .nil)) Q S) : ∃ Q', Q = [Step.compR, Step.tens_l] ++ Q' ∧ BCup Δ Q' S := by
  rcases h with _ | _ | _ | ⟨hb⟩
  rcases hb with ⟨hd⟩ | ⟨hb⟩
  · exact ⟨_, rfl, hd⟩
  · cases hb

theorem BCup.into_layer {U : List W} {lam : Term W A} {Δ : Disc W A} {Q : List Step} {S : List W}
    (h : BCup Δ Q S) : BCup (.local U (some lam) (.disc Δ .nil)) ([Step.compR, Step.tens_l] ++ Q) S :=
  .bodyL (.disc h)

end Generic

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}

/-! ## The wraps by the duals of items -/

theorem BCup.into_wrapItems : ∀ (items : List Item) {Δ : Disc Letter (Piece P)} {Q : List Step} {S : Word},
    BCup Δ Q S → BCup (wrapItems Cat ws Δ items) (p36WrapSteps items.length ++ Q) S
  | [], _, _, _, h => by simpa [wrapItems, p36WrapSteps] using h
  | it :: rest, Δ, Q, S, h => by
      have := BCup.into_wrapItems rest
        (BCup.wrap (p := []) (Y := WordNode.dualWord (discLetters Cat ws [it]))
        (chi := .ident (WordNode.dualWord (discLetters Cat ws [it]))) h)
      simp only [wrapItems, List.length_cons, p36WrapSteps]
      rw [p36WrapSteps_comm'] at this
      simpa using this

theorem reverse_cons_getD_lt {α : Type} (it : α) (rest : List α) (d : α) {t : ℕ} (ht : t < rest.length) :
    (it :: rest).reverse.getD t d = rest.reverse.getD t d := by
  rw [List.reverse_cons, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by simpa using ht)]

theorem reverse_cons_getD_len {α : Type} (it : α) (rest : List α) (d : α) :
    (it :: rest).reverse.getD rest.length d = it := by
  rw [List.reverse_cons, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)]
  simp

/-- **The own cup of every wrap by the dual of an item**, the wrap number `t` from the outside being by the item
number `t` from the end. -/
theorem BCup.wrapItems_own : ∀ (items : List Item) (Δ : Disc Letter (Piece P)) {t : ℕ}, t < items.length →
    BCup (wrapItems Cat ws Δ items) (p36WrapSteps t ++ [Step.compL, Step.tens_r])
      (WordNode.dualWord (discLetters Cat ws [items.reverse.getD t (.node 0 false)]))
  | [], _, t, ht => by simp at ht
  | it :: rest, Δ, t, ht => by
      simp only [wrapItems]
      by_cases h : t < rest.length
      · rw [reverse_cons_getD_lt it rest _ h]
        exact BCup.wrapItems_own rest _ h
      · have ht' : t = rest.length := by simp at ht; omega
        subst ht'
        rw [reverse_cons_getD_len]
        exact BCup.into_wrapItems rest .band

theorem BCup.from_wrapItems : ∀ (items : List Item) {Δ : Disc Letter (Piece P)} {Q : List Step} {S : Word},
    BCup (wrapItems Cat ws Δ items) Q S →
      (∃ t, t < items.length ∧ Q = p36WrapSteps t ++ [Step.compL, Step.tens_r] ∧
        S = WordNode.dualWord (discLetters Cat ws [items.reverse.getD t (.node 0 false)])) ∨
      ∃ Q', Q = p36WrapSteps items.length ++ Q' ∧ BCup Δ Q' S
  | [], _, Q, _, h => Or.inr ⟨Q, by simp [p36WrapSteps], by simpa [wrapItems] using h⟩
  | it :: rest, Δ, Q, S, h => by
      simp only [wrapItems] at h
      rcases BCup.from_wrapItems rest h with ⟨t, ht, rfl, rfl⟩ | ⟨Q₁, rfl, h₁⟩
      · exact Or.inl ⟨t, by simp; omega, rfl, by rw [reverse_cons_getD_lt it rest _ ht]⟩
      rcases h₁ with _ | _ | _ | _ | ⟨h₂⟩
      · exact Or.inl ⟨rest.length, by simp, rfl, by rw [reverse_cons_getD_len]⟩
      · refine Or.inr ⟨_, ?_, h₂⟩
        simp only [List.length_cons, p36WrapSteps, List.cons_append, List.nil_append]
        exact p36WrapSteps_comm' _ _

/-! ## The disc of the map of a rotated form with the seams -/

theorem BCup.into_inclR (oR oL : Option (RotSide P)) {Δ : Disc Letter (Piece P)} {Q : List Step} {S : Word}
    (h : BCup Δ Q S) : BCup (inclR oR oL Δ) (inclPre oR ++ Q) S := by
  cases oR <;> simp only [inclR, inclPre, List.nil_append, List.cons_append] <;> first | exact h | exact .bodyL (.disc h)

theorem BCup.into_inclL (oR oL : Option (RotSide P)) {Δ : Disc Letter (Piece P)} {Q : List Step} {S : Word}
    (h : BCup Δ Q S) : BCup (inclL Cat oR oL Δ) (inclPre oL ++ Q) S := by
  cases oL <;> simp only [inclL, inclPre, List.nil_append, List.cons_append] <;> first | exact h | exact .bodyL (.disc h)

theorem BCup.into_adjL (oR oL : Option (RotSide P)) {Δ : Disc Letter (Piece P)} {Q : List Step} {S : Word}
    (h : BCup Δ Q S) : BCup (adjL Cat oR oL Δ) (inclPre oL ++ Q) S := by
  cases oL <;> simp only [adjL, inclPre, List.nil_append, List.cons_append] <;> first | exact h | exact .bodyL (.disc h)

theorem BCup.into_adjR (oR oL : Option (RotSide P)) {Δ : Disc Letter (Piece P)} {Q : List Step} {S : Word}
    (h : BCup Δ Q S) : BCup (adjR Cat oR oL Δ) (inclPre oR ++ Q) S := by
  cases oR <;> simp only [adjR, inclPre, List.nil_append, List.cons_append] <;> first | exact h | exact .bodyL (.disc h)

theorem BCup.into_seamDisc (oR oL : Option (RotSide P)) (sp : Option (RotSide P) × Option (RotSide P))
    {Δ : Disc Letter (Piece P)} {Q : List Step} {S : Word} (h : BCup Δ Q S) :
    BCup (seamDisc Cat oR oL sp Δ) (seamPre sp ++ Q) S := by
  simp only [seamDisc, seamPre, List.append_assoc]
  refine BCup.into_adjL _ _ (BCup.into_inclL _ _ ?_)
  rcases sp with ⟨s1, s2⟩
  cases s1 <;> simp only [seamAdjR, seamInclR, inclPre, List.nil_append, List.cons_append] <;>
    first | exact h | exact .bodyL (.disc (.bodyL (.disc h)))

theorem BCup.from_inclR {oR oL : Option (RotSide P)} {Δ : Disc Letter (Piece P)} {Q : List Step} {S : Word}
    (h : BCup (inclR oR oL Δ) Q S) : ∃ Q', Q = inclPre oR ++ Q' ∧ BCup Δ Q' S := by
  cases oR with
  | none => exact ⟨Q, rfl, h⟩
  | some sp => exact BCup.from_layer h

theorem BCup.from_inclL {oR oL : Option (RotSide P)} {Δ : Disc Letter (Piece P)} {Q : List Step} {S : Word}
    (h : BCup (inclL Cat oR oL Δ) Q S) : ∃ Q', Q = inclPre oL ++ Q' ∧ BCup Δ Q' S := by
  cases oL with
  | none => exact ⟨Q, rfl, h⟩
  | some sp => exact BCup.from_layer h

theorem BCup.from_adjL {oR oL : Option (RotSide P)} {Δ : Disc Letter (Piece P)} {Q : List Step} {S : Word}
    (h : BCup (adjL Cat oR oL Δ) Q S) : ∃ Q', Q = inclPre oL ++ Q' ∧ BCup Δ Q' S := by
  cases oL with
  | none => exact ⟨Q, rfl, h⟩
  | some sp => exact BCup.from_layer h

theorem BCup.from_adjR {oR oL : Option (RotSide P)} {Δ : Disc Letter (Piece P)} {Q : List Step} {S : Word}
    (h : BCup (adjR Cat oR oL Δ) Q S) : ∃ Q', Q = inclPre oR ++ Q' ∧ BCup Δ Q' S := by
  cases oR with
  | none => exact ⟨Q, rfl, h⟩
  | some sp => exact BCup.from_layer h

theorem BCup.from_seamDisc {oR oL : Option (RotSide P)} {sp : Option (RotSide P) × Option (RotSide P)}
    {Δ : Disc Letter (Piece P)} {Q : List Step} {S : Word} (h : BCup (seamDisc Cat oR oL sp Δ) Q S) :
    ∃ Q', Q = seamPre sp ++ Q' ∧ BCup Δ Q' S := by
  simp only [seamDisc] at h
  obtain ⟨Q₁, rfl, hA⟩ := BCup.from_adjL h
  obtain ⟨Q₂, rfl, hB⟩ := BCup.from_inclL hA
  have hC : ∃ Q', Q₂ = inclPre sp.1 ++ Q' ∧ BCup (seamInclR Cat oL sp.1 Δ) Q' S := by
    rcases sp with ⟨s1, s2⟩
    cases s1 with
    | none => exact ⟨Q₂, rfl, hB⟩
    | some _ => exact BCup.from_layer hB
  obtain ⟨Q₃, rfl, hC⟩ := hC
  have hD : ∃ Q', Q₃ = inclPre sp.1 ++ Q' ∧ BCup Δ Q' S := by
    rcases sp with ⟨s1, s2⟩
    cases s1 with
    | none => exact ⟨Q₃, rfl, hC⟩
    | some _ => exact BCup.from_layer hC
  obtain ⟨Q₄, rfl, hD⟩ := hD
  exact ⟨Q₄, by simp [seamPre], hD⟩

theorem BCup.into_rotWraps' (oR oL : Option (RotSide P)) :
    ∀ (ss : List (Option (RotSide P) × Option (RotSide P))) (ps : List (ℕ × Bool)) {Δ : Disc Letter (Piece P)}
      {Q : List Step} {S : Word}, BCup Δ Q S →
      BCup (rotWraps' Cat ws oR oL ss ps Δ) (seamInnerSteps ss ps.length ++ Q) S
  | _, [], _, _, _, h => by simpa [rotWraps', seamInnerSteps] using h
  | _, [q], _, _, _, h => by
      simp only [rotWraps', rotWrap, seamInnerSteps, List.length_singleton, List.cons_append, List.nil_append]
      exact .wrap h
  | ss, q :: q' :: rest, _, _, _, h => by
      simp only [rotWraps', rotWrap, List.length_cons, seamInnerSteps, List.cons_append, List.nil_append,
        List.append_assoc]
      exact .wrap (BCup.into_seamDisc _ _ _ (BCup.into_rotWraps' oR oL ss.tail (q' :: rest) h))

theorem BCup.from_rotWraps' {oR oL : Option (RotSide P)} :
    ∀ (ss : List (Option (RotSide P) × Option (RotSide P))) (ps : List (ℕ × Bool)) {Δ : Disc Letter (Piece P)}
      {Q : List Step} {S : Word}, BCup (rotWraps' Cat ws oR oL ss ps Δ) Q S →
      ∃ Q', Q = seamInnerSteps ss ps.length ++ Q' ∧ BCup Δ Q' S
  | _, [], _, Q, _, h => ⟨Q, by simp [seamInnerSteps], by simpa [rotWraps'] using h⟩
  | _, [q], _, _, _, h => by
      simp only [rotWraps', rotWrap] at h
      rcases BCup.of_wrap h with ⟨-, hc, -⟩ | ⟨Q', rfl, h'⟩
      · simp [rotChi] at hc
      exact ⟨_, by simp [seamInnerSteps], h'⟩
  | ss, q :: q' :: rest, _, _, _, h => by
      simp only [rotWraps', rotWrap] at h
      rcases BCup.of_wrap h with ⟨-, hc, -⟩ | ⟨Q', rfl, h'⟩
      · simp [rotChi] at hc
      obtain ⟨Q₁, rfl, hA⟩ := BCup.from_seamDisc h'
      obtain ⟨Q₂, rfl, hB⟩ := BCup.from_rotWraps' ss.tail (q' :: rest) hA
      exact ⟨Q₂, by simp [seamInnerSteps], hB⟩

/-- **The cups of the disc of the map of the form** in the disc of the map of a rotated form with the seams. -/
theorem BCup.into_rotDisc' (oR oL : Option (RotSide P)) (ss : List (Option (RotSide P) × Option (RotSide P)))
    (c₁ c₂ : List Item) {dJ : Disc Letter (Piece P)} {Q : List Step} {S : Word} (h : BCup dJ Q S) :
    BCup (rotDisc' Cat ws oR oL ss c₁ c₂ dJ) (rotInnerPath oR oL ss (rotPorts Cat ws c₁).length ++ Q) S := by
  simp only [rotDisc', rotInnerPath, List.append_assoc, List.cons_append, List.nil_append]
  exact .pairing (BCup.into_inclR _ _ (BCup.into_inclL _ _ (BCup.into_rotWraps' _ _ _ _
    (BCup.into_adjL _ _ (BCup.into_adjR _ _ h)))))

/-- **Every cup of a bend or a wrap by one band of the disc of the map of a rotated form with the seams** is one of the
disc of the map of the form, at `rotInnerPath`. -/
theorem BCup.from_rotDisc' {oR oL : Option (RotSide P)} {ss : List (Option (RotSide P) × Option (RotSide P))}
    {c₁ c₂ : List Item} {dJ : Disc Letter (Piece P)} {Q : List Step} {S : Word}
    (h : BCup (rotDisc' Cat ws oR oL ss c₁ c₂ dJ) Q S) :
    ∃ Q', Q = rotInnerPath oR oL ss (rotPorts Cat ws c₁).length ++ Q' ∧ BCup dJ Q' S := by
  simp only [rotDisc'] at h
  rcases h with _ | _ | _ | _ | _ | ⟨h⟩
  obtain ⟨Q₁, rfl, hA⟩ := BCup.from_inclR h
  obtain ⟨Q₂, rfl, hB⟩ := BCup.from_inclL hA
  obtain ⟨Q₃, rfl, hC⟩ := BCup.from_rotWraps' ss _ hB
  obtain ⟨Q₄, rfl, hD⟩ := BCup.from_adjL hC
  obtain ⟨Q₅, rfl, hE⟩ := BCup.from_adjR hD
  exact ⟨Q₅, by simp [rotInnerPath], hE⟩

/-! ## The disc of a detached tree -/

variable (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)

theorem BCup.crossWraps_none (s : Bool) : ∀ (rs : List (ℕ × Bool)) {D : Disc Letter (Piece P)},
    (∀ Q S, ¬ BCup D Q S) → ∀ Q S, ¬ BCup (crossWraps Cat ws s rs D) Q S
  | [], _, h => by simpa [crossWraps] using h
  | r :: rs, D, h => by
      intro Q S hb
      have e : crossWraps Cat ws s (r :: rs) D = crossWrap Cat ws s [(Cat.flatAddr ws r.1, r.2)] (crossWraps Cat ws s rs D) :=
        rfl
      rw [e, crossWrap] at hb
      rcases BCup.of_wrap hb with ⟨-, hc, -⟩ | ⟨Q', -, hb⟩
      · simp [chiTerm] at hc
      exact BCup.crossWraps_none s rs h _ _ hb

theorem BCup.detRead_none (i : ℕ) (s : Bool) (k : ℕ) : ∀ (d p j : ℕ) (G : List ℕ) (D : Disc Letter (Piece P)),
    detRead Cat ws leg i s k d p j G = some D → ∀ Q S, ¬ BCup D Q S
  | 0, p, j, G, D, hD => by
      simp only [detRead, Option.map_eq_some_iff] at hD
      obtain ⟨x, _, rfl⟩ := hD
      intro Q S hb
      simp only [readDisc0] at hb
      rcases hb with _ | _ | _ | ⟨hb⟩
      rcases hb with _ | _ | ⟨hb⟩
      cases hb
  | d + 1, p, j, G, D, hD => by
      simp only [detRead, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hD
      obtain ⟨xz, _, D', hD', rfl⟩ := hD
      exact BCup.crossWraps_none s _ (BCup.detRead_none i s k d _ _ _ D' hD')

mutual
theorem BCup.detTree_none (i : ℕ) (s : Bool) : ∀ (t : RTree) (j : ℕ) (G : List ℕ) (dc : Disc Letter (Piece P) × ℕ),
    detTree Cat ws leg i s t j G = some dc → ∀ Q S, ¬ BCup dc.1 Q S
  | .equality cs, j, G, dc, h => by
      simp only [detTree] at h
      exact BCup.detForest_none i s cs j G dc h
  | .crossing _ p inv c, j, G, dc, h => by
      simp only [detTree, Option.map_eq_some_iff] at h
      obtain ⟨dc', h', rfl⟩ := h
      exact BCup.crossWraps_none s _ (BCup.detTree_none i s c j _ dc' h')
  | .readout _ k p d, j, G, dc, h => by
      simp only [detTree, Option.map_eq_some_iff] at h
      obtain ⟨D, h', rfl⟩ := h
      exact BCup.detRead_none leg i s k d p j G D h'
  | .corner _, j, G, dc, h => by simp [detTree] at h

theorem BCup.detForest_none (i : ℕ) (s : Bool) : ∀ (ts : RForest) (j : ℕ) (G : List ℕ)
    (dc : Disc Letter (Piece P) × ℕ), detForest Cat ws leg i s ts j G = some dc → ∀ Q S, ¬ BCup dc.1 Q S
  | .nil, j, G, dc, h => by simp [detForest] at h
  | .cons t .nil, j, G, dc, h => by
      simp only [detForest] at h
      exact BCup.detTree_none i s t j G dc h
  | .cons t (.cons t' ts), j, G, dc, h => by
      simp only [detForest, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨dup, _, tj, htj, rj, hrj, rfl⟩ := h
      have hR := BCup.detForest_none i s (.cons t' ts) _ G rj hrj
      have hT := BCup.detTree_none i s t (j + 1) _ tj htj
      intro Q S hb
      simp only [eqDisc] at hb
      rcases hb with _ | _ | _ | ⟨hb⟩
      rcases hb with ⟨hd⟩ | ⟨hb⟩
      · exact hR _ _ hd
      · rcases hb with ⟨hd⟩ | ⟨hb⟩
        · exact hT _ _ hd
        · cases hb
end

/-- **The disc of a detached tree has no cup of a bend or of a wrap by one band.** -/
theorem BCup.detachedDisc_none (i : ℕ) (m : Letter) (t : RTree) (G : List ℕ) {Δ : Disc Letter (Piece P)}
    (hΔ : detachedDisc Cat ws leg i m t G = some Δ) : ∀ Q S, ¬ BCup Δ Q S := by
  unfold detachedDisc at hΔ
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hΔ
  obtain ⟨incl, _, one, _, dt, hdt, two, _, rfl⟩ := hΔ
  intro Q S hb
  obtain ⟨Q', -, hb'⟩ := BCup.from_layer hb
  exact BCup.detTree_none leg i (Cat.side m) t 2 G dt hdt _ _ hb'

end SymPlGH.Paper.Section14Composite
