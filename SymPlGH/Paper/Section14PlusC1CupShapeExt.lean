module

public import SymPlGH.Paper.Section14PlusC1CupShape

/-!
# The paths into the local tensors of the discs of the maps of rotated forms and of detached trees (Lemma 14.36)

* `LamIn.into_rotDisc'`, `LamIn.from_rotDisc'`: the local tensors of the disc of the map of a rotated form with the
  seams are those of the disc of the map of the form, at `rotInnerPath`, and those of the inclusions and adjoints of
  its sides and seams, all of whose parts are local tensors;
* `LamIn.detachedDisc_local`: every part of a local tensor of the disc of a detached tree is a local tensor.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-- Every part of a composite is a local tensor. -/
def PartsLocal (l : Term Letter (Piece P)) : Prop := ∀ a ∈ l.parts, a.kind = .local

/-- The inclusion and the adjoint of a side are local tensors. -/
def SideLoc (o : Option (RotSide P)) : Prop := ∀ sp, o = some sp → sp.incl.kind = .local ∧ sp.adj.kind = .local

theorem Term.mem_parts_of_sub {W A : Type} : ∀ {t : Term W A} {s : List Step} {a : A},
    t.sub s = some (.atom a) → a ∈ t.parts
  | .atom b, [], a, h => by simp only [Term.sub, Option.some.injEq, Term.atom.injEq] at h; subst h; simp [Term.parts]
  | .ident _, [], _, h => by simp [Term.sub] at h
  | .comp _ _, [], _, h => by simp [Term.sub] at h
  | .tensor _ _, [], _, h => by simp [Term.sub] at h
  | .comp f _, Step.compL :: s, _, h => List.mem_append_left _ (Term.mem_parts_of_sub (t := f) h)
  | .comp _ g, Step.compR :: s, _, h => List.mem_append_right _ (Term.mem_parts_of_sub (t := g) h)
  | .tensor f _, Step.tens_l :: s, _, h => List.mem_append_left _ (Term.mem_parts_of_sub (t := f) h)
  | .tensor _ g, Step.tens_r :: s, _, h => List.mem_append_right _ (Term.mem_parts_of_sub (t := g) h)
  | .atom _, _ :: _, _, h => by simp [Term.sub] at h
  | .ident _, _ :: _, _, h => by simp [Term.sub] at h
  | .comp _ _, Step.tens_l :: _, _, h => by simp [Term.sub] at h
  | .comp _ _, Step.tens_r :: _, _, h => by simp [Term.sub] at h
  | .tensor _ _, Step.compL :: _, _, h => by simp [Term.sub] at h
  | .tensor _ _, Step.compR :: _, _, h => by simp [Term.sub] at h

/-! ## One layer of a local tensor over a disc -/

/-- **A layer**: a construction (C1) with a local tensor all of whose parts are local tensors, over one disc. -/
theorem LamIn.from_layer {U : Word} {lam : Term Letter (Piece P)} (hl : PartsLocal lam) {Δ : Disc Letter (Piece P)}
    {Q : List Step} {l : Term Letter (Piece P)} {s : List Step} (h : LamIn (.local U (some lam) (.disc Δ .nil)) Q l s) :
    PartsLocal l ∨ ∃ Q', Q = [Step.compR, Step.tens_l] ++ Q' ∧ LamIn Δ Q' l s := by
  rcases h with _ | _ | ⟨hb⟩
  · exact Or.inl hl
  · rcases hb with ⟨hd⟩ | ⟨hb⟩
    · exact Or.inr ⟨_, rfl, hd⟩
    · cases hb

theorem partsLocal_tensor_atom_ident {a : Piece P} (ha : a.kind = .local) (w : Word) :
    PartsLocal (.tensor (.atom a) (.ident w)) := by
  intro b hb; simp [Term.parts] at hb; subst hb; exact ha

theorem partsLocal_tensor_ident_atom {a : Piece P} (ha : a.kind = .local) (w : Word) :
    PartsLocal (.tensor (.ident w) (.atom a)) := by
  intro b hb; simp [Term.parts] at hb; subst hb; exact ha

section Rot

variable {Cat ws}

theorem LamIn.into_inclR (oR oL : Option (RotSide P)) {Δ : Disc Letter (Piece P)} {Q : List Step}
    {l : Term Letter (Piece P)} {s : List Step} (h : LamIn Δ Q l s) : LamIn (inclR oR oL Δ) (inclPre oR ++ Q) l s := by
  cases oR <;> simp only [inclR, inclPre, List.nil_append, List.cons_append] <;> first | exact h | exact .bodyL (.disc h)

theorem LamIn.into_inclL (oR oL : Option (RotSide P)) {Δ : Disc Letter (Piece P)} {Q : List Step}
    {l : Term Letter (Piece P)} {s : List Step} (h : LamIn Δ Q l s) :
    LamIn (inclL Cat oR oL Δ) (inclPre oL ++ Q) l s := by
  cases oL <;> simp only [inclL, inclPre, List.nil_append, List.cons_append] <;> first | exact h | exact .bodyL (.disc h)

theorem LamIn.into_adjL (oR oL : Option (RotSide P)) {Δ : Disc Letter (Piece P)} {Q : List Step}
    {l : Term Letter (Piece P)} {s : List Step} (h : LamIn Δ Q l s) :
    LamIn (adjL Cat oR oL Δ) (inclPre oL ++ Q) l s := by
  cases oL <;> simp only [adjL, inclPre, List.nil_append, List.cons_append] <;> first | exact h | exact .bodyL (.disc h)

theorem LamIn.into_adjR (oR oL : Option (RotSide P)) {Δ : Disc Letter (Piece P)} {Q : List Step}
    {l : Term Letter (Piece P)} {s : List Step} (h : LamIn Δ Q l s) :
    LamIn (adjR Cat oR oL Δ) (inclPre oR ++ Q) l s := by
  cases oR <;> simp only [adjR, inclPre, List.nil_append, List.cons_append] <;> first | exact h | exact .bodyL (.disc h)

theorem LamIn.into_seamAdjR (oL sR : Option (RotSide P)) {Δ : Disc Letter (Piece P)} {Q : List Step}
    {l : Term Letter (Piece P)} {s : List Step} (h : LamIn Δ Q l s) :
    LamIn (seamAdjR Cat oL sR Δ) (inclPre sR ++ Q) l s := by
  cases sR <;> simp only [seamAdjR, inclPre, List.nil_append, List.cons_append] <;>
    first | exact h | exact .bodyL (.disc h)

theorem LamIn.into_seamInclR (oL sR : Option (RotSide P)) {Δ : Disc Letter (Piece P)} {Q : List Step}
    {l : Term Letter (Piece P)} {s : List Step} (h : LamIn Δ Q l s) :
    LamIn (seamInclR Cat oL sR Δ) (inclPre sR ++ Q) l s := by
  cases sR <;> simp only [seamInclR, inclPre, List.nil_append, List.cons_append] <;>
    first | exact h | exact .bodyL (.disc h)

theorem LamIn.from_inclR {oR oL : Option (RotSide P)} (hR : SideLoc oR) {Δ : Disc Letter (Piece P)} {Q : List Step}
    {l : Term Letter (Piece P)} {s : List Step} (h : LamIn (inclR oR oL Δ) Q l s) :
    PartsLocal l ∨ ∃ Q', Q = inclPre oR ++ Q' ∧ LamIn Δ Q' l s := by
  cases oR with
  | none => exact Or.inr ⟨Q, rfl, h⟩
  | some sp => exact LamIn.from_layer (partsLocal_tensor_atom_ident (hR sp rfl).1 _) h

theorem LamIn.from_inclL {oR oL : Option (RotSide P)} (hL : SideLoc oL) {Δ : Disc Letter (Piece P)} {Q : List Step}
    {l : Term Letter (Piece P)} {s : List Step} (h : LamIn (inclL Cat oR oL Δ) Q l s) :
    PartsLocal l ∨ ∃ Q', Q = inclPre oL ++ Q' ∧ LamIn Δ Q' l s := by
  cases oL with
  | none => exact Or.inr ⟨Q, rfl, h⟩
  | some sp => exact LamIn.from_layer (partsLocal_tensor_ident_atom (hL sp rfl).1 _) h

theorem LamIn.from_adjL {oR oL : Option (RotSide P)} (hL : SideLoc oL) {Δ : Disc Letter (Piece P)} {Q : List Step}
    {l : Term Letter (Piece P)} {s : List Step} (h : LamIn (adjL Cat oR oL Δ) Q l s) :
    PartsLocal l ∨ ∃ Q', Q = inclPre oL ++ Q' ∧ LamIn Δ Q' l s := by
  cases oL with
  | none => exact Or.inr ⟨Q, rfl, h⟩
  | some sp => exact LamIn.from_layer (partsLocal_tensor_ident_atom (hL sp rfl).2 _) h

theorem LamIn.from_adjR {oR oL : Option (RotSide P)} (hR : SideLoc oR) {Δ : Disc Letter (Piece P)} {Q : List Step}
    {l : Term Letter (Piece P)} {s : List Step} (h : LamIn (adjR Cat oR oL Δ) Q l s) :
    PartsLocal l ∨ ∃ Q', Q = inclPre oR ++ Q' ∧ LamIn Δ Q' l s := by
  cases oR with
  | none => exact Or.inr ⟨Q, rfl, h⟩
  | some sp => exact LamIn.from_layer (partsLocal_tensor_atom_ident (hR sp rfl).2 _) h

theorem LamIn.from_seamAdjR {oL sR : Option (RotSide P)} (hR : SideLoc sR) {Δ : Disc Letter (Piece P)} {Q : List Step}
    {l : Term Letter (Piece P)} {s : List Step} (h : LamIn (seamAdjR Cat oL sR Δ) Q l s) :
    PartsLocal l ∨ ∃ Q', Q = inclPre sR ++ Q' ∧ LamIn Δ Q' l s := by
  cases sR with
  | none => exact Or.inr ⟨Q, rfl, h⟩
  | some sp => exact LamIn.from_layer (partsLocal_tensor_atom_ident (hR sp rfl).2 _) h

theorem LamIn.from_seamInclR {oL sR : Option (RotSide P)} (hR : SideLoc sR) {Δ : Disc Letter (Piece P)}
    {Q : List Step} {l : Term Letter (Piece P)} {s : List Step} (h : LamIn (seamInclR Cat oL sR Δ) Q l s) :
    PartsLocal l ∨ ∃ Q', Q = inclPre sR ++ Q' ∧ LamIn Δ Q' l s := by
  cases sR with
  | none => exact Or.inr ⟨Q, rfl, h⟩
  | some sp => exact LamIn.from_layer (partsLocal_tensor_atom_ident (hR sp rfl).1 _) h

theorem LamIn.into_seamDisc (oR oL : Option (RotSide P)) (sp : Option (RotSide P) × Option (RotSide P))
    {Δ : Disc Letter (Piece P)} {Q : List Step} {l : Term Letter (Piece P)} {s : List Step} (h : LamIn Δ Q l s) :
    LamIn (seamDisc Cat oR oL sp Δ) (seamPre sp ++ Q) l s := by
  simp only [seamDisc, seamPre, List.append_assoc]
  exact LamIn.into_adjL _ _ (LamIn.into_inclL _ _ (LamIn.into_seamAdjR _ _ (LamIn.into_seamInclR _ _ h)))

theorem LamIn.from_seamDisc {oR oL : Option (RotSide P)} {sp : Option (RotSide P) × Option (RotSide P)}
    (h1 : SideLoc sp.1) (h2 : SideLoc sp.2) {Δ : Disc Letter (Piece P)} {Q : List Step} {l : Term Letter (Piece P)}
    {s : List Step} (h : LamIn (seamDisc Cat oR oL sp Δ) Q l s) :
    PartsLocal l ∨ ∃ Q', Q = seamPre sp ++ Q' ∧ LamIn Δ Q' l s := by
  simp only [seamDisc] at h
  rcases LamIn.from_adjL h2 h with h | ⟨Q₁, rfl, hA⟩
  · exact Or.inl h
  rcases LamIn.from_inclL h2 hA with h | ⟨Q₂, rfl, hB⟩
  · exact Or.inl h
  rcases LamIn.from_seamAdjR h1 hB with h | ⟨Q₃, rfl, hC⟩
  · exact Or.inl h
  rcases LamIn.from_seamInclR h1 hC with h | ⟨Q₄, rfl, hD⟩
  · exact Or.inl h
  exact Or.inr ⟨Q₄, by simp [seamPre], hD⟩

theorem LamIn.into_rotWraps' (oR oL : Option (RotSide P)) :
    ∀ (ss : List (Option (RotSide P) × Option (RotSide P))) (ps : List (ℕ × Bool)) {Δ : Disc Letter (Piece P)}
      {Q : List Step} {l : Term Letter (Piece P)} {s : List Step}, LamIn Δ Q l s →
      LamIn (rotWraps' Cat ws oR oL ss ps Δ) (seamInnerSteps ss ps.length ++ Q) l s
  | _, [], _, _, _, _, h => by simpa [rotWraps', seamInnerSteps] using h
  | _, [q], _, _, _, _, h => by
      simp only [rotWraps', rotWrap, seamInnerSteps, List.length_singleton, List.cons_append, List.nil_append]
      exact .wrap h
  | ss, q :: q' :: rest, _, _, _, _, h => by
      simp only [rotWraps', rotWrap, List.length_cons, seamInnerSteps, List.cons_append, List.nil_append,
        List.append_assoc]
      exact .wrap (LamIn.into_seamDisc _ _ _ (LamIn.into_rotWraps' oR oL ss.tail (q' :: rest) h))

theorem LamIn.from_rotWraps' {oR oL : Option (RotSide P)} :
    ∀ (ss : List (Option (RotSide P) × Option (RotSide P))) (ps : List (ℕ × Bool)),
      (∀ x ∈ ss, SideLoc x.1 ∧ SideLoc x.2) → ∀ {Δ : Disc Letter (Piece P)} {Q : List Step}
      {l : Term Letter (Piece P)} {s : List Step}, LamIn (rotWraps' Cat ws oR oL ss ps Δ) Q l s →
      PartsLocal l ∨ ∃ Q', Q = seamInnerSteps ss ps.length ++ Q' ∧ LamIn Δ Q' l s
  | _, [], _, _, Q, _, _, h => Or.inr ⟨Q, by simp [seamInnerSteps], by simpa [rotWraps'] using h⟩
  | _, [q], _, _, _, _, _, h => by
      simp only [rotWraps', rotWrap] at h
      rcases h with _ | _ | _ | ⟨h⟩
      exact Or.inr ⟨_, by simp [seamInnerSteps], h⟩
  | ss, q :: q' :: rest, hss, _, _, _, _, h => by
      simp only [rotWraps', rotWrap] at h
      rcases h with _ | _ | _ | ⟨h⟩
      have hhd : SideLoc (ss.headD (none, none)).1 ∧ SideLoc (ss.headD (none, none)).2 := by
        cases ss with
        | nil => exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
        | cons x _ => exact hss x List.mem_cons_self
      rcases LamIn.from_seamDisc hhd.1 hhd.2 h with h | ⟨Q₁, rfl, hA⟩
      · exact Or.inl h
      have htl : ∀ x ∈ ss.tail, SideLoc x.1 ∧ SideLoc x.2 := fun x hx => hss x (List.mem_of_mem_tail hx)
      rcases LamIn.from_rotWraps' ss.tail (q' :: rest) htl hA with h | ⟨Q₂, rfl, hB⟩
      · exact Or.inl h
      exact Or.inr ⟨Q₂, by simp [seamInnerSteps], hB⟩

/-- **The local tensors of the disc of the map of the form** in the disc of the map of a rotated form with the seams. -/
theorem LamIn.into_rotDisc' (oR oL : Option (RotSide P)) (ss : List (Option (RotSide P) × Option (RotSide P)))
    (c₁ c₂ : List Item) {dJ : Disc Letter (Piece P)} {Q : List Step} {l : Term Letter (Piece P)} {s : List Step}
    (h : LamIn dJ Q l s) :
    LamIn (rotDisc' Cat ws oR oL ss c₁ c₂ dJ) (rotInnerPath oR oL ss (rotPorts Cat ws c₁).length ++ Q) l s := by
  simp only [rotDisc', rotInnerPath, List.append_assoc, List.cons_append, List.nil_append]
  exact .pairing (LamIn.into_inclR _ _ (LamIn.into_inclL _ _ (LamIn.into_rotWraps' _ _ _ _
    (LamIn.into_adjL _ _ (LamIn.into_adjR _ _ h)))))

/-- **The local tensors of the disc of the map of a rotated form with the seams**: those of the disc of the map of the
form at `rotInnerPath`, or local tensors of inclusions and adjoints. -/
theorem LamIn.from_rotDisc' {oR oL : Option (RotSide P)} {ss : List (Option (RotSide P) × Option (RotSide P))}
    (hR : SideLoc oR) (hL : SideLoc oL) (hss : ∀ x ∈ ss, SideLoc x.1 ∧ SideLoc x.2) {c₁ c₂ : List Item}
    {dJ : Disc Letter (Piece P)} {Q : List Step} {l : Term Letter (Piece P)} {s : List Step}
    (h : LamIn (rotDisc' Cat ws oR oL ss c₁ c₂ dJ) Q l s) :
    PartsLocal l ∨ ∃ Q', Q = rotInnerPath oR oL ss (rotPorts Cat ws c₁).length ++ Q' ∧ LamIn dJ Q' l s := by
  simp only [rotDisc'] at h
  rcases h with _ | _ | _ | _ | ⟨h⟩
  rcases LamIn.from_inclR hR h with h | ⟨Q₁, rfl, hA⟩
  · exact Or.inl h
  rcases LamIn.from_inclL hL hA with h | ⟨Q₂, rfl, hB⟩
  · exact Or.inl h
  rcases LamIn.from_rotWraps' ss _ hss hB with h | ⟨Q₃, rfl, hB'⟩
  · exact Or.inl h
  rcases LamIn.from_adjL hL hB' with h | ⟨Q₄, rfl, hC⟩
  · exact Or.inl h
  rcases LamIn.from_adjR hR hC with h | ⟨Q₅, rfl, hD⟩
  · exact Or.inl h
  exact Or.inr ⟨Q₅, by simp [rotInnerPath], hD⟩

end Rot

/-! ## The disc of a detached tree -/

/-- **Every part of every local tensor of a disc is a local tensor.** -/
def DLoc (d : Disc Letter (Piece P)) : Prop := ∀ Q l s, LamIn d Q l s → PartsLocal l

section Det

variable {Cat ws}

theorem dLoc_crossWrap (s : Bool) (ps : List (ℕ × Bool)) {D : Disc Letter (Piece P)} (h : DLoc D) :
    DLoc (crossWrap Cat ws s ps D) := by
  intro Q l t hl
  simp only [crossWrap] at hl
  rcases hl with _ | _ | _ | ⟨hl⟩
  exact h _ _ _ hl

theorem dLoc_crossWraps (s : Bool) : ∀ (rs : List (ℕ × Bool)) {D : Disc Letter (Piece P)}, DLoc D →
    DLoc (crossWraps Cat ws s rs D)
  | [], _, h => by simpa [crossWraps] using h
  | r :: rs, D, h => by
      simp only [crossWraps, List.foldr_cons]
      exact dLoc_crossWrap s _ (by simpa [crossWraps] using dLoc_crossWraps s rs h)

theorem dLoc_readDisc0 (s : Bool) (k p : ℕ) (e : CExpr P.R.signature) : DLoc (readDisc0 Cat ws s k p e) := by
  intro Q l t hl
  simp only [readDisc0] at hl
  rcases hl with _ | _ | ⟨hb⟩
  · intro a ha; simp [Term.parts] at ha; subst ha; rfl
  · rcases hb with _ | _ | ⟨hb⟩
    cases hb

theorem dLoc_eqDisc (s : Bool) (dup : CExpr P.R.signature) {Dr Dt : Disc Letter (Piece P)} (hr : DLoc Dr)
    (ht : DLoc Dt) : DLoc (eqDisc Cat ws s dup Dr Dt) := by
  intro Q l t hl
  simp only [eqDisc] at hl
  rcases hl with _ | _ | ⟨hb⟩
  · intro a ha; simp [Term.parts] at ha; subst ha; rfl
  · rcases hb with ⟨hd⟩ | ⟨hb⟩
    · exact hr _ _ _ hd
    · rcases hb with ⟨hd⟩ | ⟨hb⟩
      · exact ht _ _ _ hd
      · cases hb

variable (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)

theorem dLoc_detRead (i : ℕ) (s : Bool) (k : ℕ) : ∀ (d p j : ℕ) (G : List ℕ) {D : Disc Letter (Piece P)},
    detRead Cat ws leg i s k d p j G = some D → DLoc D
  | 0, p, j, G, D, h => by
      simp only [detRead, Option.map_eq_some_iff] at h
      obtain ⟨e, -, rfl⟩ := h
      exact dLoc_readDisc0 s k p e
  | d + 1, p, j, G, D, h => by
      simp only [detRead, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨xz, -, D', hD', rfl⟩ := h
      exact dLoc_crossWraps s _ (dLoc_detRead i s k d _ j _ hD')

mutual
theorem dLoc_detTree (i : ℕ) (s : Bool) : ∀ (t : RTree) (j : ℕ) (G : List ℕ) {v : Disc Letter (Piece P) × ℕ},
    detTree Cat ws leg i s t j G = some v → DLoc v.1
  | .equality cs, j, G, v, h => by
      simp only [detTree] at h
      exact dLoc_detForest i s cs j G h
  | .crossing _ p inv c, j, G, v, h => by
      simp only [detTree, Option.map_eq_some_iff] at h
      obtain ⟨dc, hdc, rfl⟩ := h
      exact dLoc_crossWraps s _ (dLoc_detTree i s c j _ hdc)
  | .readout _ k p d, j, G, v, h => by
      simp only [detTree, Option.map_eq_some_iff] at h
      obtain ⟨D, hD, rfl⟩ := h
      exact dLoc_detRead leg i s k d p j G hD
  | .corner _, _, _, _, h => by simp [detTree] at h

theorem dLoc_detForest (i : ℕ) (s : Bool) : ∀ (cs : RForest) (j : ℕ) (G : List ℕ) {v : Disc Letter (Piece P) × ℕ},
    detForest Cat ws leg i s cs j G = some v → DLoc v.1
  | .nil, _, _, _, h => by simp [detForest] at h
  | .cons t .nil, j, G, v, h => by
      simp only [detForest] at h
      exact dLoc_detTree i s t j G h
  | .cons t (.cons t' rest), j, G, v, h => by
      simp only [detForest, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨dup, -, tj, htj, rj, hrj, rfl⟩ := h
      exact dLoc_eqDisc s dup (dLoc_detForest i s (.cons t' rest) _ G hrj) (dLoc_detTree i s t _ _ htj)
end

/-- **Every part of a local tensor of the disc of a detached tree is a local tensor.** -/
theorem dLoc_detachedDisc (i : ℕ) (m : Letter) (t : RTree) (G : List ℕ) {Δ : Disc Letter (Piece P)}
    (h : detachedDisc Cat ws leg i m t G = some Δ) : DLoc Δ := by
  simp only [detachedDisc, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨incl, -, one, -, dt, hdt, two, -, rfl⟩ := h
  intro Q l s hl
  rcases hl with _ | _ | ⟨hb⟩
  · intro a ha; simp [Term.parts] at ha; subst ha; rfl
  · rcases hb with ⟨hd⟩ | ⟨hb⟩
    · exact dLoc_detTree leg i _ t 2 G hdt _ _ _ hd
    · cases hb

end Det

end SymPlGH.Paper.Section14Composite
