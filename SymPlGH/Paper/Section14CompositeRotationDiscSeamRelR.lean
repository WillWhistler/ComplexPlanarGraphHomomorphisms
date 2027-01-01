module

public import SymPlGH.Paper.Section14CompositeRotationDiscSeamNodes
public import SymPlGH.Paper.Section14CompositeSeamRel2

@[expose] public section

/-!
# The seams with their node, counters and wire (Section 14.10, Lemma 14.43)

The local tensors of the seams are of a precise form (`SeamPieceR`): at a node `i` that is a map of a rotated form
(`rotAt i`), the inclusion of a wire spelled `(M, true)` into the colour wires `A^∨ A` of a side, at the counter `0` or
`1`, or its adjoint, at the counter `2` or `3`; the two local tensors in their ports of a seam face the same way beside
the identity of the same word (`SeamPairR`); every seam lies directly over a wrap (C2) of the disc without the seams. The discs with the seams are related to the discs with seams of this form
(`SeamRelPR`, `rotMapDisc'_relR`, `discAt'_relR`); the relation implies the ones with a condition on each local tensor
(`SeamRelPR.toR`, `SeamRelPR.toP`, `SeamRel.mono`).
-/

set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record

/-! ## A weaker condition on the seams -/

section Mono

variable {W A : Type} {K : Kinds W A} {Q Q' : Term W A → Prop}

mutual
theorem SeamRel.mono (hQ : ∀ l, Q l → Q' l) {d' d : Disc W A} : SeamRel K Q d' d → SeamRel K Q' d' d
  | .local p lam hb => .local p lam (BodyRel.mono hQ hb)
  | .wrap p X chi hd => .wrap p X chi (SeamRel.mono hQ hd)
  | .bend X => .bend X
  | .pairing L Y R pp hd => .pairing L Y R pp (SeamRel.mono hQ hd)
  | .bendFront p X hd => .bendFront p X (SeamRel.mono hQ hd)
  | .seam p p₁ l₁ l₂ hd hl => .seam p p₁ l₁ l₂ (SeamRel.mono hQ hd)
      ⟨hl.1, hl.2.1, hl.2.2.1, hl.2.2.2.1, hl.2.2.2.2.1, hl.2.2.2.2.2.1, hl.2.2.2.2.2.2.1, hl.2.2.2.2.2.2.2.1,
        hl.2.2.2.2.2.2.2.2.1, hl.2.2.2.2.2.2.2.2.2.1, hl.2.2.2.2.2.2.2.2.2.2.1, hQ _ hl.2.2.2.2.2.2.2.2.2.2.2.1,
        hQ _ hl.2.2.2.2.2.2.2.2.2.2.2.2⟩

theorem BodyRel.mono (hQ : ∀ l, Q l → Q' l) {b' b : Body W A} : BodyRel K Q b' b → BodyRel K Q' b' b
  | .nil => .nil
  | .disc hd r => .disc (SeamRel.mono hQ hd) (BodyRel.mono hQ r)
  | .leg w r => .leg w (BodyRel.mono hQ r)
end

end Mono

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram) (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
  (rotAt : ℕ → Prop)

/-- **A local tensor of a seam, with its node, counter and wire**: at a node `i` with `rotAt i`, the inclusion of a wire
spelled `(M, true)` into the colour wires of a side, at the counter `0` or `1`, or its adjoint, at the counter `2` or
`3`, with its legs, the coupon between the listed words. -/
def SeamPieceR (a : Piece P) : Prop :=
  ∃ (i : ℕ) (kk : Fin P.R.signature.coupons) (s : Bool) (M : ℕ), rotAt i ∧ (M, true) ∈ Cat.letters ∧
    ((∃ j, (j = 0 ∨ j = 1) ∧
        a = ⟨.local, Cat.wrapOcc ws (leg i j) kk [(M, true)] (colourPair Cat s), [(M, true)], colourPair Cat s⟩ ∧
        P.R.signature.input kk = [(M, true)].map P.X.letterOf ∧
        P.R.signature.output kk = (colourPair Cat s).map P.X.letterOf) ∨
      (∃ j, (j = 2 ∨ j = 3) ∧
        a = ⟨.local, Cat.wrapOcc ws (leg i j) kk (colourPair Cat s) [(M, true)], colourPair Cat s, [(M, true)]⟩ ∧
        P.R.signature.input kk = (colourPair Cat s).map P.X.letterOf ∧
        P.R.signature.output kk = [(M, true)].map P.X.letterOf))

/-- **A local tensor in its port of a seam, with its node, counter and wire**. -/
def SeamTermR (l : Term Letter (Piece P)) : Prop :=
  ∃ (w : Word) (a : Piece P), (l = .tensor (.ident w) (.atom a) ∨ l = .tensor (.atom a) (.ident w)) ∧
    Cat.Listed w ∧ SeamPieceR Cat ws leg rotAt a

/-- **The two local tensors in their ports of a seam**: local tensors of a seam with their node, counter and wire, facing
the same way beside the identity of the same listed word. -/
def SeamPairR (l₁ l₂ : Term Letter (Piece P)) : Prop :=
  ∃ (w : Word) (a₁ a₂ : Piece P), Cat.Listed w ∧ SeamPieceR Cat ws leg rotAt a₁ ∧ SeamPieceR Cat ws leg rotAt a₂ ∧
    ((l₁ = .tensor (.atom a₁) (.ident w) ∧ l₂ = .tensor (.atom a₂) (.ident w)) ∨
      (l₁ = .tensor (.ident w) (.atom a₁) ∧ l₂ = .tensor (.ident w) (.atom a₂)))

/-- The discs with seams inserted, the two local tensors of each seam being those of `SeamPairR`. -/
abbrev SeamRelPR : Disc Letter (Piece P) → Disc Letter (Piece P) → Prop :=
  SeamRel2 (plusKinds Cat ws) (SeamPairR Cat ws leg rotAt)

variable {Cat ws leg rotAt}

theorem SeamPieceR.toP {a : Piece P} (h : SeamPieceR Cat ws leg rotAt a) : SeamPiece Cat ws leg a := by
  obtain ⟨i, kk, s, M, -, hM, ⟨j, -, rfl, hu, hv⟩ | ⟨j, -, rfl, hu, hv⟩⟩ := h
  · exact ⟨i, j, kk, _, _, rfl, hu, hv, by simp [PlusCatalogue.Listed, hM], colourPair_listed Cat s⟩
  · exact ⟨i, j, kk, _, _, rfl, hu, hv, colourPair_listed Cat s, by simp [PlusCatalogue.Listed, hM]⟩

theorem SeamTermR.toP {l : Term Letter (Piece P)} (h : SeamTermR Cat ws leg rotAt l) : SeamTerm Cat ws leg l := by
  obtain ⟨w, a, hl, hw, ha⟩ := h
  exact ⟨w, a, hl, hw, ha.toP⟩

theorem SeamPairR.terms {l₁ l₂ : Term Letter (Piece P)} (h : SeamPairR Cat ws leg rotAt l₁ l₂) :
    SeamTermR Cat ws leg rotAt l₁ ∧ SeamTermR Cat ws leg rotAt l₂ := by
  obtain ⟨w, a₁, a₂, hw, h1, h2, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
  · exact ⟨⟨w, a₁, Or.inr rfl, hw, h1⟩, ⟨w, a₂, Or.inr rfl, hw, h2⟩⟩
  · exact ⟨⟨w, a₁, Or.inl rfl, hw, h1⟩, ⟨w, a₂, Or.inl rfl, hw, h2⟩⟩

/-- The relation with the seams of the precise form gives the relation with the local tensors of `SeamTermR`. -/
theorem SeamRelPR.toR {d' d : Disc Letter (Piece P)} (h : SeamRelPR Cat ws leg rotAt d' d) :
    SeamRel (plusKinds Cat ws) (SeamTermR Cat ws leg rotAt) d' d :=
  SeamRel2.toRel (fun _ _ hl => SeamPairR.terms hl) h

theorem SeamRelPR.toP {d' d : Disc Letter (Piece P)} (h : SeamRelPR Cat ws leg rotAt d' d) : SeamRelP Cat ws leg d' d :=
  SeamRel.mono (fun _ hl => SeamTermR.toP hl) h.toR

/-! ## The seams found have their node, counters and wire -/

variable (Cat ws leg rotAt)

/-- **The inclusion and the adjoint at a seam of the side `s` are right, with their node and counters.** -/
def SideSeamOKR (s : Bool) (sp : RotSide P) : Prop :=
  sp.side = s ∧ SeamPieceR Cat ws leg rotAt sp.incl ∧ SeamPieceR Cat ws leg rotAt sp.adj ∧
    sp.adj.src = colourPair Cat s ∧ sp.incl.tgt = colourPair Cat s ∧ sp.adj.tgt = sp.incl.src ∧
    sp.incl.kind = .local ∧ sp.adj.kind = .local

variable (cands : Bool → List Letter)

theorem seamAt_okR {i ji ja : ℕ} (hi : rotAt i) (hji : ji = 0 ∨ ji = 1) (hja : ja = 2 ∨ ja = 3) {s : Bool} {M : ℕ}
    {sp : RotSide P} (h : seamAt Cat ws leg cands i ji ja s M = some sp) : SideSeamOKR Cat ws leg rotAt s sp := by
  unfold seamAt at h
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨c, hc, a, ha, e, he, rfl⟩ := h
  have hw := (seamWire_spec Cat hc).1
  obtain ⟨kA, hkA⟩ := Option.isSome_iff_exists.mp hw.2.2
  obtain ⟨kI, hkI⟩ := Option.isSome_iff_exists.mp hw.2.1
  simp only [PlusCatalogue.occAt, hkA, hkI, Option.map_some, Option.some.injEq] at ha he
  subst ha he
  have wI := Cat.inclusion_words s c kI hkI
  have wA := Cat.inclusionAdj_words s c kA hkA
  have hM : (M, true) ∈ Cat.letters := Cat.wl_listed c _ (by rw [hw.1]; exact List.mem_singleton_self _)
  rw [hw.1] at wI wA ⊢
  refine ⟨rfl, ⟨i, kI, s, M, hi, hM, Or.inl ⟨ji, hji, rfl, wI.1, by rw [wI.2]; simp [colourPair,
      PlusCatalogue.colourLetter]⟩⟩,
    ⟨i, kA, s, M, hi, hM, Or.inr ⟨ja, hja, rfl, by rw [wA.1]; simp [colourPair, PlusCatalogue.colourLetter], wA.2⟩⟩,
    rfl, rfl, rfl, rfl, rfl⟩

/-- **A pair of seams of the two sides is right, with their node and counters.** -/
def PairOKR (oR oL : Option (RotSide P)) (x : Option (RotSide P) × Option (RotSide P)) : Prop :=
  (∀ sp', x.1 = some sp' → ∃ sp, oR = some sp ∧ SideSeamOKR Cat ws leg rotAt sp.side sp') ∧
    ∀ sp', x.2 = some sp' → ∃ sp, oL = some sp ∧ SideSeamOKR Cat ws leg rotAt sp.side sp'

theorem seamSide_okR {i ji ja m : ℕ} (hi : rotAt i) (hji : ji = 0 ∨ ji = 1) (hja : ja = 2 ∨ ja = 3)
    {D : List (ℕ × Bool)} {o : Option (RotSide P)} {x : Option (RotSide P)}
    (h : seamSide Cat ws leg cands i ji ja m D o = some x) :
    ∀ sp', x = some sp' → ∃ sp, o = some sp ∧ SideSeamOKR Cat ws leg rotAt sp.side sp' := by
  intro sp' hx
  subst hx
  cases o with
  | none => simp [seamSide] at h
  | some sp =>
      simp only [seamSide, Option.map_eq_some_iff] at h
      obtain ⟨sp'', h1, h2⟩ := h
      cases h2
      exact ⟨sp, rfl, seamAt_okR Cat ws leg rotAt cands hi hji hja h1⟩

theorem seamsOf_okR {i : ℕ} (hi : rotAt i) {oR oL : Option (RotSide P)} {D : List (ℕ × Bool)} :
    ∀ (m k : ℕ) {ss : List (Option (RotSide P) × Option (RotSide P))},
      seamsOf Cat ws leg cands i oR oL D m k = some ss → ∀ x ∈ ss, PairOKR Cat ws leg rotAt oR oL x
  | _, 0, ss, h, x, hx => by simp only [seamsOf, Option.some.injEq] at h; subst h; simp at hx
  | m, k + 1, ss, h, x, hx => by
      simp only [seamsOf, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨sR, hR, sL, hL, ss', hss, rfl⟩ := h
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨seamSide_okR Cat ws leg rotAt cands hi (Or.inl rfl) (Or.inr rfl) hR,
          seamSide_okR Cat ws leg rotAt cands hi (Or.inr rfl) (Or.inl rfl) hL⟩
      · exact seamsOf_okR hi (m + 1) k hss x hx

/-! ## The seams are inserted -/

theorem seamR_relR {oR oL : Option (RotSide P)} {sR : Option (RotSide P)}
    (hok : ∀ sp', sR = some sp' → ∃ sp, oR = some sp ∧ SideSeamOKR Cat ws leg rotAt sp.side sp')
    {X' X : Disc Letter (Piece P)} (hp : X'.port = rotSideColours Cat oR ++ rotSideColours Cat oL)
    (h : SeamRelPR Cat ws leg rotAt X' X) (hX : ∃ q Y chi d₀, X = Disc.wrap q Y chi d₀) :
    SeamRelPR Cat ws leg rotAt (seamAdjR Cat oL sR (seamInclR Cat oL sR X')) X ∧
      (seamAdjR Cat oL sR (seamInclR Cat oL sR X')).port = rotSideColours Cat oR ++ rotSideColours Cat oL := by
  cases sR with
  | none => exact ⟨h, hp⟩
  | some sp' =>
      obtain ⟨sp, rfl, hs, hI, hA, hAs, hIt, hAt, hIk, hAk⟩ := hok sp' rfl
      have hcL := rotSideColours_listed_seam Cat oL
      refine ⟨.seam _ (sp'.incl.src ++ rotSideColours Cat oL) _ _ h
        ⟨.tensor (.atom _ hAk) (.ident _), ⟨trivial, trivial⟩, ?_, ?_, by simp [Term.atoms],
          .tensor (.atom _ hIk) (.ident _), ⟨trivial, trivial⟩, rfl, ?_, by simp [Term.atoms], ?_,
          ⟨_, _, _, hcL, hA, hI, Or.inl ⟨rfl, rfl⟩⟩⟩ hX, ?_⟩
      · simp only [Term.src, plusKinds]; rw [hAs, hs]
      · simp only [Term.tgt, plusKinds]; rw [hAt]
      · simp only [Term.tgt, plusKinds]; rw [hIt, hs]
      · rw [hp, hs]; rfl
      · simp only [seamAdjR, Disc.port, rotSideColours]; rw [hs]

theorem seamL_relR {oR oL : Option (RotSide P)} {sL : Option (RotSide P)}
    (hok : ∀ sp', sL = some sp' → ∃ sp, oL = some sp ∧ SideSeamOKR Cat ws leg rotAt sp.side sp')
    {X' X : Disc Letter (Piece P)} (hp : X'.port = rotSideColours Cat oR ++ rotSideColours Cat oL)
    (h : SeamRelPR Cat ws leg rotAt X' X) (hX : ∃ q Y chi d₀, X = Disc.wrap q Y chi d₀) :
    SeamRelPR Cat ws leg rotAt (adjL Cat oR sL (inclL Cat oR sL X')) X ∧
      (adjL Cat oR sL (inclL Cat oR sL X')).port = rotSideColours Cat oR ++ rotSideColours Cat oL := by
  cases sL with
  | none => exact ⟨h, hp⟩
  | some sp' =>
      obtain ⟨sp, rfl, hs, hI, hA, hAs, hIt, hAt, hIk, hAk⟩ := hok sp' rfl
      have hcR := rotSideColours_listed_seam Cat oR
      refine ⟨.seam _ (rotSideColours Cat oR ++ sp'.incl.src) _ _ h
        ⟨.tensor (.ident _) (.atom _ hAk), ⟨trivial, trivial⟩, ?_, ?_, by simp [Term.atoms],
          .tensor (.ident _) (.atom _ hIk), ⟨trivial, trivial⟩, rfl, ?_, by simp [Term.atoms], ?_,
          ⟨_, _, _, hcR, hA, hI, Or.inr ⟨rfl, rfl⟩⟩⟩ hX, ?_⟩
      · simp only [Term.src, plusKinds]; rw [hAs, hs]
      · simp only [Term.tgt, plusKinds]; rw [hAt]
      · simp only [Term.tgt, plusKinds]; rw [hIt, hs]
      · rw [hp, hs]; rfl
      · simp only [adjL, Disc.port, rotSideColours]; rw [hs]

theorem seamDisc_relR {oR oL : Option (RotSide P)} {x : Option (RotSide P) × Option (RotSide P)}
    (hok : PairOKR Cat ws leg rotAt oR oL x) {X' X : Disc Letter (Piece P)}
    (hp : X'.port = rotSideColours Cat oR ++ rotSideColours Cat oL) (h : SeamRelPR Cat ws leg rotAt X' X)
    (hX : ∃ q Y chi d₀, X = Disc.wrap q Y chi d₀) :
    SeamRelPR Cat ws leg rotAt (seamDisc Cat oR oL x X') X := by
  obtain ⟨h1, h2⟩ := seamR_relR Cat ws leg rotAt hok.1 hp h hX
  exact (seamL_relR Cat ws leg rotAt hok.2 h2 h1 hX).1

theorem rotWraps'_relR (oR oL : Option (RotSide P)) {Δ' Δ : Disc Letter (Piece P)}
    (h : SeamRelPR Cat ws leg rotAt Δ' Δ) :
    ∀ (D : List (ℕ × Bool)) (ss : List (Option (RotSide P) × Option (RotSide P))),
      (∀ x ∈ ss, PairOKR Cat ws leg rotAt oR oL x) →
      SeamRelPR Cat ws leg rotAt (rotWraps' Cat ws oR oL ss D Δ') (rotWraps Cat ws oR oL D Δ)
  | [], _, _ => h
  | [q], _, _ => .wrap _ _ _ h
  | q :: q' :: rest, ss, hss => by
      have hhead : PairOKR Cat ws leg rotAt oR oL (ss.headD (none, none)) := by
        cases ss with
        | nil => exact ⟨fun _ h => (by simp at h), fun _ h => (by simp at h)⟩
        | cons x _ => exact hss x List.mem_cons_self
      have htail : ∀ x ∈ ss.tail, PairOKR Cat ws leg rotAt oR oL x := fun x hx => hss x (List.mem_of_mem_tail hx)
      show SeamRelPR Cat ws leg rotAt (rotWrap Cat ws oR oL q _) (.wrap _ _ _ (rotWraps Cat ws oR oL (q' :: rest) Δ))
      exact .wrap _ _ _ (seamDisc_relR Cat ws leg rotAt hhead (rotWraps'_port Cat ws oR oL _ q' rest Δ')
        (rotWraps'_relR oR oL h (q' :: rest) ss.tail htail) ⟨_, _, _, _, rfl⟩)

theorem local_relR {p : Word} {lam : Option (Term Letter (Piece P))} {X' X : Disc Letter (Piece P)}
    (h : SeamRelPR Cat ws leg rotAt X' X) :
    SeamRelPR Cat ws leg rotAt (.local p lam (.disc X' .nil)) (.local p lam (.disc X .nil)) :=
  .local _ _ (.disc h .nil)

theorem rotDisc'_relR (oR oL : Option (RotSide P)) {ss : List (Option (RotSide P) × Option (RotSide P))}
    (hss : ∀ x ∈ ss, PairOKR Cat ws leg rotAt oR oL x) (c₁ c₂ : List Item) {dJ' dJ : Disc Letter (Piece P)}
    (h : SeamRelPR Cat ws leg rotAt dJ' dJ) :
    SeamRelPR Cat ws leg rotAt (rotDisc' Cat ws oR oL ss c₁ c₂ dJ') (rotDisc Cat ws oR oL c₁ c₂ dJ) := by
  have hA : SeamRelPR Cat ws leg rotAt (adjR Cat oR oL dJ') (adjR Cat oR oL dJ) := by
    cases oR with
    | none => exact h
    | some _ => exact local_relR Cat ws leg rotAt h
  have hB : SeamRelPR Cat ws leg rotAt (adjL Cat oR oL (adjR Cat oR oL dJ')) (adjL Cat oR oL (adjR Cat oR oL dJ)) := by
    cases oL with
    | none => exact hA
    | some _ => exact local_relR Cat ws leg rotAt hA
  have hC := rotWraps'_relR Cat ws leg rotAt oR oL hB (rotPorts Cat ws c₁) ss hss
  have hD : SeamRelPR Cat ws leg rotAt
      (inclL Cat oR oL (rotWraps' Cat ws oR oL ss (rotPorts Cat ws c₁) (adjL Cat oR oL (adjR Cat oR oL dJ'))))
      (inclL Cat oR oL (rotWraps Cat ws oR oL (rotPorts Cat ws c₁) (adjL Cat oR oL (adjR Cat oR oL dJ)))) := by
    cases oL with
    | none => exact hC
    | some _ => exact local_relR Cat ws leg rotAt hC
  have hE : SeamRelPR Cat ws leg rotAt
      (inclR oR oL (inclL Cat oR oL (rotWraps' Cat ws oR oL ss (rotPorts Cat ws c₁)
        (adjL Cat oR oL (adjR Cat oR oL dJ')))))
      (inclR oR oL (inclL Cat oR oL (rotWraps Cat ws oR oL (rotPorts Cat ws c₁)
        (adjL Cat oR oL (adjR Cat oR oL dJ))))) := by
    cases oR with
    | none => exact hD
    | some _ => exact local_relR Cat ws leg rotAt hD
  exact .pairing _ _ _ _ hE

/-- **The disc of a rotated form with the seams at a node `i` with `rotAt i` has the seams, with their node, counters
and wire, inserted into the disc**, where the wires of the seams exist. -/
theorem rotMapDisc'_relR (hS : SeamWiresExist Cat ws cands) (K : RecordKit)
    (legs : ℕ → Option (List Item × List Item)) {dJ' dJ : Option (Disc Letter (Piece P))}
    (h : Option.Rel (SeamRelPR Cat ws leg rotAt) dJ' dJ) (i tR tL j k : ℕ) (hi : rotAt i) :
    Option.Rel (SeamRelPR Cat ws leg rotAt) (rotMapDisc' Cat ws leg cands K legs dJ' i tR tL j k)
      (rotMapDisc Cat ws leg K legs dJ i tR tL j k) := by
  cases h with
  | none => exact .none
  | some hd =>
      rename_i d' d
      unfold rotMapDisc' rotMapDisc
      rcases legs tR with _ | lR <;> rcases legs tL with _ | lL <;> rcases legs j with _ | lJ <;>
        try exact .none
      dsimp only
      rcases splitItems ws k lJ.2 with _ | cJ <;>
        rcases splitItems ws ((itemsWord ws lR.1).length - k) lR.1 with _ | cR <;>
        rcases splitItems ws ((itemsWord ws lL.1).length - k) lL.1 with _ | cL <;>
        rcases splitItems ws k lL.2 with _ | cLt <;> rcases splitItems ws k lR.2 with _ | cRt <;>
        try exact .none
      dsimp only
      split_ifs
      · rcases g1 : rotSidePieces Cat ws leg K i 0 3 (WordNode.dualWord (Cat.pws ws (Cat.ports ws cJ.1)))
            (itemsWord ws cR.1) (itemsWord ws cRt.2) with _ | oR <;>
          rcases g2 : rotSidePieces Cat ws leg K i 1 2 (WordNode.dualWord (Cat.pws ws (Cat.ports ws cJ.1)))
            (itemsWord ws cL.1) (itemsWord ws cLt.2) with _ | oL <;> try exact .none
        dsimp only
        obtain ⟨ss, hss⟩ := Option.isSome_iff_exists.mp (seamsOf_isSome Cat ws leg cands hS
          (rotSidePieces_spec Cat ws leg g1) (rotSidePieces_spec Cat ws leg g2) (rotPorts Cat ws cJ.1) 1
          ((rotPorts Cat ws cJ.1).length - 1))
        rw [hss]
        exact .some (rotDisc'_relR Cat ws leg rotAt oR oL (seamsOf_okR Cat ws leg rotAt cands hi _ _ hss) _ _ hd)
      · exact .none

/-! ## The family -/

/-- **The parts of a node related with seams of the precise form.** -/
def NodeRelR (np' np : NodeParts P) : Prop :=
  Option.Rel (SeamRelPR Cat ws leg rotAt) np'.disc np.disc ∧
    Option.Rel (BodyRel2 (plusKinds Cat ws) (SeamPairR Cat ws leg rotAt)) np'.body np.body ∧ np'.port = np.port

variable {Cat ws leg rotAt}

theorem nodeRelR_discParts {Δ' Δ : Disc Letter (Piece P)} (h : SeamRelPR Cat ws leg rotAt Δ' Δ) :
    NodeRelR Cat ws leg rotAt (discParts Δ') (discParts Δ) :=
  ⟨.some h, .some (.disc h .nil), rfl⟩

theorem nodeRelR_none : NodeRelR Cat ws leg rotAt (⟨none, none, none⟩ : NodeParts P) ⟨none, none, none⟩ :=
  ⟨.none, .none, rfl⟩

theorem nodeRelR_refl (np : NodeParts P) : NodeRelR Cat ws leg rotAt np np := by
  refine ⟨?_, ?_, rfl⟩
  · cases np.disc with
    | none => exact .none
    | some d => exact .some (SeamRel2.refl d)
  · cases np.body with
    | none => exact .none
    | some b => exact .some (BodyRel2.refl b)

theorem wrapItems_relR : ∀ {Δ' Δ : Disc Letter (Piece P)} (items : List Item), SeamRelPR Cat ws leg rotAt Δ' Δ →
    SeamRelPR Cat ws leg rotAt (wrapItems Cat ws Δ' items) (wrapItems Cat ws Δ items)
  | _, _, [], h => h
  | _, _, _ :: rest, h => wrapItems_relR rest (.wrap _ _ _ h)

theorem compParts_relR {na' na nm' nm : NodeParts P} (ha : NodeRelR Cat ws leg rotAt na' na)
    (hm : NodeRelR Cat ws leg rotAt nm' nm) :
    NodeRelR Cat ws leg rotAt (compParts Cat ws na' nm') (compParts Cat ws na nm) := by
  unfold compParts
  rw [ha.2.2]
  obtain ⟨-, hb, -⟩ := hm
  cases hp : na.port with
  | none => exact nodeRelR_none
  | some l =>
      rcases orel_elim hb with ⟨h1, h2⟩ | ⟨b', b, h1, h2, hb⟩
      · simp only [h1, h2]; exact nodeRelR_none
      · simp only [h1, h2]
        split_ifs
        · exact nodeRelR_discParts (.local _ _ hb)
        · exact nodeRelR_none

theorem regroupParts_relR {na' na nb' nb : NodeParts P} (ha : NodeRelR Cat ws leg rotAt na' na)
    (hb : NodeRelR Cat ws leg rotAt nb' nb) (T : Option (List Item)) :
    NodeRelR Cat ws leg rotAt (regroupParts Cat ws na' nb' T) (regroupParts Cat ws na nb T) := by
  have hc := compParts_relR ha hb
  unfold regroupParts
  rw [hb.2.2]
  obtain ⟨hd, -, -⟩ := ha
  rcases orel_elim hd with ⟨h1, h2⟩ | ⟨Δ', Δ, h1, h2, hd⟩
  · simp only [h1, h2]; exact hc
  · simp only [h1, h2]
    cases nb.port with
      | none => exact hc
      | some t =>
          cases T with
          | none => exact hc
          | some T =>
              dsimp only
              have hg : GapsOK Cat ws Δ' T ↔ GapsOK Cat ws Δ T :=
                forall_congr' fun c₁ => forall_congr' fun c₂ => imp_congr_right fun _ =>
                  SeamRel2.placeable_iff hd _
              split_ifs with h1 h2 h2
              · exact nodeRelR_discParts hd
              · exact absurd ⟨h1.1, hg.1 h1.2⟩ h2
              · exact absurd ⟨h2.1, hg.2 h2.2⟩ h1
              · exact hc

theorem nodeParts_relR' (K : RecordKit) (legs : ℕ → Option (List Item × List Item)) (G : List ℕ)
    {env' env : ℕ → NodeParts P} (h : ∀ j, NodeRelR Cat ws leg rotAt (env' j) (env j)) (i : ℕ) (e : ENode)
    (he : ∀ tR tL j k, e ≠ .rotMap tR tL j k) :
    NodeRelR Cat ws leg rotAt (nodeParts Cat ws leg K legs G env' i e) (nodeParts Cat ws leg K legs G env i e) := by
  cases e with
  | rotMap tR tL j k => exact absurd rfl (he tR tL j k)
  | fixed t s g => exact nodeRelR_refl _
  | fixedMap t s g => exact nodeRelR_refl _
  | cup p => exact nodeRelR_refl _
  | ident p => exact nodeRelR_refl _
  | transport p w inv => exact nodeRelR_refl _
  | detached t w => exact nodeRelR_refl _
  | juxt a b =>
      refine ⟨orel_bind2 (h a).1 (h b).1 fun a' a b' b ha hb => ?_, orel_bind2 (h a).2.1 (h b).2.1
        fun a' a b' b ha hb => BodyRel2.append ha hb, rfl⟩
      rw [SeamRel2.port ha, SeamRel2.port hb]
      exact .local _ _ (.disc ha (.disc hb .nil))
  | mtensor a b =>
      refine ⟨orel_bind2 (h a).1 (h b).1 fun a' a b' b ha hb => ?_, orel_bind2 (h a).2.1 (h b).2.1
        fun a' a b' b ha hb => BodyRel2.append ha hb, ?_⟩
      · rw [SeamRel2.port ha, SeamRel2.port hb]
        exact .local _ _ (.disc ha (.disc hb .nil))
      · simp only [nodeParts, (h a).2.2, (h b).2.2]
  | placeCup p a n =>
      simp only [nodeParts]
      cases (legs a).bind fun la => splitItems ws n la.2 with
      | none => exact nodeRelR_none
      | some c =>
          refine ⟨orel_map (h a).1 fun _ _ hd => SeamRel2.insertCups hd _ _,
            orel_map (h a).1 fun _ _ hd => .disc (SeamRel2.insertCups hd _ _) .nil, ?_⟩
          simp only [(h a).2.2]
  | rotate a k =>
      simp only [nodeParts]
      rcases orel_elim (h a).1 with ⟨h1, h2⟩ | ⟨Δ', Δ, h1, h2, hd⟩
      · simp only [h1, h2]; exact nodeRelR_none
      · simp only [h1, h2]
        cases (legs a).bind fun la => splitItems ws k la.2 with
        | none => exact nodeRelR_none
        | some c => exact nodeRelR_discParts (.pairing _ _ _ _ (wrapItems_relR _ hd))
  | close a n p =>
      simp only [nodeParts]
      rcases orel_elim (h a).1 with ⟨h1, h2⟩ | ⟨Δ', Δ, h1, h2, hd⟩
      · simp only [h1, h2]; exact nodeRelR_none
      · simp only [h1, h2]
        cases (legs a).bind fun la => (splitItems ws n la.2).bind fun c =>
            (splitItems ws (2 * (ws.word p).length) c.2).map fun d => (c, d) with
        | none => exact nodeRelR_none
        | some cd => exact nodeRelR_discParts (.pairing _ _ _ _ hd)
  | apply m a => exact compParts_relR (h a) (h m)
  | mcomp a b => exact regroupParts_relR (h a) (h b) _
  | scalar c a => exact h a
  | bend a n =>
      simp only [nodeParts]
      rcases orel_elim (h a).1 with ⟨h1, h2⟩ | ⟨Δ', Δ, h1, h2, hd⟩
      · simp only [h1, h2]; exact nodeRelR_none
      · simp only [h1, h2]
        cases (legs a).bind fun la => splitItems ws n la.1 with
        | none => exact nodeRelR_none
        | some c => exact nodeRelR_discParts (.local _ _ (.leg _ (.disc hd .nil)))

/-- **The parts of a node keep the relation with seams of the precise form**, a map of a rotated form being at a node
with `rotAt`. -/
theorem nodeParts_relR (K : RecordKit) (legs : ℕ → Option (List Item × List Item)) (G : List ℕ)
    (rmd : Option (Disc Letter (Piece P)) → ℕ → ℕ → ℕ → ℕ → ℕ → Option (Disc Letter (Piece P)))
    (hrmd : ∀ dJ' dJ, Option.Rel (SeamRelPR Cat ws leg rotAt) dJ' dJ → ∀ i tR tL j k, rotAt i →
      Option.Rel (SeamRelPR Cat ws leg rotAt) (rmd dJ' i tR tL j k) (rotMapDisc Cat ws leg K legs dJ i tR tL j k))
    {env' env : ℕ → NodeParts P} (h : ∀ j, NodeRelR Cat ws leg rotAt (env' j) (env j)) (i : ℕ) (e : ENode)
    (hi : ∀ tR tL j k, e = .rotMap tR tL j k → rotAt i) :
    NodeRelR Cat ws leg rotAt (nodePartsWith Cat ws leg K legs G rmd env' i e)
      (nodeParts Cat ws leg K legs G env i e) := by
  by_cases hr : ∀ tR tL j k, e ≠ .rotMap tR tL j k
  · rw [nodePartsWith_of_ne Cat ws leg K legs G rmd env' i e hr]
    exact nodeParts_relR' K legs G h i e hr
  simp only [not_forall, not_not] at hr
  obtain ⟨tR, tL, j, k, rfl⟩ := hr
  rw [nodePartsWith_rotMap]
  simp only [nodeParts]
  rcases orel_elim (hrmd _ _ (h j).1 i tR tL j k (hi tR tL j k rfl)) with ⟨h1, h2⟩ | ⟨Δ', Δ, h1, h2, hd⟩
  · simp only [h1, h2]; exact nodeRelR_none
  · simp only [h1, h2]; exact nodeRelR_discParts hd

theorem partsFromWith_relR (K : RecordKit) (legs : ℕ → Option (List Item × List Item)) (G : List ℕ)
    (rmd : Option (Disc Letter (Piece P)) → ℕ → ℕ → ℕ → ℕ → ℕ → Option (Disc Letter (Piece P)))
    (hrmd : ∀ dJ' dJ, Option.Rel (SeamRelPR Cat ws leg rotAt) dJ' dJ → ∀ i tR tL j k, rotAt i →
      Option.Rel (SeamRelPR Cat ws leg rotAt) (rmd dJ' i tR tL j k) (rotMapDisc Cat ws leg K legs dJ i tR tL j k)) :
    ∀ (i : ℕ) {acc' acc : List (NodeParts P)} (es : List ENode),
      (∀ (n : ℕ) (e : ENode), es[n]? = some e → ∀ tR tL j k, e = .rotMap tR tL j k → rotAt (i + n)) →
      List.Forall₂ (NodeRelR Cat ws leg rotAt) acc' acc →
      List.Forall₂ (NodeRelR Cat ws leg rotAt) (partsFromWith Cat ws leg K legs G rmd i acc' es)
        (partsFrom Cat ws leg K legs G i acc es)
  | _, _, _, [], _, h => h
  | i, acc', acc, e :: rest, hes, h => by
      rw [partsFromWith, partsFrom]
      refine partsFromWith_relR K legs G rmd hrmd (i + 1) rest
        (fun n e' he' => by rw [show i + 1 + n = i + (n + 1) by omega]; exact hes (n + 1) e' he')
        (List.rel_append h (.cons ?_ .nil))
      refine nodeParts_relR K legs G rmd hrmd (fun j => ?_) i e
        (fun tR tL j k he => by simpa using hes 0 e rfl tR tL j k he)
      rcases Nat.lt_or_ge j acc.length with hj | hj
      · rw [List.getD_eq_getElem _ _ (h.length_eq ▸ hj), List.getD_eq_getElem _ _ hj]
        simpa using h.get (i := j) (h.length_eq ▸ hj) hj
      · rw [List.getD_eq_default _ _ (h.length_eq ▸ hj), List.getD_eq_default _ _ hj]
        exact nodeRelR_none

end SymPlGH.Paper.Section14Composite

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record

variable {P : PlusData} (Cat : PlusCatalogue P) (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
  (cands : Bool → List Letter)

/-- The nodes of the expressions of a record that are maps of rotated forms. -/
def Record.RotAt (r : Record) (i : ℕ) : Prop := ∃ tR tL j k, r.exprs[i]? = some (.rotMap tR tL j k)

/-- **The disc of every node with the seams has the seams, with their node (a map of a rotated form), counters and
wire, inserted into its disc**, and is defined exactly where the disc is, where the wires of the seams exist. -/
theorem discAt'_relR (K : RecordKit) (r : Record) (hS : SeamWiresExist Cat r.program cands) (i : ℕ) :
    Option.Rel (SeamRelPR Cat r.program leg (Record.RotAt r)) (Record.discAt' Cat leg cands K r i)
      (Record.discAt Cat leg K r i) := by
  have hF := partsFromWith_relR (Cat := Cat) (ws := r.program) (leg := leg) (rotAt := Record.RotAt r) K
    (r.exprLegs K) (Record.gapPlan Cat K r) (rotMapDisc' Cat r.program leg cands K (r.exprLegs K))
    (fun dJ' dJ h i tR tL j k hi =>
      rotMapDisc'_relR Cat r.program leg (Record.RotAt r) cands hS K (r.exprLegs K) h i tR tL j k hi)
    0 r.exprs (fun n e he tR tL j k hr => ⟨tR, tL, j, k, by rw [Nat.zero_add, he, hr]⟩) List.Forall₂.nil
  unfold Record.discAt' Record.discAt
  rcases Nat.lt_or_ge i (partsFrom Cat r.program leg K (r.exprLegs K) (Record.gapPlan Cat K r) 0 [] r.exprs).length
    with hi | hi
  · rw [List.getD_eq_getElem _ _ (hF.length_eq ▸ hi), List.getD_eq_getElem _ _ hi]
    simpa using (hF.get (i := i) (hF.length_eq ▸ hi) hi).1
  · rw [List.getD_eq_default _ _ (hF.length_eq ▸ hi), List.getD_eq_default _ _ hi]
    exact .none

end SymPlGH.Paper.Section14Composite
