module

public import SymPlGH.Paper.Section14CompositeRotationDiscSeam
public import SymPlGH.Paper.Section14CompositeSeamRel
public import SymPlGH.Paper.Section14RecordPlusWords

@[expose] public section

/-!
# The disc of a rotated form with the seams has the seams inserted into the disc (Section 14.10, Lemma 14.43)

The disc of the map of a rotated form with the seams (`rotDisc'`) is the disc `rotDisc` with seams inserted
(`SeamRel`): each seam of a side is the adjoint of the inclusion of a wire spelled `(M_m, true)` followed by the inclusion,
two local tensors in their ports, beside the identity of the colour wires of the other side (`SeamTerm`). Where the wires
of the seams exist (`SeamWiresExist`), the disc with the seams is defined exactly where the disc is
(`rotMapDisc'_rel`).
-/

set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram) (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)

/-- **A local tensor of a seam**: a local tensor of the catalogue with its legs, between listed words. -/
def SeamPiece (a : Piece P) : Prop :=
  ∃ (i j : ℕ) (kk : Fin P.R.signature.coupons) (u v : Word), a = ⟨.local, Cat.wrapOcc ws (leg i j) kk u v, u, v⟩ ∧
    P.R.signature.input kk = u.map P.X.letterOf ∧ P.R.signature.output kk = v.map P.X.letterOf ∧
    Cat.Listed u ∧ Cat.Listed v

/-- **A local tensor in its port of a seam**: a local tensor of a seam beside the identity of a listed word. -/
def SeamTerm (l : Term Letter (Piece P)) : Prop :=
  ∃ (w : Word) (a : Piece P), (l = .tensor (.ident w) (.atom a) ∨ l = .tensor (.atom a) (.ident w)) ∧
    Cat.Listed w ∧ SeamPiece Cat ws leg a

/-- The discs with seams inserted, the local tensors of the seams being those of `SeamTerm`. -/
abbrev SeamRelP : Disc Letter (Piece P) → Disc Letter (Piece P) → Prop :=
  SeamRel (plusKinds Cat ws) (SeamTerm Cat ws leg)

/-- **The inclusion and the adjoint at a seam of the side `s` are right**: of the side `s`, local tensors of a seam,
the adjoint from the colour wires of the side to the source of the inclusion, the inclusion back to the colour
wires. -/
def SideSeamOK (s : Bool) (sp : RotSide P) : Prop :=
  sp.side = s ∧ SeamPiece Cat ws leg sp.incl ∧ SeamPiece Cat ws leg sp.adj ∧ sp.adj.src = colourPair Cat s ∧
    sp.incl.tgt = colourPair Cat s ∧ sp.adj.tgt = sp.incl.src ∧ sp.incl.kind = .local ∧ sp.adj.kind = .local

theorem colourPair_listed (s : Bool) : Cat.Listed (colourPair Cat s) := by
  simp [colourPair]

theorem rotSideColours_listed_seam : ∀ o : Option (RotSide P), Cat.Listed (rotSideColours Cat o)
  | none => by simp [rotSideColours]
  | some sp => colourPair_listed Cat sp.side

variable (cands : Bool → List Letter)

/-- **The inclusion and the adjoint found at a seam are right.** -/
theorem seamAt_ok {i ji ja : ℕ} {s : Bool} {M : ℕ} {sp : RotSide P}
    (h : seamAt Cat ws leg cands i ji ja s M = some sp) : SideSeamOK Cat ws leg s sp := by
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
  have lc : Cat.Listed (Cat.wl c) := fun x hx => Cat.wl_listed c x hx
  refine ⟨rfl, ⟨i, ji, kI, _, _, rfl, wI.1, by rw [wI.2]; simp [colourPair, PlusCatalogue.colourLetter], lc,
      colourPair_listed Cat s⟩,
    ⟨i, ja, kA, _, _, rfl, by rw [wA.1]; simp [colourPair, PlusCatalogue.colourLetter], wA.2,
      colourPair_listed Cat s, lc⟩, rfl, rfl, rfl, rfl, rfl⟩

/-- **A pair of seams of the two sides is right**: each present seam belongs to a side that is a map `β`, and its
inclusion and adjoint are right for that side. -/
def PairOK (oR oL : Option (RotSide P)) (x : Option (RotSide P) × Option (RotSide P)) : Prop :=
  (∀ sp', x.1 = some sp' → ∃ sp, oR = some sp ∧ SideSeamOK Cat ws leg sp.side sp') ∧
    ∀ sp', x.2 = some sp' → ∃ sp, oL = some sp ∧ SideSeamOK Cat ws leg sp.side sp'

theorem seamSide_ok {i ji ja m : ℕ} {D : List (ℕ × Bool)} {o : Option (RotSide P)} {x : Option (RotSide P)}
    (h : seamSide Cat ws leg cands i ji ja m D o = some x) :
    ∀ sp', x = some sp' → ∃ sp, o = some sp ∧ SideSeamOK Cat ws leg sp.side sp' := by
  intro sp' hx
  subst hx
  cases o with
  | none => simp [seamSide] at h
  | some sp =>
      simp only [seamSide, Option.map_eq_some_iff] at h
      obtain ⟨sp'', h1, h2⟩ := h
      cases h2
      exact ⟨sp, rfl, seamAt_ok Cat ws leg cands h1⟩

/-- **The seams found are right.** -/
theorem seamsOf_ok {i : ℕ} {oR oL : Option (RotSide P)} {D : List (ℕ × Bool)} :
    ∀ (m k : ℕ) {ss : List (Option (RotSide P) × Option (RotSide P))},
      seamsOf Cat ws leg cands i oR oL D m k = some ss → ∀ x ∈ ss, PairOK Cat ws leg oR oL x
  | _, 0, ss, h, x, hx => by simp only [seamsOf, Option.some.injEq] at h; subst h; simp at hx
  | m, k + 1, ss, h, x, hx => by
      simp only [seamsOf, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨sR, hR, sL, hL, ss', hss, rfl⟩ := h
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨seamSide_ok Cat ws leg cands hR, seamSide_ok Cat ws leg cands hL⟩
      · exact seamsOf_ok (m + 1) k hss x hx

/-! ## The seams are inserted -/

theorem seamTerm_atom_ident {a : Piece P} {w : Word} (ha : SeamPiece Cat ws leg a) (hw : Cat.Listed w) :
    SeamTerm Cat ws leg (.tensor (.atom a) (.ident w)) := ⟨w, a, Or.inr rfl, hw, ha⟩

theorem seamTerm_ident_atom {a : Piece P} {w : Word} (ha : SeamPiece Cat ws leg a) (hw : Cat.Listed w) :
    SeamTerm Cat ws leg (.tensor (.ident w) (.atom a)) := ⟨w, a, Or.inl rfl, hw, ha⟩

/-- **The seam of the right side is inserted.** -/
theorem seamR_rel {oR oL : Option (RotSide P)} {sR : Option (RotSide P)}
    (hok : ∀ sp', sR = some sp' → ∃ sp, oR = some sp ∧ SideSeamOK Cat ws leg sp.side sp')
    {X' X : Disc Letter (Piece P)} (hp : X'.port = rotSideColours Cat oR ++ rotSideColours Cat oL)
    (h : SeamRelP Cat ws leg X' X) :
    SeamRelP Cat ws leg (seamAdjR Cat oL sR (seamInclR Cat oL sR X')) X ∧
      (seamAdjR Cat oL sR (seamInclR Cat oL sR X')).port = rotSideColours Cat oR ++ rotSideColours Cat oL := by
  cases sR with
  | none => exact ⟨h, hp⟩
  | some sp' =>
      obtain ⟨sp, rfl, hs, hI, hA, hAs, hIt, hAt, hIk, hAk⟩ := hok sp' rfl
      have hcL := rotSideColours_listed_seam Cat oL
      refine ⟨.seam _ (sp'.incl.src ++ rotSideColours Cat oL) _ _ h
        ⟨.tensor (.atom _ hAk) (.ident _), ⟨trivial, trivial⟩, ?_, ?_, by simp [Term.atoms],
          .tensor (.atom _ hIk) (.ident _), ⟨trivial, trivial⟩, rfl, ?_, by simp [Term.atoms], ?_,
          seamTerm_atom_ident Cat ws leg hA hcL, seamTerm_atom_ident Cat ws leg hI hcL⟩, ?_⟩
      · simp only [Term.src, plusKinds]; rw [hAs, hs]
      · simp only [Term.tgt, plusKinds]; rw [hAt]
      · simp only [Term.tgt, plusKinds]; rw [hIt, hs]
      · rw [hp, hs]; rfl
      · simp only [seamAdjR, Disc.port, rotSideColours]; rw [hs]

/-- **The seam of the left side is inserted.** -/
theorem seamL_rel {oR oL : Option (RotSide P)} {sL : Option (RotSide P)}
    (hok : ∀ sp', sL = some sp' → ∃ sp, oL = some sp ∧ SideSeamOK Cat ws leg sp.side sp')
    {X' X : Disc Letter (Piece P)} (hp : X'.port = rotSideColours Cat oR ++ rotSideColours Cat oL)
    (h : SeamRelP Cat ws leg X' X) :
    SeamRelP Cat ws leg (adjL Cat oR sL (inclL Cat oR sL X')) X ∧
      (adjL Cat oR sL (inclL Cat oR sL X')).port = rotSideColours Cat oR ++ rotSideColours Cat oL := by
  cases sL with
  | none => exact ⟨h, hp⟩
  | some sp' =>
      obtain ⟨sp, rfl, hs, hI, hA, hAs, hIt, hAt, hIk, hAk⟩ := hok sp' rfl
      have hcR := rotSideColours_listed_seam Cat oR
      refine ⟨.seam _ (rotSideColours Cat oR ++ sp'.incl.src) _ _ h
        ⟨.tensor (.ident _) (.atom _ hAk), ⟨trivial, trivial⟩, ?_, ?_, by simp [Term.atoms],
          .tensor (.ident _) (.atom _ hIk), ⟨trivial, trivial⟩, rfl, ?_, by simp [Term.atoms], ?_,
          seamTerm_ident_atom Cat ws leg hA hcR, seamTerm_ident_atom Cat ws leg hI hcR⟩, ?_⟩
      · simp only [Term.src, plusKinds]; rw [hAs, hs]
      · simp only [Term.tgt, plusKinds]; rw [hAt]
      · simp only [Term.tgt, plusKinds]; rw [hIt, hs]
      · rw [hp, hs]; rfl
      · simp only [adjL, Disc.port, rotSideColours]; rw [hs]

/-- **A seam is inserted.** -/
theorem seamDisc_rel {oR oL : Option (RotSide P)} {x : Option (RotSide P) × Option (RotSide P)}
    (hok : PairOK Cat ws leg oR oL x) {X' X : Disc Letter (Piece P)}
    (hp : X'.port = rotSideColours Cat oR ++ rotSideColours Cat oL) (h : SeamRelP Cat ws leg X' X) :
    SeamRelP Cat ws leg (seamDisc Cat oR oL x X') X := by
  obtain ⟨h1, h2⟩ := seamR_rel Cat ws leg hok.1 hp h
  exact (seamL_rel Cat ws leg hok.2 h2 h1).1

theorem rotWraps'_port (oR oL : Option (RotSide P)) (ss : List (Option (RotSide P) × Option (RotSide P)))
    (q : ℕ × Bool) (rest : List (ℕ × Bool)) (Δ : Disc Letter (Piece P)) :
    (rotWraps' Cat ws oR oL ss (q :: rest) Δ).port = rotSideColours Cat oR ++ rotSideColours Cat oL := by
  cases rest <;> rfl

/-- **The wraps with the seams have the seams inserted into the wraps.** -/
theorem rotWraps'_rel (oR oL : Option (RotSide P)) {Δ' Δ : Disc Letter (Piece P)} (h : SeamRelP Cat ws leg Δ' Δ) :
    ∀ (D : List (ℕ × Bool)) (ss : List (Option (RotSide P) × Option (RotSide P))),
      (∀ x ∈ ss, PairOK Cat ws leg oR oL x) →
      SeamRelP Cat ws leg (rotWraps' Cat ws oR oL ss D Δ') (rotWraps Cat ws oR oL D Δ)
  | [], _, _ => h
  | [q], _, _ => .wrap _ _ _ h
  | q :: q' :: rest, ss, hss => by
      have hhead : PairOK Cat ws leg oR oL (ss.headD (none, none)) := by
        cases ss with
        | nil => exact ⟨fun _ h => (by simp at h), fun _ h => (by simp at h)⟩
        | cons x _ => exact hss x List.mem_cons_self
      have htail : ∀ x ∈ ss.tail, PairOK Cat ws leg oR oL x := fun x hx => hss x (List.mem_of_mem_tail hx)
      show SeamRelP Cat ws leg (rotWrap Cat ws oR oL q _) (.wrap _ _ _ (rotWraps Cat ws oR oL (q' :: rest) Δ))
      exact .wrap _ _ _ (seamDisc_rel Cat ws leg hhead (rotWraps'_port Cat ws oR oL _ q' rest Δ')
        (rotWraps'_rel oR oL h (q' :: rest) ss.tail htail))

theorem inclR_rel (oR oL : Option (RotSide P)) {X' X : Disc Letter (Piece P)} (h : SeamRelP Cat ws leg X' X) :
    SeamRelP Cat ws leg (inclR oR oL X') (inclR oR oL X) := by
  cases oR with
  | none => exact h
  | some _ => exact .local _ _ (.disc h .nil)

theorem inclL_rel (oR oL : Option (RotSide P)) {X' X : Disc Letter (Piece P)} (h : SeamRelP Cat ws leg X' X) :
    SeamRelP Cat ws leg (inclL Cat oR oL X') (inclL Cat oR oL X) := by
  cases oL with
  | none => exact h
  | some _ => exact .local _ _ (.disc h .nil)

theorem adjL_rel (oR oL : Option (RotSide P)) {X' X : Disc Letter (Piece P)} (h : SeamRelP Cat ws leg X' X) :
    SeamRelP Cat ws leg (adjL Cat oR oL X') (adjL Cat oR oL X) := by
  cases oL with
  | none => exact h
  | some _ => exact .local _ _ (.disc h .nil)

theorem adjR_rel (oR oL : Option (RotSide P)) {X' X : Disc Letter (Piece P)} (h : SeamRelP Cat ws leg X' X) :
    SeamRelP Cat ws leg (adjR Cat oR oL X') (adjR Cat oR oL X) := by
  cases oR with
  | none => exact h
  | some _ => exact .local _ _ (.disc h .nil)

/-- **The disc of a rotated form with the seams has the seams inserted into the disc.** -/
theorem rotDisc'_rel (oR oL : Option (RotSide P)) {ss : List (Option (RotSide P) × Option (RotSide P))}
    (hss : ∀ x ∈ ss, PairOK Cat ws leg oR oL x) (c₁ c₂ : List Item) {dJ' dJ : Disc Letter (Piece P)}
    (h : SeamRelP Cat ws leg dJ' dJ) :
    SeamRelP Cat ws leg (rotDisc' Cat ws oR oL ss c₁ c₂ dJ') (rotDisc Cat ws oR oL c₁ c₂ dJ) :=
  .pairing _ _ _ _ (inclR_rel Cat ws leg oR oL (inclL_rel Cat ws leg oR oL
    (rotWraps'_rel Cat ws leg oR oL (adjL_rel Cat ws leg oR oL (adjR_rel Cat ws leg oR oL h)) _ ss hss)))

/-! ## Where the disc with the seams is defined -/

/-- **The wires of the seams exist**: at every side that is a map `β` to a wire spelled `(M, true)` with an adjoint of
the inclusion at the side `s`, a wire of a seam is found among the candidates at every current carried back from `M`
past a list of ports. -/
def SeamWiresExist : Prop :=
  ∀ (s : Bool) (b : Letter) (M : ℕ) (L : List (ℕ × Bool)), Cat.wl b = [(M, true)] → (Cat.inclusionAdj s b).isSome →
    (seamWire Cat cands s (Cat.trF ws L M)).isSome

theorem seamAt_isSome {i ji ja : ℕ} {s : Bool} {M : ℕ} (h : (seamWire Cat cands s M).isSome) :
    (seamAt Cat ws leg cands i ji ja s M).isSome := by
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp h
  have hw := (seamWire_spec Cat hc).1
  obtain ⟨kA, hkA⟩ := Option.isSome_iff_exists.mp hw.2.2
  obtain ⟨kI, hkI⟩ := Option.isSome_iff_exists.mp hw.2.1
  simp [seamAt, hc, PlusCatalogue.occAt, hkA, hkI]

/-- The seams of a side read from its strings exist where the wires of the seams exist. -/
theorem seamSide_isSome (hS : SeamWiresExist Cat ws cands) {K : RecordKit} {i ji ja ji' ja' : ℕ} {Yf uS uT : Word}
    {o : Option (RotSide P)} (hs : SideSpec Cat ws leg K i ji' ja' Yf uS uT o) (m : ℕ) (D : List (ℕ × Bool)) :
    (seamSide Cat ws leg cands i ji ja m D o).isSome := by
  cases o with
  | none => rfl
  | some sp =>
      obtain ⟨a, b, N, x, y, -, -, -, -, -, -, -, hb, -, hy, rfl⟩ := hs
      have hadj : (Cat.inclusionAdj (Cat.side a) b).isSome := by
        cases hk : Cat.inclusionAdj (Cat.side a) b with
        | none => simp [PlusCatalogue.occAt, hk] at hy
        | some _ => rfl
      have hw := hS (Cat.side a) b _ (D.drop m) hb hadj
      simp only [seamSide, Option.isSome_map]
      have hc : sideCur (P := P) ⟨Cat.side a, ⟨.local, x, Cat.wl a, colourPair Cat (Cat.side a)⟩,
          ⟨.local, y, colourPair Cat (Cat.side a), Cat.wl b⟩⟩ =
          Cat.trW (WordNode.dualWord Yf) N := by simp [sideCur, hb]
      rw [hc]
      exact seamAt_isSome Cat ws leg cands hw

theorem seamsOf_isSome (hS : SeamWiresExist Cat ws cands) {K : RecordKit} {i : ℕ} {Yf uR vR uL vL : Word}
    {oR oL : Option (RotSide P)} (hR : SideSpec Cat ws leg K i 0 3 Yf uR vR oR)
    (hL : SideSpec Cat ws leg K i 1 2 Yf uL vL oL) (D : List (ℕ × Bool)) :
    ∀ m k, (seamsOf Cat ws leg cands i oR oL D m k).isSome
  | _, 0 => rfl
  | m, k + 1 => by
      obtain ⟨sR, hsR⟩ := Option.isSome_iff_exists.mp (seamSide_isSome Cat ws leg cands hS hR m D (ji := 0) (ja := 3))
      obtain ⟨sL, hsL⟩ := Option.isSome_iff_exists.mp (seamSide_isSome Cat ws leg cands hS hL m D (ji := 1) (ja := 2))
      obtain ⟨ss, hss⟩ := Option.isSome_iff_exists.mp (seamsOf_isSome hS hR hL D (m + 1) k)
      simp [seamsOf, hsR, hsL, hss]

/-- **The disc of a rotated form with the seams is defined exactly where the disc is, with the seams inserted**, where
the wires of the seams exist, from related discs of the map of the form. -/
theorem rotMapDisc'_rel (hS : SeamWiresExist Cat ws cands) (K : RecordKit)
    (legs : ℕ → Option (List Item × List Item)) {dJ' dJ : Option (Disc Letter (Piece P))}
    (h : Option.Rel (SeamRelP Cat ws leg) dJ' dJ) (i tR tL j k : ℕ) :
    Option.Rel (SeamRelP Cat ws leg) (rotMapDisc' Cat ws leg cands K legs dJ' i tR tL j k)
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
        exact .some (rotDisc'_rel Cat ws leg oR oL (seamsOf_ok Cat ws leg cands _ _ hss) _ _ hd)
      · exact .none

end SymPlGH.Paper.Section14Composite
