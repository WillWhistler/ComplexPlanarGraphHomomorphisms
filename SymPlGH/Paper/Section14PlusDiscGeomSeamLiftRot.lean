module

public import SymPlGH.Paper.Section14PlusDiscGeomSeamLift
public import SymPlGH.Paper.Section14PlusDiscGeomSeamNodes
public import SymPlGH.Paper.Section14PlusDiscTextGeometryFamilies

/-!
# Moving the entries past the seams, construction by construction (Lemma 14.36)

The entries of a node are moved to the family with seams by `liftE` (`liftPos` at each position). Under a prefix of
steps into a construction shared by the two discs the entries move as those of the disc inside (`liftE_prefE`); along
the wraps of a rotation (`liftPos_wrapItems`), in a juxtaposition of constructions (C1) (`liftPosB_append_left`,
`liftPosB_append_right`), and past the seams of the map of a rotated form (`liftPos_seamDisc`, `liftPos_rotWraps`,
`liftE_rotMapE`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations

section Generic

variable {W A κ : Type}

/-- **The entries moved to the disc with seams.** -/
def liftE (Δ Δ' : Disc W A) (es : List (List Step × List W × κ)) : List (List Step × List W × κ) :=
  es.map fun x => (liftPos Δ Δ' x.1, x.2)

/-- The entries of a construction (C1) moved to the construction with seams. -/
def liftEB (b b' : Body W A) (es : List (List Step × List W × κ)) : List (List Step × List W × κ) :=
  es.map fun x => (liftPosB b b' x.1, x.2)

theorem liftE_prefE {Δ Δ' δ δ' : Disc W A} {pre pre' : List Step}
    (h : ∀ q, liftPos Δ Δ' (pre ++ q) = pre' ++ liftPos δ δ' q) (E : List (List Step × List W × κ)) :
    liftE Δ Δ' (E.map fun e => (pre ++ e.1, e.2)) = (liftE δ δ' E).map fun e => (pre' ++ e.1, e.2) := by
  simp [liftE, h]

theorem liftEB_prefE {b b' : Body W A} {δ δ' : Disc W A} {pre pre' : List Step}
    (h : ∀ q, liftPosB b b' (pre ++ q) = pre' ++ liftPos δ δ' q) (E : List (List Step × List W × κ)) :
    liftEB b b' (E.map fun e => (pre ++ e.1, e.2)) = (liftE δ δ' E).map fun e => (pre' ++ e.1, e.2) := by
  simp [liftEB, liftE, h]

theorem liftE_refl (Δ : Disc W A) (E : List (List Step × List W × κ)) : liftE Δ Δ E = E := by
  simp [liftE, liftPos_refl]

theorem liftE_append (Δ Δ' : Disc W A) (E F : List (List Step × List W × κ)) :
    liftE Δ Δ' (E ++ F) = liftE Δ Δ' E ++ liftE Δ Δ' F := by
  simp [liftE]

theorem liftPos_pairing (d d' : Disc W A) (L Y R : List W) (pp : A) (L' Y' R' : List W) (pp' : A) (q : List Step) :
    liftPos (.pairing d L Y R pp) (.pairing d' L' Y' R' pp') (Step.compL :: q) = Step.compL :: liftPos d d' q := by
  simp [liftPos]

theorem liftPos_wrap (p Y : List W) (chi : Term W A) (d : Disc W A) (p' Y' : List W) (chi' : Term W A)
    (d' : Disc W A) (q : List Step) :
    liftPos (.wrap p Y chi d) (.wrap p' Y' chi' d') ([Step.compR, Step.compR, Step.tens_r, Step.tens_l] ++ q) =
      [Step.compR, Step.compR, Step.tens_r, Step.tens_l] ++ liftPos d d' q := by
  simp [liftPos]

/-! ## A juxtaposition of constructions (C1) -/

theorem liftPosB_append_left : ∀ {a' a : Body W A} (b' b : Body W A), BodyRelW a' a → ∀ (k : ℕ) (r : List Step),
    k < a.items.length →
      liftPosB (a.append b) (a'.append b') (tensRs k ++ Step.tens_l :: r) = liftPosB a a' (tensRs k ++ Step.tens_l :: r)
  | _, _, _, _, .nil, k, r, hk => by simp [Body.items] at hk
  | _, _, _, _, .disc hd hr, 0, r, _ => by simp [Body.append, tensRs, liftPosB]
  | _, _, b', b, .disc hd hr, k + 1, r, hk => by
      simp only [Body.items, List.length_cons] at hk
      simp only [Body.append, tensRs, List.cons_append, liftPosB]
      rw [liftPosB_append_left b' b hr k r (by omega)]
  | _, _, _, _, .leg w hr, 0, r, hk => by simp [Body.append, tensRs, liftPosB]
  | _, _, b', b, .leg w hr, k + 1, r, hk => by
      simp only [Body.items, List.length_cons] at hk
      simp only [Body.append, tensRs, List.cons_append, liftPosB]
      rw [liftPosB_append_left b' b hr k r (by omega)]

theorem liftPosB_append_right : ∀ {a' a : Body W A} (b' b : Body W A), BodyRelW a' a → ∀ q : List Step,
    liftPosB (a.append b) (a'.append b') (tensRs a.items.length ++ q) = tensRs a.items.length ++ liftPosB b b' q
  | _, _, _, _, .nil, q => by simp [Body.append, Body.items, tensRs]
  | _, _, b', b, .disc hd hr, q => by
      simp only [Body.append, Body.items, List.length_cons, tensRs, List.cons_append, liftPosB]
      rw [liftPosB_append_right b' b hr q]
  | _, _, b', b, .leg w hr, q => by
      simp only [Body.append, Body.items, List.length_cons, tensRs, List.cons_append, liftPosB]
      rw [liftPosB_append_right b' b hr q]

end Generic

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-! ## The wraps of a rotation -/

theorem liftPos_wrapItems : ∀ (l : List Item) (Δ Δ' : Disc Letter (Piece P)),
    (∀ q, liftPos (wrapItems Cat ws Δ l) (wrapItems Cat ws Δ' l) (p36WrapSteps l.length ++ q) =
      p36WrapSteps l.length ++ liftPos Δ Δ' q) ∧
    ∀ j < l.length, liftPos (wrapItems Cat ws Δ l) (wrapItems Cat ws Δ' l) (p36WrapSteps j) = p36WrapSteps j
  | [], Δ, Δ' => ⟨fun q => by simp [wrapItems, p36WrapSteps], fun j hj => by simp at hj⟩
  | it :: l, Δ, Δ' => by
      obtain ⟨h1, h2⟩ := liftPos_wrapItems l
        (.wrap [] (WordNode.dualWord (discLetters Cat ws [it])) (.ident (WordNode.dualWord (discLetters Cat ws [it]))) Δ)
        (.wrap [] (WordNode.dualWord (discLetters Cat ws [it])) (.ident (WordNode.dualWord (discLetters Cat ws [it]))) Δ')
      refine ⟨fun q => ?_, fun j hj => ?_⟩
      · simp only [wrapItems, List.length_cons]
        rw [← p36WrapSteps_succ', List.append_assoc, h1, liftPos_wrap, ← List.append_assoc]
      · simp only [List.length_cons] at hj
        simp only [wrapItems]
        rcases Nat.lt_or_ge j l.length with hj' | hj'
        · exact h2 j hj'
        · have : j = l.length := by omega
          subst this
          have := h1 []
          simp only [List.append_nil] at this
          rw [this]
          simp [liftPos]

/-! ## The map of a rotated form -/

theorem liftPos_seamAdjR_seamInclR {p Y : Word} {chi : Term Letter (Piece P)} {d : Disc Letter (Piece P)}
    (oL sR : Option (RotSide P)) (X' : Disc Letter (Piece P)) (q : List Step) :
    liftPos (.wrap p Y chi d) (seamAdjR Cat oL sR (seamInclR Cat oL sR X')) q =
      inclPre sR ++ inclPre sR ++ liftPos (.wrap p Y chi d) X' q := by
  cases sR with
  | none => simp [seamAdjR, seamInclR, inclPre]
  | some sp => simp [seamAdjR, seamInclR, inclPre, liftPos]

/-- **Past a seam before a wrap** the positions take the steps into its local tensors. -/
theorem liftPos_seamDisc {p Y : Word} {chi : Term Letter (Piece P)} {d : Disc Letter (Piece P)}
    (oR oL : Option (RotSide P)) (ps : Option (RotSide P) × Option (RotSide P)) (X' : Disc Letter (Piece P))
    (q : List Step) :
    liftPos (.wrap p Y chi d) (seamDisc Cat oR oL ps X') q = seamPre ps ++ liftPos (.wrap p Y chi d) X' q := by
  obtain ⟨sR, sL⟩ := ps
  cases sL with
  | none =>
      simp only [seamDisc, adjL, inclL]
      rw [liftPos_seamAdjR_seamInclR]
      simp [seamPre, inclPre]
  | some sp =>
      simp only [seamDisc, adjL, inclL]
      rw [show liftPos (.wrap p Y chi d) (.local (rotSideColours Cat oR ++ colourPair Cat sp.side)
          (some (.tensor (.ident (rotSideColours Cat oR)) (.atom sp.adj)))
          (.disc (.local (rotSideColours Cat oR ++ sp.incl.src)
            (some (.tensor (.ident (rotSideColours Cat oR)) (.atom sp.incl)))
            (.disc (seamAdjR Cat oL sR (seamInclR Cat oL sR X')) .nil)) .nil)) q =
          [Step.compR, Step.tens_l, Step.compR, Step.tens_l] ++
            liftPos (.wrap p Y chi d) (seamAdjR Cat oL sR (seamInclR Cat oL sR X')) q by simp [liftPos]]
      rw [liftPos_seamAdjR_seamInclR]
      simp [seamPre, inclPre]

theorem liftPos_rotWraps (oR oL : Option (RotSide P)) :
    ∀ (ss : List (Option (RotSide P) × Option (RotSide P))) (D : List (ℕ × Bool)) (Δ Δ' : Disc Letter (Piece P)),
      (∀ q, liftPos (rotWraps Cat ws oR oL D Δ) (rotWraps' Cat ws oR oL ss D Δ') (p36WrapSteps D.length ++ q) =
        seamInnerSteps ss D.length ++ liftPos Δ Δ' q) ∧
      ∀ t < D.length, liftPos (rotWraps Cat ws oR oL D Δ) (rotWraps' Cat ws oR oL ss D Δ') (p36WrapSteps t) =
        seamWrapSteps ss t
  | ss, [], Δ, Δ' => ⟨fun q => by simp [rotWraps, rotWraps', p36WrapSteps, seamInnerSteps],
      fun t ht => by simp at ht⟩
  | ss, [x], Δ, Δ' => by
      refine ⟨fun q => ?_, fun t ht => ?_⟩
      · simp only [rotWraps, rotWraps', rotWrap, List.foldr_cons, List.foldr_nil, List.length_singleton,
          seamInnerSteps, p36WrapSteps, List.append_nil]
        exact liftPos_wrap _ _ _ _ _ _ _ _ q
      · simp only [List.length_singleton] at ht
        have : t = 0 := by omega
        subst this
        simp [rotWraps, rotWraps', rotWrap, p36WrapSteps, seamWrapSteps, liftPos]
  | ss, x :: y :: rest, Δ, Δ' => by
      obtain ⟨h1, h2⟩ := liftPos_rotWraps oR oL ss.tail (y :: rest) Δ Δ'
      have hw : rotWraps Cat ws oR oL (x :: y :: rest) Δ =
          .wrap (rotSideColours Cat oR ++ rotSideColours Cat oL) (Cat.pws ws [x]) (rotChi Cat ws oR oL x)
            (rotWraps Cat ws oR oL (y :: rest) Δ) := rfl
      have hw' : rotWraps Cat ws oR oL (y :: rest) Δ =
          .wrap (rotSideColours Cat oR ++ rotSideColours Cat oL) (Cat.pws ws [y]) (rotChi Cat ws oR oL y)
            (rotWraps Cat ws oR oL rest Δ) := rfl
      refine ⟨fun q => ?_, fun t ht => ?_⟩
      · rw [hw]
        simp only [rotWraps', rotWrap, List.length_cons]
        rw [show p36WrapSteps (rest.length + 1 + 1) ++ q =
            [Step.compR, Step.compR, Step.tens_r, Step.tens_l] ++ (p36WrapSteps (rest.length + 1) ++ q) by
          simp [p36WrapSteps]]
        rw [liftPos_wrap, hw', liftPos_seamDisc, ← hw']
        have := h1 q
        simp only [List.length_cons] at this
        rw [this]
        simp [seamInnerSteps, List.append_assoc]
      · rw [hw]
        simp only [rotWraps', rotWrap]
        rcases t with _ | t
        · simp [p36WrapSteps, seamWrapSteps, liftPos]
        · simp only [List.length_cons] at ht
          rw [show p36WrapSteps (t + 1) = [Step.compR, Step.compR, Step.tens_r, Step.tens_l] ++ p36WrapSteps t by
            simp [p36WrapSteps]]
          rw [liftPos_wrap, hw', liftPos_seamDisc, ← hw', h2 t (by simp; omega)]
          simp [seamWrapSteps]

theorem liftPos_inclR (oR oL : Option (RotSide P)) (X X' : Disc Letter (Piece P)) (q : List Step) :
    liftPos (inclR oR oL X) (inclR oR oL X') (inclPre oR ++ q) = inclPre oR ++ liftPos X X' q := by
  cases oR <;> simp [inclR, inclPre, liftPos, liftPosB]

theorem liftPos_inclL (oR oL : Option (RotSide P)) (X X' : Disc Letter (Piece P)) (q : List Step) :
    liftPos (inclL Cat oR oL X) (inclL Cat oR oL X') (inclPre oL ++ q) = inclPre oL ++ liftPos X X' q := by
  cases oL <;> simp [inclL, inclPre, liftPos, liftPosB]

theorem liftPos_adjL (oR oL : Option (RotSide P)) (X X' : Disc Letter (Piece P)) (q : List Step) :
    liftPos (adjL Cat oR oL X) (adjL Cat oR oL X') (inclPre oL ++ q) = inclPre oL ++ liftPos X X' q := by
  cases oL <;> simp [adjL, inclPre, liftPos, liftPosB]

theorem liftPos_adjR (oR oL : Option (RotSide P)) (X X' : Disc Letter (Piece P)) (q : List Step) :
    liftPos (adjR Cat oR oL X) (adjR Cat oR oL X') (inclPre oR ++ q) = inclPre oR ++ liftPos X X' q := by
  cases oR <;> simp [adjR, inclPre, liftPos, liftPosB]

/-- **The entries of the map of a rotated form moved past the seams** are those of `rotMapE'`. -/
theorem liftE_rotMapE (oR oL : Option (RotSide P)) (ss : List (Option (RotSide P) × Option (RotSide P)))
    (c₁ c₂ : List Item) (dJ dJ' : Disc Letter (Piece P)) (base : ℕ) (inner : List GeomEntry) :
    liftE (rotDisc Cat ws oR oL c₁ c₂ dJ) (rotDisc' Cat ws oR oL ss c₁ c₂ dJ') (rotMapE Cat ws oR oL c₁ base inner) =
      rotMapE' Cat ws oR oL ss c₁ base (liftE dJ dJ' inner) := by
  obtain ⟨h1, h2⟩ := liftPos_rotWraps Cat ws oR oL ss (rotPorts Cat ws c₁) (adjL Cat oR oL (adjR Cat oR oL dJ))
    (adjL Cat oR oL (adjR Cat oR oL dJ'))
  have hpre : ∀ q, liftPos (rotDisc Cat ws oR oL c₁ c₂ dJ) (rotDisc' Cat ws oR oL ss c₁ c₂ dJ')
      ([Step.compL] ++ inclPre oR ++ inclPre oL ++ q) = [Step.compL] ++ inclPre oR ++ inclPre oL ++
        liftPos (rotWraps Cat ws oR oL (rotPorts Cat ws c₁) (adjL Cat oR oL (adjR Cat oR oL dJ)))
          (rotWraps' Cat ws oR oL ss (rotPorts Cat ws c₁) (adjL Cat oR oL (adjR Cat oR oL dJ'))) q := by
    intro q
    simp only [rotDisc, rotDisc']
    rw [List.append_assoc, List.append_assoc, List.singleton_append, liftPos_pairing, liftPos_inclR, liftPos_inclL]
    simp [List.append_assoc]
  simp only [rotMapE, rotMapE', liftE_append]
  congr 1
  · simp only [liftE, List.map_map, Function.comp_def]
    refine List.map_congr_left fun t ht => ?_
    rw [hpre, h2 t (List.mem_range.mp ht)]
  · simp only [prefE, liftE, List.map_map, Function.comp_def]
    refine List.map_congr_left fun e _ => ?_
    have : [Step.compL] ++ inclPre oR ++ inclPre oL ++ p36WrapSteps (rotPorts Cat ws c₁).length ++ inclPre oL ++
        inclPre oR ++ e.1 = [Step.compL] ++ inclPre oR ++ inclPre oL ++
          (p36WrapSteps (rotPorts Cat ws c₁).length ++ (inclPre oL ++ (inclPre oR ++ e.1))) := by
      simp [List.append_assoc]
    rw [this, hpre, h1, liftPos_adjL, liftPos_adjR]
    simp [List.append_assoc]

end SymPlGH.Paper.Section14Composite
