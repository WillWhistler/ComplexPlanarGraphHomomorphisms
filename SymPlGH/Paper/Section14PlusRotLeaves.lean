module

public import SymPlGH.Paper.Section14PlusRotKeys
public import SymPlGH.Paper.Section14PlusTextDiscLeaves

/-!
# The variables of the map of a rotated form in the disc of the root are keyed (Lemma 14.36, with Lemma 14.43)

At a node `i` of a record that is the map of a rotated form, the legs of its local tensors in the discs
(`Record.discLeg`) are a reader at the source of each inclusion and identities elsewhere. The crossings, the cups, the
identities and the pairing of its disc have no variables. So the variables of the term of its disc (`rotMapDisc`) are,
in order, those of the inclusion of the right side, of the inclusion of the left side, of the adjoint of the inclusion
of the left side, of the adjoint of the inclusion of the right side, and of the disc of its map; they are keyed by
`rotDiscKeys` (`rotDisc_keyed`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite SymPlGH.Evaluation.Odd.Record

attribute [local instance] Classical.propDecidable

/-! ## Expressions without variables -/

section NoVars

variable {n : ℕ} {S : CouponSignature n}

/-- The number of variables is the number of variable leaves. -/
theorem plusVarCount_eq_length : ∀ c : CExpr S, plusVarCount c = (plusVarLeaves c).length
  | .occ _ => rfl
  | .read _ => rfl
  | .select ls => by simp [plusVarCount, plusVarLeaves]
  | .table _ _ _ => rfl
  | .identity _ => rfl
  | .cup _ => rfl
  | .cap _ => rfl
  | .comp f g => by simp [plusVarCount, plusVarLeaves, plusVarCount_eq_length f, plusVarCount_eq_length g]
  | .tensor f g => by simp [plusVarCount, plusVarLeaves, plusVarCount_eq_length f, plusVarCount_eq_length g]

end NoVars

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

theorem leaves_idPorts : ∀ ps : List (ℕ × Bool), plusVarLeaves (Cat.idPorts ws ps) = []
  | [] => rfl
  | [_] => rfl
  | _ :: q :: ps => by
      simp only [PlusCatalogue.idPorts, plusVarLeaves, List.nil_append]
      exact leaves_idPorts (q :: ps)

theorem leaves_cupPorts : ∀ ps : List (ℕ × Bool), plusVarLeaves (Cat.cupPorts ws ps) = []
  | [] => rfl
  | [_] => rfl
  | _ :: q :: ps => by
      simp only [PlusCatalogue.cupPorts, plusVarLeaves, List.nil_append, List.append_nil]
      exact leaves_cupPorts (q :: ps)

theorem leaves_capPorts : ∀ ps : List (ℕ × Bool), plusVarLeaves (Cat.capPorts ws ps) = []
  | [] => rfl
  | [_] => rfl
  | _ :: q :: ps => by
      simp only [PlusCatalogue.capPorts, plusVarLeaves, leaves_idPorts, List.nil_append, List.append_nil]
      exact leaves_capPorts (q :: ps)

theorem leaves_crossRight (s c : Bool) : ∀ ps : List (ℕ × Bool), plusVarLeaves (Cat.crossRight ws s c ps) = []
  | [] => rfl
  | p :: ps => by
      simp only [PlusCatalogue.crossRight, PlusCatalogue.crossRight1, PlusCatalogue.crossPinv,
        PlusCatalogue.crossProgram, plusVarLeaves, leaves_idPorts, List.nil_append, List.append_nil]
      exact leaves_crossRight s c ps

theorem leaves_crossLeftRev (s c : Bool) : ∀ ps : List (ℕ × Bool), plusVarLeaves (Cat.crossLeftRev ws s c ps) = []
  | [] => rfl
  | q :: ps => by
      simp only [PlusCatalogue.crossLeftRev, PlusCatalogue.crossLeft1, PlusCatalogue.crossProgram, plusVarLeaves,
        leaves_idPorts, List.nil_append, List.append_nil]
      exact leaves_crossLeftRev s c ps

theorem leaves_crossDualExpr (s : Bool) (ps : List (ℕ × Bool)) : plusVarLeaves (crossDualExpr Cat ws s ps) = [] := by
  simp only [crossDualExpr, PlusCatalogue.crossLeft, plusVarLeaves, leaves_idPorts, leaves_crossLeftRev,
    List.nil_append, List.append_nil]

theorem leaves_sideChi (q : ℕ × Bool) : ∀ o : Option (RotSide P), plusVarLeaves (flatten Cat ws (sideChi Cat ws q o)) = []
  | none => leaves_idPorts Cat ws _
  | some sp => by
      simp only [sideChi, flatten, plusVarLeaves, leaves_idPorts, Section14Composite.crossPiece, crossDualPiece, leaves_crossRight,
        leaves_crossDualExpr, List.nil_append, List.append_nil]

theorem leaves_rotChi (oR oL : Option (RotSide P)) (q : ℕ × Bool) :
    plusVarLeaves (flatten Cat ws (rotChi Cat ws oR oL q)) = [] := by
  simp only [rotChi, flatten, plusVarLeaves, leaves_idPorts, leaves_sideChi, List.nil_append, List.append_nil]

/-! ## The leaves of the parts of the disc -/

/-- The variable leaves of the local tensor of a side. -/
def sideLeaves (incl : Bool) : Option (RotSide P) → List (CExpr P.R.signature)
  | none => []
  | some sp => plusVarLeaves (if incl then sp.incl.expr else sp.adj.expr)

theorem leaves_rotWraps (oR oL : Option (RotSide P)) (Δ : Disc Letter (Section14Composite.Piece P)) :
    ∀ D : List (ℕ × Bool), plusVarLeaves (flatten Cat ws ((rotWraps Cat ws oR oL D Δ).term (plusKinds Cat ws))) =
      plusVarLeaves (flatten Cat ws (Δ.term (plusKinds Cat ws)))
  | [] => rfl
  | q :: D => by
      have ih := leaves_rotWraps oR oL Δ D
      simp only [rotWraps, List.foldr_cons] at ih ⊢
      simp only [Disc.term, flatten, plusVarLeaves, leaves_idPorts, leaves_rotChi, plusKinds, leaves_cupPorts,
        List.nil_append, List.append_nil]
      exact ih

theorem leaves_inclR (oR oL : Option (RotSide P)) (Δ : Disc Letter (Section14Composite.Piece P)) :
    plusVarLeaves (flatten Cat ws ((inclR oR oL Δ).term (plusKinds Cat ws))) =
      sideLeaves true oR ++ plusVarLeaves (flatten Cat ws (Δ.term (plusKinds Cat ws))) := by
  cases oR with
  | none => rfl
  | some sp =>
      simp only [inclR, Disc.term, Body.term, flatten, plusVarLeaves, leaves_idPorts, sideLeaves, ↓reduceIte,
        List.append_nil]

theorem leaves_inclL (oR oL : Option (RotSide P)) (Δ : Disc Letter (Section14Composite.Piece P)) :
    plusVarLeaves (flatten Cat ws ((inclL Cat oR oL Δ).term (plusKinds Cat ws))) =
      sideLeaves true oL ++ plusVarLeaves (flatten Cat ws (Δ.term (plusKinds Cat ws))) := by
  cases oL with
  | none => rfl
  | some sp =>
      simp only [inclL, Disc.term, Body.term, flatten, plusVarLeaves, leaves_idPorts, sideLeaves, ↓reduceIte,
        List.append_nil, List.nil_append]

theorem leaves_adjL (oR oL : Option (RotSide P)) (Δ : Disc Letter (Section14Composite.Piece P)) :
    plusVarLeaves (flatten Cat ws ((adjL Cat oR oL Δ).term (plusKinds Cat ws))) =
      sideLeaves false oL ++ plusVarLeaves (flatten Cat ws (Δ.term (plusKinds Cat ws))) := by
  cases oL with
  | none => rfl
  | some sp =>
      simp only [adjL, Disc.term, Body.term, flatten, plusVarLeaves, leaves_idPorts, sideLeaves,
        Bool.false_eq_true, ↓reduceIte, List.append_nil, List.nil_append]

theorem leaves_adjR (oR oL : Option (RotSide P)) (Δ : Disc Letter (Section14Composite.Piece P)) :
    plusVarLeaves (flatten Cat ws ((adjR Cat oR oL Δ).term (plusKinds Cat ws))) =
      sideLeaves false oR ++ plusVarLeaves (flatten Cat ws (Δ.term (plusKinds Cat ws))) := by
  cases oR with
  | none => rfl
  | some sp =>
      simp only [adjR, Disc.term, Body.term, flatten, plusVarLeaves, leaves_idPorts, sideLeaves,
        Bool.false_eq_true, ↓reduceIte, List.append_nil]

/-- **The variable leaves of the disc of a rotated form**: the inclusions of the right and of the left side, the
adjoints of the inclusions of the left and of the right side, and the disc of the map. -/
theorem leaves_rotDisc (oR oL : Option (RotSide P)) (c₁ c₂ : List Item) (dJ : Disc Letter (Section14Composite.Piece P)) :
    plusVarLeaves (flatten Cat ws ((rotDisc Cat ws oR oL c₁ c₂ dJ).term (plusKinds Cat ws))) =
      sideLeaves true oR ++ sideLeaves true oL ++ sideLeaves false oL ++ sideLeaves false oR ++
        plusVarLeaves (flatten Cat ws (dJ.term (plusKinds Cat ws))) := by
  have hp : plusVarLeaves (flatten Cat ws ((rotDisc Cat ws oR oL c₁ c₂ dJ).term (plusKinds Cat ws))) =
      plusVarLeaves (flatten Cat ws ((inclR oR oL (inclL Cat oR oL (rotWraps Cat ws oR oL (rotPorts Cat ws c₁)
        (adjL Cat oR oL (adjR Cat oR oL dJ))))).term (plusKinds Cat ws))) := by
    simp only [rotDisc, Disc.term, flatten, plusVarLeaves, leaves_idPorts, leaves_capPorts, List.append_nil]
  rw [hp, leaves_inclR, leaves_inclL, leaves_rotWraps, leaves_adjL, leaves_adjR]
  simp only [List.append_assoc]

/-! ## The keys -/

section Keys

variable (K : RecordKit) (r : Record)

/-- **Leaves keyed by a list of keys**: as many leaves as keys, each keyed by its key. -/
def KeyedL (l : List (CExpr P.R.signature)) (ks : List PlusVarKey) : Prop :=
  l.length = ks.length ∧ ∀ (m : ℕ) (key : PlusVarKey) (x : CExpr P.R.signature), ks[m]? = some key → l[m]? = some x →
    KeyLeaf Cat K r (Record.discLeg Cat K r) key x

theorem keyedL_append {l₁ l₂ : List (CExpr P.R.signature)} {k₁ k₂ : List PlusVarKey} (h₁ : KeyedL Cat K r l₁ k₁)
    (h₂ : KeyedL Cat K r l₂ k₂) : KeyedL Cat K r (l₁ ++ l₂) (k₁ ++ k₂) := by
  refine ⟨by simp [h₁.1, h₂.1], fun m key x hk hx => ?_⟩
  by_cases hm : m < l₁.length
  · rw [List.getElem?_append_left hm] at hx
    rw [List.getElem?_append_left (by rw [← h₁.1]; exact hm)] at hk
    exact h₁.2 m key x hk hx
  · rw [List.getElem?_append_right (by omega)] at hx
    rw [List.getElem?_append_right (by rw [← h₁.1]; omega), ← h₁.1] at hk
    exact h₂.2 _ key x hk hx

/-- **The legs of the discs at the map of a rotated form**: a reader at the source of each inclusion (the local
tensors `0` and `1`, the leg `0`), the identity elsewhere. -/
theorem discLeg_rotMap {i tR tL j k : ℕ} (hi : r.exprs.getD i (.cup 0) = .rotMap tR tL j k) (j' o : ℕ) (a : Letter) :
    Record.discLeg Cat K r i j' o a =
      if j' < 2 ∧ o = 0 then .read (P.X.letterOf a) else .identity (Cat.leafAddr r.program a, false) := by
  have hf : Record.fwdOut Cat K r i j' o = false := by
    unfold Record.fwdOut Record.fwdNode
    rw [hi]
    rfl
  unfold Record.discLeg PlusCatalogue.stdLegS PlusCatalogue.stdLeg Record.discStarts
  rw [hf, hi]
  simp

theorem leaves_readsAt_nil (lg : ℕ → Letter → CExpr P.R.signature) :
    ∀ (off : ℕ) (w : Word), (∀ o a, off ≤ o → plusVarLeaves (lg o a) = []) →
      plusVarLeaves (Cat.readsAt r.program lg off w) = []
  | _, [], _ => rfl
  | off, a :: w, h => by
      simp only [PlusCatalogue.readsAt, plusVarLeaves, h off a le_rfl, List.nil_append]
      exact leaves_readsAt_nil lg (off + 1) w fun o b ho => h o b (by omega)

theorem rotLegKeysAt_nil (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (i j : ℕ) :
    ∀ (off : ℕ) (w : Word), (∀ o a, off ≤ o → plusVarCount (leg i j o a) = 0) → rotLegKeysAt leg i j off w = []
  | _, [], _ => rfl
  | off, a :: w, h => by
      simp only [rotLegKeysAt, h off a le_rfl, List.range_zero, List.map_nil, List.nil_append]
      exact rotLegKeysAt_nil leg i j (off + 1) w fun o b ho => h o b (by omega)

variable {K r}

/-- **The variables of the inclusion and of its adjoint of a side** at the map of a rotated form at the node `i`. -/
theorem side_keyedL {i tR tL j k ji ja : ℕ} (hi : r.exprs.getD i (.cup 0) = .rotMap tR tL j k) (hji : ji < 2)
    (hja : 2 ≤ ja) {Yf uS uT : Word} {o : Option (RotSide P)}
    (h : SideSpec Cat r.program (Record.discLeg Cat K r) K i ji ja Yf uS uT o) (s : Bool) (nports : ℕ) :
    KeyedL Cat K r (sideLeaves true o) (rotSideInclKeys (Record.discLeg Cat K r) i ji s nports o) ∧
      KeyedL Cat K r (sideLeaves false o) (rotSideAdjKeys (Record.discLeg Cat K r) i ja o) := by
  cases o with
  | none => exact ⟨⟨rfl, fun _ _ _ hk => by simp [rotSideInclKeys] at hk⟩,
      ⟨rfl, fun _ _ _ hk => by simp [rotSideAdjKeys] at hk⟩⟩
  | some sp =>
    obtain ⟨a, b, N, x, y, -, -, -, -, ha, -, -, -, hx, hy, rfl⟩ := h
    obtain ⟨kx, -, rfl⟩ := Option.map_eq_some_iff.mp hx
    obtain ⟨ky, -, rfl⟩ := Option.map_eq_some_iff.mp hy
    have hl := discLeg_rotMap Cat K r hi
    have hja' : ¬ ja < 2 := by omega
    have hz : ∀ j' o c, (¬ j' < 2 ∨ 1 ≤ o) → Record.discLeg Cat K r i j' o c =
        .identity (Cat.leafAddr r.program c, false) := by
      intro j' o c hc
      rw [hl]
      rw [if_neg]
      omega
    have hzl : ∀ j' o c, (¬ j' < 2 ∨ 1 ≤ o) → plusVarLeaves (Record.discLeg Cat K r i j' o c) = [] := by
      intro j' o c hc
      rw [hz j' o c hc]
      rfl
    have hzc : ∀ j' o c, (¬ j' < 2 ∨ 1 ≤ o) → plusVarCount (Record.discLeg Cat K r i j' o c) = 0 := by
      intro j' o c hc
      rw [hz j' o c hc]
      rfl
    have h0 : Record.discLeg Cat K r i ji 0 (N, true) = .read (P.X.letterOf (N, true)) := by
      rw [hl, if_pos ⟨hji, rfl⟩]
    constructor
    · have hleaves : sideLeaves true (some (⟨Cat.side a, ⟨.local, Cat.wrapOcc r.program
          (Record.discLeg Cat K r i ji) kx (Cat.wl a) (colourPair Cat (Cat.side a)), Cat.wl a,
          colourPair Cat (Cat.side a)⟩, ⟨.local, Cat.wrapOcc r.program (Record.discLeg Cat K r i ja) ky
          (colourPair Cat (Cat.side a)) (Cat.wl b), colourPair Cat (Cat.side a), Cat.wl b⟩⟩ : RotSide P)) =
          [.read (P.X.letterOf (N, true)), .occ kx] := by
        have e1 := leaves_readsAt_nil Cat r (Record.discLeg Cat K r i ji) 1 (colourPair Cat (Cat.side a))
          (fun o c ho => hzl ji o c (Or.inr ho))
        simp only [sideLeaves, ↓reduceIte, PlusCatalogue.wrapOcc, plusVarLeaves, ha, List.length_cons,
          List.length_nil, Nat.zero_add, e1]
        simp only [PlusCatalogue.readsAt, plusVarLeaves, h0]
        rfl
      have hkeys : rotSideInclKeys (Record.discLeg Cat K r) i ji s nports (some (⟨Cat.side a, ⟨.local,
          Cat.wrapOcc r.program (Record.discLeg Cat K r i ji) kx (Cat.wl a) (colourPair Cat (Cat.side a)), Cat.wl a,
          colourPair Cat (Cat.side a)⟩, ⟨.local, Cat.wrapOcc r.program (Record.discLeg Cat K r i ja) ky
          (colourPair Cat (Cat.side a)) (Cat.wl b), colourPair Cat (Cat.side a), Cat.wl b⟩⟩ : RotSide P)) =
          [rotInclKey i s nports (.rot i ji (some (0, 0))), .rot i ji none] := by
        have e1 := rotLegKeysAt_nil (Record.discLeg Cat K r) i ji 1 (colourPair Cat (Cat.side a))
          (fun o c ho => hzc ji o c (Or.inr ho))
        simp only [rotSideInclKeys, rotOccKeys, ha, List.length_cons, List.length_nil, Nat.zero_add, e1,
          rotLegKeysAt, h0]
        rfl
      rw [hleaves, hkeys]
      refine ⟨rfl, fun m key z hk hz' => ?_⟩
      rcases m with _ | _ | m
      · simp only [List.getElem?_cons_zero, Option.some.injEq] at hk hz'
        subst hk hz'
        by_cases hn : 0 < nports
        · simp only [rotInclKey, hn, hji, and_self, ↓reduceIte]
          exact ⟨(N, true), rfl, a, by rw [ha]; simp⟩
        · simp only [rotInclKey, hn, false_and, ↓reduceIte]
          refine ⟨(N, true), ?_, a, by rw [ha]; simp⟩
          rw [h0]
          simp [plusVarLeaves]
      · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hk hz'
        subst hk hz'
        exact ⟨kx, rfl⟩
      · simp at hk
    · have hleaves : sideLeaves false (some (⟨Cat.side a, ⟨.local, Cat.wrapOcc r.program
          (Record.discLeg Cat K r i ji) kx (Cat.wl a) (colourPair Cat (Cat.side a)), Cat.wl a,
          colourPair Cat (Cat.side a)⟩, ⟨.local, Cat.wrapOcc r.program (Record.discLeg Cat K r i ja) ky
          (colourPair Cat (Cat.side a)) (Cat.wl b), colourPair Cat (Cat.side a), Cat.wl b⟩⟩ : RotSide P)) =
          [.occ ky] := by
        have e0 := leaves_readsAt_nil Cat r (Record.discLeg Cat K r i ja) 0 (colourPair Cat (Cat.side a))
          (fun o c _ => hzl ja o c (Or.inl hja'))
        have e1 := leaves_readsAt_nil Cat r (Record.discLeg Cat K r i ja) (colourPair Cat (Cat.side a)).length
          (Cat.wl b) (fun o c _ => hzl ja o c (Or.inl hja'))
        simp only [sideLeaves, Bool.false_eq_true, ↓reduceIte, PlusCatalogue.wrapOcc, plusVarLeaves, e0, e1,
          List.nil_append, List.append_nil]
      have hkeys : rotSideAdjKeys (Record.discLeg Cat K r) i ja (some (⟨Cat.side a, ⟨.local,
          Cat.wrapOcc r.program (Record.discLeg Cat K r i ji) kx (Cat.wl a) (colourPair Cat (Cat.side a)), Cat.wl a,
          colourPair Cat (Cat.side a)⟩, ⟨.local, Cat.wrapOcc r.program (Record.discLeg Cat K r i ja) ky
          (colourPair Cat (Cat.side a)) (Cat.wl b), colourPair Cat (Cat.side a), Cat.wl b⟩⟩ : RotSide P)) =
          [.rot i ja none] := by
        have e0 := rotLegKeysAt_nil (Record.discLeg Cat K r) i ja 0 (colourPair Cat (Cat.side a))
          (fun o c _ => hzc ja o c (Or.inl hja'))
        have e1 := rotLegKeysAt_nil (Record.discLeg Cat K r) i ja (colourPair Cat (Cat.side a)).length (Cat.wl b)
          (fun o c _ => hzc ja o c (Or.inl hja'))
        simp only [rotSideAdjKeys, rotOccKeys, e0, e1, List.nil_append, List.append_nil]
      rw [hleaves, hkeys]
      refine ⟨rfl, fun m key z hk hz' => ?_⟩
      rcases m with _ | m
      · simp only [List.getElem?_cons_zero, Option.some.injEq] at hk hz'
        subst hk hz'
        exact ⟨ky, rfl⟩
      · simp at hk

/-- **The variables of the disc of the map of a rotated form are keyed by `rotDiscKeys`** (`RotDiscLeavesOK` at the
legs of the discs). -/
theorem rotDiscKeys_ok :
    RotDiscLeavesOK Cat K r (Record.discLeg Cat K r)
      (rotDiscKeys Cat r.program (Record.discLeg Cat K r) K (r.exprLegs K)) := by
  intro i tR tL j k Δj Δ ksJ hi hJ hΔ
  unfold rotMapDisc at hΔ
  unfold rotDiscKeys
  split at hΔ
  · rename_i dJ' lR lL lJ e1 e2 e3 e4
    cases e1
    rw [e2, e3, e4]
    split at hΔ
    · rename_i cJ cR cL cLt cRt f1 f2 f3 f4 f5
      simp only [f1, f2, f3, f4, f5]
      split_ifs at hΔ with hn
      split at hΔ
      · rename_i oR oL g1 g2
        cases hΔ
        simp only [hn, ↓reduceIte, g1, g2]
        have sR := side_keyedL Cat hi (by decide : (0 : ℕ) < 2) (by decide : 2 ≤ 3) (rotSidePieces_spec Cat _ _ g1)
          true (Cat.ports r.program cJ.1).length
        have sL := side_keyedL Cat hi (by decide : (1 : ℕ) < 2) (by decide : 2 ≤ 2) (rotSidePieces_spec Cat _ _ g2)
          false (Cat.ports r.program cJ.1).length
        show KeyedL Cat K r _ _
        rw [leaves_rotDisc]
        exact keyedL_append Cat K r (keyedL_append Cat K r (keyedL_append Cat K r (keyedL_append Cat K r sR.1 sL.1)
          sL.2) sR.2) hJ
      · cases hΔ
    · cases hΔ
  · cases hΔ

/-- **The variables of a seam are keyed**: a seam whose variable leaves are an occurrence, a reader and an occurrence
(the adjoint of the inclusion of the current, the reader of the current, the inclusion) is keyed by `seamKeys`. -/
theorem seam_keyedL {kA kI : Fin P.R.signature.coupons} {b : Letter} (hb : ∃ a', b ∈ Cat.wl a') (i : ℕ) (s : Bool)
    (m jA jI : ℕ) :
    KeyedL Cat K r [.occ kA, .read (P.X.letterOf b), .occ kI] (seamKeys i s m jA jI) := by
  refine ⟨rfl, fun n key x hk hx => ?_⟩
  rcases n with _ | _ | _ | n
  · simp only [seamKeys, List.getElem?_cons_zero, Option.some.injEq] at hk hx
    subst hk hx
    exact ⟨kA, rfl⟩
  · simp only [seamKeys, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hk hx
    subst hk hx
    exact ⟨b, rfl, hb⟩
  · simp only [seamKeys, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hk hx
    subst hk hx
    exact ⟨kI, rfl⟩
  · simp [seamKeys] at hk

end Keys

end SymPlGH.Paper.Section14Record
