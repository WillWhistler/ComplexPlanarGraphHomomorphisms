module

public import SymPlGH.Paper.Section14RecordMoveShadedFacesCleanForm
public import SymPlGH.Paper.Section14RecordMoveShadedSetup
public import SymPlGH.Paper.Section14OpenUnmarkedStripValue

/-!
# The outer face after a shaded bigon with an opposite face outer (Lemma 14.9(a), proof of Lemma 14.23)

When an opposite face of the shaded bigon is the outer face, the other opposite face is absorbed into the outer map.
On the state after the move, its marks stripped, the outer map read on its outer reading is, at every labelling, the
outer map of the state before (through the lift `liftMap`, the normal form `bbNormO₁`/`bbNormO₂` and the strip
`stripMap`) read on its outer reading, times the map of the absorbed face and the two cups joining the new legs
(`SBCase.outer₁_value`, `SBCase.outer₂_value`). After the cleaning (`SBCase.final`), the outer map reads the sum over the
sides of some strip pairs, against their cups, of that product (`SBCase.outer₁_final`, `SBCase.outer₂_final`).

* `outerVal_liftAt`: the lift keeps the outer content;
* `outerVal_rotatePieces`, `outerVal_bbNormO₁`, `outerVal_bbNormO₂`: so do the normal forms;
* `BBOut₁.strip_outerVal`, `BBOut₂.strip_outerVal`: the outer content after the move, the marks stripped.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Paper.Section14OpenUnmarked
open SymPlGH.Decision.Even (PlaneMaps)

variable {D : Type} [Fintype D] [DecidableEq D]

theorem rotMap_rotMap_comp (G : List ℕ → ℂ) {a : ℕ} (b : ℕ) {N : List ℕ} (ha : a ≤ N.length) (ℓ : ℕ → ℕ) :
    rotMap (rotMap G a b) 0 a (N.map ℓ) = rotMap G 0 b (N.map ℓ) := by
  have h₁ := rotMap_apply (rotMap G a b) a (Nat.zero_le N.length) ℓ
  have h₂ := rotMap_apply G b ha ℓ
  have h₃ := rotMap_apply G b (Nat.zero_le N.length) ℓ
  rw [List.rotate_zero] at h₁ h₃
  rw [h₁, h₂, h₃]

/-- The outer content of a state with one face piece is its outer map on its outer reading. -/
theorem outerVal_of_pieces (Kt : OpenKit) (st : OState D) {ds : List D} (hp : st.pieces = [.face ds])
    (κ ℓ : ℕ → ℕ) : st.frame.outerVal Kt κ ℓ = st.outerMap ((itemLegs st.frame.outerReading).map ℓ) := by
  unfold Frame.outerVal
  rw [show st.frame.pieces = [.face ds] from hp]
  simp [pieceVal]
  rfl

section Lift

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ} {st : OState D}
  (hu : UInv Kt letters decs PM st) {ds : List D} (hp : st.pieces = [.face ds]) {c : D}
  (spot : LiftSpot st ds c)

include hu hp spot in
/-- **The lift keeps the outer content.** -/
theorem outerVal_liftAt (κ ℓ : ℕ → ℕ) : (st.liftAt c).frame.outerVal Kt κ ℓ = st.frame.outerVal Kt κ ℓ := by
  obtain ⟨A, B, -, hrd, hrdL, -⟩ := spot.outerReading_lift hu hp
  have hleq : itemLegs ((st.liftAt c).deco.reading ds) = itemLegs (st.deco.reading ds) := by
    rw [hrdL, hrd]
    simp [itemLegs, List.filterMap_append, List.filterMap_cons, Sum.getLeft?_inr]
  have hpL : (st.liftAt c).pieces = [.face ds] := hp
  rw [outerVal_face hpL, outerVal_face hp]
  have hlm : (st.liftAt c).outerMap = rotMap st.outerMap
      (legShift ((st.liftAt c).deco.reading ds) (((st.liftAt c).deco.reading ds).idxOf (Sum.inr markOne) + 1))
      (legShift (st.deco.reading ds) ((st.deco.reading ds).idxOf (Sum.inr markOne) + 1)) := by
    show st.liftMap c = _
    unfold OState.liftMap
    rw [hp]
    rfl
  have ha := legShift_le ((st.liftAt c).deco.reading ds) (((st.liftAt c).deco.reading ds).idxOf (Sum.inr markOne) + 1)
  rw [hleq] at ha
  rw [hlm, hleq, rotMap_rotMap_comp _ _ ha]

end Lift

section Norm

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ} {st : OState D}

/-- **Listing the outer faces from other darts keeps the outer content.** -/
theorem outerVal_rotatePieces (inv : StateInv Kt letters decs PM st) (k : List D → ℕ) (κ ℓ : ℕ → ℕ) :
    (st.withPieces (st.pieces.map (Piece.rotateBy k))).frame.outerVal Kt κ ℓ = st.frame.outerVal Kt κ ℓ := by
  have reading := inv.outerReading_rotateBy k
  simp only [Frame.outerVal]
  rw [reading]
  congr 1
  change ((st.pieces.map (Piece.rotateBy k)).map fun P => pieceVal Kt P κ ℓ).prod = _
  rw [List.map_map]
  congr 1
  refine List.map_congr_left fun P _ => ?_
  cases P <;> rfl

variable (inv : StateInv Kt letters decs PM st) {e : D} (hb : st.C.faceColour e = true)

include inv hb in
/-- **The normal form with the first opposite face outer keeps the outer content.** -/
theorem outerVal_bbNormO₁ (hout₁ : st.OuterP (st.S.right e)) (hout₂ : ¬ st.OuterP (st.S.right (facePerm st.S e)))
    (κ ℓ : ℕ → ℕ) : (st.bbNormO₁ e).frame.outerVal Kt κ ℓ = st.frame.outerVal Kt κ ℓ :=
  outerVal_rotatePieces (inv.bbMidO₁ hb hout₁ hout₂) (bbTurn st.S e) κ ℓ

include inv hb in
/-- **The normal form with the second opposite face outer keeps the outer content.** -/
theorem outerVal_bbNormO₂ (hout₁ : ¬ st.OuterP (st.S.right e)) (κ ℓ : ℕ → ℕ) :
    (st.bbNormO₂ e).frame.outerVal Kt κ ℓ = st.frame.outerVal Kt κ ℓ :=
  outerVal_rotatePieces (inv.bbMidO₂ hb hout₁) (bbTurn st.S e) κ ℓ

end Norm

section Move

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ} {S₀ : OState D}
  {pl : BBPlan D} (move₁ : BigonAt S₀.S S₀.OuterP pl.e₁) (fresh : BBFresh Kt S₀ pl) {ds₀ : List D}
  (hp₀ : S₀.pieces = [.face ds₀]) {A B : List Item}

include move₁ fresh hp₀ in
/-- **The outer content after the move with the first opposite face outer**, the marks stripped: the outer content
before, the map of the absorbed face `W₂` at `zJ`, its corner of `x` and its run, and the cups joining `zpx` to `zpy`
and `zLx` to `zLy`. -/
theorem BBOut₁.strip_outerVal (ho : S₀.frame.outerReading = A ++ B)
    (ho' : (S₀.frameD (move₁.cut S₀.C) (S₀.bbDataG pl Kt (move₁.cut S₀.C) pl.restW (S₀.bbPieces₁ pl)
      (S₀.bbOuterMap₁ pl (itemLegs A).length))).outerReading = A ++ (S₀.bbBlk₁ pl).map Sum.inl ++ B)
    (κ ℓ : ℕ → ℕ) :
    (S₀.bbNextG pl Kt (move₁.cut S₀.C) pl.restW (S₀.bbPieces₁ pl) (S₀.bbOuterMap₁ pl (itemLegs A).length)).strip.frame.outerVal
        Kt κ ℓ =
      S₀.frame.outerVal Kt κ ℓ * pl.R₂ ((intervalLegs (S₀.bbJ pl) ++ itemLegs (S₀.seg (S₀.bbH₂ pl)) ++ S₀.bbA₂ pl).map ℓ) *
        (joinVal pl.zpx pl.zpy ℓ * joinVal pl.zLx pl.zLy ℓ) := by
  obtain ⟨ds', hds'⟩ := pieces_replaceFace_face (old := pl.w₁ :: pl.L₁ ++ [S₀.bbRe₁ pl])
    (new := pl.w₁ :: pl.L₁ ++ pl.w₂ :: pl.L₂) (ds := ds₀)
  have hpN : (S₀.bbNextG pl Kt (move₁.cut S₀.C) pl.restW (S₀.bbPieces₁ pl)
      (S₀.bbOuterMap₁ pl (itemLegs A).length)).pieces = [.face (pullList (move₁.cut S₀.C).flag ds')] := by
    show (S₀.bbPieces₁ pl).map (Piece.pullTo _) = _
    unfold OState.bbPieces₁
    rw [hp₀, hds']
    rfl
  rw [outerVal_strip hpN κ κ ℓ, outerVal_of_pieces Kt _ hpN, outerVal_of_pieces Kt _ hp₀,
    BBOut₁.outerReading_next move₁, ho', ho]
  show SymPlGH.Decision.Even.PlaneMaps.insertF (itemLegs A).length (S₀.bbBlk₁ pl).length S₀.outerMap
      (absorbMap pl.R₂ pl.zLx.length pl.zpx.length (S₀.bbU₁ pl).length (intervalLegs (S₀.bbJ pl)).length) _ = _
  rw [insert_cup_value]
  unfold OState.bbBlk₁
  rw [absorbMap_value pl.R₂ pl.zLx pl.zpx (S₀.bbU₁ pl) (intervalLegs (S₀.bbJ pl)) pl.zpy pl.zLy
    (fresh.len_py.trans fresh.len_px.symm) ℓ]
  unfold OState.bbU₁
  simp only [List.append_assoc]
  ring

include move₁ fresh hp₀ in
/-- **The outer content after the move with the second opposite face outer**, the marks stripped: the outer content
before, the map of the absorbed face `W₁` at `zI` and its legs after its interval, and the cups joining `zpx` to `zpy`
and `zLx` to `zLy`. -/
theorem BBOut₂.strip_outerVal (ho : S₀.frame.outerReading = A ++ B)
    (ho' : (S₀.frameD (move₁.cut S₀.C) (S₀.bbDataG pl Kt (move₁.cut S₀.C) pl.restW (S₀.bbPieces₂ pl)
      (S₀.bbOuterMap₂ pl (itemLegs A).length))).outerReading = A ++ (S₀.bbBlk₂ pl).map Sum.inl ++ B)
    (κ ℓ : ℕ → ℕ) :
    (S₀.bbNextG pl Kt (move₁.cut S₀.C) pl.restW (S₀.bbPieces₂ pl) (S₀.bbOuterMap₂ pl (itemLegs A).length)).strip.frame.outerVal
        Kt κ ℓ =
      S₀.frame.outerVal Kt κ ℓ * pl.R₁ ((intervalLegs (S₀.bbI pl) ++ S₀.bbA₁ pl).map ℓ) *
        (joinVal pl.zpx pl.zpy ℓ * joinVal pl.zLx pl.zLy ℓ) := by
  obtain ⟨ds', hds'⟩ := pieces_replaceFace_face (old := pl.w₂ :: pl.L₂ ++ [S₀.bbRe₂ pl])
    (new := pl.w₁ :: pl.L₁ ++ pl.w₂ :: pl.L₂) (ds := ds₀)
  have hpN : (S₀.bbNextG pl Kt (move₁.cut S₀.C) pl.restW (S₀.bbPieces₂ pl)
      (S₀.bbOuterMap₂ pl (itemLegs A).length)).pieces = [.face (pullList (move₁.cut S₀.C).flag ds')] := by
    show (S₀.bbPieces₂ pl).map (Piece.pullTo _) = _
    unfold OState.bbPieces₂
    rw [hp₀, hds']
    rfl
  rw [outerVal_strip hpN κ κ ℓ, outerVal_of_pieces Kt _ hpN, outerVal_of_pieces Kt _ hp₀,
    BBOut₂.outerReading_next move₁, ho', ho]
  show SymPlGH.Decision.Even.PlaneMaps.insertF (itemLegs A).length (S₀.bbBlk₂ pl).length S₀.outerMap
      (absorbMap pl.R₁ pl.zpy.length pl.zLy.length (S₀.bbA₁ pl).length (intervalLegs (S₀.bbI pl)).length) _ = _
  rw [insert_cup_value]
  unfold OState.bbBlk₂
  rw [absorbMap_value pl.R₁ pl.zpy pl.zLy (S₀.bbA₁ pl) (intervalLegs (S₀.bbI pl)) pl.zLx pl.zpx
    (fresh.len_Lx.trans fresh.len_Ly.symm) ℓ]
  have sw : ∀ u v : List ℕ, joinVal u v ℓ = joinVal v u ℓ := fun u v => by
    unfold joinVal
    by_cases h : u.map ℓ = v.map ℓ
    · simp [h]
    · simp [h, Ne.symm h]
  rw [sw pl.zLy, sw pl.zpy]
  ring

end Move

end SymPlGH.Decision.Even.Open
