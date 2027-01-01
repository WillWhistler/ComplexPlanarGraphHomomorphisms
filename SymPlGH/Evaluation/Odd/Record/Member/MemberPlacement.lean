module

public import SymPlGH.Evaluation.Odd.Record.Member.MemberBank
public import SymPlGH.Even.Direct.Even.EvenRouteFrameCable

/-!
# The placement of the letters of a member frame on a palette

Lemma 13.28 (the full frame `A` has `n_s` slots of each sort; one physical boundary at the palette),
Lemma 13.19 (crossings extend to words by cabling; the code lines of the legs), Section 14 (placed carriers),
Theorem 15.22.

The lines of each sort of a member frame have line coordinates (`LineCoords`; the typed points of a block are the
tuples of line coordinates, `LineCoords.pointsLines`). The lines of each sort are placed on a word of a palette with
an isometric chart of their line coordinates, vanishing off the typed tuples, whose identity is a member; so are the
letters of the record datum (`LinesPlacement`), and the frame (`LinePlacement`). A reference with a block of lines
of sorts `τ` is placed on the frame word followed by the cable of the lines (`LinePlacement.blockWord`), with the
ordered product of the frame chart and the line chart, read on the numbered coordinates through `slotPB` and the
typed points as tuples of line coordinates (`LinePlacement.blockChart`, `LinePlacement.blockEquiv`). This is a
placement of the alphabet of all matrices on the coordinates of the member frame (`LinePlacement.placement`).

For a slot resolution, the codes are placed on words of a palette (`SlotPlacementData`); their points are the line
coordinates (`codeLineCoords`) and the frame cable of the codes of the slots is the frame
(`SlotPlacementData.toLine`), with the placement `SlotPlacementData.placement`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Decision.Spaces
  SymPlGH.Decision.Spaces.Word SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Record.Direct
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The placement of the letters of a member frame -/

section Lines

variable {L : ExactFieldPresentation} (D : RecordDatum L) {P : Type} [Fintype P] [DecidableEq P]
  (sortP : P → D.sorts) {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr}

/-- **The line coordinates of a member frame**: coordinates `LineX s` of the lines of each sort. -/
structure LineCoords where
  /-- The coordinates of the lines of a sort. -/
  LineX : D.sorts → Type
  [lineFintype : ∀ s, Fintype (LineX s)]
  [lineDecEq : ∀ s, DecidableEq (LineX s)]
  /-- The line coordinates of a sort are the coordinates of the lines of that sort. -/
  lineEquiv : ∀ s, {c : P // sortP c = s} ≃ LineX s

attribute [instance] LineCoords.lineFintype LineCoords.lineDecEq

namespace LineCoords

variable {D sortP} (C : LineCoords D sortP)

/-- The tuples of line coordinates of a block of lines of the sorts `τ`. -/
abbrev LinesTup {p : ℕ} (τ : Fin p → D.sorts) : Type := ∀ l, C.LineX (τ l)

/-- The tuples of a block of lines with one more line: the tuples of the first lines and a coordinate on the last. -/
def snocLines {p : ℕ} (τ : Fin (p + 1) → D.sorts) :
    C.LinesTup τ ≃ C.LinesTup (Fin.init τ) × C.LineX (τ (Fin.last p)) where
  toFun y := (Fin.init y, y (Fin.last p))
  invFun yc := Fin.snoc (α := fun i => C.LineX (τ i)) yc.1 yc.2
  left_inv y := Fin.snoc_init_self (α := fun i => C.LineX (τ i)) y
  right_inv yc := by
    obtain ⟨y, c⟩ := yc
    exact Prod.ext (Fin.init_snoc (α := fun i => C.LineX (τ i)) (p := y) (x := c))
      (Fin.snoc_last (α := fun i => C.LineX (τ i)) (p := y) (x := c))

/-- **The typed points of a block are its tuples of line coordinates.** -/
def pointsLines {p : ℕ} (τ : Fin p → D.sorts) : TypedPoints D sortP τ ≃ C.LinesTup τ where
  toFun x l := C.lineEquiv (τ l) ⟨x.1 l, x.2 l⟩
  invFun y := ⟨fun l => ((C.lineEquiv (τ l)).symm (y l)).1, fun l => ((C.lineEquiv (τ l)).symm (y l)).2⟩
  left_inv x := by
    refine Subtype.ext (funext fun l => ?_)
    change ((C.lineEquiv (τ l)).symm (C.lineEquiv (τ l) ⟨x.1 l, x.2 l⟩)).1 = x.1 l
    rw [Equiv.symm_apply_apply]
  right_inv y := funext fun l => by
    change C.lineEquiv (τ l) ⟨((C.lineEquiv (τ l)).symm (y l)).1, ((C.lineEquiv (τ l)).symm (y l)).2⟩ = y l
    rw [Subtype.coe_eta, Equiv.apply_symm_apply]

end LineCoords

/-- **The lines and letters of a member frame placed on a palette** (Theorem 14.1): the lines of
each sort on a word with
an isometric chart of their line coordinates, the letters on words with isometric charts, all charts vanishing off
the typed tuples and with their identities members, and the identity of the empty word a member. -/
structure LinesPlacement extends LineCoords D sortP where
  lineWord : D.sorts → Word (Letter Rp)
  lineChart : ∀ s, Matrix (Fin (len (lineWord s)) → Fin qP ⊕ Fin qP) (LineX s) ℂ
  lineIso : ∀ s, (lineChart s)ᴴ * lineChart s = 1
  lineTyped : ∀ s z, ¬ (∀ j, shoreSide (z j) = shores (lineWord s) j) → ∀ x, lineChart s z x = 0
  lineWire : ∀ s, (1 : Matrix (LineX s) (LineX s) ℂ) ∈ Rp.currentCodeMapBank (shores (lineWord s))
    (shores (lineWord s)) (currents (lineWord s)) (currents (lineWord s)) (lineChart s) (lineChart s)
  letterWord : Fin D.letters → Word (Letter Rp)
  letterChart : ∀ a, Matrix (Fin (len (letterWord a)) → Fin qP ⊕ Fin qP) (Fin (D.letterDim a)) ℂ
  letterIso : ∀ a, (letterChart a)ᴴ * letterChart a = 1
  letterTyped : ∀ a z, ¬ (∀ j, shoreSide (z j) = shores (letterWord a) j) → ∀ x, letterChart a z x = 0
  letterWire : ∀ a, (1 : Matrix (Fin (D.letterDim a)) (Fin (D.letterDim a)) ℂ) ∈ Rp.currentCodeMapBank
    (shores (letterWord a)) (shores (letterWord a)) (currents (letterWord a)) (currents (letterWord a))
    (letterChart a) (letterChart a)
  emptyWire : (1 : Matrix Unit Unit ℂ) ∈ Rp.currentCodeMapBank (shores (.empty : Word (Letter Rp)))
    (shores (.empty : Word (Letter Rp))) (currents (.empty : Word (Letter Rp)))
    (currents (.empty : Word (Letter Rp))) (emptyChart qP) (emptyChart qP)

namespace LinesPlacement

variable {D sortP} (Lp : LinesPlacement D sortP (Rp := Rp))

/-- The word of the lines of the sorts `τ`, the last line outermost. -/
def linesWord : ∀ {p : ℕ}, (Fin p → D.sorts) → Word (Letter Rp)
  | 0, _ => .empty
  | _ + 1, τ => .tensor (linesWord (Fin.init τ)) (Lp.lineWord (τ (Fin.last _)))

/-- The chart of the lines of the sorts `τ`. -/
def linesChart : ∀ {p : ℕ} (τ : Fin p → D.sorts),
    Matrix (Fin (len (Lp.linesWord τ)) → Fin qP ⊕ Fin qP) (Lp.LinesTup τ) ℂ
  | 0, _ => fun _ _ => 1
  | _ + 1, τ => (orderedProductChart (linesChart (Fin.init τ)) (Lp.lineChart (τ (Fin.last _)))).submatrix id
      (Lp.snocLines τ)

/-- The chart of a block of lines is an isometry. -/
theorem linesChart_iso : ∀ {p : ℕ} (τ : Fin p → D.sorts), (Lp.linesChart τ)ᴴ * Lp.linesChart τ = 1
  | 0, τ => by
    ext x y
    have : Unique (Lp.LinesTup τ) := ⟨⟨fun i => i.elim0⟩, fun _ => funext fun i => i.elim0⟩
    rw [Subsingleton.elim x y, Matrix.one_apply_eq, Matrix.mul_apply]
    change ∑ z : Fin 0 → Fin qP ⊕ Fin qP, star (1 : ℂ) * 1 = 1
    simp
  | _ + 1, τ => isometry_submatrix _ _ (orderedProductChart_isometry _ _ (linesChart_iso (Fin.init τ))
      (Lp.lineIso _))

/-- The chart of a block of lines vanishes on coordinates whose shore sides do not match the shores
of the line word. -/
theorem linesChart_typed : ∀ {p : ℕ} (τ : Fin p → D.sorts) (z : Fin (len (Lp.linesWord τ)) → Fin qP ⊕ Fin qP),
    ¬ (∀ j, shoreSide (z j) = shores (Lp.linesWord τ) j) → ∀ x, Lp.linesChart τ z x = 0
  | 0, _, _, hz, _ => absurd (fun j => j.elim0) hz
  | _ + 1, τ, z, hz, x => orderedProductChart_typed (Lp.linesWord (Fin.init τ)) (Lp.lineWord (τ (Fin.last _))) _ _
      (linesChart_typed (Fin.init τ)) (Lp.lineTyped _) z hz (Lp.snocLines τ x)

/-- The identity of a block of lines is in the current code map bank. -/
theorem linesChart_wire : ∀ {p : ℕ} (τ : Fin p → D.sorts),
    (1 : Matrix (Lp.LinesTup τ) (Lp.LinesTup τ) ℂ) ∈ Rp.currentCodeMapBank (shores (Lp.linesWord τ))
      (shores (Lp.linesWord τ)) (currents (Lp.linesWord τ)) (currents (Lp.linesWord τ)) (Lp.linesChart τ)
      (Lp.linesChart τ)
  | 0, τ => by
    let e : Lp.LinesTup τ ≃ Unit := ⟨fun _ => (), fun _ i => i.elim0, fun _ => funext fun i => i.elim0,
      fun _ => rfl⟩
    have h := Rp.currentCodeMapBank_recastCuts Lp.emptyWire rfl rfl rfl rfl rfl rfl e e rfl rfl
    rwa [Matrix.submatrix_one_equiv] at h
  | _ + 1, τ => by
    have pair := Rp.currentCodeMapBank_parallel (linesChart_wire (Fin.init τ)) (Lp.lineWire (τ (Fin.last _)))
    rw [Matrix.one_kronecker_one] at pair
    have h := Rp.currentCodeMapBank_recastCuts (u' := shores (Lp.linesWord τ))
      (v' := shores (Lp.linesWord τ)) (p' := currents (Lp.linesWord τ))
      (q' := currents (Lp.linesWord τ)) (A' := Lp.linesChart τ) (B' := Lp.linesChart τ) pair rfl rfl
      (shores_tensor _ _).symm (shores_tensor _ _).symm (currents_tensor _ _).symm (currents_tensor _ _).symm
      (Lp.snocLines τ) (Lp.snocLines τ) rfl rfl
    rwa [Matrix.submatrix_one_equiv] at h

end LinesPlacement

variable (T : Type) [Fintype T] [DecidableEq T]

/-- **A member frame placed on a palette** (Theorem 14.1): the lines and letters (`LinesPlacement`) and the frame on a
word with an isometric chart of the frame coordinates `T`, vanishing off the typed tuples, whose identity is a
member. -/
structure LinePlacement extends LinesPlacement D sortP (Rp := Rp) where
  frameWord : Word (Letter Rp)
  frameChart : Matrix (Fin (len frameWord) → Fin qP ⊕ Fin qP) T ℂ
  frame_iso : frameChartᴴ * frameChart = 1
  frameTyped : ∀ z, ¬ (∀ j, shoreSide (z j) = shores frameWord j) → ∀ x, frameChart z x = 0
  frame_wire : (1 : Matrix T T ℂ) ∈ Rp.currentCodeMapBank (shores frameWord) (shores frameWord)
    (currents frameWord) (currents frameWord) frameChart frameChart

namespace LinePlacement

variable {D sortP T} (Lp : LinePlacement D sortP T (Rp := Rp))

/-- **The coordinates of a reference with a block**: a frame coordinate and a tuple of line coordinates. -/
def blockEquiv {p : ℕ} (τ : Fin p → D.sorts) :
    Fin (Fintype.card (SlotPB D sortP (T := T) τ)) ≃ T × Lp.LinesTup τ :=
  (slotPB D sortP τ).trans ((Equiv.refl _).prodCongr (Lp.pointsLines τ))

/-- **The word of a reference with a block of lines**: the frame, then the lines. -/
abbrev blockWord {p : ℕ} (τ : Fin p → D.sorts) : Word (Letter Rp) := .tensor Lp.frameWord (Lp.linesWord τ)

/-- **The chart of a reference with a block of lines.** -/
def blockChart {p : ℕ} (τ : Fin p → D.sorts) :
    Matrix (Fin (len (Lp.blockWord τ)) → Fin qP ⊕ Fin qP) (Fin (Fintype.card (SlotPB D sortP (T := T) τ))) ℂ :=
  (orderedProductChart Lp.frameChart (Lp.linesChart τ)).submatrix id (Lp.blockEquiv τ)

/-- The block chart is an isometry. -/
theorem blockChart_iso {p : ℕ} (τ : Fin p → D.sorts) : (Lp.blockChart τ)ᴴ * Lp.blockChart τ = 1 :=
  isometry_submatrix _ _ (orderedProductChart_isometry _ _ Lp.frame_iso (Lp.linesChart_iso τ))

/-- The block chart vanishes on coordinates whose shore sides do not match the shores of the block
word. -/
theorem blockChart_typed {p : ℕ} (τ : Fin p → D.sorts) (z : Fin (len (Lp.blockWord τ)) → Fin qP ⊕ Fin qP)
    (hz : ¬ (∀ j, shoreSide (z j) = shores (Lp.blockWord τ) j)) (x) : Lp.blockChart τ z x = 0 :=
  orderedProductChart_typed Lp.frameWord (Lp.linesWord τ) _ _ Lp.frameTyped (Lp.linesChart_typed τ) z hz _

/-- The identity of a block is in the current code map bank. -/
theorem blockChart_wire {p : ℕ} (τ : Fin p → D.sorts) :
    (1 : Matrix _ _ ℂ) ∈ Rp.currentCodeMapBank (shores (Lp.blockWord τ)) (shores (Lp.blockWord τ))
      (currents (Lp.blockWord τ)) (currents (Lp.blockWord τ)) (Lp.blockChart τ) (Lp.blockChart τ) := by
  have pair := Rp.currentCodeMapBank_parallel Lp.frame_wire (Lp.linesChart_wire τ)
  rw [Matrix.one_kronecker_one] at pair
  have h := Rp.currentCodeMapBank_recastCuts (u' := shores (Lp.blockWord τ))
    (v' := shores (Lp.blockWord τ)) (p' := currents (Lp.blockWord τ))
    (q' := currents (Lp.blockWord τ)) (A' := Lp.blockChart τ) (B' := Lp.blockChart τ) pair rfl rfl
    (by rw [shores_tensor]; rfl) (by rw [shores_tensor]; rfl)
    (by rw [currents_tensor]; rfl) (by rw [currents_tensor]; rfl)
    (Lp.blockEquiv τ) (Lp.blockEquiv τ) rfl rfl
  rwa [Matrix.submatrix_one_equiv] at h

include Lp in
/-- **The placement of the letters of the member frame**: a reference with a block on `blockWord`, a letter of the
datum on its word. -/
def placement : BankLetters (lineDimAlphabet D sortP T) Rp where
  word
    | .inl x => Lp.blockWord x.2
    | .inr a => Lp.letterWord a
  chart
    | .inl x => Lp.blockChart x.2
    | .inr a => Lp.letterChart a
  typed
    | .inl x => Lp.blockChart_typed x.2
    | .inr a => Lp.letterTyped a
  iso
    | .inl x => Lp.blockChart_iso x.2
    | .inr a => Lp.letterIso a
  wire
    | .inl x => Lp.blockChart_wire x.2
    | .inr a => Lp.letterWire a

end LinePlacement

end Lines

variable {L : ExactFieldPresentation} (D : RecordDatum L) (F : CodeFamily D.sorts)

/-- **The typed points of a block are its tuples.** -/
def typedPointsEquiv {p : ℕ} (τ : Fin p → D.sorts) : TypedPoints D (Sigma.fst : F.Pt → D.sorts) τ ≃ F.Tup τ where
  toFun x l := cast (congrArg F.X (x.2 l)) (x.1 l).2
  invFun y := ⟨fun l => ⟨τ l, y l⟩, fun _ => rfl⟩
  left_inv x := by
    obtain ⟨x, hx⟩ := x
    refine Subtype.ext (funext fun l => ?_)
    change (⟨τ l, cast (congrArg F.X (hx l)) (x l).2⟩ : F.Pt) = x l
    have key : ∀ (c : F.Pt) (h : c.1 = τ l), (⟨τ l, cast (congrArg F.X h) c.2⟩ : F.Pt) = c := by
      intro c h
      obtain ⟨s, c⟩ := c
      dsimp only at h ⊢
      subst h
      rfl
    exact key (x l) (hx l)
  right_inv _ := rfl

/-- **The points of a sort are the line coordinates of that sort.** -/
def ptLinesEquiv (s : D.sorts) : {c : F.Pt // (Sigma.fst : F.Pt → D.sorts) c = s} ≃ F.X s where
  toFun c := cast (congrArg F.X c.2) c.1.2
  invFun x := ⟨⟨s, x⟩, rfl⟩
  left_inv c := by
    obtain ⟨⟨t, x⟩, h⟩ := c
    dsimp only at h
    subst h
    rfl
  right_inv _ := rfl

/-- **The points of a code family as the line coordinates of a member frame**: the points of each sort. -/
def codeLineCoords : LineCoords D (Sigma.fst : F.Pt → D.sorts) where
  LineX := F.X
  lineEquiv := ptLinesEquiv D F

variable {n : ℕ} (sort : Fin (n + 2) → D.sorts)

/-- **The coordinates of a reference with a block**: a frame tuple and a tuple of points on the lines. -/
def blockEquiv {p : ℕ} (τ : Fin p → D.sorts) :
    Fin (Fintype.card (SlotPB D (Sigma.fst : F.Pt → D.sorts) (T := F.Tup sort) τ)) ≃ F.Tup sort × F.Tup τ :=
  (slotPB D (Sigma.fst : F.Pt → D.sorts) τ).trans ((Equiv.refl _).prodCongr (typedPointsEquiv D F τ))

variable {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr}

/-- **Codes and letters placed on a palette** (Theorem 14.1): words and isometric charts vanishing off the typed tuples,
whose identities are members, and the identity of the empty word as a member. -/
structure SlotPlacementData where
  codeWord : D.sorts → Word (Letter Rp)
  codeChart : ∀ s, Matrix (Fin (len (codeWord s)) → Fin qP ⊕ Fin qP) (F.X s) ℂ
  codeIso : ∀ s, (codeChart s)ᴴ * codeChart s = 1
  codeTyped : ∀ s z, ¬ (∀ j, shoreSide (z j) = shores (codeWord s) j) → ∀ x, codeChart s z x = 0
  codeWire : ∀ s, (1 : Matrix (F.X s) (F.X s) ℂ) ∈ Rp.currentCodeMapBank (shores (codeWord s))
    (shores (codeWord s)) (currents (codeWord s)) (currents (codeWord s)) (codeChart s) (codeChart s)
  letterWord : Fin D.letters → Word (Letter Rp)
  letterChart : ∀ a, Matrix (Fin (len (letterWord a)) → Fin qP ⊕ Fin qP) (Fin (D.letterDim a)) ℂ
  letterIso : ∀ a, (letterChart a)ᴴ * letterChart a = 1
  letterTyped : ∀ a z, ¬ (∀ j, shoreSide (z j) = shores (letterWord a) j) → ∀ x, letterChart a z x = 0
  letterWire : ∀ a, (1 : Matrix (Fin (D.letterDim a)) (Fin (D.letterDim a)) ℂ) ∈ Rp.currentCodeMapBank
    (shores (letterWord a)) (shores (letterWord a)) (currents (letterWord a)) (currents (letterWord a))
    (letterChart a) (letterChart a)
  emptyWire : (1 : Matrix Unit Unit ℂ) ∈ Rp.currentCodeMapBank (shores (.empty : Word (Letter Rp)))
    (shores (.empty : Word (Letter Rp))) (currents (.empty : Word (Letter Rp)))
    (currents (.empty : Word (Letter Rp))) (emptyChart qP) (emptyChart qP)

namespace SlotPlacementData

variable {D F} (S : SlotPlacementData D F (Rp := Rp))

/-- **The codes and letters of a placement as the lines and letters of a placement of the member frame.** -/
def toLines : LinesPlacement D (Sigma.fst : F.Pt → D.sorts) (Rp := Rp) where
  toLineCoords := codeLineCoords D F
  lineWord := S.codeWord
  lineChart := S.codeChart
  lineIso := S.codeIso
  lineTyped := S.codeTyped
  lineWire := S.codeWire
  letterWord := S.letterWord
  letterChart := S.letterChart
  letterIso := S.letterIso
  letterTyped := S.letterTyped
  letterWire := S.letterWire
  emptyWire := S.emptyWire

/-- The tuples of a block of lines with one more line: the tuples of the first lines and a point on the last. -/
def snocTup {p : ℕ} (τ : Fin (p + 1) → D.sorts) : F.Tup τ ≃ F.Tup (Fin.init τ) × F.X (τ (Fin.last p)) where
  toFun y := (Fin.init y, y (Fin.last p))
  invFun yc := Fin.snoc (α := fun i => F.X (τ i)) yc.1 yc.2
  left_inv y := Fin.snoc_init_self (α := fun i => F.X (τ i)) y
  right_inv yc := by
    obtain ⟨y, c⟩ := yc
    exact Prod.ext (Fin.init_snoc (α := fun i => F.X (τ i)) (p := y) (x := c))
      (Fin.snoc_last (α := fun i => F.X (τ i)) (p := y) (x := c))

/-- The word of the code lines of the sorts `τ`, the last line outermost. -/
abbrev linesWord {p : ℕ} (τ : Fin p → D.sorts) : Word (Letter Rp) := S.toLines.linesWord τ

/-- The chart of the code lines of the sorts `τ`. -/
abbrev linesChart {p : ℕ} (τ : Fin p → D.sorts) :
    Matrix (Fin (len (S.linesWord τ)) → Fin qP ⊕ Fin qP) (F.Tup τ) ℂ :=
  S.toLines.linesChart τ

/-- The word of the frame on the slots. -/
abbrev frameWord : Word (Letter Rp) := frameCableWord (fun i => S.codeWord (sort i))

/-- The chart of the frame on the slots. -/
abbrev frameChart : Matrix (Fin (len (S.frameWord sort)) → Fin qP ⊕ Fin qP) (F.Tup sort) ℂ :=
  frameCableChart (fun i => S.codeWord (sort i)) (fun i => S.codeChart (sort i))

/-- **The word of a reference with a block of code lines**: the frame cable, then the line cable. -/
abbrev blockWord {p : ℕ} (τ : Fin p → D.sorts) : Word (Letter Rp) := .tensor (S.frameWord sort) (S.linesWord τ)

/-- **The chart of a reference with a block of code lines.** -/
def blockChart {p : ℕ} (τ : Fin p → D.sorts) :
    Matrix (Fin (len (S.blockWord sort τ)) → Fin qP ⊕ Fin qP)
      (Fin (Fintype.card (SlotPB D (Sigma.fst : F.Pt → D.sorts) (T := F.Tup sort) τ))) ℂ :=
  (orderedProductChart (S.frameChart sort) (S.linesChart τ)).submatrix id (blockEquiv D F sort τ)

/-- The chart of a block of codes is an isometry. -/
theorem linesChart_iso {p : ℕ} (τ : Fin p → D.sorts) : (S.linesChart τ)ᴴ * S.linesChart τ = 1 :=
  S.toLines.linesChart_iso τ

/-- The chart of a block of codes vanishes on coordinates whose shore sides do not match the shores
of the code word. -/
theorem linesChart_typed {p : ℕ} (τ : Fin p → D.sorts) (z : Fin (len (S.linesWord τ)) → Fin qP ⊕ Fin qP)
    (hz : ¬ (∀ j, shoreSide (z j) = shores (S.linesWord τ) j)) (x) : S.linesChart τ z x = 0 :=
  S.toLines.linesChart_typed τ z hz x

/-- The identity of a block of codes is in the current code map bank. -/
theorem linesChart_wire {p : ℕ} (τ : Fin p → D.sorts) :
    (1 : Matrix (F.Tup τ) (F.Tup τ) ℂ) ∈ Rp.currentCodeMapBank (shores (S.linesWord τ)) (shores (S.linesWord τ))
      (currents (S.linesWord τ)) (currents (S.linesWord τ)) (S.linesChart τ) (S.linesChart τ) :=
  S.toLines.linesChart_wire τ

/-- **The placement of a code family as a placement of the member frame of its slots.** -/
def toLine : LinePlacement D (Sigma.fst : F.Pt → D.sorts) (F.Tup sort) (Rp := Rp) where
  toLinesPlacement := S.toLines
  frameWord := S.frameWord sort
  frameChart := S.frameChart sort
  frame_iso := frameCableChart_isometry _ _ (fun i => S.codeIso (sort i))
  frameTyped := frameCableChart_typed _ _ (fun i => S.codeTyped (sort i))
  frame_wire := frameCableChart_wire _ _ (fun i => S.codeWire (sort i))

/-- The block chart is an isometry. -/
theorem blockChart_iso {p : ℕ} (τ : Fin p → D.sorts) : (S.blockChart sort τ)ᴴ * S.blockChart sort τ = 1 :=
  (S.toLine sort).blockChart_iso τ

/-- The block chart vanishes on coordinates whose shore sides do not match the shores of the block
word. -/
theorem blockChart_typed {p : ℕ} (τ : Fin p → D.sorts) (z : Fin (len (S.blockWord sort τ)) → Fin qP ⊕ Fin qP)
    (hz : ¬ (∀ j, shoreSide (z j) = shores (S.blockWord sort τ) j)) (x) : S.blockChart sort τ z x = 0 :=
  (S.toLine sort).blockChart_typed τ z hz x

/-- The identity of a block is in the current code map bank. -/
theorem blockChart_wire {p : ℕ} (τ : Fin p → D.sorts) :
    (1 : Matrix _ _ ℂ) ∈ Rp.currentCodeMapBank (shores (S.blockWord sort τ)) (shores (S.blockWord sort τ))
      (currents (S.blockWord sort τ)) (currents (S.blockWord sort τ)) (S.blockChart sort τ) (S.blockChart sort τ) :=
  (S.toLine sort).blockChart_wire τ

/-- **The placement of the letters of the member frame**: a reference with a block on `blockWord`, a letter of the
datum on its word. -/
def placement : BankLetters (slotDimAlphabet D F sort) Rp where
  word
    | .inl x => S.blockWord sort x.2
    | .inr a => S.letterWord a
  chart
    | .inl x => S.blockChart sort x.2
    | .inr a => S.letterChart a
  typed
    | .inl x => S.blockChart_typed sort x.2
    | .inr a => S.letterTyped a
  iso
    | .inl x => S.blockChart_iso sort x.2
    | .inr a => S.letterIso a
  wire
    | .inl x => S.blockChart_wire sort x.2
    | .inr a => S.letterWire a

end SlotPlacementData

end SymPlGH.Evaluation.Odd.Record
