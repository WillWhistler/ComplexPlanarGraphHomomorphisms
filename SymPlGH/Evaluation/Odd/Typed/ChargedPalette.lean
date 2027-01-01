module

public import SymPlGH.Evaluation.Odd.Typed.ChargeCoupons
public import SymPlGH.Evaluation.Odd.Record.ChargedFrame

/-!
# The charged letters on the palette

Lemma 15.6 (the charge objects `V_(s,u)`), Lemma 15.7 (the coupons of the vertex expansion),
Theorem 15.11 (the charged carriers at their currents).

The letter `l(s, d)` of the odd datum (a degree `d` of charge `g` modulo the period `N`, both orders of the palette
dividing `N`) is the typed letter of shore `s` at current `g` on that shore (`chargeCurrent`, `chargeLetter`), and a
word of letters the corresponding typed word (`chargeWord`), whose coordinates are those of the word of the datum. A
palette map on single letters gives one on these words, the empty word closing each word (`IsPaletteMap.close_in`,
`IsPaletteMap.closeOut`, `IsPaletteMap.close_pair_in`, `IsPaletteMap.close_pair_out`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Typed

open SymPlGH.TwoSorted SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix
open scoped BigOperators Kronecker Matrix

variable {q : ℕ} {P : Presentation q q} (R : ResiduePalette P) (N : ℕ) [NeZero N]
  (hL : R.leftOrder ∣ N) (hR : R.rightOrder ∣ N)

/-- **The current of a charged letter**: the charge read modulo the order of its shore, on that shore. -/
def chargeCurrent : Bool → ZMod N → R.PortCurrent
  | false, g => (ZMod.castHom hL (ZMod R.leftOrder) g, 0)
  | true, g => (0, ZMod.castHom hR (ZMod R.rightOrder) g)

/-- **The typed letter of a letter of the odd datum**: its shore and the current of its charge. -/
def chargeLetter (a : Fin (Record.Charged.dLetters N)) : Letter R :=
  ((Record.Charged.dletterEquiv N a).1,
    chargeCurrent R N hL hR (Record.Charged.dletterEquiv N a).1 (Record.Charged.dletterEquiv N a).2.charge)

/-- **The typed word of a word of letters of the odd datum.** -/
def chargeWord : List (Fin (Record.Charged.dLetters N)) → Word (Letter R)
  | [] => .empty
  | a :: w => .tensor (.letter (chargeLetter R N hL hR a)) (chargeWord w)

/-- The coordinates of the typed word of a word of charged letters are those of the word. -/
def chargeWordIndex : (l : List (Fin (Record.Charged.dLetters N))) →
    Index (fun _ : Letter R => q) (chargeWord R N hL hR l) ≃
      Record.WordIdx (fun _ : Fin (Record.Charged.dLetters N) => q) l
  | [] => Equiv.refl _
  | _ :: w => Equiv.prodCongr (Equiv.refl _) (chargeWordIndex w)

/-- The charge letter of a degree is its shore with the charge current. -/
theorem chargeLetter_letter (s : Bool) (d : Record.Degree N) :
    chargeLetter R N hL hR (Record.Charged.dletter N s d) = (s, chargeCurrent R N hL hR s d.charge) := by
  simp [chargeLetter, Record.Charged.dletterEquiv_dletter]

/-- The charge current is additive. -/
theorem chargeCurrent_add (s : Bool) (a b : ZMod N) :
    chargeCurrent R N hL hR s (a + b) = chargeCurrent R N hL hR s a + chargeCurrent R N hL hR s b := by
  cases s <;> simp only [chargeCurrent, map_add, Prod.mk_add_mk, add_zero]

/-- The charge current of a negative is the negative. -/
theorem chargeCurrent_neg (s : Bool) (a : ZMod N) :
    chargeCurrent R N hL hR s (-a) = -chargeCurrent R N hL hR s a := by
  cases s <;> simp only [chargeCurrent, map_neg, Prod.neg_mk, neg_zero]

variable {R} (emb : P.field.K →+* ℂ)

/-- The reading of a diagram is a palette map. -/
theorem isPaletteMap_read' {X Y : Word (Letter R)} (D : Diagram (typedAlphabet R emb).Gen X Y) :
    IsPaletteMap emb ((typedAlphabet R emb).read' D) :=
  ⟨D, 1, one_ne_zero, (one_smul _ _).symm⟩

variable {emb}

/-- Being a palette map transfers along equality. -/
theorem IsPaletteMap.of_eq {X Y : Word (Letter R)} {M M' : Mat (fun _ : Letter R => q) X Y}
    (h : IsPaletteMap emb M') (e : M = M') : IsPaletteMap emb M :=
  e ▸ h

/-- A palette map closed by the empty word at its output. -/
theorem IsPaletteMap.closeOut {X Y : Word (Letter R)} {M : Mat (fun _ : Letter R => q) X Y}
    (h : IsPaletteMap emb M) :
    IsPaletteMap emb (X := X) (Y := .tensor Y .empty) (Matrix.of fun y x => M y.1 x) := by
  convert h.comp (isPaletteMap_read' emb (Diagram.adjoint (Diagram.unitR Y))) using 1
  ext ⟨y, u⟩ x
  change _ = ((ofEquiv (Equiv.prodUnique (Index (fun _ : Letter R => q) Y) Unit))ᴴ * M) (y, u) x
  rw [ofEquiv_adj, ofEquiv_mul]
  rfl

/-- A palette map closed by the empty word at its input. -/
theorem IsPaletteMap.close_in {X Y : Word (Letter R)} {M : Mat (fun _ : Letter R => q) X Y}
    (h : IsPaletteMap emb M) :
    IsPaletteMap emb (X := .tensor X .empty) (Y := Y) (Matrix.of fun y x => M y x.1) := by
  convert (isPaletteMap_read' emb (Diagram.unitR X)).comp h using 1
  ext y ⟨x, u⟩
  change _ = (M * ofEquiv (Equiv.prodUnique (Index (fun _ : Letter R => q) X) Unit)) y (x, u)
  rw [mul_ofEquiv]
  rfl

/-- A palette map whose output is two letters, closed by the empty word. -/
theorem IsPaletteMap.close_pair_out {X : Word (Letter R)} {a b : Letter R}
    {M : Mat (fun _ : Letter R => q) X (.tensor (.letter a) (.letter b))} (h : IsPaletteMap emb M) :
    IsPaletteMap emb (X := X) (Y := .tensor (.letter a) (.tensor (.letter b) .empty))
      (Matrix.of fun y x => M (y.1, y.2.1) x) := by
  convert h.comp (isPaletteMap_read' emb
    (Diagram.adjoint (Diagram.tensor (Diagram.id (.letter a)) (Diagram.unitR (.letter b))))) using 1
  ext ⟨y₁, y₂, u⟩ x
  change _ = (((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ ofEquiv (Equiv.prodUnique (Fin q) Unit))ᴴ * M) (y₁, y₂, u) x
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ofEquiv_adj, Matrix.mul_apply,
    Finset.sum_eq_single (y₁, y₂) (fun z _ hz => by
      obtain ⟨z₁, z₂⟩ := z
      by_cases h₁ : y₁ = z₁
      · subst h₁
        have h₂ : z₂ ≠ y₂ := fun e => hz (by rw [e])
        simp [Matrix.kroneckerMap_apply, ofEquiv_apply, Ne.symm h₂]
      · simp [Matrix.kroneckerMap_apply, h₁]) (by simp)]
  simp [Matrix.kroneckerMap_apply, ofEquiv_apply]

/-- A palette map whose input is two letters, closed by the empty word. -/
theorem IsPaletteMap.close_pair_in {Y : Word (Letter R)} {a b : Letter R}
    {M : Mat (fun _ : Letter R => q) (.tensor (.letter a) (.letter b)) Y} (h : IsPaletteMap emb M) :
    IsPaletteMap emb (X := .tensor (.letter a) (.tensor (.letter b) .empty)) (Y := Y)
      (Matrix.of fun y x => M y (x.1, x.2.1)) := by
  convert (isPaletteMap_read' emb
    (Diagram.tensor (Diagram.id (.letter a)) (Diagram.unitR (.letter b)))).comp h using 1
  ext y ⟨x₁, x₂, u⟩
  change _ = (M * ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ ofEquiv (Equiv.prodUnique (Fin q) Unit))) y (x₁, x₂, u)
  rw [Matrix.mul_apply, Finset.sum_eq_single (x₁, x₂) (fun z _ hz => by
      obtain ⟨z₁, z₂⟩ := z
      by_cases h₁ : z₁ = x₁
      · subst h₁
        have h₂ : z₂ ≠ x₂ := fun e => hz (by rw [e])
        simp [Matrix.kroneckerMap_apply, ofEquiv_apply, h₂]
      · simp [Matrix.kroneckerMap_apply, h₁]) (by simp)]
  simp [Matrix.kroneckerMap_apply, ofEquiv_apply]

/-! ## The coupons of the charged table as palette maps -/

section Coupons

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.ExpansionCoupons


/-- The unit state of a neutral letter is a palette map. -/
theorem isPaletteMap_unitState {a : Letter R} {s : Bool} {c : R.PortCurrent} (ha : a = (s, c))
    (hc : R.CurrentNeutral s c) :
    IsPaletteMap emb (X := .empty) (Y := .tensor (.letter a) .empty) (unitStateMat q) := by
  subst ha
  exact (isPaletteMap_unit s hc).closeOut

/-- The counit of a neutral letter is a palette map. -/
theorem isPaletteMap_counitLetter {a : Letter R} {s : Bool} {c : R.PortCurrent} (ha : a = (s, c))
    (hc : R.CurrentNeutral s c) :
    IsPaletteMap emb (X := .tensor (.letter a) .empty) (Y := .empty) (counitMat q) := by
  subst ha
  exact (isPaletteMap_counit s hc).close_in

/-- The node map of the theta data is a palette map. -/
theorem isPaletteMap_node (T : ThetaData R emb) {x y z : Letter R} {s : Bool} {a b : R.PortCurrent} (hx : x = (s, a + b))
    (hy : y = (s, a)) (hz : z = (s, b)) :
    IsPaletteMap emb (X := .tensor (.letter x) .empty) (Y := .tensor (.letter y) (.tensor (.letter z) .empty))
      (nodeMat q) := by
  subst hx hy hz
  exact (isPaletteMap_coproduct T s a b).close_pair_out.close_in

/-- The adjoint node map of the theta data is a palette map. -/
theorem isPaletteMap_nodeAdj (T : ThetaData R emb) {x y z : Letter R} {s : Bool} {a b : R.PortCurrent} (hx : x = (s, a + b))
    (hy : y = (s, a)) (hz : z = (s, b)) :
    IsPaletteMap emb (X := .tensor (.letter y) (.tensor (.letter z) .empty)) (Y := .tensor (.letter x) .empty)
      (nodeAdjMat q) := by
  subst hx hy hz
  exact (isPaletteMap_product T s a b).close_pair_in.closeOut

/-- An effect from a palette state with the conjugate values. -/
theorem isPaletteMap_fieldEffect {a : Letter R} {s : Bool} {c : R.PortCurrent} (ha : a = (s, c))
    (f : Fin q → ℂ) (hσ : IsPaletteMap emb (X := .empty) (Y := .letter (s, c)) (Matrix.of fun y _ => star (f y))) :
    IsPaletteMap emb (X := .tensor (.letter a) .empty) (Y := .empty) (fieldMat f) := by
  subst ha
  convert hσ.adjoint.close_in using 1
  ext u x
  simp [fieldMat, Matrix.conjTranspose_apply]

/-- The edge map of the right shore, the block read with the right colour first. -/
theorem isPaletteMap_edgeMap_right {x y : Letter R} {u o : R.PortCurrent} (hx : x = (true, u))
    (hy : y = (false, o)) (hu : u.2 = -1) (ho : o.1 = 1) {c : ℂ} (hc : c ≠ 0) :
    IsPaletteMap emb (X := .tensor (.letter x) .empty) (Y := .tensor (.letter y) .empty)
      (edgeMapMat c (fun x y => emb (blockAt P true x y))) := by
  subst hx hy
  convert ((isPaletteMap_sourceTurn (emb := emb) hu ho).smul hc).close_in.closeOut using 1
  ext ⟨y, _⟩ ⟨x, _⟩
  simp [edgeMapMat, blockAt]

/-- The edge map of the left shore. -/
theorem isPaletteMap_edgeMap_left {x y : Letter R} {u o : R.PortCurrent} (hx : x = (false, u))
    (hy : y = (true, o)) (hu : u.1 = -1) (ho : o.2 = 1) {c : ℂ} (hc : c ≠ 0) :
    IsPaletteMap emb (X := .tensor (.letter x) .empty) (Y := .tensor (.letter y) .empty)
      (edgeMapMat c (fun x y => emb (blockAt P false x y))) := by
  subst hx hy
  convert ((isPaletteMap_sourceTurnTranspose (emb := emb) hu ho).smul hc).close_in.closeOut using 1
  ext ⟨y, _⟩ ⟨x, _⟩
  simp [edgeMapMat, blockAt]

/-- The conjugate edge map of the right shore: the adjoint of the edge of the left shore. -/
theorem isPaletteMap_conjEdgeMap_right {x y : Letter R} {u o : R.PortCurrent} (hx : x = (true, u))
    (hy : y = (false, o)) (hu : u.2 = 1) (ho : o.1 = -1) {c : ℂ} (hc : c ≠ 0) :
    IsPaletteMap emb (X := .tensor (.letter x) .empty) (Y := .tensor (.letter y) .empty)
      (edgeMapMat (star c) (fun x y => star (emb (blockAt P true x y)))) := by
  subst hx hy
  convert ((isPaletteMap_sourceTurnTranspose (emb := emb) ho hu).adjoint.smul
    (star_ne_zero.mpr hc)).close_in.closeOut using 1
  ext ⟨y, _⟩ ⟨x, _⟩
  simp [edgeMapMat, blockAt, Matrix.conjTranspose_apply]

/-- The conjugate edge map of the left shore: the adjoint of the edge of the right shore. -/
theorem isPaletteMap_conjEdgeMap_left {x y : Letter R} {u o : R.PortCurrent} (hx : x = (false, u))
    (hy : y = (true, o)) (hu : u.1 = 1) (ho : o.2 = -1) {c : ℂ} (hc : c ≠ 0) :
    IsPaletteMap emb (X := .tensor (.letter x) .empty) (Y := .tensor (.letter y) .empty)
      (edgeMapMat (star c) (fun x y => star (emb (blockAt P false x y)))) := by
  subst hx hy
  convert ((isPaletteMap_sourceTurn (emb := emb) ho hu).adjoint.smul
    (star_ne_zero.mpr hc)).close_in.closeOut using 1
  ext ⟨y, _⟩ ⟨x, _⟩
  simp [edgeMapMat, blockAt, Matrix.conjTranspose_apply]

/-- A map into one letter followed by the cap closing that letter with its dual. -/
theorem isPaletteMap_capAfter (T : ThetaData R emb) {a : Letter R} {s : Bool} {u : R.PortCurrent}
    {E : Mat (fun _ : Letter R => q) (.letter a) (.letter (s, u))} (hE : IsPaletteMap emb E) :
    IsPaletteMap emb (X := .tensor (.letter a) (.letter (s, -u))) (Y := .empty)
      (Matrix.of fun _ xy => E xy.2 xy.1) := by
  convert (hE.tensor (isPaletteMap_one (emb := emb) (.letter (s, -u)))).comp (isPaletteMap_cap T s u) using 1
  ext v ⟨x, y⟩
  change _ = ∑ zz : Fin q × Fin q, (if zz.1 = zz.2 then (1 : ℂ) else 0) *
    (E zz.1 x * (1 : Matrix (Fin q) (Fin q) ℂ) zz.2 y)
  rw [Fintype.sum_prod_type]
  simp [Matrix.one_apply]

/-- The edge cap of the right shore: the edge of the right shore closed by the cap of the left letter. -/
theorem isPaletteMap_edgeCap_right (T : ThetaData R emb) {x y : Letter R} {u o : R.PortCurrent}
    (hx : x = (true, u)) (hy : y = (false, -o)) (hu : u.2 = -1) (ho : o.1 = 1) {c : ℂ} (hc : c ≠ 0) :
    IsPaletteMap emb (X := .tensor (.letter x) (.tensor (.letter y) .empty)) (Y := .empty)
      (edgeCapMat c (fun x y => emb (blockAt P true x y))) := by
  subst hx hy
  convert ((isPaletteMap_capAfter T (isPaletteMap_sourceTurn (emb := emb) hu ho)).smul hc).close_pair_in using 1
  ext v ⟨x, y, _⟩
  simp [edgeCapMat, blockAt]

/-- The edge cap of the left shore. -/
theorem isPaletteMap_edgeCap_left (T : ThetaData R emb) {x y : Letter R} {u o : R.PortCurrent}
    (hx : x = (false, u)) (hy : y = (true, -o)) (hu : u.1 = -1) (ho : o.2 = 1) {c : ℂ} (hc : c ≠ 0) :
    IsPaletteMap emb (X := .tensor (.letter x) (.tensor (.letter y) .empty)) (Y := .empty)
      (edgeCapMat c (fun x y => emb (blockAt P false x y))) := by
  subst hx hy
  convert ((isPaletteMap_capAfter T (isPaletteMap_sourceTurnTranspose (emb := emb) hu ho)).smul hc).close_pair_in
    using 1
  ext v ⟨x, y, _⟩
  simp [edgeCapMat, blockAt]

/-- The reflected edge cap of the right shore, `[l(L, 1), l(R, 1)] → []`, conjugate values. -/
theorem isPaletteMap_reflEdgeCap_right (T : ThetaData R emb) {x y : Letter R} {u o : R.PortCurrent}
    (hx : x = (false, o)) (hy : y = (true, -u)) (hu : u.2 = -1) (ho : o.1 = 1) {c : ℂ} (hc : c ≠ 0) :
    IsPaletteMap emb (X := .tensor (.letter x) (.tensor (.letter y) .empty)) (Y := .empty)
      (Matrix.of fun _ yx => star (c * emb (blockAt P true yx.2.1 yx.1))) := by
  subst hx hy
  convert ((isPaletteMap_capAfter T (isPaletteMap_sourceTurn (emb := emb) hu ho).adjoint).smul
    (star_ne_zero.mpr hc)).close_pair_in using 1
  ext v ⟨x, y, _⟩
  simp [blockAt, Matrix.conjTranspose_apply]

/-- The reflected edge cap of the left shore, `[l(R, 1), l(L, 1)] → []`, conjugate values. -/
theorem isPaletteMap_reflEdgeCap_left (T : ThetaData R emb) {x y : Letter R} {u o : R.PortCurrent}
    (hx : x = (true, o)) (hy : y = (false, -u)) (hu : u.1 = -1) (ho : o.2 = 1) {c : ℂ} (hc : c ≠ 0) :
    IsPaletteMap emb (X := .tensor (.letter x) (.tensor (.letter y) .empty)) (Y := .empty)
      (Matrix.of fun _ yx => star (c * emb (blockAt P false yx.2.1 yx.1))) := by
  subst hx hy
  convert ((isPaletteMap_capAfter T (isPaletteMap_sourceTurnTranspose (emb := emb) hu ho).adjoint).smul
    (star_ne_zero.mpr hc)).close_pair_in using 1
  ext v ⟨x, y, _⟩
  simp [blockAt, Matrix.conjTranspose_apply]

/-- The leg expansion by a palette state `σ` on the first letter. -/
theorem isPaletteMap_legIn {x y z : Letter R} (hy : y = z) {σ : Fin q → ℂ}
    (hσ : IsPaletteMap emb (X := .empty) (Y := .letter x) (Matrix.of fun y _ => σ y)) :
    IsPaletteMap emb (X := .tensor (.letter z) .empty) (Y := .tensor (.letter x) (.tensor (.letter y) .empty))
      (legInMat σ) := by
  subst hy
  convert (isPaletteMap_stateLeft (c := y) hσ).close_pair_out.close_in using 1
  ext ⟨y, z, _⟩ ⟨x, _⟩
  rfl

/-- The outgoing leg map of a palette vector is a palette map. -/
theorem isPaletteMap_legOut {x y z : Letter R} (hy : y = z) {σ : Fin q → ℂ}
    (hσ : IsPaletteMap emb (X := .empty) (Y := .letter x) (Matrix.of fun y _ => σ y)) :
    IsPaletteMap emb (X := .tensor (.letter x) (.tensor (.letter y) .empty)) (Y := .tensor (.letter z) .empty)
      (legOutMat σ) :=
  (isPaletteMap_legIn hy hσ).adjoint

/-- The reflected leg expansion: the letter kept first, the conjugate state `τ` on the second letter. -/
theorem isPaletteMap_reflLegIn {x y z : Letter R} (hx : x = z) {τ : Fin q → ℂ}
    (hτ : IsPaletteMap emb (X := .empty) (Y := .letter y) (Matrix.of fun y _ => τ y)) :
    IsPaletteMap emb (X := .tensor (.letter z) .empty) (Y := .tensor (.letter x) (.tensor (.letter y) .empty))
      (Matrix.of fun zy x => τ zy.2.1 * if zy.1 = x.1 then 1 else 0) := by
  subst hx
  convert ((isPaletteMap_one (emb := emb) (.letter x)).tensor hτ).close_pair_out using 1
  ext ⟨z, y, _⟩ ⟨x, _⟩
  simp [Matrix.kroneckerMap_apply, Matrix.one_apply, mul_comm]

/-- The reflected outgoing leg map of a palette vector is a palette map. -/
theorem isPaletteMap_reflLegOut {x y z : Letter R} (hx : x = z) {τ : Fin q → ℂ}
    (hτ : IsPaletteMap emb (X := .empty) (Y := .letter y) (Matrix.of fun y _ => τ y)) :
    IsPaletteMap emb (X := .tensor (.letter x) (.tensor (.letter y) .empty)) (Y := .tensor (.letter z) .empty)
      (Matrix.of fun x zy => star (τ zy.2.1) * if zy.1 = x.1 then 1 else 0) := by
  convert (isPaletteMap_reflLegIn hx hτ).adjoint using 1
  ext ⟨x, _⟩ ⟨z, y, _⟩
  simp only [Matrix.of_apply, Matrix.conjTranspose_apply, star_mul']
  split_ifs <;> simp

/-- The value of a one-letter right shore word is the corresponding right field composed with the
    unary index. -/
theorem shoreWordValue_right_singleton (i : Fin P.rightFields.length) :
    shoreWordValue P true [i] = P.rightFields.get i ∘ rightUnaryIndex := by
  funext x
  rcases x with ⟨c, fits⟩
  rcases c with a | b
  · cases fits
  · exact (shoreWordValue_right [i] b).trans (by simp [gradedProductTable_apply, rightUnaryIndex])

/-- The value of a one-letter left shore word is the corresponding left field composed with the
    unary index. -/
theorem shoreWordValue_left_singleton (i : Fin P.leftFields.length) :
    shoreWordValue P false [i] = P.leftFields.get i ∘ leftUnaryIndex := by
  funext x
  rcases x with ⟨c, fits⟩
  rcases c with a | b
  · exact (shoreWordValue_left [i] a).trans (by simp [gradedProductTable_apply, leftUnaryIndex])
  · cases fits

/-- **The state of a right field label**, on the right letter of current minus its grade. -/
theorem isPaletteMap_rightLabel (m : Fin P.rightFields.length) {c : R.PortCurrent}
    (hc : c.2 = -(R.right_grade m : ZMod R.rightOrder)) :
    IsPaletteMap emb (X := .empty) (Y := .letter (true, c)) (Matrix.of fun y _ => emb (P.rightFields.get m y)) := by
  have A := shoreWordValue_right_singleton (P := P) m ▸ PlacedUnaryField.ofWord R true [m]
  refine isPaletteMap_rightField A ?_
  rw [hc]
  rfl

/-- **The state of a left field label**, on the left letter of current minus its grade. -/
theorem isPaletteMap_leftLabel (m : Fin P.leftFields.length) {c : R.PortCurrent}
    (hc : c.1 = -(R.left_grade m : ZMod R.leftOrder)) :
    IsPaletteMap emb (X := .empty) (Y := .letter (false, c)) (Matrix.of fun y _ => emb (P.leftFields.get m y)) := by
  have A := shoreWordValue_left_singleton (P := P) m ▸ PlacedUnaryField.ofWord R false [m]
  refine isPaletteMap_leftField A ?_
  rw [hc]
  rfl

end Coupons

end SymPlGH.Evaluation.Odd.Typed
