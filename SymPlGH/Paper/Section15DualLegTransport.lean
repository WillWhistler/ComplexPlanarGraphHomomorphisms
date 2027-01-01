module

public import SymPlGH.Paper.Section15DualLegCharts
public import SymPlGH.Paper.Section15StepsAssemblyConcrete

/-!
# Lemma 15.17(a): the strings of the dual leg read as strings of the shore

A string `T` of the charts with the two legs exchanged (`KindCharts.swapLegs`) is the string `T.map not` of the
charts themselves, letter by letter: the space of `T` is that of `T.map not` (`strMapEquiv`), the wire of `T` is
the wire of `T.map not` read in these coordinates (`swapLegs_legString`), and so is the passage of the coarse label
wires through it (`swapLegs_strCarrier_pass`). Hence a wire that the fine classes pass at the string `T.map not` of
`K` is a wire that they pass at the string `T` of `K.swapLegs` (`FinePasses.swapLegs`), and at the charts of the
shore with the dual leg in the place of the leg the passages of the fine classes are those of the shore through the
strings with the letters exchanged (`rowsPassK'`, `colsPassK'`, `bothSidesPassesK'`, `bothSidesFPK'`).

* `passRelabel`: a passage read in other coordinates of its carrier; the passages on the range, the commutation
  with the passages, the transparent vectors and the Yang–Baxter relation are kept (`PassageOnRange.passRelabel`,
  `CommutesPass.passRelabel`, `Transparent.passRelabel`, `ProbeHalfBraid.passRelabel`);
* `framePassage_relabel`, `adjLeft_relabel`, `adjRight_relabel`, `returnProj_relabel`: the actions of the list
  algebra on a carrier read in other coordinates;
* `FinePasses.relabel`: a wire that the fine classes pass, read in other coordinates;
* `FinePasses.swapLegs`: the passages at the strings of the exchanged charts.

Paper: Lemma 15.17(a); Lemma 15.38; Lemma 15.39; Lemma 15.68.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

/-! ### Passages read in other coordinates of the carrier -/

section Relabel

variable {X Y Z D : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
  [Fintype D] [DecidableEq D]

/-- **A passage read in other coordinates of its carrier** `e : Y ≃ X`. -/
def passRelabel (e : Y ≃ X) (c : Matrix (X × D) (D × X) ℂ) : Matrix (Y × D) (D × Y) ℂ :=
  c.submatrix (Prod.map e id) (Prod.map id e)

theorem passRelabel_apply (e : Y ≃ X) (c : Matrix (X × D) (D × X) ℂ) (i : Y × D) (j : D × Y) :
    passRelabel e c i j = c (e i.1, i.2) (j.1, e j.2) := rfl

theorem passageBlock_passRelabel (e : Y ≃ X) (c : Matrix (X × D) (D × X) ℂ) (a b : D) :
    passageBlock (passRelabel e c) a b = (passageBlock c a b).submatrix e e := rfl

theorem passRelabel_conjTranspose (e : Y ≃ X) (c : Matrix (X × D) (D × X) ℂ) :
    (passRelabel e c)ᴴ = cᴴ.submatrix (Prod.map id e) (Prod.map e id) := by
  rw [passRelabel, Matrix.conjTranspose_submatrix]

/-- Reading the same square matrix in other coordinates is multiplicative. -/
theorem sqSubmatrix_mul (e : Y ≃ X) (A B : Matrix X X ℂ) :
    (A * B).submatrix e e = A.submatrix e e * B.submatrix e e :=
  (Matrix.submatrix_mul_equiv A B e e e).symm

theorem sqSubmatrix_sum {ι : Type} [Fintype ι] (e : Y ≃ X) (A : ι → Matrix X X ℂ) :
    (∑ i, A i).submatrix e e = ∑ i, (A i).submatrix e e := by
  ext y y'
  simp [Matrix.sum_apply]

/-- **The ordered product of blocks read in other coordinates.** -/
theorem cableBlocks_passRelabel (e : Y ≃ X) : ∀ {k : ℕ} {C : Fin k → Type} [∀ i, Fintype (C i)]
    [∀ i, DecidableEq (C i)] (P : ∀ i, Matrix (X × C i) (C i × X) ℂ) (a c : ∀ i, C i),
    SymPlGH.Evaluation.Odd.Opened.cableBlocks (fun i => passRelabel e (P i)) a c =
      (SymPlGH.Evaluation.Odd.Opened.cableBlocks P a c).submatrix e e
  | 0, _, _, _, P, a, c => by
    simp [SymPlGH.Evaluation.Odd.Opened.cableBlocks, Matrix.submatrix_one_equiv]
  | k + 1, C, _, _, P, a, c => by
    rw [SymPlGH.Evaluation.Odd.Opened.cableBlocks_succ, SymPlGH.Evaluation.Odd.Opened.cableBlocks_succ,
      sqSubmatrix_mul, passageBlock_passRelabel]
    congr 1
    exact cableBlocks_passRelabel e (fun i => P i.succ) (fun i => a i.succ) (fun i => c i.succ)

/-- **The cable of passages read in other coordinates is the cable read in these coordinates.** -/
theorem cablePass_passRelabel (e : Y ≃ X) {k : ℕ} {C : Fin k → Type} [∀ i, Fintype (C i)]
    [∀ i, DecidableEq (C i)] (P : ∀ i, Matrix (X × C i) (C i × X) ℂ) :
    SymPlGH.Evaluation.Odd.Opened.cablePass (fun i => passRelabel e (P i)) =
      passRelabel e (SymPlGH.Evaluation.Odd.Opened.cablePass P) := by
  ext ⟨y, a⟩ ⟨c, z⟩
  exact congrFun (congrFun (cableBlocks_passRelabel e P a c) y) z

/-- The successive passage through `Z` and then a carrier read in other coordinates. -/
theorem successiveCarrierPassage_passRelabel_right (e : Y ≃ X) (ρ : Matrix (Z × D) (D × Z) ℂ)
    (c : Matrix (X × D) (D × X) ℂ) :
    successiveCarrierPassage ρ (passRelabel e c) =
      passRelabel (Equiv.prodCongr (Equiv.refl Z) e) (successiveCarrierPassage ρ c) := by
  ext ⟨⟨z, y⟩, a⟩ ⟨b, ⟨z', y'⟩⟩
  rfl

/-- The successive passage through a carrier read in other coordinates and then `Z`. -/
theorem successiveCarrierPassage_passRelabel_left (e : Y ≃ X) (ρ : Matrix (Z × D) (D × Z) ℂ)
    (c : Matrix (X × D) (D × X) ℂ) :
    successiveCarrierPassage (passRelabel e c) ρ =
      passRelabel (Equiv.prodCongr e (Equiv.refl Z)) (successiveCarrierPassage c ρ) := by
  ext ⟨⟨y, z⟩, a⟩ ⟨b, ⟨y', z'⟩⟩
  rfl

/-- **A passage on the range of a projection, read in other coordinates.** -/
theorem PassageOnRange.passRelabel (e : Y ≃ X) {Q : Matrix X X ℂ} {c : Matrix (X × D) (D × X) ℂ}
    (h : PassageOnRange Q c) : PassageOnRange (Q.submatrix e e) (passRelabel e c) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨?_, ?_, fun a b => ?_, fun x a b => ?_, fun a => ?_, fun x => ?_⟩
  · rw [passRelabel_conjTranspose, Section15Steps.passRelabel,
      show Prod.map e (id : D → D) = ⇑(Equiv.prodCongr e (Equiv.refl D)) from rfl, Matrix.submatrix_mul_equiv, h1]
    ext ⟨a, y⟩ ⟨b, y'⟩
    rfl
  · rw [passRelabel_conjTranspose, Section15Steps.passRelabel,
      show Prod.map (id : D → D) e = ⇑(Equiv.prodCongr (Equiv.refl D) e) from rfl, Matrix.submatrix_mul_equiv, h2]
    ext ⟨y, a⟩ ⟨y', b⟩
    rfl
  · rw [passageBlock_passRelabel, ← sqSubmatrix_mul, ← sqSubmatrix_mul, (h3 a b).1, (h3 a b).2]
    exact ⟨rfl, rfl⟩
  · simp only [passageBlock_passRelabel]
    rw [← sqSubmatrix_mul, h4]
    split_ifs <;> simp
  · simp only [passageBlock_passRelabel]
    rw [← sqSubmatrix_sum, h5]
  · simp only [passageBlock_passRelabel]
    rw [← sqSubmatrix_sum, h6]

variable {X' Y' : Type} [Fintype X'] [DecidableEq X'] [Fintype Y'] [DecidableEq Y']

/-- **A map commuting with two passages, read in other coordinates.** -/
theorem CommutesPass.passRelabel (e : Y ≃ X) (e' : Y' ≃ X') {c : Matrix (X × D) (D × X) ℂ}
    {c' : Matrix (X' × D) (D × X') ℂ} {f : Matrix X' X ℂ} (h : CommutesPass c c' f) :
    CommutesPass (passRelabel e c) (passRelabel e' c') (f.submatrix e' e) := by
  rw [commutesPass_iff_block] at h ⊢
  intro a b
  rw [passageBlock_passRelabel, passageBlock_passRelabel, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
    h a b]

/-- **A transparent vector, read in other coordinates.** -/
theorem Transparent.passRelabel (e : Y ≃ X) {c : Matrix (X × D) (D × X) ℂ} {v : X → ℂ} (h : Transparent c v) :
    Transparent (passRelabel e c) (v ∘ e) := by
  intro a b
  rw [passageBlock_passRelabel, Matrix.submatrix_mulVec_equiv]
  have hv : (v ∘ ⇑e) ∘ ⇑e.symm = v := by funext x; simp
  rw [hv, h a b]
  split_ifs <;> rfl

/-- **The Yang–Baxter relation, with the carrier read in other coordinates.** -/
theorem ProbeHalfBraid.passRelabel {P Q : Type} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (e : Y ≃ X) {Cr : Matrix (Q × P) (P × Q) ℂ} {R : Matrix (X × P) (P × X) ℂ} {S : Matrix (X × Q) (Q × X) ℂ}
    (h : ProbeHalfBraid Cr R S) : ProbeHalfBraid Cr (passRelabel e R) (passRelabel e S) := by
  have hs : ∀ {ι : Type} [Fintype ι] (c : ι → ℂ) (f : ι → Matrix X X ℂ),
      ∑ i, c i • (f i).submatrix e e = (∑ i, c i • f i).submatrix e e := by
    intro ι _ c f
    ext y y'
    simp [Matrix.sum_apply]
  intro p u q v
  simp only [passageBlock_passRelabel, Matrix.submatrix_mul_equiv]
  rw [hs, hs, h p u q v]

end Relabel

/-! ### The actions of the list algebra on a carrier read in other coordinates -/

section Actions

variable {F : CodeFamily Bool} {N : ℕ} (sort : Fin N → Bool) {X Y : Type} [Fintype X] [DecidableEq X]
  [Fintype Y] [DecidableEq Y] (e : Y ≃ X)

local notation "G" => F.Tup sort

/-- **The passage of the list wire through a carrier read in other coordinates.** -/
theorem framePassage_relabel (P : F.Carrier X) (P' : F.Carrier Y) (hP : ∀ s, P'.pass s = passRelabel e (P.pass s)) :
    F.framePassage P' sort = passRelabel e (F.framePassage P sort) := by
  unfold CodeFamily.framePassage
  rw [← cablePass_passRelabel]
  congr 1
  funext i
  exact hP (sort i)

/-- The left action on `𝒩 ⊗ Y`, read in other coordinates of `Y`. -/
theorem adjLeft_relabel (η : G → ℂ) :
    adjLeft (Y := Y) F sort η = (adjLeft (Y := X) F sort η).submatrix
      (Equiv.prodCongr (Equiv.refl G) e) (Equiv.prodCongr (Equiv.refl G) e) := by
  ext ⟨g, y⟩ ⟨g', y'⟩
  simp [adjLeft, Matrix.kroneckerMap_apply, Matrix.one_apply, e.injective.eq_iff]

/-- The right action on `𝒩 ⊗ Y`, read in other coordinates of `Y`. -/
theorem adjRight_relabel (P : F.Carrier X) (P' : F.Carrier Y) (hP : ∀ s, P'.pass s = passRelabel e (P.pass s))
    (η : G → ℂ) :
    adjRight F sort P' η = (adjRight F sort P η).submatrix
      (Equiv.prodCongr (Equiv.refl G) e) (Equiv.prodCongr (Equiv.refl G) e) := by
  rw [adjRight, adjRight, framePassage_relabel sort e P P' hP]
  ext ⟨g, y⟩ ⟨g', y'⟩
  rfl

/-- The string returning to a place, read in other coordinates. -/
theorem returnProj_relabel (P : F.Carrier X) (P' : F.Carrier Y) (hP : ∀ s, P'.pass s = passRelabel e (P.pass s))
    (p : G → ℂ) :
    returnProj F sort P' p = (returnProj F sort P p).submatrix
      (Equiv.prodCongr (Equiv.refl G) e) (Equiv.prodCongr (Equiv.refl G) e) := by
  rw [returnProj, returnProj, adjLeft_relabel sort e, adjRight_relabel sort e P P' hP, Matrix.submatrix_mul_equiv]

/-- The left action as a map, read in other coordinates. -/
theorem leftActMap_relabel :
    leftActMap (F := F) sort Y = (leftActMap (F := F) sort X).submatrix (Equiv.prodCongr (Equiv.refl G) e)
      (Prod.map id (Equiv.prodCongr (Equiv.refl G) e)) := by
  ext ⟨g, y⟩ ⟨h, ⟨g', y'⟩⟩
  simp only [leftActMap, Matrix.of_apply, Matrix.submatrix_apply]
  rw [adjLeft_relabel sort e]
  rfl

/-- The right action as a map, read in other coordinates. -/
theorem rightActMap_relabel (P : F.Carrier X) (P' : F.Carrier Y) (hP : ∀ s, P'.pass s = passRelabel e (P.pass s)) :
    rightActMap sort P' = (rightActMap sort P).submatrix (Equiv.prodCongr (Equiv.refl G) e)
      (Prod.map (Equiv.prodCongr (Equiv.refl G) e) id) := by
  ext ⟨g, y⟩ ⟨⟨g', y'⟩, h⟩
  simp only [rightActMap, Matrix.of_apply, Matrix.submatrix_apply]
  rw [adjRight_relabel sort e P P' hP]
  rfl

end Actions

/-! ### Wires read in other coordinates -/

section Wires

variable {l r : ℕ} {Pr : Presentation l r} {R : ResiduePalette Pr} {X Y Z W : Type} [Fintype X] [DecidableEq X]
  [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z] [Fintype W] [DecidableEq W]

theorem WordChart.tensor_reindex_right (A : WordChart R Z) (B : WordChart R X) (e : Y ≃ X) :
    A.tensor (B.reindex e) = (A.tensor B).reindex (Equiv.prodCongr (Equiv.refl Z) e) := rfl

theorem WordChart.tensor_reindex_left (A : WordChart R X) (B : WordChart R Z) (e : Y ≃ X) :
    (A.reindex e).tensor B = (A.tensor B).reindex (Equiv.prodCongr e (Equiv.refl Z)) := rfl

/-- **A realisable map, read in other coordinates at both ends.** -/
theorem WordChart.Realisable.reindex {A : WordChart R X} {B : WordChart R Z} {f : Matrix Z X ℂ}
    (hf : A.Realisable B f) (e : Y ≃ X) (e' : W ≃ Z) : (A.reindex e).Realisable (B.reindex e') (f.submatrix e' e) :=
  (hf.reindex_in e).reindex_out e'

end Wires

/-! ### The strings of the charts with the legs exchanged -/

section Strings

variable {l r : ℕ} {Pr : Presentation l r} {R : ResiduePalette Pr} {F : CodeFamily Bool} {q : ℕ}

/-- **The space of a string is that of the string with its letters renamed**, letter by letter. -/
def strMapEquiv (f : Bool → Bool) : (T : List Bool) → strType q T ≃ strType q (T.map f)
  | [] => Equiv.refl _
  | _ :: T => Equiv.prodCongr (Equiv.refl (Fin q)) (strMapEquiv f T)

variable (K : KindCharts R F q)

/-- **The string `T` of the exchanged charts is the string `T.map not` of `K`**, as a wire. -/
theorem KindCharts.swapLegs_legString : (T : List Bool) →
    K.swapLegs.legString T = (K.legString (T.map not)).reindex (strMapEquiv not T)
  | [] => rfl
  | b :: T => by
    change (K.legWord (!b)).tensor (K.swapLegs.legString T) = _
    rw [KindCharts.swapLegs_legString T]
    rfl

/-- **The passage through the string `T` of the exchanged charts is the passage through the string `T.map not` of
`K`**, read in the coordinates of `T`. -/
theorem KindCharts.swapLegs_strCarrier_pass : (T : List Bool) → (s : Bool) →
    (K.swapLegs.strCarrier T).pass s = passRelabel (strMapEquiv not T) ((K.strCarrier (T.map not)).pass s)
  | [], s => by
    ext ⟨u, a⟩ ⟨b, u'⟩
    rfl
  | b :: T, s => by
    change successiveCarrierPassage ((K.legCarrier (!b)).pass s) ((K.swapLegs.strCarrier T).pass s) = _
    rw [KindCharts.swapLegs_strCarrier_pass T s, successiveCarrierPassage_passRelabel_right]
    rfl

variable {N : ℕ} (sort : Fin N → Bool)

local notation "G" => F.Tup sort

/-- The coordinates of `𝒩 ⊗ T` for the exchanged charts, in those of `𝒩 ⊗ T.map not`. -/
abbrev strListEquiv (T : List Bool) : G × strType q T ≃ G × strType q (T.map not) :=
  Equiv.prodCongr (Equiv.refl G) (strMapEquiv not T)

/-- **The string returning to a place, for the exchanged charts.** -/
theorem KindCharts.swapLegs_returning (pc : G → ℂ) (T : List Bool) :
    returning K.swapLegs sort pc T =
      (returning K sort pc (T.map not)).submatrix (strListEquiv sort T) (strListEquiv sort T) :=
  returnProj_relabel sort (strMapEquiv not T) _ _ (K.swapLegs_strCarrier_pass T) pc

/-- The right action on `𝒩 ⊗ T`, for the exchanged charts. -/
theorem KindCharts.swapLegs_adjRight (T : List Bool) (η : G → ℂ) :
    adjRight F sort (K.swapLegs.strCarrier T) η =
      (adjRight F sort (K.strCarrier (T.map not)) η).submatrix (strListEquiv sort T) (strListEquiv sort T) :=
  adjRight_relabel sort (strMapEquiv not T) _ _ (K.swapLegs_strCarrier_pass T) η

/-- The string `T` of the exchanged charts with a list adjoined is the string `T.map not` of `K`. -/
theorem KindCharts.swapLegs_listString (T : List Bool) :
    (K.swapLegs.listChart sort).tensor (K.swapLegs.legString T) =
      ((K.listChart sort).tensor (K.legString (T.map not))).reindex (strListEquiv sort T) := by
  rw [K.swapLegs_legString T]
  rfl

/-- **A realisable map of `K` between the strings `T.map not` and `T'.map not` is a realisable map of the
exchanged charts between the strings `T` and `T'`.** -/
theorem KindCharts.Realisable.swapLegs {T T' : List Bool}
    {f : Matrix (G × strType q (T'.map not)) (G × strType q (T.map not)) ℂ}
    (hf : K.Realisable sort (T.map not) (T'.map not) f) :
    K.swapLegs.Realisable sort T T' (f.submatrix (strListEquiv sort T') (strListEquiv sort T)) := by
  unfold KindCharts.Realisable
  rw [K.swapLegs_listString sort T, K.swapLegs_listString sort T']
  exact hf.reindex _ _

end Strings

/-! ### A wire that the fine classes pass, read in other coordinates -/

section FinePassesRelabel

variable {l r : ℕ} {Pr : Presentation l r} {R : ResiduePalette Pr} {F : CodeFamily Bool} {q : ℕ}
  {K K' : KindCharts R F q} {N : ℕ} {sort : Fin N → Bool} {Fw : FineWires R} {pc : F.Tup sort → ℂ}

local notation "G" => F.Tup sort

/-- **A wire that the fine classes pass, read in other coordinates**: if the string `T'` of `K'` is the string
`T` of `K` read through `e`, as a wire and for the passages of the coarse label wires, the passages of the fine
classes through `T` read through `e` are passages through `T'`. -/
def FinePasses.relabel {T T' : List Bool} (e : strType q T' ≃ strType q T)
    (hlist : K'.listChart sort = K.listChart sort) (hleg : K'.legString T' = (K.legString T).reindex e)
    (hpass : ∀ s, (K'.strCarrier T').pass s = passRelabel e ((K.strCarrier T).pass s))
    (W : FinePasses K sort Fw pc T) : FinePasses K' sort Fw pc T' where
  cL := passRelabel (Equiv.prodCongr (Equiv.refl G) e) W.cL
  cR := passRelabel (Equiv.prodCongr (Equiv.refl G) e) W.cR
  realL := by
    rw [hlist, hleg, WordChart.tensor_reindex_right, WordChart.tensor_reindex_left, WordChart.tensor_reindex_right,
      passRelabel_conjTranspose]
    exact W.realL.reindex _ _
  realR := by
    rw [hlist, hleg, WordChart.tensor_reindex_right, WordChart.tensor_reindex_left, WordChart.tensor_reindex_right,
      passRelabel_conjTranspose]
    exact W.realR.reindex _ _
  onRangeL := by
    rw [returning, returnProj_relabel sort e _ _ hpass]
    exact PassageOnRange.passRelabel _ W.onRangeL
  onRangeR := by
    rw [returning, returnProj_relabel sort e _ _ hpass]
    exact PassageOnRange.passRelabel _ W.onRangeR
  blocks_hermL a b := by
    rw [passageBlock_passRelabel, Matrix.conjTranspose_submatrix, W.blocks_hermL]
  blocks_hermR a b := by
    rw [passageBlock_passRelabel, Matrix.conjTranspose_submatrix, W.blocks_hermR]
  ρL := W.ρL
  ρR := W.ρR
  actionsL := by
    rw [successiveCarrierPassage_passRelabel_right, successiveCarrierPassage_passRelabel_left,
      leftActMap_relabel sort e, rightActMap_relabel sort e _ _ hpass]
    exact ⟨CommutesPass.passRelabel _ _ W.actionsL.1, CommutesPass.passRelabel _ _ W.actionsL.2⟩
  actionsR := by
    rw [successiveCarrierPassage_passRelabel_right, successiveCarrierPassage_passRelabel_left,
      leftActMap_relabel sort e, rightActMap_relabel sort e _ _ hpass]
    exact ⟨CommutesPass.passRelabel _ _ W.actionsR.1, CommutesPass.passRelabel _ _ W.actionsR.2⟩
  braid := ProbeHalfBraid.passRelabel _ W.braid
  seed := W.seed ∘ Equiv.prodCongr (Equiv.refl G) e
  seed_mem := by
    rw [returning, returnProj_relabel sort e _ _ hpass, Matrix.submatrix_mulVec_equiv]
    have hv : (W.seed ∘ ⇑(Equiv.prodCongr (Equiv.refl G) e)) ∘ ⇑(Equiv.prodCongr (Equiv.refl G) e).symm = W.seed := by
      funext x; exact congrArg W.seed ((Equiv.prodCongr (Equiv.refl G) e).apply_symm_apply x)
    rw [hv]
    exact congrArg (· ∘ ⇑(Equiv.prodCongr (Equiv.refl G) e)) W.seed_mem
  seed_ne := by
    intro h
    apply W.seed_ne
    funext x
    have := congrFun h ((Equiv.prodCongr (Equiv.refl G) e).symm x)
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at this
    exact this
  seed_transparentL := Transparent.passRelabel _ W.seed_transparentL
  seed_transparentR := Transparent.passRelabel _ W.seed_transparentR

variable (K)

/-- **A wire that the fine classes pass at the string `T.map not` of `K` is a wire that they pass at the string
`T` of the exchanged charts** (Lemma 15.17(a), `J′`). -/
def FinePasses.swapLegs {T : List Bool} (W : FinePasses K sort Fw pc (T.map not)) :
    FinePasses K.swapLegs sort Fw pc T :=
  FinePasses.relabel (K := K) (K' := K.swapLegs) (strMapEquiv not T) rfl (K.swapLegs_legString T)
    (K.swapLegs_strCarrier_pass T) W

theorem FinePasses.swapLegs_cL {T : List Bool} (W : FinePasses K sort Fw pc (T.map not)) :
    (W.swapLegs K).cL = passRelabel (strListEquiv sort T) W.cL := rfl

theorem FinePasses.swapLegs_cR {T : List Bool} (W : FinePasses K sort Fw pc (T.map not)) :
    (W.swapLegs K).cR = passRelabel (strListEquiv sort T) W.cR := rfl

theorem FinePasses.swapLegs_seed {T : List Bool} (W : FinePasses K sort Fw pc (T.map not)) :
    (W.swapLegs K).seed = W.seed ∘ strListEquiv sort T := rfl

theorem FinePasses.swapLegs_ρL {T : List Bool} (W : FinePasses K sort Fw pc (T.map not)) :
    (W.swapLegs K).ρL = W.ρL := rfl

theorem FinePasses.swapLegs_ρR {T : List Bool} (W : FinePasses K sort Fw pc (T.map not)) :
    (W.swapLegs K).ρR = W.ρR := rfl

end FinePassesRelabel

/-! ### The passages of the fine classes of rows at the strings of the dual leg, at one number -/

section StringPass

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite charts)

namespace Corner

/-- **The passage of the fine classes of rows through a string `T` of the dual leg returning to the place**
(Lemma 15.38 for the dual leg): the passage through the string `T.map not` of the shore, read in the coordinates of
`T`. -/
def stringPassK' (k : ℕ) (r : Fin k) (T : List Bool) :
    Matrix ((ListTup M k × strType q T) × pair.rightSupport) (pair.rightSupport × (ListTup M k × strType q T)) ℂ :=
  passRelabel (strListEquiv (listR k) T) (stringPass M k r (T.map not))

theorem stringPassK'_eq (k : ℕ) (r : Fin k) (T : List Bool) :
    stringPassK' M k r T = passRelabel (strListEquiv (listR k) T) (stringPass M k r (T.map not)) := rfl

end Corner

end StringPass

/-! ### The passages of the fine classes at the strings of the dual leg -/

section Shore

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)

namespace Corner

/-- **The passage of the fine classes of columns through `𝒩 ⊗ T` at one number of rows, for a string `T` of the
dual leg**: the passage through the string `T.map not` of the shore, read in the coordinates of `T`. -/
def colCutK' (T : List Bool) :
    Matrix ((ListTupC M 1 × strType q T) × pair.leftSupport) (pair.leftSupport × (ListTupC M 1 × strType q T)) ℂ :=
  passRelabel (strListEquiv (listL 1) T) (colCut M (T.map not))

theorem colCutK'_eq (T : List Bool) :
    colCutK' M T = passRelabel (strListEquiv (listL 1) T) (colCut M (T.map not)) := rfl

/-- **The passage of the fine classes of rows through a string `T^c` of the dual leg returning to the place**
(Lemma 15.39 for the dual leg). -/
def rowsPassK' {N : ℕ} (sort : Fin N → Bool) (pc : (shoreFamily M).Tup sort → ℂ) (T : List Bool) :
    Matrix (((shoreFamily M).Tup sort × strType q T) × pair.rightSupport)
      (pair.rightSupport × ((shoreFamily M).Tup sort × strType q T)) ℂ :=
  passRelabel (strListEquiv sort T) (rowsPass M sort pc (T.map not))

theorem rowsPassK'_eq {N : ℕ} (sort : Fin N → Bool) (pc : (shoreFamily M).Tup sort → ℂ) (T : List Bool) :
    rowsPassK' M sort pc T =
      passRelabel (strListEquiv sort T) (rowsPass M sort pc (T.map not)) := rfl

/-- **The passage of the fine classes of columns through a string `T^c` of the dual leg returning to the place**
(Lemma 15.39 for the dual leg). -/
def colsPassK' {N : ℕ} (sort : Fin N → Bool) (pc : (shoreFamily M).Tup sort → ℂ) (T : List Bool) :
    Matrix (((shoreFamily M).Tup sort × strType q T) × pair.leftSupport)
      (pair.leftSupport × ((shoreFamily M).Tup sort × strType q T)) ℂ :=
  passRelabel (strListEquiv sort T) (colsPass M sort pc (T.map not))

theorem colsPassK'_eq {N : ℕ} (sort : Fin N → Bool) (pc : (shoreFamily M).Tup sort → ℂ) (T : List Bool) :
    colsPassK' M sort pc T =
      passRelabel (strListEquiv sort T) (colsPass M sort pc (T.map not)) := rfl

/-- **A string of the dual leg is a wire that the fine classes pass** (Lemma 15.39 for the dual leg,
Lemma 15.17(a), `J′`): the string `T^c` of the charts with the dual leg in the place of the leg, with the passages
of the shore through `T.map not`. -/
def bothSidesPassesK' {N : ℕ} (sort : Fin (N + 1) → Bool) {pc : (shoreFamily M).Tup sort → ℂ}
    (hpc : IsPlace M sort pc) (T : List Bool) : FinePasses (dualLegCharts M) sort (shoreFineWires M d) pc T :=
  (bothSidesPasses M xfer roots conj keep positive d sort hpc (T.map not)).swapLegs (shoreKindCharts M)

/-- **The passages of Lemma 15.39 at a place, at the strings of the dual leg** (Lemma 15.17(a), `J′`;
Lemma 15.68). -/
abbrev bothSidesFPK' {N : ℕ} (sort : Fin (N + 1) → Bool) {pc : (shoreFamily M).Tup sort → ℂ}
    (hpc : IsPlace M sort pc) :
    ∀ T : List Bool, FinePasses (dualLegCharts M) sort (shoreFineWires M d) pc T :=
  fun T => (bothSidesFP M xfer roots conj keep positive d sort hpc (T.map not)).swapLegs (shoreKindCharts M)

theorem bothSidesFPK'_eq {N : ℕ} (sort : Fin (N + 1) → Bool) {pc : (shoreFamily M).Tup sort → ℂ}
    (hpc : IsPlace M sort pc) (T : List Bool) :
    bothSidesFPK' M xfer roots conj keep positive d sort hpc T =
      bothSidesPassesK' M xfer roots conj keep positive d sort hpc T := rfl

theorem bothSidesPassesK'_cL {N : ℕ} (sort : Fin (N + 1) → Bool) {pc : (shoreFamily M).Tup sort → ℂ}
    (hpc : IsPlace M sort pc) (T : List Bool) :
    (bothSidesPassesK' M xfer roots conj keep positive d sort hpc T).cL =
      passRelabel (strListEquiv sort T) (bothSidesPasses M xfer roots conj keep positive d sort hpc (T.map not)).cL :=
  rfl

theorem bothSidesPassesK'_cR {N : ℕ} (sort : Fin (N + 1) → Bool) {pc : (shoreFamily M).Tup sort → ℂ}
    (hpc : IsPlace M sort pc) (T : List Bool) :
    (bothSidesPassesK' M xfer roots conj keep positive d sort hpc T).cR =
      passRelabel (strListEquiv sort T) (bothSidesPasses M xfer roots conj keep positive d sort hpc (T.map not)).cR :=
  rfl

end Corner

end Shore

end SymPlGH.Paper.Section15Steps
