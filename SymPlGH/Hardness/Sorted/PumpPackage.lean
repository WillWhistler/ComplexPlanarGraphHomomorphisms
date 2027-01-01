module

public import SymPlGH.Hardness.Sorted.PumpFieldMove
public import SymPlGH.Hardness.Sorted.PumpPhysicalPalette
public import SymPlGH.Hardness.Sorted.PumpBitEdge
public import SymPlGH.Hardness.Sorted.ThreadClauseProof

/-!
# (Section 28): the data of the drawn palette over the palette field

See Section 28. The lift moved to the palette field `E` and a
family of physical labels over `E` that contains the eight labels of the
paid language (moved along the field) at the indices `ι8` form the data of
a drawn palette (`pumpAtomData`). Over it the bit edge, its mirror, the
star `eq3`, and every atom with a sided drawing over the standard tables
are drawn atoms (`atom_bitEdge`, `atom_bitEdge_mirror`, `atom_eq3`,
`atom_of_sided`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace SymPlGH.Hardness.Sorted.PumpCtor

open PlanarHom SymPlGH SymPlGH.TwoSorted SymPlGH.TwoSorted.TwinPhaseCompletionData
open PlanarCounting.Statement Channel Pump
open PlanarHom.Boolean (Cube)
open scoped BigOperators Classical ComplexConjugate

variable {e : ℕ}

/-- **The physical labels over the palette field**: a family of labels
over `E` containing the eight labels of the paid language, moved along the
field embedding, at the indices `ι8`, with their class tables, charges and
read constants. -/
structure LabelFamily {F₀ : ExactFieldPresentation} {l r q : ℕ} {D : TwinPhaseCompletionData F₀ l r q q}
    {k a : ℕ} {lab : Fin q ≃ Lab k e × Fin a} {ρ : Fin e → ℝ}
    {Rc : RatioCube lab ρ (Matrix.of fun i j => F₀.complexEmbedding (D.core i j))}
    {S : D.PaidQuotientPump 0} {width : ℕ} (L : PumpLanguage D lab ρ Rc S width)
    (E : ExactFieldPresentation) (φ : F₀.K →ₐ[ℚ] E.K) (δ : ℝ) where
  b : ℕ
  M : Fin b → Matrix (Fin (l + r)) (Fin (l + r)) E.K
  tables : Fin b → Matrix (Fin q) (Fin q) ℂ
  charge : Fin b → ℤ
  readScale : Fin b → E.K
  readScale_ne : ∀ j, readScale j ≠ 0
  ι8 : Fin 8 → Fin b
  hM : ∀ j x y, M (ι8 j) x y = φ (L.labels j x y)
  hT : ∀ j, tables (ι8 j) = physTables D lab ρ δ Rc j
  hC : ∀ j, charge (ι8 j) = physCharge j
  hR : ∀ j, readScale (ι8 j) = φ (physReadScale F₀ width a q j)

section Package

variable {h : ℕ} (host : SymPlGH.GHStatement.Presentation h) (notHard : ¬ SymPlGH.GHStatement.IsTuringHard host)
  {F₀ : ExactFieldPresentation} {l r q : ℕ} {D : TwinPhaseCompletionData F₀ l r q q}
  {B : Fin l → Fin r → F₀.K} {κ : F₀.K} (hκ : κ ≠ 0)
  (scaled : ∀ x y, B x y = κ * (D.leftPhase x * D.core (D.leftClass x) (D.rightClass y) *
    D.rightPhase y))
  {w : Fin 2 → ℕ} (hwid : ∀ s c, Nat.card {x : crossDomains l r s // D.quotientClass x.val = c} = w s)
  (hw : ∀ s, w s ≠ 0)
  {k a : ℕ} {lab : Fin q ≃ Lab k e × Fin a} {ρ : Fin e → ℝ}
  {Rc : RatioCube lab ρ (Matrix.of fun i j => F₀.complexEmbedding (D.core i j))}
  {S : D.PaidQuotientPump 0} {width : ℕ} {L : PumpLanguage D lab ρ Rc S width}
  {E : ExactFieldPresentation} {φ : F₀.K →ₐ[ℚ] E.K} {δ : ℝ} (X : LabelFamily L E φ δ)
  {d : ℕ} (cube : Fin d ≃ Cube e) (blk : Fin k)

/-- **The data of the drawn palette** over the palette field, with the
empty palette (the atoms are drawn separately). -/
def pumpAtomData : PumpAtomData host E (fun _ : ℕ => (∅ : Set (Cycles.Tensor e))) where
  l := l
  r := r
  q := q
  D := D.mapField E φ
  B := fun x y => φ (B x y)
  κ := φ κ
  κ_ne := (map_ne_zero φ).mpr hκ
  scaled x y := by
    rw [scaled]
    simp only [map_mul]
    rfl
  w := w
  widths := hwid
  w_ne := hw
  notHard := notHard
  k := k
  a := a
  lab := lab
  d := d
  cube := cube
  l₀ := blk
  S := Unit
  tag := fun _ => ()
  s₀ := ()
  htag := fun _ => rfl
  b := X.b
  tables := X.tables
  charge := X.charge
  M := X.M
  readScale := X.readScale
  readScale_ne := X.readScale_ne
  identityLabel := X.ι8 6
  identity x y := by
    rw [X.hM]
    change φ (if x = y then 1 else 0) = _
    split_ifs <;> simp
  blockTieLabel := X.ι8 7
  tag₀ := 0
  blockOf := nativeBlockOf (D.mapField E φ) lab
  blockOf_eq _ := rfl
  blockTie x y := by
    rw [X.hM]
    change φ (if nativeBlockOf D lab x = nativeBlockOf D lab y then 1 else 0) =
      if nativeBlockOf D lab x = nativeBlockOf D lab y then 1 else 0
    split_ifs <;> simp
  labelTieLabel := X.ι8 5
  labelTie x y hx hy := by
    rw [X.hM]
    change φ (shoreMask 0 0 x y * L.Q.tables L.labelTie x y) = _
    rw [shoreMask, ite_eq_left ⟨hx, hy⟩, one_mul,
      L.rlabel ⟨x, (nativeColourTag_eq_iff x 0).mp hx⟩ ⟨y, (nativeColourTag_eq_iff y 0).mp hy⟩]
    change φ (if (lab (D.quotientClass x)).1 = (lab (D.quotientClass y)).1 then 1 else 0) =
      if (lab (D.quotientClass x)).1 = (lab (D.quotientClass y)).1 then 1 else 0
    split_ifs <;> simp
  drawn _ _ hf := hf.elim
  drawnMirror _ _ hf := hf.elim

end Package

/-- The indices of the four standard kinds among the eight labels. -/
def stdIndex : Fin 4 → Fin 8 := ![0, 1, 2, 3]

/-- A drawn atom of a tensor is a drawn atom of every tensor equal to it on
the lists of its arity. -/
def drawnAtomCongr {F : ExactFieldPresentation} {l r q : ℕ} {D : TwinPhaseCompletionData F l r q q}
    {w : Fin 2 → ℕ} {k a d b : ℕ} {lab : Fin q ≃ Lab k e × Fin a} {S : Type} {tag : Fin q → S} {s₀ : S}
    {tables : Fin b → Matrix (Fin q) (Fin q) ℂ} {charge : Fin b → ℤ} {cube : Fin d ≃ Cube e}
    {l₀ : Fin k} {tag₀ : Fin 2} {M : Fin b → Matrix (Fin (l + r)) (Fin (l + r)) F.K}
    {readScale : Fin b → F.K} {n : ℕ} {f g : Cycles.Tensor e}
    (A : DrawnAtom D w lab tag s₀ tables charge cube l₀ tag₀ M readScale n f)
    (hfg : ∀ L : List (Cube e), L.length = n → f L = g L) :
    DrawnAtom D w lab tag s₀ tables charge cube l₀ tag₀ M readScale n g where
  scale := A.scale
  scale_ne := A.scale_ne
  scale_mem := A.scale_mem
  sig := A.sig
  arity := A.arity
  table x := by
    rw [A.table x, hfg _ (by rw [List.length_ofFn, A.arity])]
  drawing := A.drawing
  single := A.single
  portSide := A.portSide
  incident := A.incident
  portConnected := A.portConnected
  reads := A.reads

/-- The frame table is symmetric. -/
theorem frameTable_symm (ρ : Fin e → ℝ) (z z' : Cube e) : frameTable ρ z z' = frameTable ρ z' z := by
  unfold frameTable
  refine Finset.prod_congr rfl fun t _ => ?_
  simp only [eq_comm]

/-- The bit edge is its own conjugate mirror. -/
theorem mirror_bitEdge (a : ℕ) (ρ : Fin e → ℝ) (L : List (Cube e)) (hL : L.length = 2) :
    Cycles.mirrorT (bitEdgeAtom a ρ) L = bitEdgeAtom a ρ L := by
  match L, hL with
  | [z₀, z₁], _ =>
    simp only [Cycles.mirrorT, bitEdgeAtom, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.cons_append, List.getD_cons_zero, List.getD_cons_succ, map_mul, map_pow, map_natCast,
      Complex.conj_ofReal]
    rw [frameTable_symm]

section Atoms

variable {h : ℕ} (host : SymPlGH.GHStatement.Presentation h) (notHard : ¬ SymPlGH.GHStatement.IsTuringHard host)
  {F₀ : ExactFieldPresentation} {l r q : ℕ} {D : TwinPhaseCompletionData F₀ l r q q}
  {B : Fin l → Fin r → F₀.K} {κ : F₀.K} (hκ : κ ≠ 0)
  (scaled : ∀ x y, B x y = κ * (D.leftPhase x * D.core (D.leftClass x) (D.rightClass y) *
    D.rightPhase y))
  {w : Fin 2 → ℕ} (hwid : ∀ s c, Nat.card {x : crossDomains l r s // D.quotientClass x.val = c} = w s)
  (hw : ∀ s, w s ≠ 0)
  {k a : ℕ} {lab : Fin q ≃ Lab k e × Fin a} {ρ : Fin e → ℝ}
  {Rc : RatioCube lab ρ (Matrix.of fun i j => F₀.complexEmbedding (D.core i j))}
  {S : D.PaidQuotientPump 0} {width : ℕ} {L : PumpLanguage D lab ρ Rc S width}
  {E : ExactFieldPresentation} {φ : F₀.K →ₐ[ℚ] E.K}
  (hφ : ∀ z, E.complexEmbedding (φ z) = F₀.complexEmbedding z) {δ : ℝ} (X : LabelFamily L E φ δ)
  {d : ℕ} (cube : Fin d ≃ Cube e) (blk : Fin k)

include hφ in
/-- **An atom with a sided drawing over the standard tables is a drawn atom**
of the palette data. -/
theorem atom_of_sided (tors : ∀ i j, D.core i j ^ D.period = 1) {f : Cycles.Tensor e}
    (hf : ThreadPumpAtom.AtomDrawn D w lab (fun _ => ()) () (ThreadClauseProof.stdTables _ Rc)
      ThreadClauseProof.stdCharge ThreadPumpAtom.stdSides cube blk f) :
    Nonempty ((pumpAtomData host notHard hκ scaled hwid hw X cube blk).Atom 4 f) := by
  have hf' := atomDrawn_mapField D hφ hf
  refine drawnAtom_of_sided hw hf' X.tables X.charge (fun j => X.ι8 (stdIndex j))
    (fun j => ?_) (fun j => ?_) X.M X.readScale (fun j x y => ?_)
  · rw [X.hT]
    fin_cases j <;> rfl
  · rw [X.hC]
    fin_cases j <;> rfl
  · rw [X.hM, X.hR, X.hC, X.hT]
    fin_cases j
    · exact read_mapField D hφ _ _ _ _ _ _
        (physLabels_read_core D L.Q L.pump L.blockTie L.labelTie L.colTie lab ρ δ Rc width) x y
    · exact read_mapField D hφ _ _ _ _ _ _
        (physLabels_read_conj D L.Q L.pump L.blockTie L.labelTie L.colTie lab ρ δ Rc width tors) x y
    · exact read_mapField D hφ _ _ _ _ _ _ (L.read_colTie δ) x y
    · exact read_mapField D hφ _ _ _ _ _ _ (L.read_blockTie δ) x y

include hφ in
/-- **The bit edge is a drawn atom** of the palette data. -/
theorem atom_bitEdge (i₀ : Fin q) (hpos : 0 < S.real_table i₀ i₀)
    (hcube : S.real_table.map ((↑) : ℝ → ℂ) = (S.real_table i₀ i₀ : ℂ) • cubeR lab ρ)
    (X : LabelFamily L E φ (S.real_table i₀ i₀)) :
    Nonempty ((pumpAtomData host notHard hκ scaled hwid hw X cube blk).Atom 2 (bitEdgeAtom a ρ)) := by
  refine ⟨drawnBitEdge (D.mapField E φ) w lab (fun _ => ()) () (fun _ => rfl) X.tables X.charge cube
    blk X.M X.readScale (X.ι8 4) (S.real_table i₀ i₀) hpos
    ⟨φ (S.table i₀ i₀), by rw [hφ, S.read]⟩ ρ (by rw [X.hT]; rfl) (by rw [X.hC]; rfl)
    (fun x y => ?_)⟩
  have h := read_mapField D hφ _ _ _ _ _ _ (L.read_pump i₀ hcube) x y
  rw [← X.hM, ← X.hR, ← X.hC, ← X.hT] at h
  rw [h, X.hC]
  simp only [physCharge, Matrix.cons_val, zpow_zero, Units.val_one, mul_one]

include hφ in
/-- **The mirror of the bit edge is a drawn atom** of the palette data. -/
theorem atom_bitEdge_mirror (i₀ : Fin q) (hpos : 0 < S.real_table i₀ i₀)
    (hcube : S.real_table.map ((↑) : ℝ → ℂ) = (S.real_table i₀ i₀ : ℂ) • cubeR lab ρ)
    (X : LabelFamily L E φ (S.real_table i₀ i₀)) :
    Nonempty ((pumpAtomData host notHard hκ scaled hwid hw X cube blk).Atom 2
      (Cycles.mirrorT (bitEdgeAtom a ρ))) := by
  obtain ⟨A⟩ := atom_bitEdge host notHard hκ scaled hwid hw hφ cube blk i₀ hpos hcube X
  exact ⟨drawnAtomCongr A fun L hL => (mirror_bitEdge a ρ L hL).symm⟩

include hφ in
/-- **The star `eq3` is a drawn atom** of the palette data. -/
theorem atom_eq3 (ha : a ≠ 0) :
    Nonempty ((pumpAtomData host notHard hκ scaled hwid hw X cube blk).Atom 3 Cycles.eq3) := by
  refine ⟨drawnEq3 (D.mapField E φ) w hw hwid ha lab X.tables X.charge cube blk X.M X.readScale
    (X.ι8 5) (by rw [X.hT]; rfl) (by rw [X.hC]; rfl) (fun x y => ?_)⟩
  have h := read_mapField D hφ _ _ _ _ _ _ (L.read_labelTie δ) x y
  rw [← X.hM, ← X.hR, ← X.hC, ← X.hT] at h
  rw [h, X.hC]
  simp only [physCharge, Matrix.cons_val, zpow_zero, Units.val_one, mul_one]

end Atoms

end SymPlGH.Hardness.Sorted.PumpCtor
