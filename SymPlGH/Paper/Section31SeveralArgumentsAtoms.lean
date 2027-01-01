module

public import SymPlGH.Paper.Section31SeveralArgumentsAccess
public import SymPlGH.Paper.Standalone.CSPHard.Atoms

/-!
# The atoms of a signature set read on a part reduce to the host (Section 31.6)

Fix a palette of atoms on the bit vectors, as in the atom access of Theorem
27.1: atoms, their conjugate mirrors, the ternary equality and the zero binary
on the left, the identity on the right. Each left signature is drawn on the
colours of the part: an atom (or a mirror, an atom again) by its gadget, the
equality by the equality star of the identity, the zero binary by a gadget
without edges; each right signature by an edge of the identity (`drawM`,
`drawR`). Two further drawings, with every atom drawn without edges, count the
variables of an input and its rows of the zero binary (`drawA`, `drawB`).
-/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.SeveralArguments

open PlanarCounting.Statement SymPlGH.Statement
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode PlanarHom.Complexity.PairProjectionMachines
open SymPlGH.Reduction.Exact SymPlGH.Bridge SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.HolantNetwork SymPlGH.Hardness.Sorted.ShoreRewrite SymPlGH.Hardness.Ordinary
open SymPlGH.MixedRootedClass
open SymPlGH.Hardness.Sorted SymPlGH.Hardness.Sorted.Cycles SymPlGH.Hardness.Ordinary.Moments
open scoped Classical BigOperators Matrix ComplexConjugate

local notation "Cube" => PlanarHom.Boolean.Cube

variable {h e : ℕ} {host : SymPlGH.GHStatement.Presentation h} {F : ExactFieldPresentation}

/-- An equality of all arguments read through a bijection. -/
theorem allEq_comp {α β : Type} {n m : ℕ} (c : α → β) (hc : Function.Injective c) (x : Fin m → α)
    (h : n = m) :
    (∀ i j : Fin n, c (x (Fin.cast h i)) = c (x (Fin.cast h j))) ↔ ∀ i j : Fin m, x i = x j := by
  subst h
  exact ⟨fun H i j => hc (H i j), fun H i j => congrArg c (H i j)⟩

section Construction

variable (S : PartSetting host F e) {d : ℕ} (cube : Fin d ≃ Cube e) (pal' : Palette F.K d)
variable (f : Fin pal'.left.length → Cycles.Tensor e)
variable (G : ∀ i : Fin pal'.left.length, RawDrawing S.b (pal'.left.get i).arity)
variable (lam : Fin pal'.left.length → F.K)
variable (hr : ∀ j : Fin pal'.right.length, (pal'.right.get j).arity = 2)

/-- A left signature reads the ternary equality. -/
def IsEqRow (i : Fin pal'.left.length) : Prop := (pal'.left.get i).arity = 3 ∧ f i = eq3

/-- A left signature reads the zero binary, and not the equality. -/
def IsZeroRow (i : Fin pal'.left.length) : Prop :=
  ¬ IsEqRow pal' f i ∧ (pal'.left.get i).arity = 2 ∧ f i = fun _ => 0

/-- The drawing of a left signature on the part. -/
def drawM (i : Fin pal'.left.length) : RawDrawing (S.b + 1) (pal'.left.get i).arity :=
  if hE : IsEqRow pal' f i then (RawDrawing.star 3 (Fin.last S.b)).cast hE.1.symm
  else if IsZeroRow pal' f i then RawDrawing.edgeless (S.b + 1) _ 0 else (G i).liftKinds

/-- The counting drawing of a left signature: the equality star or no edges. -/
def drawA (i : Fin pal'.left.length) : RawDrawing (S.b + 1) (pal'.left.get i).arity :=
  if hE : IsEqRow pal' f i then (RawDrawing.star 3 (Fin.last S.b)).cast hE.1.symm
  else RawDrawing.edgeless (S.b + 1) _ 0

/-- The counting drawing marking the rows of the zero binary by an inner
vertex. -/
def drawB (i : Fin pal'.left.length) : RawDrawing (S.b + 1) (pal'.left.get i).arity :=
  if hE : IsEqRow pal' f i then (RawDrawing.star 3 (Fin.last S.b)).cast hE.1.symm
  else if IsZeroRow pal' f i then RawDrawing.edgeless (S.b + 1) _ 1
  else RawDrawing.edgeless (S.b + 1) _ 0

/-- The drawing of a right signature: an edge of the identity. -/
def drawR (j : Fin pal'.right.length) : RawDrawing (S.b + 1) (pal'.right.get j).arity :=
  (RawDrawing.edge (Fin.last S.b)).cast (hr j).symm

/-- The scale of a left signature: the inverse multiple of an atom. -/
def scaleOf (i : Fin pal'.left.length) : F.K :=
  if IsEqRow pal' f i ∨ IsZeroRow pal' f i then 1 else (lam i)⁻¹

/-- The scales of the two sides. -/
def scales : (s : Bool) → Fin (paletteSide pal' s).length → F.K
  | false => fun i => scaleOf pal' f lam i
  | true => fun _ => 1

/-- The palette on the bit vectors read by the drawn palette: the rows of the
zero binary replaced by the constant one. -/
def readPalette : Palette F.K d :=
  ⟨List.ofFn fun i => ⟨(pal'.left.get i).arity, fun x =>
      if IsZeroRow pal' f i then 1 else scaleOf pal' f lam i * (pal'.left.get i).table x⟩,
    (scaledPalette pal' (scales pal' f lam)).right⟩

/-- The links of the equality: left labels of the ternary equality. -/
def EqL (l : ℕ) : Prop := ∃ hl : l < pal'.left.length, IsEqRow pal' f ⟨l, hl⟩

/-- Left labels of the zero binary. -/
def ZeroL (l : ℕ) : Prop := ∃ hl : l < pal'.left.length, IsZeroRow pal' f ⟨l, hl⟩

/-- The number of the variables of a code. -/
def varCount (code : RawCode) : ℕ := Fintype.card (Cls (codeLinks code (EqL pal' f)))

/-- The number of the rows of the zero binary of a code. -/
def zeroCount (code : RawCode) : ℕ :=
  ((code.left.filter fun row => ¬ EqL pal' f row.label).filter fun row => ZeroL pal' f row.label).length

end Construction


/-! ### Values of the drawn signatures -/

section Values

variable (S : PartSetting host F e) {d : ℕ} (cube : Fin d ≃ Cube e) (pal' : Palette F.K d)
variable (f : Fin pal'.left.length → Cycles.Tensor e)
variable (G : ∀ i : Fin pal'.left.length, RawDrawing S.b (pal'.left.get i).arity)
variable (lam : Fin pal'.left.length → F.K)
variable (hr : ∀ j : Fin pal'.right.length, (pal'.right.get j).arity = 2)

/-- The colours of the part, numbered. -/
def colourOf : Fin (Fintype.card S.Col) ≃ S.Col := (Fintype.equivFin S.Col).symm

/-- The bit vector of a numbered colour, numbered. -/
def κ' (j : Fin (Fintype.card S.Col)) : Fin d := cube.symm (S.κ (colourOf S j))

theorem fibre_κ' (z : Fin d) : Nat.card {j // κ' S cube j = z} = S.t := by
  rw [← S.fibre_κ (cube z)]
  apply Nat.card_congr
  refine (Equiv.subtypeEquiv (colourOf S) fun j => ?_)
  unfold κ'
  exact (cube.symm_apply_eq).trans eq_comm |>.trans (by rw [eq_comm])

/-- The equality star drawn for a row of the equality is an equality. -/
theorem isEqSig_star {n : ℕ} (h3 : 3 = n) (Ls : Fin (S.b + 1) → Matrix S.Col S.Col F.K)
    (hd : ∀ x, Ls (Fin.last S.b) x x = 1) (ho : ∀ x y, x ≠ y → Ls (Fin.last S.b) x y = 0) :
    IsEqSig (((RawDrawing.star 3 (Fin.last S.b)).cast h3).sig Ls (colourOf S)) := by
  intro x
  change ((RawDrawing.star 3 (Fin.last S.b)).cast h3).value Ls (colourOf S ∘ x) = _
  rw [RawDrawing.cast_value, RawDrawing.star_value_one 3 (by norm_num) _ Ls hd ho]
  congr 1
  exact propext (allEq_comp (colourOf S) (colourOf S).injective x h3)

/-- The edge of the identity drawn for a right row is an equality. -/
theorem isEqSig_edge {n : ℕ} (h2 : 2 = n) (Ls : Fin (S.b + 1) → Matrix S.Col S.Col F.K)
    (hd : ∀ x, Ls (Fin.last S.b) x x = 1) (ho : ∀ x y, x ≠ y → Ls (Fin.last S.b) x y = 0) :
    IsEqSig (((RawDrawing.edge (Fin.last S.b)).cast h2).sig Ls (colourOf S)) := by
  intro x
  change ((RawDrawing.edge (Fin.last S.b)).cast h2).value Ls (colourOf S ∘ x) = _
  rw [RawDrawing.cast_value, RawDrawing.edge_value]
  have := allEq_comp (colourOf S) (colourOf S).injective x h2
  have two : (∀ i j : Fin 2, (colourOf S) (x (Fin.cast h2 i)) = (colourOf S) (x (Fin.cast h2 j))) ↔
      (colourOf S) (x (Fin.cast h2 0)) = (colourOf S) (x (Fin.cast h2 1)) := by
    constructor
    · intro H; exact H 0 1
    · intro H i j
      fin_cases i <;> fin_cases j <;> simp_all
  by_cases hc : ∀ i j, x i = x j
  · rw [ite_pos' hc]
    simp only [Function.comp_apply]
    rw [congrArg (colourOf S) (hc _ _)]
    exact hd _
  · rw [ite_neg' hc]
    exact ho _ _ fun hh => hc (this.mp (two.mpr hh))

/-- Rows of a drawn palette are values of the drawings. -/
theorem rowValue_drawn (Ls : Fin (S.b + 1) → Matrix S.Col S.Col F.K)
    (D : ∀ i : Fin pal'.left.length, RawDrawing (S.b + 1) (pal'.left.get i).arity)
    (Dr : ∀ j : Fin pal'.right.length, RawDrawing (S.b + 1) (pal'.right.get j).arity)
    {E : ℕ} (a : Fin E → Fin (Fintype.card S.Col)) (row : Row E) (h : row.label < pal'.left.length)
    (hp : row.ports.length = (pal'.left.get ⟨row.label, h⟩).arity) :
    rowValue (drawnPalette pal' (colourOf S) Ls D Dr).left a row =
      (D ⟨row.label, h⟩).value Ls (colourOf S ∘ fun j => a (row.ports.get ⟨j.val, by rw [hp]; exact j.isLt⟩)) :=
  rowValue_ofFn (fun i => (pal'.left.get i).arity) (fun i x => (D i).value Ls (colourOf S ∘ x)) a row h hp

/-- Rows of the read palette. -/
theorem rowValue_read {E : ℕ} (a : Fin E → Fin d) (row : Row E) (h : row.label < pal'.left.length)
    (hp : row.ports.length = (pal'.left.get ⟨row.label, h⟩).arity) :
    rowValue (readPalette pal' f lam).left a row =
      (if IsZeroRow pal' f ⟨row.label, h⟩ then 1 else
        scaleOf pal' f lam ⟨row.label, h⟩ *
          (pal'.left.get ⟨row.label, h⟩).table fun j => a (row.ports.get ⟨j.val, by rw [hp]; exact j.isLt⟩)) :=
  rowValue_ofFn (fun i => (pal'.left.get i).arity)
    (fun i x => if IsZeroRow pal' f i then 1 else scaleOf pal' f lam i * (pal'.left.get i).table x) a row h hp

/-- Rows of the scaled palette. -/
theorem rowValue_scaled {E : ℕ} (a : Fin E → Fin d) (row : Row E) (h : row.label < pal'.left.length)
    (hp : row.ports.length = (pal'.left.get ⟨row.label, h⟩).arity) :
    rowValue (scaledPalette pal' (scales pal' f lam)).left a row =
      scaleOf pal' f lam ⟨row.label, h⟩ *
        (pal'.left.get ⟨row.label, h⟩).table fun j => a (row.ports.get ⟨j.val, by rw [hp]; exact j.isLt⟩) :=
  rowValue_ofFn (fun i => (pal'.left.get i).arity)
    (fun i x => scaleOf pal' f lam i * (pal'.left.get i).table x) a row h hp

variable (hfv : ∀ i (l : List (Cube e)), l.length = (pal'.left.get i).arity →
  f i l = signatureTensor F.complexEmbedding cube (pal'.left.get i) l)
variable (spec : ∀ i, ¬ IsEqRow pal' f i → ¬ IsZeroRow pal' f i → lam i ≠ 0 ∧
  ∀ x : Fin (pal'.left.get i).arity → S.Col,
    f i (List.ofFn fun j => S.κ (x j)) = F.complexEmbedding (lam i * (G i).value S.Mp x))

include hfv spec in
/-- **The value of a drawn atom on the part.** -/
theorem drawM_value (i : Fin pal'.left.length) (hE : ¬ IsEqRow pal' f i)
    (y : Fin (pal'.left.get i).arity → Fin (Fintype.card S.Col)) :
    (drawM S pal' f G i).value S.L (colourOf S ∘ y) =
      if IsZeroRow pal' f i then 1 else
        scaleOf pal' f lam i * (pal'.left.get i).table (κ' S cube ∘ y) := by
  unfold drawM
  rw [dite_neg' hE]
  split_ifs with hZ
  · rw [RawDrawing.edgeless_value']
    simp
  · rw [S.value_liftKinds]
    obtain ⟨hl, hs⟩ := spec i hE hZ
    unfold scaleOf
    rw [ite_neg' (by tauto)]
    have h1 := hs (colourOf S ∘ y)
    have h2 := hfv i (List.ofFn fun j => S.κ ((colourOf S ∘ y) j)) (by simp)
    have h3 : (List.ofFn fun j => S.κ ((colourOf S ∘ y) j)) = List.ofFn fun j => cube (κ' S cube (y j)) := by
      simp [κ']
    rw [h3, Standalone.CSPHard.signatureTensor_ofFn] at h2
    rw [h3, h2] at h1
    have h4 := F.complexEmbedding.injective h1
    change (pal'.left.get i).table (κ' S cube ∘ y) = _ at h4
    rw [h4]
    field_simp

end Values

/-! ### The values of a code -/

section Holant

variable (S : PartSetting host F e) {d : ℕ} (cube : Fin d ≃ Cube e) (pal' : Palette F.K d)
variable (f : Fin pal'.left.length → Cycles.Tensor e)
variable (G : ∀ i : Fin pal'.left.length, RawDrawing S.b (pal'.left.get i).arity)
variable (lam : Fin pal'.left.length → F.K)
variable (hr : ∀ j : Fin pal'.right.length, (pal'.right.get j).arity = 2)
variable (hfv : ∀ i (l : List (Cube e)), l.length = (pal'.left.get i).arity →
  f i l = signatureTensor F.complexEmbedding cube (pal'.left.get i) l)
variable (hR : ∀ σ ∈ pal'.right, IsEqSig σ)

theorem sameShape_scaled : SameShape pal' (scaledPalette pal' (scales pal' f lam)) :=
  ⟨⟨List.length_ofFn.symm, fun i h h' => by simp [scaledPalette, scaledSignature, paletteSide]⟩,
    ⟨List.length_ofFn.symm, fun i h h' => by simp [scaledPalette, scaledSignature, paletteSide]⟩⟩

theorem sameShape_read : SameShape pal' (readPalette pal' f lam) :=
  ⟨⟨List.length_ofFn.symm, fun i h h' => by simp [readPalette]⟩, (sameShape_scaled pal' f lam).2⟩

include hR in
theorem rightEq_scaled : ∀ σ ∈ (scaledPalette pal' (scales pal' f lam)).right, IsEqSig σ := by
  intro σ hσ
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hσ
  intro x
  show 1 * _ = _
  rw [one_mul]
  exact hR _ (List.get_mem _ _) x

theorem rightEq_drawn (Ls : Fin (S.b + 1) → Matrix S.Col S.Col F.K)
    (hd : ∀ x, Ls (Fin.last S.b) x x = 1) (ho : ∀ x y, x ≠ y → Ls (Fin.last S.b) x y = 0)
    (D : ∀ i : Fin pal'.left.length, RawDrawing (S.b + 1) (pal'.left.get i).arity) :
    ∀ σ ∈ (drawnPalette pal' (colourOf S) Ls D (drawR S pal' hr)).right, IsEqSig σ := by
  intro σ hσ
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hσ
  exact isEqSig_edge S (hr j).symm Ls hd ho

theorem leftEq_drawn (Ls : Fin (S.b + 1) → Matrix S.Col S.Col F.K)
    (hd : ∀ x, Ls (Fin.last S.b) x x = 1) (ho : ∀ x y, x ≠ y → Ls (Fin.last S.b) x y = 0)
    (D : ∀ i : Fin pal'.left.length, RawDrawing (S.b + 1) (pal'.left.get i).arity)
    (hD : ∀ i (hE : IsEqRow pal' f i), D i = (RawDrawing.star 3 (Fin.last S.b)).cast hE.1.symm) :
    ∀ l (h : l < (drawnPalette pal' (colourOf S) Ls D (drawR S pal' hr)).left.length),
      EqL pal' f l → IsEqSig ((drawnPalette pal' (colourOf S) Ls D (drawR S pal' hr)).left.get ⟨l, h⟩) := by
  rintro l h ⟨hl', hE⟩
  rw [drawnPalette_left_get]
  have hidx : (Fin.cast List.length_ofFn ⟨l, h⟩ : Fin pal'.left.length) = ⟨l, hl'⟩ := rfl
  rw [hidx, hD _ hE]
  exact isEqSig_star S hE.1.symm Ls hd ho

include hfv in
theorem leftEq_read : ∀ l (h : l < (readPalette pal' f lam).left.length),
    EqL pal' f l → IsEqSig ((readPalette pal' f lam).left.get ⟨l, h⟩) := by
  rintro l h ⟨hl', hE⟩
  have hget : (readPalette pal' f lam).left.get ⟨l, h⟩ = ⟨(pal'.left.get ⟨l, hl'⟩).arity, fun x =>
      if IsZeroRow pal' f ⟨l, hl'⟩ then 1 else
        scaleOf pal' f lam ⟨l, hl'⟩ * (pal'.left.get ⟨l, hl'⟩).table x⟩ := by
    simp only [readPalette, List.get_ofFn]
    rfl
  rw [hget]
  intro x
  show (if IsZeroRow pal' f ⟨l, hl'⟩ then 1 else scaleOf pal' f lam ⟨l, hl'⟩ * _) = _
  rw [ite_neg' (fun hZ => hZ.1 hE), scaleOf, ite_pos' (Or.inl hE), one_mul]
  exact isEqSig_of_eq3 F.complexEmbedding cube _ hE.1 (fun l hl => by rw [← hE.2]; exact hfv _ l hl) x

theorem drawM_eq (i : Fin pal'.left.length) (hE : IsEqRow pal' f i) :
    drawM S pal' f G i = (RawDrawing.star 3 (Fin.last S.b)).cast hE.1.symm := dite_pos' hE

theorem drawA_eq (i : Fin pal'.left.length) (hE : IsEqRow pal' f i) :
    drawA S pal' f i = (RawDrawing.star 3 (Fin.last S.b)).cast hE.1.symm := dite_pos' hE

theorem drawB_eq (i : Fin pal'.left.length) (hE : IsEqRow pal' f i) :
    drawB S pal' f i = (RawDrawing.star 3 (Fin.last S.b)).cast hE.1.symm := dite_pos' hE

variable (spec : ∀ i, ¬ IsEqRow pal' f i → ¬ IsZeroRow pal' f i → lam i ≠ 0 ∧
  ∀ x : Fin (pal'.left.get i).arity → S.Col,
    f i (List.ofFn fun j => S.κ (x j)) = F.complexEmbedding (lam i * (G i).value S.Mp x))

include hfv hR spec in
/-- **The drawn value is `t` to the number of the variables times the read
value.** -/
theorem holant_drawM (code : RawCode) (wf : code.WellFormed pal') :
    holant (drawnPalette pal' (colourOf S) S.L (drawM S pal' f G) (drawR S pal' hr)) code =
      (S.t : F.K) ^ varCount pal' f code * holant (readPalette pal' f lam) code := by
  apply holant_colours_eq _ _ (κ' S cube) S.t (fibre_κ' S cube) code
    (wellFormed_of_sameShape (sameShape_drawn _ _ _ _ _) wf)
    (wellFormed_of_sameShape (sameShape_read pal' f lam) wf) (EqL pal' f)
    (leftEq_drawn S pal' f hr S.L S.L_diag S.L_off _ (drawM_eq S pal' f G))
    (leftEq_read cube pal' f lam hfv)
    (rightEq_drawn S pal' hr S.L S.L_diag S.L_off _) (rightEq_scaled pal' f lam hR)
  intro row hrow hne a
  obtain ⟨hl, hp⟩ := wf.1 row hrow
  rw [rowValue_drawn S pal' _ _ _ a row hl hp, rowValue_read pal' f lam _ row hl hp]
  exact drawM_value S cube pal' f G lam hfv spec _ (fun hE => hne ⟨hl, hE⟩) _

/-- **The first counting value**: the number of colours to the number of the
variables. -/
theorem holant_drawA (code : RawCode) (wf : code.WellFormed pal') :
    holant (drawnPalette pal' (colourOf S) (countLabels S.Col F.K S.b) (drawA S pal' f) (drawR S pal' hr))
      code = (Fintype.card S.Col : F.K) ^ varCount pal' f code := by
  rw [holant_const_eq _ code (wellFormed_of_sameShape (sameShape_drawn _ _ _ _ _) wf) (EqL pal' f)
    (leftEq_drawn S pal' f hr _ countLabels_diag countLabels_off _ (drawA_eq S pal' f))
    (rightEq_drawn S pal' hr _ countLabels_diag countLabels_off _) 1, mul_one]
  · rfl
  intro a
  apply List.prod_eq_one
  intro x hx
  obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hx
  obtain ⟨hmem, hne⟩ := List.mem_filter.mp hrow
  obtain ⟨hl, hp⟩ := wf.1 row hmem
  rw [rowValue_drawn S pal' _ _ _ a row hl hp]
  unfold drawA
  rw [dite_neg' (fun hE => (of_decide_eq_true hne) ⟨hl, hE⟩), RawDrawing.edgeless_value', pow_zero]

/-- **The second counting value**: the rows of the zero binary contribute
one more factor each. -/
theorem holant_drawB (code : RawCode) (wf : code.WellFormed pal') :
    holant (drawnPalette pal' (colourOf S) (countLabels S.Col F.K S.b) (drawB S pal' f) (drawR S pal' hr))
      code = (Fintype.card S.Col : F.K) ^ varCount pal' f code *
        (Fintype.card S.Col : F.K) ^ zeroCount pal' f code := by
  rw [holant_const_eq _ code (wellFormed_of_sameShape (sameShape_drawn _ _ _ _ _) wf) (EqL pal' f)
    (leftEq_drawn S pal' f hr _ countLabels_diag countLabels_off _ (drawB_eq S pal' f))
    (rightEq_drawn S pal' hr _ countLabels_diag countLabels_off _) ((Fintype.card S.Col : F.K) ^ zeroCount pal' f code)]
  · rfl
  intro a
  rw [zeroCount, ← prod_map_ite_one]
  apply congrArg List.prod
  apply List.map_congr_left
  intro row hrow
  obtain ⟨hmem, hne⟩ := List.mem_filter.mp hrow
  obtain ⟨hl, hp⟩ := wf.1 row hmem
  rw [rowValue_drawn S pal' _ _ _ a row hl hp]
  unfold drawB
  rw [dite_neg' (fun hE => (of_decide_eq_true hne) ⟨hl, hE⟩)]
  have hz : ZeroL pal' f row.label ↔ IsZeroRow pal' f ⟨row.label, hl⟩ :=
    ⟨fun ⟨_, hZ⟩ => hZ, fun hZ => ⟨hl, hZ⟩⟩
  by_cases hZ : IsZeroRow pal' f ⟨row.label, hl⟩
  · rw [ite_pos' hZ, ite_pos' (hz.mpr hZ), RawDrawing.edgeless_value', pow_one]
  · rw [ite_neg' hZ, ite_neg' (fun h => hZ (hz.mp h)), RawDrawing.edgeless_value', pow_zero]

include hfv in
/-- **The scaled value**: zero when a row of the zero binary occurs, the read
value otherwise. -/
theorem holant_scaled (code : RawCode) (wf : code.WellFormed pal') :
    holant (scaledPalette pal' (scales pal' f lam)) code =
      (0 : F.K) ^ zeroCount pal' f code * holant (readPalette pal' f lam) code := by
  rcases Nat.eq_zero_or_pos (zeroCount pal' f code) with hz | hz
  · rw [hz, pow_zero, one_mul]
    unfold holant
    apply Finset.sum_congr rfl
    intro a _
    congr 1
    apply congrArg List.prod
    apply List.map_congr_left
    intro row hrow
    obtain ⟨hl, hp⟩ := wf.1 row hrow
    rw [rowValue_scaled pal' f lam a row hl hp, rowValue_read pal' f lam a row hl hp]
    have hZ : ¬ IsZeroRow pal' f ⟨row.label, hl⟩ := by
      intro hZ
      have hmem : row ∈ (code.left.filter fun row => ¬ EqL pal' f row.label).filter
          fun row => ZeroL pal' f row.label :=
        List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hrow, decide_eq_true fun ⟨hl', hE⟩ => hZ.1 hE⟩,
          decide_eq_true ⟨hl, hZ⟩⟩
      exact List.ne_nil_of_mem hmem (List.eq_nil_of_length_eq_zero hz)
    rw [ite_neg' hZ]
  · rw [zero_pow hz.ne', zero_mul]
    obtain ⟨row, hrow⟩ := List.exists_mem_of_length_pos hz
    obtain ⟨hrow1, hZL⟩ := List.mem_filter.mp hrow
    obtain ⟨hmem, -⟩ := List.mem_filter.mp hrow1
    obtain ⟨hl', hZ⟩ := of_decide_eq_true hZL
    obtain ⟨hl, hp⟩ := wf.1 row hmem
    unfold holant
    apply Finset.sum_eq_zero
    intro a _
    rw [List.prod_eq_zero (List.mem_map.mpr ⟨row, hmem, ?_⟩), zero_mul]
    rw [rowValue_scaled pal' f lam a row hl hp]
    rw [zero_of_zero F.complexEmbedding cube _ (fun l hl'' => by rw [← hZ.2.2]; exact hfv _ l hl''), mul_zero]

end Holant

end SymPlGH.Paper.SeveralArguments
