module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.WordGauge
public import SymPlGH.Evaluation.Ordinary.Palette.StandardCupMoves
public import SymPlGH.Evaluation.Odd.Record.AlgebraicReading
public import SymPlGH.Evaluation.Symmetric.ReadingSub

@[expose] public section

attribute [local simp] Function.swap

/-!
# The fibre on chosen tables

See Lemma 17.29 and Theorem 13.32: there are finitely many scalar entries to choose, a computed contraction of any
fixed size is a polynomial in their real and imaginary parts, and equal Gram matrices on every space of parallel
generated diagrams keep all linear relations and ranks.

Let the generated spaces of a palette be spanned by the diagrams of finitely many generated maps with algebraic
matrices (`FiniteGens`), and let `R` be a regular fibre. The entries of the fibres of the generators at all pairs of
labels are finitely many variables (`TabVar`); their values in `R` are `fibreTables`. At values `t` of the variables
every diagram of the generators has a reading (`symb`): a generator from the variables, the identity and the coherence
maps as in `R`, products, conjugate transposes, and tensor products through the tensor maps of `R`. At the tables of
`R` this is the fibre of the diagram (`symb_tables`).

When the Gram values of every two parallel diagrams at `t`, summed over the labels, are those of `R` (`SameGram`), the
readings at `t` have exactly the linear relations of the matrices of the palette (`symb_relation`): the relations of
`R`, which is faithful. So the readings define one map on every generated space (`tableMat`, `tableMat_finsupp`),
multiplicative, monoidal and real (`tableMat_mul`, `tableMat_kron`, `tableMat_adj`), and a regular fibre with the
coordinates and tensor maps of `R` (`tableFibre`), faithful because `R` is.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix
open SymPlGH.Evaluation.Symmetric (subPalette subPalette_homSpan_le)
open SymPlGH.Evaluation.Odd.Record.AlgebraicReading (sum_smul_eq_zero_iff_of_gram)
open scoped Matrix Kronecker

variable {L : Type} {F : Alphabet L} {Lab : Type} [Fintype Lab] [DecidableEq Lab]

/-- **Finitely many generated maps with algebraic matrices whose diagrams span every generated space** (Lemma 17.26:
the finitely many tables that the evaluation and its tests read). -/
structure FiniteGens (F : Alphabet L) where
  /-- The generators between two words. -/
  G : Word L → Word L → Type
  /-- There are finitely many generators. -/
  fin : Finite (Σ X Y, G X Y)
  /-- The map of a generator. -/
  gen : ∀ {X Y : Word L}, G X Y → F.homSpan X Y
  /-- The matrices of the generators are algebraic. -/
  alg : ∀ {X Y : Word L} (g : G X Y) (i : Index F.dim Y) (j : Index F.dim X), IsAlgebraic ℚ ((gen g).1 i j)
  /-- The diagrams of the generators span every generated space. -/
  span : ∀ X Y : Word L, F.homSpan X Y ≤ (Alphabet.mk F.dim G fun g => (gen g).1).homSpan X Y

namespace FiniteGens

variable (B : FiniteGens F)

/-- The palette of the generators, with the letters and dimensions of the alphabet. -/
abbrev pal : Alphabet L := Alphabet.mk F.dim B.G fun g => (B.gen g).1

/-- The map of a diagram of the generators. -/
abbrev dmap {X Y : Word L} (D : Diagram B.G X Y) : F.homSpan X Y :=
  ⟨B.pal.read' D, subPalette_homSpan_le F B.G B.gen X Y (B.pal.read_mem D)⟩

end FiniteGens

/-- **The table variables** of a regular fibre on finitely many generators: an entry of the fibre of a generator at a
pair of labels. -/
abbrev TabVar (R : RegularFibre F Lab) (B : FiniteGens F) : Type :=
  Σ g : (Σ X Y, B.G X Y), Σ ab : Lab × Lab, R.Idx g.2.1 ab.1 ab.2 × R.Idx g.1 ab.1 ab.2

/-- `TabVar R B` is finite. -/
instance TabVar.instFintype (R : RegularFibre F Lab) (B : FiniteGens F) : Fintype (TabVar R B) :=
  haveI : Finite (Σ X Y, B.G X Y) := B.fin
  haveI : Fintype (Σ X Y, B.G X Y) := Fintype.ofFinite _
  inferInstanceAs (Fintype (Σ g : (Σ X Y, B.G X Y), Σ ab : Lab × Lab, R.Idx g.2.1 ab.1 ab.2 × R.Idx g.1 ab.1 ab.2))

/-- The values of the table variables in the fibre. -/
def fibreTables (R : RegularFibre F Lab) (B : FiniteGens F) : TabVar R B → ℂ :=
  fun v => R.map (B.gen v.1.2.2) v.2.1.1 v.2.1.2 v.2.2.1 v.2.2.2

/-- **The reading of a diagram of the generators at values `t` of the table variables**: a generator read from the
variables, the identity and the coherence maps as in `R`, composites and adjoints by products and conjugate
transposes, and the tensor product through the tensor maps of `R` and the relative tensor product of the blocks. -/
def symb (R : RegularFibre F Lab) (B : FiniteGens F) (t : TabVar R B → ℂ) :
    ∀ {X Y : Word L}, Diagram B.G X Y → ∀ a b : Lab, Matrix (R.Idx Y a b) (R.Idx X a b) ℂ
  | X, Y, .gen g, a, b => Matrix.of fun i j => t ⟨⟨X, Y, g⟩, (a, b), (i, j)⟩
  | _, _, .id _, _, _ => 1
  | _, _, .assoc X Y Z, a, b => R.map (spanAssoc X Y Z) a b
  | _, _, .unitL X, a, b => R.map (spanUnitL X) a b
  | _, _, .unitR X, a, b =>
      R.map (⟨ofEquiv (Equiv.prodUnique (Index F.dim X) Unit), F.read_mem (.unitR X)⟩ : F.homSpan (.tensor X .empty) X)
        a b
  | _, _, .comp D E, a, b => symb R B t E a b * symb R B t D a b
  | _, _, .tensor (X := X) (Y := Y) (Z := Z) (W := W) D E, a, c =>
      R.J Y W a c * regRelKron R (symb R B t D) (symb R B t E) a c * (R.J X Z a c)ᴴ
  | _, _, .adjoint D, a, b => (symb R B t D a b)ᴴ

/-- **At the tables of the fibre a diagram reads as its fibre.** -/
theorem symb_tables (R : RegularFibre F Lab) (B : FiniteGens F) :
    ∀ {X Y : Word L} (D : Diagram B.G X Y) (a b : Lab), symb R B (fibreTables R B) D a b = R.map (B.dmap D) a b
  | _, _, .gen _, _, _ => by ext; rfl
  | _, _, .id X, a, b => (R.map_one X a b).symm
  | _, _, .assoc _ _ _, _, _ => rfl
  | _, _, .unitL _, _, _ => rfl
  | _, _, .unitR _, _, _ => rfl
  | _, _, .comp D E, a, b => by
    change symb R B (fibreTables R B) E a b * symb R B (fibreTables R B) D a b = _
    rw [symb_tables R B E, symb_tables R B D]
    exact (R.map_comp (B.dmap D) (B.dmap E) a b).symm
  | _, _, .tensor (X := X) (Y := Y) (Z := Z) (W := W) D E, a, c => by
    change R.J Y W a c * regRelKron R (symb R B (fibreTables R B) D) (symb R B (fibreTables R B) E) a c *
      (R.J X Z a c)ᴴ = _
    have hD : symb R B (fibreTables R B) D = fun a b => R.map (B.dmap D) a b :=
      funext fun a => funext fun b => symb_tables R B D a b
    have hE : symb R B (fibreTables R B) E = fun a b => R.map (B.dmap E) a b :=
      funext fun a => funext fun b => symb_tables R B E a b
    rw [hD, hE, ← R.J_natural_matrix (B.dmap D) (B.dmap E) a c, Matrix.mul_assoc, (R.j_unitary X Z a c).2,
      Matrix.mul_one]
    rfl
  | _, _, .adjoint D, a, b => by
    change (symb R B (fibreTables R B) D a b)ᴴ = _
    rw [symb_tables R B D]
    exact (R.map_adjoint (B.dmap D) a b).symm

/-! ## Gram values and relations -/

section Gram

variable (R : RegularFibre F Lab) (B : FiniteGens F)

/-- **The Gram value of two parallel diagrams** at values `t`, summed over the pairs of labels. -/
def gramAt (t : TabVar R B → ℂ) {X Y : Word L} (d d' : Diagram B.G X Y) : ℂ :=
  ∑ a, ∑ b, ((symb R B t d a b)ᴴ * symb R B t d' a b).trace

/-- **The values `t` have the Gram values of the fibre** on every two parallel diagrams of the generators. -/
def SameGram (t : TabVar R B → ℂ) : Prop :=
  ∀ (X Y : Word L) (d d' : Diagram B.G X Y), gramAt R B t d d' = gramAt R B (fibreTables R B) d d'

/-- The readings of a diagram at all pairs of labels, as one block-diagonal matrix. -/
def symbBlock (t : TabVar R B → ℂ) {X Y : Word L} (d : Diagram B.G X Y) :
    Matrix (Σ ab : Lab × Lab, R.Idx Y ab.1 ab.2) (Σ ab : Lab × Lab, R.Idx X ab.1 ab.2) ℂ :=
  blockDiagonal' fun ab => symb R B t d ab.1 ab.2

/-- The trace pairing of two symbolic blocks is their Gram value `gramAt R B t d d'`. -/
theorem symbBlock_gram (t : TabVar R B → ℂ) {X Y : Word L} (d d' : Diagram B.G X Y) :
    ((symbBlock R B t d)ᴴ * symbBlock R B t d').trace = gramAt R B t d d' := by
  rw [symbBlock, symbBlock, blockDiagonal'_conjTranspose, ← blockDiagonal'_mul, trace_blockDiagonal',
    Fintype.sum_prod_type]
  rfl

end Gram

/-- A combination of block-diagonal matrices is block diagonal. -/
theorem sum_smul_blockDiagonal' {ι o : Type} [DecidableEq o] {m n : o → Type} [∀ k, Fintype (m k)]
    [∀ k, Fintype (n k)] (s : Finset ι) (c : ι → ℂ) (M : ι → ∀ k, Matrix (m k) (n k) ℂ) :
    ∑ i ∈ s, c i • blockDiagonal' (M i) = blockDiagonal' fun k => ∑ i ∈ s, c i • M i k := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp only [Finset.sum_empty]
    exact blockDiagonal'_zero.symm
  · intro i s hi ih
    rw [Finset.sum_insert hi, ih, ← blockDiagonal'_smul, ← blockDiagonal'_add]
    congr 1
    funext k
    rw [Finset.sum_insert hi]
    rfl

/-- A block-diagonal matrix vanishes exactly when its blocks do. -/
theorem blockDiagonal'_eq_zero_iff {o : Type} [DecidableEq o] {m n : o → Type} (M : ∀ k, Matrix (m k) (n k) ℂ) :
    blockDiagonal' M = 0 ↔ ∀ k, M k = 0 := by
  constructor
  · intro h k
    ext x y
    have e := congrFun (congrFun h ⟨k, x⟩) ⟨k, y⟩
    rwa [blockDiagonal'_apply_eq] at e
  · intro h
    rw [show M = 0 from funext h]
    exact blockDiagonal'_zero

/-- The zero map reads as zero. -/
theorem RegularFibre.map_zeroHom (R : RegularFibre F Lab) {X Y : Word L} (a b : Lab) :
    R.map (0 : F.homSpan X Y) a b = 0 := by
  have h := R.map_smul (X := X) (Y := Y) 0 0 a b
  rwa [zero_smul, zero_smul] at h

/-- A combination of generated maps reads as the combination of their readings. -/
theorem RegularFibre.map_sum_smul (R : RegularFibre F Lab) {ι : Type} (s : Finset ι) (c : ι → ℂ) {X Y : Word L}
    (f : ι → F.homSpan X Y) (a b : Lab) :
    R.map (∑ i ∈ s, c i • f i) a b = ∑ i ∈ s, c i • R.map (f i) a b := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp only [Finset.sum_empty]
    exact R.map_zeroHom a b
  · intro i s hi ih
    rw [Finset.sum_insert hi, Finset.sum_insert hi, R.map_add, R.map_smul, ih]

section Relations

variable {R : RegularFibre F Lab} {B : FiniteGens F} {t : TabVar R B → ℂ}

/-- **The readings at `t` have the relations of the readings in the fibre** when the Gram values agree
(Section 15). -/
theorem symb_relation_tables (ht : SameGram R B t) {X Y : Word L} (s : Finset (Diagram B.G X Y))
    (c : Diagram B.G X Y → ℂ) :
    (∀ a b, ∑ d ∈ s, c d • symb R B t d a b = 0) ↔ ∀ a b, ∑ d ∈ s, c d • symb R B (fibreTables R B) d a b = 0 := by
  have key := sum_smul_eq_zero_iff_of_gram s (fun d => symbBlock R B (fibreTables R B) d) (fun d => symbBlock R B t d)
    (κ := 1) one_ne_zero (fun d _ d' _ => by rw [symbBlock_gram, symbBlock_gram, ht, one_mul]) c
  simp only [symbBlock, sum_smul_blockDiagonal', blockDiagonal'_eq_zero_iff, Prod.forall] at key
  exact key.symm

/-- **The readings at `t` have exactly the linear relations of the matrices of the palette** (Section 15), the
relations of the faithful fibre. -/
theorem symb_relation (ht : SameGram R B t) {X Y : Word L} (s : Finset (Diagram B.G X Y)) (c : Diagram B.G X Y → ℂ) :
    (∀ a b, ∑ d ∈ s, c d • symb R B t d a b = 0) ↔ ∑ d ∈ s, c d • B.pal.read' d = 0 := by
  rw [symb_relation_tables ht s c]
  simp only [symb_tables R B]
  have hsum : (∑ d ∈ s, c d • B.dmap d).1 = ∑ d ∈ s, c d • B.pal.read' d := by
    rw [Submodule.coe_sum]
    rfl
  constructor
  · intro h
    have h0 : ∑ d ∈ s, c d • B.dmap d = 0 :=
      R.faithful _ fun a b => by rw [R.map_sum_smul s c B.dmap a b]; exact h a b
    rw [← hsum, h0]
    rfl
  · intro h a b
    rw [← R.map_sum_smul s c B.dmap a b]
    have h0 : ∑ d ∈ s, c d • B.dmap d = 0 := Subtype.ext (hsum.trans h)
    rw [h0]
    exact R.map_zeroHom a b

/-- A combination over a finite set equals the combination over a larger set with the coefficients extended by zero. -/
theorem sum_smul_extend {ι M : Type} [AddCommMonoid M] [Module ℂ M] [DecidableEq ι] (s S : Finset ι) (hs : s ⊆ S)
    (c : ι → ℂ) (v : ι → M) :
    ∑ d ∈ s, c d • v d = ∑ d ∈ S, (if d ∈ s then c d else 0) • v d := by
  rw [← Finset.sum_subset hs]
  · exact Finset.sum_congr rfl fun d hd => by simp only [hd, ↓reduceIte]
  · intro d _ hd
    simp only [hd, ↓reduceIte, zero_smul]

/-- **Two combinations with the same matrix have the same reading at `t`.** -/
theorem symb_sum_congr (ht : SameGram R B t) {X Y : Word L} (s s' : Finset (Diagram B.G X Y))
    (c c' : Diagram B.G X Y → ℂ) (h : ∑ d ∈ s, c d • B.pal.read' d = ∑ d ∈ s', c' d • B.pal.read' d) (a b : Lab) :
    ∑ d ∈ s, c d • symb R B t d a b = ∑ d ∈ s', c' d • symb R B t d a b := by
  classical
  let e : Diagram B.G X Y → ℂ := fun d => (if d ∈ s then c d else 0) - (if d ∈ s' then c' d else 0)
  have hread : ∑ d ∈ s ∪ s', e d • B.pal.read' d = 0 := by
    simp only [e, sub_smul, Finset.sum_sub_distrib]
    rw [← sum_smul_extend s (s ∪ s') Finset.subset_union_left, ← sum_smul_extend s' (s ∪ s') Finset.subset_union_right,
      h, sub_self]
  have hsymb := (symb_relation ht (s ∪ s') e).mpr hread a b
  simp only [e, sub_smul, Finset.sum_sub_distrib] at hsymb
  rw [sum_smul_extend s (s ∪ s') Finset.subset_union_left, sum_smul_extend s' (s ∪ s') Finset.subset_union_right]
  exact sub_eq_zero.mp hsymb

end Relations

/-! ## The map on the generated spaces -/

section TableMat

variable (R : RegularFibre F Lab) (B : FiniteGens F) (t : TabVar R B → ℂ)

/-- Every matrix has a combination of diagrams that is the matrix as soon as it lies in the span. -/
theorem FiniteGens.exists_rep {X Y : Word L} (M : Mat F.dim X Y) :
    ∃ c : Diagram B.G X Y →₀ ℂ, M ∈ B.pal.homSpan X Y → (c.sum fun d r => r • B.pal.read' d) = M := by
  by_cases h : M ∈ B.pal.homSpan X Y
  · obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp h
    exact ⟨c, fun _ => hc⟩
  · exact ⟨0, fun h' => absurd h' h⟩

/-- **A chosen representation** of a matrix of the span by diagrams of the generators. -/
def FiniteGens.rep {X Y : Word L} (M : Mat F.dim X Y) : Diagram B.G X Y →₀ ℂ := Classical.choose (B.exists_rep M)

/-- Every map of the span is the combination of its representing diagrams. -/
theorem FiniteGens.rep_spec {X Y : Word L} {M : Mat F.dim X Y} (hM : M ∈ B.pal.homSpan X Y) :
    ((B.rep M).sum fun d r => r • B.pal.read' d) = M :=
  Classical.choose_spec (B.exists_rep M) hM

/-- **The reading at `t` of a matrix in the span of the diagrams of the generators**: the combination of the readings
of the diagrams of the chosen representation. -/
def tableMat {X Y : Word L} (M : Mat F.dim X Y) (a b : Lab) : Matrix (R.Idx Y a b) (R.Idx X a b) ℂ :=
  (B.rep M).sum fun d r => r • symb R B t d a b

variable {R B t}

/-- **The reading at `t` of a combination of diagrams is the combination of their readings.** -/
theorem tableMat_finsupp (ht : SameGram R B t) {X Y : Word L} (c : Diagram B.G X Y →₀ ℂ) (a b : Lab) :
    tableMat R B t (c.sum fun d r => r • B.pal.read' d) a b = c.sum fun d r => r • symb R B t d a b := by
  have hM : (c.sum fun d r => r • B.pal.read' d) ∈ B.pal.homSpan X Y :=
    Finsupp.mem_span_range_iff_exists_finsupp.mpr ⟨c, rfl⟩
  have h := B.rep_spec hM
  unfold tableMat
  simp only [Finsupp.sum] at h ⊢
  exact symb_sum_congr ht _ _ _ _ h a b

/-- The table matrix of a combination of diagrams. -/
theorem tableMat_sum (ht : SameGram R B t) {X Y : Word L} (s : Finset (Diagram B.G X Y)) (c : Diagram B.G X Y → ℂ)
    (a b : Lab) : tableMat R B t (∑ d ∈ s, c d • B.pal.read' d) a b = ∑ d ∈ s, c d • symb R B t d a b := by
  have hM : (∑ d ∈ s, c d • B.pal.read' d) ∈ B.pal.homSpan X Y :=
    Submodule.sum_mem _ fun d _ => Submodule.smul_mem _ _ (B.pal.read_mem d)
  have h := B.rep_spec hM
  unfold tableMat
  simp only [Finsupp.sum] at h ⊢
  exact symb_sum_congr ht _ _ _ _ h a b

/-- A diagram of the generators reads at `t` as its reading. -/
theorem tableMat_read (ht : SameGram R B t) {X Y : Word L} (d : Diagram B.G X Y) (a b : Lab) :
    tableMat R B t (B.pal.read' d) a b = symb R B t d a b := by
  have h := tableMat_sum ht {d} (fun _ => 1) a b
  simpa only [Finset.sum_singleton, one_smul] using h

/-- Every matrix of the span is a combination of diagrams. -/
theorem FiniteGens.exists_finsupp_of_mem (B : FiniteGens F) {X Y : Word L} {M : Mat F.dim X Y}
    (hM : M ∈ B.pal.homSpan X Y) :
    ∃ c : Diagram B.G X Y →₀ ℂ, (c.sum fun d r => r • B.pal.read' d) = M :=
  Finsupp.mem_span_range_iff_exists_finsupp.mp hM

/-- The table matrix is additive. -/
theorem tableMat_add (ht : SameGram R B t) {X Y : Word L} {M N : Mat F.dim X Y} (hM : M ∈ B.pal.homSpan X Y)
    (hN : N ∈ B.pal.homSpan X Y) (a b : Lab) :
    tableMat R B t (M + N) a b = tableMat R B t M a b + tableMat R B t N a b := by
  obtain ⟨c, rfl⟩ := B.exists_finsupp_of_mem hM
  obtain ⟨c', rfl⟩ := B.exists_finsupp_of_mem hN
  have e : ((c.sum fun d r => r • B.pal.read' d) + c'.sum fun d r => r • B.pal.read' d) =
      (c + c').sum fun d r => r • B.pal.read' d :=
    (Finsupp.sum_add_index' (h := fun d r => r • B.pal.read' d) (fun _ => zero_smul ℂ _)
      fun _ _ _ => add_smul _ _ _).symm
  rw [e, tableMat_finsupp ht, tableMat_finsupp ht, tableMat_finsupp ht,
    Finsupp.sum_add_index' (h := fun d r => r • symb R B t d a b) (fun _ => zero_smul ℂ _)
      fun _ _ _ => add_smul _ _ _]

/-- The table matrix is homogeneous. -/
theorem tableMat_smul (ht : SameGram R B t) {X Y : Word L} (r : ℂ) {M : Mat F.dim X Y} (hM : M ∈ B.pal.homSpan X Y)
    (a b : Lab) : tableMat R B t (r • M) a b = r • tableMat R B t M a b := by
  obtain ⟨c, rfl⟩ := B.exists_finsupp_of_mem hM
  have e : r • (c.sum fun d r => r • B.pal.read' d) = (r • c).sum fun d r => r • B.pal.read' d := by
    rw [Finsupp.sum_smul_index' (h := fun d r => r • B.pal.read' d) fun _ => zero_smul ℂ _, Finsupp.smul_sum]
    exact Finsupp.sum_congr fun _ _ => smul_smul _ _ _
  rw [e, tableMat_finsupp ht, tableMat_finsupp ht,
    Finsupp.sum_smul_index' (h := fun d r => r • symb R B t d a b) fun _ => zero_smul ℂ _, Finsupp.smul_sum]
  exact Finsupp.sum_congr fun _ _ => (smul_smul _ _ _).symm

/-- The table matrix of zero is zero. -/
theorem tableMat_zero (ht : SameGram R B t) {X Y : Word L} (a b : Lab) :
    tableMat R B t (0 : Mat F.dim X Y) a b = 0 := by
  have h := tableMat_smul ht 0 (B.pal.homSpan X Y).zero_mem a b
  rwa [zero_smul, zero_smul] at h

/-- **The reading at `t` is multiplicative.** -/
theorem tableMat_mul (ht : SameGram R B t) {X Y Z : Word L} {M : Mat F.dim X Y} {N : Mat F.dim Y Z}
    (hM : M ∈ B.pal.homSpan X Y) (hN : N ∈ B.pal.homSpan Y Z) (a b : Lab) :
    tableMat R B t (N * M) a b = tableMat R B t N a b * tableMat R B t M a b := by
  refine Submodule.span_induction₂ (p := fun M N hM hN => tableMat R B t (N * M) a b =
      tableMat R B t N a b * tableMat R B t M a b) ?_ ?_ ?_ ?_ ?_ ?_ ?_ hM hN
  · rintro _ _ ⟨d, rfl⟩ ⟨e, rfl⟩
    rw [show B.pal.read' e * B.pal.read' d = B.pal.read' (.comp d e) from rfl, tableMat_read ht, tableMat_read ht,
      tableMat_read ht]
    rfl
  · intro N _
    rw [Matrix.mul_zero, tableMat_zero ht, tableMat_zero ht, Matrix.mul_zero]
  · intro M _
    rw [Matrix.zero_mul, tableMat_zero ht, tableMat_zero ht, Matrix.zero_mul]
  · intro M₁ M₂ N hM₁ hM₂ hN h₁ h₂
    rw [Matrix.mul_add, tableMat_add ht (B.pal.comp_mem hM₁ hN) (B.pal.comp_mem hM₂ hN), h₁, h₂,
      tableMat_add ht hM₁ hM₂, Matrix.mul_add]
  · intro M N₁ N₂ hM hN₁ hN₂ h₁ h₂
    rw [Matrix.add_mul, tableMat_add ht (B.pal.comp_mem hM hN₁) (B.pal.comp_mem hM hN₂), h₁, h₂,
      tableMat_add ht hN₁ hN₂, Matrix.add_mul]
  · intro r M N hM hN h
    rw [Matrix.mul_smul, tableMat_smul ht r (B.pal.comp_mem hM hN), h, tableMat_smul ht r hM, Matrix.mul_smul]
  · intro r M N hM hN h
    rw [Matrix.smul_mul, tableMat_smul ht r (B.pal.comp_mem hM hN), h, tableMat_smul ht r hN, Matrix.smul_mul]

/-- **The reading at `t` is real.** -/
theorem tableMat_adj (ht : SameGram R B t) {X Y : Word L} {M : Mat F.dim X Y} (hM : M ∈ B.pal.homSpan X Y)
    (a b : Lab) : tableMat R B t Mᴴ a b = (tableMat R B t M a b)ᴴ := by
  refine Submodule.span_induction (p := fun M hM => tableMat R B t Mᴴ a b = (tableMat R B t M a b)ᴴ) ?_ ?_ ?_ ?_ hM
  · rintro _ ⟨d, rfl⟩
    rw [show (B.pal.read' d)ᴴ = B.pal.read' (.adjoint d) from rfl, tableMat_read ht, tableMat_read ht]
    rfl
  · rw [conjTranspose_zero, tableMat_zero ht, tableMat_zero ht, conjTranspose_zero]
  · intro M N hM hN h₁ h₂
    rw [conjTranspose_add, tableMat_add ht (B.pal.adjoint_mem hM) (B.pal.adjoint_mem hN), h₁, h₂,
      tableMat_add ht hM hN, conjTranspose_add]
  · intro r M hM h
    rw [conjTranspose_smul, tableMat_smul ht _ (B.pal.adjoint_mem hM), h, tableMat_smul ht r hM, conjTranspose_smul]

/-- The relative tensor product of two families of blocks on a joined vector. -/
theorem regRelKron_mulVec (R : RegularFibre F Lab) {X Y X' Y' : Word L}
    (A : ∀ a b, Matrix (R.Idx X' a b) (R.Idx X a b) ℂ) (B' : ∀ a b, Matrix (R.Idx Y' a b) (R.Idx Y a b) ℂ)
    {a c : Lab} (b : Lab) (x : R.Idx X a b → ℂ) (y : R.Idx Y b c → ℂ) :
    regRelKron R A B' a c *ᵥ relTensorVec (I₁ := fun m => R.Idx X a m) (I₂ := fun m => R.Idx Y m c) b x y =
      relTensorVec (I₁ := fun m => R.Idx X' a m) (I₂ := fun m => R.Idx Y' m c) b (A a b *ᵥ x) (B' b c *ᵥ y) := by
  funext ⟨b', i, j⟩
  rw [regRelKron, Matrix.mulVec, dotProduct, Fintype.sum_sigma, Finset.sum_eq_single b']
  · simp only [Matrix.blockDiagonal'_apply_eq]
    by_cases hb : b' = b
    · subst hb
      simp only [relTensorVec, dite_true, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.mulVec, dotProduct]
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun j' _ => ?_
      ring
    · simp only [relTensorVec, hb, dite_false, mul_zero, Finset.sum_const_zero]
  · intro b'' _ hne
    refine Finset.sum_eq_zero fun q _ => ?_
    rw [Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm hne), zero_mul]
  · simp

/-- The relative tensor product of blocks is additive and homogeneous in each family. -/
theorem regRelKron_add_left (R : RegularFibre F Lab) {X Y X' Y' : Word L}
    (A A' : ∀ a b, Matrix (R.Idx X' a b) (R.Idx X a b) ℂ) (B' : ∀ a b, Matrix (R.Idx Y' a b) (R.Idx Y a b) ℂ)
    (a c : Lab) : regRelKron R (A + A') B' a c = regRelKron R A B' a c + regRelKron R A' B' a c := by
  have e : (fun b => (A + A') a b ⊗ₖ B' b c) = (fun b => A a b ⊗ₖ B' b c) + fun b => A' a b ⊗ₖ B' b c :=
    funext fun b => add_kronecker (A a b) (A' a b) (B' b c)
  unfold regRelKron
  rw [e, blockDiagonal'_add]

/-- The relative Kronecker product is additive in its right factor. -/
theorem regRelKron_add_right (R : RegularFibre F Lab) {X Y X' Y' : Word L}
    (A : ∀ a b, Matrix (R.Idx X' a b) (R.Idx X a b) ℂ) (B' B'' : ∀ a b, Matrix (R.Idx Y' a b) (R.Idx Y a b) ℂ)
    (a c : Lab) : regRelKron R A (B' + B'') a c = regRelKron R A B' a c + regRelKron R A B'' a c := by
  have e : (fun b => A a b ⊗ₖ (B' + B'') b c) = (fun b => A a b ⊗ₖ B' b c) + fun b => A a b ⊗ₖ B'' b c :=
    funext fun b => kronecker_add (A a b) (B' b c) (B'' b c)
  unfold regRelKron
  rw [e, blockDiagonal'_add]

/-- The relative Kronecker product is homogeneous in its left factor. -/
theorem regRelKron_smul_left (R : RegularFibre F Lab) {X Y X' Y' : Word L} (r : ℂ)
    (A : ∀ a b, Matrix (R.Idx X' a b) (R.Idx X a b) ℂ) (B' : ∀ a b, Matrix (R.Idx Y' a b) (R.Idx Y a b) ℂ)
    (a c : Lab) : regRelKron R (r • A) B' a c = r • regRelKron R A B' a c := by
  have e : (fun b => (r • A) a b ⊗ₖ B' b c) = r • fun b => A a b ⊗ₖ B' b c :=
    funext fun b => smul_kronecker r (A a b) (B' b c)
  unfold regRelKron
  rw [e, blockDiagonal'_smul]

/-- The relative Kronecker product is homogeneous in its right factor. -/
theorem regRelKron_smul_right (R : RegularFibre F Lab) {X Y X' Y' : Word L} (r : ℂ)
    (A : ∀ a b, Matrix (R.Idx X' a b) (R.Idx X a b) ℂ) (B' : ∀ a b, Matrix (R.Idx Y' a b) (R.Idx Y a b) ℂ)
    (a c : Lab) : regRelKron R A (r • B') a c = r • regRelKron R A B' a c := by
  have e : (fun b => A a b ⊗ₖ (r • B') b c) = r • fun b => A a b ⊗ₖ B' b c :=
    funext fun b => kronecker_smul r (A a b) (B' b c)
  unfold regRelKron
  rw [e, blockDiagonal'_smul]

/-- The relative Kronecker product with a zero left factor is zero. -/
theorem regRelKron_zero_left (R : RegularFibre F Lab) {X Y X' Y' : Word L}
    (B' : ∀ a b, Matrix (R.Idx Y' a b) (R.Idx Y a b) ℂ) (a c : Lab) :
    regRelKron R (0 : ∀ a b, Matrix (R.Idx X' a b) (R.Idx X a b) ℂ) B' a c = 0 := by
  have e : (fun b => (0 : ∀ a b, Matrix (R.Idx X' a b) (R.Idx X a b) ℂ) a b ⊗ₖ B' b c) = 0 :=
    funext fun b => zero_kronecker _
  unfold regRelKron
  rw [e, blockDiagonal'_zero]

/-- The relative Kronecker product with a zero right factor is zero. -/
theorem regRelKron_zero_right (R : RegularFibre F Lab) {X Y X' Y' : Word L}
    (A : ∀ a b, Matrix (R.Idx X' a b) (R.Idx X a b) ℂ) (a c : Lab) :
    regRelKron R A (0 : ∀ a b, Matrix (R.Idx Y' a b) (R.Idx Y a b) ℂ) a c = 0 := by
  have e : (fun b => A a b ⊗ₖ (0 : ∀ a b, Matrix (R.Idx Y' a b) (R.Idx Y a b) ℂ) b c) = 0 :=
    funext fun b => kronecker_zero _
  unfold regRelKron
  rw [e, blockDiagonal'_zero]

/-- **The reading at `t` is monoidal**: a tensor product reads through the tensor maps of `R` and the relative tensor
product of the blocks. -/
theorem tableMat_kron (ht : SameGram R B t) {X Y Z W : Word L} {M : Mat F.dim X Y} {N : Mat F.dim Z W}
    (hM : M ∈ B.pal.homSpan X Y) (hN : N ∈ B.pal.homSpan Z W) (a c : Lab) :
    tableMat R B t (M ⊗ₖ N : Mat F.dim (.tensor X Z) (.tensor Y W)) a c =
      R.J Y W a c * regRelKron R (tableMat R B t M) (tableMat R B t N) a c * (R.J X Z a c)ᴴ := by
  refine Submodule.span_induction₂ (p := fun M N hM hN =>
      tableMat R B t (M ⊗ₖ N : Mat F.dim (.tensor X Z) (.tensor Y W)) a c =
        R.J Y W a c * regRelKron R (tableMat R B t M) (tableMat R B t N) a c * (R.J X Z a c)ᴴ)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ hM hN
  · rintro _ _ ⟨d, rfl⟩ ⟨e, rfl⟩
    rw [show (B.pal.read' d ⊗ₖ B.pal.read' e : Mat F.dim (.tensor X Z) (.tensor Y W)) =
        B.pal.read' (.tensor d e) from rfl, tableMat_read ht]
    have hd : tableMat R B t (B.pal.read' d) = symb R B t d :=
      funext fun a => funext fun b => tableMat_read ht d a b
    have he : tableMat R B t (B.pal.read' e) = symb R B t e :=
      funext fun a => funext fun b => tableMat_read ht e a b
    rw [hd, he]
    rfl
  · intro N _
    have h0 : tableMat R B t (0 : Mat F.dim X Y) = 0 := funext fun a => funext fun b => tableMat_zero ht a b
    rw [zero_kronecker, tableMat_zero ht, h0, regRelKron_zero_left, Matrix.mul_zero, Matrix.zero_mul]
  · intro M _
    have h0 : tableMat R B t (0 : Mat F.dim Z W) = 0 := funext fun a => funext fun b => tableMat_zero ht a b
    rw [kronecker_zero, tableMat_zero ht, h0, regRelKron_zero_right, Matrix.mul_zero, Matrix.zero_mul]
  · intro M₁ M₂ N hM₁ hM₂ hN h₁ h₂
    have hadd : tableMat R B t (M₁ + M₂) = tableMat R B t M₁ + tableMat R B t M₂ :=
      funext fun a => funext fun b => tableMat_add ht hM₁ hM₂ a b
    rw [add_kronecker, tableMat_add ht (B.pal.tensor_mem hM₁ hN) (B.pal.tensor_mem hM₂ hN), h₁, h₂, hadd,
      regRelKron_add_left, Matrix.mul_add, Matrix.add_mul]
  · intro M N₁ N₂ hM hN₁ hN₂ h₁ h₂
    have hadd : tableMat R B t (N₁ + N₂) = tableMat R B t N₁ + tableMat R B t N₂ :=
      funext fun a => funext fun b => tableMat_add ht hN₁ hN₂ a b
    rw [kronecker_add, tableMat_add ht (B.pal.tensor_mem hM hN₁) (B.pal.tensor_mem hM hN₂), h₁, h₂, hadd,
      regRelKron_add_right, Matrix.mul_add, Matrix.add_mul]
  · intro r M N hM hN h
    have hsm : tableMat R B t (r • M) = r • tableMat R B t M :=
      funext fun a => funext fun b => tableMat_smul ht r hM a b
    rw [smul_kronecker, tableMat_smul ht r (B.pal.tensor_mem hM hN), h, hsm, regRelKron_smul_left, Matrix.mul_smul,
      Matrix.smul_mul]
  · intro r M N hM hN h
    have hsm : tableMat R B t (r • N) = r • tableMat R B t N :=
      funext fun a => funext fun b => tableMat_smul ht r hN a b
    rw [kronecker_smul, tableMat_smul ht r (B.pal.tensor_mem hM hN), h, hsm, regRelKron_smul_right, Matrix.mul_smul,
      Matrix.smul_mul]

/-- **Only the zero matrix reads as zero at `t`.** -/
theorem tableMat_faithful (ht : SameGram R B t) {X Y : Word L} {M : Mat F.dim X Y} (hM : M ∈ B.pal.homSpan X Y)
    (h : ∀ a b, tableMat R B t M a b = 0) : M = 0 := by
  have hr := B.rep_spec hM
  simp only [Finsupp.sum] at hr
  rw [← hr]
  exact (symb_relation ht (B.rep M).support (B.rep M)).mp h

end TableMat

/-! ## The fibre on chosen tables -/

section Fibre

variable (R : RegularFibre F Lab) (B : FiniteGens F) (t : TabVar R B → ℂ) (ht : SameGram R B t)

include ht in
/-- The table matrix of the associator is the fibre map of the span associator. -/
theorem tableMat_coh_assoc (X Y Z : Word L) (a d : Lab) :
    tableMat R B t (ofEquiv (Equiv.prodAssoc (Index F.dim X) (Index F.dim Y) (Index F.dim Z))) a d =
      R.map (spanAssoc X Y Z) a d :=
  tableMat_read ht (.assoc X Y Z) a d

include ht in
/-- The table matrix of the left unitor is the fibre map of the span left unitor. -/
theorem tableMat_coh_unitL (X : Word L) (a c : Lab) :
    tableMat R B t (ofEquiv (Equiv.uniqueProd (Index F.dim X) Unit)) a c = R.map (spanUnitL X) a c :=
  tableMat_read ht (.unitL X) a c

include ht in
/-- The table matrix of the right unitor is the fibre map of the right unitor in the span. -/
theorem tableMat_coh_unitR (X : Word L) (a c : Lab) :
    tableMat R B t (ofEquiv (Equiv.prodUnique (Index F.dim X) Unit)) a c =
      R.map (⟨ofEquiv (Equiv.prodUnique (Index F.dim X) Unit), F.read_mem (.unitR X)⟩ :
        F.homSpan (.tensor X .empty) X) a c :=
  tableMat_read ht (.unitR X) a c

include ht in
/-- The table matrix of an identity is the identity. -/
theorem tableMat_one (X : Word L) (a b : Lab) : tableMat R B t (1 : Mat F.dim X X) a b = 1 :=
  tableMat_read ht (.id X) a b

include ht in
/-- The table matrices are natural for the tensor isometries. -/
theorem tableMat_J_natural {X X' Y Y' : Word L} (f : F.homSpan X X') (g : F.homSpan Y Y') (a c b : Lab)
    (x : R.Idx X a b → ℂ) (y : R.Idx Y b c → ℂ) :
    tableMat R B t (f.1 ⊗ₖ g.1 : Mat F.dim (.tensor X Y) (.tensor X' Y')) a c *ᵥ
        (R.J X Y a c *ᵥ relTensorVec (I₁ := fun m => R.Idx X a m) (I₂ := fun m => R.Idx Y m c) b x y) =
      R.J X' Y' a c *ᵥ relTensorVec (I₁ := fun m => R.Idx X' a m) (I₂ := fun m => R.Idx Y' m c) b
        (tableMat R B t f.1 a b *ᵥ x) (tableMat R B t g.1 b c *ᵥ y) := by
  rw [tableMat_kron ht (B.span _ _ f.2) (B.span _ _ g.2), ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec (M := (R.J X Y a c)ᴴ), (R.j_unitary X Y a c).1, Matrix.one_mulVec, regRelKron_mulVec]

include ht in
/-- The table matrix of the associator on relative tensors. -/
theorem tableMat_J_assoc (X Y Z : Word L) (a b c d : Lab) (x : R.Idx X a b → ℂ) (y : R.Idx Y b c → ℂ)
    (z : R.Idx Z c d → ℂ) :
    tableMat R B t (ofEquiv (Equiv.prodAssoc (Index F.dim X) (Index F.dim Y) (Index F.dim Z))) a d *ᵥ
        (R.J (.tensor X Y) Z a d *ᵥ relTensorVec (I₁ := fun m => R.Idx (.tensor X Y) a m)
          (I₂ := fun m => R.Idx Z m d) c
          (R.J X Y a c *ᵥ relTensorVec (I₁ := fun m => R.Idx X a m) (I₂ := fun m => R.Idx Y m c) b x y) z) =
      R.J X (.tensor Y Z) a d *ᵥ relTensorVec (I₁ := fun m => R.Idx X a m) (I₂ := fun m => R.Idx (.tensor Y Z) m d)
        b x (R.J Y Z b d *ᵥ relTensorVec (I₁ := fun m => R.Idx Y b m) (I₂ := fun m => R.Idx Z m d) c y z) := by
  rw [tableMat_coh_assoc R B t ht]
  exact R.J_assoc X Y Z a b c d x y z

include ht in
/-- The table matrix of the left unitor on relative tensors. -/
theorem tableMat_J_unitL (X : Word L) (a c : Lab) (x : R.Idx X a c → ℂ) :
    tableMat R B t (ofEquiv (Equiv.uniqueProd (Index F.dim X) Unit)) a c *ᵥ
        (R.J .empty X a c *ᵥ relTensorVec (I₁ := fun m => R.Idx .empty a m) (I₂ := fun m => R.Idx X m c) a
          (Pi.single (R.unitPt a) 1) x) = x := by
  rw [tableMat_coh_unitL R B t ht]
  exact R.J_unitL X a c x

include ht in
/-- The table matrix of the right unitor on relative tensors. -/
theorem tableMat_J_unitR (X : Word L) (a c : Lab) (x : R.Idx X a c → ℂ) :
    tableMat R B t (ofEquiv (Equiv.prodUnique (Index F.dim X) Unit)) a c *ᵥ
        (R.J X .empty a c *ᵥ relTensorVec (I₁ := fun m => R.Idx X a m) (I₂ := fun m => R.Idx .empty m c) c x
          (Pi.single (R.unitPt c) 1)) = x := by
  rw [tableMat_coh_unitR R B t ht]
  exact R.J_unitR X a c x

include ht in
/-- The table matrix of a closed diagram is its scalar. -/
theorem tableMat_closed (z : F.homSpan .empty .empty) (b : Lab) : tableMat R B t z.1 b b = z.1 () () • 1 := by
  have hz : z.1 = z.1 () () • (1 : Mat F.dim .empty .empty) := by
    ext u v
    cases u
    cases v
    simp
  conv_lhs => rw [hz]
  rw [tableMat_smul ht _ (B.pal.one_mem .empty), tableMat_one R B t ht]

/-- **The regular fibre on the tables `t`** (Lemma 17.26): the coordinates, tensor maps and unit points of `R`, every
generated map read at `t` through a representation by diagrams of the generators. With the Gram values of `R` it is a
regular fibre, faithful because `R` is. -/
def tableFibre : RegularFibre F Lab where
  Idx := R.Idx
  idxFintype := R.idxFintype
  idxDecEq := R.idxDecEq
  map f a b := tableMat R B t f.1 a b
  J := R.J
  map_add f g a b := tableMat_add ht (B.span _ _ f.2) (B.span _ _ g.2) a b
  map_smul r f a b := tableMat_smul ht r (B.span _ _ f.2) a b
  faithful f h := Subtype.ext (tableMat_faithful ht (B.span _ _ f.2) h)
  map_one X a b := tableMat_one R B t ht X a b
  map_comp f g a b := tableMat_mul ht (B.span _ _ f.2) (B.span _ _ g.2) a b
  map_adjoint f a b := tableMat_adj ht (B.span _ _ f.2) a b
  j_unitary := R.j_unitary
  j_natural f g a c b x y := tableMat_J_natural R B t ht f g a c b x y
  J_assoc X Y Z a b c d x y z := tableMat_J_assoc R B t ht X Y Z a b c d x y z
  unitPt := R.unitPt
  J_unitL X a c x := tableMat_J_unitL R B t ht X a c x
  J_unitR X a c x := tableMat_J_unitR R B t ht X a c x
  unit_dim := R.unit_dim
  closed z b := tableMat_closed R B t ht z b

/-- The fibre map of the table fibre is the table matrix. -/
theorem tableFibre_map {X Y : Word L} (f : F.homSpan X Y) (a b : Lab) :
    (tableFibre R B t ht).map f a b = tableMat R B t f.1 a b :=
  rfl

end Fibre

end SymPlGH.Evaluation.Ordinary
