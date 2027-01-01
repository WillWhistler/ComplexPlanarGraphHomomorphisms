module

public import SymPlGH.Problem.CurrentCodeMapBank
public import SymPlGH.Problem.Native.NativeMarkedSourcePacket
public import SymPlGH.Problem.Marked.MarkedCheckerboardEncoder
public import SymPlGH.Problem.Marked.MarkedCutAction
public import SymPlGH.Problem.NeutralCodeMapBankParallel
public import SymPlGH.Problem.Marked.MarkedCodeSupportClosure

@[expose] public section

attribute [local simp] Function.swap

/-!
# Native maps between charged cuts

See Theorem 42.2: in the native category take the spans of cyclic diagrams on replica charge
words, with finite sums and orthogonal ranges of projections in the spans; by Theorem 41.3 and the coordinate
cups this is a rigid dagger category with scalar unit. A charged cut is a physical word with a port
current at each site. The native span on two charged cuts is the complex span of the tables of the actual
placed maps with those currents at their two cuts (`nativeSpan`); it is closed under composition at a common
cut (`nativeSpan_series`), juxtaposition (`nativeSpan_parallel`) and the adjoint (`nativeSpan_adjoint`, from
the marked mirror of the palette, `MirrorData`).

An object of the native category is the range of a projection in the native span on one cut, given by an
orthonormal chart of the range (`NativeObject`); the native maps between two objects are the maps whose read
`B M Aᴴ` in the two charts lies in the native span (`NativeObject.Hom`). The range of a native projection of
an object is again an object (`NativeObject.ofRange`). For a packet cut (`NativeObject.ofCut`) the projection is
one actual placed map, and the reads of the actual placed maps in the two charts (`actualReads`, `nativeMaps`)
are native maps (`NativeObject.mem_hom_of_nativeMaps`).

* `NativeObject.Hom`, with `one_mem`, `comp_mem`, `adjoint_mem`, `tensor_mem`, `mem_hom_iff`.
* `NativeObject.mem_hom_of_paidMap`: a paid map between packet cuts is native;
  `mem_nativeMaps_of_supported`: a supported neutral operator (a placed code diagram) is native.
* `NativeObject.ofRange`: the range of a native projection, with `mem_ofRange_hom_iff`, `mem_hom_ofRange_iff`;
  `NativeObject.rechart`: another orthonormal chart of the same range.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Even.Support

open SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Kronecker

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)

local notation "Colour" => Fin l ⊕ Fin r
local notation "read" => P.field.complexEmbedding

/-- **The reads of the actual placed maps** between two charted cuts: the matrices `M` with
`G.table = κ · B M Aᴴ` for an actual placed map `G` with the currents `p`, `q` at its two cuts and a nonzero
complex scalar `κ`. -/
def actualReads {a b : ℕ} (u : Fin a → Bool) (v : Fin b → Bool) (p : Fin a → R.PortCurrent)
    (q : Fin b → R.PortCurrent) {I J : Type} [Fintype I] [Fintype J]
    (A : Matrix (Fin a → Colour) I ℂ) (B : Matrix (Fin b → Colour) J ℂ) : Set (Matrix J I ℂ) :=
  {M | ∃ (G : MarkedRectangularOperator R u v p q) (κ : ℂ), κ ≠ 0 ∧ G.table.map read = κ • (B * M * Aᴴ)}

/-- **The native maps between two charted cuts** (Theorem 42.2): the complex span of the reads of the actual
placed maps. -/
def nativeMaps {a b : ℕ} (u : Fin a → Bool) (v : Fin b → Bool) (p : Fin a → R.PortCurrent)
    (q : Fin b → R.PortCurrent) {I J : Type} [Fintype I] [Fintype J]
    (A : Matrix (Fin a → Colour) I ℂ) (B : Matrix (Fin b → Colour) J ℂ) : Submodule ℂ (Matrix J I ℂ) :=
  Submodule.span ℂ (actualReads R u v p q A B)

variable {R}
variable {a b c d : ℕ} {u : Fin a → Bool} {v : Fin b → Bool} {w : Fin c → Bool} {x : Fin d → Bool}
  {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent} {s : Fin c → R.PortCurrent}
  {t : Fin d → R.PortCurrent} {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
  {A : Matrix (Fin a → Fin l ⊕ Fin r) I ℂ} {B : Matrix (Fin b → Fin l ⊕ Fin r) J ℂ}
  {C : Matrix (Fin c → Fin l ⊕ Fin r) K ℂ} {E : Matrix (Fin d → Fin l ⊕ Fin r) L ℂ}

/-- A placed map read in the two charts up to a nonzero complex scalar is native. -/
theorem mem_nativeMaps_of_read (G : MarkedRectangularOperator R u v p q) (κ : ℂ) (hκ : κ ≠ 0)
    (M : Matrix J I ℂ) (h : G.table.map read = κ • (B * M * Aᴴ)) : M ∈ nativeMaps R u v p q A B :=
  Submodule.subset_span ⟨G, κ, hκ, h⟩

/-- **The marked mirror of the palette** (Theorem 42.2, the rigid dagger category): a mirror placement with the
conjugate edge bundles and labels read as complex conjugation. It gives the genuine adjoint of every placed
map (`MarkedRectangularOperator.table_map_adjoint`). -/
structure MirrorData (R : ResiduePalette P) where
  mirror : MarkedMirrorPlacement R
  edge : ∀ i j, read (P.block i j ^ (mirror.period - 1)) = star (read (P.block i j))
  left : ∀ m i, read (P.leftFields.get (mirror.leftLabel m) i) = star (read (P.leftFields.get m i))
  right : ∀ m j, read (P.rightFields.get (mirror.rightLabel m) j) = star (read (P.rightFields.get m j))

/-- The mirror data of a checkerboard control. -/
def MirrorData.ofControl {side : Bool} {I₀ : Type} [Fintype I₀] [DecidableEq I₀] {colour : I₀ ↪ Fin l ⊕ Fin r}
    (control : CheckerboardEncoderControl R side colour read) : MirrorData R where
  mirror := control.mirror
  edge := control.edge
  left := control.left
  right := control.right

variable (R) in
/-- **The native span on two charged cuts** (Theorem 42.2): the complex span of the tables of the actual placed maps
with the words `u`, `v` and the currents `p`, `q` at their two cuts. -/
def nativeSpan {a b : ℕ} (u : Fin a → Bool) (v : Fin b → Bool) (p : Fin a → R.PortCurrent)
    (q : Fin b → R.PortCurrent) : Submodule ℂ (Matrix (Fin b → Colour) (Fin a → Colour) ℂ) :=
  Submodule.span ℂ (Set.range fun G : MarkedRectangularOperator R u v p q => G.table.map read)

/-- The read table of a placed diagram lies in the native span. -/
theorem table_mem_nativeSpan (G : MarkedRectangularOperator R u v p q) :
    G.table.map read ∈ nativeSpan R u v p q :=
  Submodule.subset_span ⟨G, rfl⟩

/-- **Composition at a common cut** in the native span. -/
theorem nativeSpan_series {S : Matrix (Fin b → Colour) (Fin a → Colour) ℂ}
    {T : Matrix (Fin c → Colour) (Fin b → Colour) ℂ} (hS : S ∈ nativeSpan R u v p q)
    (hT : T ∈ nativeSpan R v w q s) : T * S ∈ nativeSpan R u w p s := by
  let Sp := nativeSpan R u w p s
  refine Submodule.span_induction₂ (p := fun G H _ _ => H * G ∈ Sp) ?_ ?_ ?_ ?_ ?_ ?_ ?_ hS hT
  · rintro _ _ ⟨G, rfl⟩ ⟨H, rfl⟩
    rw [← table_map_series]
    exact table_mem_nativeSpan (G.series H)
  · intro _ _; rw [Matrix.mul_zero]; exact Sp.zero_mem
  · intro _ _; rw [Matrix.zero_mul]; exact Sp.zero_mem
  · intro _ _ _ _ _ _ h₁ h₂; rw [Matrix.mul_add]; exact Sp.add_mem h₁ h₂
  · intro _ _ _ _ _ _ h₁ h₂; rw [Matrix.add_mul]; exact Sp.add_mem h₁ h₂
  · intro z _ _ _ _ h; rw [Matrix.mul_smul]; exact Sp.smul_mem z h
  · intro z _ _ _ _ h; rw [Matrix.smul_mul]; exact Sp.smul_mem z h

/-- **Juxtaposition** in the native span: the Kronecker product read on the ordered concatenations of the
cuts. -/
theorem nativeSpan_parallel {S : Matrix (Fin b → Colour) (Fin a → Colour) ℂ}
    {T : Matrix (Fin d → Colour) (Fin c → Colour) ℂ} (hS : S ∈ nativeSpan R u v p q)
    (hT : T ∈ nativeSpan R w x s t) :
    (S ⊗ₖ T).submatrix (Fin.appendEquiv b d).symm (Fin.appendEquiv a c).symm ∈
      nativeSpan R (Fin.append u w) (Fin.append v x) (Fin.append p s) (Fin.append q t) := by
  let Sp := nativeSpan R (Fin.append u w) (Fin.append v x) (Fin.append p s) (Fin.append q t)
  refine Submodule.span_induction₂
    (p := fun G H _ _ => (G ⊗ₖ H).submatrix (Fin.appendEquiv b d).symm (Fin.appendEquiv a c).symm ∈ Sp)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ hS hT
  · rintro _ _ ⟨G, rfl⟩ ⟨H, rfl⟩
    rw [← table_map_parallel]
    exact table_mem_nativeSpan (G.parallel H)
  · intro _ _; rw [Matrix.zero_kronecker, Matrix.submatrix_zero]; exact Sp.zero_mem
  · intro _ _; rw [Matrix.kronecker_zero, Matrix.submatrix_zero]; exact Sp.zero_mem
  · intro _ _ _ _ _ _ h₁ h₂; rw [Matrix.add_kronecker, Matrix.submatrix_add]; exact Sp.add_mem h₁ h₂
  · intro _ _ _ _ _ _ h₁ h₂; rw [Matrix.kronecker_add, Matrix.submatrix_add]; exact Sp.add_mem h₁ h₂
  · intro z _ _ _ _ h; rw [Matrix.smul_kronecker, Matrix.submatrix_smul]; exact Sp.smul_mem z h
  · intro z _ _ _ _ h; rw [Matrix.kronecker_smul, Matrix.submatrix_smul]; exact Sp.smul_mem z h

/-- **The adjoint** in the native span: the conjugate transpose lies in the span on the reversed cuts. -/
theorem nativeSpan_adjoint (Mi : MirrorData R) {S : Matrix (Fin b → Colour) (Fin a → Colour) ℂ}
    (hS : S ∈ nativeSpan R u v p q) : Sᴴ ∈ nativeSpan R v u q p := by
  let Sp := nativeSpan R v u q p
  refine Submodule.span_induction (p := fun G _ => Gᴴ ∈ Sp) ?_ ?_ ?_ ?_ hS
  · rintro _ ⟨G, rfl⟩
    rw [← G.table_map_adjoint Mi.mirror read Mi.edge Mi.left Mi.right]
    exact table_mem_nativeSpan (G.adjoint Mi.mirror)
  · rw [Matrix.conjTranspose_zero]; exact Sp.zero_mem
  · intro _ _ _ _ h₁ h₂; rw [Matrix.conjTranspose_add]; exact Sp.add_mem h₁ h₂
  · intro z _ _ h; rw [Matrix.conjTranspose_smul]; exact Sp.smul_mem (star z) h

/-- The reads of the actual placed maps lie in the native span. -/
theorem read_mem_nativeSpan {M : Matrix J I ℂ} (hM : M ∈ nativeMaps R u v p q A B) :
    B * M * Aᴴ ∈ nativeSpan R u v p q := by
  let Sp := nativeSpan R u v p q
  refine Submodule.span_induction (p := fun N _ => B * N * Aᴴ ∈ Sp) ?_ ?_ ?_ ?_ hM
  · rintro N ⟨G, κ, hκ, hG⟩
    have h : B * N * Aᴴ = κ⁻¹ • G.table.map read := by rw [hG, smul_smul, inv_mul_cancel₀ hκ, one_smul]
    rw [h]
    exact Sp.smul_mem _ (table_mem_nativeSpan G)
  · rw [Matrix.mul_zero, Matrix.zero_mul]; exact Sp.zero_mem
  · intro _ _ _ _ h₁ h₂; rw [Matrix.mul_add, Matrix.add_mul]; exact Sp.add_mem h₁ h₂
  · intro z _ _ h; rw [Matrix.mul_smul, Matrix.smul_mul]; exact Sp.smul_mem z h

/-- **The read of a map in two charts**, `M ↦ B M Aᴴ`. -/
def chartRead {I J : Type} [Fintype I] [Fintype J] (A : Matrix (Fin a → Colour) I ℂ)
    (B : Matrix (Fin b → Colour) J ℂ) : Matrix J I ℂ →ₗ[ℂ] Matrix (Fin b → Colour) (Fin a → Colour) ℂ where
  toFun M := B * M * Aᴴ
  map_add' M N := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' z M := by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl

/-- **A placed code diagram is native**: a supported neutral operator on one repeated shore reads its matrix
in the two code charts. -/
theorem mem_nativeMaps_of_supported {side : Bool} {Ia Ib : Type} [Fintype Ia] [Fintype Ib]
    {Ja : Matrix (Fin a → Fin l ⊕ Fin r) Ia ℂ} {Jb : Matrix (Fin b → Fin l ⊕ Fin r) Ib ℂ} {T : Matrix Ib Ia ℂ}
    (G : SupportedNeutralOperator (R := R) (side := side) read Ja Jb T) :
    T ∈ nativeMaps R (fun _ => side) (fun _ => side) (fun _ => 0) (fun _ => 0) Ja Jb :=
  mem_nativeMaps_of_read G.placed G.scale G.nonzero T G.read

/-- **A native object** (Theorem 42.2): a charged cut (physical word `word`, currents `cur`) with an orthonormal
chart of the range of a projection in the native span. -/
structure NativeObject (R : ResiduePalette P) where
  n : ℕ
  word : Fin n → Bool
  cur : Fin n → R.PortCurrent
  X : Type
  [fin : Fintype X]
  [dec : DecidableEq X]
  chart : Matrix (Fin n → Colour) X ℂ
  iso : chartᴴ * chart = 1
  /-- The projection onto the range of the chart lies in the native span. -/
  proj : chart * chartᴴ ∈ nativeSpan R word word cur cur

attribute [instance] NativeObject.fin NativeObject.dec

namespace NativeObject

/-- **The native maps between two objects**: the maps whose read in the two charts lies in the native span. -/
def Hom (Y Z : NativeObject R) : Submodule ℂ (Matrix Z.X Y.X ℂ) :=
  (nativeSpan R Y.word Z.word Y.cur Z.cur).comap (chartRead Y.chart Z.chart)

variable {Y Z T U : NativeObject R}

/-- A map is native when its charted form lies in the native span. -/
theorem mem_hom_iff {f : Matrix Z.X Y.X ℂ} :
    f ∈ Y.Hom Z ↔ Z.chart * f * Y.chartᴴ ∈ nativeSpan R Y.word Z.word Y.cur Z.cur :=
  Iff.rfl

/-- The identity is a native map. -/
theorem one_mem (Y : NativeObject R) : (1 : Matrix Y.X Y.X ℂ) ∈ Y.Hom Y := by
  rw [mem_hom_iff, Matrix.mul_one]
  exact Y.proj

/-- The composite of native maps is a native map. -/
@[elab_without_expected_type]
theorem comp_mem {f : Matrix Z.X Y.X ℂ} {g : Matrix T.X Z.X ℂ} (hf : f ∈ Y.Hom Z) (hg : g ∈ Z.Hom T) :
    g * f ∈ Y.Hom T := by
  rw [mem_hom_iff] at hf hg ⊢
  have e : T.chart * (g * f) * Y.chartᴴ = T.chart * g * Z.chartᴴ * (Z.chart * f * Y.chartᴴ) := by
    calc T.chart * (g * f) * Y.chartᴴ = T.chart * g * (Z.chartᴴ * Z.chart) * f * Y.chartᴴ := by
          rw [Z.iso, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [e]
  exact nativeSpan_series hf hg

/-- The adjoint of a native map is a native map. -/
theorem adjoint_mem (Mi : MirrorData R) {f : Matrix Z.X Y.X ℂ} (hf : f ∈ Y.Hom Z) : fᴴ ∈ Z.Hom Y := by
  rw [mem_hom_iff] at hf ⊢
  have e : Y.chart * fᴴ * Z.chartᴴ = (Z.chart * f * Y.chartᴴ)ᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [e]
  exact nativeSpan_adjoint Mi hf

/-- **A read of actual placed maps between two objects is native.** -/
theorem mem_hom_of_nativeMaps {f : Matrix Z.X Y.X ℂ}
    (hf : f ∈ nativeMaps R Y.word Z.word Y.cur Z.cur Y.chart Z.chart) : f ∈ Y.Hom Z :=
  read_mem_nativeSpan hf

/-- **The tensor product of two objects**: the ordered concatenation of the cuts with the ordered product
chart. -/
abbrev tensor (Y Z : NativeObject R) : NativeObject R where
  n := Y.n + Z.n
  word := Fin.append Y.word Z.word
  cur := Fin.append Y.cur Z.cur
  X := Y.X × Z.X
  chart := orderedProductChart Y.chart Z.chart
  iso := orderedProductChart_isometry _ _ Y.iso Z.iso
  proj := by
    have hY : Y.chart * (1 : Matrix Y.X Y.X ℂ) * Y.chartᴴ ∈ nativeSpan R Y.word Y.word Y.cur Y.cur := by
      rw [Matrix.mul_one]; exact Y.proj
    have hZ : Z.chart * (1 : Matrix Z.X Z.X ℂ) * Z.chartᴴ ∈ nativeSpan R Z.word Z.word Z.cur Z.cur := by
      rw [Matrix.mul_one]; exact Z.proj
    have h := nativeSpan_parallel hY hZ
    rw [← orderedProductChart_kronecker, Matrix.one_kronecker_one, Matrix.mul_one] at h
    exact h

/-- The tensor of native maps is a native map. -/
@[elab_without_expected_type]
theorem tensor_mem {f : Matrix Z.X Y.X ℂ} {g : Matrix U.X T.X ℂ} (hf : f ∈ Y.Hom Z) (hg : g ∈ T.Hom U) :
    f ⊗ₖ g ∈ (Y.tensor T).Hom (Z.tensor U) := by
  rw [mem_hom_iff] at hf hg ⊢
  have h := nativeSpan_parallel hf hg
  rw [← orderedProductChart_kronecker] at h
  exact h

/-- **The object of a packet cut**: its chart, with the projection read by its actual projector. -/
def ofCut {n : ℕ} {word : Fin n → Bool} {cur : Fin n → R.PortCurrent} {X : Type} [Fintype X] [DecidableEq X]
    (A : NativePacketCut R read word cur X) : NativeObject R where
  n := n
  word := word
  cur := cur
  X := X
  chart := A.chart
  iso := A.isometry
  proj := by
    have hs : read (A.projectorScale : P.field.K) ≠ 0 := (map_ne_zero read).mpr A.projectorScale.ne_zero
    have h : A.chart * A.chartᴴ = (read (A.projectorScale : P.field.K))⁻¹ • A.projector.table.map read := by
      rw [A.projectorRead, smul_smul, inv_mul_cancel₀ hs, one_smul]
    rw [h]
    exact Submodule.smul_mem _ _ (table_mem_nativeSpan A.projector)

/-- **A paid map between packet cuts is native.** -/
theorem mem_hom_of_paidMap {n m : ℕ} {u₁ : Fin n → Bool} {v₁ : Fin m → Bool} {p₁ : Fin n → R.PortCurrent}
    {q₁ : Fin m → R.PortCurrent} {X Y₁ : Type} [Fintype X] [DecidableEq X] [Fintype Y₁] [DecidableEq Y₁]
    {A₁ : NativePacketCut R read u₁ p₁ X} {B₁ : NativePacketCut R read v₁ q₁ Y₁} {f : Matrix Y₁ X ℂ}
    (F : A₁.PaidMap B₁ f) : f ∈ (ofCut A₁).Hom (ofCut B₁) :=
  mem_hom_of_nativeMaps (mem_nativeMaps_of_read F.placed (A₁.multiplier B₁ F.scale)
    (mul_ne_zero ((map_ne_zero read).mpr F.scale.ne_zero) (Units.ne_zero _)) f F.read)

/-- **Another orthonormal chart of the same range**: the object with the chart `J`, when `J Jᴴ` is the projection
of `Y` (the coordinates of a letter, Theorem 14.1). -/
def rechart (Y : NativeObject R) {Z : Type} [Fintype Z] [DecidableEq Z] (J : Matrix (Fin Y.n → Colour) Z ℂ)
    (iso : Jᴴ * J = 1) (range : J * Jᴴ = Y.chart * Y.chartᴴ) : NativeObject R where
  n := Y.n
  word := Y.word
  cur := Y.cur
  X := Z
  chart := J
  iso := iso
  proj := by rw [range]; exact Y.proj

/-- **The range of a native projection** (Theorem 42.2: orthogonal ranges of projections in the spans): for an
isometry `ι` into the coordinates of `Y` whose range projection `ι ιᴴ` is native, the object with the chart
`Y.chart ι`. -/
def ofRange (Y : NativeObject R) {Z : Type} [Fintype Z] [DecidableEq Z] (ι : Matrix Y.X Z ℂ) (iso : ιᴴ * ι = 1)
    (proj : ι * ιᴴ ∈ Y.Hom Y) : NativeObject R where
  n := Y.n
  word := Y.word
  cur := Y.cur
  X := Z
  chart := Y.chart * ι
  iso := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Y.chartᴴ, Y.iso, Matrix.one_mul, iso]
  proj := by
    have h := (mem_hom_iff (Y := Y) (Z := Y)).mp proj
    rw [Matrix.conjTranspose_mul]
    simpa only [Matrix.mul_assoc] using h

section Range

variable {Z' : Type} [Fintype Z'] [DecidableEq Z'] {ι : Matrix Y.X Z' ℂ} {iso : ιᴴ * ι = 1}
  {proj : ι * ιᴴ ∈ Y.Hom Y}

/-- A map out of a range object is native when its composite with the adjoint inclusion is. -/
theorem mem_ofRange_hom_iff {f : Matrix T.X Z' ℂ} : f ∈ (Y.ofRange ι iso proj).Hom T ↔ f * ιᴴ ∈ Y.Hom T := by
  change T.chart * f * (Y.chart * ι)ᴴ ∈ nativeSpan R Y.word T.word Y.cur T.cur ↔
    T.chart * (f * ιᴴ) * Y.chartᴴ ∈ nativeSpan R Y.word T.word Y.cur T.cur
  rw [Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- A map into a range object is native when its composite with the inclusion is. -/
theorem mem_hom_ofRange_iff {f : Matrix Z' T.X ℂ} : f ∈ T.Hom (Y.ofRange ι iso proj) ↔ ι * f ∈ T.Hom Y := by
  change Y.chart * ι * f * T.chartᴴ ∈ nativeSpan R T.word Y.word T.cur Y.cur ↔
    Y.chart * (ι * f) * T.chartᴴ ∈ nativeSpan R T.word Y.word T.cur Y.cur
  simp only [Matrix.mul_assoc]

/-- The inclusion of the range is native. -/
theorem ofRange_incl_mem : ι ∈ (Y.ofRange ι iso proj).Hom Y := by
  rw [mem_ofRange_hom_iff]
  exact proj

/-- The projection onto the range is native. -/
theorem ofRange_proj_mem : ιᴴ ∈ Y.Hom (Y.ofRange ι iso proj) := by
  rw [mem_hom_ofRange_iff]
  exact proj

end Range

end NativeObject

end SymPlGH.Even.Support
