module

public import SymPlGH.Evaluation.Odd.Record.PhysicalFrameRays
public import SymPlGH.Evaluation.Odd.Record.PinnedPlanar
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeLiftsGens
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedMonoidal
public import SymPlGH.Evaluation.Odd.Record.VerificationInvariants
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeVacua

@[expose] public section

attribute [local simp] Function.swap

/-!
# Opened maps realized physically with no free legs

Lemma 13.19 (in the central case, in right-free coordinates these maps are `X K → Y K`, `(I ⊗ m)(f ⊗ I)`,
and restriction at `1_K` is inverse to this extension). They are automatically left-linear; see
Lemma 13.25 (the composition and tensor rules of the reference tree),
Lemma 13.28 (any number of occurrences gives one actual tensor at the boundary of the frame and the remaining free
legs, followed by a fixed linear reading; reflection takes the adjoint) and Lemma 15.19.

An opened map `E F(u) → F(v)` is *realized physically with no free legs* in a physical frame (`Phys0`) when the
constant family of it is realized (`PhysHolds`). The planar maps without legs over a set of generators (`Planar0`) are
closed under the node rules of the reference tree (`planar0_atUnit`, `planar0_leftExtend`, `planar0_compNode`,
`planar0_tensorConj`, `planar0_tensorNode`), so over the maps realized physically (`physGens`) and in a frame with the
physical closure of the frame operations, the realized opened maps are closed under composition, tensor products,
transport along equal words, the identities, nonzero multiples and the cuts by a central element whose cut of the empty
word is realized (`phys0_ocomp`, `phys0_otensor`, `phys0_ocast`, `phys0_oid`, `phys0_smul`, `phys0_ocut`), hence under
the cables of passages (`phys0_letterCable`).

**Restriction at the unit** (Lemma 13.19, central case): a left-linear map `X : F(u) → F(v)` is the product of the
reference with its value at `1 ⊗ y`, `X = (m ⊗ 1)(1 ⊗ φ)` with `φ = X(η ⊗ ·)` (`eq_mul_unitRead`). So an opened
bimodule map is realized as soon as its value at the unit `φ : u → R ⊗ v` is, a map whose source has no reference and
so no spectator legs (`phys0_of_unitRead`); the spectators are carried by the frame product.

Bundling a realized opened bimodule map with the realization of its adjoint (`OPhys`), the bundles are closed under
the same operations (`OPhys.ocomp`, `OPhys.otensor`, `OPhys.ocast`, `OPhys.oid`, `OPhys.smul`, `OPhys.ocut`,
`OPhys.letterCable`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix Shape PhysicalFrame RecordDatum
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {q : ℕ}

local notation "⟦" s "⟧" => Idx R.Reg R.letterDim s

/-! ## Planar maps without legs -/

section Planar

variable (CL : RecordCodeLegs R laws q) (X : LegGens R q)

/-- **A planar map without legs** over the generators `X` Lemma 17.24. -/
abbrev Planar0 {s t : Shape R.letters} (M : Matrix ⟦t⟧ ⟦s⟧ L.K) : Prop :=
  PlanarHolds R laws CL X (m := 0) fun _ => M

/-- **A planar opened map without legs**: an opened map `E F(u) → F(v)` planar without legs. -/
abbrev OPlanar0 {u v : List (Fin R.letters)} (f : R.OMap u v) : Prop :=
  Planar0 CL X (s := .prod (.prod .ref .ref) (.word u)) (t := .prod .ref (.word v)) f

variable {CL X}

namespace Planar0

/-- Maps planar with no free legs are closed under composition. -/
theorem mul {s t r : Shape R.letters} {M : Matrix ⟦r⟧ ⟦t⟧ L.K} {N : Matrix ⟦t⟧ ⟦s⟧ L.K}
    (hM : Planar0 CL X M) (hN : Planar0 CL X N) : Planar0 CL X (M * N) :=
  PlanarHolds.const_mul hM hN

/-- Maps planar with no free legs are closed under Kronecker products. -/
theorem kron {s t s' t' : Shape R.letters} {M : Matrix ⟦t⟧ ⟦s⟧ L.K} {N : Matrix ⟦t'⟧ ⟦s'⟧ L.K}
    (hM : Planar0 CL X M) (hN : Planar0 CL X N) :
    Planar0 CL X (s := .prod s s') (t := .prod t t') (M ⊗ₖ N) :=
  PlanarHolds.const_kron M (fun _ => N) hM hN

/-- A map planar with no free legs stays planar when tensored with the identity of a word. -/
theorem kron_one {s t : Shape R.letters} {w : List (Fin R.letters)} {M : Matrix ⟦t⟧ ⟦s⟧ L.K}
    (hM : Planar0 CL X M) :
    Planar0 CL X (s := .prod s (.word w)) (t := .prod t (.word w)) (M ⊗ₖ (1 : Matrix ⟦.word w⟧ ⟦.word w⟧ L.K)) :=
  PlanarHolds.kron_one (fun _ => M) hM

/-- The identity is planar with no free legs. -/
theorem one (s : Shape R.letters) : Planar0 CL X (s := s) (t := s) (1 : Matrix ⟦s⟧ ⟦s⟧ L.K) :=
  PlanarHolds.one

/-- Every base map of the record is planar with no free legs. -/
theorem base {s t : Shape R.letters} {M : Matrix ⟦t⟧ ⟦s⟧ L.K} (h : RecordBase R laws M) : Planar0 CL X M :=
  PlanarHolds.base M h

/-- Every extra generator with no legs is planar with no free legs. -/
theorem extra {s t : Shape R.letters} {M : Matrix ⟦t⟧ ⟦s⟧ L.K} (h : X (m := 0) fun _ => M) : Planar0 CL X M :=
  PlanarHolds.extra _ h

/-- Reindexing the rows by the inverse associator. -/
theorem rows_assoc_symm {a b c s : Shape R.letters} {M : Matrix ⟦.prod (.prod a b) c⟧ ⟦s⟧ L.K}
    (h : Planar0 CL X M) : Planar0 CL X (s := s) (t := .prod a (.prod b c))
      (M.submatrix (Equiv.prodAssoc ⟦a⟧ ⟦b⟧ ⟦c⟧).symm id) := by
  rw [submatrix_rows_eq M (Equiv.prodAssoc ⟦a⟧ ⟦b⟧ ⟦c⟧).symm]
  exact mul PlanarHolds.assoc_symm h

/-- Reindexing the rows by the associator. -/
theorem rows_assoc {a b c s : Shape R.letters} {M : Matrix ⟦.prod a (.prod b c)⟧ ⟦s⟧ L.K}
    (h : Planar0 CL X M) : Planar0 CL X (s := s) (t := .prod (.prod a b) c)
      (M.submatrix (Equiv.prodAssoc ⟦a⟧ ⟦b⟧ ⟦c⟧) id) := by
  rw [submatrix_rows_eq' M (Equiv.prodAssoc ⟦a⟧ ⟦b⟧ ⟦c⟧)]
  exact mul PlanarHolds.assoc h

/-- Reindexing the columns by the inverse associator. -/
theorem cols_assoc {a b c s : Shape R.letters} {M : Matrix ⟦s⟧ ⟦.prod (.prod a b) c⟧ L.K}
    (h : Planar0 CL X M) : Planar0 CL X (s := .prod a (.prod b c)) (t := s)
      (M.submatrix id (Equiv.prodAssoc ⟦a⟧ ⟦b⟧ ⟦c⟧).symm) := by
  rw [submatrix_cols_eq M (Equiv.prodAssoc ⟦a⟧ ⟦b⟧ ⟦c⟧).symm]
  exact mul h PlanarHolds.assoc

/-- Reindexing the columns by the associator. -/
theorem cols_assoc_symm {a b c s : Shape R.letters} {M : Matrix ⟦s⟧ ⟦.prod a (.prod b c)⟧ L.K}
    (h : Planar0 CL X M) : Planar0 CL X (s := .prod (.prod a b) c) (t := s)
      (M.submatrix id (Equiv.prodAssoc ⟦a⟧ ⟦b⟧ ⟦c⟧)) := by
  rw [submatrix_cols_eq' M (Equiv.prodAssoc ⟦a⟧ ⟦b⟧ ⟦c⟧)]
  exact mul h PlanarHolds.assoc_symm

end Planar0

/-- **The value at the unit of a planar map is planar**: the composite with `η ⊗ I`. -/
theorem planar0_atUnit {sV sY : Shape R.letters} {M : Matrix ⟦.prod .ref sV⟧ ⟦.prod (.prod .ref .ref) sY⟧ L.K}
    (h : Planar0 CL X M) :
    Planar0 CL X (s := .prod .ref sY) (t := .prod .ref sV) (atUnit (R.regAlgebra laws) M) := by
  rw [atUnit_eq_mul]
  exact Planar0.mul h (Planar0.kron (Planar0.base RecordBase.unit) (Planar0.one _))

/-- **The extension on the left of a planar map is planar**: `(m ⊗ I)(I ⊗ X)`. -/
theorem planar0_leftExtend {sV sY : Shape R.letters} {M : Matrix ⟦.prod .ref sV⟧ ⟦.prod .ref sY⟧ L.K}
    (h : Planar0 CL X M) :
    Planar0 CL X (s := .prod (.prod .ref .ref) sY) (t := .prod .ref sV) (leftExtend (R.regAlgebra laws) M) := by
  have e : leftExtend (R.regAlgebra laws) M = ((R.regAlgebra laws).mul ⊗ₖ (1 : Matrix ⟦sV⟧ ⟦sV⟧ L.K)) *
      (((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ M).submatrix (Equiv.prodAssoc R.Reg R.Reg ⟦sV⟧) id).submatrix id
        (Equiv.prodAssoc R.Reg R.Reg ⟦sY⟧) := by
    rw [leftExtend_eq_mul, Matrix.submatrix_submatrix]
    rfl
  rw [e]
  exact Planar0.mul (Planar0.kron (Planar0.base RecordBase.mul) (Planar0.one _))
    (Planar0.cols_assoc_symm (Planar0.rows_assoc (Planar0.kron (Planar0.one .ref) h)))

/-- **The composition rule of planar maps is planar**: `Z (I ⊗ atUnit M)`. -/
theorem planar0_compNode {sW sV sY : Shape R.letters}
    {Z : Matrix ⟦.prod .ref sW⟧ ⟦.prod (.prod .ref .ref) sV⟧ L.K}
    {M : Matrix ⟦.prod .ref sV⟧ ⟦.prod (.prod .ref .ref) sY⟧ L.K}
    (hZ : Planar0 CL X Z) (hM : Planar0 CL X M) :
    Planar0 CL X (s := .prod (.prod .ref .ref) sY) (t := .prod .ref sW) (compNode (R.regAlgebra laws) Z M) := by
  have e : compNode (R.regAlgebra laws) Z M = Z *
      (((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ atUnit (R.regAlgebra laws) M).submatrix
        (Equiv.prodAssoc R.Reg R.Reg ⟦sV⟧) id).submatrix id (Equiv.prodAssoc R.Reg R.Reg ⟦sY⟧) := by
    rw [compNode_eq_mul, Matrix.submatrix_submatrix]
    rfl
  rw [e]
  exact Planar0.mul hZ
    (Planar0.cols_assoc_symm (Planar0.rows_assoc (Planar0.kron (Planar0.one .ref) (planar0_atUnit hM))))

/-- **The second branch carried past a word, for planar maps, is planar.** -/
theorem planar0_tensorConj {sV sY sY' : Shape R.letters} {wV' : List (Fin R.letters)}
    (PY : RefPassage R.Reg ⟦sY⟧ L.K)
    (c : Planar0 CL X (s := .prod .ref sY) (t := .prod sY .ref) PY.c)
    (cinv : Planar0 CL X (s := .prod sY .ref) (t := .prod .ref sY) PY.cinv)
    {Z : Matrix ⟦.prod .ref sV⟧ ⟦.prod (.prod .ref .ref) sY⟧ L.K}
    {M : Matrix ⟦.prod .ref (.word wV')⟧ ⟦.prod (.prod .ref .ref) sY'⟧ L.K}
    (hZ : Planar0 CL X Z) (hM : Planar0 CL X M) :
    Planar0 CL X (s := .prod .ref (.prod sY sY')) (t := .prod .ref (.prod sV (.word wV')))
      (tensorConj (R.regAlgebra laws) PY Z M) := by
  rw [tensorConj_eq_mul]
  have hA := Planar0.cols_assoc (Planar0.rows_assoc_symm (Planar0.kron_one (w := wV')
    (Planar0.mul (r := .prod .ref sV) (t := .prod .ref sY) (s := .prod sY .ref) (planar0_atUnit hZ) cinv)))
  have hB := Planar0.kron (s := sY) (t := sY) (s' := .prod .ref sY') (t' := .prod .ref (.word wV'))
    (Planar0.one sY) (planar0_atUnit hM)
  have hC : Planar0 CL X (s := .prod .ref (.prod sY sY')) (t := .prod sY (.prod .ref sY'))
      ((PY.c ⊗ₖ (1 : Matrix ⟦sY'⟧ ⟦sY'⟧ L.K)).submatrix (Equiv.prodAssoc ⟦sY⟧ R.Reg ⟦sY'⟧).symm
        (Equiv.prodAssoc R.Reg ⟦sY⟧ ⟦sY'⟧).symm) := by
    have h1 : Planar0 CL X (s := .prod (.prod .ref sY) sY') (t := .prod (.prod sY .ref) sY')
        (PY.c ⊗ₖ (1 : Matrix ⟦sY'⟧ ⟦sY'⟧ L.K)) := Planar0.kron c (Planar0.one _)
    have e : (PY.c ⊗ₖ (1 : Matrix ⟦sY'⟧ ⟦sY'⟧ L.K)).submatrix (Equiv.prodAssoc ⟦sY⟧ R.Reg ⟦sY'⟧).symm
        (Equiv.prodAssoc R.Reg ⟦sY⟧ ⟦sY'⟧).symm =
        (1 : Matrix ⟦.prod (.prod sY .ref) sY'⟧ ⟦.prod (.prod sY .ref) sY'⟧ L.K).submatrix
          (Equiv.prodAssoc ⟦sY⟧ R.Reg ⟦sY'⟧).symm id * (PY.c ⊗ₖ (1 : Matrix ⟦sY'⟧ ⟦sY'⟧ L.K)) *
        (1 : Matrix ⟦.prod (.prod .ref sY) sY'⟧ ⟦.prod (.prod .ref sY) sY'⟧ L.K).submatrix id
          (Equiv.prodAssoc R.Reg ⟦sY⟧ ⟦sY'⟧).symm := submatrix_eq_mul _ _ _
    rw [e]
    exact Planar0.mul (Planar0.mul PlanarHolds.assoc_symm h1) PlanarHolds.assoc
  exact Planar0.mul (Planar0.mul hA hB) hC

/-- **The tensor rule of planar maps is planar.** -/
theorem planar0_tensorNode {sV sY sY' : Shape R.letters} {wV' : List (Fin R.letters)}
    (PY : RefPassage R.Reg ⟦sY⟧ L.K)
    (c : Planar0 CL X (s := .prod .ref sY) (t := .prod sY .ref) PY.c)
    (cinv : Planar0 CL X (s := .prod sY .ref) (t := .prod .ref sY) PY.cinv)
    {Z : Matrix ⟦.prod .ref sV⟧ ⟦.prod (.prod .ref .ref) sY⟧ L.K}
    {M : Matrix ⟦.prod .ref (.word wV')⟧ ⟦.prod (.prod .ref .ref) sY'⟧ L.K}
    (hZ : Planar0 CL X Z) (hM : Planar0 CL X M) :
    Planar0 CL X (s := .prod (.prod .ref .ref) (.prod sY sY')) (t := .prod .ref (.prod sV (.word wV')))
      (tensorNode (R.regAlgebra laws) PY Z M) :=
  planar0_leftExtend (sV := .prod sV (.word wV')) (sY := .prod sY sY') (planar0_tensorConj PY c cinv hZ hM)

/-- **The composite of planar opened maps is planar** (Lemma 13.25, the composition rule). -/
theorem planar0_ocomp {u v w : List (Fin R.letters)} {g : R.OMap v w} {f : R.OMap u v}
    (hg : OPlanar0 CL X g) (hf : OPlanar0 CL X f) : OPlanar0 CL X (ocomp laws g f) :=
  planar0_compNode (sW := .word w) (sV := .word v) (sY := .word u) hg hf

/-- **The tensor product of planar opened maps is planar** (Lemma 13.25, the tensor rule). -/
theorem planar0_otensor {u v u' v' : List (Fin R.letters)} {f : R.OMap u v} {g : R.OMap u' v'}
    (hf : OPlanar0 CL X f) (hg : OPlanar0 CL X g) : OPlanar0 CL X (otensor laws f g) := by
  have hX := planar0_tensorNode (sY := .word u) (sY' := .word u') (sV := .word v) (wV' := v')
    _ (Planar0.base (RecordBase.passage u)) (Planar0.base (RecordBase.passageInv u)) hf hg
  have e : otensor laws f g =
      (1 : Matrix (R.Reg × (WordIdx R.letterDim v × WordIdx R.letterDim v'))
        (R.Reg × (WordIdx R.letterDim v × WordIdx R.letterDim v')) L.K).submatrix
          (Equiv.prodCongr (Equiv.refl R.Reg) (appendEquiv R.letterDim v v')) id *
        tensorNode (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) f g *
        (1 : Matrix ((R.Reg × R.Reg) × (WordIdx R.letterDim u × WordIdx R.letterDim u'))
          ((R.Reg × R.Reg) × (WordIdx R.letterDim u × WordIdx R.letterDim u')) L.K).submatrix id
          (Equiv.prodCongr (Equiv.refl (R.Reg × R.Reg)) (appendEquiv R.letterDim u u')) :=
    submatrix_eq_mul _ _ _
  rw [e]
  exact Planar0.mul (Planar0.mul (Planar0.base (RecordBase.appendRows v v')) hX)
    (Planar0.base (RecordBase.appendCols u u'))

/-- **The opened identity of a word is planar**: the extension of the identity. -/
theorem planar0_oid (u : List (Fin R.letters)) : OPlanar0 CL X (oid laws u) := by
  rw [oid_eq_leftExtend]
  exact planar0_leftExtend (sV := .word u) (sY := .word u) (Planar0.one (.prod .ref (.word u)))

end Planar

/-! ## Opened maps realized physically with no free legs -/

variable (PF : PhysicalFrame R q)

/-- **The maps realized physically**, as generators. -/
def physGens : LegGens R q := fun T => PhysHolds PF T

/-- **An opened map realized physically with no free legs** (Lemma 17.24). -/
abbrev Phys0 {u v : List (Fin R.letters)} (f : R.OMap u v) : Prop :=
  PhysHolds PF (RecordDatum.WholeLifts.noLegs q f)

variable {PF} {CL : RecordCodeLegs R laws q}

/-- **A planar map without legs over the maps realized physically is realized**, given the physical closure of the
frame operations. -/
theorem physHolds_of_planar0 (C : PhysicalClosure PF laws CL) {s t : Shape R.letters} {M : Matrix ⟦t⟧ ⟦s⟧ L.K}
    (h : Planar0 CL (physGens PF) M) : PhysHolds PF (m := 0) fun _ => M :=
  physHolds_of_planarHolds C (X := physGens PF) (fun hT => hT) h

/-- A map physically realized with no legs is planar with no free legs for the physical generators.
-/
theorem planar0_of_physHolds {s t : Shape R.letters} {M : Matrix ⟦t⟧ ⟦s⟧ L.K}
    (h : PhysHolds PF (m := 0) fun _ => M) : Planar0 CL (physGens PF) M :=
  Planar0.extra h

/-- Physical opened maps with no legs are closed under composition. -/
theorem phys0_ocomp (C : PhysicalClosure PF laws CL) {u v w : List (Fin R.letters)} {g : R.OMap v w}
    {f : R.OMap u v} (hg : Phys0 PF g) (hf : Phys0 PF f) : Phys0 PF (ocomp laws g f) :=
  physHolds_of_planar0 C (planar0_ocomp (planar0_of_physHolds (CL := CL) hg) (planar0_of_physHolds hf))

/-- Physical opened maps with no legs are closed under tensor products. -/
theorem phys0_otensor (C : PhysicalClosure PF laws CL) {u v u' v' : List (Fin R.letters)} {f : R.OMap u v}
    {g : R.OMap u' v'} (hf : Phys0 PF f) (hg : Phys0 PF g) : Phys0 PF (otensor laws f g) :=
  physHolds_of_planar0 C (planar0_otensor (planar0_of_physHolds (CL := CL) hf) (planar0_of_physHolds hg))

/-- The identity is a physical opened map with no legs. -/
theorem phys0_oid (C : PhysicalClosure PF laws CL) (u : List (Fin R.letters)) : Phys0 PF (oid laws u) :=
  physHolds_of_planar0 C (planar0_oid (CL := CL) (X := physGens PF) u)

/-- **The extension on the left of a realized map is realized**: the frame product (Lemma 13.28). -/
theorem phys0_leftExtend (C : PhysicalClosure PF laws CL) {u v : List (Fin R.letters)}
    {M : Matrix ⟦.prod .ref (.word v)⟧ ⟦.prod .ref (.word u)⟧ L.K} (h : PhysHolds PF (m := 0) fun _ => M) :
    Phys0 PF (u := u) (v := v) (leftExtend (R.regAlgebra laws) M) :=
  physHolds_of_planar0 C (planar0_leftExtend (planar0_of_physHolds (CL := CL) h))

/-! ## Nonzero multiples, cuts and cables -/

/-- Adding spectators commutes with scalar multiplication. -/
theorem withSpectators_smul {s t : Shape R.letters} {P k k' : ℕ} {σ : Fin k → PF.LegSort} {σ' : Fin k' → PF.LegSort}
    (e : Fin k' ≃ Fin (P + k)) (c : ℂ) (T : (Fin P → Fin q) → Matrix ⟦t⟧ ⟦s⟧ ℂ) :
    PF.withSpectators (σ := σ) (σ' := σ') e (fun w => c • T w) = c • PF.withSpectators (σ := σ) (σ' := σ') e T := by
  ext y x
  simp only [withSpectators, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

/-- Applying a leg reduction commutes with scalar multiplication. -/
theorem LegReduction.apply_smul {P m : ℕ} {α β : Type} [Fintype α] [Fintype β] (ρ : LegReduction P m) (c : ℂ)
    (T : (Fin P → Fin q) → Matrix α β ℂ) (u : Fin m → Fin q) :
    ρ.apply (fun w => c • T w) u = c • ρ.apply T u := by
  unfold LegReduction.apply
  rw [Finset.smul_sum]

/-- **Nonzero multiples of realized maps are realized**: the same diagram, the scalar taken into the map. -/
theorem physHolds_smul {m : ℕ} {s t : Shape R.letters} {T : (Fin m → Fin q) → Matrix ⟦t⟧ ⟦s⟧ L.K} (k : L.K)
    (hk : k ≠ 0) (h : PhysHolds PF T) : PhysHolds PF fun u => k • T u := by
  intro a
  obtain ⟨b, P, τ, e, ρ, T', F, c, hc, hsort, hoff, hread, hroot, hT⟩ := h a
  have hk' : L.complexEmbedding k ≠ 0 := fun h0 => hk (L.complexEmbedding.injective (h0.trans (map_zero _).symm))
  refine ⟨b, P, τ, e, ρ, fun w => L.complexEmbedding k • T' w, F, c / L.complexEmbedding k,
    div_ne_zero hc hk', hsort, fun w hw => by simp only [hoff w hw, smul_zero], ?_, hroot, ?_⟩
  · rw [hread, withSpectators_smul, smul_smul, div_mul_cancel₀ _ hk']
  · funext u
    rw [LegReduction.apply_smul, ← congrFun hT u]
    ext i j
    simp [Matrix.map_apply, Matrix.smul_apply, map_mul]

/-- Physical opened maps with no legs are closed under nonzero scalar multiples. -/
theorem phys0_smul {u v : List (Fin R.letters)} {f : R.OMap u v} (k : L.K) (hk : k ≠ 0) (h : Phys0 PF f) :
    Phys0 PF (k • f) :=
  physHolds_smul k hk h

/-- **The cut of a realized left-linear map by a central element whose cut of the empty word is realized is
realized**: `ocut z f = (ocut z (oid []) ⊗ oid v) ∘ f`. -/
theorem phys0_ocut (C : PhysicalClosure PF laws CL) {u v : List (Fin R.letters)} {z : R.Reg → L.K}
    (hz : R.IsCentral z) (hzc : Phys0 PF (ocut R z (oid laws []))) {f : R.OMap u v} (hf : R.LeftLinear f)
    (h : Phys0 PF f) : Phys0 PF (ocut R z f) := by
  have e : ocut R z f = ocomp laws (otensor laws (ocut R z (oid laws [])) (oid laws v)) f := by
    rw [otensor_ocut_left laws hz, oid_nil_otensor laws (oid laws v) (leftLinear_oid laws v), ← ocut_ocomp,
      ocomp_oid_left laws f hf]
  rw [e]
  exact phys0_ocomp C (phys0_otensor C hzc (phys0_oid C v)) h

/-! ## Restriction at the unit -/

variable (R) in
/-- **The value of a map of opened words at the unit** (Lemma 13.19, central case): `φ = X(η ⊗ ·)`, a map from the word
`u` to `R ⊗ v`. -/
def RecordDatum.unitRead {u v : List (Fin R.letters)} (X : Matrix ⟦.prod .ref (.word v)⟧ ⟦.prod .ref (.word u)⟧ L.K) :
    Matrix ⟦.prod .ref (.word v)⟧ ⟦.word u⟧ L.K :=
  Matrix.of fun p y => ∑ r, R.unit r * X p (r, y)

/-- **A left-linear map of opened words is the reference multiplied into its value at the unit** (Lemma 13.19, central
case: restriction at `1_K` is inverse to the extension): `X = (m ⊗ 1)(1 ⊗ φ)`, `φ = X(η ⊗ ·)`. -/
theorem eq_mul_unitRead (laws : R.Laws) {u v : List (Fin R.letters)}
    {X : Matrix ⟦.prod .ref (.word v)⟧ ⟦.prod .ref (.word u)⟧ L.K}
    (hX : ∀ x, (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim v) L.K)) *
      X = X * (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K))) :
    X = ((R.regAlgebra laws).mul ⊗ₖ (1 : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim v) L.K)) *
      ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ R.unitRead X).submatrix
        (Equiv.prodAssoc R.Reg R.Reg (WordIdx R.letterDim v)) id := by
  ext ⟨r, y'⟩ ⟨r₀, y⟩
  have hL : ∀ i b, leftMulR (R.regAlgebra laws) (Pi.single r₀ 1) i b = R.mul i (r₀, b) := by
    intro i b
    simp only [leftMulR, Matrix.of_apply, RecordDatum.regAlgebra, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have h1 : ∑ j, R.unit j * ((leftMulR (R.regAlgebra laws) (Pi.single r₀ 1) ⊗ₖ
      (1 : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim v) L.K)) * X) (r, y') (j, y) =
      ∑ b, R.mul r (r₀, b) * R.unitRead X (b, y') y := by
    simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, hL,
      mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      RecordDatum.unitRead, Matrix.of_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have h2 : ∑ j, R.unit j * (X * (leftMulR (R.regAlgebra laws) (Pi.single r₀ 1) ⊗ₖ
      (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K))) (r, y') (j, y) = X (r, y') (r₀, y) := by
    simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, hL,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hu : ∀ j' : R.Reg, ∑ j, R.unit j * (X (r, y') (j', y) * R.mul j' (r₀, j)) =
        X (r, y') (j', y) * (if j' = r₀ then 1 else 0) := by
      intro j'
      rw [← laws.mul_unit j' r₀, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp only [hu, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have h3 : (((R.regAlgebra laws).mul ⊗ₖ (1 : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim v) L.K)) *
      ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ R.unitRead X).submatrix
        (Equiv.prodAssoc R.Reg R.Reg (WordIdx R.letterDim v)) id) (r, y') (r₀, y) =
      ∑ b, R.mul r (r₀, b) * R.unitRead X (b, y') y := by
    simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type,
      Matrix.submatrix_apply, Equiv.prodAssoc_apply, id, RecordDatum.regAlgebra, mul_ite, mul_one, mul_zero,
      ite_mul, zero_mul, one_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [Fintype.sum_eq_single r₀ (fun x hx => Finset.sum_eq_zero fun x₁ _ => Finset.sum_eq_zero fun x₂ _ => by
      simp [hx])]
    simp only [ite_true]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ite_true]
  rw [h3, ← h1, hX, h2]

/-- **An opened bimodule map is realized as soon as its value at the unit is** (Lemma 13.19, central case; Lemma 17.24):
`f = (m ⊗ 1)(1 ⊗ (m ⊗ 1)(1 ⊗ φ))` with `φ` the value of `atUnit f` at the unit, a map from the word `u` to `R ⊗ v`
whose source has no reference; the spectator legs of the two references are carried by the frame product. -/
theorem phys0_of_unitRead (C : PhysicalClosure PF laws CL) {u v : List (Fin R.letters)} {f : R.OMap u v}
    (hf : R.LeftLinear f) (hc : R.LeftComm laws f)
    (h : PhysHolds PF (m := 0) (s := .word u) (t := .prod .ref (.word v))
      fun _ => R.unitRead (atUnit (R.regAlgebra laws) f)) : Phys0 PF f := by
  have e := R.eq_leftExtend_atUnit laws hf
  have hX : PhysHolds PF (m := 0) (s := .prod .ref (.word u)) (t := .prod .ref (.word v))
      fun _ => atUnit (R.regAlgebra laws) f := by
    rw [eq_mul_unitRead laws hc]
    exact physHolds_of_planar0 C (Planar0.mul (Planar0.kron (Planar0.base RecordBase.mul) (Planar0.one _))
      (Planar0.rows_assoc (Planar0.kron (Planar0.one .ref) (planar0_of_physHolds (CL := CL) h))))
  have h' := phys0_leftExtend C hX
  rw [← e] at h'
  exact h'

/-! ## Realized opened bimodule maps with their adjoints -/

variable (laws PF) in
/-- **An opened bimodule map realized physically with its adjoint** (Lemma 13.28: reflection takes the adjoint). -/
def OPhys {u v : List (Fin R.letters)} (f : R.OMap u v) : Prop :=
  R.OBimod laws f ∧ Phys0 PF f ∧ Phys0 PF (oadj laws f)

namespace OPhys

/-- Physical opened maps are closed under composition. -/
theorem ocomp (C : PhysicalClosure PF laws CL) {u v w : List (Fin R.letters)} {g : R.OMap v w} {f : R.OMap u v}
    (hg : OPhys laws PF g) (hf : OPhys laws PF f) : OPhys laws PF (RecordDatum.ocomp laws g f) := by
  refine ⟨obimod_ocomp hg.1 hf.1, phys0_ocomp C hg.2.1 hf.2.1, ?_⟩
  rw [oadj_ocomp]
  exact phys0_ocomp C hf.2.2 hg.2.2

/-- Physical opened maps are closed under tensor products. -/
theorem otensor (C : PhysicalClosure PF laws CL) {u v u' v' : List (Fin R.letters)} {f : R.OMap u v}
    {g : R.OMap u' v'} (hf : OPhys laws PF f) (hg : OPhys laws PF g) :
    OPhys laws PF (RecordDatum.otensor laws f g) := by
  refine ⟨obimod_otensor hf.1 hg.1, phys0_otensor C hf.2.1 hg.2.1, ?_⟩
  rw [oadj_otensor laws f g hf.1.2.2 hg.1.2.1]
  exact phys0_otensor C hf.2.2 hg.2.2

/-- Physical opened maps are preserved by transport. -/
theorem ocast {u v u' v' : List (Fin R.letters)} (hu : u = u') (hv : v = v') {f : R.OMap u v}
    (hf : OPhys laws PF f) : OPhys laws PF (RecordDatum.ocast R hu hv f) := by
  subst hu hv
  exact hf

/-- The identity is a physical opened map. -/
theorem oid (C : PhysicalClosure PF laws CL) (u : List (Fin R.letters)) :
    OPhys laws PF (RecordDatum.oid laws u) := by
  refine ⟨obimod_oid laws u, phys0_oid C u, ?_⟩
  rw [oadj_oid]
  exact phys0_oid C u

/-- Physical opened maps are closed under nonzero scalar multiples. -/
theorem smul {u v : List (Fin R.letters)} {f : R.OMap u v} (k : L.K) (hk : k ≠ 0) (hf : OPhys laws PF f) :
    OPhys laws PF (k • f) := by
  refine ⟨obimod_smul k hf.1, phys0_smul k hk hf.2.1, ?_⟩
  rw [oadj_smul]
  exact phys0_smul (R.conj k) (fun h0 => hk (R.conj.injective (h0.trans (map_zero _).symm))) hf.2.2

/-- The cut by a central self-adjoint element whose cut of the empty word is realized. -/
theorem ocut (C : PhysicalClosure PF laws CL) {u v : List (Fin R.letters)} {z : R.Reg → L.K} (hz : R.IsCentral z)
    (hzs : R.star z = z) (hzc : Phys0 PF (RecordDatum.ocut R z (RecordDatum.oid laws []))) {f : R.OMap u v}
    (hf : OPhys laws PF f) : OPhys laws PF (RecordDatum.ocut R z f) := by
  refine ⟨obimod_ocut hz hf.1, phys0_ocut C hz hzc hf.1.1 hf.2.1, ?_⟩
  rw [oadj_ocut laws hz f hf.1.2.1, hzs]
  exact phys0_ocut C hz hzc (obimod_oadj laws hf.1).1 hf.2.2

/-- **The cable of realized passages through a word is realized with its adjoint.** -/
theorem letterCable (C : PhysicalClosure PF laws CL) {h : List (Fin R.letters)} {e : R.OMap h h}
    {pass : ∀ c, R.OMap (h ++ [c]) ([c] ++ h)} (he : OPhys laws PF e) (hp : ∀ c, OPhys laws PF (pass c)) :
    ∀ x : List (Fin R.letters), OPhys laws PF (RecordDatum.letterCable laws e pass x)
  | [] => by
    simp only [RecordDatum.letterCable]
    exact ocast _ _ he
  | c :: x => by
    simp only [RecordDatum.letterCable]
    exact ocast _ _ (OPhys.ocomp C (OPhys.otensor C (OPhys.oid C [c]) (letterCable C he hp x))
      (ocast _ _ (OPhys.otensor C (hp c) (OPhys.oid C x))))

end OPhys

end SymPlGH.Evaluation.Odd.Record
