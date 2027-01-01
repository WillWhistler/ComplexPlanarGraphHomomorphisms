module

public import SymPlGH.Evaluation.Odd.Record.VerLetterFibre

@[expose] public section

attribute [local simp] Function.swap

/-!
# The generators with other fibre values

Lemma 15.24 (the algebraic realization of the phase comparison is chosen before the pins and the representatives
of the tree states), Lemma 15.16.

The fibre values `wval` of the further generators enter the fibre reading of the diagrams (`VDiag.omega`), not their
physical readings. Replacing them (`VGens.withWval`) keeps the diagrams (`VDiag.withWval`, `VDiag.ofWval`), their
physical readings (`VDiag.phys_withWval`, `VDiag.phys_ofWval`) and the complex spans of these (`cspan_withWval`). So a
fibre on the structure diagrams at the generators is one at the generators with any other fibre values, with the same
map (`LetterFibre.withWval`): the fibre is chosen first, and the fibre values of the generators are read from it.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (SiteMatrix)
open RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **The generators with other fibre values.** -/
abbrev VGens.withWval (G : VGens R) (w : ∀ k, SiteMatrix ℂ (pieceSites G.spin G.parity) (G.src k) (G.tgt k)) :
    VGens R :=
  { G with wval := w }

variable {G : VGens R} {w : ∀ k, SiteMatrix ℂ (pieceSites G.spin G.parity) (G.src k) (G.tgt k)}

/-- The generators with other fibre values have these fibre values. -/
@[simp] theorem VGens.withWval_wval : (G.withWval w).wval = w := rfl

/-- A diagram of the generators as a diagram of the generators with other fibre values. -/
def VDiag.withWval : ∀ {U V : List (Fin G.pieces)}, VDiag G U V → VDiag (G.withWval w) U V
  | _, _, .id U => VDiag.id (G := G.withWval w) U
  | _, _, .mul a => VDiag.mul (G := G.withWval w) a
  | _, _, .unit a => VDiag.unit (G := G.withWval w) a
  | _, _, .symm a c => VDiag.symm (G := G.withWval w) a c
  | _, _, .gen k => VDiag.gen (G := G.withWval w) k
  | _, _, .comp g f => .comp g.withWval f.withWval
  | _, _, .tensor f g => .tensor f.withWval g.withWval
  | _, _, .adj f => .adj f.withWval

/-- A diagram of the generators with other fibre values as a diagram of the generators. -/
def VDiag.ofWval : ∀ {U V : List (Fin G.pieces)}, VDiag (G.withWval w) U V → VDiag G U V
  | _, _, .id U => VDiag.id (G := G) U
  | _, _, .mul a => VDiag.mul (G := G) a
  | _, _, .unit a => VDiag.unit (G := G) a
  | _, _, .symm a c => VDiag.symm (G := G) a c
  | _, _, .gen k => VDiag.gen (G := G) k
  | _, _, .comp g f => .comp g.ofWval f.ofWval
  | _, _, .tensor f g => .tensor f.ofWval g.ofWval
  | _, _, .adj f => .adj f.ofWval

variable (laws : R.Laws) (z : R.Reg → L.K)

/-- **The physical reading does not see the fibre values.** -/
theorem VDiag.phys_withWval : ∀ {U V : List (Fin G.pieces)} (d : VDiag G U V),
    (d.withWval (w := w)).phys laws z = d.phys laws z
  | _, _, .id _ => rfl
  | _, _, .mul _ => rfl
  | _, _, .unit _ => rfl
  | _, _, .symm _ _ => rfl
  | _, _, .gen _ => rfl
  | _, _, .comp g f => congrArg₂ (ocomp laws) (VDiag.phys_withWval g) (VDiag.phys_withWval f)
  | _, _, .tensor f g => congrArg (ocast R _ _) (congrArg₂ (otensor laws) (VDiag.phys_withWval f) (VDiag.phys_withWval g))
  | _, _, .adj f => congrArg (oadj laws) (VDiag.phys_withWval f)

/-- A diagram of the generators with other fibre values, read back as a diagram of the generators, has the same
physical value. -/
theorem VDiag.phys_ofWval : ∀ {U V : List (Fin G.pieces)} (d : VDiag (G.withWval w) U V),
    d.ofWval.phys laws z = d.phys laws z
  | _, _, .id _ => rfl
  | _, _, .mul _ => rfl
  | _, _, .unit _ => rfl
  | _, _, .symm _ _ => rfl
  | _, _, .gen _ => rfl
  | _, _, .comp g f => congrArg₂ (ocomp laws) (VDiag.phys_ofWval g) (VDiag.phys_ofWval f)
  | _, _, .tensor f g => congrArg (ocast R _ _) (congrArg₂ (otensor laws) (VDiag.phys_ofWval f) (VDiag.phys_ofWval g))
  | _, _, .adj f => congrArg (oadj laws) (VDiag.phys_ofWval f)

/-- **The complex spans of the diagrams do not see the fibre values.** -/
theorem cspan_withWval (U V : List (Fin G.pieces)) :
    cspan (laws := laws) (G := G.withWval w) z U V = cspan (laws := laws) (G := G) z U V := by
  unfold cspan
  refine congrArg (Submodule.span ℂ) (Set.ext fun x => ⟨?_, ?_⟩)
  · rintro ⟨d, rfl⟩
    exact ⟨d.ofWval, congrArg cplx (VDiag.phys_ofWval laws z d)⟩
  · rintro ⟨d, rfl⟩
    exact ⟨d.withWval, congrArg cplx (VDiag.phys_withWval laws z d)⟩

/-- **A fibre on the structure diagrams at the generators is one at the generators with other fibre values**, with
the same map. -/
def LetterFibre.withWval (Φ : LetterFibre laws (G := G) z) : LetterFibre laws (G := G.withWval w) z where
  map := Φ.map
  map_comp f g := by
    have h := Φ.map_comp f.ofWval g.ofWval
    rwa [VDiag.phys_ofWval, VDiag.phys_ofWval] at h
  map_tensor f g := by
    have h := Φ.map_tensor f.ofWval g.ofWval
    rwa [VDiag.phys_ofWval, VDiag.phys_ofWval] at h
  map_adj f := by
    have h := Φ.map_adj f.ofWval
    rwa [VDiag.phys_ofWval] at h
  map_id := Φ.map_id
  map_mul := Φ.map_mul
  map_unit := Φ.map_unit
  map_symm := Φ.map_symm
  injective x hx h0 := Φ.injective x (cspan_withWval (w := w) laws z _ _ ▸ hx) h0

/-- A letter fibre with other fibre values has the same map. -/
@[simp] theorem LetterFibre.withWval_map (Φ : LetterFibre laws (G := G) z) :
    (Φ.withWval (w := w)).map = Φ.map := rfl

/-- **The fibre read at the generators gives a fibre on the diagrams**: with the fibre values of the generators
replaced by their readings in a fibre on the structure diagrams, that fibre is a fibre on the diagrams. -/
def LetterFibre.toDiagramFibre (Φ : LetterFibre laws (G := G) z) :
    DiagramFibre laws (G := G.withWval fun k => Φ.map (G.src k) (G.tgt k) (cplx (ocut R z (G.val k)))) z :=
  DiagramFibre.ofLetterFibre Φ.withWval fun _ _ _ => rfl

end SymPlGH.Evaluation.Odd.Record
