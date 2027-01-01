module

public import SymPlGH.Evaluation.Odd.Record.Corner.CornerProof
public import SymPlGH.Evaluation.Odd.Record.VerificationInvariants
public import SymPlGH.Evaluation.Odd.Record.PassageRange
public import SymPlGH.Evaluation.Odd.Record.JuxtaposeDensity

@[expose] public section

attribute [local simp] Function.swap

/-!
# Structural states are uniform over the components of a family

See Section 12.

The structural maps (the identities, the products and units of the letter algebras and the cabled symmetries, under
composition, tensor product and adjoint) are the readings of the diagrams without further generators
(`VerLetters.structGens`, the generators `VerShared.gensWith` at the projections and passages of the letters). Such a
diagram reads at every component `C` of the shared data as an actual map (`structPhys_mem`) whose fibre image is its
formal reading on the pieces live at `C` (`omega_structPhys`), and its reading at `C` is the cut by `C` of its uncut
reading (`structPhys_cut`). A structural map is the reading of a diagram (`exists_diag_of_structural`), so a rational
combination of structural states at one component (`structComb`) is the cut of one uncut map, whose cuts at all
components are actual with the formal fibre image on the live pieces (`structComb_mem`, `omega_structComb`,
`structComb_cut`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (SiteMatrix siteKron siteAdj siteSwap siteMul siteUnit)
open RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- **The generators of the shared data with given projections and passages**: the pieces with their spins and
parities, the projections `proj` and the passages `pass`, with no further generator. The plain marginals and the
letters at positions (`maskW`, `VDiag.maskD`, `lettersAt`) read only the pieces, spins and parities. -/
abbrev VerShared.gensWith (S : VerShared R laws) (proj : R.LetterProjections S.base) (pass : R.Passages S.base) :
    VGens R where
  pieces := S.pieces
  base := S.base
  spin := S.spin
  parity := S.parity
  proj := proj
  pass := pass
  idx := Empty
  src := Empty.elim
  tgt := Empty.elim
  val := fun k => k.elim
  wval := fun k => k.elim

/-- **The structural generators of the shared data**: the grade-zero projections and the supplied passages, with no
further generator. -/
abbrev VerLetters.structGens (S : VerLetters R laws) : VGens R :=
  S.toShared.gensWith S.proj S.pass

namespace VerificationData

variable (V : VerificationData R laws)

/-- **The structural generators satisfy the laws of generators.** -/
theorem structGens_laws : V.toLetters.structGens.Laws laws where
  proj_bimod := V.obimod_proj
  proj_idem := V.proj_idem
  proj_adj := V.proj_adj
  proj_mul := V.proj_mul
  proj_copair := V.proj_copair
  pass_bimod := V.obimod_pass
  val_bimod k := k.elim
  val_compressed k := k.elim

/-- The structural generators have scale one. -/
theorem structGens_scale (a : Fin V.pieces) : V.toLetters.structGens.scale a = 1 :=
  rfl

/-- The structural generators have unit scales. -/
theorem structGens_scale_inv (a : Fin V.pieces) : (V.toLetters.structGens.scale a)⁻¹ = 1 :=
  inv_one

variable {V}

/-- **A structural diagram reads as an actual map at every component.** -/
theorem structPhys_mem (C : VerComp V.toLetters) :
    ∀ {U W : List (Fin V.pieces)} (d : VDiag V.toLetters.structGens U W), d.phys laws C.comp ∈ C.actual U W
  | _, _, .id U => C.id_mem U
  | _, _, .mul a => by
      rw [VDiag.phys_mul]
      exact Submodule.smul_mem _ _ (C.mul_mem a)
  | _, _, .unit a => by
      rw [VDiag.phys_unit]
      exact Submodule.smul_mem _ _ (C.unit_mem a)
  | _, _, .symm a c => C.symm_mem a c
  | _, _, .gen k => k.elim
  | _, _, .comp g f => C.comp_mem _ _ (structPhys_mem C f) (structPhys_mem C g)
  | _, _, .tensor f g => C.tensor_mem _ _ (structPhys_mem C f) (structPhys_mem C g)
  | _, _, .adj f => C.adj_mem _ (structPhys_mem C f)

/-- **A structural diagram has the same fibre image at every component**: its formal reading on the pieces live
there (`VDiag.omegaOn`), zero on the others. -/
theorem omega_structPhys (C : VerComp V.toLetters) :
    ∀ {U W : List (Fin V.pieces)} (d : VDiag V.toLetters.structGens U W),
      C.omega U W (cplx (d.phys laws C.comp)) = d.omegaOn fun p => C.Live p
  | _, _, .id U => by
      by_cases h : C.LiveWord U
      · rw [VDiag.omegaOn_of_liveIn (G := V.toLetters.structGens) (live := fun p => C.Live p)
          (d := VDiag.id (G := V.toLetters.structGens) U) h]
        exact C.omega_id U h
      · rw [VDiag.omegaOn_of_not (G := V.toLetters.structGens) (live := fun p => C.Live p)
          (d := VDiag.id (G := V.toLetters.structGens) U) h]
        exact C.omega_eq_zero_of_not_liveWord_tgt (structPhys_mem C (VDiag.id U)) h
  | _, _, .mul a => by
      by_cases h : C.Live a
      · rw [VDiag.omegaOn_of_liveIn (G := V.toLetters.structGens) (live := fun p => C.Live p)
          (d := VDiag.mul (G := V.toLetters.structGens) a) h, VDiag.phys_mul, V.structGens_scale a, one_smul]
        exact C.omega_mul a h
      · rw [VDiag.omegaOn_of_not (G := V.toLetters.structGens) (live := fun p => C.Live p)
          (d := VDiag.mul (G := V.toLetters.structGens) a) h]
        exact C.omega_eq_zero_of_not_liveWord_tgt (structPhys_mem C (VDiag.mul a)) fun hw =>
          h (hw a (by simp))
  | _, _, .unit a => by
      by_cases h : C.Live a
      · rw [VDiag.omegaOn_of_liveIn (G := V.toLetters.structGens) (live := fun p => C.Live p)
          (d := VDiag.unit (G := V.toLetters.structGens) a) h, VDiag.phys_unit, V.structGens_scale_inv a, one_smul]
        exact C.omega_unit a h
      · rw [VDiag.omegaOn_of_not (G := V.toLetters.structGens) (live := fun p => C.Live p)
          (d := VDiag.unit (G := V.toLetters.structGens) a) h]
        exact C.omega_eq_zero_of_not_liveWord_tgt (structPhys_mem C (VDiag.unit a)) fun hw =>
          h (hw a (by simp))
  | _, _, .symm a c => by
      by_cases h : C.Live a ∧ C.Live c
      · rw [VDiag.omegaOn_of_liveIn (G := V.toLetters.structGens) (live := fun p => C.Live p)
          (d := VDiag.symm (G := V.toLetters.structGens) a c) h]
        exact C.omega_symm a c h.1 h.2
      · rw [VDiag.omegaOn_of_not (G := V.toLetters.structGens) (live := fun p => C.Live p)
          (d := VDiag.symm (G := V.toLetters.structGens) a c) h]
        exact C.omega_eq_zero_of_not_liveWord_tgt (structPhys_mem C (VDiag.symm a c)) fun hw =>
          h ⟨hw a (by simp), hw c (by simp)⟩
  | _, _, .gen k => k.elim
  | _, _, .comp g f => by
      show C.omega _ _ (cplx (ocomp laws (g.phys laws C.comp) (f.phys laws C.comp))) = _
      rw [C.omega_comp _ _ (structPhys_mem C f) (structPhys_mem C g), omega_structPhys C g, omega_structPhys C f,
        VDiag.omegaOn_comp]
  | _, _, .tensor f g => by
      show C.omega _ _ (cplx (ocast R _ _ (otensor laws (f.phys laws C.comp) (g.phys laws C.comp)))) = _
      rw [C.omega_tensor _ _ (structPhys_mem C f) (structPhys_mem C g), omega_structPhys C f,
        omega_structPhys C g, VDiag.omegaOn_tensor]
  | _, _, .adj f => by
      show C.omega _ _ (cplx (oadj laws (f.phys laws C.comp))) = _
      rw [C.omega_adj _ (structPhys_mem C f), omega_structPhys C f, VDiag.omegaOn_adj]

/-- **The reading of a structural diagram at a component is the cut of its uncut reading** (Lemma 15.17: the
component passes the ranges of the letter algebras). -/
theorem structPhys_cut (C : VerComp V.toLetters) {U W : List (Fin V.pieces)}
    (d : VDiag V.toLetters.structGens U W) : d.phys laws C.comp = ocut R C.comp (d.phys laws R.unit) :=
  phys_cut V.structGens_laws C.comp_central C.comp_idem (VerificationData.star_comp ⟨V.toLetters, C⟩)
    C.comp_passes_words d

variable (V) in
/-- **A structural map on a set of pieces is the reading of a structural diagram on these pieces.** -/
theorem exists_diag_of_structuralIn {P : Fin V.pieces → Prop} {U W : List (Fin V.pieces)} {f : V.NMor U W}
    (hf : V.IsStructuralIn P f) :
    ∃ d : VDiag V.toLetters.structGens U W, d.LiveIn P ∧ f.1 = d.phys laws V.comp := by
  induction hf with
  | id U hU => exact ⟨VDiag.id (G := V.toLetters.structGens) U, hU, rfl⟩
  | symm a c ha hc => exact ⟨VDiag.symm (G := V.toLetters.structGens) a c, ⟨ha, hc⟩, rfl⟩
  | unit a ha =>
    refine ⟨VDiag.unit (G := V.toLetters.structGens) a, ha, ?_⟩
    rw [VDiag.phys_unit, V.structGens_scale_inv a, one_smul]
    rfl
  | mul a ha =>
    refine ⟨VDiag.mul (G := V.toLetters.structGens) a, ha, ?_⟩
    rw [VDiag.phys_mul, V.structGens_scale a, one_smul]
    rfl
  | comp _ _ hg hf =>
    obtain ⟨dg, hlg, hdg⟩ := hg
    obtain ⟨df, hlf, hdf⟩ := hf
    exact ⟨VDiag.comp dg df, ⟨hlg, hlf⟩, by show ocomp laws _ _ = ocomp laws _ _; rw [hdg, hdf]⟩
  | tensor _ _ hf hg =>
    obtain ⟨df, hlf, hdf⟩ := hf
    obtain ⟨dg, hlg, hdg⟩ := hg
    exact ⟨VDiag.tensor df dg, ⟨hlf, hlg⟩, by
      show ocast R _ _ (otensor laws _ _) = ocast R _ _ (otensor laws _ _); rw [hdf, hdg]⟩
  | adj _ hf =>
    obtain ⟨df, hlf, hdf⟩ := hf
    exact ⟨VDiag.adj df, hlf, by show oadj laws _ = oadj laws _; rw [hdf]⟩

/-- **A rational combination of structural diagrams**, read at `z`. -/
def structComb {U W : List (Fin V.pieces)} (l : List (VDiag V.toLetters.structGens U W × ℚ)) (z : R.Reg → L.K) :
    R.OMap (R.jflat V.base U) (R.jflat V.base W) :=
  (l.map fun dq => (dq.2 : L.K) • dq.1.phys laws z).sum

/-- Structural combinations are actual at every component. -/
theorem structComb_mem (C : VerComp V.toLetters) {U W : List (Fin V.pieces)}
    (l : List (VDiag V.toLetters.structGens U W × ℚ)) : structComb (V := V) l C.comp ∈ C.actual U W := by
  induction l with
  | nil => exact Submodule.zero_mem _
  | cons dq l ih =>
    simp only [structComb, List.map_cons, List.sum_cons] at ih ⊢
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (structPhys_mem C dq.1)) ih

/-- **A rational combination of structural diagrams has the same fibre image at every component**, on the pieces
live there. -/
theorem omega_structComb (C : VerComp V.toLetters) {U W : List (Fin V.pieces)}
    (l : List (VDiag V.toLetters.structGens U W × ℚ)) :
    C.omega U W (cplx (structComb (V := V) l C.comp)) =
      (l.map fun dq => (dq.2 : ℂ) • dq.1.omegaOn fun p => C.Live p).sum := by
  induction l with
  | nil =>
    show C.omega U W (cplx 0) = 0
    rw [cplx_zero, map_zero]
  | cons dq l ih =>
    simp only [structComb, List.map_cons, List.sum_cons] at ih ⊢
    rw [cplx_add, map_add, ih, cplx_smul, map_smul, omega_structPhys C dq.1, map_ratCast]

/-- **The reading of a rational combination of structural diagrams at a component is the cut of its uncut
reading.** -/
theorem structComb_cut (C : VerComp V.toLetters) {U W : List (Fin V.pieces)}
    (l : List (VDiag V.toLetters.structGens U W × ℚ)) :
    structComb (V := V) l C.comp = ocut R C.comp (structComb (V := V) l R.unit) := by
  induction l with
  | nil => exact (ocut_zero C.comp).symm
  | cons dq l ih =>
    simp only [structComb, List.map_cons, List.sum_cons] at ih ⊢
    rw [ocut_add, ocut_smul, ← structPhys_cut C dq.1, ih]

variable (V) in
/-- **The uncut reading of a structural diagram is a neutral map** (Lemma 15.17: the structure maps, closed under
composition, tensor product and adjoint). -/
theorem structPhys_unit_neutral :
    ∀ {U W : List (Fin V.pieces)} (d : VDiag V.toLetters.structGens U W), d.phys laws R.unit ∈ V.neutral U W
  | _, _, .id U => by
      show ocut R R.unit (projWord laws V.proj U) ∈ V.neutral U U
      rw [ocut_unit laws]
      exact V.neutral_id U
  | _, _, .mul a => by
      rw [VDiag.phys_mul, ocut_unit laws]
      exact Submodule.smul_mem _ _ (V.neutral_mul a)
  | _, _, .unit a => by
      rw [VDiag.phys_unit, ocut_unit laws]
      exact Submodule.smul_mem _ _ (V.neutral_unit a)
  | _, _, .symm a c => by
      show ocut R R.unit (compress laws V.proj (RecordDatum.symm laws V.pass a c)) ∈ V.neutral [a, c] [c, a]
      rw [ocut_unit laws]
      exact V.neutral_symm a c
  | _, _, .gen k => k.elim
  | _, _, .comp g f => V.neutral_comp _ _ (structPhys_unit_neutral f) (structPhys_unit_neutral g)
  | _, _, .tensor f g => V.neutral_tensor _ _ (structPhys_unit_neutral f) (structPhys_unit_neutral g)
  | _, _, .adj f => V.neutral_adj _ (structPhys_unit_neutral f)

variable (V) in
/-- **The uncut reading of a rational combination of structural diagrams is a neutral map.** -/
theorem structComb_unit_neutral {U W : List (Fin V.pieces)} (l : List (VDiag V.toLetters.structGens U W × ℚ)) :
    structComb (V := V) l R.unit ∈ V.neutral U W := by
  induction l with
  | nil => exact Submodule.zero_mem _
  | cons dq l ih =>
    simp only [structComb, List.map_cons, List.sum_cons] at ih ⊢
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (V.structPhys_unit_neutral dq.1)) ih

variable (V) in
/-- **A rational combination of structural states on a set of pieces is a rational combination of structural
diagrams on these pieces.** -/
theorem exists_structComb_in {P : Fin V.pieces → Prop} {U W : List (Fin V.pieces)} :
    ∀ (ps : List (V.NMor U W)) (q : List ℚ), (∀ p ∈ ps, V.IsStructuralIn P p) →
      ∃ l : List (VDiag V.toLetters.structGens U W × ℚ), (∀ dq ∈ l, dq.1.LiveIn P) ∧
        ((ps.zip q).map fun pq => (pq.2 : L.K) • pq.1.1).sum = structComb (V := V) l V.comp
  | [], _, _ => ⟨[], by simp, by simp [structComb]⟩
  | _ :: _, [], _ => ⟨[], by simp, by simp [structComb]⟩
  | p :: ps, r :: q, h => by
    obtain ⟨d, hld, hd⟩ := exists_diag_of_structuralIn V (h p List.mem_cons_self)
    obtain ⟨l, hll, hl⟩ := exists_structComb_in ps q fun p' hp' => h p' (List.mem_cons_of_mem _ hp')
    refine ⟨(d, r) :: l, fun dq hdq => ?_, ?_⟩
    · rcases List.mem_cons.1 hdq with rfl | hdq
      · exact hld
      · exact hll dq hdq
    · simp only [List.zip_cons_cons, List.map_cons, List.sum_cons, structComb] at hl ⊢
      rw [hl, hd]

/-- **The fibre image of a rational combination of structural diagrams on the live pieces of a component** is its
formal fibre image. -/
theorem omega_structComb_of_liveIn (C : VerComp V.toLetters) {U W : List (Fin V.pieces)}
    (l : List (VDiag V.toLetters.structGens U W × ℚ)) (hl : ∀ dq ∈ l, dq.1.LiveIn fun p => C.Live p) :
    C.omega U W (cplx (structComb (V := V) l C.comp)) = (l.map fun dq => (dq.2 : ℂ) • dq.1.omega).sum := by
  rw [omega_structComb C l]
  congr 1
  refine List.map_congr_left fun dq hdq => ?_
  rw [VDiag.omegaOn_of_liveIn (G := V.toLetters.structGens) (live := fun p => C.Live p) (hl dq hdq)]

end VerificationData

end SymPlGH.Evaluation.Odd.Record
